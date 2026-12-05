module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "On uniqueness of two
   meromorphic functions sharing three sets with finite weights", arXiv:2005.05780v1,
   https://arxiv.org/abs/2005.05780v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Papers.arxiv_2005_05780.Lemmas

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Case 2 Algebraic Relation and Subcase 2.1 for Three-Set Weighted Uniqueness

This module formalizes the first part of Case 2 of the proof of the main uniqueness theorem in
Ahamed's paper:

1. **Integration of `auxH ≡ 0` and algebraic relation**
   (`Papers.arxiv_2005_05780.theorem_1_2_case2_alg_relation`): when `auxH a b c n f g` vanishes
   codiscretely, `f` and `g` satisfy `A * (a * f ^ n + b * f ^ (n - 1) + c) = a * g ^ n +
   b * g ^ (n - 1) + c` codiscretely for some nonzero constant `A : ℂ`, and
   `Papers.arxiv_2005_05780.case2_S1_dichotomy` splits the `S1` sharing condition into Subcase 2.1
   and Subcase 2.2.
2. **Subcase 2.1** (`Papers.arxiv_2005_05780.theorem_1_2_subcase21`): when `f` and `g` share both
   `0` and `deltaParam a b n` IM, either `A = 1` reduces via Nevanlinna's four-value theorem on
   `{0, -b / a, deltaParam a b n, ⊤}` to `f =ᶠ[codiscrete ℂ] g`, or both critical values are
   omitted and Fang's `1`-CM + `δ₂`-sum theorem yields `f =ᶠ[codiscrete ℂ] g`.

## Main declarations

* `Papers.arxiv_2005_05780.theorem_1_2_case2_alg_relation`
* `Papers.arxiv_2005_05780.case2_S1_dichotomy`
* `Papers.arxiv_2005_05780.theorem_1_2_subcase21`

## Source correspondence

* `main.tex` (`arXiv:2005.05780v1`):
  - Section 3, Case 2 (`(3.6)`–`(3.8)`, , , ):
    `theorem_1_2_case2_alg_relation`, `case2_S1_dichotomy`.
  - Section 3, Subcase 2.1 (`(3.9)`–`(3.10)`, –):
    `theorem_1_2_subcase21`.

## Formalization Notes

None in the Case 2 algebraic relation or Subcase 2.1 statements formalized in this module.
-/

@[expose] public section

open Asymptotics Filter MeromorphicOn Polynomial Set Topology ValueDistribution

namespace Papers.arxiv_2005_05780

/-! ### Section 1: Integration of `auxH ≡ 0` and Case 2 Algebraic Relation -/

section AlgRelationAndDichotomy

/-- A polynomial vanishing codiscretely along a non-constant meromorphic function is zero. -/
theorem poly_eval_codiscrete_zero_eq_zero {P : Polynomial ℂ} {u : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hP : ∀ᶠ z in codiscrete ℂ, P.eval (u z) = 0) : P = 0 := by
  by_contra hne
  have hne_roots : ∀ᶠ z in codiscrete ℂ, ∀ w ∈ P.roots.toFinset, u z ≠ w :=
    (Filter.eventually_all_finset P.roots.toFinset).mpr fun w _ ↦
      ne_const_codiscrete_of_not_const hu hnu w
  have h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.eval (u z) = 0 ∧ ∀ w ∈ P.roots.toFinset, u z ≠ w :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp (hP.and hne_roots) 0
  obtain ⟨z, hzP, hzw⟩ := h0.exists
  exact hzw (u z) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hzP)) rfl

/-- Local analytic normal form of a meromorphic function `u` at a point where `u` takes `α`
with positive multiplicity. -/
theorem meromorphic_nf_of_valueMultiplicity_pos {u : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) {α : ℂ} {z : ℂ}
    (hpos : 0 < valueMultiplicity u (α : WithTop ℂ) z) :
    0 ≤ meromorphicOrderAt u z ∧ AnalyticAt ℂ (toMeromorphicNFAt u z) z ∧
      u =ᶠ[𝓝[≠] z] toMeromorphicNFAt u z ∧ toMeromorphicNFAt u z z = α := by
  have hu_nn : 0 ≤ meromorphicOrderAt u z := by
    by_contra! hlt
    have hp : 0 < poleMultiplicity u z := by
      rw [poleMultiplicity_def, divisor_apply hu.meromorphicOn (mem_univ z)]
      cases ho : meromorphicOrderAt u z with
      | top => rw [ho] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe m =>
        have hm : m < 0 := WithTop.coe_lt_coe.mp (ho ▸ hlt)
        rw [WithTop.untop₀_coe]; omega
    rw [poleMultiplicity_def, ← valueMultiplicity_top] at hp
    exact WithTop.coe_ne_top (valueMultiplicity_eq_of_pos_of_pos hu hpos hp)
  have hu₀_an : AnalyticAt ℂ (toMeromorphicNFAt u z) z :=
    (hu z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hu_nn
  have hu₀_eq : u =ᶠ[𝓝[≠] z] toMeromorphicNFAt u z := (hu z).eq_nhdsNE_toMeromorphicNFAt
  have hsub_an : AnalyticAt ℂ (fun w ↦ toMeromorphicNFAt u z w - α) z :=
    hu₀_an.sub analyticAt_const
  have hsub_eq : (fun w ↦ u w - α) =ᶠ[𝓝[≠] z] fun w ↦ toMeromorphicNFAt u z w - α :=
    hu₀_eq.mono fun w hw ↦ by dsimp only; rw [hw]
  have hntop : meromorphicOrderAt (fun w ↦ u w - α) z ≠ ⊤ := fun htop ↦
    hnu ⟨α, ((hu.fun_sub (Meromorphic.const α)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      |>.mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hord_pos : 0 < meromorphicOrderAt (fun w ↦ u w - α) z := by
    rw [valueMultiplicity_coe,
      divisor_apply (hu.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z)] at hpos
    cases ho : meromorphicOrderAt (fun w ↦ u w - α) z with
    | top => exact absurd ho hntop
    | coe m =>
      rw [ho, WithTop.untop₀_coe] at hpos
      exact WithTop.coe_pos.mpr (by omega)
  have han_pos : 0 < analyticOrderAt (fun w ↦ toMeromorphicNFAt u z w - α) z := by
    rw [meromorphicOrderAt_congr hsub_eq, hsub_an.meromorphicOrderAt_eq] at hord_pos
    cases ho : analyticOrderAt (fun w ↦ toMeromorphicNFAt u z w - α) z with
    | top => simp
    | coe m =>
      rw [ho] at hord_pos
      exact WithTop.coe_lt_coe.mp hord_pos |> fun hm ↦ by exact_mod_cast hm
  have hval : toMeromorphicNFAt u z z - α = 0 := by
    by_contra hne
    have h0 := hsub_an.analyticOrderAt_eq_zero.mpr hne
    rw [h0] at han_pos
    exact lt_irrefl 0 han_pos
  exact ⟨hu_nn, hu₀_an, hu₀_eq, sub_eq_zero.mp hval⟩

/-- If a local analytic normal form `u₀` of `u` takes value `α` at `z`, then `u` attains `α`
with positive multiplicity at `z`. -/
theorem valueMultiplicity_pos_of_nf_eval_eq {u u₀ : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) {z : ℂ}
    (hu₀_an : AnalyticAt ℂ u₀ z) (hu₀_eq : u =ᶠ[𝓝[≠] z] u₀) {α : ℂ} (hval : u₀ z = α) :
    0 < valueMultiplicity u (α : WithTop ℂ) z := by
  have hntop : meromorphicOrderAt (fun w ↦ u w - α) z ≠ ⊤ := fun htop ↦
    hnu ⟨α, ((hu.fun_sub (Meromorphic.const α)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      |>.mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hsub_an : AnalyticAt ℂ (fun w ↦ u₀ w - α) z := hu₀_an.sub analyticAt_const
  have hsub_pos : 0 < analyticOrderAt (fun w ↦ u₀ w - α) z :=
    pos_iff_ne_zero.mpr (hsub_an.analyticOrderAt_ne_zero.mpr (by simp [hval]))
  have hsub_eq : (fun w ↦ u w - α) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - α :=
    hu₀_eq.mono fun w hw ↦ by dsimp only; rw [hw]
  have hord_pos : 0 < meromorphicOrderAt (fun w ↦ u w - α) z := by
    rw [meromorphicOrderAt_congr hsub_eq, hsub_an.meromorphicOrderAt_eq]
    cases ho : analyticOrderAt (fun w ↦ u₀ w - α) z with
    | top => simp
    | coe m =>
      rw [ho] at hsub_pos
      exact WithTop.coe_pos.mpr (Int.natCast_pos.mpr (by exact_mod_cast hsub_pos))
  rw [valueMultiplicity_coe,
    divisor_apply (hu.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z)]
  cases ho : meromorphicOrderAt (fun w ↦ u w - α) z with
  | top => exact absurd ho hntop
  | coe m =>
    have hm : 0 < m := WithTop.coe_lt_coe.mp (ho ▸ hord_pos)
    rw [WithTop.untop₀_coe]; omega

private lemma meromorphicOrderAt_sub_const_eq_of_pole_pos {u : ℂ → ℂ} (hu : Meromorphic u) {z : ℂ}
    (hp : 0 < poleMultiplicity u z) (α : ℂ) :
    meromorphicOrderAt (fun w ↦ u w - α) z = (-(poleMultiplicity u z : ℤ) : WithTop ℤ) := by
  have hord_u : meromorphicOrderAt u z = (-(poleMultiplicity u z : ℤ) : WithTop ℤ) := by
    rw [poleMultiplicity_def, divisor_apply hu.meromorphicOn (mem_univ z)] at hp ⊢
    cases ho : meromorphicOrderAt u z with
    | top => simp [ho] at hp
    | coe k =>
      have hk : k < 0 := by
        by_contra! hk0
        rw [ho, WithTop.untop₀_coe] at hp; omega
      rw [WithTop.untop₀_coe, Int.toNat_of_nonneg (by omega)]
      exact_mod_cast (by ring : (k : ℤ) = -(-k))
  have hlt : meromorphicOrderAt u z < meromorphicOrderAt (fun _ : ℂ ↦ -α) z := by
    rw [hord_u]
    exact (WithTop.coe_lt_coe.mpr (by omega : -(poleMultiplicity u z : ℤ) < 0)).trans_le
      analyticAt_const.meromorphicOrderAt_nonneg
  rw [show (fun w ↦ u w - α) = u + fun _ ↦ -α from funext fun w ↦ sub_eq_add_neg _ _]
  exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z) hlt).trans hord_u

/-- Under `A * (a * f ^ n + b * f ^ (n - 1) + c) = a * g ^ n + b * g ^ (n - 1) + c` with
`A ≠ 0`, `f` and `g` share poles counting multiplicity everywhere. -/
theorem alg_rel_poleMultiplicity_eq {a b c A : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c)
    (z : ℂ) : poleMultiplicity f z = poleMultiplicity g z := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hFG : (fun w ↦ G w - 1) =ᶠ[codiscrete ℂ] fun w ↦ A * (F w - 1) := by
    filter_upwards [hrel] with w hw
    rw [show F w - 1 = (a * f w ^ n + b * f w ^ (n - 1) + c) / (-c) by
        have := auxF_sub_one_eq a b hc (n := n) (by omega) f w; rw [polyP_eval] at this; exact this,
      show G w - 1 = (a * g w ^ n + b * g w ^ (n - 1) + c) / (-c) by
        have := auxF_sub_one_eq a b hc (n := n) (by omega) g w; rw [polyP_eval] at this; exact this]
    rw [← hw]; ring
  have hord : meromorphicOrderAt (fun w ↦ G w - 1) z = meromorphicOrderAt (fun w ↦ F w - 1) z := by
    have hz := mem_codiscrete_iff_forall_mem_nhdsNE.mp hFG z
    rw [meromorphicOrderAt_congr hz]
    exact meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt hA0
  have hsub_pole : ∀ {u : ℂ → ℂ}, Meromorphic u →
      poleMultiplicity (fun w ↦ u w - 1) z = poleMultiplicity u z := fun {u} hu ↦ by
    by_cases hp : 0 < poleMultiplicity u z
    · have hord_sub := meromorphicOrderAt_sub_const_eq_of_pole_pos hu hp 1
      rw [poleMultiplicity_def,
        divisor_apply (hu.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z)]
      change (-(meromorphicOrderAt (fun w ↦ u w - 1) z).untop₀).toNat = poleMultiplicity u z
      rw [hord_sub]
      have h_untop : ((-((poleMultiplicity u z : ℤ)) : WithTop ℤ)).untop₀ =
          -(poleMultiplicity u z : ℤ) := WithTop.untop₀_coe _
      rw [h_untop]
      omega
    · have hp0 : poleMultiplicity u z = 0 := Nat.eq_zero_of_not_pos hp
      have hu_nn : 0 ≤ meromorphicOrderAt u z := by
        rw [poleMultiplicity_def, divisor_apply hu.meromorphicOn (mem_univ z)] at hp0
        cases ho : meromorphicOrderAt u z with
        | top => exact le_top
        | coe k =>
          rw [ho, WithTop.untop₀_coe] at hp0
          by_contra! hlt
          have hlk : k < 0 := WithTop.coe_lt_coe.mp hlt
          omega
      have hsub_nn : 0 ≤ meromorphicOrderAt (fun w ↦ u w - 1) z := by
        have hu_an := (hu z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hu_nn
        have hcon : meromorphicOrderAt (fun w ↦ u w - 1) z =
            meromorphicOrderAt (fun w ↦ toMeromorphicNFAt u z w - 1) z :=
          meromorphicOrderAt_congr ((hu z).eq_nhdsNE_toMeromorphicNFAt.mono
            fun (w : ℂ) hw ↦ congrArg (· - 1) hw)
        rw [hcon]
        exact (hu_an.sub analyticAt_const).meromorphicOrderAt_nonneg
      rw [hp0, poleMultiplicity_def,
        divisor_apply (hu.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z)]
      change (-(meromorphicOrderAt (fun w ↦ u w - 1) z).untop₀).toNat = 0
      cases ho : meromorphicOrderAt (fun w ↦ u w - 1) z with
      | top => simp
      | coe k =>
        have hk0 : 0 ≤ k := WithTop.coe_le_coe.mp (ho ▸ hsub_nn)
        rw [WithTop.untop₀_coe]; omega
  have hp_eq : poleMultiplicity F z = poleMultiplicity G z := by
    rw [← hsub_pole hF, ← hsub_pole hG, poleMultiplicity_def, poleMultiplicity_def,
      divisor_apply (hF.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
      divisor_apply (hG.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z)]
    change (-(meromorphicOrderAt (fun w ↦ F w - 1) z).untop₀).toNat =
      (-(meromorphicOrderAt (fun w ↦ G w - 1) z).untop₀).toNat
    rw [hord]
  change poleMultiplicity (auxF a b c n f) z = poleMultiplicity (auxF a b c n g) z at hp_eq
  rw [valueMultiplicity_auxF_top_eq ha b hc hn hf z,
    valueMultiplicity_auxF_top_eq ha b hc hn hg z] at hp_eq
  exact mul_left_cancel₀ (by omega : n ≠ 0) hp_eq

/-- Under the Case 2 algebraic relation, simultaneous finite value occurrences `f(z) = α` and
`g(z) = β` enforce `A * (polyP a b c n).eval α = (polyP a b c n).eval β`. -/
theorem alg_rel_eval_eq_of_valueMultiplicity_pos {a b c A : ℂ} {n : ℕ}
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c)
    {α β z : ℂ} (hfα : 0 < valueMultiplicity f (α : WithTop ℂ) z)
    (hgβ : 0 < valueMultiplicity g (β : WithTop ℂ) z) :
    A * (polyP a b c n).eval α = (polyP a b c n).eval β := by
  obtain ⟨_, hu_an, hu_eq, hu_val⟩ := meromorphic_nf_of_valueMultiplicity_pos hf hnf hfα
  obtain ⟨_, hv_an, hv_eq, hv_val⟩ := meromorphic_nf_of_valueMultiplicity_pos hg hng hgβ
  let u₀ := toMeromorphicNFAt f z
  let v₀ := toMeromorphicNFAt g z
  have hrel_z : (fun w ↦ A * (a * u₀ w ^ n + b * u₀ w ^ (n - 1) + c)) =ᶠ[𝓝[≠] z]
      fun w ↦ a * v₀ w ^ n + b * v₀ w ^ (n - 1) + c := by
    have hcod := mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel z
    filter_upwards [hcod, hu_eq, hv_eq] with w hw hwu hwv
    have hwu' : u₀ w = f w := hwu.symm
    have hwv' : g w = v₀ w := hwv
    calc A * (a * u₀ w ^ n + b * u₀ w ^ (n - 1) + c)
      _ = A * (a * f w ^ n + b * f w ^ (n - 1) + c) := by rw [hwu']
      _ = a * g w ^ n + b * g w ^ (n - 1) + c := hw
      _ = a * v₀ w ^ n + b * v₀ w ^ (n - 1) + c := by rw [hwv']
  have hcl : ContinuousAt (fun w ↦ A * (a * u₀ w ^ n + b * u₀ w ^ (n - 1) + c)) z :=
    (analyticAt_const.mul
      (((analyticAt_const.mul (hu_an.pow n)).add
        (analyticAt_const.mul (hu_an.pow (n - 1)))).add analyticAt_const)).continuousAt
  have hcr : ContinuousAt (fun w ↦ a * v₀ w ^ n + b * v₀ w ^ (n - 1) + c) z :=
    (((analyticAt_const.mul (hv_an.pow n)).add
      (analyticAt_const.mul (hv_an.pow (n - 1)))).add analyticAt_const).continuousAt
  have heq_z : A * (a * u₀ z ^ n + b * u₀ z ^ (n - 1) + c) =
      a * v₀ z ^ n + b * v₀ z ^ (n - 1) + c :=
    tendsto_nhds_unique (hcl.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcr.tendsto.mono_left nhdsWithin_le_nhds).congr' hrel_z.symm)
  rw [polyP_eval, polyP_eval, ← hu_val, ← hv_val]
  exact heq_z

private lemma exists_pole_of_auxPsi_ne_zero {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2))
    (hPsi : ¬ (auxPsi a b c n f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ z₀ : ℂ, 0 < ValueDistribution.poleMultiplicity f z₀ := by
  by_contra hno
  push Not at hno
  have hno_z : ∀ z : ℂ, poleMultiplicity f z = 0 := fun z ↦ Nat.eq_zero_of_le_zero (hno z)
  have htr_top0 : ∀ r : ℝ, truncatedLogCounting f ⊤ r = 0 := fun r ↦ by
    have hdiv0 : (valueDivisor f ⊤).truncate₁ = 0 := by
      ext z
      simp only [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
        valueMultiplicity_top, ← poleMultiplicity_def, hno_z z]
      simp
    rw [← logCounting_valueDivisor_truncate₁, hdiv0, map_zero, Pi.zero_apply]
  have hred_top0 : ∀ r : ℝ, reducedFilteredLogCounting f ⊤ (n - 1 ≤ ·) r = 0 := fun r ↦ by
    have hdiv0 : reducedFilterDivisor (valueDivisor f ⊤) (n - 1 ≤ ·) = 0 := by
      ext z
      simp only [reducedFilterDivisor_valueDivisor_apply, valueMultiplicity_top,
        ← poleMultiplicity_def, hno_z z]
      simp
    rw [reducedFilteredLogCounting_def, hdiv0, map_zero, Pi.zero_apply]
  obtain ⟨S₃, hS₃, hlem23⟩ := lem2_3 ha hb hc hn hsep hf hg hnf hng hshare1 hshare2 hshare3 hPsi
  let δ := deltaParam a b n
  let S_smt : Finset (WithTop ℂ) := {⊤, (0 : WithTop ℂ), (δ : WithTop ℂ)}
  have h0_ne_d : (0 : WithTop ℂ) ≠ (δ : WithTop ℂ) := by
    rw [← WithTop.coe_zero]
    exact fun h ↦ deltaParam_ne_zero ha hb hn (WithTop.coe_eq_coe.mp h).symm
  have htop_not : (⊤ : WithTop ℂ) ∉ ({(0 : WithTop ℂ), (δ : WithTop ℂ)} : Finset (WithTop ℂ)) := by
    simp [WithTop.top_ne_coe]
  have h0_not : (0 : WithTop ℂ) ∉ ({(δ : WithTop ℂ)} : Finset (WithTop ℂ)) := by
    simpa using h0_ne_d
  have hcard : S_smt.card = 3 := by
    dsimp only [S_smt]
    rw [Finset.card_insert_of_notMem htop_not, Finset.card_insert_of_notMem h0_not,
      Finset.card_singleton]
  obtain ⟨Sf, hSf, hsmt⟩ := second_main_theorem_meromorphic_ramified hf hnf S_smt
  let F := auxF a b c n f
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  obtain ⟨CF1, _, hCF1⟩ := exists_logCounting_le_characteristic_add_const hF (1 : ℂ)
  obtain ⟨CFv, hCFv⟩ := (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hf).bound
  have hred_F_le : ∀ᶠ r in atTop,
      reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * characteristic f ⊤ r + (CF1 + CFv) / ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hCFv] with r hr1 hrFv
    have hdiv_le : (n + 1) • reducedFilterDivisor (valueDivisor F (1 : ℂ)) (n + 1 ≤ ·) ≤
        valueDivisor F (1 : ℂ) := fun z ↦ by
      simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
        reducedFilterDivisor_valueDivisor_apply, valueDivisor_apply]
      by_cases h1 : n + 1 ≤ valueMultiplicity F (1 : ℂ) z
      · rw [ite_eq_left ⟨by omega, h1⟩, mul_one]; exact_mod_cast h1
      · rw [ite_eq_right (fun h ↦ h1 h.2), mul_zero]; exact Int.natCast_nonneg _
    have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, logCounting_valueDivisor] at hlog
    rw [← reducedFilteredLogCounting_def] at hlog
    push_cast at hlog
    have hlog' : ((n : ℝ) + 1) * reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r ≤
        logCounting F (1 : ℂ) r := hlog
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrFv
    have hTF : characteristic F ⊤ r ≤ (n : ℝ) * characteristic f ⊤ r + CFv := by
      linarith [(abs_le.mp hrFv).2]
    have hNF := hCF1 r hr1
    have hp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ((n : ℝ) + 1) * reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r ≤
        (n : ℝ) * characteristic f ⊤ r + (CF1 + CFv) := by linarith
    have hdiv_le := div_le_div_of_nonneg_right hmul hp1.le
    have hl : (((n : ℝ) + 1) * reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r) /
        ((n : ℝ) + 1) = reducedFilteredLogCounting F (1 : ℂ) (n + 1 ≤ ·) r := by
      field_simp [hp1.ne']
    have hr : ((n : ℝ) * characteristic f ⊤ r + (CF1 + CFv)) / ((n : ℝ) + 1) =
        (n : ℝ) / ((n : ℝ) + 1) * characteristic f ⊤ r + (CF1 + CFv) / ((n : ℝ) + 1) := by
      field_simp [hp1.ne']
    rwa [hl, hr] at hdiv_le
  let C0 : ℝ := (CF1 + CFv) / ((n : ℝ) + 1)
  let S_tot : ℝ → ℝ := fun r ↦ Sf r + S₃ r + C0
  have hS_tot : IsSmallError f S_tot :=
    (hSf.add hS₃).add (IsSmallError.of_const_of_not_const hf hnf C0)
  let gap : ℝ := 1 / ((n : ℝ) + 1)
  have hgap_pos : 0 < gap := by positivity
  obtain ⟨E, hE, hS_bd⟩ := (isSmallError_def f S_tot).mp hS_tot
  have hTf_pos := (tendsto_characteristic_top_atTop hf hnf).eventually_gt_atTop 0
  have hev : ∀ᶠ r in atTop, r ∉ E → False := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hred_F_le, hS_bd (gap / 2) (half_pos hgap_pos),
      hTf_pos] with r hr1 hred hSr hTfp hrE
    have hsm := hsmt r hr1
    have hsum : ∑ α ∈ S_smt, truncatedLogCounting f α r =
        truncatedLogCounting f ⊤ r + truncatedLogCounting f 0 r +
          truncatedLogCounting f (δ : WithTop ℂ) r := by
      dsimp only [S_smt]
      rw [Finset.sum_insert htop_not, Finset.sum_insert h0_not, Finset.sum_singleton]; ring
    have hcard_r : (S_smt.card : ℝ) - 2 = 1 := by rw [hcard]; norm_num
    rw [hcard_r, one_mul, hsum, htr_top0 r] at hsm
    have h23 := hlem23 r hr1
    rw [hred_top0 r] at h23
    have hram := ramificationCounting_nonneg f S_smt hr1
    dsimp only [F, δ] at hred hsm h23
    have hS_le : S_tot r ≤ (gap / 2) * characteristic f ⊤ r := (abs_le.mp (hSr hrE)).2
    have hgap_le : gap * characteristic f ⊤ r ≤ S_tot r := by
      dsimp only [gap, S_tot, C0]
      have h1 : (1 - (n : ℝ) / ((n : ℝ) + 1)) * characteristic f ⊤ r =
          (1 / ((n : ℝ) + 1)) * characteristic f ⊤ r := by
        have hp1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp1]; ring
      linarith
    nlinarith
  obtain ⟨r, hrE, hr_imp⟩ := (hE.frequently_notMem.and_eventually hev).exists
  exact hr_imp hrE

/-- Case 2 algebraic relation: if `auxH a b c n f g` vanishes codiscretely under the hypotheses
of the main uniqueness theorem, then `A * (a * f ^ n + b * f ^ (n - 1) + c) =
a * g ^ n + b * g ^ (n - 1) + c` codiscretely for some nonzero `A : ℂ`. -/
theorem theorem_1_2_case2_alg_relation {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hshare2 : ValueDistribution.ShareSetWithWeight f g (S2 a b c n) n)
    (hshare3 : ValueDistribution.ShareSetWithWeight f g S3 (n - 2))
    (hH : auxH a b c n f g =ᶠ[codiscrete ℂ] 0) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hnF := not_const_auxF ha b hc hn hf hnf
  have hnG := not_const_auxF ha b hc hn hg hng
  have hrel_FG : ∃ A : ℂ, A ≠ 0 ∧ ∀ᶠ z in codiscrete ℂ, A * (F z - 1) = G z - 1 := by
    by_cases hPsi : auxPsi a b c n f g =ᶠ[codiscrete ℂ] 0
    · have hlog : (fun z ↦ deriv (fun w ↦ F w - 1) z / (F z - 1)) =ᶠ[codiscrete ℂ]
          fun z ↦ deriv (fun w ↦ G w - 1) z / (G z - 1) := by
        filter_upwards [hPsi] with z hz
        dsimp only [Pi.zero_apply] at hz
        rw [auxPsi_def, logDerivDiff_def, sub_eq_zero] at hz
        simpa only [deriv_sub_const] using hz
      obtain ⟨A₀, hA0, hmul⟩ := eventuallyEq_mul_const_of_deriv_div_eq
        (hF.fun_sub (Meromorphic.const 1)) (hG.fun_sub (Meromorphic.const 1))
        (not_eventuallyEq_codiscrete_zero_of_not_const hnF 1)
        (not_eventuallyEq_codiscrete_zero_of_not_const hnG 1) hlog
      exact ⟨A₀⁻¹, inv_ne_zero hA0, hmul.mono fun z hz ↦ by
        dsimp only at hz ⊢; rw [hz, inv_mul_cancel_left₀ hA0]⟩
    · obtain ⟨z₀, hp0⟩ :=
        exists_pole_of_auxPsi_ne_zero ha hb hc hn hsep hf hg hnf hng hshare1 hshare2 hshare3 hPsi
      have hdiff : (fun z ↦ (iteratedDeriv 2 F z / deriv F z - 2 * deriv F z / (F z - 1)) -
          (iteratedDeriv 2 G z / deriv G z - 2 * deriv G z / (G z - 1))) =ᶠ[codiscrete ℂ] 0 := by
        filter_upwards [hH] with z hz
        dsimp only [Pi.zero_apply] at hz
        rw [auxH_def, hyperbolicLogDerivDiff_def] at hz
        exact hz
      obtain ⟨A, B, hA0, hmob⟩ := mobius_relation_of_hyperbolicDiff_eq_zero hF hG hnF hnG hdiff
      have hsh3 : ShareValueWithWeight f g ⊤ (n - 2) := (shareSetWithWeight_S3_iff f g _).mp hshare3
      have hgp0 : 0 < poleMultiplicity g z₀ := by
        have h := shareValueWithWeight_iff.mp hsh3 z₀
        simp only [valueMultiplicity_top, ← poleMultiplicity_def] at h
        by_contra! hle
        have hgz : poleMultiplicity g z₀ = 0 := Nat.eq_zero_of_le_zero hle
        have h1 : 1 ≤ min (poleMultiplicity f z₀ : ℕ∞) ((n : ℕ∞) - 2 + 1) :=
          le_min (by exact_mod_cast hp0) le_add_self
        rw [h, hgz] at h1
        simp at h1
      have hFp0 : 0 < poleMultiplicity F z₀ := by
        have h := valueMultiplicity_auxF_top_eq ha b hc hn hf z₀
        exact h ▸ Nat.mul_pos (by omega) hp0
      have hGp0 : 0 < poleMultiplicity G z₀ := by
        have h := valueMultiplicity_auxF_top_eq ha b hc hn hg z₀
        exact h ▸ Nat.mul_pos (by omega) hgp0
      have hinv_ord : ∀ {u : ℂ → ℂ}, Meromorphic u → 0 < poleMultiplicity u z₀ →
          0 < meromorphicOrderAt (fun w ↦ (u w - 1)⁻¹) z₀ := fun {u} hu hpu ↦ by
        have hord := meromorphicOrderAt_sub_const_eq_of_pole_pos hu hpu 1
        have hneg : meromorphicOrderAt (fun w ↦ (u w - 1)⁻¹) z₀ =
            -meromorphicOrderAt (fun w ↦ u w - 1) z₀ :=
          meromorphicOrderAt_inv (f := fun w ↦ u w - 1)
        rw [hord] at hneg
        have hpos_int : (0 : ℤ) < -(-(poleMultiplicity u z₀ : ℤ)) := by omega
        rw [hneg]
        exact WithTop.coe_pos.mpr hpos_int
      have hFu := hinv_ord hF hFp0
      have hGu := hinv_ord hG hGp0
      have hB0 : B = 0 := by
        have hFu_nn : 0 ≤ meromorphicOrderAt (fun w ↦ (F w - 1)⁻¹) z₀ := hFu.le
        have hGu_nn : 0 ≤ meromorphicOrderAt (fun w ↦ (G w - 1)⁻¹) z₀ := hGu.le
        let uF := toMeromorphicNFAt ((fun w ↦ F w - 1)⁻¹) z₀
        let uG := toMeromorphicNFAt ((fun w ↦ G w - 1)⁻¹) z₀
        have huF_an : AnalyticAt ℂ uF z₀ :=
          ((hF.fun_sub (Meromorphic.const 1)).inv
            z₀).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hFu_nn
        have huG_an : AnalyticAt ℂ uG z₀ :=
          ((hG.fun_sub (Meromorphic.const 1)).inv
            z₀).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hGu_nn
        have huF_eq := ((hF.fun_sub (Meromorphic.const 1)).inv z₀).eq_nhdsNE_toMeromorphicNFAt
        have huG_eq := ((hG.fun_sub (Meromorphic.const 1)).inv z₀).eq_nhdsNE_toMeromorphicNFAt
        have huF0 : uF z₀ = 0 := by
          have hFu' : 0 < meromorphicOrderAt uF z₀ := by
            rw [← meromorphicOrderAt_congr huF_eq]; exact hFu
          rw [huF_an.meromorphicOrderAt_eq] at hFu'
          by_contra hne
          rw [huF_an.analyticOrderAt_eq_zero.mpr hne] at hFu'
          simp at hFu'
        have huG0 : uG z₀ = 0 := by
          have hGu' : 0 < meromorphicOrderAt uG z₀ := by
            rw [← meromorphicOrderAt_congr huG_eq]; exact hGu
          rw [huG_an.meromorphicOrderAt_eq] at hGu'
          by_contra hne
          rw [huG_an.analyticOrderAt_eq_zero.mpr hne] at hGu'
          simp at hGu'
        have hrel_nf : uF =ᶠ[𝓝[≠] z₀] fun w ↦ A * uG w + B := by
          filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hmob z₀, huF_eq, huG_eq]
            with w hw h1 h2
          have h1' : uF w = (F w - 1)⁻¹ := h1.symm
          have h2' : (G w - 1)⁻¹ = uG w := h2
          calc uF w = (F w - 1)⁻¹ := h1'
            _ = A * (G w - 1)⁻¹ + B := hw
            _ = A * uG w + B := congrArg (fun x ↦ A * x + B) h2'
        have hlim := tendsto_nhds_unique (huF_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (((analyticAt_const.mul huG_an).add analyticAt_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds |>.congr' hrel_nf.symm)
        have hlim' : uF z₀ = A * uG z₀ + B := hlim
        rw [huF0, huG0, mul_zero, zero_add] at hlim'
        exact hlim'.symm
      rw [hB0] at hmob
      refine ⟨A, hA0, ?_⟩
      filter_upwards [hmob, ne_const_codiscrete_of_not_const hF hnF 1,
        ne_const_codiscrete_of_not_const hG hnG 1] with z hz hf1 hg1
      have hz' : (F z - 1)⁻¹ = A * (G z - 1)⁻¹ := by simpa using hz
      have hf1' : F z - 1 ≠ 0 := sub_ne_zero.mpr hf1
      have hg1' : G z - 1 ≠ 0 := sub_ne_zero.mpr hg1
      have := congrArg (fun x ↦ (F z - 1) * x * (G z - 1)) hz'
      simpa [hf1', hg1', mul_comm, mul_left_comm, mul_assoc] using this.symm
  obtain ⟨A, hA0, hfg⟩ := hrel_FG
  refine ⟨A, hA0, hfg.mono fun z hz ↦ ?_⟩
  have hF1 := auxF_sub_one_eq a b hc (n := n) (by omega) f z
  have hG1 := auxF_sub_one_eq a b hc (n := n) (by omega) g z
  rw [polyP_eval] at hF1 hG1
  have hz' : A * ((a * f z ^ n + b * f z ^ (n - 1) + c) / (-c)) =
      (a * g z ^ n + b * g z ^ (n - 1) + c) / (-c) := by
    rw [← hF1, ← hG1]; exact hz
  have hc0 : -c ≠ 0 := neg_ne_zero.mpr hc
  have := congrArg (· * (-c)) hz'
  rwa [mul_assoc, div_mul_cancel₀ _ hc0, div_mul_cancel₀ _ hc0] at this

/-- Under the algebraic relation from Case 2, `S1` IM sharing splits exhaustively into
Subcase 2.1 (matching `0` and `deltaParam a b n` loci) or Subcase 2.2 (swapped loci). -/
theorem case2_S1_dichotomy {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    ((∀ z : ℂ, 0 < valueMultiplicity f 0 z ↔ 0 < valueMultiplicity g 0 z) ∧
      (∀ z : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ↔
        0 < valueMultiplicity g (deltaParam a b n : ℂ) z)) ∨
    ((∀ z : ℂ, 0 < valueMultiplicity f 0 z ↔
        0 < valueMultiplicity g (deltaParam a b n : ℂ) z) ∧
      (∀ z : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ↔
        0 < valueMultiplicity g 0 z)) := by
  set δ := deltaParam a b n
  have hsh1 := (shareSetWithWeight_S1_zero_iff a b n f g).mp hshare1
  have hP0 : (polyP a b c n).eval 0 = c := polyP_eval_zero a b c (by omega)
  have hPd_ne_c : (polyP a b c n).eval δ ≠ c := polyP_eval_deltaParam_ne_coe ha hb c hn
  have hPd_ne0 : (polyP a b c n).eval δ ≠ 0 := polyP_eval_deltaParam_ne_zero ha (by omega) hsep
  by_cases hA1 : A = 1
  · left
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · constructor <;> intro h0
      · rcases (hsh1 z).mp (Or.inl h0) with hg0 | hgd
        · exact hg0
        · exfalso
          have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel h0 hgd
          rw [hA1, one_mul, hP0] at hev
          exact hPd_ne_c hev.symm
      · rcases (hsh1 z).mpr (Or.inl h0) with hf0 | hfd
        · exact hf0
        · exfalso
          have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hfd h0
          rw [hA1, one_mul, hP0] at hev
          exact hPd_ne_c hev
    · constructor <;> intro hd
      · rcases (hsh1 z).mp (Or.inr hd) with hg0 | hgd
        · exfalso
          have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hd hg0
          rw [hA1, one_mul, hP0] at hev
          exact hPd_ne_c hev
        · exact hgd
      · rcases (hsh1 z).mpr (Or.inr hd) with hf0 | hfd
        · exfalso
          have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hf0 hd
          rw [hA1, one_mul, hP0] at hev
          exact hPd_ne_c hev.symm
        · exact hfd
  · right
    have hnot00 : ∀ z : ℂ, ¬ (0 < valueMultiplicity f 0 z ∧ 0 < valueMultiplicity g 0 z) :=
      fun z ⟨hf0, hg0⟩ ↦ hA1 <| by
        have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hf0 hg0
        rw [hP0] at hev
        exact mul_right_cancel₀ hc (by rw [one_mul]; exact hev)
    have hnotdd : ∀ z : ℂ, ¬ (0 < valueMultiplicity f (δ : ℂ) z ∧
        0 < valueMultiplicity g (δ : ℂ) z) := fun z ⟨hfd, hgd⟩ ↦ hA1 <| by
      have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hfd hgd
      exact mul_right_cancel₀ hPd_ne0 (by rw [one_mul]; exact hev)
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · constructor <;> intro h0
      · rcases (hsh1 z).mp (Or.inl h0) with hg0 | hgd
        · exact absurd ⟨h0, hg0⟩ (hnot00 z)
        · exact hgd
      · rcases (hsh1 z).mpr (Or.inr h0) with hf0 | hfd
        · exact hf0
        · exact absurd ⟨hfd, h0⟩ (hnotdd z)
    · constructor <;> intro hd
      · rcases (hsh1 z).mp (Or.inr hd) with hg0 | hgd
        · exact hg0
        · exact absurd ⟨hd, hgd⟩ (hnotdd z)
      · rcases (hsh1 z).mpr (Or.inl hd) with hf0 | hfd
        · exact absurd ⟨hf0, hd⟩ (hnot00 z)
        · exact hfd

end AlgRelationAndDichotomy

/-! ### Section 2: Subcase 2.1 (`E_f(0, 0) = E_g(0, 0)` and `E_f(δ, 0) = E_g(δ, 0)`) -/

section Subcase21

/-- Non-vanishing of `C A * polyP a b c n - (polyP a b c n).comp (C δ - X)` under the
excluded parameter condition `c ≠ -(b / (2 * n)) * δ ^ (n - 1)`. -/
theorem poly_sum_delta_ne_zero {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1)) :
    Polynomial.C A * polyP a b c n - (polyP a b c n).comp (Polynomial.C (deltaParam a b n) -
      Polynomial.X) ≠ 0 := by
  intro h0
  set δ := deltaParam a b n
  set P := polyP a b c n
  have hcomp : Polynomial.C A * P = P.comp (Polynomial.C δ - Polynomial.X) := sub_eq_zero.mp h0
  have hA0 : A ≠ 0 := by
    intro hA; rw [hA, map_zero, zero_mul] at hcomp
    have h1 : (P.comp (Polynomial.C δ - Polynomial.X)).eval δ = 0 := by rw [← hcomp]; simp
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, sub_self] at h1
    have h2 : (P.comp (Polynomial.C δ - Polynomial.X)).eval 0 = 0 := by rw [← hcomp]; simp
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, sub_zero] at h2
    rw [polyP_eval_zero a b c (by omega)] at h1
    exact polyP_eval_deltaParam_ne_coe ha hb c hn (h2.trans h1.symm)
  have hP0 : P ≠ 0 := polyP_ne_zero ha b c (by omega)
  have hlin_deg : (Polynomial.C δ - Polynomial.X).natDegree = 1 := by
    rw [show Polynomial.C δ - Polynomial.X = -Polynomial.X + Polynomial.C δ by ring,
      Polynomial.natDegree_add_C, Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hlin_lc : (Polynomial.C δ - Polynomial.X).leadingCoeff = -1 := by
    have hdeg_lt : (Polynomial.C δ).degree < (-Polynomial.X : Polynomial ℂ).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_X]
      exact Polynomial.degree_C_lt
    have hnegX : (Polynomial.C δ + -Polynomial.X).leadingCoeff = -1 := by
      have hlc1 := Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt
      simp only [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X] at hlc1
      exact hlc1
    rw [sub_eq_add_neg]
    exact hnegX
  have hlc := congrArg Polynomial.leadingCoeff hcomp
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_comp (by rw [hlin_deg]; omega),
    hlin_lc, polyP_leadingCoeff ha b c (by omega), polyP_natDegree ha b c (by omega)] at hlc
  have hlc' : A * a = (-1 : ℂ) ^ n * a := hlc.trans (mul_comm _ _)
  have hA_pow : A = (-1 : ℂ) ^ n := mul_right_cancel₀ ha hlc'
  have hA_sq : A = 1 ∨ A = -1 := sq_eq_one_iff.mp (by
    rw [hA_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num)
  have hev0 := congrArg (Polynomial.eval 0) hcomp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, sub_zero] at hev0
  dsimp only [P] at hev0
  rw [polyP_eval_zero a b c (by omega)] at hev0
  rcases hA_sq with rfl | rfl
  · exact polyP_eval_deltaParam_ne_coe ha hb c hn (by linear_combination -hev0)
  · exact polyP_eval_deltaParam_ne_neg ha b hn hc_excl (by linear_combination -hev0)

/-- Multiplicity formula for `z ↦ P.eval (u z)` when `P` has a `k`-fold root at `α` and `u`
takes `α` with positive multiplicity at `z`. -/
theorem meromorphicOrderAt_poly_factor_eq {u : ℂ → ℂ} (hu : Meromorphic u)
    (hnu : ¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) {P Q : Polynomial ℂ} {α z : ℂ} {k : ℕ}
    (hfac : P = (Polynomial.X - Polynomial.C α) ^ k * Q) (hQ : Q.eval α ≠ 0)
    (hpos : 0 < valueMultiplicity u (α : WithTop ℂ) z) :
    meromorphicOrderAt (fun w ↦ P.eval (u w)) z =
      ((k * valueMultiplicity u (α : WithTop ℂ) z : ℕ) : WithTop ℤ) := by
  obtain ⟨_, hu_an, hu_eq, hu_val⟩ := meromorphic_nf_of_valueMultiplicity_pos hu hnu hpos
  set u₀ := toMeromorphicNFAt u z
  have hntop : meromorphicOrderAt (fun w ↦ u w - α) z ≠ ⊤ := fun htop ↦
    hnu ⟨α, ((hu.fun_sub (Meromorphic.const α)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      |>.mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hm_eq : meromorphicOrderAt (fun w ↦ u₀ w - α) z =
      (valueMultiplicity u (α : WithTop ℂ) z : WithTop ℤ) := by
    rw [valueMultiplicity_coe,
      divisor_apply (hu.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z)]
    have hsub_eq : (fun w ↦ u w - α) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - α :=
      hu_eq.mono fun w hw ↦ by dsimp only; rw [hw]
    rw [← meromorphicOrderAt_congr hsub_eq]
    cases ho : meromorphicOrderAt (fun w ↦ u w - α) z with
    | top => exact absurd ho hntop
    | coe m =>
      have hm0 : 0 ≤ m := by
        have hnn : 0 ≤ meromorphicOrderAt (fun w ↦ u₀ w - α) z :=
          AnalyticAt.meromorphicOrderAt_nonneg (hu_an.sub (analyticAt_const (v := α)))
        rw [← meromorphicOrderAt_congr hsub_eq, ho] at hnn
        exact WithTop.coe_le_coe.mp hnn
      have htoNat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
      rw [WithTop.untop₀_coe]
      exact mod_cast htoNat.symm
  have hPeval : (fun w ↦ P.eval (u w)) =ᶠ[𝓝[≠] z]
      fun w ↦ (u₀ w - α) ^ k * Q.eval (u₀ w) := by
    refine hu_eq.mono fun w hw ↦ ?_
    change P.eval (u w) = (u₀ w - α) ^ k * Q.eval (u₀ w)
    rw [hw, hfac]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hQ_an : AnalyticAt ℂ (fun w ↦ Q.eval (u₀ w)) z := by
    simpa [Polynomial.aeval_def] using hu_an.aeval_polynomial Q
  have hQ_ord : meromorphicOrderAt (fun w ↦ Q.eval (u₀ w)) z = 0 := by
    have hQz : Q.eval (u₀ z) ≠ 0 := by rw [hu_val]; exact hQ
    rw [hQ_an.meromorphicOrderAt_eq, hQ_an.analyticOrderAt_eq_zero.mpr hQz]
    simp
  have hpow_an : AnalyticAt ℂ (fun w ↦ (u₀ w - α) ^ k) z := (hu_an.sub analyticAt_const).pow k
  have hpow_ord : meromorphicOrderAt (fun w ↦ (u₀ w - α) ^ k) z =
      ((k * valueMultiplicity u (α : WithTop ℂ) z : ℕ) : WithTop ℤ) := by
    have hpow_fn : (fun w ↦ (u₀ w - α) ^ k) = (u₀ - fun _ ↦ α) ^ k := rfl
    have hord_pow :=
      meromorphicOrderAt_pow ((hu_an.sub (analyticAt_const (v := α))).meromorphicAt) (n := k)
    rw [hpow_fn, hord_pow]
    have hcast : ((k : WithTop ℤ) * (valueMultiplicity u (α : WithTop ℂ) z : WithTop ℤ)) =
        ((k * valueMultiplicity u (α : WithTop ℂ) z : ℕ) : WithTop ℤ) := by norm_cast
    exact hm_eq ▸ hcast
  rw [meromorphicOrderAt_congr hPeval]
  change meromorphicOrderAt ((fun w ↦ (u₀ w - α) ^ k) * fun w ↦ Q.eval (u₀ w)) z = _
  rw [meromorphicOrderAt_mul hpow_an.meromorphicAt hQ_an.meromorphicAt, hpow_ord, hQ_ord, add_zero]

private lemma subcase21_of_A_eq_one {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h0_eq : ∀ z : ℂ, 0 < valueMultiplicity f 0 z ↔ 0 < valueMultiplicity g 0 z)
    (hd_eq : ∀ z : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ↔
      0 < valueMultiplicity g (deltaParam a b n : ℂ) z)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      a * f z ^ n + b * f z ^ (n - 1) + c = a * g z ^ n + b * g z ^ (n - 1) + c) :
    f =ᶠ[codiscrete ℂ] g := by
  set δ := deltaParam a b n
  have hrel1 : ∀ᶠ z in codiscrete ℂ,
      (1 : ℂ) * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c :=
    hrel.mono fun z hz ↦ by simpa using hz
  have hsh_top : ShareValueWithWeight f g ⊤ ⊤ := by
    rw [shareValueWithWeight_iff]; intro z
    simp only [valueMultiplicity_top, top_add, min_top_right]
    exact_mod_cast alg_rel_poleMultiplicity_eq ha hc hn one_ne_zero hf hg hrel1 z
  have hrel_p : ∀ᶠ z in codiscrete ℂ,
      (polyP a b 0 n).eval (f z) = (polyP a b 0 n).eval (g z) :=
    hrel.mono fun z hz ↦ by simp only [polyP_eval, add_zero]; linear_combination hz
  have hsh_0 : ShareValueWithWeight f g 0 ⊤ := by
    rw [shareValueWithWeight_iff]; intro z
    simp only [top_add, min_top_right, Nat.cast_inj]
    by_cases hf0 : 0 < valueMultiplicity f 0 z
    · have hg0 : 0 < valueMultiplicity g 0 z := (h0_eq z).mp hf0
      have hfac : polyP a b 0 n = (Polynomial.X - Polynomial.C 0) ^ (n - 1) *
          (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
        refine Polynomial.funext fun x ↦ ?_
        rw [polyP_eval_eq_mul_add a b 0 (by omega)]
        simp
      have hQ0 : (Polynomial.C a * Polynomial.X + Polynomial.C b).eval 0 ≠ 0 := by simpa using hb
      have hord_f := meromorphicOrderAt_poly_factor_eq hf hnf hfac hQ0
        (by simpa using hf0)
      have hord_g := meromorphicOrderAt_poly_factor_eq hg hng hfac hQ0
        (by simpa using hg0)
      have hcon := meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel_p z)
      rw [hord_f, hord_g] at hcon
      have hmul : (n - 1) * valueMultiplicity f 0 z = (n - 1) * valueMultiplicity g 0 z := by
        exact_mod_cast WithTop.coe_inj.mp hcon
      exact mul_left_cancel₀ (by omega : n - 1 ≠ 0) hmul
    · have hg0 : ¬ 0 < valueMultiplicity g 0 z := fun h ↦ hf0 ((h0_eq z).mpr h)
      rw [Nat.eq_zero_of_not_pos hf0, Nat.eq_zero_of_not_pos hg0]
  have hsh_d : ShareValueWithWeight f g (δ : ℂ) ⊤ := by
    rw [shareValueWithWeight_iff]; intro z
    simp only [top_add, min_top_right, Nat.cast_inj]
    by_cases hfd : 0 < valueMultiplicity f (δ : ℂ) z
    · have hgd : 0 < valueMultiplicity g (δ : ℂ) z := (hd_eq z).mp hfd
      set Pd := polyP a b c n - Polynomial.C ((polyP a b c n).eval δ)
      have hfac : Pd = (Polynomial.X - Polynomial.C δ) ^ 2 * polyQDelta a b c n :=
        (mul_polyQDelta_eq ha b c hn).symm
      have hQd : (polyQDelta a b c n).eval δ ≠ 0 := polyQDelta_eval_deltaParam_ne_zero ha hb c hn
      have hord_f := meromorphicOrderAt_poly_factor_eq hf hnf hfac hQd hfd
      have hord_g := meromorphicOrderAt_poly_factor_eq hg hng hfac hQd hgd
      have hrel_d : (fun w ↦ Pd.eval (f w)) =ᶠ[codiscrete ℂ] fun w ↦ Pd.eval (g w) :=
        hrel.mono fun w hw ↦ by
          simp only [Pd, Polynomial.eval_sub, Polynomial.eval_C, polyP_eval]
          linear_combination hw
      have hcon := meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel_d z)
      rw [hord_f, hord_g] at hcon
      have hmul : 2 * valueMultiplicity f (δ : ℂ) z = 2 * valueMultiplicity g (δ : ℂ) z := by
        exact_mod_cast WithTop.coe_inj.mp hcon
      exact mul_left_cancel₀ two_ne_zero hmul
    · have hgd : ¬ 0 < valueMultiplicity g (δ : ℂ) z := fun h ↦ hfd ((hd_eq z).mpr h)
      rw [Nat.eq_zero_of_not_pos hfd, Nat.eq_zero_of_not_pos hgd]
  have hba_eq : ∀ z : ℂ, 0 < valueMultiplicity f (-b / a : ℂ) z ↔
      0 < valueMultiplicity g (-b / a : ℂ) z := fun z ↦ by
    have haux : ∀ (u v : ℂ → ℂ), Meromorphic u → Meromorphic v →
        (¬ ∃ w : ℂ, u =ᶠ[codiscrete ℂ] fun _ ↦ w) →
        (¬ ∃ w : ℂ, v =ᶠ[codiscrete ℂ] fun _ ↦ w) →
        (∀ w : ℂ, 0 < valueMultiplicity u 0 w ↔ 0 < valueMultiplicity v 0 w) →
        (∀ᶠ w in codiscrete ℂ, a * u w ^ n + b * u w ^ (n - 1) + c =
          a * v w ^ n + b * v w ^ (n - 1) + c) →
        0 < valueMultiplicity u (-b / a : ℂ) z → 0 < valueMultiplicity v (-b / a : ℂ) z :=
      fun u v hu hv hnu hnv h0uv huv hpos ↦ by
        obtain ⟨_, hu_an, hu_eq, hu_val⟩ := meromorphic_nf_of_valueMultiplicity_pos hu hnu hpos
        have hp_u : poleMultiplicity u z = 0 := by
          by_contra! hp
          rw [poleMultiplicity_def, ← valueMultiplicity_top] at hp
          exact WithTop.coe_ne_top
            (valueMultiplicity_eq_of_pos_of_pos hu hpos (Nat.pos_of_ne_zero hp))
        have hp_v : poleMultiplicity v z = 0 := by
          have := alg_rel_poleMultiplicity_eq ha hc hn one_ne_zero hu hv
            (huv.mono fun w hw ↦ by simpa using hw) z
          omega
        have hv_nn : 0 ≤ meromorphicOrderAt v z := by
          rw [poleMultiplicity_def, divisor_apply hv.meromorphicOn (mem_univ z)] at hp_v
          cases ho : meromorphicOrderAt v z with
          | top => exact le_top
          | coe m => rw [ho, WithTop.untop₀_coe] at hp_v; exact WithTop.coe_le_coe.mpr (by omega)
        set u₀ := toMeromorphicNFAt u z
        set v₀ := toMeromorphicNFAt v z
        have hv_an : AnalyticAt ℂ v₀ z :=
          (hv z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hv_nn
        have hv_eq := (hv z).eq_nhdsNE_toMeromorphicNFAt
        have hrel_z : (fun w ↦ a * u₀ w ^ n + b * u₀ w ^ (n - 1)) =ᶠ[𝓝[≠] z]
            fun w ↦ a * v₀ w ^ n + b * v₀ w ^ (n - 1) := by
          filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp huv z, hu_eq, hv_eq]
            with w hw h1 h2
          calc a * u₀ w ^ n + b * u₀ w ^ (n - 1)
            _ = a * u w ^ n + b * u w ^ (n - 1) := by rw [← h1]
            _ = a * v w ^ n + b * v w ^ (n - 1) := by linear_combination hw
            _ = a * v₀ w ^ n + b * v₀ w ^ (n - 1) := by rw [h2]
        have heq_z : a * u₀ z ^ n + b * u₀ z ^ (n - 1) = a * v₀ z ^ n + b * v₀ z ^ (n - 1) :=
          tendsto_nhds_unique
            (((analyticAt_const.mul (hu_an.pow n)).add
              (analyticAt_const.mul (hu_an.pow (n - 1)))).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
            ((((analyticAt_const.mul (hv_an.pow n)).add
              (analyticAt_const.mul (hv_an.pow (n - 1)))).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).congr' hrel_z.symm)
        have hlhs0 : a * u₀ z ^ n + b * u₀ z ^ (n - 1) = 0 := by
          have hp_u : u₀ z ^ n = u₀ z ^ (n - 1) * u₀ z := by
            conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
          rw [hp_u, hu_val]; field_simp [ha]; ring
        have hrhs0 : v₀ z ^ (n - 1) * (a * v₀ z + b) = 0 := by
          have hpow : v₀ z ^ n = v₀ z ^ (n - 1) * v₀ z := by
            conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
          rw [show v₀ z ^ (n - 1) * (a * v₀ z + b) =
            a * (v₀ z ^ (n - 1) * v₀ z) + b * v₀ z ^ (n - 1) by ring, ← hpow]
          linear_combination -heq_z + hlhs0
        rcases mul_eq_zero.mp hrhs0 with hvp | hvlin
        · have hv0 : v₀ z = 0 := eq_zero_of_pow_eq_zero hvp
          have hvg0 : 0 < valueMultiplicity v (0 : ℂ) z :=
            valueMultiplicity_pos_of_nf_eval_eq hv hnv hv_an hv_eq hv0
          have hu0 : 0 < valueMultiplicity u 0 z := (h0uv z).mpr (by simpa using hvg0)
          have h0_eq_ba : (0 : WithTop ℂ) = (-b / a : ℂ) :=
            valueMultiplicity_eq_of_pos_of_pos hu hu0 hpos
          rw [← WithTop.coe_zero, WithTop.coe_eq_coe] at h0_eq_ba
          exact absurd h0_eq_ba (ne_comm.mp (div_ne_zero (neg_ne_zero.mpr hb) ha))
        · have hvba : v₀ z = -b / a := eq_div_of_mul_eq ha (by linear_combination hvlin)
          exact valueMultiplicity_pos_of_nf_eval_eq hv hnv hv_an hv_eq hvba
    exact ⟨haux f g hf hg hnf hng h0_eq hrel,
      haux g f hg hf hng hnf (fun w ↦ (h0_eq w).symm) (hrel.mono fun _ hw ↦ hw.symm)⟩
  have hsh_ba : ShareValueWithWeight f g (-b / a : ℂ) ⊤ := by
    rw [shareValueWithWeight_iff]; intro z
    simp only [top_add, min_top_right, Nat.cast_inj]
    by_cases hfba : 0 < valueMultiplicity f (-b / a : ℂ) z
    · have hgba : 0 < valueMultiplicity g (-b / a : ℂ) z := (hba_eq z).mp hfba
      have hfac : polyP a b 0 n = (Polynomial.X - Polynomial.C (-b / a)) ^ 1 *
          (Polynomial.C a * Polynomial.X ^ (n - 1)) := by
        rw [pow_one]
        refine Polynomial.funext fun z ↦ ?_
        rw [polyP_eval_eq_mul_add a b 0 (by omega), add_zero]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_pow]
        field_simp [ha]; ring
      have hQa : (Polynomial.C a * Polynomial.X ^ (n - 1)).eval (-b / a) ≠ 0 := by
        simpa using mul_ne_zero ha (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hb) ha))
      have hord_f := meromorphicOrderAt_poly_factor_eq hf hnf hfac hQa hfba
      have hord_g := meromorphicOrderAt_poly_factor_eq hg hng hfac hQa hgba
      have hcon := meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel_p z)
      rw [hord_f, hord_g] at hcon
      have hmul : 1 * valueMultiplicity f (-b / a : ℂ) z =
          1 * valueMultiplicity g (-b / a : ℂ) z := by exact_mod_cast WithTop.coe_inj.mp hcon
      simpa using hmul
    · have hgba : ¬ 0 < valueMultiplicity g (-b / a : ℂ) z := fun h ↦ hfba ((hba_eq z).mpr h)
      rw [Nat.eq_zero_of_not_pos hfba, Nat.eq_zero_of_not_pos hgba]
  have hba_ne0 : (-b / a : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hd_ne0 : δ ≠ 0 := deltaParam_ne_zero ha hb hn
  have hd_ne_ba : δ ≠ -b / a := by simpa [neg_div] using deltaParam_ne_neg_div ha hb hn
  obtain ⟨α, β, γ, δ', hΔ, hmob⟩ := lem2_4 hf hg hnf hng
    (0 : WithTop ℂ) ((-b / a : ℂ) : WithTop ℂ) (δ : WithTop ℂ) ⊤
    (by rw [← WithTop.coe_zero, ne_eq, WithTop.coe_eq_coe]; exact hba_ne0.symm)
    (by rw [← WithTop.coe_zero, ne_eq, WithTop.coe_eq_coe]; exact hd_ne0.symm)
    WithTop.coe_ne_top
    (by rw [ne_eq, WithTop.coe_eq_coe]; exact hd_ne_ba.symm)
    WithTop.coe_ne_top WithTop.coe_ne_top
    hsh_0 hsh_ba hsh_d hsh_top
  have hden_ne : ∀ᶠ z in codiscrete ℂ, γ * g z + δ' ≠ 0 :=
    moebiusFun_denom_ne_zero_codiscrete hg hng hΔ
  have hpoly_g : ∀ᶠ z in codiscrete ℂ,
      ((Polynomial.C α * Polynomial.X + Polynomial.C β) ^ (n - 1) *
        (Polynomial.C a * (Polynomial.C α * Polynomial.X + Polynomial.C β) +
          Polynomial.C b * (Polynomial.C γ * Polynomial.X + Polynomial.C δ')) -
        Polynomial.X ^ (n - 1) * (Polynomial.C a * Polynomial.X + Polynomial.C b) *
          (Polynomial.C γ * Polynomial.X + Polynomial.C δ') ^ n).eval (g z) = 0 := by
    filter_upwards [hrel, hmob, hden_ne] with z hz hfz hdz
    have hf_mul : f z * (γ * g z + δ') = α * g z + β := by rw [hfz, div_mul_cancel₀ _ hdz]
    have hfg_pow : f z ^ (n - 1) * (a * f z + b) = g z ^ (n - 1) * (a * g z + b) := by
      have hp1 : f z ^ n = f z ^ (n - 1) * f z := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      have hp2 : g z ^ n = g z ^ (n - 1) * g z := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      rw [hp1, hp2] at hz
      linear_combination hz
    have hpow_d : (γ * g z + δ') ^ n = (γ * g z + δ') ^ (n - 1) * (γ * g z + δ') := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    have hp_f : (α * g z + β) ^ (n - 1) = f z ^ (n - 1) * (γ * g z + δ') ^ (n - 1) := by
      rw [← hf_mul, mul_pow]
    have hmul_lhs : (α * g z + β) ^ (n - 1) * (a * (α * g z + β) + b * (γ * g z + δ')) =
        f z ^ (n - 1) * (a * f z + b) * (γ * g z + δ') ^ n := by
      rw [hp_f, hpow_d, ← hf_mul]; ring
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hmul_lhs, hfg_pow, sub_self]
  have hP_eq : (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ (n - 1) *
      (Polynomial.C a * (Polynomial.C α * Polynomial.X + Polynomial.C β) +
        Polynomial.C b * (Polynomial.C γ * Polynomial.X + Polynomial.C δ')) =
      Polynomial.X ^ (n - 1) * (Polynomial.C a * Polynomial.X + Polynomial.C b) *
        (Polynomial.C γ * Polynomial.X + Polynomial.C δ') ^ n :=
    sub_eq_zero.mp (poly_eval_codiscrete_zero_eq_zero hg hng hpoly_g)
  have hγ0 : γ = 0 := by
    by_contra hγ
    have hev := congrArg (Polynomial.eval (-δ' / γ)) hP_eq
    have hden0 : γ * (-δ' / γ) + δ' = 0 := by field_simp [hγ]; ring
    have hnum_ne0 : α * (-δ' / γ) + β ≠ 0 := fun h0 ↦ hΔ <| by
      have h1 := congrArg (· * γ) h0
      field_simp [hγ] at h1
      linear_combination -h1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hden0, mul_zero, add_zero, zero_pow (by omega : n ≠ 0)] at hev
    have hpow_ne0 : (α * (-δ' / γ) + β) ^ (n - 1) * (a * (α * (-δ' / γ) + β)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hnum_ne0) (mul_ne_zero ha hnum_ne0)
    exact hpow_ne0 hev
  rw [hγ0, map_zero, zero_mul, zero_add] at hP_eq
  have hα0 : α ≠ 0 := fun h ↦ hΔ (by simp [h, hγ0])
  have hδ'0 : δ' ≠ 0 := fun h ↦ hΔ (by simp [h, hγ0])
  let k : ℂ := α / δ'
  let m : ℂ := β / δ'
  have hk0 : k ≠ 0 := div_ne_zero hα0 hδ'0
  have hkm_eq : (Polynomial.C k * Polynomial.X + Polynomial.C m) ^ (n - 1) *
      (Polynomial.C a * (Polynomial.C k * Polynomial.X + Polynomial.C m) + Polynomial.C b) =
      Polynomial.X ^ (n - 1) * (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    refine Polynomial.funext fun x ↦ ?_
    have hev := congrArg (Polynomial.eval x) hP_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X] at hev ⊢
    have hpow_d : δ' ^ n = δ' ^ (n - 1) * δ' := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    have hlin1 : k * x + m = (α * x + β) / δ' := by
      dsimp only [k, m]; field_simp [hδ'0]
    have hlin2 : a * (k * x + m) + b = (a * (α * x + β) + b * δ') / δ' := by
      dsimp only [k, m]; field_simp [hδ'0]
    have hpow_div : ((α * x + β) / δ') ^ (n - 1) = (α * x + β) ^ (n - 1) / δ' ^ (n - 1) :=
      div_pow _ _ _
    calc (k * x + m) ^ (n - 1) * (a * (k * x + m) + b)
        = ((α * x + β) ^ (n - 1) * (a * (α * x + β) + b * δ')) / δ' ^ n := by
          rw [hlin2, hlin1, hpow_div, div_mul_div_comm, ← hpow_d]
      _ = (x ^ (n - 1) * (a * x + b) * δ' ^ n) / δ' ^ n := by rw [hev]
      _ = x ^ (n - 1) * (a * x + b) := mul_div_cancel_right₀ _ (pow_ne_zero n hδ'0)
  have hm0 : m = 0 := by
    have hev := congrArg (Polynomial.eval (-m / k)) hkm_eq
    have h0 : k * (-m / k) + m = 0 := by field_simp [hk0]; ring
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, h0, zero_pow (by omega : n - 1 ≠ 0), zero_mul] at hev
    rcases mul_eq_zero.mp hev.symm with hp0 | hlin0
    · have h0_mk : -m / k = 0 := eq_zero_of_pow_eq_zero hp0
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp h0_mk).resolve_right hk0)
    · have hmk : -m / k = -b / a := eq_div_of_mul_eq ha (by linear_combination hlin0)
      have hder := congrArg Polynomial.derivative hkm_eq
      have hd1 : (Polynomial.C k * Polynomial.X + Polynomial.C m).derivative = Polynomial.C k := by
        simp
      have hev_ba : k * (-b / a) + m = 0 := by rw [← hmk]; field_simp [hk0]; ring
      have hd_lhs : ((Polynomial.C k * Polynomial.X + Polynomial.C m) ^ (n - 1)).derivative.eval
          (-b / a) = 0 := by
        rw [Polynomial.derivative_pow, hd1]
        have hsub_ne : n - 1 - 1 ≠ 0 := by omega
        simp [hev_ba, hsub_ne]
      have hev_d := congrArg (Polynomial.eval (-b / a)) hder
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hev_d
      have hlhs_eval : (Polynomial.C k * Polynomial.X + Polynomial.C m).eval (-b / a) = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact hev_ba
      have hrhs_lin : (Polynomial.C a * Polynomial.X + Polynomial.C b).eval (-b / a) = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [ha]; ring
      have hrhs_lin_d : (Polynomial.C a * Polynomial.X + Polynomial.C b).derivative =
          Polynomial.C a := by simp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hd_lhs, hlhs_eval,
        zero_pow (by omega : n - 1 ≠ 0), zero_mul, add_zero, hrhs_lin, mul_zero,
        hrhs_lin_d, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev_d
      simp only [zero_add] at hev_d
      have hnz : (0 : ℂ) ≠ (-b / a) ^ (n - 1) * a :=
        (mul_ne_zero (pow_ne_zero (n - 1) (div_ne_zero (neg_ne_zero.mpr hb) ha)) ha).symm
      exact absurd hev_d hnz
  rw [hm0, map_zero, add_zero] at hkm_eq
  have hfac_k : (Polynomial.C k * Polynomial.X) ^ (n - 1) *
      (Polynomial.C a * (Polynomial.C k * Polynomial.X) + Polynomial.C b) =
      Polynomial.C (k ^ n * a) * Polynomial.X ^ n +
        Polynomial.C (k ^ (n - 1) * b) * Polynomial.X ^ (n - 1) := by
    refine Polynomial.funext fun x ↦ ?_
    have hp : x ^ n = x ^ (n - 1) * x := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    have hpk : k ^ n = k ^ (n - 1) * k := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [hp, hpk]; ring
  have hfac_1 : Polynomial.X ^ (n - 1) * (Polynomial.C a * Polynomial.X + Polynomial.C b) =
      Polynomial.C a * Polynomial.X ^ n + Polynomial.C b * Polynomial.X ^ (n - 1) := by
    refine Polynomial.funext fun x ↦ ?_
    have hp : x ^ n = x ^ (n - 1) * x := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [hp]; ring
  rw [hfac_k, hfac_1] at hkm_eq
  have hnm1 : n ≠ n - 1 := by omega
  have hc_n := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) hkm_eq
  have hc_nm1 := congrArg (fun P : Polynomial ℂ ↦ P.coeff (n - 1)) hkm_eq
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, hnm1, hnm1.symm,
    ↓reduceIte, add_zero, zero_add] at hc_n hc_nm1
  have hkn : k ^ n = 1 := mul_right_cancel₀ ha (by simpa using hc_n)
  have hkn1 : k ^ (n - 1) = 1 := mul_right_cancel₀ hb (by simpa using hc_nm1)
  have hk1 : k = 1 := by
    have hpk : k ^ n = k ^ (n - 1) * k := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    rw [hkn, hkn1, one_mul] at hpk; exact hpk.symm
  have hαδ : α = δ' := by dsimp only [k] at hk1; exact eq_of_div_eq_one hk1
  have hβ0 : β = 0 := by dsimp only [m] at hm0; exact (div_eq_zero_iff.mp hm0).resolve_right hδ'0
  filter_upwards [hmob] with z hfz
  rw [hfz, hγ0, hβ0, hαδ]; field_simp [hδ'0]; ring

private lemma subcase21_of_omitted_both {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hf0_om : ∀ z : ℂ, valueMultiplicity f 0 z = 0)
    (hfd_om : ∀ z : ℂ, valueMultiplicity f (deltaParam a b n : ℂ) z = 0)
    (hg0_om : ∀ z : ℂ, valueMultiplicity g 0 z = 0)
    (hgd_om : ∀ z : ℂ, valueMultiplicity g (deltaParam a b n : ℂ) z = 0)
    (hsh_top : ValueDistribution.ShareValueWithWeight f g ⊤ ⊤)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    f =ᶠ[codiscrete ℂ] g := by
  set δ := deltaParam a b n
  have hδ0 : δ ≠ 0 := deltaParam_ne_zero ha hb hn
  have hΔ : (1 : ℂ) * (-δ) - (0 : ℂ) * 1 ≠ 0 := by simpa using neg_ne_zero.mpr hδ0
  let fStar := moebiusFun 1 0 1 (-δ) f
  let gStar := moebiusFun 1 0 1 (-δ) g
  have hfS : Meromorphic fStar := meromorphic_moebiusFun hf
  have hgS : Meromorphic gStar := meromorphic_moebiusFun hg
  have hnfS := not_const_moebiusFun hf hnf hΔ
  have hngS := not_const_moebiusFun hg hng hΔ
  have hm0 : moebiusVal 1 0 1 (-δ) 0 = 0 := by
    rw [← WithTop.coe_zero, moebiusVal_coe, mul_zero, zero_add,
      ite_eq_right (neg_ne_zero.mpr hδ0)]; simp
  have hmd : moebiusVal 1 0 1 (-δ) (δ : ℂ) = ⊤ := by
    rw [moebiusVal_coe, one_mul, add_neg_cancel, ite_eq_left rfl]
  have hm_top : moebiusVal 1 0 1 (-δ) ⊤ = (1 : ℂ) := by
    rw [moebiusVal_top, ite_eq_right one_ne_zero]; simp
  have hsh1 : ShareValueWithWeight fStar gStar (1 : ℂ) ⊤ := by
    simpa [hm_top] using shareValueWithWeight_moebiusFun hf hg hnf hng hΔ hsh_top
  have hom_f0 : ∀ z : ℂ, valueMultiplicity fStar 0 z = 0 := fun z ↦ by
    simpa [hm0] using (valueMultiplicity_moebiusFun hf hnf hΔ 0 z).trans (hf0_om z)
  have hom_g0 : ∀ z : ℂ, valueMultiplicity gStar 0 z = 0 := fun z ↦ by
    simpa [hm0] using (valueMultiplicity_moebiusFun hg hng hΔ 0 z).trans (hg0_om z)
  have hom_ft : ∀ z : ℂ, valueMultiplicity fStar ⊤ z = 0 := fun z ↦ by
    simpa [hmd] using (valueMultiplicity_moebiusFun hf hnf hΔ (δ : ℂ) z).trans (hfd_om z)
  have hom_gt : ∀ z : ℂ, valueMultiplicity gStar ⊤ z = 0 := fun z ↦ by
    simpa [hmd] using (valueMultiplicity_moebiusFun hg hng hΔ (δ : ℂ) z).trans (hgd_om z)
  have hdelta : 3 < truncatedDeficiency fStar 0 2 + truncatedDeficiency gStar 0 2 +
      truncatedDeficiency fStar ⊤ 2 + truncatedDeficiency gStar ⊤ 2 := by
    rw [truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_f0 2,
      truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_g0 2,
      truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_ft 2,
      truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero hom_gt 2]
    norm_num
  rcases lem2_5 hfS hgS hnfS hngS hsh1 hdelta with hmul1 | heq1
  · exfalso
    have hsum : ∀ᶠ z in codiscrete ℂ, g z = δ - f z := by
      filter_upwards [hmul1, ne_const_codiscrete_of_not_const hf hnf δ,
        ne_const_codiscrete_of_not_const hg hng δ] with z hz hfd hgd
      dsimp only [fStar, gStar, moebiusFun_apply] at hz
      have hfd' : f z + -δ ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hfd
      have hgd' : g z + -δ ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hgd
      have h1 : f z / (f z + -δ) * (g z / (g z + -δ)) = 1 := by simpa using hz
      have h3 : f z * g z = (f z - δ) * (g z - δ) := by
        field_simp [hfd', hgd'] at h1
        linear_combination h1
      have h4 : δ * (f z + g z - δ) = 0 := by linear_combination h3
      exact eq_sub_of_add_eq' (eq_of_sub_eq_zero ((mul_eq_zero.mp h4).resolve_left hδ0))
    have hpoly : ∀ᶠ z in codiscrete ℂ,
        (Polynomial.C A * polyP a b c n - (polyP a b c n).comp
          (Polynomial.C δ - Polynomial.X)).eval (f z) = 0 := by
      filter_upwards [hrel, hsum] with z hz hgz
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_X, polyP_eval, ← hgz]
      exact sub_eq_zero.mpr hz
    exact poly_sum_delta_ne_zero ha hb hn hc_excl
      (poly_eval_codiscrete_zero_eq_zero hf hnf hpoly)
  · filter_upwards [heq1, ne_const_codiscrete_of_not_const hf hnf δ,
      ne_const_codiscrete_of_not_const hg hng δ] with z hz hfd hgd
    dsimp only [fStar, gStar, moebiusFun_apply] at hz
    have hfd' : f z + -δ ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hfd
    have hgd' : g z + -δ ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hgd
    have h1 : f z / (f z + -δ) = g z / (g z + -δ) := by simpa using hz
    have h3 : f z * (g z - δ) = g z * (f z - δ) := by
      field_simp [hfd', hgd'] at h1
      linear_combination h1
    have h4 : δ * (f z - g z) = 0 := by linear_combination -h3
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp h4).resolve_left hδ0)

/-- Subcase 2.1: if `f` and `g` satisfy the Case 2 algebraic relation and share `0` and
`deltaParam a b n` IM, then `f =ᶠ[codiscrete ℂ] g`. -/
theorem theorem_1_2_subcase21 {a b c A : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) (hsep : (polyP a b c n).Separable)
    (hc_excl : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1))
    (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h0_eq : ∀ z : ℂ, 0 < valueMultiplicity f 0 z ↔ 0 < valueMultiplicity g 0 z)
    (hd_eq : ∀ z : ℂ, 0 < valueMultiplicity f (deltaParam a b n : ℂ) z ↔
      0 < valueMultiplicity g (deltaParam a b n : ℂ) z)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    f =ᶠ[codiscrete ℂ] g := by
  set δ := deltaParam a b n
  by_cases h0_ne : ∃ z₀ : ℂ, 0 < valueMultiplicity f 0 z₀
  · obtain ⟨z₀, hf0⟩ := h0_ne
    have hg0 : 0 < valueMultiplicity g 0 z₀ := (h0_eq z₀).mp hf0
    have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hf0 hg0
    rw [polyP_eval_zero a b c (by omega)] at hev
    have hA1 : A = 1 := mul_right_cancel₀ hc (by rw [one_mul]; exact hev)
    exact subcase21_of_A_eq_one ha hb hc hn hf hg hnf hng h0_eq hd_eq
      (hrel.mono fun _ hz ↦ by rwa [hA1, one_mul] at hz)
  · by_cases hd_ne : ∃ z₁ : ℂ, 0 < valueMultiplicity f (δ : ℂ) z₁
    · obtain ⟨z₁, hfd⟩ := hd_ne
      have hgd : 0 < valueMultiplicity g (δ : ℂ) z₁ := (hd_eq z₁).mp hfd
      have hev := alg_rel_eval_eq_of_valueMultiplicity_pos hf hg hnf hng hrel hfd hgd
      have hPd_ne0 : (polyP a b c n).eval δ ≠ 0 := polyP_eval_deltaParam_ne_zero ha (by omega) hsep
      have hA1 : A = 1 := mul_right_cancel₀ hPd_ne0 (by rw [one_mul]; exact hev)
      exact subcase21_of_A_eq_one ha hb hc hn hf hg hnf hng h0_eq hd_eq
        (hrel.mono fun _ hz ↦ by rwa [hA1, one_mul] at hz)
    · push Not at h0_ne hd_ne
      have hf0_om : ∀ z : ℂ, valueMultiplicity f 0 z = 0 := fun z ↦ Nat.eq_zero_of_le_zero (h0_ne z)
      have hfd_om : ∀ z : ℂ, valueMultiplicity f (δ : ℂ) z = 0 :=
        fun z ↦ Nat.eq_zero_of_le_zero (hd_ne z)
      have hg0_om : ∀ z : ℂ, valueMultiplicity g 0 z = 0 := fun z ↦ by
        by_contra h; exact absurd ((h0_eq z).mpr (Nat.pos_of_ne_zero h)) (by
          have := h0_ne z; omega)
      have hgd_om : ∀ z : ℂ, valueMultiplicity g (δ : ℂ) z = 0 := fun z ↦ by
        by_contra h; exact absurd ((hd_eq z).mpr (Nat.pos_of_ne_zero h)) (by
          have := hd_ne z; omega)
      have hsh_top : ShareValueWithWeight f g ⊤ ⊤ := by
        rw [shareValueWithWeight_iff]; intro z
        simp only [valueMultiplicity_top, top_add, min_top_right]
        exact_mod_cast alg_rel_poleMultiplicity_eq ha hc hn hA0 hf hg hrel z
      exact subcase21_of_omitted_both ha hb hn hc_excl hf hg hnf hng
        hf0_om hfd_om hg0_om hgd_om hsh_top hrel

end Subcase21

/-! ### Section 3: Characteristic Bound Helper -/

/-- Under the Case 2 algebraic relation with `A ≠ 0`, `characteristic g ⊤` is bounded above by
`characteristic f ⊤` plus a constant. -/
theorem characteristic_sub_characteristic_bounded_of_alg_rel {a b c A : ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0) {n : ℕ} (hn : 3 ≤ n) (hA0 : A ≠ 0) {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g)
    (hrel : ∀ᶠ z in codiscrete ℂ,
      A * (a * f z ^ n + b * f z ^ (n - 1) + c) = a * g z ^ n + b * g z ^ (n - 1) + c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in atTop, characteristic g ⊤ r ≤ characteristic f ⊤ r + C := by
  let F := auxF a b c n f
  let G := auxF a b c n g
  have hF : Meromorphic F := meromorphic_auxF a b c n hf
  have hG : Meromorphic G := meromorphic_auxF a b c n hg
  have hGF : G =ᶠ[codiscrete ℂ] moebiusFun A (1 - A) 0 1 F := by
    filter_upwards [hrel] with z hz
    have hF1 := auxF_sub_one_eq a b hc (n := n) (by omega) f z
    have hG1 := auxF_sub_one_eq a b hc (n := n) (by omega) g z
    rw [polyP_eval] at hF1 hG1
    dsimp only [F, G, moebiusFun_apply]
    rw [zero_mul, zero_add, div_one]
    have hc0 : -c ≠ 0 := neg_ne_zero.mpr hc
    have hmul : G z - 1 = A * (F z - 1) := by
      change auxF a b c n g z - 1 = A * (auxF a b c n f z - 1)
      rw [hF1, hG1]
      calc (a * g z ^ n + b * g z ^ (n - 1) + c) / -c
        _ = (A * (a * f z ^ n + b * f z ^ (n - 1) + c)) / -c := by rw [hz]
        _ = A * ((a * f z ^ n + b * f z ^ (n - 1) + c) / -c) := mul_div_assoc A _ _
    linear_combination hmul
  have hΔ : A * 1 - (1 - A) * 0 ≠ 0 := by simpa using hA0
  obtain ⟨Cm, hCm⟩ := (isBigO_characteristic_sub_characteristic_moebius hF hΔ).bound
  obtain ⟨CF, hCF⟩ := (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hf).bound
  obtain ⟨CG, hCG⟩ := (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hg).bound
  have hev : ∀ᶠ r in atTop, characteristic g ⊤ r ≤
      characteristic f ⊤ r + (Cm + CF + CG) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hCm, hCF, hCG] with r hr1 hmr hFr hGr
    have hcon : characteristic G ⊤ r = characteristic (moebiusFun A (1 - A) 0 1 F) ⊤ r :=
      characteristic_congr_codiscrete hGF (by linarith)
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hmr hFr hGr
    have h1 : -Cm ≤ characteristic F ⊤ r - characteristic (moebiusFun A (1 - A) 0 1 F) ⊤ r :=
      (abs_le.mp hmr).1
    have h2 : characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r ≤ CF := (abs_le.mp hFr).2
    have h3 : -CG ≤ characteristic G ⊤ r - (n : ℝ) * characteristic g ⊤ r := (abs_le.mp hGr).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : (n : ℝ) * characteristic g ⊤ r ≤
        (n : ℝ) * characteristic f ⊤ r + (Cm + CF + CG) := by
      rw [← hcon] at h1
      linarith
    have hdiv_le := div_le_div_of_nonneg_right hmul hn_pos.le
    have hl : (((n : ℝ) * characteristic g ⊤ r) / (n : ℝ)) = characteristic g ⊤ r := by
      field_simp [hn_pos.ne']
    have hr : ((n : ℝ) * characteristic f ⊤ r + (Cm + CF + CG)) / (n : ℝ) =
        characteristic f ⊤ r + (Cm + CF + CG) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hl, hr] at hdiv_le
    exact hdiv_le
  refine ⟨max 0 ((Cm + CF + CG) / (n : ℝ)), le_max_left _ _, hev.mono fun r hr ↦ ?_⟩
  linarith [le_max_right (0 : ℝ) ((Cm + CF + CG) / (n : ℝ))]

end Papers.arxiv_2005_05780

