module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_01670.Decomposition

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Algebra.Ring.Periodic

/-!
# Elliptic Decomposition and Entire-Quotient Theta Decomposition Theorems

This module formalizes in Lean under standard Lean axioms:
1. The classical decomposition formula for doubly periodic meromorphic functions with simple poles
   in terms of $\theta_1'(z - a_k \mid \tau) / \theta_1(z - a_k \mid \tau)$ together with vanishing
   of the total residue sum (`elliptic_decomposition`, `sum_residue_eq_zero_of_elliptic`).
2. General multiplier-sharing entire-quotient decomposition formulas for
   $F(z) / G(z)$ in the elliptic case (`elliptic_quotient_decomposition`), the $\theta_1$
   quasi-periodic case (`theta1_quotient_decomposition_general`, `theta1_quotient_decomposition`),
   and the $\theta_3$ quasi-periodic case (`theta3_quotient_decomposition_general`,
   `theta3_quotient_decomposition`).

## Main declarations

- `Papers.arxiv_2012_01670.elliptic_decomposition_codiscrete`,
  `Papers.arxiv_2012_01670.elliptic_decomposition_finset`,
  `Papers.arxiv_2012_01670.elliptic_decomposition`,
  `Papers.arxiv_2012_01670.sum_residue_eq_zero_of_elliptic_finset`,
  `Papers.arxiv_2012_01670.sum_residue_eq_zero_of_elliptic`: decomposition of doubly periodic
  meromorphic functions with simple poles via $\theta_1'/\theta_1$ and residue-sum vanishing.
- `Papers.arxiv_2012_01670.elliptic_quotient_decomposition_finset`,
  `Papers.arxiv_2012_01670.elliptic_quotient_decomposition`: decomposition of an elliptic ratio
  $F(z) / G(z)$ of entire functions sharing nonzero quasi-period multipliers.
- `Papers.arxiv_2012_01670.theta1_quotient_decomposition_general`,
  `Papers.arxiv_2012_01670.theta1_quotient_decomposition_finset`,
  `Papers.arxiv_2012_01670.theta1_quotient_decomposition`: general and canonical-multiplier forms
  of the $\theta_1$-quotient identity for $F(z) \theta_1(y \mid \tau) / (\theta_1'(0 \mid \tau)
  G(z))$.
- `Papers.arxiv_2012_01670.theta3_quotient_decomposition_general`,
  `Papers.arxiv_2012_01670.theta3_quotient_decomposition_finset`,
  `Papers.arxiv_2012_01670.theta3_quotient_decomposition`: general and canonical-multiplier forms
  of the $\theta_3$-quotient identity for $F(z) \theta_3(y \mid \tau) / (\theta_1'(0 \mid \tau)
  G(z))$.

## Source correspondence

- `main.tex`, Sections 1, 2, and 5:
  - Theorem (, , lines 666--688):
    `elliptic_decomposition_codiscrete`, `elliptic_decomposition_finset`, `elliptic_decomposition`,
    `sum_residue_eq_zero_of_elliptic_finset`, `sum_residue_eq_zero_of_elliptic`.
  - Theorem (, , ,
    , lines 218--233 and 325--336): `theta1_quotient_decomposition_general`,
    `theta1_quotient_decomposition_finset`, `theta1_quotient_decomposition`.
  - Theorem (, , ,
    , lines 235--250 and 337--339): `theta3_quotient_decomposition_general`,
    `theta3_quotient_decomposition_finset`, `theta3_quotient_decomposition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Elliptic Decomposition and Residue-Sum Vanishing -/

private lemma logDeriv_theta1_add_pi (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun u ↦ theta1 u τ) (w + Real.pi) / theta1 (w + Real.pi) τ =
      deriv (fun u ↦ theta1 u τ) w / theta1 w τ := by
  rw [deriv_theta1_add_pi w hτ, theta1_add_pi w hτ, neg_div_neg_eq]

private lemma logDeriv_theta1_add_pi_mul_tau {w τ : ℂ} (hτ : 0 < τ.im)
    (hw : w ∉ periodLattice τ) :
    deriv (fun u ↦ theta1 u τ) (w + Real.pi * τ) / theta1 (w + Real.pi * τ) τ =
      deriv (fun u ↦ theta1 u τ) w / theta1 w τ - 2 * Complex.I := by
  have hθ : theta1 w τ ≠ 0 := mt (theta1_eq_zero_iff w hτ).mp hw
  have hfac : -qPow τ (-1 / 2) * Complex.exp (-2 * Complex.I * w) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  rw [deriv_theta1_add_pi_mul_tau w hτ, theta1_add_pi_mul_tau w hτ,
    mul_div_mul_left _ _ hfac, sub_div, mul_div_cancel_right₀ _ hθ]

private lemma elliptic_decomposition_aux {f : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi))
    (htau : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi * τ)) :
    (∃ C : ℂ,
      (f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦
        C + ∑ a ∈ P, TauCeti.Contour.residue f a *
          (deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ)) ∧
      ∀ z : ℂ, AnalyticAt ℂ f z →
        f z = C + ∑ a ∈ P, TauCeti.Contour.residue f a *
          (deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ)) ∧
      ∑ a ∈ P, TauCeti.Contour.residue f a = 0 := by
  let L : ℂ → ℂ := fun w ↦ deriv (fun u ↦ theta1 u τ) w / theta1 w τ
  have hL_an1 : ∀ a w : ℂ, AnalyticAt ℂ (fun z ↦ deriv (fun u ↦ theta1 u τ) (z - a)) w :=
    fun a w ↦ (((differentiable_theta1 hτ).deriv).comp
      (differentiable_id.sub (differentiable_const a))).analyticAt w
  have hL_mero : ∀ a w : ℂ, MeromorphicAt (fun z ↦ L (z - a)) w := fun a w ↦
    (hL_an1 a w).meromorphicAt.div (analyticAt_theta1_sub a w hτ).meromorphicAt
  have hL_an : ∀ {a w : ℂ}, ¬ ModPeriodEquiv τ w a → AnalyticAt ℂ (fun z ↦ L (z - a)) w := by
    intro a w hwa
    have hwa_ne : theta1 (w - a) τ ≠ 0 := by
      intro h0
      exact hwa (ModPeriodEquiv_iff.mpr ((theta1_eq_zero_iff (w - a) hτ).mp h0))
    exact (hL_an1 a w).div (analyticAt_theta1_sub a w hτ) hwa_ne
  have hL_ord_ge : ∀ a w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ L (z - a)) w := by
    intro a w
    by_cases hwa : ModPeriodEquiv τ w a
    · have h1 := hL_an1 a w
      have h2 := analyticAt_theta1_sub a w hτ
      have h2_0 : theta1 (w - a) τ = 0 :=
        (theta1_eq_zero_iff (w - a) hτ).mpr (ModPeriodEquiv_iff.mp hwa)
      have hd2_ne : deriv (fun z ↦ theta1 (z - a) τ) w ≠ 0 := by
        rw [(hasDerivAt_theta1_sub a w hτ).deriv]
        exact deriv_theta1_ne_zero_of_mem_periodLattice hτ (ModPeriodEquiv_iff.mp hwa)
      rw [show (fun z ↦ L (z - a)) =
          fun z ↦ deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ from rfl,
        TauCeti.Contour.meromorphicOrderAt_div_of_zero_deriv_ne_zero h1.meromorphicAt h2 h2_0
          hd2_ne]
      have h1_nn : 0 ≤ meromorphicOrderAt (fun z ↦ deriv (fun u ↦ theta1 u τ) (z - a)) w :=
        h1.meromorphicOrderAt_nonneg
      rcases eq_or_ne (meromorphicOrderAt (fun z ↦ deriv (fun u ↦ theta1 u τ) (z - a)) w) ⊤ with
          htop | hntop
      · simp [htop]
      · lift meromorphicOrderAt (fun z ↦ deriv (fun u ↦ theta1 u τ) (z - a)) w to ℤ using hntop
            with k hk
        have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ h1_nn : (0 : WithTop ℤ) ≤ k)
        change ((-1 : ℤ) : WithTop ℤ) ≤ ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ))
        have hsub : ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ)) = (((k - 1 : ℤ) : WithTop ℤ)) :=
          rfl
        rw [hsub, WithTop.coe_le_coe]
        omega
    · exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) (hL_an hwa).meromorphicOrderAt_nonneg
  have hL_res : ∀ a : ℂ, TauCeti.Contour.residue (fun z ↦ L (z - a)) a = 1 := by
    intro a
    have h1 := hL_an1 a a
    have h2 := analyticAt_theta1_sub a a hτ
    have hd2_ne : deriv (fun z ↦ theta1 (z - a) τ) a ≠ 0 := by
      rw [(hasDerivAt_theta1_sub a a hτ).deriv]
      simpa using deriv_theta1_zero_ne_zero hτ
    rw [show (fun z ↦ L (z - a)) =
        fun z ↦ deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ from rfl,
      TauCeti.Contour.residue_div_of_zero_deriv_ne_zero h1 h2 (by simp) hd2_ne,
      (hasDerivAt_theta1_sub a a hτ).deriv]
    simp only [sub_self]
    exact div_self (deriv_theta1_zero_ne_zero hτ)
  let g : ℂ → ℂ := fun z ↦ ∑ a ∈ P, TauCeti.Contour.residue f a * L (z - a)
  let R : ℂ := ∑ a ∈ P, TauCeti.Contour.residue f a
  have hg_mero : MeromorphicOn g Set.univ := fun w _ ↦
    MeromorphicAt.fun_sum fun a _ ↦ analyticAt_const.meromorphicAt.mul (hL_mero a w)
  have hg_pi : ∀ z : ℂ, g (z + Real.pi) = g z := fun z ↦ by
    dsimp only [g, L]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show z + Real.pi - a = (z - a) + Real.pi by ring, logDeriv_theta1_add_pi _ hτ]
  have hg_tau_ne : ∀ z₀ : ℂ, g =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
      fun z ↦ g (z + Real.pi * τ) + 2 * Complex.I * R := by
    intro z₀
    have hmem : ∀ a ∈ P, ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, ¬ ModPeriodEquiv τ z a := by
      intro a _
      have hmero : MeromorphicAt (fun z ↦ theta1 (z - a) τ) z₀ :=
        (analyticAt_theta1_sub a z₀ hτ).meromorphicAt
      have hne_top : meromorphicOrderAt (fun z ↦ theta1 (z - a) τ) z₀ ≠ ⊤ := by
        intro htop
        rw [meromorphicOrderAt_eq_top_iff] at htop
        have han : AnalyticOnNhd ℂ (fun z ↦ theta1 (z - a) τ) Set.univ := fun z _ ↦
          analyticAt_theta1_sub a z hτ
        have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
          (Set.mem_univ z₀) htop.frequently (Set.mem_univ (a + Real.pi / 2))
        have hnz : theta1 (a + Real.pi / 2 - a) τ ≠ 0 := by
          rw [show a + Real.pi / 2 - a = 0 + Real.pi / 2 by ring,
            theta1_add_pi_div_two_all 0 τ]
          exact theta2_zero_ne_zero hτ
        exact hnz hzero
      have hev := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmero).mp hne_top
      filter_upwards [hev] with z hz hmod
      exact hz ((theta1_eq_zero_iff (z - a) hτ).mpr (ModPeriodEquiv_iff.mp hmod))
    have hall : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, ∀ a ∈ P, ¬ ModPeriodEquiv τ z a :=
      (Filter.eventually_all_finset P).mpr hmem
    filter_upwards [hall] with z hz
    dsimp only [g, R, L]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [show z + Real.pi * τ - a = (z - a) + Real.pi * τ by ring,
      logDeriv_theta1_add_pi_mul_tau hτ (ModPeriodEquiv_iff.not.mp (hz a ha))]
    ring
  let d : ℂ → ℂ := f - g
  have hd_mero : MeromorphicOn d Set.univ := hf_mero.sub hg_mero
  have hd_pi : ∀ z₀ : ℂ, d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * d (z + Real.pi) + 0 := fun z₀ ↦ by
    filter_upwards [eventuallyEq_nhdsNE_of_codiscreteWithin hpi z₀] with z hz
    simp only [d, Pi.sub_apply, hz, hg_pi z, one_mul, add_zero]
  have hd_tau : ∀ z₀ : ℂ,
      d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * d (z + Real.pi * τ) - 2 * Complex.I * R := by
    intro z₀
    filter_upwards [eventuallyEq_nhdsNE_of_codiscreteWithin htau z₀, hg_tau_ne z₀] with z hfz hgz
    simp only [d, Pi.sub_apply]
    linear_combination hfz - hgz
  have hd_tau' : ∀ z₀ : ℂ,
      d =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * d (z + Real.pi * τ) + (-2 * Complex.I * R) := by
    intro z₀
    filter_upwards [hd_tau z₀] with z hz
    linear_combination hz
  have hd_ord_P : ∀ a ∈ P, 0 ≤ meromorphicOrderAt d a := by
    intro a ha
    have hF_mero : ∀ b ∈ P, MeromorphicAt (fun z ↦ TauCeti.Contour.residue f b * L (z - b)) a :=
      fun b _ ↦ analyticAt_const.meromorphicAt.mul (hL_mero b a)
    have hF_ord : ∀ b ∈ P, (-1 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ TauCeti.Contour.residue f b * L (z - b)) a := fun b _ ↦ by
      have h1 : (0 : WithTop ℤ) ≤
          meromorphicOrderAt (fun _ : ℂ ↦ TauCeti.Contour.residue f b) a :=
        analyticAt_const.meromorphicOrderAt_nonneg
      have hc_mero : MeromorphicAt (fun _ : ℂ ↦ TauCeti.Contour.residue f b) a :=
        analyticAt_const.meromorphicAt
      have hm := meromorphicOrderAt_mul hc_mero (hL_mero b a)
      have hadd := (show (-1 : WithTop ℤ) ≤ 0 + -1 by decide).trans (add_le_add h1 (hL_ord_ge b a))
      exact hadd.trans (le_of_eq hm.symm)
    have hg_ord_a : (-1 : WithTop ℤ) ≤ meromorphicOrderAt g a :=
      meromorphicOrderAt_sum_ge P (fun b z ↦ TauCeti.Contour.residue f b * L (z - b)) a
        (by decide) hF_mero hF_ord
    have hd_ord_a : (-1 : WithTop ℤ) ≤ meromorphicOrderAt d a := by
      have hneg : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (-g) a := by
        rw [← meromorphicOrderAt_neg]
        exact hg_ord_a
      exact (le_min (hf_poles a) hneg).trans
        (meromorphicOrderAt_add (hf_mero a (Set.mem_univ a)) (hg_mero a (Set.mem_univ a)).neg)
    have hg_res_a : TauCeti.Contour.residue g a = TauCeti.Contour.residue f a := by
      have hsum_fn : g = ∑ b ∈ P, fun z ↦ TauCeti.Contour.residue f b * L (z - b) := by
        ext z; simp [g]
      rw [hsum_fn, TauCeti.Contour.residue_sum P hF_mero]
      rw [Finset.sum_eq_single a]
      · rw [TauCeti.Contour.residue_const_mul, hL_res a, mul_one]
      · intro b hb hba
        have han : AnalyticAt ℂ (fun z ↦ TauCeti.Contour.residue f b * L (z - b)) a :=
          analyticAt_const.mul (hL_an (hP.2.1 ha hb hba.symm))
        exact TauCeti.Contour.residue_eq_zero_of_analyticAt han
      · intro ha'; exact absurd ha ha'
    have hd_res_a : TauCeti.Contour.residue d a = 0 := by
      dsimp only [d]
      rw [TauCeti.Contour.residue_sub (hf_mero a (Set.mem_univ a)) (hg_mero a (Set.mem_univ a)),
        hg_res_a, sub_self]
    exact meromorphicOrderAt_nonneg_of_residue_eq_zero (hd_mero a (Set.mem_univ a))
      hd_ord_a hd_res_a
  have hd_ord_all : ∀ w : ℂ, 0 ≤ meromorphicOrderAt d w := by
    intro w
    by_cases hw_f : meromorphicOrderAt f w < 0
    · obtain ⟨a, ha, hwa⟩ := hP.2.2 w hw_f
      exact meromorphicOrderAt_nonneg_of_modPeriodEquiv hd_mero one_ne_zero one_ne_zero
        hd_pi hd_tau' hwa (hd_ord_P a ha)
    · push Not at hw_f
      have hg_ord_w : 0 ≤ meromorphicOrderAt g w := by
        have hF_mero : ∀ b ∈ P,
            MeromorphicAt (fun z ↦ TauCeti.Contour.residue f b * L (z - b)) w := fun b _ ↦
          analyticAt_const.meromorphicAt.mul (hL_mero b w)
        refine meromorphicOrderAt_sum_ge P (fun b z ↦ TauCeti.Contour.residue f b * L (z - b)) w
          le_rfl hF_mero fun b hb ↦ ?_
        have hnot : ¬ ModPeriodEquiv τ w b := by
          intro hwb
          have hpi_f : ∀ z₀ : ℂ,
              f =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * f (z + Real.pi) + 0 := fun z₀ ↦ by
            simpa using eventuallyEq_nhdsNE_of_codiscreteWithin hpi z₀
          have htau_f : ∀ z₀ : ℂ,
              f =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ 1 * f (z + Real.pi * τ) + 0 := fun z₀ ↦ by
            simpa using eventuallyEq_nhdsNE_of_codiscreteWithin htau z₀
          have hnn : 0 ≤ meromorphicOrderAt f b :=
            meromorphicOrderAt_nonneg_of_modPeriodEquiv hf_mero one_ne_zero one_ne_zero
              hpi_f htau_f ((equivalence_modPeriodEquiv τ).symm hwb) hw_f
          exact hnn.not_gt (hP.1 b hb)
        exact (analyticAt_const.mul (hL_an hnot)).meromorphicOrderAt_nonneg
      have hneg : 0 ≤ meromorphicOrderAt (-g) w := by
        rw [← meromorphicOrderAt_neg]
        exact hg_ord_w
      exact (le_min hw_f hneg).trans
        (meromorphicOrderAt_add (hf_mero w (Set.mem_univ w)) (hg_mero w (Set.mem_univ w)).neg)
  let r : ℂ → ℂ := toMeromorphicNFOn d Set.univ
  have hr_diff : Differentiable ℂ r :=
    differentiable_toMeromorphicNFOn_of_order_nonneg hd_mero hd_ord_all
  have hr_pi : ∀ z : ℂ, r z = r (z + Real.pi) := fun z ↦ by
    simpa [one_mul, add_zero] using toMeromorphicNFOn_shift_affine hd_mero hr_diff hd_pi z
  have hr_tau : ∀ z : ℂ, r z = r (z + Real.pi * τ) - 2 * Complex.I * R := fun z ↦ by
    have hs := toMeromorphicNFOn_shift_affine hd_mero hr_diff hd_tau' z
    linear_combination hs
  have hr'_per_pi : Function.Periodic (deriv r) Real.pi := fun z ↦ by
    have hadd : HasDerivAt (fun w : ℂ ↦ w + (Real.pi : ℂ)) 1 z := by
      simpa using (hasDerivAt_id z).add_const (Real.pi : ℂ)
    have h1 : HasDerivAt (fun w ↦ r (w + Real.pi)) (deriv r (z + Real.pi)) z := by
      simpa only [Function.comp_def, mul_one] using
        (hr_diff (z + Real.pi)).hasDerivAt.comp z hadd
    have h2 : HasDerivAt (fun w ↦ r (w + Real.pi)) (deriv r z) z :=
      (hr_diff z).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ (hr_pi w).symm)
    exact h1.unique h2
  have hr'_per_tau : Function.Periodic (deriv r) (Real.pi * τ) := fun z ↦ by
    have hadd : HasDerivAt (fun w : ℂ ↦ w + Real.pi * τ) 1 z := by
      simpa using (hasDerivAt_id z).add_const (Real.pi * τ)
    have h1 : HasDerivAt (fun w ↦ r (w + Real.pi * τ)) (deriv r (z + Real.pi * τ)) z := by
      simpa only [Function.comp_def, mul_one] using
        (hr_diff (z + Real.pi * τ)).hasDerivAt.comp z hadd
    have h2 : HasDerivAt (fun w ↦ r (w + Real.pi * τ)) (deriv r z) z := by
      have hd_shift := (hr_diff z).hasDerivAt.add_const (2 * Complex.I * R)
      refine hd_shift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      linear_combination -(hr_tau w)
    exact h1.unique h2
  have hr'_diff : Differentiable ℂ (deriv r) := fun z ↦
    (hr_diff.analyticAt z).deriv.differentiableAt
  have hr'_per_lat : ∀ w ∈ (piPeriodPair τ hτ).lattice, Function.Periodic (deriv r) w := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [piPeriodPair_ω₁, piPeriodPair_ω₂]
    exact hr'_per_tau.int_mul_add_int_mul hr'_per_pi m n
  have hr'_bdd : Bornology.IsBounded (Set.range (deriv r)) :=
    (IsZLattice.isCompact_range_of_periodic (piPeriodPair τ hτ).lattice (deriv r)
      hr'_diff.continuous fun z w hw ↦ hr'_per_lat w hw z).isBounded
  have hr'_const : ∀ z : ℂ, deriv r z = deriv r 0 := fun z ↦
    hr'_diff.apply_eq_apply_of_bounded hr'_bdd z 0
  have hr_lin : ∀ z : ℂ, r z = r 0 + deriv r 0 * z := fun z ↦ by
    let h : ℂ → ℂ := fun w ↦ r w - (r 0 + deriv r 0 * w)
    have hh_diff : Differentiable ℂ h :=
      hr_diff.sub ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))
    have hh_deriv : ∀ w : ℂ, deriv h w = 0 := fun w ↦ by
      have hd : HasDerivAt (fun u ↦ r u - (r 0 + deriv r 0 * u)) (deriv r w - deriv r 0) w := by
        have hd1 := (hr_diff w).hasDerivAt
        have hd2 : HasDerivAt (fun u : ℂ ↦ r 0 + deriv r 0 * u) (deriv r 0) w := by
          simpa using ((hasDerivAt_id w).const_mul (deriv r 0)).const_add (r 0)
        exact hd1.sub hd2
      rw [show h = fun u ↦ r u - (r 0 + deriv r 0 * u) from rfl, hd.deriv, hr'_const w, sub_self]
    have hconst := is_const_of_deriv_eq_zero hh_diff hh_deriv z 0
    simp only [h, mul_zero, add_zero, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  have hslope_zero : deriv r 0 = 0 := by
    have hpi0 := hr_pi 0
    rw [hr_lin 0, hr_lin (0 + Real.pi)] at hpi0
    have hmul : deriv r 0 * (Real.pi : ℂ) = 0 := by linear_combination -hpi0
    exact (mul_eq_zero.mp hmul).resolve_right (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hr_const : ∀ z : ℂ, r z = r 0 := fun z ↦ by
    rw [hr_lin z, hslope_zero, zero_mul, add_zero]
  have hR_zero : R = 0 := by
    have htau0 := hr_tau 0
    rw [hr_const 0, hr_const (0 + Real.pi * τ)] at htau0
    have hmul : 2 * Complex.I * R = 0 := by linear_combination htau0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  let C : ℂ := r 0
  have hsub_zero : ∀ z : ℂ, toMeromorphicNFOn (f - (fun w ↦ C + g w)) Set.univ z = 0 := by
    intro z
    have hgC_mero : MeromorphicOn (fun _ : ℂ ↦ C) Set.univ := fun w _ ↦
      analyticAt_const.meromorphicAt
    have hd_all_an : ∀ w : ℂ, r w = C := hr_const
    have h1 : r =ᶠ[nhdsWithin z {z}ᶜ] d :=
      hd_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)
    have h2 : toMeromorphicNFOn (f - fun w ↦ C + g w) Set.univ =ᶠ[nhdsWithin z {z}ᶜ]
        f - fun w ↦ C + g w :=
      (hf_mero.sub (hgC_mero.add hg_mero)).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)
    have heq_nhdsNE : toMeromorphicNFOn (f - fun w ↦ C + g w) Set.univ =ᶠ[nhdsWithin z {z}ᶜ]
        fun _ ↦ 0 := by
      filter_upwards [h1, h2] with w hw1 hw2
      rw [hw2, Pi.sub_apply, ← hd_all_an w, hw1]
      dsimp only [d]; simp only [Pi.sub_apply]; ring
    have hnf_0 : MeromorphicNFAt (toMeromorphicNFOn (f - fun w ↦ C + g w) Set.univ) z :=
      meromorphicNFOn_toMeromorphicNFOn _ Set.univ (Set.mem_univ z)
    have heq_nhds : toMeromorphicNFOn (f - fun w ↦ C + g w) Set.univ =ᶠ[nhds z] fun _ ↦ 0 :=
      (hnf_0.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds analyticAt_const.meromorphicNFAt).mp
        heq_nhdsNE
    exact heq_nhds.eq_of_nhds
  obtain ⟨hcod, hpt⟩ := eq_of_toMeromorphicNFOn_eq_zero hf_mero
    (fun w _ ↦ analyticAt_const.meromorphicAt.add (hg_mero w (Set.mem_univ w))) hsub_zero
  refine ⟨⟨C, hcod, fun z hz ↦ hpt z hz ?_⟩, hR_zero⟩
  refine analyticAt_const.add
    (Finset.analyticAt_fun_sum P fun a ha ↦ analyticAt_const.mul (hL_an ?_))
  exact not_modPeriodEquiv_of_analyticAt hf_mero hP one_ne_zero one_ne_zero
    (by simpa using hpi) (by simpa using htau) hz ha

/-- Codiscrete-functional-equation form of the elliptic decomposition theorem: a doubly
periodic meromorphic function $f$ on $\mathbb{C}$ with only simple poles and complete
$\Lambda$-inequivalent pole set `P` differs codiscretely and at every point of analyticity from
$\sum_{a \in P} \mathrm{res}(f; a)\,\frac{\theta_1'(z - a \mid \tau)}{\theta_1(z - a \mid \tau)}$
by a constant $C$. -/
theorem elliptic_decomposition_codiscrete {f : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi))
    (htau : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi * τ)) :
    ∃ C : ℂ,
      (f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦
        C + ∑ a ∈ P, TauCeti.Contour.residue f a *
          (deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ)) ∧
      ∀ z : ℂ, AnalyticAt ℂ f z →
        f z = C + ∑ a ∈ P, TauCeti.Contour.residue f a *
          (deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ) :=
  (elliptic_decomposition_aux hτ hf_mero hf_poles hP hpi htau).1

/-- `Finset`-indexed form of the elliptic decomposition theorem. -/
theorem elliptic_decomposition_finset {f : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : ∀ z : ℂ, f z = f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = f (z + Real.pi * τ)) :
    ∃ C : ℂ, ∀ z : ℂ, AnalyticAt ℂ f z →
      f z = C + ∑ a ∈ P, TauCeti.Contour.residue f a *
        (deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ) := by
  obtain ⟨C, _, hpt⟩ := elliptic_decomposition_codiscrete hτ hf_mero hf_poles hP
    (Filter.Eventually.of_forall hpi) (Filter.Eventually.of_forall htau)
  exact ⟨C, hpt⟩

/-- `Fin n`-indexed form of the elliptic decomposition theorem: for a doubly periodic meromorphic
function $f$ on $\mathbb{C}$ with periods $\pi$ and $\pi\tau$, only simple poles, and complete
$\Lambda$-inequivalent pole family `a : Fin n → ℂ`, there exists a constant $C$ such that
$f(z) = C + \sum_{k=1}^n \mathrm{res}(f; a_k)\,\frac{\theta_1'(z - a_k \mid \tau)}
{\theta_1(z - a_k \mid \tau)}$ at every point of analyticity. -/
theorem elliptic_decomposition {f : ℂ → ℂ} {τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (ha : IsCompleteModPeriodPoleFamily τ f a)
    (hpi : ∀ z : ℂ, f z = f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = f (z + Real.pi * τ)) :
    ∃ C : ℂ, ∀ z : ℂ, AnalyticAt ℂ f z →
      f z = C + ∑ k : Fin n, TauCeti.Contour.residue f (a k) *
        (deriv (fun u ↦ theta1 u τ) (z - a k) / theta1 (z - a k) τ) := by
  obtain ⟨C, hpt⟩ := elliptic_decomposition_finset hτ hf_mero hf_poles ha.isCompleteModPeriodPoleSet
    hpi htau
  refine ⟨C, fun z hz ↦ ?_⟩
  rw [hpt z hz]
  congr 1
  exact Finset.sum_map Finset.univ ⟨a, ha.injective⟩
    (fun x ↦ TauCeti.Contour.residue f x * (deriv (fun u ↦ theta1 u τ) (z - x) / theta1 (z - x) τ))

/-- Codiscrete-functional-equation form of total residue-sum vanishing for elliptic functions. -/
theorem sum_residue_eq_zero_of_elliptic_codiscrete {f : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi))
    (htau : f =ᶠ[Filter.codiscreteWithin Set.univ] fun z ↦ f (z + Real.pi * τ)) :
    ∑ a ∈ P, TauCeti.Contour.residue f a = 0 :=
  (elliptic_decomposition_aux hτ hf_mero hf_poles hP hpi htau).2

/-- **Vanishing of the total residue sum** (`Finset` form): for a doubly periodic meromorphic
function $f$ on $\mathbb{C}$ with only simple poles and complete $\Lambda$-inequivalent pole set
`P`, $\sum_{a \in P} \mathrm{res}(f; a) = 0$. -/
theorem sum_residue_eq_zero_of_elliptic_finset {f : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (hP : IsCompleteModPeriodPoleSet τ f P)
    (hpi : ∀ z : ℂ, f z = f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = f (z + Real.pi * τ)) :
    ∑ a ∈ P, TauCeti.Contour.residue f a = 0 :=
  sum_residue_eq_zero_of_elliptic_codiscrete hτ hf_mero hf_poles hP
    (Filter.Eventually.of_forall hpi) (Filter.Eventually.of_forall htau)

/-- **Vanishing of the total residue sum** (`Fin n` form): for a doubly periodic meromorphic
function $f$ on $\mathbb{C}$ with periods $\pi$ and $\pi\tau$, only simple poles, and complete
$\Lambda$-inequivalent pole family `a : Fin n → ℂ`, $\sum_{k=1}^n \mathrm{res}(f; a_k) = 0$. -/
theorem sum_residue_eq_zero_of_elliptic {f : ℂ → ℂ} {τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hf_mero : MeromorphicOn f Set.univ)
    (hf_poles : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (ha : IsCompleteModPeriodPoleFamily τ f a)
    (hpi : ∀ z : ℂ, f z = f (z + Real.pi))
    (htau : ∀ z : ℂ, f z = f (z + Real.pi * τ)) :
    ∑ k : Fin n, TauCeti.Contour.residue f (a k) = 0 := by
  have hs := sum_residue_eq_zero_of_elliptic_finset hτ hf_mero hf_poles
    ha.isCompleteModPeriodPoleSet hpi htau
  rwa [Finset.sum_map] at hs

/-! ### 2. Entire-Quotient Pole Set, Simple-Pole Order, and Residue Machinery -/

private lemma eq_zero_iff_of_modPeriodEquiv {F : ℂ → ℂ} {τ : ℂ}
    {c₁ : ℂ} {d : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hd : ∀ z : ℂ, d z ≠ 0)
    (hpi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (htau : ∀ z : ℂ, F z = d z * F (z + Real.pi * τ))
    {w a : ℂ} (hwa : ModPeriodEquiv τ w a) :
    F w = 0 ↔ F a = 0 := by
  have step_pi : ∀ (z : ℂ) (m : ℤ), F (z + (m : ℂ) * Real.pi) = 0 ↔ F z = 0 := by
    intro z m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * Real.pi =
          (z + ((k : ℤ) : ℂ) * Real.pi) + Real.pi by push_cast; ring,
        ← mul_eq_zero_iff_left hc₁, ← hpi, ih]
    | pred k ih =>
      set m' : ℤ := -(k : ℤ) - 1
      have hm1 : (z + (m' : ℂ) * Real.pi) + Real.pi = z + ((-(k : ℤ) : ℤ) : ℂ) * Real.pi := by
        dsimp [m']; push_cast; ring
      rw [hpi (z + (m' : ℂ) * Real.pi), hm1, mul_eq_zero_iff_left hc₁, ih]
  have step_tau : ∀ (z : ℂ) (n : ℤ), F (z + (n : ℂ) * (Real.pi * τ)) = 0 ↔ F z = 0 := by
    intro z n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * τ) =
          (z + ((k : ℤ) : ℂ) * (Real.pi * τ)) + Real.pi * τ by push_cast; ring,
        ← mul_eq_zero_iff_left (hd _), ← htau, ih]
    | pred k ih =>
      set n' : ℤ := -(k : ℤ) - 1
      have hn1 : (z + (n' : ℂ) * (Real.pi * τ)) + Real.pi * τ =
          z + ((-(k : ℤ) : ℤ) : ℂ) * (Real.pi * τ) := by
        dsimp [n']; push_cast; ring
      rw [htau (z + (n' : ℂ) * (Real.pi * τ)), hn1, mul_eq_zero_iff_left (hd _), ih]
  rw [ModPeriodEquiv_iff, mem_periodLattice_iff] at hwa
  obtain ⟨m, n, hmn⟩ := hwa
  have hw_eq : w = (a + (m : ℂ) * Real.pi) + (n : ℂ) * (Real.pi * τ) := by
    linear_combination hmn
  rw [hw_eq, step_tau, step_pi]

private lemma meromorphic_quotient_poles_and_residues {F G : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (hP : IsCompleteModPeriodZeroSet τ G P)
    {c₁ : ℂ} {d : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hd : ∀ z : ℂ, d z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = d z * F (z + Real.pi * τ)) :
    MeromorphicOn (fun z ↦ F z / G z) Set.univ ∧
      (∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ F z / G z) w) ∧
      (∀ a ∈ P, TauCeti.Contour.residue (fun z ↦ F z / G z) a = F a / deriv G a) ∧
      ∃ P' : Finset ℂ, P' ⊆ P ∧ (∀ a ∈ P, a ∉ P' → F a = 0) ∧
        IsCompleteModPeriodPoleSet τ (fun z ↦ F z / G z) P' := by
  classical
  let f : ℂ → ℂ := fun z ↦ F z / G z
  have hf_mero : MeromorphicOn f Set.univ := fun w _ ↦
    (hF.analyticAt w).meromorphicAt.div (hG.analyticAt w).meromorphicAt
  have hf_pole_iff : ∀ w : ℂ,
      ((-1 : WithTop ℤ) ≤ meromorphicOrderAt f w) ∧
        (meromorphicOrderAt f w < 0 ↔ G w = 0 ∧ F w ≠ 0) := by
    intro w
    by_cases hGw : G w = 0
    · have hdGw : deriv G w ≠ 0 := hG_simple w hGw
      by_cases hFw : F w = 0
      · have hord := TauCeti.Contour.meromorphicOrderAt_div_of_zero_deriv_ne_zero
          (hF.analyticAt w).meromorphicAt (hG.analyticAt w) hGw hdGw
        have hF_pos : (1 : WithTop ℤ) ≤ meromorphicOrderAt F w := by
          rw [(hF.analyticAt w).meromorphicOrderAt_eq]
          have han_ne : analyticOrderAt F w ≠ 0 :=
            mt (hF.analyticAt w).analyticOrderAt_eq_zero.mp (not_not.mpr hFw)
          rcases eq_or_ne (analyticOrderAt F w) ⊤ with htop | hntop
          · simp [htop]
          · lift analyticOrderAt F w to ℕ using hntop with k hk
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ han_ne (by simp [hk0])
            simpa using hk1
        have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt f w := by
          dsimp only [f]
          rw [hord]
          rcases eq_or_ne (meromorphicOrderAt F w) ⊤ with htop | hntop
          · simp [htop]
          · lift meromorphicOrderAt F w to ℤ using hntop with k hk
            have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hF_pos : (1 : WithTop ℤ) ≤ k)
            change (0 : WithTop ℤ) ≤ ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ))
            have hsub : ((k : WithTop ℤ) - ((1 : ℤ) : WithTop ℤ)) = (((k - 1 : ℤ) : WithTop ℤ)) :=
              rfl
            rw [hsub, ← WithTop.coe_zero, WithTop.coe_le_coe]
            omega
        exact ⟨le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hnn,
          ⟨fun hlt ↦ absurd hlt hnn.not_gt, fun ⟨_, hne⟩ ↦ absurd hFw hne⟩⟩
      · have hneg1 : meromorphicOrderAt f w = -1 :=
          TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one (hF.analyticAt w) hFw
            (hG.analyticAt w) hGw hdGw
        exact ⟨hneg1.symm ▸ le_rfl,
          ⟨fun _ ↦ ⟨hGw, hFw⟩, fun _ ↦ by rw [hneg1]; decide⟩⟩
    · have han : AnalyticAt ℂ f w := (hF.analyticAt w).div (hG.analyticAt w) hGw
      have hnn := han.meromorphicOrderAt_nonneg
      exact ⟨le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hnn,
        ⟨fun hlt ↦ absurd hlt hnn.not_gt, fun ⟨h0, _⟩ ↦ absurd h0 hGw⟩⟩
  have hres : ∀ a ∈ P, TauCeti.Contour.residue f a = F a / deriv G a := fun a ha ↦
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hF.analyticAt a) (hG.analyticAt a)
      (hP.1 a ha) (hG_simple a (hP.1 a ha))
  let P' : Finset ℂ := P.filter fun a ↦ F a ≠ 0
  refine ⟨hf_mero, fun w ↦ (hf_pole_iff w).1, hres, P', Finset.filter_subset _ _,
    fun a ha hna ↦ by simpa [P', ha] using hna, ?_⟩
  refine ⟨fun a ha ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · obtain ⟨haP, hFa⟩ := Finset.mem_filter.mp ha
    exact (hf_pole_iff a).2.mpr ⟨hP.1 a haP, hFa⟩
  · exact hP.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  · obtain ⟨hGw, hFw⟩ := (hf_pole_iff w).2.mp hw
    obtain ⟨a, haP, hwa⟩ := hP.2.2 w hGw
    have hFa : F a ≠ 0 := fun h0 ↦ hFw ((eq_zero_iff_of_modPeriodEquiv hc₁ hd hF_pi hF_tau hwa).mpr
      h0)
    exact ⟨a, Finset.mem_filter.mpr ⟨haP, hFa⟩, hwa⟩

/-! ### 3. Elliptic Entire-Quotient Decomposition -/

/-- `Finset` form of the elliptic decomposition for a ratio $F(z) / G(z)$ of entire functions
sharing nonzero quasi-period multipliers $c_1$ (under $+\pi$) and $c_2(z)$ (under $+\pi\tau$),
where $G$ has only simple zeros and `P` is a complete $\Lambda$-inequivalent zero set of $G$. -/
theorem elliptic_quotient_decomposition_finset {F G : ℂ → ℂ} {τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = c₂ z * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = c₁ * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z = c₂ z * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (hP : IsCompleteModPeriodZeroSet τ G P) :
    (∃ C : ℂ, ∀ z : ℂ, G z ≠ 0 →
      F z / G z = C + ∑ a ∈ P, (F a / deriv G a) *
        (deriv (fun u ↦ theta1 u τ) (z - a) / theta1 (z - a) τ)) ∧
      ∑ a ∈ P, F a / deriv G a = 0 := by
  obtain ⟨hf_mero, hf_poles, hres, P', hP'_sub, hP'_zero, hP'_pole⟩ :=
    meromorphic_quotient_poles_and_residues hF hG hG_simple hP hc₁ hc₂ hF_pi hF_tau
  let f : ℂ → ℂ := fun z ↦ F z / G z
  have hf_pi : ∀ z : ℂ, f z = f (z + Real.pi) := fun z ↦ by
    dsimp only [f]
    rw [hF_pi z, hG_pi z, mul_div_mul_left _ _ hc₁]
  have hf_tau : ∀ z : ℂ, f z = f (z + Real.pi * τ) := fun z ↦ by
    dsimp only [f]
    rw [hF_tau z, hG_tau z, mul_div_mul_left _ _ (hc₂ z)]
  obtain ⟨C, hpt⟩ := elliptic_decomposition_finset hτ hf_mero hf_poles hP'_pole hf_pi hf_tau
  have hsum_zero := sum_residue_eq_zero_of_elliptic_finset hτ hf_mero hf_poles hP'_pole hf_pi hf_tau
  refine ⟨⟨C, fun z hGz ↦ ?_⟩, ?_⟩
  · have hfz_an : AnalyticAt ℂ (fun z ↦ F z / G z) z :=
      (hF.analyticAt z).div (hG.analyticAt z) hGz
    rw [hpt z hfz_an]
    congr 1
    rw [Finset.sum_subset hP'_sub]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hres a ha]
    · intro a ha hna
      rw [hres a ha, hP'_zero a ha hna, zero_div, zero_mul]
  · rw [Finset.sum_subset hP'_sub] at hsum_zero
    · rw [← hsum_zero]
      exact Finset.sum_congr rfl fun a ha ↦ (hres a ha).symm
    · intro a ha hna
      rw [hres a ha, hP'_zero a ha hna, zero_div]

/-- `Fin n`-indexed form of the elliptic decomposition for a ratio $F(z) / G(z)$ of entire
functions sharing nonzero quasi-period multipliers $c_1$ and $c_2(z)$. -/
theorem elliptic_quotient_decomposition {F G : ℂ → ℂ} {τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = c₂ z * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = c₁ * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z = c₂ z * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (ha : IsCompleteModPeriodZeroFamily τ G a) :
    (∃ C : ℂ, ∀ z : ℂ, G z ≠ 0 →
      F z / G z = C + ∑ k : Fin n, (F (a k) / deriv G (a k)) *
        (deriv (fun u ↦ theta1 u τ) (z - a k) / theta1 (z - a k) τ)) ∧
      ∑ k : Fin n, F (a k) / deriv G (a k) = 0 := by
  obtain ⟨⟨C, hpt⟩, hsum⟩ := elliptic_quotient_decomposition_finset hτ hF hG hc₁ hc₂ hF_pi hF_tau
    hG_pi hG_tau hG_simple ha.isCompleteModPeriodZeroSet
  refine ⟨⟨C, fun z hGz ↦ ?_⟩, ?_⟩
  · rw [hpt z hGz]
    congr 1
    exact Finset.sum_map Finset.univ ⟨a, ha.injective⟩
      (fun x ↦ (F x / deriv G x) * (deriv (fun u ↦ theta1 u τ) (z - x) / theta1 (z - x) τ))
  · rwa [Finset.sum_map] at hsum

/-! ### 4. Entire-Quotient $\theta_1$ and $\theta_3$ Decomposition Theorems -/

/-- `Finset` form of the general $\theta_1$ entire-quotient decomposition theorem: for entire
functions $F, G$ satisfying $F(z) = c_1 F(z + \pi) = c_2(z) e^{2iy} F(z + \pi\tau)$ and
$G(z) = c_1 G(z + \pi) = c_2(z) G(z + \pi\tau)$ with $c_1 \ne 0$ and $c_2(z) \ne 0$, where $G$ has
only simple zeros and `P` is a complete $\Lambda$-inequivalent zero set of $G$, for every
$y \in \mathbb{C}$ and every $z \in \mathbb{C}$ with $G(z) \ne 0$,
$$\frac{F(z)\,\theta_1(y \mid \tau)}{\theta_1'(0 \mid \tau)\,G(z)} =
  \sum_{a \in P} \frac{F(a)\,\theta_1(z + y - a \mid \tau)}
  {G'(a)\,\theta_1(z - a \mid \tau)}.$$ -/
theorem theta1_quotient_decomposition_finset {F G : ℂ → ℂ} {y τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = c₂ z * Complex.exp (2 * Complex.I * y) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = c₁ * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z = c₂ z * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (hP : IsCompleteModPeriodZeroSet τ G P)
    {z : ℂ} (hz : G z ≠ 0) :
    F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      ∑ a ∈ P, F a * theta1 (z + y - a) τ / (deriv G a * theta1 (z - a) τ) := by
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hz_not_equiv : ∀ a ∈ P, ¬ ModPeriodEquiv τ z a := fun a ha hza ↦
    hz ((eq_zero_iff_of_modPeriodEquiv hc₁ hc₂ hG_pi hG_tau hza).mpr (hP.1 a ha))
  by_cases hy : ∀ m : ℤ, Complex.exp (2 * Complex.I * y) ≠ qParam τ ^ m
  · have hy_lat : y ∉ periodLattice τ := fun hmem ↦ by
      rw [mem_periodLattice_iff] at hmem
      obtain ⟨r, m, hrm⟩ := hmem
      exact hy m (exp_two_I_eq_qParam_zpow_iff.mpr ⟨r, hrm⟩)
    have hθy : theta1 y τ ≠ 0 := mt (theta1_eq_zero_iff y hτ).mp hy_lat
    obtain ⟨hf_mero, hf_poles, hres, P', hP'_sub, hP'_zero, hP'_pole⟩ :=
      meromorphic_quotient_poles_and_residues hF hG hG_simple hP hc₁
        (fun w ↦ mul_ne_zero (hc₂ w) (Complex.exp_ne_zero _)) hF_pi hF_tau
    have hf_pi : ∀ w : ℂ, F w / G w = F (w + Real.pi) / G (w + Real.pi) := fun w ↦ by
      rw [hF_pi w, hG_pi w, mul_div_mul_left _ _ hc₁]
    have hf_tau : ∀ w : ℂ, F w / G w =
        Complex.exp (2 * Complex.I * y) * (F (w + Real.pi * τ) / G (w + Real.pi * τ)) := fun w ↦ by
      rw [hF_tau w, hG_tau w, mul_assoc (c₂ w), mul_div_mul_left _ _ (hc₂ w), mul_div_assoc]
    have hfz_an : AnalyticAt ℂ (fun w ↦ F w / G w) z :=
      (hF.analyticAt z).div (hG.analyticAt z) hz
    have hdec := kronecker_decomposition_finset hτ hf_mero hf_poles hP'_pole hf_pi hf_tau hy
      z hfz_an
    have hsum_full :
        (∑ a ∈ P', TauCeti.Contour.residue (fun w ↦ F w / G w) a * kroneckerTheta y (z - a) τ) =
          ∑ a ∈ P, (F a / deriv G a) * kroneckerTheta y (z - a) τ := by
      rw [Finset.sum_subset hP'_sub]
      · exact Finset.sum_congr rfl fun a ha ↦ by rw [hres a ha]
      · intro a ha hna
        rw [hres a ha, hP'_zero a ha hna, zero_div, zero_mul]
    rw [hsum_full] at hdec
    have hlhs : F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
        theta1 y τ / deriv (fun w ↦ theta1 w τ) 0 * (F z / G z) := by
      field_simp [hd0, hz]
    rw [hlhs, hdec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hGa' : deriv G a ≠ 0 := hG_simple a (hP.1 a ha)
    have hθza : theta1 (z - a) τ ≠ 0 :=
      mt (theta1_eq_zero_iff (z - a) hτ).mp (ModPeriodEquiv_iff.not.mp (hz_not_equiv a ha))
    rw [kroneckerTheta_def, show z - a + y = z + y - a by ring]
    field_simp [hd0, hθy, hGa', hθza]
  · push Not at hy
    obtain ⟨m, hm⟩ := hy
    obtain ⟨r, hy_eq⟩ := exp_two_I_eq_qParam_zpow_iff.mp hm
    have hy_zero : theta1 y τ = 0 :=
      (theta1_eq_zero_iff y hτ).mpr (mem_periodLattice_iff.mpr ⟨r, m, hy_eq⟩)
    rw [hy_zero, mul_zero, zero_div]
    let F₁ : ℂ → ℂ := fun w ↦ Complex.exp (2 * (m : ℂ) * Complex.I * w) * F w
    have hF₁ : Differentiable ℂ F₁ :=
      (Complex.differentiable_exp.comp
        ((differentiable_const (2 * (m : ℂ) * Complex.I)).mul differentiable_id)).mul hF
    have hF₁_pi : ∀ w : ℂ, F₁ w = c₁ * F₁ (w + Real.pi) := fun w ↦ by
      dsimp only [F₁]
      have hexp : Complex.exp (2 * (m : ℂ) * Complex.I * (w + Real.pi)) =
          Complex.exp (2 * (m : ℂ) * Complex.I * w) := by
        rw [show 2 * (m : ℂ) * Complex.I * (w + Real.pi) =
            2 * (m : ℂ) * Complex.I * w + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      rw [hF_pi w, hexp]
      ring
    have hF₁_tau : ∀ w : ℂ, F₁ w = c₂ w * F₁ (w + Real.pi * τ) := fun w ↦ by
      dsimp only [F₁]
      have hexp : Complex.exp (2 * (m : ℂ) * Complex.I * (w + Real.pi * τ)) =
          Complex.exp (2 * (m : ℂ) * Complex.I * w) * qParam τ ^ m := by
        rw [← qPow_intCast, qPow_def, ← Complex.exp_add]
        congr 1; ring
      have hqm_ne : qParam τ ^ m ≠ 0 := zpow_ne_zero m (qParam_ne_zero τ)
      rw [hF_tau w, hm, hexp]
      ring
    have hsum0 := (elliptic_quotient_decomposition_finset hτ hF₁ hG hc₁ hc₂ hF₁_pi hF₁_tau
      hG_pi hG_tau hG_simple hP).2
    symm
    calc (∑ a ∈ P, F a * theta1 (z + y - a) τ / (deriv G a * theta1 (z - a) τ))
        = (-1 : ℂ) ^ (r + m) * qPow τ (-(m : ℂ) ^ 2 / 2) *
            Complex.exp (-2 * (m : ℂ) * Complex.I * z) *
            ∑ a ∈ P, F₁ a / deriv G a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hθza : theta1 (z - a) τ ≠ 0 :=
            mt (theta1_eq_zero_iff (z - a) hτ).mp (ModPeriodEquiv_iff.not.mp (hz_not_equiv a ha))
          have hGa' : deriv G a ≠ 0 := hG_simple a (hP.1 a ha)
          have hshift : theta1 (z + y - a) τ =
              (-1 : ℂ) ^ (r + m) * qPow τ (-(m : ℂ) ^ 2 / 2) *
                Complex.exp (-2 * (m : ℂ) * Complex.I * (z - a)) * theta1 (z - a) τ := by
            rw [hy_eq, show z + ((r : ℂ) * Real.pi + (m : ℂ) * Real.pi * τ) - a =
              (z - a) + (r : ℂ) * Real.pi + (m : ℂ) * Real.pi * τ by ring]
            exact theta1_add_int_mul_pi_add_int_mul_pi_tau (z - a) hτ r m
          have hexp : Complex.exp (-2 * (m : ℂ) * Complex.I * (z - a)) =
              Complex.exp (-2 * (m : ℂ) * Complex.I * z) *
                Complex.exp (2 * (m : ℂ) * Complex.I * a) := by
            rw [← Complex.exp_add]; congr 1; ring
          dsimp only [F₁]
          rw [hshift, hexp]
          field_simp [hGa', hθza]
      _ = 0 := by rw [hsum0, mul_zero]

/-- `Fin n`-indexed general $\theta_1$ entire-quotient decomposition theorem. -/
theorem theta1_quotient_decomposition_general {F G : ℂ → ℂ} {y τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = c₂ z * Complex.exp (2 * Complex.I * y) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = c₁ * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z = c₂ z * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (ha : IsCompleteModPeriodZeroFamily τ G a)
    {z : ℂ} (hz : G z ≠ 0) :
    F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      ∑ k : Fin n, F (a k) * theta1 (z + y - a k) τ / (deriv G (a k) * theta1 (z - a k) τ) := by
  rw [theta1_quotient_decomposition_finset hτ hF hG hc₁ hc₂ hF_pi hF_tau hG_pi hG_tau hG_simple
    ha.isCompleteModPeriodZeroSet hz]
  exact Finset.sum_map Finset.univ ⟨a, ha.injective⟩
    (fun x ↦ F x * theta1 (z + y - x) τ / (deriv G x * theta1 (z - x) τ))

/-- Canonical-multiplier $\theta_1$ entire-quotient decomposition theorem:
for entire functions $F, G$ satisfying
$F(z) = (-1)^n F(z + \pi) = \varepsilon q^n e^{2inz + 2iy} F(z + \pi\tau)$ and
$G(z) = (-1)^n G(z + \pi) = \varepsilon q^n e^{2inz} G(z + \pi\tau)$ with
$\varepsilon \in \{1, -1\}$, where $G$ has only simple zeros and `a : Fin n → ℂ` is a complete
$\Lambda$-inequivalent zero family of $G$, for every $z \in \mathbb{C}$ with $G(z) \ne 0$,
$$\frac{F(z)\,\theta_1(y \mid \tau)}{\theta_1'(0 \mid \tau)\,G(z)} =
  \sum_{k=1}^n \frac{F(a_k)\,\theta_1(z + y - a_k \mid \tau)}
  {G'(a_k)\,\theta_1(z - a_k \mid \tau)}.$$ -/
theorem theta1_quotient_decomposition {F G : ℂ → ℂ} {y τ ε : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hε : ε = 1 ∨ ε = -1)
    (hF_pi : ∀ z : ℂ, F z = (-1 : ℂ) ^ n * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      ε * qParam τ ^ n * Complex.exp (2 * Complex.I * (n : ℂ) * z + 2 * Complex.I * y) *
        F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = (-1 : ℂ) ^ n * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z =
      ε * qParam τ ^ n * Complex.exp (2 * Complex.I * (n : ℂ) * z) * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (ha : IsCompleteModPeriodZeroFamily τ G a)
    {z : ℂ} (hz : G z ≠ 0) :
    F z * theta1 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      ∑ k : Fin n, F (a k) * theta1 (z + y - a k) τ / (deriv G (a k) * theta1 (z - a k) τ) := by
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hc₁ : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hc₂ : ∀ w : ℂ, ε * qParam τ ^ n * Complex.exp (2 * Complex.I * (n : ℂ) * w) ≠ 0 :=
    fun w ↦ mul_ne_zero (mul_ne_zero hε_ne (pow_ne_zero n (qParam_ne_zero τ)))
      (Complex.exp_ne_zero _)
  refine theta1_quotient_decomposition_general hτ hF hG hc₁ hc₂ hF_pi (fun w ↦ ?_) hG_pi hG_tau
    hG_simple ha hz
  rw [hF_tau w, Complex.exp_add]
  ring

/-- `Finset` form of the general $\theta_3$ entire-quotient decomposition theorem: for entire
functions $F, G$ satisfying $F(z) = c_1 F(z + \pi) = c_2(z) e^{2iy} F(z + \pi\tau)$ and
$G(z) = -c_1 G(z + \pi) = -c_2(z) G(z + \pi\tau)$ with $c_1 \ne 0$ and $c_2(z) \ne 0$, where $G$
has only simple zeros and `P` is a complete $\Lambda$-inequivalent zero set of $G$, for every
$y \in \mathbb{C}$ and every $z \in \mathbb{C}$ with $G(z) \ne 0$,
$$\frac{F(z)\,\theta_3(y \mid \tau)}{\theta_1'(0 \mid \tau)\,G(z)} =
  \sum_{a \in P} \frac{F(a)\,\theta_3(z + y - a \mid \tau)}
  {G'(a)\,\theta_1(z - a \mid \tau)}.$$ -/
theorem theta3_quotient_decomposition_finset {F G : ℂ → ℂ} {y τ : ℂ} {P : Finset ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = c₂ z * Complex.exp (2 * Complex.I * y) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = -c₁ * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z = -c₂ z * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (hP : IsCompleteModPeriodZeroSet τ G P)
    {z : ℂ} (hz : G z ≠ 0) :
    F z * theta3 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      ∑ a ∈ P, F a * theta3 (z + y - a) τ / (deriv G a * theta1 (z - a) τ) := by
  let y' : ℂ := y + (Real.pi + Real.pi * τ) / 2
  let F' : ℂ → ℂ := fun w ↦ Complex.exp (-Complex.I * w) * F w
  have hF' : Differentiable ℂ F' :=
    (Complex.differentiable_exp.comp
      ((differentiable_const (-Complex.I)).mul differentiable_id)).mul hF
  have hF'_pi : ∀ w : ℂ, F' w = (-c₁) * F' (w + Real.pi) := fun w ↦ by
    dsimp only [F']
    have hexp : Complex.exp (-Complex.I * (w + Real.pi)) = -Complex.exp (-Complex.I * w) := by
      rw [show -Complex.I * (w + Real.pi) = -Complex.I * w - Real.pi * Complex.I by ring,
        sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
    rw [hF_pi w, hexp]
    ring
  have hF'_tau : ∀ w : ℂ,
      F' w = (-c₂ w) * Complex.exp (2 * Complex.I * y') * F' (w + Real.pi * τ) := fun w ↦ by
    dsimp only [F', y']
    have hexp : Complex.exp (2 * Complex.I * (y + (Real.pi + Real.pi * τ) / 2)) *
        Complex.exp (-Complex.I * (w + Real.pi * τ)) =
        -Complex.exp (-Complex.I * w) * Complex.exp (2 * Complex.I * y) := by
      rw [← Complex.exp_add,
        show 2 * Complex.I * (y + (Real.pi + Real.pi * τ) / 2) + -Complex.I * (w + Real.pi * τ) =
          Real.pi * Complex.I + (-Complex.I * w + 2 * Complex.I * y) by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add]
      ring
    rw [hF_tau w]
    linear_combination c₂ w * F (w + Real.pi * τ) * hexp
  have hdec := theta1_quotient_decomposition_finset hτ hF' hG (neg_ne_zero.mpr hc₁)
    (fun w ↦ neg_ne_zero.mpr (hc₂ w)) hF'_pi hF'_tau hG_pi hG_tau hG_simple hP hz
  have hy' : theta1 y' τ = qPow τ (-1 / 8) * Complex.exp (-Complex.I * y) * theta3 y τ := by
    dsimp only [y']
    exact theta1_add_pi_add_pi_mul_tau_div_two y hτ
  have hlhs : F' z * theta1 y' τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      (qPow τ (-1 / 8) * Complex.exp (-Complex.I * (z + y))) *
        (F z * theta3 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z)) := by
    dsimp only [F']
    rw [hy', show -Complex.I * (z + y) = -Complex.I * z + -Complex.I * y by ring, Complex.exp_add]
    ring
  have hrhs : (∑ a ∈ P, F' a * theta1 (z + y' - a) τ / (deriv G a * theta1 (z - a) τ)) =
      (qPow τ (-1 / 8) * Complex.exp (-Complex.I * (z + y))) *
        ∑ a ∈ P, F a * theta3 (z + y - a) τ / (deriv G a * theta1 (z - a) τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [F', y']
    rw [show z + (y + (Real.pi + Real.pi * τ) / 2) - a =
        (z + y - a) + (Real.pi + Real.pi * τ) / 2 by ring,
      theta1_add_pi_add_pi_mul_tau_div_two (z + y - a) hτ]
    have hexp : Complex.exp (-Complex.I * a) * Complex.exp (-Complex.I * (z + y - a)) =
        Complex.exp (-Complex.I * (z + y)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (qPow τ (-1 / 8) * F a * theta3 (z + y - a) τ /
      (deriv G a * theta1 (z - a) τ)) * hexp
  rw [hlhs, hrhs] at hdec
  exact mul_left_cancel₀ (mul_ne_zero (qPow_ne_zero _ _) (Complex.exp_ne_zero _)) hdec

/-- `Fin n`-indexed general $\theta_3$ entire-quotient decomposition theorem. -/
theorem theta3_quotient_decomposition_general {F G : ℂ → ℂ} {y τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    {c₁ : ℂ} {c₂ : ℂ → ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : ∀ z : ℂ, c₂ z ≠ 0)
    (hF_pi : ∀ z : ℂ, F z = c₁ * F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z = c₂ z * Complex.exp (2 * Complex.I * y) * F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = -c₁ * G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z = -c₂ z * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (ha : IsCompleteModPeriodZeroFamily τ G a)
    {z : ℂ} (hz : G z ≠ 0) :
    F z * theta3 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      ∑ k : Fin n, F (a k) * theta3 (z + y - a k) τ / (deriv G (a k) * theta1 (z - a k) τ) := by
  rw [theta3_quotient_decomposition_finset hτ hF hG hc₁ hc₂ hF_pi hF_tau hG_pi hG_tau hG_simple
    ha.isCompleteModPeriodZeroSet hz]
  exact Finset.sum_map Finset.univ ⟨a, ha.injective⟩
    (fun x ↦ F x * theta3 (z + y - x) τ / (deriv G x * theta1 (z - x) τ))

/-- Canonical-multiplier $\theta_3$ entire-quotient decomposition theorem:
for entire functions $F, G$ satisfying
$F(z) = F(z + \pi) = q^n e^{2inz + 2iy} F(z + \pi\tau)$ and
$G(z) = -G(z + \pi) = -q^n e^{2inz} G(z + \pi\tau)$, where $G$ has only simple zeros and
`a : Fin n → ℂ` is a complete $\Lambda$-inequivalent zero family of $G$, for every
$z \in \mathbb{C}$ with $G(z) \ne 0$,
$$\frac{F(z)\,\theta_3(y \mid \tau)}{\theta_1'(0 \mid \tau)\,G(z)} =
  \sum_{k=1}^n \frac{F(a_k)\,\theta_3(z + y - a_k \mid \tau)}
  {G'(a_k)\,\theta_1(z - a_k \mid \tau)}.$$ -/
theorem theta3_quotient_decomposition {F G : ℂ → ℂ} {y τ : ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hτ : 0 < τ.im) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hF_pi : ∀ z : ℂ, F z = F (z + Real.pi))
    (hF_tau : ∀ z : ℂ, F z =
      qParam τ ^ n * Complex.exp (2 * Complex.I * (n : ℂ) * z + 2 * Complex.I * y) *
        F (z + Real.pi * τ))
    (hG_pi : ∀ z : ℂ, G z = -G (z + Real.pi))
    (hG_tau : ∀ z : ℂ, G z =
      -qParam τ ^ n * Complex.exp (2 * Complex.I * (n : ℂ) * z) * G (z + Real.pi * τ))
    (hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0)
    (ha : IsCompleteModPeriodZeroFamily τ G a)
    {z : ℂ} (hz : G z ≠ 0) :
    F z * theta3 y τ / (deriv (fun w ↦ theta1 w τ) 0 * G z) =
      ∑ k : Fin n, F (a k) * theta3 (z + y - a k) τ / (deriv G (a k) * theta1 (z - a k) τ) := by
  have hc₂ : ∀ w : ℂ, qParam τ ^ n * Complex.exp (2 * Complex.I * (n : ℂ) * w) ≠ 0 :=
    fun w ↦ mul_ne_zero (pow_ne_zero n (qParam_ne_zero τ)) (Complex.exp_ne_zero _)
  refine theta3_quotient_decomposition_general hτ hF hG one_ne_zero hc₂
    (fun w ↦ by simpa using hF_pi w) (fun w ↦ ?_) (fun w ↦ by simpa using hG_pi w)
    (fun w ↦ by linear_combination hG_tau w) hG_simple ha hz
  rw [hF_tau w, Complex.exp_add]
  ring

end Papers.arxiv_2012_01670
