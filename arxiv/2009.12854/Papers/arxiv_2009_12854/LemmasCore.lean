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
public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.RationalFunction
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import TauCeti.Analysis.Contour.Argument.Principle

/-!
# Core Value-Sharing and Characteristic Auxiliary Lemmas

Formalizes the foundational value-distribution lemmas for meromorphic functions and their linear
difference polynomials (`main.tex`, `arXiv:2009.12854v1`).

## Main declarations

* `Papers.arxiv_2009_12854.proximity_deriv_div_isSmallError_of_nonconst`
* `Papers.arxiv_2009_12854.lemma_2_1` (`\label{2.1}`, line 171)
* `Papers.arxiv_2009_12854.lemma_2_2` (`\label{2.2}`, line 174)
* `Papers.arxiv_2009_12854.lemma_2_3` (`\label{2.3}`, lines 177--182)
* `Papers.arxiv_2009_12854.lemma_2_5`

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 171--173: `Lemma 2.1` (`lemma_2_1`).
  - Lines 174--176: `Lemma 2.2` (`lemma_2_2`).
  - Lines 177--182: `Lemma 2.3` (`lemma_2_3`).
  - Lines 189--191: `Lemma 2.5` (`lemma_2_5`).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_2009_12854

/-! ### Rational Dichotomy and Logarithmic Derivative Proximity for Non-Constant Functions -/

section NonconstLogDeriv

private lemma poly_eval_ne_zero_codiscrete {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  have hfin : {z : ℂ | p.eval z = 0}.Finite :=
    p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by simpa [mem_roots hp] using hz
  exact mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦ mem_of_superset (inter_mem_nhdsWithin _
    ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma meromorphicOrderAt_sub_const_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun htop ↦
  hne ⟨a, ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
    (hf.fun_sub (Meromorphic.const a))).mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩

private lemma meromorphicOrderAt_ne_top_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z : ℂ) :
    meromorphicOrderAt f z ≠ ⊤ := by simpa using meromorphicOrderAt_sub_const_ne_top hf hne 0 z

private lemma not_deriv_eventuallyEq_zero_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := by
  intro hd0
  have hnn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z := fun z ↦ by
    by_contra! hneg; lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
    have ht := meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd0 z)
    rw [meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
      (Int.cast_ne_zero.mpr (by simpa [← hn] using hneg : n < 0).ne) hn.symm] at ht
    exact WithTop.coe_ne_top ht
  set f₀ := toMeromorphicNFOn f univ
  have hf_eq : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have ha : ∀ z : ℂ, AnalyticAt ℂ f₀ z := fun z ↦ ((meromorphicNFOn_toMeromorphicNFOn f univ)
    (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ z)]; exact hnn z
  exact hne ⟨f₀ 0, hf_eq.mono fun z hz ↦ hz.trans <| is_const_of_deriv_eq_zero
    (fun w ↦ (ha w).differentiableAt) (fun w ↦ tendsto_nhds_unique
      (ha w).deriv.differentiableAt.continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' (show deriv f₀ =ᶠ[𝓝[≠] w] 0 from
        mem_codiscrete_iff_forall_mem_nhdsNE.mp
          (hf_eq.symm.codiscrete_deriv.trans hd0) w).symm)) z 0⟩

private lemma finite_poles_of_unintegratedCounting_bdd {f : ℂ → ℂ} {M : ℝ}
    (hbdd : ∀ r : ℝ, 2 ≤ r → unintegratedCounting f r ≤ M) :
    {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor (max M 0) + 1)
  set r : ℝ := 2 + ∑ z ∈ s, ‖z‖
  have hfin : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ (poleMultiplicity f z : ℝ) ≠ 0}.Finite :=
    (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
      (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz h0 ↦ hz.2 <| by
        rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _
          (closedBall_subset_closedBall (le_abs_self r) hz.1)] at h0
        simp [poleMultiplicity_def, h0]
  have hge : (s.card : ℝ) ≤ unintegratedCounting f r := by
    rw [unintegratedCounting_def, finsum_mem_eq_sum _ hfin]
    calc (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) :=
        Finset.sum_le_sum fun z hz ↦ by exact_mod_cast Nat.succ_le_of_lt (hs hz)
      _ ≤ ∑ z ∈ hfin.toFinset, (poleMultiplicity f z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
          rw [Set.Finite.mem_toFinset, mem_ofPred_eq, mem_closedBall_zero_iff]
          exact ⟨by linarith [Finset.single_le_sum (fun w _ ↦ norm_nonneg w) hz],
            by exact_mod_cast (hs hz).ne'⟩) fun _ _ _ ↦ Nat.cast_nonneg _
  have hMs : M < (s.card : ℝ) := by
    rw [hc]; push_cast; linarith [Nat.lt_floor_add_one (max M 0), le_max_left M 0]
  linarith [hbdd r (by linarith [Finset.sum_nonneg fun w (_ : w ∈ s) ↦ norm_nonneg w])]

private lemma isRationalFunction_of_not_isTranscendental_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hnt : ¬ IsTranscendental f) :
    IsRationalFunction f := by
  classical
  rw [isRationalFunction_def]
  have hpos := (tendsto_characteristic_top_atTop hf hne).eventually_gt_atTop 0
  have hnl : ¬ Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
    fun h ↦ hnt ⟨hf, hpos, h⟩
  rw [Metric.tendsto_atTop] at hnl; push Not at hnl
  obtain ⟨ε, hε, hfreq⟩ := hnl; obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  have hcf : ∀ R₀ : ℝ, ∃ R ≥ R₀, 2 ≤ R ∧ characteristic f ⊤ R ≤ ε⁻¹ * Real.log R := fun R₀ ↦ by
    obtain ⟨R, hR, hd⟩ := hfreq (max R₀ (max R₁ 2))
    have hT := hR₁ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
    have hR₂ : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hT.le),
      le_div_iff₀ hT] at hd
    exact ⟨R, (le_max_left _ _).trans hR, hR₂, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩
  have hunint_bdd : ∀ r : ℝ, 2 ≤ r → unintegratedCounting f r ≤ 2 * ε⁻¹ := fun r hr2 ↦ by
    obtain ⟨R, hRr2, _, hTR⟩ := hcf (r ^ 2); have hr_pos : 0 < r := by linarith
    have hlogR : 0 < Real.log R := Real.log_pos (by nlinarith)
    have hsq : 2 * Real.log r ≤ Real.log R := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hRr2
    have hld : (1 / 2 : ℝ) * Real.log R ≤ Real.log (R / r) := by
      rw [Real.log_div (by nlinarith) hr_pos.ne']; linarith
    have hst := (mul_le_mul_of_nonneg_left hld (unintegratedCounting_nonneg f r)).trans
      (unintegratedCounting_mul_log_div_le_logCounting_sub f hr_pos (by nlinarith : r ≤ R))
    have hN : logCounting f ⊤ R ≤ characteristic f ⊤ R := le_add_of_nonneg_left (proximity_nonneg R)
    have hN0 := logCounting_nonneg (f := f) (e := ⊤) (by linarith : 1 ≤ r)
    exact le_of_mul_le_mul_right (by linarith :
      unintegratedCounting f r * Real.log R ≤ (2 * ε⁻¹) * Real.log R) hlogR
  set S := (finite_poles_of_unintegratedCounting_bdd hunint_bdd).toFinset
  set Q : ℂ[X] := ∏ a ∈ S, (X - C a) ^ poleMultiplicity f a
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a)
  set h : ℂ → ℂ := fun w ↦ Q.eval w * f w
  have hh_mero : Meromorphic h := fun z ↦ (Q.differentiable.analyticAt z).meromorphicAt.mul (hf z)
  have hh_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z := fun z ↦ by
    have hQa := Q.differentiable.analyticAt z
    change 0 ≤ meromorphicOrderAt ((fun w ↦ Q.eval w) * f) z
    rw [meromorphicOrderAt_mul hQa.meromorphicAt (hf z)]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
      have hn_neg : n < 0 := by simpa [← hn] using hneg
      have hpm : (poleMultiplicity f z : ℤ) = -n := by
        rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z), ← hn,
          WithTop.untop₀_coe]; omega
      have hzS : z ∈ S := by rw [Set.Finite.mem_toFinset]; change 0 < poleMultiplicity f z; omega
      let p₁ : ℂ → ℂ := fun w ↦ (w - z) ^ poleMultiplicity f z
      let p₂ : ℂ → ℂ := fun w ↦ ∏ a ∈ S.erase z, (w - a) ^ poleMultiplicity f a
      have h1 : AnalyticAt ℂ p₁ z := by dsimp only [p₁]; fun_prop
      have h2 : AnalyticAt ℂ p₂ z := Finset.analyticAt_fun_prod _ fun _ _ ↦ by fun_prop
      have hpow : meromorphicOrderAt p₁ z = ((poleMultiplicity f z : ℤ) : WithTop ℤ) := by
        rw [show p₁ = (fun x ↦ x - z) ^ (poleMultiplicity f z : ℤ) from
          funext fun _ ↦ (zpow_natCast _ _).symm]; exact meromorphicOrderAt_zpow_id_sub_const
      rw [show (fun w ↦ Q.eval w) = p₁ * p₂ from funext fun w ↦ by
        simp [p₁, p₂, Q, eval_prod, ← Finset.mul_prod_erase S _ hzS],
        meromorphicOrderAt_mul h1.meromorphicAt h2.meromorphicAt, hpow, hpm, add_assoc]
      exact (show (0 : WithTop ℤ) ≤ ((-n : ℤ) : WithTop ℤ) + (n : WithTop ℤ) by
        rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]).trans
        (add_le_add_right (le_add_of_nonneg_left h2.meromorphicOrderAt_nonneg) _)
    · exact add_nonneg hQa.meromorphicOrderAt_nonneg hnn
  set g := toMeromorphicNFOn h univ
  have hg_eq : h =ᶠ[codiscrete ℂ] g := toMeromorphicNFOn_eqOn_codiscrete hh_mero.meromorphicOn
  have hg_diff : Differentiable ℂ g := fun z ↦ ((meromorphicNFOn_toMeromorphicNFOn h univ
    (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hh_mero.meromorphicOn (mem_univ z)]
      exact hh_nonneg z).differentiableAt
  have hQO : characteristic (fun w ↦ Q.eval w) ⊤ =O[atTop] Real.log := by
    rw [show (fun w ↦ Q.eval w) = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) Q) from
      funext fun z ↦ (evalRatFunc_algebraMap Q z).symm]
    exact isBigO_characteristic_evalRatFunc_log _
  obtain ⟨CQ, _, hCQ⟩ := hQO.exists_pos; obtain ⟨RQ, hRQ⟩ := eventually_atTop.mp hCQ.bound
  have hntg : ¬ IsTranscendental g := fun htg ↦ by
    set M' := CQ + ε⁻¹ + 1; have hM' : 0 < M' := by positivity
    obtain ⟨Rg1, hRg1⟩ := eventually_atTop.mp htg.2.1
    obtain ⟨Rg2, hRg2⟩ := Metric.tendsto_atTop.mp htg.2.2 M'⁻¹ (inv_pos.mpr hM')
    obtain ⟨R, hR, _, hTR⟩ := hcf (max (max RQ 2) (max Rg1 Rg2))
    have hR1 : 1 ≤ R := by linarith [(le_max_right RQ 2).trans ((le_max_left _ _).trans hR)]
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    have hQ_le : characteristic (fun w ↦ Q.eval w) ⊤ R ≤ CQ * Real.log R := by
      have hb := hRQ R ((le_max_left _ _).trans ((le_max_left _ _).trans hR))
      rwa [Real.norm_of_nonneg (characteristic_nonneg hR1), Real.norm_of_nonneg hlogR.le] at hb
    have hmul := characteristic_mul_top_le_add
      (fun z ↦ (Q.differentiable.analyticAt z).meromorphicAt) hf hR1
    change characteristic h ⊤ R ≤
      characteristic (fun w ↦ Q.eval w) ⊤ R + characteristic f ⊤ R at hmul
    have hg_le : characteristic g ⊤ R ≤ (CQ + ε⁻¹) * Real.log R := by
      rw [characteristic_congr_codiscrete hg_eq.symm (by linarith : R ≠ 0)]; linarith
    have hTg := hRg1 R ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
    have hd := hRg2 R ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlogR.le hTg.le),
      div_lt_iff₀ hTg, lt_inv_mul_iff₀ hM'] at hd; dsimp only [M'] at hd; nlinarith
  obtain ⟨P, hP⟩ | htr := exists_eq_polynomial_eval_or_isTranscendental hg_diff
  · refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q, ?_⟩
    filter_upwards [hg_eq, evalRatFunc_eq_div_eventuallyEq (p := P) (q := Q) hQ_ne rfl,
      poly_eval_ne_zero_codiscrete hQ_ne] with z hzg hzev hzQ
    rw [hzev, eq_div_iff hzQ, mul_comm]; change h z = P.eval z; rw [hzg, hP]
  · exact absurd htr hntg

private lemma isRationalFunction_deriv {f : ℂ → ℂ} (hf : IsRationalFunction f) :
    IsRationalFunction (deriv f) := by
  rw [isRationalFunction_def] at hf ⊢; obtain ⟨r, hr⟩ := hf
  set p := r.num; set q := r.denom; have hq_ne : q ≠ 0 := RatFunc.denom_ne_zero r
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) (derivative p * q - p * derivative q) /
    algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2), ?_⟩
  filter_upwards [hr.codiscrete_deriv, evalRatFunc_eq_div_eventuallyEq (pow_ne_zero 2 hq_ne) rfl,
    poly_eval_ne_zero_codiscrete hq_ne] with z hdz hzev hqz
  rw [hdz, show evalRatFunc r = (fun w ↦ p.eval w) / (fun w ↦ q.eval w) from
    funext fun w ↦ evalRatFunc_def r w, ((p.hasDerivAt z).div (q.hasDerivAt z) hqz).deriv, hzev]
  simp [eval_sub, eval_mul, eval_pow]

private lemma proximity_deriv_div_isSmallError_of_isBigO_log {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hg : Meromorphic g)
    (hgO : characteristic g ⊤ =O[atTop] Real.log) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv g z / g z) ⊤ r) := by
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hprox⟩ := PaperLib.ValueDistribution.proximity_deriv_div_le hg
  obtain ⟨M, hM, hMbd⟩ := hgO.exists_pos; obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hMbd.bound
  obtain ⟨C₀, hC₀⟩ := exists_log_sub_le_characteristic_top hf hne
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp
    (by simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero)
    (ε / (16 * M)) (by positivity)
  set A := C + 2 * posLog 2
  have hA_nn : 0 ≤ A := add_nonneg hC (mul_nonneg zero_le_two posLog_nonneg)
  filter_upwards [eventually_ge_atTop (max 2 R₀), Real.tendsto_log_atTop.eventually_ge_atTop
    (max ((max X₀ 1) / M) (2 * max C₀ 0 + 4 * A / ε))] with r hr hlog _
  have hr2 : 2 ≤ r := (le_max_left 2 R₀).trans hr; have hr1 : 1 ≤ r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  have hlog2r : Real.log (2 * r) ≤ 2 * Real.log r := by
    rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_le_log zero_lt_two hr2]
  have hx1 : max X₀ 1 ≤ M * Real.log (2 * r) := by
    have h1 := ((div_le_iff₀ hM).mp ((le_max_left _ _).trans hlog)).trans_eq (mul_comm _ _)
    rw [Real.log_mul two_ne_zero (by linarith)]; nlinarith [Real.log_nonneg one_le_two]
  have hx1' : 1 ≤ M * Real.log (2 * r) := (le_max_right _ _).trans hx1
  have hdx := hX₀ (M * Real.log (2 * r)) ((le_max_left _ _).trans hx1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hx1') (by linarith)),
    div_lt_iff₀ (by linarith)] at hdx
  have hpl_x : posLog (M * Real.log (2 * r)) ≤ (ε / 8) * Real.log r := by
    rw [posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hx1')]
    have h1 : (ε / (16 * M)) * (M * (2 * Real.log r)) = (ε / 8) * Real.log r := by
      field_simp [hM.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2r hM.le)
      (by positivity : 0 ≤ ε / (16 * M))]
  have hgnn := characteristic_nonneg (f := g) (a := ⊤) (by linarith : 1 ≤ 2 * r)
  have hg_bd := hR₀ (2 * r) (by linarith [(le_max_right 2 R₀).trans hr])
  rw [Real.norm_of_nonneg hgnn, Real.norm_of_nonneg (Real.log_nonneg (by linarith))] at hg_bd
  have hpl_g := (posLog_le_posLog (by linarith) hg_bd).trans hpl_x
  have hA : A ≤ (ε / 4) * Real.log r := by
    have h4 : 4 * A / ε ≤ Real.log r := by
      linarith [(le_max_right _ _).trans hlog, le_max_right C₀ 0]
    nlinarith [(div_le_iff₀ hε).mp h4]
  have hT : Real.log r ≤ 2 * characteristic f ⊤ r := by
    have : 0 ≤ 4 * A / ε := div_nonneg (mul_nonneg (by norm_num) hA_nn) hε.le
    linarith [hC₀ r hr1, (le_max_right _ _).trans hlog, le_max_left C₀ 0]
  have hp_r := hprox hr1 (by linarith : r < 2 * r)
  rw [show 2 * r / (2 * r - r) = (2 : ℝ) by field_simp [show r ≠ 0 by linarith]; ring] at hp_r
  rw [abs_of_nonneg (proximity_nonneg r)]; dsimp only [A] at hA; nlinarith

/-- For any non-constant meromorphic function on the complex plane, the proximity function of its
logarithmic derivative is a small error term. -/
theorem proximity_deriv_div_isSmallError_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / f z) ⊤ r) := by
  by_cases htr : IsTranscendental f
  · exact PaperLib.ValueDistribution.proximity_deriv_div_isSmallError htr
  · exact proximity_deriv_div_isSmallError_of_isBigO_log hf hne hf
      (isRationalFunction_of_not_isTranscendental_nonconst hf hne htr).isBigO_characteristic_log

private lemma proximity_deriv_deriv_div_isSmallError_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv (deriv f) z / deriv f z) ⊤ r) := by
  by_cases htr : IsTranscendental f
  · obtain ⟨E₁, _, _, hE₁_lt, C, _, hEC⟩ :=
      exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf.deriv
    obtain ⟨_, ⟨E₂, hE₂, hS⟩, hder⟩ :=
      PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add htr
    have hlogT : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hlim : Tendsto (fun r : ℝ ↦ C * (Real.log 3 + Real.log (characteristic f ⊤ r) +
        Real.log r + 1) / characteristic f ⊤ r) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := Real.log 3 + 1).div_atTop
        htr.tendsto_characteristic_top_atTop).add
        (hlogT.comp htr.tendsto_characteristic_top_atTop)).add htr.2.2
      simpa using (h1.const_mul C).congr fun _ ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv]; ring
    refine ⟨E₁ ∪ E₂, hasZeroUpperDensity_union (hasZeroUpperDensity_of_measure_ne_top hE₁_lt.ne)
      hE₂, fun ε hε ↦ ?_⟩
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
    filter_upwards [eventually_ge_atTop (max 1 R₀), htr.2.1, hder, hS 1 zero_lt_one,
      htr.tendsto_characteristic_top_atTop.eventually_ge_atTop 1]
      with r hr hT_pos _ hSr hT1 hrE
    have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
    have hT_le : characteristic (deriv f) ⊤ r ≤ 3 * characteristic f ⊤ r := by
      have := (abs_le.mp (hSr fun h ↦ hrE (Or.inr h))).2; linarith
    have hpl_le : posLog (characteristic (deriv f) ⊤ r) ≤
        Real.log 3 + Real.log (characteristic f ⊤ r) := by
      have hnn := characteristic_nonneg (f := deriv f) (a := ⊤) hr1
      have h1 := (posLog_le_posLog (by linarith) hT_le).trans posLog_mul
      have h3 : posLog (3 : ℝ) = Real.log 3 := posLog_eq_log (by norm_num)
      have hT : posLog (characteristic f ⊤ r) = Real.log (characteristic f ⊤ r) :=
        posLog_eq_log (by rw [abs_of_nonneg hT_pos.le]; exact hT1)
      linarith
    have hp := (hEC hr1 fun h ↦ hrE (Or.inl h)).1
    rw [show logDeriv (deriv f) = fun z ↦ deriv (deriv f) z / deriv f z from
      funext fun z ↦ logDeriv_apply (deriv f) z] at hp
    have hdist := hR₀ r ((le_max_right 1 R₀).trans hr)
    rw [Real.dist_eq, sub_zero] at hdist; rw [abs_of_nonneg (proximity_nonneg r)]
    exact (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))).trans
      ((div_lt_iff₀ hT_pos).mp ((le_abs_self _).trans_lt hdist)).le
  · exact proximity_deriv_div_isSmallError_of_isBigO_log hf hne hf.deriv
      (isRationalFunction_deriv (isRationalFunction_of_not_isTranscendental_nonconst
        hf hne htr)).isBigO_characteristic_log

private lemma isSmallError_sub_const_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : ℂ) {S : ℝ → ℝ}
    (hS : IsSmallError (fun z ↦ f z - a) S) : IsSmallError f S := by
  obtain ⟨E, hE, hS⟩ := hS; refine ⟨E, hE, fun ε hε ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop (posLog ‖a‖ + Real.log 2))
  filter_upwards [eventually_ge_atTop (max R₁ 1), hS (ε / 2) (half_pos hε)] with r hr hSr hrE
  have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf)).1
  have := hR₁ r ((le_max_left R₁ 1).trans hr); exact (hSr hrE).trans (by nlinarith)

private lemma isSmallError_const_of_nonconst {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℝ) : IsSmallError f (fun _ ↦ c) :=
  ⟨∅, hasZeroUpperDensity_empty, fun _ hε ↦ ((tendsto_characteristic_top_atTop hf
    hne).eventually_ge_atTop (|c| / _)).mono fun _ hr _ ↦ by rwa [← div_le_iff₀' hε]⟩

end NonconstLogDeriv

/-! ### Local Expansion of the Auxiliary Difference `fnH` -/

section LocalExpansion

private noncomputable def hTerm (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)

private lemma hTerm_def (F : ℂ → ℂ) (z : ℂ) :
    hTerm F z = deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1) := rfl

private lemma meromorphic_hTerm {F : ℂ → ℂ} (hF : Meromorphic F) : Meromorphic (hTerm F) :=
  fun z ↦ ((hF.deriv.deriv z).div (hF.deriv z)).sub
    (((Meromorphic.const 2 z).mul (hF.deriv z)).div ((hF z).sub (Meromorphic.const 1 z)))

private lemma fnH_eq_sub_hTerm (F G : ℂ → ℂ) : fnH F G = fun z ↦ hTerm F z - hTerm G z :=
  funext fun z ↦ by rw [fnH_def, hTerm_def, hTerm_def]

private lemma hTerm_simple_one_point {F : ℂ → ℂ} {z₀ : ℂ} (hF : Meromorphic F)
    (hord : meromorphicOrderAt (fun w ↦ F w - 1) z₀ = 1) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A z₀ ∧ A z₀ = 0 ∧
      hTerm F =ᶠ[𝓝[≠] z₀] fun z ↦ (-2 : ℂ) * (z - z₀)⁻¹ + A z := by
  obtain ⟨u, hu_an, hu0, hu_eq⟩ := (meromorphicOrderAt_eq_int_iff
    ((hF.fun_sub (Meromorphic.const 1)) z₀)).mp hord
  let φ : ℂ → ℂ := fun w ↦ 1 + (w - z₀) * u w
  let ψ : ℂ → ℂ := fun w ↦ u w + (w - z₀) * deriv u w
  let A : ℂ → ℂ := fun w ↦
    (2 * deriv u w + (w - z₀) * deriv (deriv u) w) / ψ w - 2 * deriv u w / u w
  refine ⟨A, (((analyticAt_const.mul hu_an.deriv).add
    ((analyticAt_id.sub analyticAt_const).mul hu_an.deriv.deriv)).div
    (by dsimp only [ψ]; fun_prop) (by simpa [ψ] using hu0)).sub
    ((analyticAt_const.mul hu_an.deriv).div hu_an hu0), by simp [A, ψ, sub_self], ?_⟩
  have hF_nh : F =ᶠ[𝓝[≠] z₀] φ := hu_eq.mono fun w hw ↦ by
    have hw' : F w - 1 = (w - z₀) * u w := by simpa using hw
    dsimp only [φ]; linear_combination hw'
  have hφ_d : deriv φ =ᶠ[𝓝 z₀] ψ := hu_an.eventually_analyticAt.mono fun w hwu ↦ by
    simpa [φ, ψ] using ((((hasDerivAt_id w).sub_const z₀).mul
      hwu.differentiableAt.hasDerivAt).const_add 1).deriv
  have hψ_d : ∀ᶠ w in 𝓝 z₀, deriv ψ w = 2 * deriv u w + (w - z₀) * deriv (deriv u) w :=
    hu_an.eventually_analyticAt.mono fun w hwu ↦ by
      have hadd := (hwu.differentiableAt.hasDerivAt.add
        (((hasDerivAt_id w).sub_const z₀).mul hwu.deriv.differentiableAt.hasDerivAt)).deriv
      change deriv ψ w = _ at hadd; rw [hadd]; simp only [id_eq]; ring
  have hdF := (EventuallyEq.nhdsNE_deriv hF_nh).trans (hφ_d.filter_mono nhdsWithin_le_nhds)
  have hddF := (EventuallyEq.nhdsNE_deriv hdF).trans (hψ_d.filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hF_nh, hdF, hddF,
    (hu_an.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds]
    with w hw_ne hwF hwdF hwddF hwu0
  rw [hTerm_def, hwddF, hwdF, hwF]; dsimp only [A, φ]; rw [add_sub_cancel_left]
  conv_lhs => rhs; dsimp only [ψ]
  field_simp [sub_ne_zero.mpr hw_ne, hwu0]; ring

private lemma hTerm_principal_of_orders {F : ℂ → ℂ} {z₀ : ℂ} {k : ℤ} (hF : Meromorphic F)
    (hk : (k : ℂ) ≠ 0) (h1_ord : meromorphicOrderAt (fun w ↦ F w - 1) z₀ = (k : WithTop ℤ)) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A z₀ ∧
      hTerm F =ᶠ[𝓝[≠] z₀] fun z ↦ (-(k : ℂ) - 1) * (z - z₀)⁻¹ + A z := by
  have hderiv_sub : deriv (fun w ↦ F w - 1) = deriv F := funext fun _ ↦ deriv_sub_const 1
  have hd_ord : meromorphicOrderAt (deriv F) z₀ = ((k - 1 : ℤ) : WithTop ℤ) := by
    rw [← hderiv_sub]; exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) hk h1_ord
  obtain ⟨g₁, hg₁_an, hg₁0, hg₁_eq⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (hF.deriv z₀) hd_ord
  obtain ⟨g₂, hg₂_an, hg₂0, hg₂_eq⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    ((hF.fun_sub (Meromorphic.const 1)) z₀) h1_ord
  have han : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g z₀ → g z₀ ≠ 0 → AnalyticAt ℂ (logDeriv g) z₀ :=
    fun {g} hg hg0 ↦ by
      rw [show logDeriv g = fun z ↦ deriv g z / g z from funext fun z ↦ logDeriv_apply g z]
      exact hg.deriv.div hg hg0
  refine ⟨fun z ↦ logDeriv g₁ z - 2 * logDeriv g₂ z,
    (han hg₁_an hg₁0).sub (analyticAt_const.mul (han hg₂_an hg₂0)), ?_⟩
  filter_upwards [hg₁_eq, hg₂_eq] with z hz1 hz2
  rw [hTerm_def, ← logDeriv_apply (deriv F) z, mul_div_assoc,
    show deriv F z / (F z - 1) = logDeriv (fun w ↦ F w - 1) z by rw [logDeriv_apply, hderiv_sub],
    hz1, hz2]; simp only [Int.cast_sub, Int.cast_one]; ring

private lemma poleMultiplicity_fnH_of_principal {F G A B : ℂ → ℂ} {z₀ c₁ c₂ : ℂ}
    (hF : Meromorphic F) (hG : Meromorphic G) (hA : AnalyticAt ℂ A z₀) (hB : AnalyticAt ℂ B z₀)
    (hF_eq : hTerm F =ᶠ[𝓝[≠] z₀] fun z ↦ c₁ * (z - z₀)⁻¹ + A z)
    (hG_eq : hTerm G =ᶠ[𝓝[≠] z₀] fun z ↦ c₂ * (z - z₀)⁻¹ + B z) :
    poleMultiplicity (fnH F G) z₀ = if c₁ = c₂ then 0 else 1 := by
  have hH_exp : fnH F G =ᶠ[𝓝[≠] z₀] fun z ↦ (c₁ - c₂) * (z - z₀)⁻¹ + (A z - B z) :=
    hF_eq.mp (hG_eq.mono fun z hzG hzF ↦ by simp only [fnH_eq_sub_hTerm, hzF, hzG]; ring)
  have hAB : AnalyticAt ℂ (fun z ↦ A z - B z) z₀ := hA.sub hB
  split_ifs with hcc
  · have hnn : 0 ≤ meromorphicOrderAt (fnH F G) z₀ := by
      rw [meromorphicOrderAt_congr (hH_exp.mono fun z hz ↦ by simpa [hcc] using hz)]
      exact hAB.meromorphicOrderAt_nonneg
    rw [poleMultiplicity_def, divisor_apply (meromorphic_fnH hF hG).meromorphicOn (mem_univ z₀)]
    have := WithTop.untop₀_nonneg.mpr hnn; omega
  · have hpow : (fun z ↦ (c₁ - c₂) * (z - z₀)⁻¹) =
        (fun _ ↦ c₁ - c₂) * (fun x ↦ x - z₀) ^ (-1 : ℤ) := by ext z; simp
    have hord_lead : meromorphicOrderAt (fun z ↦ (c₁ - c₂) * (z - z₀)⁻¹) z₀ = (-1 : ℤ) := by
      rw [hpow, meromorphicOrderAt_mul analyticAt_const.meromorphicAt
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)),
        analyticAt_const.meromorphicOrderAt_eq,
        analyticAt_const.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hcc),
        meromorphicOrderAt_zpow_id_sub_const]; simp
    have hord_H : meromorphicOrderAt (fnH F G) z₀ = (-1 : ℤ) :=
      (meromorphicOrderAt_congr hH_exp).trans ((meromorphicOrderAt_add_eq_left_of_lt
        hAB.meromorphicAt (hord_lead ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num))
          hAB.meromorphicOrderAt_nonneg)).trans hord_lead)
    rw [poleMultiplicity_def, divisor_apply (meromorphic_fnH hF hG).meromorphicOn (mem_univ z₀),
      hord_H, WithTop.untop₀_coe]; rfl

private lemma hTerm_order_ge_of_non_one {F : ℂ → ℂ} {z₀ : ℂ} (hF : Meromorphic F)
    (h1 : meromorphicOrderAt (fun w ↦ F w - 1) z₀ = 0) {m : WithTop ℤ} (hm : m ≤ 0)
    (hlog : m ≤ meromorphicOrderAt (logDeriv (deriv F)) z₀) :
    m ≤ meromorphicOrderAt (hTerm F) z₀ := by
  have hsm : (fun z ↦ -(2 * deriv F z / (F z - 1))) = -((2 : ℂ) • logDeriv (fun w ↦ F w - 1)) :=
    funext fun z ↦ by
      rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, logDeriv_apply, deriv_sub_const]; ring
  have h2 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ -(2 * deriv F z / (F z - 1))) z₀ := by
    rw [hsm, ← meromorphicOrderAt_neg,
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt two_ne_zero]
    exact meromorphicOrderAt_logDeriv_nonneg ((hF.fun_sub (Meromorphic.const 1)) z₀) h1
  rw [show hTerm F = logDeriv (deriv F) + fun z ↦ -(2 * deriv F z / (F z - 1)) from
    funext fun z ↦ by rw [hTerm_def, Pi.add_apply, logDeriv_apply, sub_eq_add_neg]]
  exact (le_min hlog (hm.trans h2)).trans <| meromorphicOrderAt_add (hF.deriv z₀).logDeriv
    (((Meromorphic.const 2 z₀).mul (hF.deriv z₀)).div
      ((hF z₀).sub (Meromorphic.const 1 z₀))).neg

end LocalExpansion

/-! ### Main Section 2 Lemmas -/

section MainLemmas

private lemma proximity_hTerm_le {F : ℂ → ℂ} (hF : Meromorphic F) (r : ℝ) :
    proximity (hTerm F) ⊤ r ≤ proximity (fun z ↦ deriv (deriv F) z / deriv F z) ⊤ r +
      proximity (fun z ↦ deriv F z / (F z - 1)) ⊤ r + (posLog 2 + Real.log 2) := by
  have hsum : hTerm F = (fun z ↦ deriv (deriv F) z / deriv F z) +
      fun z ↦ -(2 * deriv F z / (F z - 1)) := funext fun z ↦ by
    rw [hTerm_def, Pi.add_apply, sub_eq_add_neg]
  have hadd := hsum ▸ proximity_add_top_le (hF.deriv.deriv.div hF.deriv)
    ((((Meromorphic.const 2).mul hF.deriv).div (hF.fun_sub (Meromorphic.const 1))).neg) r
  have hneg : proximity (fun z ↦ -(2 * deriv F z / (F z - 1))) ⊤ r =
      proximity (fun z ↦ (2 : ℂ) * (deriv F z / (F z - 1))) ⊤ r := by
    simp only [proximity_top, norm_neg, mul_div_assoc']
  have hmul := proximity_mul_top_le (Meromorphic.const (2 : ℂ))
    (hF.deriv.div (hF.fun_sub (Meromorphic.const 1))) r
  have h2 : proximity (fun _ : ℂ ↦ (2 : ℂ)) ⊤ r = posLog 2 := by simp [proximity_const]
  change proximity (hTerm F) ⊤ r ≤ proximity (fun z ↦ deriv (deriv F) z / deriv F z) ⊤ r +
    proximity (fun z ↦ -(2 * deriv F z / (F z - 1))) ⊤ r + Real.log 2 at hadd
  change proximity (fun z ↦ (2 : ℂ) * (deriv F z / (F z - 1))) ⊤ r ≤
    proximity (fun _ : ℂ ↦ (2 : ℂ)) ⊤ r + proximity (fun z ↦ deriv F z / (F z - 1)) ⊤ r at hmul
  rw [hneg] at hadd; linarith

private lemma ord_eq_of_valueMultiplicity_coe_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a z : ℂ) {m : ℕ} (hm_pos : 0 < m)
    (hm : valueMultiplicity f (a : WithTop ℂ) z = m) :
    meromorphicOrderAt (fun w ↦ f w - a) z = ((m : ℤ) : WithTop ℤ) := by
  have hnt := meromorphicOrderAt_sub_const_ne_top hf hf_nc a z
  rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
    divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z)] at hm
  lift meromorphicOrderAt (fun w ↦ f w - a) z to ℤ using hnt with n hn
  simp only [WithTop.untop₀_coe] at hm
  exact congrArg (fun k : ℤ ↦ (k : WithTop ℤ)) (by omega : n = m)

private lemma ord_eq_zero_of_valueMultiplicity_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a z : ℂ)
    (hnn : 0 ≤ meromorphicOrderAt (fun w ↦ f w - a) z)
    (hm : valueMultiplicity f (a : WithTop ℂ) z = 0) :
    meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
  have hnt := meromorphicOrderAt_sub_const_ne_top hf hf_nc a z
  rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def,
    divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z)] at hm
  lift meromorphicOrderAt (fun w ↦ f w - a) z to ℤ using hnt with n hn
  have hn_nn : 0 ≤ n := WithTop.coe_le_coe.mp (by simpa [← hn] using hnn)
  simp only [WithTop.untop₀_coe] at hm; have hn0 : n = 0 := by omega
  subst hn0; rfl

/-- For two non-constant meromorphic functions sharing the value one with weight one whose
auxiliary logarithmic-derivative difference does not vanish identically, the simple one-point
counting functions coincide and are bounded by the pole counting function of the auxiliary
difference up to small error terms. -/
theorem lemma_2_1 {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hF_nc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hG_nc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h1 : SharesValue F G 1 1) (hH : ¬ fnH F G =ᶠ[codiscrete ℂ] 0) :
    countingFnPred F 1 (· = 1) = countingFnPred G 1 (· = 1) ∧
      ∃ R₁ R₂ : ℝ → ℝ, IsSmallError F R₁ ∧ IsSmallError G R₂ ∧
        ∀ᶠ r in atTop, countingFnPred F 1 (· = 1) r ≤ countingFn (fnH F G) ⊤ r + R₁ r + R₂ r := by
  have hvm_iff : ∀ z : ℂ, valueMultiplicity F 1 z = 1 ↔ valueMultiplicity G 1 z = 1 := fun z ↦ by
    have hsh := (sharesValue_iff F G 1 1).mp h1 z
    change truncatedMult ((1 : ℕ) : WithTop ℕ) (valueMultiplicity F 1 z) =
      truncatedMult ((1 : ℕ) : WithTop ℕ) (valueMultiplicity G 1 z) at hsh
    rw [truncatedMult_coe, truncatedMult_coe] at hsh; omega
  have hcnt_eq : countingFnPred F 1 (· = 1) = countingFnPred G 1 (· = 1) := by
    classical
    rw [countingFnPred_def, countingFnPred_def]
    refine congrArg Function.locallyFinsuppWithin.logCounting
      (Function.locallyFinsuppWithin.ext fun z ↦ ?_)
    simp only [filterDivisor_apply, ← valueMultiplicity_def]
    by_cases hF1 : valueMultiplicity F 1 z = 1
    · simp [hF1, (hvm_iff z).mp hF1, ← int_cast_valueMultiplicity]
    · simp [hF1, show valueMultiplicity G 1 z ≠ 1 from fun h ↦ hF1 ((hvm_iff z).mpr h)]
  refine ⟨hcnt_eq, ?_⟩
  have hH_mero := meromorphic_fnH hF hG
  have hdiv_le : filterDivisor (· = 1) (targetDivisor F 1) ≤ (divisor (fnH F G) univ)⁺ := by
    classical
    intro z; simp only [filterDivisor_apply, Function.locallyFinsuppWithin.posPart_apply]
    split_ifs with hcond
    · have h1F : valueMultiplicity F 1 z = 1 := valueMultiplicity_def F 1 z ▸ hcond.2
      obtain ⟨AF, hAF_an, hAF0, hF_exp⟩ := hTerm_simple_one_point hF <| by
        simpa using ord_eq_of_valueMultiplicity_coe_pos hF hF_nc 1 z Nat.one_pos h1F
      obtain ⟨AG, hAG_an, hAG0, hG_exp⟩ := hTerm_simple_one_point hG <| by
        simpa using ord_eq_of_valueMultiplicity_coe_pos hG hG_nc 1 z Nat.one_pos
          ((hvm_iff z).mp h1F)
      have hH_exp : fnH F G =ᶠ[𝓝[≠] z] fun w ↦ AF w - AG w :=
        hF_exp.mp (hG_exp.mono fun w hwG hwF ↦ by simp only [fnH_eq_sub_hTerm, hwF, hwG]; ring)
      have hsub_an := hAF_an.fun_sub hAG_an
      have hord_pos : 0 < meromorphicOrderAt (fnH F G) z := by
        rw [meromorphicOrderAt_congr hH_exp, hsub_an.meromorphicOrderAt_eq]
        have hne0 := mt hsub_an.analyticOrderAt_eq_zero.mp
          (not_not.mpr (by rw [hAF0, hAG0, sub_zero]))
        cases ho : analyticOrderAt (fun w ↦ AF w - AG w) z with
        | top => simp
        | coe k => simp [Nat.pos_of_ne_zero (by simpa [ho] using hne0)]
      have hH_nt : meromorphicOrderAt (fnH F G) z ≠ ⊤ := fun htop ↦
        hH (hH_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
      lift meromorphicOrderAt (fnH F G) z to ℤ using hH_nt with m hm
      have hm0 : (0 : ℤ) < m := WithTop.coe_lt_coe.mp (by simpa [← hm] using hord_pos)
      rw [show targetDivisor F 1 z = 1 by rw [← int_cast_valueMultiplicity F 1 z, h1F]; rfl,
        posPart_def, divisor_apply hH_mero.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe]
      omega
    · exact posPart_nonneg (divisor (fnH F G) univ) z
  set C_H := max |Real.log ‖fnH F G 0‖| |Real.log ‖meromorphicTrailingCoeffAt (fnH F G) 0‖|
  set R₁ : ℝ → ℝ := fun r ↦ proximity (fun z ↦ deriv (deriv F) z / deriv F z) ⊤ r +
    proximity (fun z ↦ deriv F z / (F z - 1)) ⊤ r + (posLog 2 + 2 * Real.log 2 + C_H)
  set R₂ : ℝ → ℝ := fun r ↦ proximity (fun z ↦ deriv (deriv G) z / deriv G z) ⊤ r +
    proximity (fun z ↦ deriv G z / (G z - 1)) ⊤ r + (posLog 2 + Real.log 2)
  have hsm_sub1 : ∀ {f : ℂ → ℂ}, Meromorphic f → (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / (f z - 1)) ⊤ r) :=
    fun {f} hf hf_nc ↦ by
      have hf1_nc : ¬ ∃ w : ℂ, (fun z ↦ f z - 1) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
        rintro ⟨w, hw⟩; exact hf_nc ⟨w + 1, hw.mono fun _ hz ↦ by linear_combination hz⟩
      have h1' :=
        proximity_deriv_div_isSmallError_of_nonconst (hf.fun_sub (Meromorphic.const 1)) hf1_nc
      simp only [deriv_sub_const] at h1'; exact isSmallError_sub_const_of_nonconst hf hf_nc 1 h1'
  refine ⟨R₁, R₂, ((proximity_deriv_deriv_div_isSmallError_of_nonconst hF hF_nc).add
    (hsm_sub1 hF hF_nc)).add (isSmallError_const_of_nonconst hF hF_nc _),
    ((proximity_deriv_deriv_div_isSmallError_of_nonconst hG hG_nc).add
    (hsm_sub1 hG hG_nc)).add (isSmallError_const_of_nonconst hG hG_nc _),
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_⟩
  have hN_le : countingFnPred F 1 (· = 1) r ≤ logCounting (fnH F G) 0 r := by
    rw [countingFnPred_def, logCounting_zero]
    exact Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  have hfmt :
      logCounting (fnH F G) 0 r ≤ countingFn (fnH F G) ⊤ r + proximity (fnH F G) ⊤ r + C_H := by
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hH_mero (R := r))).1
    have hpm : 0 ≤ proximity (fnH F G)⁻¹ ⊤ r := proximity_nonneg r
    have hch_inv : characteristic (fnH F G)⁻¹ ⊤ r =
        proximity (fnH F G)⁻¹ ⊤ r + logCounting (fnH F G) 0 r := by
      simp [characteristic, logCounting_inv]
    have hch : characteristic (fnH F G) ⊤ r =
        proximity (fnH F G) ⊤ r + logCounting (fnH F G) ⊤ r := rfl
    rw [countingFn_def]; change _ ≤ _ at hinv; dsimp only [C_H] at *; linarith
  have hm_H : proximity (fnH F G) ⊤ r ≤
      proximity (hTerm F) ⊤ r + proximity (hTerm G) ⊤ r + Real.log 2 := by
    have hsum : fnH F G = hTerm F + (-hTerm G) :=
      funext fun z ↦ by simp only [fnH_eq_sub_hTerm, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    have hadd := hsum ▸ proximity_add_top_le (meromorphic_hTerm hF) (meromorphic_hTerm hG).neg r
    have hneg : proximity (-hTerm G) ⊤ r = proximity (hTerm G) ⊤ r := by simp [proximity_top]
    change proximity (fnH F G) ⊤ r ≤
      proximity (hTerm F) ⊤ r + proximity (-hTerm G) ⊤ r + Real.log 2 at hadd
    linarith
  have hm_F := proximity_hTerm_le hF r; have hm_G := proximity_hTerm_le hG r
  dsimp only [R₁, R₂]; linarith

/-- For two complex functions sharing the value one with finite positive weight, the sum of their
reduced one-point counting functions minus the simple one-point counting function plus the
weighted multiplicity-difference term is at most half the sum of their unreduced one-point
counting functions. -/
theorem lemma_2_2 {F G : ℂ → ℂ} {t : ℕ} (ht : 1 ≤ t) (h1 : SharesValue F G 1 (t : WithTop ℕ))
    {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingFn F 1 r + reducedCountingFn G 1 r - countingFnPred F 1 (· = 1) r +
        ((t : ℝ) - 1 / 2) * diffMultCountingFn F G 1 r ≤
      (1 / 2) * (countingFn F 1 r + countingFn G 1 r) := by
  classical
  have hsh : ∀ z : ℂ, min (valueMultiplicity F 1 z) (t + 1) =
      min (valueMultiplicity G 1 z) (t + 1) := fun z ↦ by
    simpa [truncatedMult_coe] using (sharesValue_iff F G 1 (t : WithTop ℕ)).mp h1 z
  let D₁ : Function.locallyFinsupp ℂ ℤ := (targetDivisor F 1).truncate₁ +
    (targetDivisor G 1).truncate₁ - filterDivisor (· = 1) (targetDivisor F 1)
  let D₂ := diffMultDivisor F G 1; let D₃ := targetDivisor F 1 + targetDivisor G 1
  have hD_le : (2 : ℤ) • D₁ + (2 * (t : ℤ) - 1) • D₂ ≤ D₃ := fun z ↦ by
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_zsmul,
      Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id]
    have hsh_z := hsh z
    generalize hp_eq : valueMultiplicity F 1 z = p at hsh_z
    generalize hq_eq : valueMultiplicity G 1 z = q at hsh_z
    have hFp : targetDivisor F 1 z = (p : ℤ) := by rw [← hp_eq, ← int_cast_valueMultiplicity]
    have hGq : targetDivisor G 1 z = (q : ℤ) := by rw [← hq_eq, ← int_cast_valueMultiplicity]
    have htrunc : ∀ (g : ℂ → ℂ) (k : ℕ), targetDivisor g 1 z = k →
        (targetDivisor g 1).truncate₁ z = if k = 0 then 0 else 1 := fun g k hk ↦ by
      rw [Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
        hk]; cases k <;> simp
    have hf1 : filterDivisor (· = 1) (targetDivisor F 1) z = if p = 1 then 1 else 0 := by
      by_cases hp1 : p = 1 <;> simp [filterDivisor_apply, hFp, hp1]
    have hdm : D₂ z = if 0 < p ∧ p ≠ q then 1 else 0 := by
      rw [show D₂ = diffMultDivisor F G 1 from rfl, diffMultDivisor_apply, hp_eq, hq_eq]
    simp only [D₁, D₃, Function.locallyFinsuppWithin.coe_add,
      Function.locallyFinsuppWithin.coe_sub, Pi.add_apply, Pi.sub_apply,
      htrunc F p hFp, htrunc G q hGq, hf1, hFp, hGq]
    rw [hdm]
    have hpq : p = q ∨ (t + 1 ≤ p ∧ t + 1 ≤ q) := by omega
    split_ifs <;> omega
  have hlog_le := Function.locallyFinsuppWithin.logCounting_le hD_le hr
  rw [map_add, map_zsmul, map_zsmul] at hlog_le
  simp only [Pi.add_apply, Pi.smul_apply] at hlog_le
  simp only [zsmul_eq_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_one] at hlog_le
  have hD₁_eq : D₁.logCounting r =
      reducedCountingFn F 1 r + reducedCountingFn G 1 r - countingFnPred F 1 (· = 1) r := by
    simp only [D₁, map_sub, map_add, Pi.sub_apply, Pi.add_apply,
      ← reducedCountingFn_eq_truncate, ← countingFnPred_def]
  have hD₃_eq : D₃.logCounting r = countingFn F 1 r + countingFn G 1 r := by
    simp only [D₃, map_add, Pi.add_apply, ← countingFn_eq_targetDivisor]
  rw [hD₁_eq, ← diffMultCountingFn_def, hD₃_eq] at hlog_le; linarith

private lemma filterDivisor_ge_nonneg (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    0 ≤ filterDivisor P D z := by
  classical
  simp only [filterDivisor_apply]; split_ifs with h <;> [exact h.1.le; exact le_rfl]

private lemma reducedFilterDivisor_nonneg (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ)
    (z : ℂ) : 0 ≤ reducedFilterDivisor P D z := by
  classical
  simp only [reducedFilterDivisor_apply]; split_ifs <;> omega

private lemma poleMultiplicity_hTerm_le_of_non_pole_non_one {F : ℂ → ℂ} {m : ℕ}
    (hF : Meromorphic F) (β : Fin m → ℂ) (z₀ : ℂ)
    (hntop : valueMultiplicity F ⊤ z₀ = 0) (hn1 : valueMultiplicity F 1 z₀ = 0) :
    (poleMultiplicity (hTerm F) z₀ : ℤ) ≤
      filterDivisor (2 ≤ ·) (targetDivisor F 0) z₀ +
        (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀) +
        nonTargetDerivDivisor F ({0, 1} ∪ Finset.image β Finset.univ) z₀ := by
  classical
  have h0_nn := filterDivisor_ge_nonneg (2 ≤ ·) (targetDivisor F 0) z₀
  have hsumβ_nn : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀ :=
    Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
  have hntd_nn : 0 ≤ nonTargetDerivDivisor F ({0, 1} ∪ Finset.image β Finset.univ) z₀ := by
    simp only [nonTargetDerivDivisor_apply]; split_ifs <;> omega
  by_cases hconst : ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hH0 : hTerm F =ᶠ[codiscrete ℂ] 0 := hw.codiscrete_deriv.mono fun z hz ↦ by
      simp [hTerm_def, show deriv F z = 0 by simpa [deriv_const] using hz]
    have hpm : poleMultiplicity (hTerm F) z₀ = 0 := by
      rw [poleMultiplicity_def, divisor_apply (meromorphic_hTerm hF).meromorphicOn (mem_univ z₀),
        meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hH0 z₀)]; simp
    rw [hpm]; simp only [Nat.cast_zero]; linarith
  · have hF_nt := meromorphicOrderAt_ne_top_of_nonconst hF hconst z₀
    have hF_nn : 0 ≤ meromorphicOrderAt F z₀ := by
      rw [valueMultiplicity_top_eq_poleMultiplicity, poleMultiplicity_def,
        divisor_apply hF.meromorphicOn (mem_univ z₀)] at hntop
      lift meromorphicOrderAt F z₀ to ℤ using hF_nt with n hn
      simp only [WithTop.untop₀_coe] at hntop; exact_mod_cast (by omega : 0 ≤ n)
    have hF1_nn : 0 ≤ meromorphicOrderAt (fun w ↦ F w - 1) z₀ :=
      (meromorphicOrderAt_add (hF z₀) (MeromorphicAt.const (-1) z₀)).trans' <|
        le_min hF_nn (analyticAt_const (v := (-1 : ℂ))).meromorphicOrderAt_nonneg
    have hF1_ord :=
      ord_eq_zero_of_valueMultiplicity_zero hF hconst 1 z₀ hF1_nn (by simpa using hn1)
    have hd_nt : meromorphicOrderAt (deriv F) z₀ ≠ ⊤ := fun htop ↦
      not_deriv_eventuallyEq_zero_of_nonconst hF hconst
        (hF.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z₀, htop⟩)
    have hd_nn : 0 ≤ meromorphicOrderAt (deriv F) z₀ := by
      obtain ⟨u, hu_an, hu_eq⟩ := (hF z₀).meromorphicOrderAt_nonneg_iff.mp hF_nn
      rw [meromorphicOrderAt_congr hu_eq.nhdsNE_deriv]
      exact hu_an.deriv.meromorphicOrderAt_nonneg
    by_cases hd0 : meromorphicOrderAt (deriv F) z₀ = 0
    · have hnn := hTerm_order_ge_of_non_one hF hF1_ord le_rfl
        (meromorphicOrderAt_logDeriv_nonneg (hF.deriv z₀) hd0)
      have hpm : poleMultiplicity (hTerm F) z₀ = 0 := by
        rw [poleMultiplicity_def,
          divisor_apply (meromorphic_hTerm hF).meromorphicOn (mem_univ z₀)]
        have := WithTop.untop₀_nonneg.mpr hnn; omega
      rw [hpm]; simp only [Nat.cast_zero]; linarith
    · have hpm_le1 : (poleMultiplicity (hTerm F) z₀ : ℤ) ≤ 1 := by
        have hneg1 := hTerm_order_ge_of_non_one hF hF1_ord (WithTop.coe_le_coe.mpr (by norm_num))
          (TauCeti.Contour.neg_one_le_meromorphicOrderAt_logDeriv (hF.deriv z₀))
        rw [poleMultiplicity_def,
          divisor_apply (meromorphic_hTerm hF).meromorphicOn (mem_univ z₀)]
        cases ho : meromorphicOrderAt (hTerm F) z₀ with
        | top => simp
        | coe k => rw [ho] at hneg1; have := WithTop.coe_le_coe.mp hneg1; simp; omega
      have hd_div_pos : 0 < divisor (deriv F) univ z₀ := by
        rw [divisor_apply hF.deriv.meromorphicOn (mem_univ z₀)]
        lift meromorphicOrderAt (deriv F) z₀ to ℤ using hd_nt with n hn
        have hn_nn : 0 ≤ n := WithTop.coe_le_coe.mp (by simpa [← hn] using hd_nn)
        have hn_ne : n ≠ 0 := fun h0 ↦ hd0 (by rw [h0]; rfl)
        simpa [WithTop.untop₀_coe] using (by omega : 0 < n)
      have hge2 : ∀ b : ℂ, 0 < valueMultiplicity F b z₀ → 2 ≤ valueMultiplicity F b z₀ := by
        intro b hpos
        have hne1 : valueMultiplicity F b z₀ ≠ 1 := fun h1 ↦ by
          have h1b : meromorphicOrderAt (fun w ↦ F w - b) z₀ = (1 : ℤ) := by
            simpa using ord_eq_of_valueMultiplicity_coe_pos hF hconst b z₀ Nat.one_pos h1
          have hd_sub := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
            (by norm_num : ((1 : ℤ) : ℂ) ≠ 0) h1b
          rw [show deriv (fun w ↦ F w - b) = deriv F from funext fun _ ↦ deriv_sub_const b,
            sub_self] at hd_sub
          exact hd0 hd_sub
        omega
      have hF0_eq : (fun w ↦ F w - 0) = F := funext fun w ↦ sub_zero _
      by_cases h0 : 0 < valueMultiplicity F 0 z₀
      · have h2 := hge2 0 h0
        have hfilt : 2 ≤ filterDivisor (2 ≤ ·) (targetDivisor F 0) z₀ := by
          simp only [filterDivisor_apply]; split_ifs with h
          · rw [← int_cast_valueMultiplicity F 0 z₀]; exact_mod_cast h2
          · exact absurd ⟨(valueMultiplicity_pos_iff F 0 z₀).mp h0,
              (valueMultiplicity_def F 0 z₀).symm ▸ h2⟩ h
        linarith
      · have h0_eq : valueMultiplicity F 0 z₀ = 0 := by omega
        by_cases hβj : ∃ j : Fin m, 0 < valueMultiplicity F (β j) z₀
        · obtain ⟨j, hj⟩ := hβj; have h2 := hge2 (β j) hj
          have hred : reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀ = 1 := by
            simp only [reducedFilterDivisor_apply]
            split_ifs with h <;> [rfl; exact absurd ⟨(valueMultiplicity_pos_iff F (β j) z₀).mp hj,
              (valueMultiplicity_def F (β j) z₀).symm ▸ h2⟩ h]
          have hsum_ge : 1 ≤ ∑ i : Fin m,
              reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β i)) z₀ :=
            hred.symm.trans_le (Finset.single_le_sum
              (fun i _ ↦ reducedFilterDivisor_nonneg _ _ z₀) (Finset.mem_univ j))
          linarith
        · push Not at hβj
          have hntd : nonTargetDerivDivisor F ({0, 1} ∪ Finset.image β Finset.univ) z₀ = 1 := by
            simp only [nonTargetDerivDivisor_apply]; split_ifs with h
            · rfl
            · refine absurd ⟨hd_div_pos, ?_, fun b hb ↦ ?_⟩ h
              · rw [divisor_apply hF.meromorphicOn (mem_univ z₀)]
                exact WithTop.untop₀_nonneg.mpr hF_nn
              · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_image, Finset.mem_univ, true_and] at hb
                rcases hb with (rfl | rfl) | ⟨j, rfl⟩
                · rw [← WithTop.coe_zero, valueMultiplicity_coe_eq_zeroMultiplicity,
                    zeroMultiplicity_def, hF0_eq] at h0_eq; rw [hF0_eq]; omega
                · rw [divisor_apply
                    (hF.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z₀), hF1_ord]; simp
                · have hj0 : valueMultiplicity F (β j) z₀ = 0 := Nat.eq_zero_of_le_zero (hβj j)
                  rw [valueMultiplicity_coe_eq_zeroMultiplicity, zeroMultiplicity_def] at hj0
                  omega
          linarith

private lemma meromorphicOrderAt_sub_one_at_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {z₀ : ℂ}
    (hp : 0 < valueMultiplicity f ⊤ z₀) :
    meromorphicOrderAt (fun w ↦ f w - 1) z₀ = (-(valueMultiplicity f ⊤ z₀ : ℤ) : WithTop ℤ) := by
  have hnt := meromorphicOrderAt_ne_top_of_nonconst hf hf_nc z₀
  lift meromorphicOrderAt f z₀ to ℤ using hnt with n hn
  have hpm_eq : (valueMultiplicity f ⊤ z₀ : ℤ) = -n := by
    rw [valueMultiplicity_top_eq_poleMultiplicity, poleMultiplicity_def,
      divisor_apply hf.meromorphicOn (mem_univ z₀), ← hn, WithTop.untop₀_coe] at hp ⊢; omega
  have hlt : meromorphicOrderAt f z₀ < 0 := by rw [← hn]; exact WithTop.coe_lt_coe.mpr (by omega)
  have hsub : (fun w ↦ f w - 1) = f + fun _ ↦ (-1 : ℂ) := funext fun w ↦ sub_eq_add_neg _ _
  rw [hsub, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-1) z₀)
    (hlt.trans_le analyticAt_const.meromorphicOrderAt_nonneg), ← hn,
    show n = -(valueMultiplicity f ⊤ z₀ : ℤ) by omega]; push_cast; rfl

/-- When two meromorphic functions share both one and infinity with weight zero, the pole
counting function of their auxiliary logarithmic-derivative difference `fnH F G` is bounded by
multiple zeros, multiple target points outside zero and one, shared-value multiplicity
differences, non-target critical points, and small error terms. -/
theorem lemma_2_3 {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (h1 : SharesValue F G 1 0) (htop : SharesValue F G ⊤ 0)
    {m : ℕ} (β : Fin m → ℂ) :
    ∃ R₁ R₂ : ℝ → ℝ, IsSmallError F R₁ ∧ IsSmallError G R₂ ∧
      ∀ r ≥ 1,
        countingFn (fnH F G) ⊤ r ≤
          countingFnPred F 0 (2 ≤ ·) r + countingFnPred G 0 (2 ≤ ·) r +
            (∑ j : Fin m, reducedCountingFnPred F (β j) (2 ≤ ·) r) +
            (∑ j : Fin m, reducedCountingFnPred G (β j) (2 ≤ ·) r) +
            diffMultCountingFn F G 1 r + diffMultCountingFn F G ⊤ r +
            nonTargetDerivCountingFn F ({0, 1} ∪ Finset.image β Finset.univ) r +
            nonTargetDerivCountingFn G ({0, 1} ∪ Finset.image β Finset.univ) r +
            R₁ r + R₂ r := by
  classical
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, IsSmallError.zero F, IsSmallError.zero G, fun r hr ↦ ?_⟩
  let S : Finset ℂ := {0, 1} ∪ Finset.image β Finset.univ
  let D_rhs : Function.locallyFinsupp ℂ ℤ :=
    filterDivisor (2 ≤ ·) (targetDivisor F 0) + filterDivisor (2 ≤ ·) (targetDivisor G 0) +
      (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j))) +
      (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor G (β j))) +
      diffMultDivisor F G 1 + diffMultDivisor F G ⊤ +
      nonTargetDerivDivisor F S + nonTargetDerivDivisor G S
  have hD_expand : ∀ z₀, D_rhs z₀ = filterDivisor (2 ≤ ·) (targetDivisor F 0) z₀ +
      filterDivisor (2 ≤ ·) (targetDivisor G 0) z₀ +
      (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀) +
      (∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor G (β j)) z₀) +
      diffMultDivisor F G 1 z₀ + diffMultDivisor F G ⊤ z₀ +
      nonTargetDerivDivisor F S z₀ + nonTargetDerivDivisor G S z₀ := fun z₀ ↦ by
    simp only [D_rhs, Function.locallyFinsuppWithin.coe_add,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply, Pi.add_apply]
  have hdiv_le : (divisor (fnH F G) univ)⁻ ≤ D_rhs := fun z₀ ↦ by
    have hneg_eq : (divisor (fnH F G) univ)⁻ z₀ = (poleMultiplicity (fnH F G) z₀ : ℤ) := by
      rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    rw [hneg_eq]
    have h0F := filterDivisor_ge_nonneg (2 ≤ ·) (targetDivisor F 0) z₀
    have h0G := filterDivisor_ge_nonneg (2 ≤ ·) (targetDivisor G 0) z₀
    have hβF : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor F (β j)) z₀ :=
      Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
    have hβG : 0 ≤ ∑ j : Fin m, reducedFilterDivisor (2 ≤ ·) (targetDivisor G (β j)) z₀ :=
      Finset.sum_nonneg fun _ _ ↦ reducedFilterDivisor_nonneg _ _ z₀
    have hd_nn : ∀ a, 0 ≤ diffMultDivisor F G a z₀ := fun a ↦ by
      simp only [diffMultDivisor_apply]; split_ifs <;> omega
    have hnt_nn : ∀ f : ℂ → ℂ, 0 ≤ nonTargetDerivDivisor f S z₀ := fun f ↦ by
      simp only [nonTargetDerivDivisor_apply]; split_ifs <;> omega
    have hD_nn : 0 ≤ D_rhs z₀ := by
      rw [hD_expand]; linarith [hd_nn 1, hd_nn ⊤, hnt_nn F, hnt_nn G]
    have h_sh1 := (sharesValue_zero_iff F G 1).mp h1 z₀
    have h_shT := (sharesValue_zero_iff F G ⊤).mp htop z₀
    have hnc_of_pos : ∀ {f : ℂ → ℂ} {a : WithTop ℂ},
        0 < valueMultiplicity f a z₀ → ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rintro f a hp ⟨w, hw⟩
      rw [valueMultiplicity_congr_codiscrete hw, valueMultiplicity_const] at hp; omega
    have hshared : ∀ (a : WithTop ℂ) (kF kG : ℤ), 0 < valueMultiplicity F a z₀ →
        meromorphicOrderAt (fun w ↦ F w - 1) z₀ = (kF : WithTop ℤ) →
        meromorphicOrderAt (fun w ↦ G w - 1) z₀ = (kG : WithTop ℤ) →
        (kF : ℂ) ≠ 0 → (kG : ℂ) ≠ 0 →
        (valueMultiplicity F a z₀ = valueMultiplicity G a z₀ → kF = kG) →
        diffMultDivisor F G a z₀ ≤ D_rhs z₀ → (poleMultiplicity (fnH F G) z₀ : ℤ) ≤ D_rhs z₀ := by
      intro a kF kG hpF hordF hordG hkF hkG hm_eq hdiff_le
      obtain ⟨AF, hAF_an, hAF_eq⟩ := hTerm_principal_of_orders hF hkF hordF
      obtain ⟨AG, hAG_an, hAG_eq⟩ := hTerm_principal_of_orders hG hkG hordG
      rw [poleMultiplicity_fnH_of_principal hF hG hAF_an hAG_an hAF_eq hAG_eq]
      split_ifs with hceq
      · simpa only [Nat.cast_zero] using hD_nn
      · have hpq : valueMultiplicity F a z₀ ≠ valueMultiplicity G a z₀ :=
          fun h ↦ (fun hk ↦ hceq (by simp [hk])) (hm_eq h)
        have hdiff1 : diffMultDivisor F G a z₀ = 1 := by
          rw [diffMultDivisor_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpF, hpq⟩ h
        simpa only [Nat.cast_one] using hdiff1 ▸ hdiff_le
    by_cases hpT : 0 < valueMultiplicity F ⊤ z₀
    · have hqT := h_shT.mp hpT
      refine hshared ⊤ (-(valueMultiplicity F ⊤ z₀ : ℤ)) (-(valueMultiplicity G ⊤ z₀ : ℤ)) hpT
        (meromorphicOrderAt_sub_one_at_pole hF (hnc_of_pos hpT) hpT)
        (meromorphicOrderAt_sub_one_at_pole hG (hnc_of_pos hqT) hqT)
        (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
        (fun h ↦ by omega) (by rw [hD_expand]; linarith [hd_nn 1, hnt_nn F, hnt_nn G])
    · by_cases hp1 : 0 < valueMultiplicity F 1 z₀
      · have hq1 := h_sh1.mp hp1
        refine hshared 1 (valueMultiplicity F 1 z₀ : ℤ) (valueMultiplicity G 1 z₀ : ℤ) hp1
          (ord_eq_of_valueMultiplicity_coe_pos hF (hnc_of_pos hp1) 1 z₀ hp1 (by simp))
          (ord_eq_of_valueMultiplicity_coe_pos hG (hnc_of_pos hq1) 1 z₀ hq1 (by simp))
          (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
          (fun h ↦ by omega) (by rw [hD_expand]; linarith [hd_nn ⊤, hnt_nn F, hnt_nn G])
      · have hpT0 : valueMultiplicity F ⊤ z₀ = 0 := by omega
        have hp10 : valueMultiplicity F 1 z₀ = 0 := by omega
        have hqT0 : valueMultiplicity G ⊤ z₀ = 0 :=
          by_contra fun hne ↦ hpT (h_shT.mpr (Nat.pos_of_ne_zero hne))
        have hq10 : valueMultiplicity G 1 z₀ = 0 :=
          by_contra fun hne ↦ hp1 (h_sh1.mpr (Nat.pos_of_ne_zero hne))
        have hle_sum : poleMultiplicity (fnH F G) z₀ ≤
            poleMultiplicity (hTerm F) z₀ + poleMultiplicity (hTerm G) z₀ := by
          have hneg : poleMultiplicity (-hTerm G) z₀ = poleMultiplicity (hTerm G) z₀ := by
            rw [poleMultiplicity_def, poleMultiplicity_def,
              divisor_apply (meromorphic_hTerm hG).neg.meromorphicOn (mem_univ z₀),
              divisor_apply (meromorphic_hTerm hG).meromorphicOn (mem_univ z₀),
              ← meromorphicOrderAt_neg]
          rw [fnH_eq_sub_hTerm, show (fun z ↦ hTerm F z - hTerm G z) = hTerm F + (-hTerm G) from
            funext fun z ↦ sub_eq_add_neg _ _]
          exact (poleMultiplicity_add_le (meromorphic_hTerm hF)
            (meromorphic_hTerm hG).neg z₀).trans (by rw [hneg])
        have hbdF := poleMultiplicity_hTerm_le_of_non_pole_non_one hF β z₀ hpT0 hp10
        have hbdG := poleMultiplicity_hTerm_le_of_non_pole_non_one hG β z₀ hqT0 hq10
        have : (poleMultiplicity (fnH F G) z₀ : ℤ) ≤
            (poleMultiplicity (hTerm F) z₀ : ℤ) + (poleMultiplicity (hTerm G) z₀ : ℤ) := by
          exact_mod_cast hle_sum
        rw [hD_expand]; linarith [hd_nn 1, hd_nn ⊤]
  have hlog_le := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  rw [show (divisor (fnH F G) univ)⁻.logCounting r = countingFn (fnH F G) ⊤ r by
    rw [countingFn_def, logCounting_top]] at hlog_le
  have hDrhs_eq : D_rhs.logCounting r =
      countingFnPred F 0 (2 ≤ ·) r + countingFnPred G 0 (2 ≤ ·) r +
        (∑ j : Fin m, reducedCountingFnPred F (β j) (2 ≤ ·) r) +
        (∑ j : Fin m, reducedCountingFnPred G (β j) (2 ≤ ·) r) +
        diffMultCountingFn F G 1 r + diffMultCountingFn F G ⊤ r +
        nonTargetDerivCountingFn F S r + nonTargetDerivCountingFn G S r := by
    simp only [D_rhs, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
      ← countingFnPred_def, ← reducedCountingFnPred_def, ← diffMultCountingFn_def,
      ← nonTargetDerivCountingFn_def]
  rw [hDrhs_eq] at hlog_le; simpa [S, add_zero] using hlog_le

/-- Valiron's polynomial characteristic identity: composing a meromorphic function with a nonzero
complex polynomial scales its Nevanlinna characteristic by the polynomial degree up to a bounded
remainder. -/
theorem lemma_2_5 {f : ℂ → ℂ} (hf : Meromorphic f) (P : ℂ[X]) (hP : P ≠ 0) :
    (fun r ↦ characteristic (fun z ↦ P.eval (f z)) ⊤ r -
        (P.natDegree : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) :=
  isBigO_characteristic_polynomial_comp_sub hP hf

end MainLemmas

end Papers.arxiv_2009_12854
