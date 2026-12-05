module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George P. Yanev, "Exponential and
   Hypoexponential Distributions: Some Characterizations", arXiv:2012.08498 (v1),
   https://arxiv.org/abs/2012.08498, DOI: https://doi.org/10.3390/math8122207. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2012_08498.LagrangeWeights
public import Papers.arxiv_2012_08498.LaplaceTransforms
public import Papers.arxiv_2012_08498.LeibnizRecursion

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.PDF

/-!
# Characterization Theorems for Exponential and Hypoexponential Distributions

This module formalizes Yanev's main characterization theorems and corollaries for exponential and
unit-exponential distributions via densities of positive linear combinations of i.i.d. random
variables.

## Main results

* `Papers.«arxiv-2012.08498».theorem1_exponential_of_linComb_density`, `theorem1_iff_exponential`:
  Theorem 1 (Eq. (2)), characterizing exponential laws `Exp(r)` (`r > 0`) via the
  Lagrange-weighted density of `∑ᵢ μᵢ Xᵢ` for distinct positive weights `μ₁, …, μₙ` (`n ≥ 2`).
* `Papers.«arxiv-2012.08498».corollary1_exponential_of_harmonic_density`,
  `corollary1_iff_exponential`: Corollary 2 (Eq. (5); referred to as Corollary 1 in manuscript
  prose), specializing to harmonic weights `μ_j = 1 / j` (`j = 1, …, n`), together with
  `arnoldVillasenor_two_vars_iff` for `n = 2`.
* `Papers.«arxiv-2012.08498».theorem2_unit_exponential_of_survival_density`,
  `theorem2_iff_unit_exponential`: Theorem 3 (Eq. (6); referred to as Theorem 2 in manuscript
  prose), characterizing the unit exponential law `Exp(1)` via the Lagrange-weighted
  survival-function density of `∑ᵢ μᵢ Xᵢ`.
* `Papers.«arxiv-2012.08498».corollary2_unit_exponential_of_harmonic_survival_density`,
  `corollary2_iff_unit_exponential`: Corollary 4 (Eq. (7); referred to as Corollary 2 in
  manuscript prose), specializing Theorem 3 to harmonic weights `μ_j = 1 / j`.
* `Papers.«arxiv-2012.08498».joint_hypotheses_nonvacuous_expMeasure`: concrete instantiation on
  the product space `(Fin 2 → ℝ, Measure.pi (fun _ => expMeasure 1))` with weights `(1, 1/2)`
  verifying that all standing and density hypotheses hold jointly.

## Source correspondence

* `main.tex` (`arXiv:2012.08498v1`):
  - Section 1, Theorem 1 (Eq. (2)), Section 3 proof (Eqs. (12)–(23)),
    and Section 4 `iff` remark: `theorem1_exponential_of_linComb_density`,
    `theorem1_iff_exponential`.
  - Section 1, Corollary 2 (Eq. (5); Corollary 1 in prose) and Section 4 Arnold–Villaseñor
    `n = 2` remark: `corollary1_exponential_of_harmonic_density`, `corollary1_iff_exponential`,
    `arnoldVillasenor_two_vars_iff`.
  - Section 1, Theorem 3 (Eq. (6); Theorem 2 in prose) and Section 3 proof (Eqs. (24)–(28)):
    `theorem2_unit_exponential_of_survival_density`, `theorem2_iff_unit_exponential`.
  - Section 1, Corollary 4 (Eq. (7); Corollary 2 in prose):
    `corollary2_unit_exponential_of_harmonic_survival_density`, `corollary2_iff_unit_exponential`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08498

private lemma frequently_nhdsNE_zero_of_Ioo {P : ℝ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ t : ℝ, 0 < t → t < δ → P t) :
    ∃ᶠ t in 𝓝[≠] (0 : ℝ), P t := by
  rw [frequently_nhdsWithin_iff]
  have hcl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) δ) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨min (δ / 2) (ε / 2),
      ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine (mem_closure_iff_frequently.mp hcl).mono fun t ht => ?_
  exact ⟨hP t ht.1 ht.2, ht.1.ne'⟩

private lemma setIntegral_Ioi_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0)) :
    (∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in Set.Ioi (0 : ℝ), f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : IntegrableOn (fun x => ∑ i ∈ s, f i x) (Set.Ioi 0) := by
      have hf' : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hf
      revert hf'
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert b s' hb ih' =>
        intro hf'
        have h1 : ∀ x, (∑ i ∈ insert b s', f i x) = f b x + ∑ i ∈ s', f i x :=
          fun x => Finset.sum_insert hb
        simp_rw [h1]
        exact (hf' b (Finset.mem_insert_self b s')).add
          (ih' fun x hx => hf' x (Finset.mem_insert_of_mem hx))
    have h1 : ∀ x, (∑ i ∈ insert a s, f i x) = f a x + ∑ i ∈ s, f i x :=
      fun x => Finset.sum_insert ha
    simp_rw [h1]
    rw [Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

private lemma exists_pos_radius_laplaceTransform_pos
    {Ω : Type*} [MeasurableSpace Ω] {X₀ : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hCramer : CramersCondition X₀ P)
    {n : ℕ} (μ : Fin n → ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ i : Fin n, 0 < laplaceTransform X₀ P (μ i * t) := by
  obtain ⟨t₀, ht₀, hint⟩ := (cramersCondition_iff X₀ P).mp hCramer
  have hφ_an : AnalyticOnNhd ℝ (laplaceTransform X₀ P) (Set.Ioi (-t₀)) :=
    analyticOnNhd_laplaceTransform_Ioi hX₀_nonneg ht₀ hint
  have hφ_cont : ContinuousAt (laplaceTransform X₀ P) 0 :=
    (hφ_an 0 (by rw [Set.mem_Ioi]; linarith)).continuousAt
  have h_nhd : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < laplaceTransform X₀ P (μ i * t) := by
    rw [eventually_all_finset]
    intro i _
    have hcomp : ContinuousAt (fun t : ℝ => laplaceTransform X₀ P (μ i * t)) 0 :=
      hφ_cont.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _)
    have hpos0 : 0 < (fun t : ℝ => laplaceTransform X₀ P (μ i * t)) 0 := by
      simp [laplaceTransform_zero]
    exact hcomp.eventually (Ioi_mem_nhds hpos0)
  rcases Metric.mem_nhds_iff.mp h_nhd with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun t ht i => hball ?_ i (Finset.mem_univ i)⟩
  simpa [Real.dist_eq] using ht

/-- **Theorem 1** (`arXiv:2012.08498v1`, Section 1, Eq. (2)):
Let `X₁, …, Xₙ` (`n ≥ 2`) be independent copies of a nonnegative random variable `X₀` with
density `f` satisfying Cramér's condition. If for fixed pairwise distinct positive weights
`μ₁, …, μₙ`, the linear combination `∑ᵢ μᵢ Xᵢ` has density
`gₙ(x) = ∑ⱼ (ℓⱼ / μⱼ) f(x / μⱼ)` on `x ≥ 0`, then `X₀ ~ Exp(r)` for some `r > 0`. -/
theorem theorem1_exponential_of_linComb_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hX₀_law : HasLaw X₀ (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then f x else 0)) P)
    (hCramer : CramersCondition X₀ P)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_inj : Function.Injective μ)
    (hg_nn : ∀ x, 0 ≤ x →
      0 ≤ ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j))
    (hsum_law : HasLaw (fun ω => ∑ i : Fin n, μ i * X i ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)
        else 0)) P) :
    ∃ r > 0, HasLaw X₀ (expMeasure r) P := by
  have hμ_ne : ∀ i, μ i ≠ 0 := fun i => (hμ_pos i).ne'
  set lam : Fin n → ℝ := fun i => (μ i)⁻¹
  have hlam_inj : Function.Injective lam := inv_injective.comp hμ_inj
  set phi : ℝ → ℝ := laplaceTransform X₀ P
  set g : ℝ → ℝ := fun x =>
    ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    exact measurable_const.mul (hf_meas.comp (measurable_id.div_const (μ j)))
  have h_wphi : ∀ t : ℝ, 0 ≤ t →
      ∏ i : Fin n, phi (μ i * t) = ∑ j : Fin n, lagrangeWeight n lam j * phi (μ j * t) := by
    intro t ht
    have hprod_eq : laplaceTransform (fun ω => ∑ i : Fin n, μ i * X i ω) P t =
        ∏ i : Fin n, phi (μ i * t) :=
      laplaceTransform_sum_const_mul hindep hident μ t
    have hdens_eq : laplaceTransform (fun ω => ∑ i : Fin n, μ i * X i ω) P t =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * g x :=
      laplaceTransform_eq_integral_density hg_meas hg_nn hsum_law ht
    have hint_j : ∀ j : Fin n,
        IntegrableOn (fun x : ℝ =>
          Real.exp (-t * x) *
            (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)))
          (Set.Ioi 0) := by
      intro j
      have hL_j : phi (μ j * t) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(μ j * t) * u) * f u :=
        laplaceTransform_eq_integral_density hf_meas hf_nn hX₀_law
          (mul_nonneg (hμ_pos j).le ht)
      have hint_u : Integrable (fun u : ℝ => Real.exp (-(t * μ j) * u) * f u)
          (volume.restrict (Set.Ioi 0)) := by
        by_contra hnot
        have hint_zero : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(t * μ j) * u) * f u = 0 :=
          integral_undef hnot
        have hphi_pos : 0 < phi (μ j * t) := by
          have hexp_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (-(μ j * t) * X₀ ω) :=
            ae_of_all _ fun _ => (Real.exp_pos _).le
          have hint_exp : Integrable (fun ω => Real.exp (-(μ j * t) * X₀ ω)) P := by
            refine Integrable.mono' (integrable_const (1 : ℝ))
              (Real.measurable_exp.comp_aemeasurable
                (hX₀_law.aemeasurable.const_mul (-(μ j * t)))).aestronglyMeasurable ?_
            filter_upwards [hX₀_nonneg] with ω hω
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (mul_nonneg (hμ_pos j).le ht)) hω
          have hphi_def : phi (μ j * t) = ∫ ω, Real.exp (-(μ j * t) * X₀ ω) ∂P := by
            simp [phi, laplaceTransform_def, mgf]
          rw [hphi_def]
          refine lt_of_le_of_ne (integral_nonneg_of_ae hexp_nn) fun hzero => ?_
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hexp_nn hint_exp).mp hzero.symm
          rcases hae0.exists with ⟨ω, hω0⟩
          exact (Real.exp_pos _).ne' hω0
        rw [mul_comm (μ j) t] at hL_j hphi_pos
        linarith
      have hint_scaled : IntegrableOn
          (fun u : ℝ => Real.exp (-t * (μ j * u)) *
            (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f ((μ j * u) / μ j)))
          (Set.Ioi 0) := by
        have h_eq_u :
            (fun u : ℝ => Real.exp (-t * (μ j * u)) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f ((μ j * u) / μ j))) =
              fun u : ℝ => ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
                (Real.exp (-(t * μ j) * u) * f u) := by
          ext u
          rw [mul_div_cancel_left₀ u (hμ_ne j)]
          ring_nf
        rw [h_eq_u]
        exact hint_u.const_mul _
      have hiff := integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-t * x) *
          (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)))
        0 (hμ_pos j)
      rw [mul_zero] at hiff
      exact hiff.mp hint_scaled
    rw [← hprod_eq, hdens_eq]
    have hsplit_sum :
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * g x) =
          ∑ j : Fin n, ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-t * x) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)) := by
      have hfn :
          (fun x : ℝ => Real.exp (-t * x) * g x) =
            fun x => ∑ j : Fin n, Real.exp (-t * x) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)) := by
        ext x
        simp [g, Finset.mul_sum]
      rw [hfn]
      exact setIntegral_Ioi_finset_sum Finset.univ _ fun j _ => hint_j j
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull :
        (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-t * x) *
            (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j))) =
          (∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) *
            ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * ((1 / μ j) * f (x / μ j)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
    have hL_j : phi (μ j * t) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(t * μ j) * u) * f u := by
      rw [mul_comm t (μ j)]
      exact laplaceTransform_eq_integral_density hf_meas hf_nn hX₀_law
        (mul_nonneg (hμ_pos j).le ht)
    have hint_u : IntegrableOn (fun u : ℝ => Real.exp (-(t * μ j) * u) * f u) (Set.Ioi 0) := by
      by_contra hnot
      have hzero := integral_undef hnot
      rw [hzero] at hL_j
      have hexp_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (-(μ j * t) * X₀ ω) :=
        ae_of_all _ fun _ => (Real.exp_pos _).le
      have hint_exp : Integrable (fun ω => Real.exp (-(μ j * t) * X₀ ω)) P := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (Real.measurable_exp.comp_aemeasurable
            (hX₀_law.aemeasurable.const_mul (-(μ j * t)))).aestronglyMeasurable ?_
        filter_upwards [hX₀_nonneg] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (hμ_pos j).le ht)) hω
      have hphi_def : phi (μ j * t) = ∫ ω, Real.exp (-(μ j * t) * X₀ ω) ∂P := by
        simp [phi, laplaceTransform_def, mgf]
      have hpos : 0 < phi (μ j * t) := by
        rw [hphi_def]
        refine lt_of_le_of_ne (integral_nonneg_of_ae hexp_nn) fun hzero' => ?_
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hexp_nn hint_exp).mp hzero'.symm
        rcases hae0.exists with ⟨ω, hω0⟩
        exact (Real.exp_pos _).ne' hω0
      linarith
    rw [hpull, integral_exp_neg_mul_scale_density (hμ_pos j), ← hL_j,
      lagrangeWeight_inv_eq hμ_ne hμ_inj j]
  obtain ⟨t₀, ht₀, hint⟩ := (cramersCondition_iff X₀ P).mp hCramer
  have hphi_an : AnalyticOnNhd ℝ phi (Set.Ioi (-t₀)) :=
    analyticOnNhd_laplaceTransform_Ioi hX₀_nonneg ht₀ hint
  have hphi0_an : AnalyticAt ℝ phi 0 := hphi_an 0 (by rw [Set.mem_Ioi]; linarith)
  have hphi0_val : phi 0 = 1 := laplaceTransform_zero X₀ P
  set psi : ℝ → ℝ := fun t => (phi t)⁻¹
  have hpsi0_an : AnalyticAt ℝ psi 0 := hphi0_an.inv (by rw [hphi0_val]; exact one_ne_zero)
  have hpsi0_val : psi 0 = 1 := by simp [psi, hphi0_val]
  obtain ⟨δ, hδ, hphi_pos⟩ := exists_pos_radius_laplaceTransform_pos hX₀_nonneg hCramer μ
  have h_rec_Ioo : ∀ t : ℝ, 0 < t → t < δ →
      ∑ j : Fin n, lagrangeWeight n lam j * ∏ i ∈ Finset.univ.erase j, psi (μ i * t) = 1 := by
    intro t ht0 htd
    have ht_abs : |t| < δ := by rwa [abs_of_pos ht0]
    have hprod_ne : ∏ i : Fin n, phi (μ i * t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (hphi_pos t ht_abs i).ne'
    have hw := h_wphi t ht0.le
    have hdiv := congrArg (fun z : ℝ => z / ∏ i : Fin n, phi (μ i * t)) hw
    rw [div_self hprod_ne, Finset.sum_div] at hdiv
    refine Eq.trans ?_ hdiv.symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => phi (μ i * t)) (Finset.mem_univ j),
      mul_comm (lagrangeWeight n lam j) (phi (μ j * t)),
      mul_div_mul_left _ _ (hphi_pos t ht_abs j).ne', div_eq_mul_inv,
      ← Finset.prod_inv_distrib]
  have h_lhs_an : AnalyticAt ℝ
      (fun t => ∑ j : Fin n,
        lagrangeWeight n lam j * ∏ i ∈ Finset.univ.erase j, psi (μ i * t)) 0 := by
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod (Finset.univ.erase j) fun i _ => ?_)
    have hcomp : AnalyticAt ℝ (psi ∘ fun t : ℝ => μ i * t) 0 := by
      refine AnalyticAt.comp ?_ (analyticAt_const.mul analyticAt_id)
      simpa using hpsi0_an
    exact hcomp
  have h_rec_nhd : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∑ j : Fin n, lagrangeWeight n lam j * ∏ i ∈ Finset.univ.erase j, psi (μ i * t) = 1 :=
    (h_lhs_an.frequently_eq_iff_eventually_eq analyticAt_const).mp
      (frequently_nhdsNE_zero_of_Ioo hδ h_rec_Ioo)
  have hpsi_deriv_pos : 0 < deriv psi 0 := by
    have hdiff_phi : DifferentiableAt ℝ phi 0 := hphi0_an.differentiableAt
    have hd_inv : deriv psi 0 = -deriv phi 0 / phi 0 ^ 2 := by
      simpa [psi] using deriv_fun_inv'' hdiff_phi (by rw [hphi0_val]; exact one_ne_zero)
    rw [hd_inv, hphi0_val, one_pow, div_one]
    exact neg_deriv_laplaceTransform_zero_pos hCramer hf_meas hX₀_law
  have h_lin := analytic_eq_one_add_mul_of_lagrange_prod_eq_one hn hμ_pos hμ_inj
    hpsi0_an hpsi0_val h_rec_nhd
  set r : ℝ := (deriv psi 0)⁻¹
  have hr : 0 < r := inv_pos.mpr hpsi_deriv_pos
  have heq_inv : ∀ᶠ t in 𝓝 (0 : ℝ), (laplaceTransform X₀ P t)⁻¹ = 1 + r⁻¹ * t := by
    filter_upwards [h_lin] with t ht
    simpa [psi, phi, r, inv_inv] using ht
  exact ⟨r, hr, hasLaw_expMeasure_of_inv_laplaceTransform_eventuallyEq
    hX₀_nonneg hX₀_law.aemeasurable hCramer hr heq_inv⟩

private lemma lagrange_sum_exponentialPDFReal_nonneg
    {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_inj : Function.Injective μ)
    (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
      exponentialPDFReal r (x / μ j) := by
  set g : ℝ → ℝ := fun y =>
    ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
      exponentialPDFReal r (y / μ j)
  have hlam_pos : ∀ i : Fin n, 0 < r / μ i := fun i => div_pos hr (hμ_pos i)
  have hlam_inj : Function.Injective (fun i : Fin n => r / μ i) := by
    intro i j hij
    have hmul : r * μ j = r * μ i := (div_eq_div_iff (hμ_pos i).ne' (hμ_pos j).ne').mp hij
    exact hμ_inj (mul_left_cancel₀ hr.ne' hmul.symm)
  have h_eq_hypo : g x = TauCeti.Probability.hypoexponentialPDFReal (fun i => r / μ i) x := by
    by_cases hx0 : x = 0
    · subst hx0
      simp only [g, zero_div, exponentialPDFReal, gammaPDFReal, Real.rpow_one, Real.Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one, le_refl, ↓reduceIte, mul_zero, neg_zero,
        Real.exp_zero]
      rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ le_rfl]
      have hsum0 : ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * r = 0 := by
        have h0 := sum_lagrangeWeight_mul_pow_eq_zero hn hlam_inj (k := 1) le_rfl (by omega)
        have hrewrite :
            (∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * r) =
              ∑ j : Fin n, lagrangeWeight n (fun i => r / μ i) j * (r / μ j) ^ 1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlw : lagrangeWeight n (fun i => r / μ i) j =
              ∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i) := by
            simp only [lagrangeWeight_def]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            have hμi : μ i ≠ 0 := (hμ_pos i).ne'
            have hμj : μ j ≠ 0 := (hμ_pos j).ne'
            have hdiff : μ j - μ i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hμ_inj h.symm))
            field_simp [hr.ne', hμi, hμj, hdiff]
          rw [hlw, pow_one]
          ring
        rw [hrewrite, h0]
      exact hsum0
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hlam_pos hlam_inj hx_pos]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hμj : μ j ≠ 0 := (hμ_pos j).ne'
      have hx_div : 0 ≤ x / μ j := div_nonneg hx (hμ_pos j).le
      have hlw : lagrangeWeight n (fun i => r / μ i) j =
          ∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i) := by
        simp only [lagrangeWeight_def]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hμi : μ i ≠ 0 := (hμ_pos i).ne'
        have hdiff : μ j - μ i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hμ_inj h.symm))
        field_simp [hr.ne', hμi, hμj, hdiff]
      rw [← hlw, lagrangeWeight_def]
      simp only [exponentialPDFReal, gammaPDFReal, Real.rpow_one, Real.Gamma_one, div_one,
        sub_self, Real.rpow_zero, mul_one, ite_eq_left hx_div]
      have hexp_eq : Real.exp (-(r * (x / μ j))) = Real.exp (-(r / μ j * x)) := by
        congr 1
        ring
      rw [hexp_eq]
      field_simp [hμj]
  change 0 ≤ g x
  rw [h_eq_hypo]
  exact TauCeti.Probability.hypoexponentialPDFReal_nonneg (fun i => r / μ i) x

/-- **Theorem 1 (`iff` characterization)** (`arXiv:2012.08498v1`, Section 4, Concluding Remarks):
Under Cramér's condition on a nonnegative random variable `X₀` with density `f`, the linear
combination `∑ᵢ μᵢ Xᵢ` (`n ≥ 2`, pairwise distinct positive `μᵢ`) has density
`∑ⱼ (ℓⱼ / μⱼ) f(x / μⱼ)` on `[0, ∞)` if and only if `X₀ ~ Exp(r)` for some `r > 0`
(with `f = exponentialPDFReal r`). -/
theorem theorem1_iff_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hCramer : CramersCondition X₀ P)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_inj : Function.Injective μ) :
    (∃ (f : ℝ → ℝ), Measurable f ∧ (∀ x, 0 ≤ x → 0 ≤ f x) ∧
      HasLaw X₀ (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then f x else 0)) P ∧
      (∀ x, 0 ≤ x →
        0 ≤ ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)) ∧
      HasLaw (fun ω => ∑ i : Fin n, μ i * X i ω)
        (volume.withDensity fun x => ENNReal.ofReal
          (if 0 ≤ x then
            ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * f (x / μ j)
          else 0)) P) ↔
      ∃ r > 0, HasLaw X₀ (expMeasure r) P := by
  constructor
  · rintro ⟨f, hf_meas, hf_nn, hX₀_law, hg_nn, hsum_law⟩
    exact theorem1_exponential_of_linComb_density hn hindep hident hX₀_nonneg
      hf_meas hf_nn hX₀_law hCramer hμ_pos hμ_inj hg_nn hsum_law
  · rintro ⟨r, hr, hX₀_exp⟩
    have hXi_exp : ∀ i : Fin n, HasLaw (X i) (expMeasure r) P := fun i =>
      ⟨(hident i).aemeasurable_fst, (hident i).map_eq.trans hX₀_exp.map_eq⟩
    refine ⟨exponentialPDFReal r, measurable_exponentialPDFReal r,
      fun x _ => exponentialPDFReal_nonneg hr x, ?_,
      lagrange_sum_exponentialPDFReal_nonneg hn hr hμ_pos hμ_inj,
      hasLaw_sum_const_mul_expMeasure_withDensity (by omega : 1 ≤ n) hindep hr
        hXi_exp hμ_pos hμ_inj⟩
    have hdens : expMeasure r =
        volume.withDensity fun x =>
          ENNReal.ofReal (if 0 ≤ x then exponentialPDFReal r x else 0) := by
      rw [TauCeti.Probability.expMeasure_eq_withDensity r]
      refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
      rw [exponentialPDF_eq]
      by_cases hx : 0 ≤ x
      · simp [exponentialPDFReal, gammaPDFReal, hx]
      · simp [hx]
    rwa [← hdens]

private def harmonicWeight (n : ℕ) (j : Fin n) : ℝ :=
  1 / ((j : ℕ) + 1 : ℝ)

private lemma harmonicWeight_pos (n : ℕ) (j : Fin n) : 0 < harmonicWeight n j := by
  dsimp [harmonicWeight]
  positivity

private lemma harmonicWeight_injective (n : ℕ) : Function.Injective (harmonicWeight n) := by
  intro i j hij
  have h1 : ((i : ℕ) + 1 : ℝ) = ((j : ℕ) + 1 : ℝ) := by
    have := congrArg Inv.inv hij
    simpa [harmonicWeight] using this
  exact Fin.ext (by exact_mod_cast (add_right_cancel h1))

private lemma harmonic_lagrange_term (n : ℕ) (h : ℝ → ℝ) (x : ℝ) (j : Fin n) :
    ((∏ i ∈ Finset.univ.erase j,
        harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) /
      harmonicWeight n j) * h (x / harmonicWeight n j) =
      (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
        h (((j : ℕ) + 1 : ℝ) * x) := by
  have hw :
      (∏ i ∈ Finset.univ.erase j,
        harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) =
        (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) := by
    have hharm := lagrangeWeight_harmonic n j
    have hlw_eq : lagrangeWeight n (fun i : Fin n => (i : ℝ) + 1) j =
        ∏ i ∈ Finset.univ.erase j,
          harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i) := by
      have hinv := lagrangeWeight_inv_eq
        (fun i => (harmonicWeight_pos n i).ne') (harmonicWeight_injective n) j
      have hnode : (fun i : Fin n => (harmonicWeight n i)⁻¹) = fun i : Fin n => (i : ℝ) + 1 := by
        ext i
        simp [harmonicWeight]
      rwa [hnode] at hinv
    rwa [← hlw_eq]
  have hx_div : x / harmonicWeight n j = ((j : ℕ) + 1 : ℝ) * x := by
    simp [harmonicWeight, div_eq_mul_inv, mul_comm]
  have hdiv_μ :
      ((∏ i ∈ Finset.univ.erase j,
          harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) /
        harmonicWeight n j) =
        (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) := by
    rw [hw]
    simp [harmonicWeight, div_eq_mul_inv]
  rw [hdiv_μ, hx_div]

private lemma harmonic_density_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (h : ℝ → ℝ) :
    HasLaw (fun ω => ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
              h (((j : ℕ) + 1 : ℝ) * x)
        else 0)) P ↔
    HasLaw (fun ω => ∑ i : Fin n, harmonicWeight n i * X i ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            ((∏ i ∈ Finset.univ.erase j,
                harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) /
              harmonicWeight n j) * h (x / harmonicWeight n j)
        else 0)) P := by
  have hsum_fn : (fun ω => ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω) =
      fun ω => ∑ i : Fin n, harmonicWeight n i * X i ω := rfl
  have hdens_fn :
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
              h (((j : ℕ) + 1 : ℝ) * x)
        else 0)) =
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            ((∏ i ∈ Finset.univ.erase j,
                harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) /
              harmonicWeight n j) * h (x / harmonicWeight n j)
        else 0)) := by
    congr 1
    ext x
    congr 1
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ => (harmonic_lagrange_term n h x j).symm
    · simp [hx]
  rw [hsum_fn, hdens_fn]

/-- **Corollary 2** (`arXiv:2012.08498v1`, Section 1, Eq. (5); referred to as Corollary 1 in
manuscript prose):
Specialization of Theorem 1 to the harmonic weights `μ_j = 1 / (j + 1)` (`j : Fin n`, i.e.,
`1, 1/2, …, 1/n`): if `∑ⱼ (1 / (j + 1)) Xⱼ` has density
`∑ⱼ C(n, j + 1) (-1)^j (j + 1) f((j + 1) x)` on `x ≥ 0`, then `X₀ ~ Exp(r)` for some `r > 0`. -/
theorem corollary1_exponential_of_harmonic_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hX₀_law : HasLaw X₀ (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then f x else 0)) P)
    (hCramer : CramersCondition X₀ P)
    (hg_nn : ∀ x, 0 ≤ x →
      0 ≤ ∑ j : Fin n,
        (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
          f (((j : ℕ) + 1 : ℝ) * x))
    (hsum_law : HasLaw (fun ω => ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
              f (((j : ℕ) + 1 : ℝ) * x)
        else 0)) P) :
    ∃ r > 0, HasLaw X₀ (expMeasure r) P := by
  refine theorem1_exponential_of_linComb_density hn hindep hident hX₀_nonneg
    hf_meas hf_nn hX₀_law hCramer (harmonicWeight_pos n) (harmonicWeight_injective n)
    (fun x hx => ?_) ((harmonic_density_withDensity_eq f).mp hsum_law)
  simp_rw [harmonic_lagrange_term n f x]
  exact hg_nn x hx

/-- **Corollary 2 (`iff` characterization)** (`arXiv:2012.08498v1`, Section 1 & Section 4;
Corollary 1 in prose):
Harmonic-weight characterization of the exponential family for any `n ≥ 2`. -/
theorem corollary1_iff_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hCramer : CramersCondition X₀ P) :
    (∃ (f : ℝ → ℝ), Measurable f ∧ (∀ x, 0 ≤ x → 0 ≤ f x) ∧
      HasLaw X₀ (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then f x else 0)) P ∧
      (∀ x, 0 ≤ x →
        0 ≤ ∑ j : Fin n,
          (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
            f (((j : ℕ) + 1 : ℝ) * x)) ∧
      HasLaw (fun ω => ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω)
        (volume.withDensity fun x => ENNReal.ofReal
          (if 0 ≤ x then
            ∑ j : Fin n,
              (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
                f (((j : ℕ) + 1 : ℝ) * x)
          else 0)) P) ↔
      ∃ r > 0, HasLaw X₀ (expMeasure r) P := by
  rw [← theorem1_iff_exponential hn hindep hident hX₀_nonneg hCramer
    (harmonicWeight_pos n) (harmonicWeight_injective n)]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ (harmonic_density_withDensity_eq f)
  refine forall₂_congr fun x _ => ?_
  simp_rw [harmonic_lagrange_term n f x]

/-- **Arnold–Villaseñor (`n = 2`) Specialization** (`arXiv:2012.08498v1`, Section 4,
Concluding Remarks): for two i.i.d. nonnegative random variables `X₀, X₁` with density `f`
satisfying Cramér's condition, `X₀ + (1 / 2) X₁` has density `2 f(x) - 2 f(2 x)` on `[0, ∞)` if
and only if `X₀ ~ Exp(r)` for some `r > 0`. -/
theorem arnoldVillasenor_two_vars_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 2 → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin 2, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hCramer : CramersCondition X₀ P) :
    (∃ (f : ℝ → ℝ), Measurable f ∧ (∀ x, 0 ≤ x → 0 ≤ f x) ∧
      HasLaw X₀ (volume.withDensity fun x => ENNReal.ofReal (if 0 ≤ x then f x else 0)) P ∧
      (∀ x, 0 ≤ x → 0 ≤ 2 * f x - 2 * f (2 * x)) ∧
      HasLaw (fun ω => X 0 ω + (1 / 2 : ℝ) * X 1 ω)
        (volume.withDensity fun x =>
          ENNReal.ofReal (if 0 ≤ x then 2 * f x - 2 * f (2 * x) else 0)) P) ↔
      ∃ r > 0, HasLaw X₀ (expMeasure r) P := by
  rw [← corollary1_iff_exponential (le_refl 2) hindep hident hX₀_nonneg hCramer]
  have hsum_fn : (fun ω : Ω => ∑ j : Fin 2, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω) =
      fun ω => X 0 ω + (1 / 2 : ℝ) * X 1 ω := by
    ext ω
    norm_num [Fin.sum_univ_two]
  have hterm_fn : ∀ (f : ℝ → ℝ) (x : ℝ),
      (∑ j : Fin 2,
        (Nat.choose 2 ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
          f (((j : ℕ) + 1 : ℝ) * x)) = 2 * f x - 2 * f (2 * x) := by
    intro f x
    norm_num [Fin.sum_univ_two]
    ring
  constructor
  · rintro ⟨f, hf_meas, hf_nn, hX₀_law, hg_nn, hsum_law⟩
    refine ⟨f, hf_meas, hf_nn, hX₀_law, fun x hx => ?_, ?_⟩
    · simpa only [hterm_fn f x] using hg_nn x hx
    · rw [hsum_fn]
      convert hsum_law using 2
      ext x
      congr 1
      simp [hterm_fn f x]
  · rintro ⟨f, hf_meas, hf_nn, hX₀_law, hg_nn, hsum_law⟩
    refine ⟨f, hf_meas, hf_nn, hX₀_law, fun x hx => ?_, ?_⟩
    · simpa only [hterm_fn f x] using hg_nn x hx
    · rw [← hsum_fn]
      convert hsum_law using 2
      ext x
      congr 1
      simp [hterm_fn f x]

/-- **Theorem 3** (`arXiv:2012.08498v1`, Section 1, Eq. (6); referred to as Theorem 2 in
manuscript prose):
Let `X₁, …, Xₙ` (`n ≥ 2`) be independent copies of a nonnegative random variable `X₀` with
distribution function `F = cdf (P.map X₀)` and survival function `overline{F} = 1 - F`,
satisfying Cramér's condition. If for fixed pairwise distinct positive weights `μ₁, …, μₙ`, the
linear combination `∑ᵢ μᵢ Xᵢ` has density `∑ⱼ (ℓⱼ / μⱼ) (1 - F(x / μⱼ))` on `x ≥ 0`, then
`X₀ ~ Exp(1)` (unit exponential). -/
theorem theorem2_unit_exponential_of_survival_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hX₀_meas : AEMeasurable X₀ P)
    (hCramer : CramersCondition X₀ P)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_inj : Function.Injective μ)
    (hg_nn : ∀ x, 0 ≤ x →
      0 ≤ ∑ j : Fin n,
        ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
          (1 - cdf (P.map X₀) (x / μ j)))
    (hsum_law : HasLaw (fun ω => ∑ i : Fin n, μ i * X i ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
              (1 - cdf (P.map X₀) (x / μ j))
        else 0)) P) :
    HasLaw X₀ (expMeasure 1) P := by
  have hμ_ne : ∀ i, μ i ≠ 0 := fun i => (hμ_pos i).ne'
  set lam : Fin n → ℝ := fun i => (μ i)⁻¹
  have hlam_inj : Function.Injective lam := inv_injective.comp hμ_inj
  set phi : ℝ → ℝ := laplaceTransform X₀ P
  set surv : ℝ → ℝ := fun u => 1 - cdf (P.map X₀) u
  have hsurv_meas : Measurable surv :=
    measurable_const.sub (monotone_cdf (P.map X₀)).measurable
  have hsurv_nn : ∀ u, 0 ≤ surv u := fun u => sub_nonneg.mpr (cdf_le_one (P.map X₀) u)
  set g : ℝ → ℝ := fun x =>
    ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j)
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    exact measurable_const.mul (hsurv_meas.comp (measurable_id.div_const (μ j)))
  have hsum_div_mu : ∑ j : Fin n, lagrangeWeight n lam j / μ j = 0 := by
    have h0 := sum_lagrangeWeight_mul_pow_eq_zero hn hlam_inj (k := 1) le_rfl (by omega)
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [lam, div_eq_mul_inv]
  have h_wphi2 : ∀ t : ℝ, 0 < t →
      ∏ i : Fin n, phi (μ i * t) =
        -(1 / t) * ∑ j : Fin n, (lagrangeWeight n lam j / μ j) * phi (μ j * t) := by
    intro t ht
    have hprod_eq : laplaceTransform (fun ω => ∑ i : Fin n, μ i * X i ω) P t =
        ∏ i : Fin n, phi (μ i * t) :=
      laplaceTransform_sum_const_mul hindep hident μ t
    have hdens_eq : laplaceTransform (fun ω => ∑ i : Fin n, μ i * X i ω) P t =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * g x :=
      laplaceTransform_eq_integral_density hg_meas hg_nn hsum_law ht.le
    have hint_u : ∀ j : Fin n,
        IntegrableOn (fun u : ℝ => Real.exp (-(t * μ j) * u) * surv u) (Set.Ioi 0) := by
      intro j
      have hpos_rate : 0 < t * μ j := mul_pos ht (hμ_pos j)
      have hmeas_u : AEStronglyMeasurable (fun u : ℝ => Real.exp (-(t * μ j) * u) * surv u)
          (volume.restrict (Set.Ioi 0)) :=
        ((Real.measurable_exp.comp (measurable_const_mul (-(t * μ j)))).mul
          hsurv_meas).aestronglyMeasurable
      have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(t * μ j) * u)) (Set.Ioi 0) := by
        have hexp_int := integrableOn_exp_mul_Ioi (a := -(t * μ j)) (by linarith) 0
        simpa [mul_comm] using hexp_int
      refine Integrable.mono' hdom hmeas_u ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hsurv_nn u)]
      have hle1 : surv u ≤ 1 := by
        have hnonneg_cdf : 0 ≤ cdf (P.map X₀) u := cdf_nonneg (P.map X₀) u
        dsimp [surv]
        linarith
      nlinarith [Real.exp_pos (-(t * μ j) * u)]
    have hint_j : ∀ j : Fin n,
        IntegrableOn (fun x : ℝ =>
          Real.exp (-t * x) *
            (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j)))
          (Set.Ioi 0) := by
      intro j
      have hint_scaled : IntegrableOn
          (fun u : ℝ => Real.exp (-t * (μ j * u)) *
            (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv ((μ j * u) / μ j)))
          (Set.Ioi 0) := by
        have h_eq_u :
            (fun u : ℝ => Real.exp (-t * (μ j * u)) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv ((μ j * u) / μ j))) =
              fun u : ℝ => ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
                (Real.exp (-(t * μ j) * u) * surv u) := by
          ext u
          rw [mul_div_cancel_left₀ u (hμ_ne j)]
          ring_nf
        rw [h_eq_u]
        exact (hint_u j).const_mul _
      have hiff := integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-t * x) *
          (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j)))
        0 (hμ_pos j)
      rw [mul_zero] at hiff
      exact hiff.mp hint_scaled
    rw [← hprod_eq, hdens_eq]
    have hsplit_sum :
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * g x) =
          ∑ j : Fin n, ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-t * x) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j)) := by
      have hfn :
          (fun x : ℝ => Real.exp (-t * x) * g x) =
            fun x => ∑ j : Fin n, Real.exp (-t * x) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j)) := by
        ext x
        simp [g, Finset.mul_sum]
      rw [hfn]
      exact setIntegral_Ioi_finset_sum Finset.univ _ fun j _ => hint_j j
    rw [hsplit_sum]
    have hterm_j : ∀ j : Fin n,
        (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-t * x) *
            (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j))) =
          (1 / t) * ((lagrangeWeight n lam j / μ j) * (1 - phi (μ j * t))) := by
      intro j
      have hpull :
          (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-t * x) *
              (((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) * surv (x / μ j))) =
            (∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) *
              ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * ((1 / μ j) * surv (x / μ j)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        ring
      have hsurv_int :
          (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(t * μ j) * u) * surv u) =
            (1 - phi (μ j * t)) / (t * μ j) := by
        have h1 := integral_exp_neg_mul_survival hX₀_nonneg hX₀_meas (mul_pos ht (hμ_pos j))
        have hcomm : (1 - phi (μ j * t)) / (t * μ j) = (1 - phi (t * μ j)) / (t * μ j) := by
          rw [mul_comm (μ j) t]
        rw [hcomm]
        exact h1
      rw [hpull, integral_exp_neg_mul_scale_density (hμ_pos j),
        hsurv_int, lagrangeWeight_inv_eq hμ_ne hμ_inj j]
      have ht0 : t ≠ 0 := ht.ne'
      have hμj0 : μ j ≠ 0 := hμ_ne j
      field_simp [ht0, hμj0]
    simp_rw [hterm_j, ← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_div_mu,
      zero_sub, mul_neg, neg_mul]
  obtain ⟨t₀, ht₀, hint⟩ := (cramersCondition_iff X₀ P).mp hCramer
  have hphi_an : AnalyticOnNhd ℝ phi (Set.Ioi (-t₀)) :=
    analyticOnNhd_laplaceTransform_Ioi hX₀_nonneg ht₀ hint
  have hphi0_an : AnalyticAt ℝ phi 0 := hphi_an 0 (by rw [Set.mem_Ioi]; linarith)
  have hphi0_val : phi 0 = 1 := laplaceTransform_zero X₀ P
  set psi : ℝ → ℝ := fun t => (phi t)⁻¹
  have hpsi0_an : AnalyticAt ℝ psi 0 := hphi0_an.inv (by rw [hphi0_val]; exact one_ne_zero)
  have hpsi0_val : psi 0 = 1 := by simp [psi, hphi0_val]
  obtain ⟨δ, hδ, hphi_pos⟩ := exists_pos_radius_laplaceTransform_pos hX₀_nonneg hCramer μ
  have h_rec_Ioo : ∀ t : ℝ, 0 < t → t < δ →
      ∑ j : Fin n,
        (lagrangeWeight n lam j / μ j) * ∏ i ∈ Finset.univ.erase j, psi (μ i * t) = -t := by
    intro t ht0 htd
    have ht_abs : |t| < δ := by rwa [abs_of_pos ht0]
    have hprod_ne : ∏ i : Fin n, phi (μ i * t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (hphi_pos t ht_abs i).ne'
    have hw := h_wphi2 t ht0
    have hdiv := congrArg (fun z : ℝ => (-t) * (z / ∏ i : Fin n, phi (μ i * t))) hw
    rw [div_self hprod_ne, mul_one] at hdiv
    have hrhs_simpl :
        (-t) * ((-(1 / t) * ∑ j : Fin n, (lagrangeWeight n lam j / μ j) * phi (μ j * t)) /
          ∏ i : Fin n, phi (μ i * t)) =
          ∑ j : Fin n,
            (lagrangeWeight n lam j / μ j) * ∏ i ∈ Finset.univ.erase j, psi (μ i * t) := by
      have ht0' : t ≠ 0 := ht0.ne'
      have hcancel_t :
          (-t) * (-(1 / t) * ∑ j : Fin n, (lagrangeWeight n lam j / μ j) * phi (μ j * t)) =
            ∑ j : Fin n, (lagrangeWeight n lam j / μ j) * phi (μ j * t) := by
        field_simp [ht0']
      rw [mul_div_assoc', hcancel_t, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun i => phi (μ i * t)) (Finset.mem_univ j),
        mul_comm (lagrangeWeight n lam j / μ j) (phi (μ j * t)),
        mul_div_mul_left _ _ (hphi_pos t ht_abs j).ne', div_eq_mul_inv,
        ← Finset.prod_inv_distrib]
    exact hrhs_simpl.symm.trans hdiv.symm
  have h_lhs_an : AnalyticAt ℝ
      (fun t => ∑ j : Fin n,
        (lagrangeWeight n lam j / μ j) * ∏ i ∈ Finset.univ.erase j, psi (μ i * t)) 0 := by
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod (Finset.univ.erase j) fun i _ => ?_)
    have hcomp : AnalyticAt ℝ (psi ∘ fun t : ℝ => μ i * t) 0 := by
      refine AnalyticAt.comp ?_ (analyticAt_const.mul analyticAt_id)
      simpa using hpsi0_an
    exact hcomp
  have h_rec_nhd : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∑ j : Fin n,
        (lagrangeWeight n lam j / μ j) * ∏ i ∈ Finset.univ.erase j, psi (μ i * t) = -t :=
    (h_lhs_an.frequently_eq_iff_eventually_eq analyticAt_id.neg).mp
      (frequently_nhdsNE_zero_of_Ioo hδ h_rec_Ioo)
  have h_lin := analytic_eq_one_add_id_of_lagrange_prod_eq_neg_id hn hμ_pos hμ_inj
    hpsi0_an hpsi0_val h_rec_nhd
  have heq_inv : ∀ᶠ t in 𝓝 (0 : ℝ), (laplaceTransform X₀ P t)⁻¹ = 1 + (1 : ℝ)⁻¹ * t := by
    filter_upwards [h_lin] with t ht
    simpa [psi, phi] using ht
  exact hasLaw_expMeasure_of_inv_laplaceTransform_eventuallyEq
    hX₀_nonneg hX₀_meas hCramer zero_lt_one heq_inv

/-- **Theorem 3 (`iff` characterization)** (`arXiv:2012.08498v1`, Section 1 & Section 4; Theorem
2 in prose):
For `n ≥ 2` and pairwise distinct positive weights `μ₁, …, μₙ`, a nonnegative random variable
`X₀` satisfying Cramér's condition has unit exponential law `Exp(1)` if and only if `∑ᵢ μᵢ Xᵢ`
has the Lagrange-weighted survival-function density `∑ⱼ (ℓⱼ / μⱼ) (1 - F(x / μⱼ))` on `[0, ∞)`. -/
theorem theorem2_iff_unit_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hX₀_meas : AEMeasurable X₀ P)
    (hCramer : CramersCondition X₀ P)
    {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_inj : Function.Injective μ) :
    ((∀ x, 0 ≤ x →
        0 ≤ ∑ j : Fin n,
          ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
            (1 - cdf (P.map X₀) (x / μ j))) ∧
      HasLaw (fun ω => ∑ i : Fin n, μ i * X i ω)
        (volume.withDensity fun x => ENNReal.ofReal
          (if 0 ≤ x then
            ∑ j : Fin n,
              ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
                (1 - cdf (P.map X₀) (x / μ j))
          else 0)) P) ↔
      HasLaw X₀ (expMeasure 1) P := by
  constructor
  · rintro ⟨hg_nn, hsum_law⟩
    exact theorem2_unit_exponential_of_survival_density hn hindep hident hX₀_nonneg hX₀_meas
      hCramer hμ_pos hμ_inj hg_nn hsum_law
  · intro hX₀_exp
    have hXi_exp : ∀ i : Fin n, HasLaw (X i) (expMeasure 1) P := fun i =>
      ⟨(hident i).aemeasurable_fst, (hident i).map_eq.trans hX₀_exp.map_eq⟩
    have hsurv_eq : ∀ u : ℝ, 0 ≤ u → 1 - cdf (P.map X₀) u = exponentialPDFReal 1 u := by
      intro u hu
      rw [hX₀_exp.map_eq, cdf_expMeasure_eq zero_lt_one u, ite_eq_left hu]
      simp [exponentialPDFReal, gammaPDFReal, hu]
    have hsum_eq : ∀ x : ℝ, 0 ≤ x →
        (∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
          (1 - cdf (P.map X₀) (x / μ j))) =
        ∑ j : Fin n, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
          exponentialPDFReal 1 (x / μ j) := by
      intro x hx
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsurv_eq (x / μ j) (div_nonneg hx (hμ_pos j).le)]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hsum_eq x hx]
      exact lagrange_sum_exponentialPDFReal_nonneg hn zero_lt_one hμ_pos hμ_inj x hx
    · have hlaw := hasLaw_sum_const_mul_expMeasure_withDensity (by omega : 1 ≤ n) hindep zero_lt_one
        hXi_exp hμ_pos hμ_inj
      convert hlaw using 2
      ext x
      congr 1
      by_cases hx : 0 ≤ x
      · simp only [hx, ↓reduceIte]
        rw [hsum_eq x hx]
      · simp [hx]

/-- **Corollary 4** (`arXiv:2012.08498v1`, Section 1, Eq. (7); referred to as Corollary 2 in
manuscript prose):
Specialization of Theorem 2 to the harmonic weights `μ_j = 1 / (j + 1)` (`j : Fin n`, i.e.,
`1, 1/2, …, 1/n`): if `∑ⱼ (1 / (j + 1)) Xⱼ` has density
`∑ⱼ C(n, j + 1) (-1)^j (j + 1) (1 - F((j + 1) x))` on `x ≥ 0`, then `X₀ ~ Exp(1)`. -/
theorem corollary2_unit_exponential_of_harmonic_survival_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hX₀_meas : AEMeasurable X₀ P)
    (hCramer : CramersCondition X₀ P)
    (hg_nn : ∀ x, 0 ≤ x →
      0 ≤ ∑ j : Fin n,
        (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
          (1 - cdf (P.map X₀) (((j : ℕ) + 1 : ℝ) * x)))
    (hsum_law : HasLaw (fun ω => ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin n,
            (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
              (1 - cdf (P.map X₀) (((j : ℕ) + 1 : ℝ) * x))
        else 0)) P) :
    HasLaw X₀ (expMeasure 1) P := by
  let surv : ℝ → ℝ := fun u => 1 - cdf (P.map X₀) u
  refine theorem2_unit_exponential_of_survival_density hn hindep hident hX₀_nonneg hX₀_meas
    hCramer (harmonicWeight_pos n) (harmonicWeight_injective n)
    (fun x hx => ?_) ((harmonic_density_withDensity_eq surv).mp hsum_law)
  have hsum_eq :
      (∑ j : Fin n,
        ((∏ i ∈ Finset.univ.erase j,
            harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) /
          harmonicWeight n j) * (1 - cdf (P.map X₀) (x / harmonicWeight n j))) =
        ∑ j : Fin n,
          (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
            (1 - cdf (P.map X₀) (((j : ℕ) + 1 : ℝ) * x)) :=
    Finset.sum_congr rfl fun j _ => harmonic_lagrange_term n surv x j
  rw [hsum_eq]
  exact hg_nn x hx

/-- **Corollary 4 (`iff` characterization)** (`arXiv:2012.08498v1`, Section 1; Corollary 2 in
prose):
Harmonic-weight survival-function characterization of the unit exponential distribution `Exp(1)`
for any `n ≥ 2`. -/
theorem corollary2_iff_unit_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : Fin n, IdentDistrib (X i) X₀ P P)
    (hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω) (hX₀_meas : AEMeasurable X₀ P)
    (hCramer : CramersCondition X₀ P) :
    ((∀ x, 0 ≤ x →
        0 ≤ ∑ j : Fin n,
          (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
            (1 - cdf (P.map X₀) (((j : ℕ) + 1 : ℝ) * x))) ∧
      HasLaw (fun ω => ∑ j : Fin n, (1 / ((j : ℕ) + 1 : ℝ)) * X j ω)
        (volume.withDensity fun x => ENNReal.ofReal
          (if 0 ≤ x then
            ∑ j : Fin n,
              (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
                (1 - cdf (P.map X₀) (((j : ℕ) + 1 : ℝ) * x))
          else 0)) P) ↔
      HasLaw X₀ (expMeasure 1) P := by
  let surv : ℝ → ℝ := fun u => 1 - cdf (P.map X₀) u
  rw [← theorem2_iff_unit_exponential hn hindep hident hX₀_nonneg hX₀_meas hCramer
    (harmonicWeight_pos n) (harmonicWeight_injective n)]
  refine and_congr ?_ (harmonic_density_withDensity_eq surv)
  refine forall₂_congr fun x _ => ?_
  have hsum_eq :
      (∑ j : Fin n,
        ((∏ i ∈ Finset.univ.erase j,
            harmonicWeight n j / (harmonicWeight n j - harmonicWeight n i)) /
          harmonicWeight n j) * (1 - cdf (P.map X₀) (x / harmonicWeight n j))) =
        ∑ j : Fin n,
          (n.choose ((j : ℕ) + 1) : ℝ) * (-1 : ℝ) ^ (j : ℕ) * ((j : ℕ) + 1 : ℝ) *
            (1 - cdf (P.map X₀) (((j : ℕ) + 1 : ℝ) * x)) :=
    Finset.sum_congr rfl fun j _ => harmonic_lagrange_term n surv x j
  rw [hsum_eq]

/-- **Joint Non-Vacuity Witness**: on the canonical product probability space
`(Fin 2 → ℝ, Measure.pi (fun _ => expMeasure 1))` with coordinate projections `X i ω = ω i`
and harmonic weights `μ = (1, 1/2)`, all standing independence, identical-distribution,
nonnegativity, Cramér integrability, and Lagrange-weighted density hypotheses of Theorems 1 and
3 and
Corollaries 2 and 4 hold simultaneously. -/
theorem joint_hypotheses_nonvacuous_expMeasure :
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => expMeasure 1)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω => ω i
    let X₀ : (Fin 2 → ℝ) → ℝ := fun ω => ω 0
    let μ : Fin 2 → ℝ := ![1, 1 / 2]
    iIndepFun X P ∧
    (∀ i : Fin 2, IdentDistrib (X i) X₀ P P) ∧
    (∀ᵐ ω ∂P, 0 ≤ X₀ ω) ∧
    CramersCondition X₀ P ∧
    (∀ i : Fin 2, 0 < μ i) ∧
    Function.Injective μ ∧
    (∀ x, 0 ≤ x →
      0 ≤ ∑ j : Fin 2, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
        exponentialPDFReal 1 (x / μ j)) ∧
    HasLaw (fun ω => ∑ i : Fin 2, μ i * X i ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin 2, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
            exponentialPDFReal 1 (x / μ j)
        else 0)) P ∧
    (∀ x, 0 ≤ x →
      0 ≤ ∑ j : Fin 2, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
        (1 - cdf (P.map X₀) (x / μ j))) ∧
    HasLaw (fun ω => ∑ i : Fin 2, μ i * X i ω)
      (volume.withDensity fun x => ENNReal.ofReal
        (if 0 ≤ x then
          ∑ j : Fin 2, ((∏ i ∈ Finset.univ.erase j, μ j / (μ j - μ i)) / μ j) *
            (1 - cdf (P.map X₀) (x / μ j))
        else 0)) P := by
  intro P X X₀ μ
  have hprob1 : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hindep : iIndepFun X P := iIndepFun_pi fun _ => aemeasurable_id
  have hX_law : ∀ i : Fin 2, HasLaw (X i) (expMeasure 1) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, by simp [P, X, Measure.pi_map_eval]⟩
  have hident : ∀ i : Fin 2, IdentDistrib (X i) X₀ P P := fun i =>
    (hX_law i).identDistrib (hX_law 0)
  have hX₀_nonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω :=
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hX_law 0)).mono fun _ h => h.le
  have hCramer : CramersCondition X₀ P := by
    rw [cramersCondition_iff]
    refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    have hint_exp : Integrable (fun x : ℝ => Real.exp (-t * x)) (expMeasure 1) :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by linarith [ht.1])
    rw [← (hX_law 0).map_eq] at hint_exp
    exact hint_exp.comp_aemeasurable (hX_law 0).aemeasurable
  have hμ_pos : ∀ i : Fin 2, 0 < μ i := by
    intro i
    fin_cases i <;> norm_num [μ]
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have h2 := (theorem2_iff_unit_exponential (le_refl 2) hindep hident hX₀_nonneg
    (hX_law 0).aemeasurable hCramer hμ_pos hμ_inj).mpr (hX_law 0)
  exact ⟨hindep, hident, hX₀_nonneg, hCramer, hμ_pos, hμ_inj,
    lagrange_sum_exponentialPDFReal_nonneg (le_refl 2) zero_lt_one hμ_pos hμ_inj,
    hasLaw_sum_const_mul_expMeasure_withDensity (by omega : 1 ≤ 2) hindep zero_lt_one hX_law
      hμ_pos hμ_inj,
    h2.1, h2.2⟩

/-- **Counterexample to Section 3 Sign Typo (`main.tex:526`)**:
In the inductive proof of Theorem 3 (referred to as Theorem 2 in the proof header,
`arXiv:2012.08498v1`, Section 3, p. 11, line 526), the author
writes `since d_{r+1} < 0, we have a_{r+1} = 0` for `r ≥ 2`. In fact, by Lemma 2(iii),
`d_{r+1} = ∑ⱼ (ℓⱼ / μⱼ) μⱼ^{r+1} = ∑ⱼ ℓⱼ / λⱼʳ > 0`. For `n = 2`, `μ = (1, 1/2)` (`λ = (1, 2)`),
and `r = 2` (`k = r + 1 = 3`), `d₃ = 7/4 > 0`, refuting `d_{r+1} < 0`. -/
theorem erratum_sec3_d_pos_counterexample :
    let μ : Fin 2 → ℝ := ![1, 1 / 2]
    let lam : Fin 2 → ℝ := fun i => (μ i)⁻¹
    (0 : ℝ) < ∑ j : Fin 2, (lagrangeWeight 2 lam j / μ j) * (μ j) ^ 3 := by
  intro μ lam
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hval : (∑ j : Fin 2, (lagrangeWeight 2 lam j / μ j) * (μ j) ^ 3) = 7 / 4 := by
    simp [Fin.sum_univ_two, lagrangeWeight_def, her0, her1, μ, lam]
    norm_num
  linarith

end Papers.arxiv_2012_08498
