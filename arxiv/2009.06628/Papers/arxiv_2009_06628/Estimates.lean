module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrand A Khanwale, Kumar Saurabh, Milinda
   Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian, "A
   fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order,
   energy-stable numerical methods on adaptive octree based meshes", arXiv:2009.06628,
   https://arxiv.org/abs/2009.06628, DOI: https://doi.org/10.1016/j.cpc.2022.108501. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2009_06628.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Analytical and Algebraic Estimates for the Crank--Nicolson CHNS Scheme

Formalizes the midpoint Taylor remainder identity (`lem:free_en_taylor`), the cubic free-energy
correction estimate (`lem:correction_estimate`), the momentum temporal-evolution identity
(`lem:evolution_term_estimate`), and the cubic temporal-correction estimate
(`lem:temporal_correction_estimate`) from `numerical_method.tex`.

## Main declarations

* Midpoint Taylor expansion: `midpoint_taylor_cubic_pointwise`,
  `freeEnergy_midpoint_identity_pointwise`, `free_energy_taylor_quartic`,
  `free_energy_taylor_general`.
* Free-energy correction estimates: `correction_estimate`, `freeEnergy_pmax_bound`,
  `correction_estimate_quartic`.
* Momentum evolution identity: `evolution_term_pointwise`, `evolution_term_estimate`.
* Temporal correction estimates: `temporal_correction_estimate_abs`,
  `temporal_correction_estimate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal

/-! ### Private auxiliary lemmas -/

private lemma mem_uIcc_midpoint (a b : ℝ) : (a + b) / 2 ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  rcases le_total a b with hab | hba
  · left; constructor <;> linarith
  · right; constructor <;> linarith

private lemma isFiniteMeasure_restrict_of_isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by simpa using hΩ.measure_lt_top⟩

private lemma memLp_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {a b : α → ℝ} (ha : MemLp a p μ) (hb : MemLp b p μ) :
    MemLp (fun x ↦ a x + b x) p μ :=
  (ha.add hb).ae_eq (Filter.Eventually.of_forall fun _ ↦ Pi.add_apply a b _)

private lemma memLp_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {a b : α → ℝ} (ha : MemLp a p μ) (hb : MemLp b p μ) :
    MemLp (fun x ↦ a x - b x) p μ :=
  (ha.sub hb).ae_eq (Filter.Eventually.of_forall fun _ ↦ Pi.sub_apply a b _)

private lemma memLp_top_mul_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {a b : α → ℝ} (ha : MemLp a ∞ μ) (hb : MemLp b p μ) :
    MemLp (fun x ↦ a x * b x) p μ :=
  (ha.mul hb).ae_eq (Filter.Eventually.of_forall fun _ ↦ Pi.mul_apply a b _)

private lemma integrable_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun x ↦ a x - b x) μ :=
  (ha.sub hb).congr (Filter.Eventually.of_forall fun _ ↦ Pi.sub_apply a b _)

private lemma value_timeAvg_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (timeAvg u v) x = (W1p.value u x + W1p.value v x) / 2 := by
  have h1 := W1p.value_smul_ae (mu := volume) (Omega := Ω) (p := 2) (1 / 2 : ℝ) (u + v)
  have h2 := W1p.value_add_ae (mu := volume) (Omega := Ω) (p := 2) u v
  filter_upwards [h1, h2] with x hx1 hx2
  rw [timeAvg_def]
  change (W1p.value ((1 / 2 : ℝ) • (u + v))) x = _
  rw [hx1]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hx2' : W1p.value (u + v) x = W1p.value u x + W1p.value v x := hx2
  rw [hx2']
  ring

private lemma coe_timeAvg_vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH10Vec Ω) (i : Fin d) :
    ((timeAvg u v i : W1p0 volume Ω 2) : W1p volume Ω 2) =
      timeAvg (u i : W1p volume Ω 2) (v i : W1p volume Ω 2) := by
  rw [timeAvg_def, timeAvg_def]
  rfl

private lemma value_timeAvg_vec_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : SobolevH10Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value ((timeAvg u v i : W1p0 volume Ω 2) : W1p volume Ω 2) x =
        (W1p.value (u i : W1p volume Ω 2) x + W1p.value (v i : W1p volume Ω 2) x) / 2 := by
  rw [coe_timeAvg_vec]
  exact value_timeAvg_ae (u i : W1p volume Ω 2) (v i : W1p volume Ω 2)

private lemma exists_ae_abs_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |f x| ≤ M := by
  refine ⟨(eLpNormEssSup f μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hlt : eLpNormEssSup f μ ≠ ∞ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    exact h.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have h1 : ‖f x‖ ≤ (eLpNormEssSup f μ).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hlt, ofReal_norm]
    exact hx
  simpa [Real.norm_eq_abs] using h1

private lemma memLp_top_comp_continuous {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ μ) {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp (fun x ↦ g (f x)) ∞ μ := by
  obtain ⟨M, _, hM⟩ := exists_ae_abs_le_of_memLp_top hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  refine memLp_top_of_bound (hg.comp_aestronglyMeasurable hf.aestronglyMeasurable) C ?_
  filter_upwards [hM] with x hx
  exact hC (f x) (abs_le.mp hx)

private lemma integrable_comp_continuous_of_memLp_top {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f ∞ (volume.restrict (Ω : Set _)))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ g (f x)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  exact (memLp_top_comp_continuous hf hg).integrable le_top

private lemma memLp_top_density {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) :
    MemLp (fun x ↦ density ρPos ρNeg (W1p.value φ x)) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h1 := ((isBoundedW1p_iff φ).mp hφ).const_mul (alpha ρPos ρNeg)
  have h2 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ beta ρPos ρNeg) ∞
      (volume.restrict (Ω : Set _)) := memLp_top_const (beta ρPos ρNeg)
  exact (memLp_add_fun h1 h2).ae_eq (Filter.Eventually.of_forall fun _ ↦ (density_def _ _ _).symm)

private lemma memLp_top_timeAvg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {φ_k φ_k1 : W1p volume Ω 2} (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    IsBoundedW1p (timeAvg φ_k φ_k1) := by
  rw [isBoundedW1p_iff]
  have h1 := (isBoundedW1p_iff φ_k).mp hφk
  have h2 := (isBoundedW1p_iff φ_k1).mp hφk1
  have havg : MemLp (fun x ↦ (W1p.value φ_k x + W1p.value φ_k1 x) / 2) ∞
      (volume.restrict (Ω : Set _)) := by
    simpa [div_eq_mul_inv] using (memLp_add_fun h1 h2).mul_const (2 : ℝ)⁻¹
  exact havg.ae_eq ((value_timeAvg_ae φ_k φ_k1).mono fun _ h ↦ h.symm)

private lemma integrable_freeEnergyThirdDeriv_mul_cube {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ_k φ_k1 : W1p volume Ω 2} (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    Integrable
      (fun x ↦
        freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x) *
          (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have h3 : MemLp (fun x ↦ freeEnergyThirdDeriv (W1p.value (timeAvg φ_k φ_k1) x)) ∞
      (volume.restrict (Ω : Set _)) := by
    simpa only [freeEnergyThirdDeriv_def] using
      ((isBoundedW1p_iff _).mp (memLp_top_timeAvg hφk hφk1)).const_mul (6 : ℝ)
  have hd : MemLp (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) ∞ (volume.restrict (Ω : Set _)) :=
    memLp_sub_fun ((isBoundedW1p_iff φ_k1).mp hφk1) ((isBoundedW1p_iff φ_k).mp hφk)
  have hd3 : MemLp (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) ∞
      (volume.restrict (Ω : Set _)) :=
    (memLp_top_mul_fun (memLp_top_mul_fun hd hd) hd).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  exact (memLp_top_mul_fun h3 hd3).integrable le_top

private lemma integrable_memLp_top_mul_lp2_mul_lp2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b c : α → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ) :
    Integrable (fun x ↦ a x * b x * c x) μ :=
  ((memLp_top_mul_fun ha hb).integrable_mul hc).congr
    (Filter.Eventually.of_forall fun _ ↦ Pi.mul_apply _ c _)

private lemma integrable_memLp_top_mul_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : α → ℝ} (ha : MemLp a ∞ μ) (hb : MemLp b 2 μ) :
    Integrable (fun x ↦ a x * b x ^ 2) μ := by
  simpa [sq, mul_assoc] using integrable_memLp_top_mul_lp2_mul_lp2 ha hb hb

private lemma integrable_density_mul_velSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg : ℝ) {φ : W1p volume Ω 2} (hφ : IsBoundedW1p φ) (v : SobolevH10Vec Ω) :
    Integrable (fun x ↦ density ρPos ρNeg (W1p.value φ x) * velSqNorm v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hρ := memLp_top_density ρPos ρNeg hφ
  have hsum :
      (fun x ↦ density ρPos ρNeg (W1p.value φ x) * velSqNorm v x) =
        fun x ↦ ∑ i : Fin d,
          density ρPos ρNeg (W1p.value φ x) * (W1p.value (v i : W1p volume Ω 2) x) ^ 2 := by
    ext x
    rw [velSqNorm_def, Finset.mul_sum]
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_memLp_top_mul_sq hρ (Lp.memLp (W1p.value (v i : W1p volume Ω 2)))

private lemma integrable_density_diff_mul_velDiffSqNorm {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ρPos ρNeg : ℝ)
    {φ_k φ_k1 : W1p volume Ω 2} (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (v_k v_k1 : SobolevH10Vec Ω) :
    Integrable
      (fun x ↦
        (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
          velDiffSqNorm v_k v_k1 x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hρ := memLp_sub_fun (memLp_top_density ρPos ρNeg hφk1) (memLp_top_density ρPos ρNeg hφk)
  have hsum :
      (fun x ↦
          (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
            velDiffSqNorm v_k v_k1 x) =
        fun x ↦ ∑ i : Fin d,
          (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
            (W1p.value (v_k1 i : W1p volume Ω 2) x - W1p.value (v_k i : W1p volume Ω 2) x) ^ 2 := by
    ext x
    rw [velDiffSqNorm_def, Finset.mul_sum]
  rw [hsum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_memLp_top_mul_sq hρ ?_
  exact memLp_sub_fun (Lp.memLp (W1p.value (v_k1 i : W1p volume Ω 2)))
    (Lp.memLp (W1p.value (v_k i : W1p volume Ω 2)))

private lemma velDiffSqNorm_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v_k v_k1 : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ velDiffSqNorm v_k v_k1 x := by
  rw [velDiffSqNorm_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hasDerivAt_const_add_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (m t : ℝ) :
    HasDerivAt (fun s ↦ f (m + s)) (deriv f (m + t)) t := by
  have h := (hf (m + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add m)
  have h1 : HasDerivAt (fun s ↦ f (m + s)) (deriv f (m + t) * 1) t :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  simpa only [mul_one] using h1

private lemma hasDerivAt_const_sub_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (m t : ℝ) :
    HasDerivAt (fun s ↦ f (m - s)) (-deriv f (m - t)) t := by
  have h := (hf (m - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub m)
  have h1 : HasDerivAt (fun s ↦ f (m - s)) (deriv f (m - t) * (-1)) t :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  simpa only [mul_neg, mul_one] using h1

private lemma hasDerivAt_sub_fun {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') t :=
  (hf.sub hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ (Pi.sub_apply f g _).symm)

private lemma hasDerivAt_add_fun {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s + g s) (f' + g') t :=
  (hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ (Pi.add_apply f g _).symm)

/-! ### Midpoint Taylor identity (`lem:free_en_taylor`, `eq:cubic_term`) -/

/-- Pointwise midpoint Taylor identity with cubic Lagrange remainder for any `C³` scalar potential
`ψ : ℝ → ℝ`: there exists `lam ∈ uIcc a b` such that
`ψ'((a + b) / 2) * (b - a) = ψ(b) - ψ(a) - (1 / 24) * ψ'''(lam) * (b - a) ^ 3`. -/
lemma midpoint_taylor_cubic_pointwise {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (a b : ℝ) :
    ∃ lam ∈ Set.uIcc a b,
      deriv ψ ((a + b) / 2) * (b - a) =
        ψ b - ψ a - (1 / 24 : ℝ) * iteratedDeriv 3 ψ lam * (b - a) ^ 3 := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, Set.left_mem_uIcc, by ring⟩
  set m : ℝ := (a + b) / 2 with hm_def
  set h : ℝ := (b - a) / 2 with hh_def
  have hh_ne : h ≠ 0 := fun h0 ↦ hab (by linarith)
  have hm_add : m + h = b := by simp only [hm_def, hh_def]; ring
  have hm_sub : m - h = a := by simp only [hm_def, hh_def]; ring
  set g : ℝ → ℝ := fun t ↦ ψ (m + t) - ψ (m - t) - 2 * t * deriv ψ m with hg_def
  have hψ_diff1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψ_diff2 : Differentiable ℝ (deriv ψ) := by
    simpa [iteratedDeriv_one] using hψ.differentiable_iteratedDeriv 1 (by norm_num)
  have hψ_diff3 : Differentiable ℝ (iteratedDeriv 2 ψ) :=
    hψ.differentiable_iteratedDeriv 2 (by norm_num)
  have hg_cd : ContDiff ℝ 3 g :=
    ((hψ.comp (contDiff_const.add contDiff_id)).sub
      (hψ.comp (contDiff_const.sub contDiff_id))).sub
      ((contDiff_const.mul contDiff_id).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [hg_def]
  have hdg : ∀ t : ℝ, deriv g t = deriv ψ (m + t) + deriv ψ (m - t) - 2 * deriv ψ m := by
    intro t
    have hd1 := hasDerivAt_const_add_comp hψ_diff1 m t
    have hd2 := hasDerivAt_const_sub_comp hψ_diff1 m t
    have hd3 : HasDerivAt (fun s ↦ 2 * s * deriv ψ m) (2 * deriv ψ m) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (deriv ψ m)
    simpa only [sub_neg_eq_add] using (hasDerivAt_sub_fun (hasDerivAt_sub_fun hd1 hd2) hd3).deriv
  have hdg0 : deriv g 0 = 0 := by rw [hdg 0, add_zero, sub_zero]; ring
  have hd2g : ∀ t : ℝ,
      deriv (deriv g) t = iteratedDeriv 2 ψ (m + t) - iteratedDeriv 2 ψ (m - t) := by
    intro t
    rw [show deriv g = fun s ↦ deriv ψ (m + s) + deriv ψ (m - s) - 2 * deriv ψ m from funext hdg]
    have hd1 := hasDerivAt_const_add_comp hψ_diff2 m t
    have hd2 := hasDerivAt_const_sub_comp hψ_diff2 m t
    have htot := (hasDerivAt_add_fun hd1 hd2).sub_const (2 * deriv ψ m)
    have h2eq : ∀ y, deriv (deriv ψ) y = iteratedDeriv 2 ψ y := fun y ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [h2eq, sub_eq_add_neg] using htot.deriv
  have hd2g0 : deriv (deriv g) 0 = 0 := by rw [hd2g 0, add_zero, sub_zero]; ring
  have hd3g : ∀ t : ℝ,
      iteratedDeriv 3 g t = iteratedDeriv 3 ψ (m + t) + iteratedDeriv 3 ψ (m - t) := by
    intro t
    have hstep : iteratedDeriv 3 g t = deriv (deriv (deriv g)) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hstep, show deriv (deriv g) =
      fun s ↦ iteratedDeriv 2 ψ (m + s) - iteratedDeriv 2 ψ (m - s) from funext hd2g]
    have hd1 := hasDerivAt_const_add_comp hψ_diff3 m t
    have hd2 := hasDerivAt_const_sub_comp hψ_diff3 m t
    have h3eq : ∀ y, deriv (iteratedDeriv 2 ψ) y = iteratedDeriv 3 ψ y := fun y ↦
      congrFun (iteratedDeriv_succ (n := 2) (f := ψ)).symm y
    simpa only [h3eq, sub_neg_eq_add] using (hasDerivAt_sub_fun hd1 hd2).deriv
  obtain ⟨c, hc, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := h) (x₀ := 0) (n := 2)
      hh_ne.symm hg_cd.contDiffOn
  have htay : taylorWithinEval g 2 (Set.uIcc 0 h) 0 h = 0 := by
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ hh_ne.symm (hg_cd.of_le (by norm_num)).contDiffAt,
      TauCeti.taylorWithinEval_univ_two, hg0, hdg0, hd2g0]
    ring
  rw [htay, sub_zero, sub_zero, hd3g c] at hrem
  have hcont3 : Continuous (iteratedDeriv 3 ψ) := hψ.continuous_iteratedDeriv 3 (by norm_num)
  obtain ⟨lam, hlam_sub, hlam_eq⟩ :=
    intermediate_value_uIcc (a := m - c) (b := m + c) hcont3.continuousOn (mem_uIcc_midpoint _ _)
  have hlam_ab : lam ∈ Set.uIcc a b := by
    rw [Set.mem_uIcc] at hlam_sub ⊢
    rcases lt_or_gt_of_ne hh_ne.symm with hh_pos | hh_neg
    · rw [Set.uIoo_of_lt hh_pos] at hc
      left
      rcases hlam_sub with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [hc.1, hc.2]
    · rw [Set.uIoo_of_gt hh_neg] at hc
      right
      rcases hlam_sub with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [hc.1, hc.2]
  refine ⟨lam, hlam_ab, ?_⟩
  have hsum3 : iteratedDeriv 3 ψ (m + c) + iteratedDeriv 3 ψ (m - c) =
      2 * iteratedDeriv 3 ψ lam := by linarith
  have hgh : g h = ψ b - ψ a - deriv ψ ((a + b) / 2) * (b - a) := by
    change ψ (m + h) - ψ (m - h) - 2 * h * deriv ψ m = _
    rw [hm_add, hm_sub, hh_def, hm_def]
    ring
  have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hsum3, hfact, hh_def] at hrem
  linarith

/-- Exact algebraic midpoint Taylor identity for the quartic double-well potential `freeEnergy`:
the Lagrange point equals the midpoint `(a + b) / 2`. -/
lemma freeEnergy_midpoint_identity_pointwise (a b : ℝ) :
    freeEnergyDeriv ((a + b) / 2) * (b - a) =
      freeEnergy b - freeEnergy a -
        (1 / 24 : ℝ) * freeEnergyThirdDeriv ((a + b) / 2) * (b - a) ^ 3 := by
  simp only [freeEnergyDeriv_def, freeEnergy_def, freeEnergyThirdDeriv_def]
  ring

/-- Integrated midpoint Taylor identity for the quartic double-well potential `freeEnergy`
over a bounded domain `Ω` and essentially bounded `φ^k, φ^{k+1} ∈ H¹(Ω)`. -/
lemma free_energy_taylor_quartic {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ_k φ_k1 : W1p volume Ω 2} (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    let φTilde := timeAvg φ_k φ_k1
    l2Inner Ω (fun x ↦ freeEnergyDeriv (W1p.value φTilde x))
        (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) =
      l2Inner Ω (fun x ↦ freeEnergy (W1p.value φ_k1 x) - freeEnergy (W1p.value φ_k x))
        (fun _ ↦ 1) -
      (1 / 24 : ℝ) * l2Inner Ω (fun x ↦ freeEnergyThirdDeriv (W1p.value φTilde x))
        (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) := by
  intro φTilde
  have hcont : Continuous freeEnergy := (contDiff_freeEnergy (n := 0)).continuous
  have hint_diff : Integrable
      (fun x ↦ (freeEnergy (W1p.value φ_k1 x) - freeEnergy (W1p.value φ_k x)) * 1)
      (volume.restrict (Ω : Set _)) := by
    simpa only [mul_one] using integrable_sub_fun
      (integrable_comp_continuous_of_memLp_top hΩ ((isBoundedW1p_iff φ_k1).mp hφk1) hcont)
      (integrable_comp_continuous_of_memLp_top hΩ ((isBoundedW1p_iff φ_k).mp hφk) hcont)
  have hint_rem : Integrable
      (fun x ↦ (1 / 24 : ℝ) *
        (freeEnergyThirdDeriv (W1p.value φTilde x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3))
      (volume.restrict (Ω : Set _)) :=
    (integrable_freeEnergyThirdDeriv_mul_cube hΩ hφk hφk1).const_mul (1 / 24 : ℝ)
  rw [l2Inner_def, l2Inner_def, l2Inner_def, ← integral_const_mul,
    ← integral_sub hint_diff hint_rem]
  refine integral_congr_ae ?_
  filter_upwards [value_timeAvg_ae φ_k φ_k1] with x hx
  rw [hx, mul_one, ← mul_assoc]
  exact freeEnergy_midpoint_identity_pointwise (W1p.value φ_k x) (W1p.value φ_k1 x)

/-- Integrated midpoint Taylor identity for a general `C³` free-energy potential `ψ : ℝ → ℝ`
over a bounded domain `Ω` and essentially bounded `φ^k, φ^{k+1} ∈ H¹(Ω)`: there exists a pointwise
intermediate function `lam` between `φ^k` and `φ^{k+1}` with integrable cubic remainder satisfying
the integrated midpoint identity. -/
lemma free_energy_taylor_general {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {φ_k φ_k1 : W1p volume Ω 2} (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    let φTilde := timeAvg φ_k φ_k1
    ∃ lam : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, lam x ∈ Set.uIcc (W1p.value φ_k x) (W1p.value φ_k1 x)) ∧
      Integrable
        (fun x ↦ iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      l2Inner Ω (fun x ↦ deriv ψ (W1p.value φTilde x))
          (fun x ↦ W1p.value φ_k1 x - W1p.value φ_k x) =
        l2Inner Ω (fun x ↦ ψ (W1p.value φ_k1 x) - ψ (W1p.value φ_k x)) (fun _ ↦ 1) -
        (1 / 24 : ℝ) * l2Inner Ω (fun x ↦ iteratedDeriv 3 ψ (lam x))
          (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) := by
  intro φTilde
  choose lam hlam_mem hlam_eq using
    fun x ↦ midpoint_taylor_cubic_pointwise hψ (W1p.value φ_k x) (W1p.value φ_k1 x)
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hcont_dψ : Continuous (deriv ψ) := by
    simpa [iteratedDeriv_one] using hψ.continuous_iteratedDeriv 1 (by norm_num)
  have hint_diff : Integrable (fun x ↦ ψ (W1p.value φ_k1 x) - ψ (W1p.value φ_k x))
      (volume.restrict (Ω : Set _)) :=
    integrable_sub_fun
      (integrable_comp_continuous_of_memLp_top hΩ ((isBoundedW1p_iff φ_k1).mp hφk1) hψ.continuous)
      (integrable_comp_continuous_of_memLp_top hΩ ((isBoundedW1p_iff φ_k).mp hφk) hψ.continuous)
  have hint_lhs : Integrable
      (fun x ↦ deriv ψ (W1p.value φTilde x) * (W1p.value φ_k1 x - W1p.value φ_k x))
      (volume.restrict (Ω : Set _)) := by
    have hdψ := memLp_top_comp_continuous
      ((isBoundedW1p_iff φTilde).mp (memLp_top_timeAvg hφk hφk1)) hcont_dψ
    have hdiff := memLp_sub_fun ((isBoundedW1p_iff φ_k1).mp hφk1) ((isBoundedW1p_iff φ_k).mp hφk)
    exact (memLp_top_mul_fun hdψ hdiff).integrable le_top
  have hrem_ae :
      (fun x ↦ 24 * (ψ (W1p.value φ_k1 x) - ψ (W1p.value φ_k x) -
          deriv ψ (W1p.value φTilde x) * (W1p.value φ_k1 x - W1p.value φ_k x)))
        =ᵐ[volume.restrict (Ω : Set _)]
      (fun x ↦ iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3) := by
    filter_upwards [value_timeAvg_ae φ_k φ_k1] with x hx
    rw [hx]
    linarith [hlam_eq x]
  have hint_rem : Integrable
      (fun x ↦ iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)
      (volume.restrict (Ω : Set _)) :=
    ((integrable_sub_fun hint_diff hint_lhs).const_mul (24 : ℝ)).congr hrem_ae
  refine ⟨lam, hlam_mem, hint_rem, ?_⟩
  have hint_diff1 : Integrable (fun x ↦ (ψ (W1p.value φ_k1 x) - ψ (W1p.value φ_k x)) * 1)
      (volume.restrict (Ω : Set _)) := by
    simpa only [mul_one] using hint_diff
  rw [l2Inner_def, l2Inner_def, l2Inner_def, ← integral_const_mul,
    ← integral_sub hint_diff1 (hint_rem.const_mul (1 / 24 : ℝ))]
  refine integral_congr_ae ?_
  filter_upwards [value_timeAvg_ae φ_k φ_k1] with x hx
  rw [hx, mul_one, ← mul_assoc]
  exact hlam_eq x

/-! ### Free-energy correction estimate (`lem:correction_estimate`) -/

/-- General cubic-in-`δt` estimate for the midpoint Taylor remainder term in the free energy. -/
lemma correction_estimate {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : ℝ → ℝ} {φ_k φ_k1 : W1p volume Ω 2} {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {δt Lmax Pmax : ℝ} (hδt : 0 ≤ δt) (hL : 0 ≤ Lmax) (hP : 0 ≤ Pmax)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lmax * δt)
    (hψ3 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 / 24 : ℝ) * |iteratedDeriv 3 ψ (lam x)| ≤ Pmax)
    (hint : Integrable
      (fun x ↦ iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (1 / 24 : ℝ) *
        |l2Inner Ω (fun x ↦ iteratedDeriv 3 ψ (lam x))
          (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)| ≤
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lmax ^ 3 * Pmax * δt ^ 3 := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  rw [l2Inner_def]
  have h1 :
      (1 / 24 : ℝ) *
          |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3| ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (1 / 24 : ℝ) *
            |iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3| := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 / 24 : ℝ) * |iteratedDeriv 3 ψ (lam x) * (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3| ≤
        Lmax ^ 3 * Pmax * δt ^ 3 := by
    filter_upwards [hφ_lip, hψ3] with x hx_lip hx_ψ3
    rw [abs_mul, abs_pow, ← mul_assoc]
    have hsq : |W1p.value φ_k1 x - W1p.value φ_k x| ^ 2 ≤ (Lmax * δt) ^ 2 := by
      simpa only [sq] using mul_le_mul hx_lip hx_lip (abs_nonneg _) (mul_nonneg hL hδt)
    have hpow : |W1p.value φ_k1 x - W1p.value φ_k x| ^ 3 ≤ (Lmax * δt) ^ 3 := by
      simpa only [pow_succ] using mul_le_mul hsq hx_lip (abs_nonneg _) (sq_nonneg _)
    calc
      (1 / 24 : ℝ) * |iteratedDeriv 3 ψ (lam x)| * |W1p.value φ_k1 x - W1p.value φ_k x| ^ 3
          ≤ Pmax * (Lmax * δt) ^ 3 :=
        mul_le_mul hx_ψ3 hpow (pow_nonneg (abs_nonneg _) 3) hP
      _ = Lmax ^ 3 * Pmax * δt ^ 3 := by ring
  have h2 := integral_mono_ae (hint.abs.const_mul (1 / 24 : ℝ)) (integrable_const _) hpt
  have hconst :
      ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Lmax ^ 3 * Pmax * δt ^ 3) =
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lmax ^ 3 * Pmax * δt ^ 3 := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    ring
  exact h1.trans (h2.trans_eq hconst)

/-- Simplification of the third-derivative bound for the quartic double-well potential:
`(1 / 24) * |ψ'''(lam)| = (1 / 4) * |lam| ≤ (1 / 4) * max |a| |b|` for `lam ∈ uIcc a b`. -/
lemma freeEnergy_pmax_bound {a b lam : ℝ} (hlam : lam ∈ Set.uIcc a b) :
    (1 / 24 : ℝ) * |iteratedDeriv 3 freeEnergy lam| = (1 / 4 : ℝ) * |lam| ∧
      (1 / 4 : ℝ) * |lam| ≤ (1 / 4 : ℝ) * max |a| |b| := by
  constructor
  · rw [iteratedDeriv_three_freeEnergy, freeEnergyThirdDeriv_def, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    ring
  · have hle : |lam| ≤ max |a| |b| := by
      rw [abs_le]
      rw [Set.mem_uIcc] at hlam
      have ha1 : a ≤ max |a| |b| := (le_abs_self a).trans (le_max_left _ _)
      have hb1 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
      have ha2 : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hb2 : -max |a| |b| ≤ b := by linarith [neg_abs_le b, le_max_right |a| |b|]
      rcases hlam with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
    linarith

/-- Quartic specialization of the free-energy cubic correction estimate with `Pmax = (1 / 4) * M`
where `|φ^k|, |φ^{k+1}| ≤ M` almost everywhere on `Ω`. -/
lemma correction_estimate_quartic {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ_k φ_k1 : W1p volume Ω 2} {δt Lmax M : ℝ}
    (hδt : 0 ≤ δt) (hL : 0 ≤ Lmax) (hM : 0 ≤ M)
    (hφk_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k x| ≤ M)
    (hφk1_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x| ≤ M)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lmax * δt) :
    let φTilde := timeAvg φ_k φ_k1
    (1 / 24 : ℝ) *
        |l2Inner Ω (fun x ↦ freeEnergyThirdDeriv (W1p.value φTilde x))
          (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)| ≤
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * Lmax ^ 3 * ((1 / 4 : ℝ) * M) *
        δt ^ 3 := by
  intro φTilde
  have mkBdd : ∀ {φ : W1p volume Ω 2},
      (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value φ x| ≤ M) → IsBoundedW1p φ := by
    intro φ hbd
    rw [isBoundedW1p_iff]
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) M ?_
    filter_upwards [hbd] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hφk := mkBdd hφk_bound
  have hφk1 := mkBdd hφk1_bound
  have hψ3 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 / 24 : ℝ) * |iteratedDeriv 3 freeEnergy (W1p.value φTilde x)| ≤ (1 / 4 : ℝ) * M := by
    filter_upwards [value_timeAvg_ae φ_k φ_k1, hφk_bound, hφk1_bound] with x hx hbk hbk1
    rw [hx]
    have hb := freeEnergy_pmax_bound (mem_uIcc_midpoint (W1p.value φ_k x) (W1p.value φ_k1 x))
    have hmax : max |W1p.value φ_k x| |W1p.value φ_k1 x| ≤ M := max_le hbk hbk1
    linarith [hb.1, hb.2]
  have hint : Integrable
      (fun x ↦ iteratedDeriv 3 freeEnergy (W1p.value φTilde x) *
        (W1p.value φ_k1 x - W1p.value φ_k x) ^ 3)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [iteratedDeriv_three_freeEnergy] using
      integrable_freeEnergyThirdDeriv_mul_cube hΩ hφk hφk1
  have hmain := correction_estimate hΩ hδt hL (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * M)
    hφ_lip hψ3 hint
  simpa only [iteratedDeriv_three_freeEnergy] using hmain

/-! ### Momentum evolution identity (`lem:evolution_term_estimate`) -/

/-- Pointwise algebraic identity relating the Crank--Nicolson temporal momentum terms to the
kinetic energy increment minus a cubic temporal correction term. -/
lemma evolution_term_pointwise (ρPos ρNeg φ0 φ1 v0 v1 : ℝ) :
    density ρPos ρNeg ((φ0 + φ1) / 2) * (v1 - v0) * ((v0 + v1) / 2) +
        (1 / 2 : ℝ) *
          ((density ρPos ρNeg φ1 - density ρPos ρNeg φ0) * ((v0 + v1) / 2) * ((v0 + v1) / 2)) =
      (1 / 2 : ℝ) * (density ρPos ρNeg φ1 * v1 ^ 2 - density ρPos ρNeg φ0 * v0 ^ 2) -
        (1 / 8 : ℝ) * (density ρPos ρNeg φ1 - density ρPos ρNeg φ0) * (v1 - v0) ^ 2 := by
  simp only [density_def]
  ring

private lemma evolution_term_pointwise_sum {d : ℕ} (ρPos ρNeg φ0 φ1 : ℝ) (v0 v1 : Fin d → ℝ) :
    (∑ i : Fin d, density ρPos ρNeg ((φ0 + φ1) / 2) * (v1 i - v0 i) * ((v0 i + v1 i) / 2)) +
      (1 / 2 : ℝ) *
        (∑ i : Fin d, (density ρPos ρNeg φ1 - density ρPos ρNeg φ0) *
          ((v0 i + v1 i) / 2) * ((v0 i + v1 i) / 2)) =
    (1 / 2 : ℝ) * (density ρPos ρNeg φ1 * (∑ i : Fin d, v1 i ^ 2) -
        density ρPos ρNeg φ0 * (∑ i : Fin d, v0 i ^ 2)) -
      (1 / 8 : ℝ) * ((density ρPos ρNeg φ1 - density ρPos ρNeg φ0) *
        (∑ i : Fin d, (v1 i - v0 i) ^ 2)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linarith [evolution_term_pointwise ρPos ρNeg φ0 φ1 (v0 i) (v1 i)]

/-- Variational momentum temporal-evolution identity over `Ω` for essentially bounded
`φ^k, φ^{k+1} ∈ H¹(Ω)` and velocities `v^k, v^{k+1} ∈ H₀¹(Ω)^d`. -/
lemma evolution_term_estimate {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ρPos ρNeg : ℝ} {φ_k φ_k1 : W1p volume Ω 2} {v_k v_k1 : SobolevH10Vec Ω}
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1) :
    let φTilde := timeAvg φ_k φ_k1
    let vTilde := timeAvg v_k v_k1
    (∑ i : Fin d,
        l2Inner Ω
          (fun x ↦
            density ρPos ρNeg (W1p.value φTilde x) *
              (W1p.value (v_k1 i : W1p volume Ω 2) x - W1p.value (v_k i : W1p volume Ω 2) x))
          (W1p.value (vTilde i : W1p volume Ω 2))) +
      (1 / 2 : ℝ) *
        (∑ i : Fin d,
          l2Inner Ω
            (fun x ↦
              (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
                W1p.value (vTilde i : W1p volume Ω 2) x)
            (W1p.value (vTilde i : W1p volume Ω 2))) =
      (1 / 2 : ℝ) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (density ρPos ρNeg (W1p.value φ_k1 x) * velSqNorm v_k1 x -
              density ρPos ρNeg (W1p.value φ_k x) * velSqNorm v_k x)) -
        (1 / 8 : ℝ) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
              velDiffSqNorm v_k v_k1 x) := by
  intro φTilde vTilde
  have hρt := memLp_top_density ρPos ρNeg (memLp_top_timeAvg hφk hφk1)
  have hρdiff := memLp_sub_fun (memLp_top_density ρPos ρNeg hφk1) (memLp_top_density ρPos ρNeg hφk)
  have hint1 : ∀ i : Fin d, Integrable
      (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
          (W1p.value (v_k1 i : W1p volume Ω 2) x - W1p.value (v_k i : W1p volume Ω 2) x) *
          W1p.value (vTilde i : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := fun i ↦
    integrable_memLp_top_mul_lp2_mul_lp2 hρt
      (memLp_sub_fun (Lp.memLp (W1p.value (v_k1 i : W1p volume Ω 2)))
        (Lp.memLp (W1p.value (v_k i : W1p volume Ω 2))))
      (Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
  have hint2 : ∀ i : Fin d, Integrable
      (fun x ↦ (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
          W1p.value (vTilde i : W1p volume Ω 2) x * W1p.value (vTilde i : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := fun i ↦
    integrable_memLp_top_mul_lp2_mul_lp2 hρdiff
      (Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
      (Lp.memLp (W1p.value (vTilde i : W1p volume Ω 2)))
  have hint_lhs1 := integrable_finsetSum Finset.univ fun i _ ↦ hint1 i
  have hint_lhs2 := (integrable_finsetSum Finset.univ fun i _ ↦ hint2 i).const_mul (1 / 2 : ℝ)
  have hint_rhs1 := (integrable_sub_fun
    (integrable_density_mul_velSqNorm ρPos ρNeg hφk1 v_k1)
    (integrable_density_mul_velSqNorm ρPos ρNeg hφk v_k)).const_mul (1 / 2 : ℝ)
  have hint_rhs2 :=
    (integrable_density_diff_mul_velDiffSqNorm ρPos ρNeg hφk hφk1 v_k v_k1).const_mul (1 / 8 : ℝ)
  have hlhs1 := (integral_finsetSum Finset.univ fun i _ ↦ hint1 i).symm
  have hlhs2 := (integral_finsetSum Finset.univ fun i _ ↦ hint2 i).symm
  simp only [l2Inner_def]
  rw [hlhs1, hlhs2, ← integral_const_mul, ← integral_add hint_lhs1 hint_lhs2,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub hint_rhs1 hint_rhs2]
  have hvt_all : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d,
        W1p.value (vTilde i : W1p volume Ω 2) x =
          (W1p.value (v_k i : W1p volume Ω 2) x + W1p.value (v_k1 i : W1p volume Ω 2) x) / 2 :=
    ae_all_iff.mpr fun i ↦ value_timeAvg_vec_ae v_k v_k1 i
  refine integral_congr_ae ?_
  filter_upwards [value_timeAvg_ae φ_k φ_k1, hvt_all] with x hxφ hxv
  dsimp only [φTilde]
  simp only [hxφ, hxv, velSqNorm_def, velDiffSqNorm_def]
  exact evolution_term_pointwise_sum ρPos ρNeg (W1p.value φ_k x) (W1p.value φ_k1 x)
    (fun i ↦ W1p.value (v_k i : W1p volume Ω 2) x) (fun i ↦ W1p.value (v_k1 i : W1p volume Ω 2) x)

/-! ### Temporal correction estimate (`lem:temporal_correction_estimate`) -/

/-- General cubic-in-`δt` estimate for the momentum temporal correction term, valid for arbitrary
real density contrast `alpha ρPos ρNeg` (taking `|alpha ρPos ρNeg|`). -/
lemma temporal_correction_estimate_abs {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg δt Lφ Lv : ℝ} {φ_k φ_k1 : W1p volume Ω 2} {v_k v_k1 : SobolevH10Vec Ω}
    (hδt : 0 ≤ δt) (hLφ : 0 ≤ Lφ) (hLv : 0 ≤ Lv)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lφ * δt)
    (hv_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      velDiffSqNorm v_k v_k1 x ≤ (Lv * δt) ^ 2) :
    |(1 / 8 : ℝ) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
            velDiffSqNorm v_k v_k1 x| ≤
      (1 / 8 : ℝ) * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal *
        |alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3 := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hint := integrable_density_diff_mul_velDiffSqNorm ρPos ρNeg hφk hφk1 v_k v_k1
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |(density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
          velDiffSqNorm v_k v_k1 x| ≤
        |alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3 := by
    filter_upwards [hφ_lip, hv_lip] with x hxφ hxv
    rw [density_sub, abs_mul, abs_mul, abs_of_nonneg (velDiffSqNorm_nonneg v_k v_k1 x)]
    have hmul1 : |alpha ρPos ρNeg| * |W1p.value φ_k1 x - W1p.value φ_k x| ≤
        |alpha ρPos ρNeg| * (Lφ * δt) :=
      mul_le_mul_of_nonneg_left hxφ (abs_nonneg _)
    have hxv' : velDiffSqNorm v_k v_k1 x ≤ (Lv * δt) * (Lv * δt) := by
      have hsq : Real.sqrt (velDiffSqNorm v_k v_k1 x) ≤ Lv * δt :=
        Real.sqrt_le_iff.mpr ⟨mul_nonneg hLv hδt, hxv⟩
      have hmulv := mul_le_mul hsq hsq (Real.sqrt_nonneg _) (mul_nonneg hLv hδt)
      rwa [Real.mul_self_sqrt (velDiffSqNorm_nonneg v_k v_k1 x)] at hmulv
    calc
      |alpha ρPos ρNeg| * |W1p.value φ_k1 x - W1p.value φ_k x| * velDiffSqNorm v_k v_k1 x
          ≤ (|alpha ρPos ρNeg| * (Lφ * δt)) * ((Lv * δt) * (Lv * δt)) :=
        mul_le_mul hmul1 hxv' (velDiffSqNorm_nonneg v_k v_k1 x)
          (mul_nonneg (abs_nonneg _) (mul_nonneg hLφ hδt))
      _ = |alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3 := by ring
  have h2 := integral_mono_ae hint.abs (integrable_const _) hpt
  have hconst :
      ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (|alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3) =
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal *
          (|alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3) := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
  have hbound := abs_integral_le_integral_abs.trans (h2.trans_eq hconst)
  calc
    (1 / 8 : ℝ) *
        |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
            velDiffSqNorm v_k v_k1 x|
        ≤ (1 / 8 : ℝ) *
            ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal *
              (|alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3)) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (1 / 8 : ℝ) * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal *
          |alpha ρPos ρNeg| * Lφ * Lv ^ 2 * δt ^ 3 := by ring

/-- Cubic-in-`δt` estimate for the momentum temporal correction term when `0 ≤ alpha ρPos ρNeg`. -/
lemma temporal_correction_estimate {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρPos ρNeg δt Lφ Lv : ℝ} {φ_k φ_k1 : W1p volume Ω 2} {v_k v_k1 : SobolevH10Vec Ω}
    (hα : 0 ≤ alpha ρPos ρNeg)
    (hδt : 0 ≤ δt) (hLφ : 0 ≤ Lφ) (hLv : 0 ≤ Lv)
    (hφk : IsBoundedW1p φ_k) (hφk1 : IsBoundedW1p φ_k1)
    (hφ_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ_k1 x - W1p.value φ_k x| ≤ Lφ * δt)
    (hv_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      velDiffSqNorm v_k v_k1 x ≤ (Lv * δt) ^ 2) :
    |(1 / 8 : ℝ) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (density ρPos ρNeg (W1p.value φ_k1 x) - density ρPos ρNeg (W1p.value φ_k x)) *
            velDiffSqNorm v_k v_k1 x| ≤
      (1 / 8 : ℝ) * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal *
        alpha ρPos ρNeg * Lφ * Lv ^ 2 * δt ^ 3 := by
  have h := temporal_correction_estimate_abs (ρPos := ρPos) (ρNeg := ρNeg)
    hΩ hδt hLφ hLv hφk hφk1 hφ_lip hv_lip
  rwa [abs_of_nonneg hα] at h

end Papers.arxiv_2009_06628
