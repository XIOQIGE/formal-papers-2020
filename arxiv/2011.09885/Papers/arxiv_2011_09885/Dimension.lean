/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Barron, "An L^4 Maximal Estimate for
   Quadratic Weyl Sums", arXiv:2011.09885v4, https://arxiv.org/abs/2011.09885, DOI:
   https://doi.org/10.1093/imrn/rnab182. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.FractalTransfer
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.SobolevTransfer
public import Papers.arxiv_2011_09885.Defs

import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.CyclicCompletion
import Papers.arxiv_2011_09885.LowerBounds
import Papers.arxiv_2011_09885.MaximalEstimate

/-!
# Fractal Maximal Transfer and Hausdorff Dimension of the Quadratic Weyl Divergence Set

This module formalizes the fractal maximal transfer estimates and the exact Hausdorff dimension of
the quadratic Weyl maximal divergence set $\mathcal{O}_{\alpha}$ in Alex Barron,
*An $L^4$ maximal estimate for quadratic Weyl sums* (`arXiv:2011.09885v4`), proved under standard
Lean axioms on top of `PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger`,
`Papers.arxiv_2011_09885.MaximalEstimate`, and `Papers.arxiv_2011_09885.LowerBounds`.

## Main declarations

* Repaired cyclic completion: `Papers.arxiv_2011_09885.norm_quadWeylSum_le_cyclicCompletionSum`,
  `Papers.arxiv_2011_09885.cyclicCompletionMaxCircle`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_le_cyclicCompletionMaxCircle`.
* Frostman's lemma: `Papers.arxiv_2011_09885.frostman_lemma_Icc`,
  `Papers.arxiv_2011_09885.frostman_lemma_circle`.
* Fractal maximal transfer: `Papers.arxiv_2011_09885.fractalMax_sobolev_of_dyadic`,
  `Papers.arxiv_2011_09885.fractalMax_sobolev_of_conjecture`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_shift_fractal_L4_le`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_shift_fractal_sobolev_le`,
  `Papers.arxiv_2011_09885.cyclicCompletionMaxCircle_fractal_L4_le`.
* Measure & dimension: `Papers.arxiv_2011_09885.hausdorffMeasure_weylMaxDivergenceSet_eq_zero`,
  `Papers.arxiv_2011_09885.dimH_weylMaxDivergenceSet_le`,
  `Papers.arxiv_2011_09885.dimH_weylMaxDivergenceSetReal_le`,
  `Papers.arxiv_2011_09885.dimH_weylMaxDivergenceSet`,
  `Papers.arxiv_2011_09885.dimH_weylMaxDivergenceSetReal`.

## Source correspondence

`main.tex`:
* Lemma 4.1: `norm_quadWeylSum_le_cyclicCompletionSum`, `cyclicCompletionMaxCircle`,
  `quadWeylMaxCircle_le_cyclicCompletionMaxCircle`.
* Lemma 4.2: `frostman_lemma_Icc`, `frostman_lemma_circle`.
* Lemma 4.3: `fractalMax_sobolev_of_dyadic`, `fractalMax_sobolev_of_conjecture`,
  `quadWeylMaxCircle_shift_fractal_L4_le`, `quadWeylMaxCircle_shift_fractal_sobolev_le`,
  `cyclicCompletionMaxCircle_fractal_L4_le`.
* Displays (4.2)–(4.4) and Proposition 1.1:
  `hausdorffMeasure_weylMaxDivergenceSet_eq_zero`, `dimH_weylMaxDivergenceSet_le`,
  `dimH_weylMaxDivergenceSetReal_le`, `dimH_weylMaxDivergenceSet`,
  `dimH_weylMaxDivergenceSetReal`.

## Formalization notes

See `Papers/arxiv_2011_09885/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2011_09885/Errata.lean`: in Lemma 4.1, `barronCompletionSum` omits the $h = 0$ mode
and uses asymmetric weights $h^{-1}$ instead of $\min(h, M - h)^{-1}$. Replacing it by
`cyclicCompletionSum` / `cyclicCompletionMaxCircle` restores dominance for $N \le M$ with
$O(1 + \log M)$ harmonic weight.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology GaussSum
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Repaired Cyclic Completion Lemma -/

/-- Repaired pointwise completion bound for quadratic Weyl sums ($1 \le M$, $N \le M$). -/
theorem norm_quadWeylSum_le_cyclicCompletionSum {N M : ℕ} (hM : 1 ≤ M) (hNM : N ≤ M) (x t : ℝ) :
    ‖quadWeylSum N x t‖ ≤ cyclicCompletionSum M x t := by
  rw [cyclicCompletionSum_def]; exact AddCircle.norm_quadWeylSum_le_cyclicCompletion hNM hM x t

/-- Repaired cyclic completion maximal function on `UnitAddCircle`. -/
def cyclicCompletionMaxCircle (M : ℕ) (x : UnitAddCircle) : ℝ :=
  quadWeylMaxCircle M x + (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
    quadWeylMaxCircle M (x + (((h : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle))

theorem cyclicCompletionMaxCircle_def (M : ℕ) (x : UnitAddCircle) :
    cyclicCompletionMaxCircle M x = quadWeylMaxCircle M x +
      (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
        quadWeylMaxCircle M (x + (((h : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)) := by rfl

@[simp, grind =] theorem cyclicCompletionMaxCircle_zero (x : UnitAddCircle) :
    cyclicCompletionMaxCircle 0 x = 0 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x; simp [cyclicCompletionMaxCircle_def]

@[simp, grind =] theorem cyclicCompletionMaxCircle_one (x : UnitAddCircle) :
    cyclicCompletionMaxCircle 1 x = 1 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x; simp [cyclicCompletionMaxCircle_def]

private lemma inv_min_nonneg {M h : ℕ} (hh : h ∈ Finset.Icc 1 (M - 1)) :
    0 ≤ (1 / (min h (M - h) : ℝ)) :=
  one_div_nonneg.mpr (le_min (Nat.cast_nonneg h)
    (sub_nonneg.mpr (by exact_mod_cast (by rw [Finset.mem_Icc] at hh; omega : h ≤ M))))

/-- Nonnegativity of `Papers.arxiv_2011_09885.cyclicCompletionMaxCircle`. -/
theorem cyclicCompletionMaxCircle_nonneg (M : ℕ) (x : UnitAddCircle) :
    0 ≤ cyclicCompletionMaxCircle M x := by
  rw [cyclicCompletionMaxCircle_def]
  exact add_nonneg (quadWeylMaxCircle_nonneg M x) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ hh ↦ mul_nonneg (inv_min_nonneg hh) (quadWeylMaxCircle_nonneg M _)))

/-- Continuity of `Papers.arxiv_2011_09885.cyclicCompletionMaxCircle M` on `UnitAddCircle`. -/
@[fun_prop] theorem continuous_cyclicCompletionMaxCircle (M : ℕ) :
    Continuous (cyclicCompletionMaxCircle M) := by
  rw [funext (cyclicCompletionMaxCircle_def M)]; fun_prop

/-- Pointwise dominance of `quadWeylMaxCircle N` by `cyclicCompletionMaxCircle M` ($N \le M$). -/
theorem quadWeylMaxCircle_le_cyclicCompletionMaxCircle {N M : ℕ} (hM : 1 ≤ M) (hNM : N ≤ M)
    (x : UnitAddCircle) : quadWeylMaxCircle N x ≤ cyclicCompletionMaxCircle M x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, -, ht⟩ := exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax N u
  rw [quadWeylMaxCircle_coe, ← ht, cyclicCompletionMaxCircle_def]
  refine (norm_quadWeylSum_le_cyclicCompletionSum hM hNM u t).trans ?_
  rw [cyclicCompletionSum_def, quadWeylMaxCircle_coe]
  refine add_le_add (norm_quadWeylSum_le_quadWeylMax M u t) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left ?_ (inv_min_nonneg hh)) (by norm_num))
  rw [← AddCircle.coe_add, quadWeylMaxCircle_coe]
  exact norm_quadWeylSum_le_quadWeylMax M (u + (h : ℝ) / (M : ℝ)) t

/-! ### Part 2: Frostman's Lemma on `[0, 1]` and `UnitAddCircle` -/

/-- Borel Frostman's lemma on $[0, 1]$ with interval decay $\mu([a, b]) \le C (b - a)^\gamma$. -/
theorem frostman_lemma_Icc {γ : ℝ} (hγ : 0 < γ) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) (hpos : 0 < μH[γ] S) :
    ∃ (μ : Measure ℝ) (C : ℝ≥0∞), IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      0 < μ S ∧ MeasureTheory.IsFrostmanMeasure μ γ C ⊤ ∧
      ∀ a b : ℝ, a ≤ b → μ (Set.Icc a b) ≤ C * ENNReal.ofReal ((b - a) ^ γ) := by
  obtain ⟨μ, C, hfin, hcompl, hμ_pos, hfrost⟩ :=
    AddCircle.exists_frostmanMeasure_real_of_measurableSet hγ.le hS hpos
  refine ⟨μ, C, hfin, hcompl, measure_mono_null (Set.compl_subset_compl.mpr hsub) hcompl,
    hμ_pos, hfrost, fun a b hab ↦ ?_⟩
  have hIcc_eq : Set.Icc a b = Metric.closedBall ((a + b) / 2) ((b - a) / 2) := by
    ext x; simp only [Set.mem_Icc, Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hIcc_eq]; refine (hfrost.measure_closedBall_le_of_top ((a + b) / 2) (by linarith)).trans ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) hγ.le]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hγ.le) zero_le

/-- Borel Frostman's lemma on `UnitAddCircle`. -/
theorem frostman_lemma_circle {γ : ℝ} (hγ : 0 < γ) {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (hpos : 0 < μH[γ] S) : ∃ (μ : Measure UnitAddCircle) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ 0 < μ S ∧ MeasureTheory.IsFrostmanMeasure μ γ C ⊤ :=
  AddCircle.exists_frostmanMeasure_unitAddCircle_of_measurableSet hγ.le hS hpos

/-! ### Part 3: Fractal Maximal Transfer -/

/-- Dyadic Sobolev fractal maximal transfer on `UnitAddCircle`: an $L^4(\mathbb{T})$ maximal bound
with factor $C_0 M^{1 / 4 + \varepsilon}$ on $[-M, M]$ implies an $L^4(\mu) \leftarrow H^s$ bound
for $0 < \gamma \le 1$ and $s > 1 / 2 - \gamma / 4 + \varepsilon$. -/
theorem fractalMax_sobolev_of_dyadic {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀)
    (hL4 : ∀ (M : ℕ) (b : ℤ → ℂ), 1 ≤ M → (∫ x : UnitAddCircle,
      (AddCircle.periodicSchrodingerMaxCircle b
        (Finset.Icc (-(M : ℤ)) (M : ℤ)) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂AddCircle.haarAddCircle) ^
        ((1 : ℝ) / 4) ≤ C₀ * (M : ℝ) ^ ((1 : ℝ) / 4 + ε) *
          (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖b n‖ ^ 2) ^ ((1 : ℝ) / 2))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {s : ℝ} (hs : 1 / 2 - γ / 4 + ε < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
      (∫ x : UnitAddCircle, (AddCircle.periodicSchrodingerMaxCircle a
        (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) ≤
        K * C.toReal ^ ((1 : ℝ) / 4) *
          AddCircle.sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) :=
  AddCircle.eLpNorm_periodicSchrodingerMax_fractal_of_dyadic hε hC₀ hL4 hγ0 hγ1 hs

/-- Conjectural Sobolev fractal maximal transfer on `UnitAddCircle` under
`AddCircle.SchrodingerMaximalConjectureAt 4` ($0 < \gamma \le 1$, $s > 1 / 2 - \gamma / 4$). -/
theorem fractalMax_sobolev_of_conjecture
    (hconj : AddCircle.SchrodingerMaximalConjectureAt 4) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {s : ℝ} (hs : 1 / 2 - γ / 4 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
      (∫ x : UnitAddCircle, (AddCircle.periodicSchrodingerMaxCircle a
        (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) ≤
        K * C.toReal ^ ((1 : ℝ) / 4) *
          AddCircle.sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) :=
  AddCircle.eLpNorm_periodicSchrodingerMax_fractal_of_conjecture hconj hγ0 hγ1 hs

/-- Scale-explicit fractal $L^4(\mu)$ maximal bound for translated quadratic Weyl sums on
`UnitAddCircle` ($\varepsilon > 0$, $0 < \gamma \le 1$, $M \ge 1$). -/
theorem quadWeylMaxCircle_shift_fractal_L4_le {ε γ : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ K > 0, ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ (M : ℕ) (y₀ : UnitAddCircle), 1 ≤ M →
        (∫ x : UnitAddCircle, (quadWeylMaxCircle M (x + y₀)) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
          K * C.toReal ^ ((1 : ℝ) / 4) * (M : ℝ) ^ (1 - γ / 4 + ε) := by
  obtain ⟨C₀, hC₀, hL4⟩ := weylMaximal_L4_circle hε
  let A : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4) * (25 : ℝ) ^ ((1 : ℝ) / 4)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  refine ⟨A * C₀, by positivity, fun {μ C} _ hμ M y₀ hM ↦ ?_⟩
  let ν : Measure UnitAddCircle := μ.map (· + y₀)
  have _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  have hν := AddCircle.isFrostmanMeasure_map_add_left hμ y₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hloc := AddCircle.integral_periodicSchrodingerMaxCircle_Icc_one_rpow_le hM (p := 4)
    (by norm_num) hγ0 hγ1 hν (fun _ ↦ 1)
  have hpow_eq (ρ : Measure UnitAddCircle) :
      ∫ x : UnitAddCircle, (AddCircle.periodicSchrodingerMaxCircle (fun _ ↦ 1)
        (Finset.Icc (1 : ℤ) (M : ℤ)) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂ρ =
      ∫ x : UnitAddCircle, (quadWeylMaxCircle M x) ^ 4 ∂ρ := by
    congr 1; ext x; rw [← quadWeylMaxCircle_def]; norm_cast
  rw [hpow_eq ν, hpow_eq AddCircle.haarAddCircle,
    show ((4 : ℝ) - 1) / 4 = (3 : ℝ) / 4 by norm_num] at hloc
  rw [AddCircle.integral_map_add_left μ (fun x ↦ (quadWeylMaxCircle M x) ^ 4) y₀]
  refine hloc.trans ((mul_le_mul_of_nonneg_left (hL4 M) (by positivity)).trans_eq ?_)
  rw [show A * C.toReal ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 - γ) / 4) *
      (C₀ * (M : ℝ) ^ ((3 : ℝ) / 4 + ε)) = (A * C₀) * C.toReal ^ ((1 : ℝ) / 4) *
      ((M : ℝ) ^ ((1 - γ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4 + ε)) by ring, ← Real.rpow_add hM_pos]
  congr 2; ring

/-- Sobolev-norm fractal $L^4(\mu)$ maximal bound for translated quadratic Weyl sums on
`UnitAddCircle` ($0 < \gamma \le 1$, $s > 1 / 2 - \gamma / 4$, $M \ge 1$). -/
theorem quadWeylMaxCircle_shift_fractal_sobolev_le {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs : 1 / 2 - γ / 4 < s) :
    ∃ K > 0, ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ (M : ℕ) (x₀ : ℝ), 1 ≤ M →
        (∫ x : UnitAddCircle, (quadWeylMaxCircle M (x + (x₀ : UnitAddCircle))) ^ 4 ∂μ) ^
            ((1 : ℝ) / 4) ≤ K * C.toReal ^ ((1 : ℝ) / 4) *
          AddCircle.sobolevNormFinset s
            (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x₀ : ℂ)))
            (Finset.Icc (1 : ℤ) (M : ℤ)) := by
  let ε : ℝ := s - (1 / 2 - γ / 4); have hε : 0 < ε := sub_pos.mpr hs
  have hs_pos : 0 < s := by linarith
  obtain ⟨K₁, hK₁, hshift⟩ := quadWeylMaxCircle_shift_fractal_L4_le hε hγ0 hγ1
  refine ⟨K₁ * (2 : ℝ) ^ (s + 1 / 2), by positivity, fun {μ C} _ hμ M x₀ hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let a : ℤ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x₀ : ℂ))
  have ha_norm (n : ℤ) : ‖a n‖ = 1 := by
    dsimp [a]; rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x₀ : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let m₀ : ℕ := (M + 1) / 2; let S_hi : Finset ℤ := Finset.Icc (m₀ : ℤ) (M : ℤ)
  have hsub : S_hi ⊆ Finset.Icc (1 : ℤ) (M : ℤ) := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨(show (1 : ℤ) ≤ (m₀ : ℤ) by dsimp [m₀]; omega).trans hn.1, hn.2⟩
  have hcard_ge : (M : ℝ) / 2 ≤ (S_hi.card : ℝ) := by
    have hnat : M ≤ 2 * S_hi.card := by dsimp [S_hi, m₀]; rw [Int.card_Icc]; omega
    linarith [show (M : ℝ) ≤ 2 * (S_hi.card : ℝ) by exact_mod_cast hnat]
  have hterm_ge : ∀ n ∈ S_hi, ((M : ℝ) / 2) ^ (2 * s) ≤ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have hn_ge : (M : ℝ) / 2 ≤ 1 + |(n : ℝ)| := by
      have hm₀ : M ≤ 2 * m₀ := by dsimp [m₀]; omega
      linarith [show (M : ℝ) ≤ 2 * (m₀ : ℝ) by exact_mod_cast hm₀,
        show (m₀ : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.1, le_abs_self (n : ℝ)]
    rw [ha_norm n, mul_one, ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ s) 2,
      ← Real.rpow_mul (by positivity), show s * ((2 : ℕ) : ℝ) = 2 * s by push_cast; ring]
    exact Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
  have hsum_ge : ((M : ℝ) / 2) ^ (2 * s + 1) ≤
      ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 :=
    calc ((M : ℝ) / 2) ^ (2 * s + 1)
        = ((M : ℝ) / 2) * ((M : ℝ) / 2) ^ (2 * s) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
      _ ≤ ∑ _n ∈ S_hi, ((M : ℝ) / 2) ^ (2 * s) := by
          simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ ≤ ∑ n ∈ S_hi, ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hsob_ge : (M : ℝ) ^ (s + 1 / 2) ≤
      (2 : ℝ) ^ (s + 1 / 2) * AddCircle.sobolevNormFinset s a (Finset.Icc (1 : ℤ) (M : ℤ)) := by
    have hrpow := Real.rpow_le_rpow (by positivity) hsum_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← AddCircle.sobolevNormFinset_def, ← Real.rpow_mul (by positivity),
      show (2 * s + 1) * (1 / 2 : ℝ) = s + 1 / 2 by ring,
      Real.div_rpow hM_pos.le (by norm_num)] at hrpow
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s + 1 / 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hrpow h2pos.le
    rwa [mul_div_cancel₀ _ h2pos.ne'] at hmul
  refine (hshift hμ M (x₀ : UnitAddCircle) hM).trans ?_
  rw [show 1 - γ / 4 + ε = s + 1 / 2 by dsimp [ε]; ring]
  exact (mul_le_mul_of_nonneg_left hsob_ge (by positivity)).trans_eq (by ring)

private lemma memLp_four_of_continuous (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    {g : UnitAddCircle → ℝ} (hg : Continuous g) : MemLp g 4 μ :=
  (hg.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace g) μ).mono_exponent le_top

private lemma eLpNorm_four_eq_ofReal (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    {g : UnitAddCircle → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    eLpNorm g 4 μ = ENNReal.ofReal ((∫ x : UnitAddCircle, (g x) ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := by
  have h := (memLp_four_of_continuous μ hg_cont).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat] at h; rw [h, ← one_div]
  refine congrArg ENNReal.ofReal (congrArg (· ^ ((1 : ℝ) / 4)) (integral_congr_ae ?_))
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (hg_nn x)]; norm_cast

/-- Fractal $L^4(\mu)$ maximal bound for `cyclicCompletionMaxCircle` ($\varepsilon > 0$,
$0 < \gamma \le 1$, $M \ge 1$). -/
theorem cyclicCompletionMaxCircle_fractal_L4_le {ε γ : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) :
    ∃ K > 0, ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ M : ℕ, 1 ≤ M →
        (∫ x : UnitAddCircle, (cyclicCompletionMaxCircle M x) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
          K * C.toReal ^ ((1 : ℝ) / 4) * (M : ℝ) ^ (1 - γ / 4 + ε) := by
  obtain ⟨K₁, hK₁, hshift⟩ := quadWeylMaxCircle_shift_fractal_L4_le (half_pos hε) hγ0 hγ1
  refine ⟨K₁ * (2 + 2 / ε), by positivity, fun {μ C} _ hμ M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let B : ℝ := K₁ * C.toReal ^ ((1 : ℝ) / 4) * (M : ℝ) ^ (1 - γ / 4 + ε / 2)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  let g₀ := quadWeylMaxCircle M; let w (h : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / (min h (M - h) : ℝ))
  let g_sh (h : ℕ) (x : UnitAddCircle) :=
    quadWeylMaxCircle M (x + (((h : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle))
  have hg_sh_cont (h : ℕ) : Continuous (g_sh h) :=
    (continuous_quadWeylMaxCircle M).comp (continuous_id.add continuous_const)
  have hw_nn (h : ℕ) (hh : h ∈ Finset.Icc 1 (M - 1)) : 0 ≤ w h :=
    mul_nonneg (by norm_num) (inv_min_nonneg hh)
  have hcyc_eq : cyclicCompletionMaxCircle M = g₀ + ∑ h ∈ Finset.Icc 1 (M - 1), w h • g_sh h := by
    ext x; simp [cyclicCompletionMaxCircle_def, g₀, w, g_sh, Finset.mul_sum, mul_assoc]
  have hg₀_le : eLpNorm g₀ 4 μ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_four_eq_ofReal μ (continuous_quadWeylMaxCircle M) (quadWeylMaxCircle_nonneg M)]
    exact ENNReal.ofReal_le_ofReal (by simpa [g₀, B] using hshift hμ M 0 hM)
  have hg_sh_le (h : ℕ) (hh : h ∈ Finset.Icc 1 (M - 1)) :
      eLpNorm (w h • g_sh h) 4 μ ≤ ENNReal.ofReal (w h * B) := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hw_nn h hh),
      eLpNorm_four_eq_ofReal μ (hg_sh_cont h) (fun _ ↦ quadWeylMaxCircle_nonneg M _),
      ENNReal.ofReal_mul (hw_nn h hh)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hshift hμ M _ hM)) zero_le
  have heLp_le : eLpNorm (cyclicCompletionMaxCircle M) 4 μ ≤
      ENNReal.ofReal ((1 + ∑ h ∈ Finset.Icc 1 (M - 1), w h) * B) := by
    rw [hcyc_eq]
    calc eLpNorm (g₀ + ∑ h ∈ Finset.Icc 1 (M - 1), w h • g_sh h) 4 μ
        ≤ eLpNorm g₀ 4 μ + ∑ h ∈ Finset.Icc 1 (M - 1), eLpNorm (w h • g_sh h) 4 μ :=
          (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (eLpNorm_sum_le (by norm_num)))
      _ ≤ ENNReal.ofReal B + ∑ h ∈ Finset.Icc 1 (M - 1), ENNReal.ofReal (w h * B) :=
          add_le_add hg₀_le (Finset.sum_le_sum hg_sh_le)
      _ = ENNReal.ofReal ((1 + ∑ h ∈ Finset.Icc 1 (M - 1), w h) * B) := by
          have hwB (h : ℕ) (hh : h ∈ Finset.Icc 1 (M - 1)) : 0 ≤ w h * B :=
            mul_nonneg (hw_nn h hh) hB_nn
          rw [← ENNReal.ofReal_sum_of_nonneg hwB,
            ← ENNReal.ofReal_add hB_nn (Finset.sum_nonneg hwB), ← Finset.sum_mul, add_mul, one_mul]
  rw [eLpNorm_four_eq_ofReal μ (continuous_cyclicCompletionMaxCircle M)
    (cyclicCompletionMaxCircle_nonneg M)] at heLp_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (add_nonneg zero_le_one (Finset.sum_nonneg hw_nn)) hB_nn)).mp heLp_le
  have hw_sum_le : 1 + ∑ h ∈ Finset.Icc 1 (M - 1), w h ≤ (2 + 2 / ε) * (M : ℝ) ^ (ε / 2) := by
    have hharm : ∑ h ∈ Finset.Icc 1 (M - 1), w h ≤ 1 + Real.log (M : ℝ) := by
      dsimp [w]; rw [← Finset.mul_sum]; linarith [AddCircle.sum_inv_min_le_two_mul_one_add_log hM]
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_pos (ε / 2))
    rw [Real.log_rpow hM_pos] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (ε / 2) * Real.log (M : ℝ) ≤
      (M : ℝ) ^ (ε / 2)) (by positivity : (0 : ℝ) ≤ 2 / ε)
    rw [show (2 / ε) * ((ε / 2) * Real.log (M : ℝ)) = Real.log (M : ℝ) by
      field_simp [hε.ne']] at h3
    have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) :=
      Real.one_le_rpow (by exact_mod_cast hM) (half_pos hε).le
    linarith [show 2 * (M : ℝ) ^ (ε / 2) + (2 / ε) * (M : ℝ) ^ (ε / 2) =
      (2 + 2 / ε) * (M : ℝ) ^ (ε / 2) by ring]
  refine (hreal_le.trans (mul_le_mul_of_nonneg_right hw_sum_le hB_nn)).trans_eq ?_
  rw [show ((2 + 2 / ε) * (M : ℝ) ^ (ε / 2)) * B = (K₁ * (2 + 2 / ε)) * C.toReal ^ ((1 : ℝ) / 4) *
    ((M : ℝ) ^ (1 - γ / 4 + ε / 2) * (M : ℝ) ^ (ε / 2)) by dsimp [B]; ring,
    ← Real.rpow_add hM_pos]
  congr 2; ring

/-! ### Part 4: Dyadic Stopping-Time Upper Bound and Exact Hausdorff Dimension -/

/-- Vanishing of $\mathcal{H}^\gamma(\mathcal{O}_\alpha)$ for $3 / 4 \le \alpha \le 1$ and
$\gamma > 4(1 - \alpha)$. -/
theorem hausdorffMeasure_weylMaxDivergenceSet_eq_zero {α γ : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α)
    (hα2 : α ≤ 1) (hγ : 4 * (1 - α) < γ) : μH[γ] (weylMaxDivergenceSet α) = 0 := by
  have hα_nn : 0 ≤ α := by linarith
  have hγ0 : 0 < γ := by linarith
  rcases lt_or_ge 1 γ with hγ_gt | hγ1
  · have hlip : LipschitzWith 1 ((↑) : ℝ → UnitAddCircle) := .of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    have himg := hlip.hausdorffMeasure_image_le hγ0.le (weylMaxDivergenceSetReal α)
    rw [weylMaxDivergenceSet_eq_coe_image, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
    let d : ℝ≥0 := ⟨γ, hγ0.le⟩
    have hzero := hausdorffMeasure_of_dimH_lt (s := weylMaxDivergenceSetReal α) (d := d)
      (((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ).trans_lt
        (ENNReal.coe_lt_coe.mpr (Subtype.mk_lt_mk.mpr hγ_gt)))
    have hd_coe : (d : ℝ) = γ := rfl; rw [hd_coe] at hzero
    exact le_bot_iff.mp (himg.trans_eq hzero)
  · by_contra hne
    obtain ⟨μ, C, _, _, hμ_pos, hμ_frost⟩ := frostman_lemma_circle hγ0
      (measurableSet_weylMaxDivergenceSet α) (pos_iff_ne_zero.mpr hne)
    let m₀ : ℝ := (μ (weylMaxDivergenceSet α)).toReal
    have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
    let δ : ℝ := γ - 4 * (1 - α); have hδ : 0 < δ := sub_pos.mpr hγ
    let ε : ℝ := δ / 8; have hε : 0 < ε := by dsimp [ε]; positivity
    let η : ℝ := δ / 2; have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨K, hK, hcyc⟩ := cyclicCompletionMaxCircle_fractal_L4_le hε hγ0 hγ1
    let B : ℝ := (K * C.toReal ^ ((1 : ℝ) / 4)) ^ 4
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hint_le (M' : ℕ) (hM' : 1 ≤ M') :
        ∫ x : UnitAddCircle, (cyclicCompletionMaxCircle M' x) ^ 4 ∂μ ≤
          B * (M' : ℝ) ^ (4 - γ + 4 * ε) := by
      have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
      have hint_nn : 0 ≤ ∫ x : UnitAddCircle, (cyclicCompletionMaxCircle M' x) ^ 4 ∂μ :=
        integral_nonneg fun _ ↦ by positivity
      have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _) (hcyc hμ_frost M' hM') 4
      rwa [← Real.rpow_natCast ((∫ x, _ ∂μ) ^ _) 4, ← Real.rpow_mul hint_nn,
        show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one, mul_pow,
        ← Real.rpow_natCast ((M' : ℝ) ^ _) 4, ← Real.rpow_mul hM'_pos.le,
        show (1 - γ / 4 + ε) * ((4 : ℕ) : ℝ) = 4 - γ + 4 * ε by push_cast; ring] at h4
    let r : ℝ := (2 : ℝ) ^ (-η); have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt_one : r < 1 := by
      dsimp [r]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hη)
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    let D : ℝ := (2 : ℝ) ^ (4 * α) * B * r; have hD_nn : 0 ≤ D := by dsimp [D]; positivity
    have hm₀_bound : ∀ M : ℕ, 1 ≤ M → m₀ ≤ D * (1 - r)⁻¹ * (M : ℝ) ^ (-η) := by
      intro M hM; have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      let E_blk (k : ℕ) : Set UnitAddCircle :=
        (⋃ N ∈ Finset.Ico (2 ^ k * M) (2 ^ (k + 1) * M), weylSuperlevelSet α N) \
          ⋃ N ∈ Finset.Ico M (2 ^ k * M), weylSuperlevelSet α N
      have hE_meas (k : ℕ) : MeasurableSet (E_blk k) :=
        ((Finset.Ico (2 ^ k * M) (2 ^ (k + 1) * M)).measurableSet_biUnion fun N _ ↦
          measurableSet_weylLargeSet α 1 N).diff
          ((Finset.Ico M (2 ^ k * M)).measurableSet_biUnion fun N _ ↦
            measurableSet_weylLargeSet α 1 N)
      have hcov : weylMaxDivergenceSet α ⊆ ⋃ k : ℕ, E_blk k := by
        intro x hx; classical
        obtain ⟨N₁, hMN₁, hN₁⟩ := frequently_atTop.mp ((mem_weylMaxDivergenceSet α x).mp hx) M
        have hex : ∃ N, M ≤ N ∧ x ∈ weylSuperlevelSet α N :=
          ⟨N₁, hMN₁, (mem_weylSuperlevelSet α N₁ x).mpr hN₁⟩
        let N₀ : ℕ := Nat.find hex; obtain ⟨hMN₀, hxN₀⟩ := Nat.find_spec hex
        let k : ℕ := Nat.log 2 (N₀ / M)
        have hlo : 2 ^ k * M ≤ N₀ :=
          (Nat.mul_le_mul_right M (Nat.pow_log_le_self 2 (Nat.div_pos hMN₀ hM).ne')).trans
            (Nat.div_mul_le_self N₀ M)
        have hhi : N₀ < 2 ^ (k + 1) * M :=
          (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_pow_succ_log_self (by norm_num) (N₀ / M))
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨N₀, Finset.mem_Ico.mpr ⟨hlo, hhi⟩,
          hxN₀⟩, fun hx_prev ↦ ?_⟩
        rcases Set.mem_iUnion₂.mp hx_prev with ⟨N, hN_Ico, hxN⟩; rw [Finset.mem_Ico] at hN_Ico
        exact Nat.find_min hex (hN_Ico.2.trans_le hlo) ⟨hN_Ico.1, hxN⟩
      have hEk_le (k : ℕ) :
          μ (E_blk k) ≤ ENNReal.ofReal (D * (M : ℝ) ^ (-η)) * (ENNReal.ofReal r) ^ k := by
        let M_k : ℕ := 2 ^ (k + 1) * M; have hM_k_1 : 1 ≤ M_k := Nat.mul_pos (by positivity) hM
        have hM_k_pos : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hM_k_1
        have hpt : ∀ x ∈ E_blk k, 1 ≤ (2 : ℝ) ^ (4 * α) * (M_k : ℝ) ^ (-(4 * α)) *
            (cyclicCompletionMaxCircle M_k x) ^ 4 := by
          intro x hx; rcases Set.mem_iUnion₂.mp hx.1 with ⟨N, hN_Ico, hxN⟩
          rw [Finset.mem_Ico] at hN_Ico; rw [mem_weylSuperlevelSet] at hxN
          have hbase : (M_k : ℝ) ^ α ≤ (2 : ℝ) ^ α * cyclicCompletionMaxCircle M_k x := by
            rw [show (M_k : ℝ) = 2 * ((2 ^ k * M : ℕ) : ℝ) by dsimp [M_k]; push_cast; ring,
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN_Ico.1) hα_nn).trans
                (hxN.trans (quadWeylMaxCircle_le_cyclicCompletionMaxCircle hM_k_1 hN_Ico.2.le x)))
              (by positivity)
          have h4 := pow_le_pow_left₀ (by positivity) hbase 4
          rw [← Real.rpow_natCast ((M_k : ℝ) ^ α) 4, ← Real.rpow_mul hM_k_pos.le, mul_pow,
            ← Real.rpow_natCast ((2 : ℝ) ^ α) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show α * ((4 : ℕ) : ℝ) = 4 * α by push_cast; ring] at h4
          have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hM_k_pos.le (-(4 * α)))
          rw [← Real.rpow_add hM_k_pos, neg_add_cancel, Real.rpow_zero] at hmul
          exact hmul.trans_eq (by ring)
        let g : UnitAddCircle → ℝ := fun x ↦ (cyclicCompletionMaxCircle M_k x) ^ 4
        have hg_int : Integrable g μ :=
          ((continuous_cyclicCompletionMaxCircle M_k).pow 4).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        have hreal_Ek : (μ (E_blk k)).toReal ≤ D * (M : ℝ) ^ (-η) * r ^ k := by
          have h1 : (μ (E_blk k)).toReal = ∫ _x in E_blk k, (1 : ℝ) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
          have h2 := setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
            (hg_int.integrableOn.const_mul _) (hE_meas k) hpt
          rw [integral_const_mul] at h2
          have h3 : ∫ x in E_blk k, g x ∂μ ≤ ∫ x : UnitAddCircle, g x ∂μ :=
            setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ ↦ by
              dsimp [g]; positivity)
          have hMk_pow : (M_k : ℝ) ^ (-(4 * α)) * (M_k : ℝ) ^ (4 - γ + 4 * ε) =
              r * (M : ℝ) ^ (-η) * r ^ k := by
            rw [← Real.rpow_add hM_k_pos,
              show -(4 * α) + (4 - γ + 4 * ε) = -η by dsimp [η, ε, δ]; ring,
              show (M_k : ℝ) = (2 : ℝ) ^ (k + 1) * (M : ℝ) by dsimp [M_k]; push_cast; rfl,
              Real.mul_rpow (by positivity) hM_pos.le, pow_succ',
              Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show (k : ℝ) * (-η) = (-η) * (k : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
            dsimp [r]; ring
          refine ((h1.trans_le h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans
            ((mul_le_mul_of_nonneg_left (hint_le M_k hM_k_1) (by positivity)).trans_eq ?_)
          rw [show (2 : ℝ) ^ (4 * α) * (M_k : ℝ) ^ (-(4 * α)) *
            (B * (M_k : ℝ) ^ (4 - γ + 4 * ε)) = (2 : ℝ) ^ (4 * α) * B *
            ((M_k : ℝ) ^ (-(4 * α)) * (M_k : ℝ) ^ (4 - γ + 4 * ε)) by ring, hMk_pow]
          dsimp [D]; ring
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E_blk k))]
        refine (ENNReal.ofReal_le_ofReal hreal_Ek).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg hD_nn (by positivity)), ENNReal.ofReal_pow hr_pos.le]
      have htot : μ (weylMaxDivergenceSet α) ≤ ENNReal.ofReal (D * (1 - r)⁻¹ * (M : ℝ) ^ (-η)) :=
        calc μ (weylMaxDivergenceSet α)
            ≤ ∑' k : ℕ, μ (E_blk k) := (measure_mono hcov).trans (measure_iUnion_le E_blk)
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (D * (M : ℝ) ^ (-η)) * (ENNReal.ofReal r) ^ k :=
              tsum_le_tsum hEk_le
          _ = ENNReal.ofReal (D * (1 - r)⁻¹ * (M : ℝ) ^ (-η)) := by
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_sub _ hr_pos.le, ← ENNReal.ofReal_inv_of_pos h1mr_pos,
                ← ENNReal.ofReal_mul (mul_nonneg hD_nn (by positivity))]
              congr 1; ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    let R : ℝ := (D + 1) * (1 - r)⁻¹ / (m₀ / 2); have hR_pos : 0 < R := by dsimp [R]; positivity
    let M : ℕ := max 1 (Nat.ceil (R ^ (1 / η))); have hM1 : 1 ≤ M := le_max_left 1 _
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hge : R ^ (1 / η) ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hR_le : R ≤ (M : ℝ) ^ η := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hge hη.le
      rwa [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h
    have hM_neg : (M : ℝ) ^ (-η) ≤ (m₀ / 2) / ((D + 1) * (1 - r)⁻¹) := by
      rw [Real.rpow_neg hM_pos.le, ← one_div]
      refine (one_div_le_one_div_of_le hR_pos hR_le).trans_eq ?_
      dsimp [R]; field_simp [hm₀_pos.ne', h1mr_pos.ne', (by positivity : (0 : ℝ) < D + 1).ne']
    have hcontra : D * (1 - r)⁻¹ * (M : ℝ) ^ (-η) ≤ m₀ / 2 :=
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1mr_pos.le))
        (by positivity)).trans (mul_le_mul_of_nonneg_left hM_neg (by positivity))).trans_eq
        (mul_div_cancel₀ _
          (mul_ne_zero (by positivity : (0 : ℝ) < D + 1).ne' (inv_ne_zero h1mr_pos.ne')))
    linarith [hm₀_bound M hM1]

/-- Hausdorff dimension upper bound $\dim_{\mathrm{H}}(\mathcal{O}_{\alpha}) \le 4(1 - \alpha)$ on
`UnitAddCircle` for $3 / 4 \le \alpha \le 1$. -/
theorem dimH_weylMaxDivergenceSet_le {α : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α) (hα2 : α ≤ 1) :
    dimH (weylMaxDivergenceSet α) ≤ ENNReal.ofReal (4 * (1 - α)) := by
  refine dimH_le fun d hd ↦ ?_; by_contra hlt; push Not at hlt
  have hd_pos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (pos_of_gt hlt))
  have hd_gt : 4 * (1 - α) < (d : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp (by simpa [ENNReal.ofReal_coe_nnreal] using hlt)
  exact ENNReal.zero_ne_top (hausdorffMeasure_weylMaxDivergenceSet_eq_zero hα1 hα2 hd_gt ▸ hd)

/-- Hausdorff dimension upper bound $\dim_{\mathrm{H}}(\mathcal{O}_{\alpha}^{\mathbb{R}}) \le
4(1 - \alpha)$ on $[0, 1]$ for $3 / 4 \le \alpha \le 1$. -/
theorem dimH_weylMaxDivergenceSetReal_le {α : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α) (hα2 : α ≤ 1) :
    dimH (weylMaxDivergenceSetReal α) ≤ ENNReal.ofReal (4 * (1 - α)) := by
  rw [← PaperLib.DiophantineApproximation.dimH_coe_unitAddCircle_image_eq,
    weylMaxDivergenceSet_eq_coe_image]
  exact dimH_weylMaxDivergenceSet_le hα1 hα2

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{O}_{\alpha}) = 4(1 - \alpha)$ on
`UnitAddCircle` for $3 / 4 \le \alpha \le 1$. -/
theorem dimH_weylMaxDivergenceSet {α : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α) (hα2 : α ≤ 1) :
    dimH (weylMaxDivergenceSet α) = ENNReal.ofReal (4 * (1 - α)) :=
  le_antisymm (dimH_weylMaxDivergenceSet_le hα1 hα2) (dimH_weylMaxDivergenceSet_ge hα1 hα2)

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{O}_{\alpha}^{\mathbb{R}}) =
4(1 - \alpha)$ on $[0, 1]$ for $3 / 4 \le \alpha \le 1$. -/
theorem dimH_weylMaxDivergenceSetReal {α : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α) (hα2 : α ≤ 1) :
    dimH (weylMaxDivergenceSetReal α) = ENNReal.ofReal (4 * (1 - α)) :=
  le_antisymm (dimH_weylMaxDivergenceSetReal_le hα1 hα2)
    (dimH_weylMaxDivergenceSetReal_ge hα1 hα2)

end Papers.arxiv_2011_09885
end
end
