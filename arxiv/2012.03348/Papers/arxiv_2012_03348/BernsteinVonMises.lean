module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_03348.PowerLawAE
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import CslibFrontier.Probability.Pinsker
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Bernstein–von Mises Regularity, Disproof of Fixed-Center Version, and Gaussian Witness

Formalizes the Bernstein–von Mises framework of Section 2.1 and Appendix A
(`main.tex:303–316, 900–953`) of `arXiv:2012.03348`:

- **Appendix A regularity conditions (`BvM`, `main.tex:900–933`)**: `BvMRegularity` encodes all nine
  Hipp–Michel regularity conditions on a parametric model `(𝒳, ν, Θ, f, prior, s)`, and
  `gaussianLocationModel_satisfies_BvMRegularity` proves that the canonical Gaussian location model
  `Xᵢ ~ N(θ, 1)` with `N(0, 1)` prior on `Θ = ℝ` (`s = 2`) satisfies all nine conditions.
- **Disproof of literal Theorem 2.1 (`thm:bvm`, `main.tex:307–316`)**: `bvm_fixed_center_false`
  proves that the literal statement centering the Gaussian approximation `Q_{n, α*}` at the
  deterministic true parameter `α*` (rather than the random MLE `α̂_n`) is false on the Gaussian
  location model: for every `c > 0`, `P[‖R_n - Q_{n, 0}‖₁ ≥ c / √n]` stays bounded below by
  `Φ(-2) > 0` for all sufficiently large `n` and does not vanish.
- **MLE-centered Bernstein–von Mises witness**: `gaussianLocation_bvm_mle_centered` proves the
  corrected Hipp–Michel bound around the MLE `S_n / n` unconditionally on the Gaussian location
  model via exact Gaussian KL divergence (`klDiv_gaussianReal_eq`) and Pinsker's inequality
  (`Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv`).
-/

public section

namespace Papers.arxiv_2012_03348

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset
open scoped NNReal ENNReal

/-! ### 1. Exact Bayesian Posterior and Appendix A Regularity Conditions (`main.tex:900–933`) -/

/-- Exact Bayesian posterior measure on `ℝ` for a prior density `prior : ℝ → ℝ` and likelihood
density `f : 𝒳 → ℝ → ℝ` given `n` observations `X : Fin n → 𝒳` (`main.tex:303–309`). -/
noncomputable def bayesPosterior {𝒳 : Type*} (prior : ℝ → ℝ) (f : 𝒳 → ℝ → ℝ)
    {n : ℕ} (X : Fin n → 𝒳) : Measure ℝ :=
  let unnorm : ℝ → ℝ := fun θ ↦ prior θ * ∏ i : Fin n, f (X i) θ
  let Z : ℝ := ∫ θ, unnorm θ
  volume.withDensity (fun θ ↦ ENNReal.ofReal (unnorm θ / Z))

/-- The nine regularity conditions of Appendix A (`BvM`, `main.tex:906–933`) for the
Bernstein–von Mises theorem on a parametric statistical model with sample space `𝒳`, dominating
measure `ν`, parameter domain `Θ ⊆ ℝ`, density `f(x, θ)`, prior density `prior(θ)`, and moment
order `s ≥ 2`. -/
structure BvMRegularity {𝒳 : Type*} [MeasurableSpace 𝒳] (ν : Measure 𝒳) (Θ : Set ℝ)
    (f : 𝒳 → ℝ → ℝ) (prior : ℝ → ℝ) (s : ℕ) : Prop where
  /-- Moment order `s ≥ 2` (`main.tex:906`). -/
  hs : 2 ≤ s
  /-- Density nonnegativity. -/
  hf_nonneg : ∀ x θ, 0 ≤ f x θ
  /-- For each `θ ∈ Θ`, `f(·, θ) dν` is a probability measure. -/
  hf_prob : ∀ θ ∈ Θ, IsProbabilityMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (f x θ)))
  /-- Condition 1 (`main.tex:908`): `f(x, ·)` is continuous on `Θ`. -/
  cond1_cont_f : ∀ x, ContinuousOn (f x) Θ
  /-- Condition 2 (`main.tex:909`): `l(x, ·) = log f(x, ·)` is continuous on `closure Θ`. -/
  cond2_cont_log : ∀ x, ContinuousOn (fun θ ↦ Real.log (f x θ)) (closure Θ)
  /-- Condition 3 (`main.tex:910–911`): locally uniform finite `s`-th moment of `l(X, τ)`. -/
  cond3_local_moment :
    ∀ θ ∈ Θ, ∃ U ∈ nhds θ, ∃ C : ℝ, ∀ σ ∈ U ∩ Θ, ∀ τ ∈ U ∩ Θ,
      Integrable (fun x ↦ (Real.log (f x τ)) ^ s)
        (ν.withDensity (fun x ↦ ENNReal.ofReal (f x σ))) ∧
      (∫ x, (Real.log (f x τ)) ^ s
        ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (f x σ)))) ≤ C
  /-- Condition 4 (`main.tex:912–913`): locally uniform finite `s`-th moment of local infima of
  `l(X, ·)` on `closure Θ`. -/
  cond4_local_inf_moment :
    ∀ θ ∈ Θ, ∀ τ ∈ closure Θ, ∃ U ∈ nhds θ, ∃ V ∈ nhds τ, ∃ C : ℝ, ∀ σ ∈ U ∩ Θ,
      Integrable (fun x ↦ |⨅ δ ∈ V ∩ closure Θ, Real.log (f x δ)| ^ s)
        (ν.withDensity (fun x ↦ ENNReal.ofReal (f x σ))) ∧
      (∫ x, |⨅ δ ∈ V ∩ closure Θ, Real.log (f x δ)| ^ s
        ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (f x σ)))) ≤ C
  /-- Condition 5 (`main.tex:915`): `l(x, ·)` is twice differentiable on `Θ`. -/
  cond5_twice_diff :
    ∀ x, ∀ θ ∈ Θ,
      DifferentiableAt ℝ (fun t ↦ Real.log (f x t)) θ ∧
      DifferentiableAt ℝ (deriv (fun t ↦ Real.log (f x t))) θ
  /-- Condition 6 (`main.tex:916–920`): strictly positive finite `s`-th moment of `l''(X, τ)`. -/
  cond6_fisher_moment :
    ∀ θ ∈ Θ, ∃ U ∈ nhds θ, ∀ τ ∈ U ∩ Θ,
      Integrable (fun x ↦ (deriv (deriv (fun t ↦ Real.log (f x t))) τ) ^ s)
        (ν.withDensity (fun x ↦ ENNReal.ofReal (f x τ))) ∧
      0 < ∫ x, (deriv (deriv (fun t ↦ Real.log (f x t))) τ) ^ s
        ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (f x τ)))
  /-- Condition 7 (`main.tex:921–925`): local Lipschitz continuity of `l''(x, ·)` with a bounded
  envelope `k_θ(x)`. -/
  cond7_lipschitz_deriv2 :
    ∀ θ ∈ Θ, ∃ U ∈ nhds θ, ∃ k : 𝒳 → ℝ, (∃ B : ℝ, ∀ x, |k x| ≤ B) ∧
      ∀ x, ∀ τ ∈ U ∩ Θ, ∀ σ ∈ U ∩ Θ,
        |deriv (deriv (fun t ↦ Real.log (f x t))) τ -
          deriv (deriv (fun t ↦ Real.log (f x t))) σ| ≤ |τ - σ| * k x
  /-- Condition 8 (`main.tex:926`): the prior density is strictly positive on `Θ` and `0` outside
  `Θ`. -/
  cond8_prior_support : (∀ θ ∈ Θ, 0 < prior θ) ∧ (∀ θ, θ ∉ Θ → prior θ = 0)
  /-- Condition 9 (`main.tex:927–931`): `log prior` is locally Lipschitz on `Θ`. -/
  cond9_prior_log_lipschitz :
    ∀ θ ∈ Θ, ∃ U ∈ nhds θ, ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ U ∩ Θ, ∀ τ ∈ U ∩ Θ,
      |Real.log (prior σ) - Real.log (prior τ)| ≤ |σ - τ| * c

/-! ### 2. Gaussian Location Model: Appendix A Verification & Exact Conjugate Posterior -/

/-- Likelihood density `f(x, θ) = gaussianPDFReal θ 1 x` for the 1D Gaussian location model
`X ~ N(θ, 1)`. -/
noncomputable def gaussianLocationDensity (x θ : ℝ) : ℝ :=
  gaussianPDFReal θ 1 x

private lemma log_gaussianLocationDensity (x θ : ℝ) :
    Real.log (gaussianLocationDensity x θ) =
      -Real.log (Real.sqrt (2 * Real.pi)) - (x - θ) ^ 2 / 2 := by
  simp only [gaussianLocationDensity, gaussianPDFReal_def, NNReal.coe_one, mul_one]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.log_mul (inv_ne_zero (ne_of_gt hsqrt_pos)) (ne_of_gt (Real.exp_pos _)),
    Real.log_inv, Real.log_exp]
  ring

private lemma gaussianLocation_withDensity_eq (θ : ℝ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianLocationDensity x θ)) =
      gaussianReal θ 1 := by
  rw [gaussianReal_of_var_ne_zero θ one_ne_zero]
  rfl

private lemma deriv_log_gaussianLocationDensity (x : ℝ) :
    deriv (fun t ↦ Real.log (gaussianLocationDensity x t)) = fun t ↦ x - t := by
  ext t
  have hfun : (fun u ↦ Real.log (gaussianLocationDensity x u)) =
      (fun u ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (x - u) ^ 2 / 2) := by
    ext u; exact log_gaussianLocationDensity x u
  rw [hfun]
  have h1 : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub x
  have h2 : HasDerivAt (fun u : ℝ ↦ (x - u) ^ 2 / 2) (-(x - t)) t := by
    have hdiv := (h1.pow 2).div_const 2
    convert hdiv using 1
    ring
  have h3 : HasDerivAt (fun u : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (x - u) ^ 2 / 2)
      (x - t) t := by
    convert h2.const_sub (-Real.log (Real.sqrt (2 * Real.pi))) using 1
    ring
  exact h3.deriv

private lemma deriv2_log_gaussianLocationDensity (x : ℝ) :
    deriv (deriv (fun t ↦ Real.log (gaussianLocationDensity x t))) = fun _ ↦ -1 := by
  rw [deriv_log_gaussianLocationDensity]
  ext t
  have h : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub x
  exact h.deriv

private lemma gaussianLocation_inf_log_Ioo (x τ : ℝ) :
    (⨅ δ ∈ Set.Ioo (τ - 1) (τ + 1), Real.log (gaussianLocationDensity x δ)) =
      -Real.log (Real.sqrt (2 * Real.pi)) - (|x - τ| + 1) ^ 2 / 2 := by
  set c₀ : ℝ := -Real.log (Real.sqrt (2 * Real.pi))
  set L : ℝ := c₀ - (|x - τ| + 1) ^ 2 / 2
  have hfun : ∀ δ : ℝ, Real.log (gaussianLocationDensity x δ) = c₀ - (x - δ) ^ 2 / 2 :=
    fun δ ↦ log_gaussianLocationDensity x δ
  have hlower : ∀ δ ∈ Set.Ioo (τ - 1) (τ + 1), L ≤ Real.log (gaussianLocationDensity x δ) := by
    intro δ hδ
    rw [hfun]
    have hdist : |x - δ| ≤ |x - τ| + 1 := by
      have h1 : |τ - δ| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2]
      calc |x - δ| = |(x - τ) + (τ - δ)| := by ring_nf
        _ ≤ |x - τ| + |τ - δ| := abs_add_le _ _
        _ ≤ |x - τ| + 1 := by linarith
    have hsq : (x - δ) ^ 2 ≤ (|x - τ| + 1) ^ 2 := by
      rw [← sq_abs (x - δ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    dsimp only [L]; linarith
  have hbdd : BddBelow (Set.range fun δ : ℝ ↦
      ⨅ (_ : δ ∈ Set.Ioo (τ - 1) (τ + 1)), Real.log (gaussianLocationDensity x δ)) := by
    refine ⟨min L 0, ?_⟩
    rintro _ ⟨δ, rfl⟩
    by_cases hδ : δ ∈ Set.Ioo (τ - 1) (τ + 1)
    · simp only [ciInf_pos hδ]; exact (min_le_left L 0).trans (hlower δ hδ)
    · simp only [ciInf_neg hδ, Real.sInf_empty]; exact min_le_right L 0
  have hle : L ≤ ⨅ δ ∈ Set.Ioo (τ - 1) (τ + 1), Real.log (gaussianLocationDensity x δ) := by
    refine le_ciInf fun δ ↦ ?_
    by_cases hδ : δ ∈ Set.Ioo (τ - 1) (τ + 1)
    · simp only [ciInf_pos hδ]; exact hlower δ hδ
    · simp only [ciInf_neg hδ, Real.sInf_empty]
      have h1 : 0 ≤ Real.log (Real.sqrt (2 * Real.pi)) := by
        apply Real.log_nonneg
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.two_le_pi]
      have h2 : 0 ≤ (|x - τ| + 1) ^ 2 / 2 := by positivity
      dsimp only [L, c₀]; linarith
  have hge : (⨅ δ ∈ Set.Ioo (τ - 1) (τ + 1), Real.log (gaussianLocationDensity x δ)) ≤ L := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η : ℝ := min (1 / 2) (ε / (2 * (|x - τ| + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_le : η ≤ ε / (2 * (|x - τ| + 1)) := min_le_right _ _
    have hη_mul : 2 * (|x - τ| + 1) * η ≤ ε := by
      have hpos : 0 < 2 * (|x - τ| + 1) := by positivity
      have := (le_div_iff₀ hpos).mp hη_le
      linarith
    have hex : ∃ δ ∈ Set.Ioo (τ - 1) (τ + 1),
        Real.log (gaussianLocationDensity x δ) ≤ L + ε := by
      by_cases hxt : τ ≤ x
      · refine ⟨τ - 1 + η, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hfun]
        have habs : |x - τ| = x - τ := abs_of_nonneg (by linarith)
        have hdiff : x - (τ - 1 + η) = (|x - τ| + 1) - η := by rw [habs]; ring
        rw [hdiff]
        dsimp only [L]
        nlinarith [sq_nonneg η]
      · refine ⟨τ + 1 - η, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hfun]
        have hneg : x - τ < 0 := by linarith
        have habs : |x - τ| = τ - x := by rw [abs_of_neg hneg]; ring
        have hdiff : x - (τ + 1 - η) = -((|x - τ| + 1) - η) := by rw [habs]; ring
        rw [hdiff, neg_sq]
        dsimp only [L]
        nlinarith [sq_nonneg η]
    rcases hex with ⟨δ, hδ, hδ_le⟩
    have hstep : (⨅ δ' ∈ Set.Ioo (τ - 1) (τ + 1), Real.log (gaussianLocationDensity x δ')) ≤
        Real.log (gaussianLocationDensity x δ) := by
      have h1 := ciInf_le hbdd δ
      rw [ciInf_pos hδ] at h1
      exact h1
    exact hstep.trans hδ_le
  exact le_antisymm hge hle

private lemma integrable_pow_four_sub_gaussianReal (σ : ℝ) :
    Integrable (fun x : ℝ ↦ (x - σ) ^ 4) (gaussianReal σ 1) := by
  have hmem : MemLp (fun x : ℝ ↦ x - σ) 4 (gaussianReal σ 1) :=
    (memLp_id_gaussianReal (μ := σ) (v := 1) 4).sub (memLp_const σ)
  have h4 : Integrable (fun x : ℝ ↦ ‖x - σ‖ ^ (4 : ℕ)) (gaussianReal σ 1) := by
    simpa using hmem.integrable_norm_pow (by norm_num)
  refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hpow : |x - σ| ^ 4 = (|x - σ| ^ 2) ^ 2 := by ring
  rw [Real.norm_eq_abs, hpow, sq_abs]
  ring

private lemma integral_pow_four_sub_gaussianReal_eq (σ : ℝ) :
    (∫ x : ℝ, (x - σ) ^ 4 ∂gaussianReal σ 1) = ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 := by
  have hmap : gaussianReal σ 1 = (gaussianReal 0 1).map (fun z : ℝ ↦ z + σ) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hmap, integral_map (by fun_prop) (by
    have hmeas : Measurable (fun x : ℝ ↦ (x - σ) ^ 4) := by fun_prop
    exact hmeas.aestronglyMeasurable)]
  congr 1; ext z; ring

/-- The 1D Gaussian location model `X ~ N(θ, 1)` with standard Gaussian prior `N(0, 1)` on
`Θ = ℝ` satisfies all nine regularity conditions of Appendix A (`main.tex:906–933`) with `s = 2`. -/
theorem gaussianLocationModel_satisfies_BvMRegularity :
    BvMRegularity (volume : Measure ℝ) Set.univ
      gaussianLocationDensity (gaussianPDFReal 0 1) 2 where
  hs := le_rfl
  hf_nonneg := fun x θ ↦ gaussianPDFReal_nonneg θ 1 x
  hf_prob := fun θ _ ↦ by
    rw [gaussianLocation_withDensity_eq]
    infer_instance
  cond1_cont_f := fun x ↦ by
    have hc : Continuous (fun θ : ℝ ↦ gaussianLocationDensity x θ) := by
      unfold gaussianLocationDensity
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
      fun_prop
    exact hc.continuousOn
  cond2_cont_log := fun x ↦ by
    have hc : Continuous (fun θ : ℝ ↦ Real.log (gaussianLocationDensity x θ)) := by
      have hfun : (fun θ : ℝ ↦ Real.log (gaussianLocationDensity x θ)) =
          (fun θ : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (x - θ) ^ 2 / 2) := by
        ext θ; exact log_gaussianLocationDensity x θ
      rw [hfun]
      fun_prop
    exact hc.continuousOn
  cond3_local_moment := fun θ _ ↦ by
    set c₀ : ℝ := -Real.log (Real.sqrt (2 * Real.pi))
    set M4 : ℝ := ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1
    refine ⟨Set.Ioo (θ - 1) (θ + 1), IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩,
      2 * c₀ ^ 2 + 4 * M4 + 64, ?_⟩
    intro σ hσ τ hτ
    rw [gaussianLocation_withDensity_eq]
    have hστ : |σ - τ| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hσ.1.1, hσ.1.2, hτ.1.1, hτ.1.2]
    have hpt : ∀ x : ℝ,
        (Real.log (gaussianLocationDensity x τ)) ^ 2 ≤
          2 * c₀ ^ 2 + 4 * (x - σ) ^ 4 + 64 := by
      intro x
      rw [log_gaussianLocationDensity]
      have h1 : (c₀ - (x - τ) ^ 2 / 2) ^ 2 ≤ 2 * c₀ ^ 2 + (x - τ) ^ 4 / 2 := by
        nlinarith [sq_nonneg (c₀ + (x - τ) ^ 2 / 2)]
      have h2 : (x - τ) ^ 2 ≤ 2 * (x - σ) ^ 2 + 2 * (σ - τ) ^ 2 := by
        have : x - τ = (x - σ) + (σ - τ) := by ring
        rw [this]
        nlinarith [sq_nonneg ((x - σ) - (σ - τ))]
      have hστ2 : (σ - τ) ^ 2 ≤ 4 := by
        rw [← sq_abs (σ - τ)]
        nlinarith [abs_nonneg (σ - τ)]
      have h3 : (x - τ) ^ 4 ≤ 8 * (x - σ) ^ 4 + 128 := by
        have hsq_le : (x - τ) ^ 2 ≤ 2 * (x - σ) ^ 2 + 8 := by linarith
        have h4 : ((x - τ) ^ 2) ^ 2 ≤ (2 * (x - σ) ^ 2 + 8) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq_le 2
        nlinarith [sq_nonneg (2 * (x - σ) ^ 2 - 8)]
      linarith
    have hi1 : Integrable (fun _ : ℝ ↦ 2 * c₀ ^ 2) (gaussianReal σ 1) := integrable_const _
    have hi2 : Integrable (fun x : ℝ ↦ 4 * (x - σ) ^ 4) (gaussianReal σ 1) :=
      (integrable_pow_four_sub_gaussianReal σ).const_mul 4
    have hi12 : Integrable (fun x : ℝ ↦ 2 * c₀ ^ 2 + 4 * (x - σ) ^ 4) (gaussianReal σ 1) :=
      hi1.add hi2
    have hi3 : Integrable (fun _ : ℝ ↦ (64 : ℝ)) (gaussianReal σ 1) := integrable_const _
    have hdom : Integrable (fun x : ℝ ↦ 2 * c₀ ^ 2 + 4 * (x - σ) ^ 4 + 64)
        (gaussianReal σ 1) := hi12.add hi3
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.log (gaussianLocationDensity x τ)) ^ 2)
        (gaussianReal σ 1) := by
      have hc : Continuous (fun x : ℝ ↦ (Real.log (gaussianLocationDensity x τ)) ^ 2) := by
        have hfun : (fun x : ℝ ↦ (Real.log (gaussianLocationDensity x τ)) ^ 2) =
            (fun x : ℝ ↦ (c₀ - (x - τ) ^ 2 / 2) ^ 2) := by
          ext x; rw [log_gaussianLocationDensity]
        rw [hfun]; fun_prop
      exact hc.aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ (Real.log (gaussianLocationDensity x τ)) ^ 2)
        (gaussianReal σ 1) := by
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x
    refine ⟨hint, ?_⟩
    have hle := integral_mono hint hdom hpt
    have hdom_eq : (∫ x : ℝ, (2 * c₀ ^ 2 + 4 * (x - σ) ^ 4 + 64) ∂gaussianReal σ 1) =
        2 * c₀ ^ 2 + 4 * M4 + 64 := by
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul 4, integral_pow_four_sub_gaussianReal_eq σ]
      simp [M4]
    linarith
  cond4_local_inf_moment := fun θ _ τ _ ↦ by
    set c₀ : ℝ := -Real.log (Real.sqrt (2 * Real.pi))
    set M4 : ℝ := ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1
    set D : ℝ := |θ - τ| + 2
    refine ⟨Set.Ioo (θ - 1) (θ + 1), IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩,
      Set.Ioo (τ - 1) (τ + 1), IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩,
      2 * c₀ ^ 2 + 4 * M4 + 4 * D ^ 4, ?_⟩
    intro σ hσ
    rw [gaussianLocation_withDensity_eq, closure_univ]
    have hinf_eq : ∀ x : ℝ,
        |⨅ δ ∈ Set.Ioo (τ - 1) (τ + 1) ∩ Set.univ, Real.log (gaussianLocationDensity x δ)| ^ 2 =
          (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2 := by
      intro x
      simp only [Set.inter_univ, sq_abs]
      rw [gaussianLocation_inf_log_Ioo]
    have hσD : |σ - τ| + 1 ≤ D := by
      have h1 : |σ - θ| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hσ.1.1, hσ.1.2]
      have h2 : |σ - τ| ≤ |σ - θ| + |θ - τ| := by
        calc |σ - τ| = |(σ - θ) + (θ - τ)| := by ring_nf
          _ ≤ |σ - θ| + |θ - τ| := abs_add_le _ _
      dsimp only [D]; linarith
    have hpt : ∀ x : ℝ,
        (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2 ≤ 2 * c₀ ^ 2 + 4 * (x - σ) ^ 4 + 4 * D ^ 4 := by
      intro x
      have hdist : |x - τ| + 1 ≤ |x - σ| + D := by
        have h1 : |x - τ| ≤ |x - σ| + |σ - τ| := by
          calc |x - τ| = |(x - σ) + (σ - τ)| := by ring_nf
            _ ≤ |x - σ| + |σ - τ| := abs_add_le _ _
        linarith
      have h1 : (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2 ≤ 2 * c₀ ^ 2 + (|x - τ| + 1) ^ 4 / 2 := by
        nlinarith [sq_nonneg (c₀ + (|x - τ| + 1) ^ 2 / 2)]
      have h2 : (|x - τ| + 1) ^ 4 ≤ (|x - σ| + D) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hdist 4
      have h3 : (|x - σ| + D) ^ 2 ≤ 2 * (x - σ) ^ 2 + 2 * D ^ 2 := by
        have hsq : |x - σ| ^ 2 = (x - σ) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|x - σ| - D), hsq]
      have h4 : (|x - σ| + D) ^ 4 ≤ 8 * (x - σ) ^ 4 + 8 * D ^ 4 := by
        have hsq : ((|x - σ| + D) ^ 2) ^ 2 ≤ (2 * (x - σ) ^ 2 + 2 * D ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h3 2
        nlinarith [sq_nonneg (2 * (x - σ) ^ 2 - 2 * D ^ 2)]
      linarith
    have hi1 : Integrable (fun _ : ℝ ↦ 2 * c₀ ^ 2) (gaussianReal σ 1) := integrable_const _
    have hi2 : Integrable (fun x : ℝ ↦ 4 * (x - σ) ^ 4) (gaussianReal σ 1) :=
      (integrable_pow_four_sub_gaussianReal σ).const_mul 4
    have hi12 : Integrable (fun x : ℝ ↦ 2 * c₀ ^ 2 + 4 * (x - σ) ^ 4) (gaussianReal σ 1) :=
      hi1.add hi2
    have hi3 : Integrable (fun _ : ℝ ↦ 4 * D ^ 4) (gaussianReal σ 1) := integrable_const _
    have hdom : Integrable (fun x : ℝ ↦ 2 * c₀ ^ 2 + 4 * (x - σ) ^ 4 + 4 * D ^ 4)
        (gaussianReal σ 1) := hi12.add hi3
    have hfun_eq : (fun x : ℝ ↦
        |⨅ δ ∈ Set.Ioo (τ - 1) (τ + 1) ∩ Set.univ, Real.log (gaussianLocationDensity x δ)| ^ 2) =
        fun x : ℝ ↦ (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2 := funext hinf_eq
    rw [hfun_eq]
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2)
        (gaussianReal σ 1) :=
      (show Continuous (fun x : ℝ ↦ (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2) by
        fun_prop).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ (c₀ - (|x - τ| + 1) ^ 2 / 2) ^ 2) (gaussianReal σ 1) := by
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x
    refine ⟨hint, ?_⟩
    have hle := integral_mono hint hdom hpt
    have hdom_eq : (∫ x : ℝ, (2 * c₀ ^ 2 + 4 * (x - σ) ^ 4 + 4 * D ^ 4) ∂gaussianReal σ 1) =
        2 * c₀ ^ 2 + 4 * M4 + 4 * D ^ 4 := by
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul 4, integral_pow_four_sub_gaussianReal_eq σ]
      simp [M4]
    linarith
  cond5_twice_diff := fun x θ _ ↦ by
    constructor
    · have hfun : (fun t ↦ Real.log (gaussianLocationDensity x t)) =
          (fun t ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (x - t) ^ 2 / 2) := by
        ext t; exact log_gaussianLocationDensity x t
      rw [hfun]
      exact (differentiableAt_const _).sub
        ((((differentiableAt_const x).sub differentiableAt_id).pow 2).div_const 2)
    · rw [deriv_log_gaussianLocationDensity]
      exact (differentiableAt_const x).sub differentiableAt_id
  cond6_fisher_moment := fun θ _ ↦ by
    refine ⟨Set.univ, Filter.univ_mem, fun τ _ ↦ ?_⟩
    rw [gaussianLocation_withDensity_eq]
    have hfun :
        (fun x : ℝ ↦ (deriv (deriv (fun t ↦ Real.log (gaussianLocationDensity x t))) τ) ^ 2) =
        fun _ ↦ (1 : ℝ) := by
      ext x; rw [deriv2_log_gaussianLocationDensity]; norm_num
    rw [hfun]
    exact ⟨integrable_const 1, by simp⟩
  cond7_lipschitz_deriv2 := fun θ _ ↦ by
    refine ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, ⟨0, fun _ ↦ by simp⟩, fun x τ _ σ _ ↦ ?_⟩
    rw [deriv2_log_gaussianLocationDensity]
    simp
  cond8_prior_support :=
    ⟨fun θ _ ↦ gaussianPDFReal_pos 0 1 θ one_ne_zero, fun θ h ↦ (h trivial).elim⟩
  cond9_prior_log_lipschitz := fun θ _ ↦ by
    refine ⟨Set.Ioo (θ - 1) (θ + 1), IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩,
      |θ| + 1, by positivity, fun σ hσ τ hτ ↦ ?_⟩
    have hlog : ∀ u : ℝ, Real.log (gaussianPDFReal 0 1 u) =
        -Real.log (Real.sqrt (2 * Real.pi)) - u ^ 2 / 2 := fun u ↦ by
      have := log_gaussianLocationDensity u 0
      simpa [gaussianLocationDensity] using this
    rw [hlog σ, hlog τ]
    have hdiff : (-Real.log (Real.sqrt (2 * Real.pi)) - σ ^ 2 / 2) -
        (-Real.log (Real.sqrt (2 * Real.pi)) - τ ^ 2 / 2) = -(σ - τ) * ((σ + τ) / 2) := by ring
    rw [hdiff, abs_mul, abs_neg]
    have hbound : |(σ + τ) / 2| ≤ |θ| + 1 := by
      have hσ1 : |σ - θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1.1, hσ.1.2]
      have hτ1 : |τ - θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hτ.1.1, hτ.1.2]
      calc |(σ + τ) / 2| = |θ + ((σ - θ) + (τ - θ)) / 2| := by congr 1; ring
        _ ≤ |θ| + |((σ - θ) + (τ - θ)) / 2| := abs_add_le _ _
        _ ≤ |θ| + (|σ - θ| + |τ - θ|) / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (σ - θ) (τ - θ)]
        _ ≤ |θ| + 1 := by linarith
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- Exact conjugate Bayes posterior for the 1D Gaussian location model `Xᵢ ~ N(θ, 1)` with prior
`N(0, 1)`: given any sample `X : Fin n → ℝ`, the posterior is `N(S_n / (n + 1), 1 / (n + 1))`. -/
theorem gaussianLocation_bayesPosterior_eq {n : ℕ} (X : Fin n → ℝ) :
    bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X =
      gaussianReal ((∑ i : Fin n, X i) / ((n : ℝ) + 1))
        ⟨1 / ((n : ℝ) + 1), by positivity⟩ := by
  set S : ℝ := ∑ i : Fin n, X i
  set N : ℝ := (n : ℝ) + 1
  set m : ℝ := S / N
  set v : ℝ≥0 := ⟨1 / N, by positivity⟩
  have hN_pos : 0 < N := by positivity
  have hv_coe : (v : ℝ) = 1 / N := rfl
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_coe]; positivity
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : (v : ℝ) = 0 := by simp [hv0]
    linarith
  set K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ (n + 1) *
      Real.sqrt (2 * Real.pi * (v : ℝ)) *
      Real.exp (-((∑ i : Fin n, X i ^ 2) - S ^ 2 / N) / 2)
  have h2piv_pos : 0 < 2 * Real.pi * (v : ℝ) := mul_pos (by positivity) hv_pos
  have hK_pos : 0 < K := by
    have h1 : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ (n + 1) := by positivity
    have h2 : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr h2piv_pos
    have h3 : 0 < Real.exp (-((∑ i : Fin n, X i ^ 2) - S ^ 2 / N) / 2) := Real.exp_pos _
    exact mul_pos (mul_pos h1 h2) h3
  have hunnorm : ∀ θ : ℝ,
      gaussianPDFReal 0 1 θ * (∏ i : Fin n, gaussianLocationDensity (X i) θ) =
        K * gaussianPDFReal m v θ := by
    intro θ
    simp only [gaussianLocationDensity, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hsq_id :
        -(θ ^ 2) / 2 + ∑ i : Fin n, -(X i - θ) ^ 2 / 2 =
          -((∑ i : Fin n, X i ^ 2) - S ^ 2 / N) / 2 + -(θ - m) ^ 2 / (2 * (v : ℝ)) := by
      have hsum_expand : ∑ i : Fin n, (X i - θ) ^ 2 =
          (∑ i : Fin n, X i ^ 2) - 2 * θ * S + (n : ℝ) * θ ^ 2 := by
        have h1 : ∀ i : Fin n, (X i - θ) ^ 2 = X i ^ 2 - 2 * θ * X i + θ ^ 2 := fun i ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [S]
      have hsum_div : ∑ i : Fin n, -(X i - θ) ^ 2 / 2 = -(∑ i : Fin n, (X i - θ) ^ 2) / 2 := by
        rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
      rw [hsum_div, hsum_expand, hv_coe]
      have hN_ne : N ≠ 0 := ne_of_gt hN_pos
      dsimp only [m, N]
      field_simp
      ring
    have hsqrt_cancel :
        Real.sqrt (2 * Real.pi * (v : ℝ)) * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr h2piv_pos))
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2) / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (∑ i : Fin n, -(X i - θ) ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ ^ (n + 1) *
            Real.exp (-(θ ^ 2) / 2 + ∑ i : Fin n, -(X i - θ) ^ 2 / 2) := by
          rw [pow_succ, Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ (n + 1) *
            (Real.exp (-((∑ i : Fin n, X i ^ 2) - S ^ 2 / N) / 2) *
              Real.exp (-(θ - m) ^ 2 / (2 * (v : ℝ)))) := by
          rw [hsq_id, Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ (n + 1) *
            (Real.sqrt (2 * Real.pi * (v : ℝ)) * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
            Real.exp (-((∑ i : Fin n, X i ^ 2) - S ^ 2 / N) / 2) *
            Real.exp (-(θ - m) ^ 2 / (2 * (v : ℝ))) := by
          rw [hsqrt_cancel]; ring
      _ = K * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(θ - m) ^ 2 / (2 * (v : ℝ)))) := by
          dsimp only [K]; ring
  have hZ :
      (∫ θ : ℝ, gaussianPDFReal 0 1 θ * ∏ i : Fin n, gaussianLocationDensity (X i) θ) = K := by
    simp_rw [hunnorm]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one m hv_ne, mul_one]
  unfold bayesPosterior
  simp only [hZ]
  rw [gaussianReal_of_var_ne_zero m hv_ne]
  congr 1
  ext θ
  rw [hunnorm θ, mul_div_cancel_left₀ _ (ne_of_gt hK_pos)]
  rfl

/-! ### 3. Disproof of Literal Theorem 2.1 (`thm:bvm`, `main.tex:307–316`) -/

private lemma convolutionPower_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (gaussianReal m v).convolutionPower n = gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]
    simp [gaussianReal_zero_var]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
    congr 1
    · push_cast; ring
    · push_cast; ring

/-- The sum `∑ i : Fin n, X i` of `n` i.i.d. `N(m, v)` coordinates has law `N(n m, n v)`. -/
theorem hasLaw_sum_pi_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    HasLaw (fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i)
      (gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v))
      (Measure.pi fun _ : Fin n ↦ gaussianReal m v) := by
  simpa [convolutionPower_gaussianReal] using
    Measure.hasLaw_sum_pi_convolutionPower (gaussianReal m v) n

/-- For the Gaussian location model at `α* = 0` (`I_f(0) = 1`), on the event
`{X | 2 √n ≤ ∑ i, X i}` of constant probability `Φ(-2) > 0`, the exact posterior
`R_n(X) = N(S_n / (n + 1), 1 / (n + 1))` stays bounded away in total variation from the fixed-center
Gaussian `Q_{n, 0} = N(0, 1 / n)` by at least `1 / 2 - Φ(-√2) > 0`. -/
theorem gaussianLocation_fixedCenter_tvDist_lower {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → ℝ} (hX : 2 * Real.sqrt (n : ℝ) ≤ ∑ i : Fin n, X i) :
    1 / 2 - cdf (gaussianReal 0 1) (-Real.sqrt 2) ≤
      tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
        (gaussianReal 0 ⟨1 / (n : ℝ), by positivity⟩) := by
  rw [gaussianLocation_bayesPosterior_eq X]
  set S : ℝ := ∑ i : Fin n, X i
  set v₁ : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  set v₂ : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv₁_coe : (v₁ : ℝ) = 1 / ((n : ℝ) + 1) := rfl
  have hv₂_coe : (v₂ : ℝ) = 1 / (n : ℝ) := rfl
  have hv₁ : v₁ ≠ 0 := by
    intro h; have h0 : (v₁ : ℝ) = 0 := by simp [h]
    rw [hv₁_coe] at h0
    exact (div_pos one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne' h0
  have hv₂ : v₂ ≠ 0 := by
    intro h; have h0 : (v₂ : ℝ) = 0 := by simp [h]
    rw [hv₂_coe] at h0
    exact (div_pos one_pos hn_pos).ne' h0
  have htv := MeasureTheory.abs_measureReal_sub_le_tvDist
    (μ := gaussianReal (S / ((n : ℝ) + 1)) v₁) (ν := gaussianReal 0 v₂)
    (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  have hQ : (gaussianReal 0 v₂).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 hv₂]
  have hR : (gaussianReal (S / ((n : ℝ) + 1)) v₁).real (Set.Iic (0 : ℝ)) =
      cdf (gaussianReal 0 1) (-S / Real.sqrt ((n : ℝ) + 1)) := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv₁]
    congr 1
    have hv₁_sqrt : Real.sqrt (v₁ : ℝ) = 1 / Real.sqrt ((n : ℝ) + 1) := by
      rw [hv₁_coe, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hv₁_sqrt]
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    field_simp
    rw [hsq_sq]
    ring
  have harg : -S / Real.sqrt ((n : ℝ) + 1) ≤ -Real.sqrt 2 := by
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsq_pos]
    have h2 : Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt (2 * ((n : ℝ) + 1)) ≤ Real.sqrt (4 * (n : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        linarith
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h4 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      linarith
    linarith
  have hcdf_le : cdf (gaussianReal 0 1) (-S / Real.sqrt ((n : ℝ) + 1)) ≤
      cdf (gaussianReal 0 1) (-Real.sqrt 2) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone harg
  rw [hR, hQ] at htv
  have hsub : 1 / 2 - cdf (gaussianReal 0 1) (-Real.sqrt 2) ≤
      |(cdf (gaussianReal 0 1) (-S / Real.sqrt ((n : ℝ) + 1))) - 1 / 2| := by
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  exact hsub.trans htv

/-- **Disproof of literal Theorem 2.1 (`thm:bvm`, `main.tex:307–316`)**:
For the 1D Gaussian location model `Xᵢ ~ i.i.d. N(0, 1)` with prior `N(0, 1)` — which satisfies all
nine regularity conditions of Appendix A (`gaussianLocationModel_satisfies_BvMRegularity`) and has
Fisher information `I_f(0) = 1` — there is NO constant `c > 0` for which the probability that
`tvDist (R_n X) (gaussianReal 0 (1 / n)) ≥ c / √n` vanishes as `n → ∞` (in particular, it is not
`o(1 / √n)`). The true Bernstein–von Mises theorem centers the Gaussian approximation at the random
MLE `S_n / n`, not at the deterministic true parameter `α* = 0`. -/
theorem bvm_fixed_center_false :
    ¬ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          {X : Fin n → ℝ | c / Real.sqrt (n : ℝ) ≤
            tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
              (gaussianReal 0 ⟨1 / (n : ℝ), by positivity⟩)})
        atTop (nhds 0) := by
  rintro ⟨c, hc, htend⟩
  set δ₀ : ℝ := 1 / 2 - cdf (gaussianReal 0 1) (-Real.sqrt 2)
  have hδ₀_pos : 0 < δ₀ := by
    have hlt : cdf (gaussianReal 0 1) (-Real.sqrt 2) < cdf (gaussianReal 0 1) 0 :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)))
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
    dsimp only [δ₀]; linarith
  set p₀ : ℝ := cdf (gaussianReal 0 1) (-2)
  have hp₀_pos : 0 < p₀ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-2)
  have hev : ∀ᶠ n : ℕ in atTop,
      p₀ ≤ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {X : Fin n → ℝ | c / Real.sqrt (n : ℝ) ≤
          tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
            (gaussianReal 0 ⟨1 / (n : ℝ), by positivity⟩)} := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil ((c / δ₀) ^ 2) + 1))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_big : (c / δ₀) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((c / δ₀) ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (c / δ₀) ^ 2 ≤ (Nat.ceil ((c / δ₀) ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((c / δ₀) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hc_le : c / Real.sqrt (n : ℝ) ≤ δ₀ := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [div_le_iff₀ hsq_pos]
      have hdiv : c / δ₀ ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
        exact le_of_lt hn_big
      linarith [(div_le_iff₀ hδ₀_pos).mp hdiv]
    set E : Set (Fin n → ℝ) := {X : Fin n → ℝ | 2 * Real.sqrt (n : ℝ) ≤ ∑ i : Fin n, X i}
    have hsub : E ⊆ {X : Fin n → ℝ | c / Real.sqrt (n : ℝ) ≤
        tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
          (gaussianReal 0 ⟨1 / (n : ℝ), by positivity⟩)} := by
      intro X hX
      exact hc_le.trans (gaussianLocation_fixedCenter_tvDist_lower hn1 hX)
    have hE_prob : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real E = p₀ := by
      have hlaw := hasLaw_sum_pi_gaussianReal 0 1 n
      have hmeas : Measurable (fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      have hpre : E = (fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) ⁻¹'
          Set.Ici (2 * Real.sqrt (n : ℝ)) := rfl
      rw [hpre]
      have h1 := hlaw.map_eq
      simp only [mul_zero, mul_one] at h1
      have hmap_eq : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          ((fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) ⁻¹' Set.Ici (2 * Real.sqrt (n : ℝ))) =
          (gaussianReal 0 (n : ℝ≥0)).real (Set.Ici (2 * Real.sqrt (n : ℝ))) := by
        rw [← h1, Measure.real_def, Measure.real_def, Measure.map_apply hmeas measurableSet_Ici]
      rw [hmap_eq]
      have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 hn_ne]
      dsimp only [p₀]
      congr 1
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      simp only [NNReal.coe_natCast]
      field_simp
      ring
    have hmono : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real E ≤
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          {X : Fin n → ℝ | c / Real.sqrt (n : ℝ) ≤
            tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
              (gaussianReal 0 ⟨1 / (n : ℝ), by positivity⟩)} :=
      measureReal_mono hsub
    linarith
  have hle0 : p₀ ≤ 0 := ge_of_tendsto htend hev
  linarith

/-! ### 4. Gaussian KL Divergence, Tails, and Unconditional MLE-Centered BvM Witness -/

/-- Exact KL divergence between two non-degenerate 1D Gaussian measures:
`klDiv (N(m₁, v₁)) (N(m₂, v₂)) = ENNReal.ofReal ((v₁/v₂ - 1 - log(v₁/v₂) + (m₁ - m₂)²/v₂) / 2)`. -/
theorem klDiv_gaussianReal_eq (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal
        (((v₁ : ℝ) / (v₂ : ℝ) - 1 - Real.log ((v₁ : ℝ) / (v₂ : ℝ)) +
          (m₁ - m₂) ^ 2 / (v₂ : ℝ)) / 2) := by
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  set g : ℝ → ℝ := fun x ↦
    Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2 - (x - m₁) ^ 2 / (2 * (v₁ : ℝ)) +
      (x - m₂) ^ 2 / (2 * (v₂ : ℝ))
  have hdensity : gaussianReal m₁ v₁ =
      (gaussianReal m₂ v₂).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))) := by
    rw [gaussianReal_of_var_ne_zero m₁ hv₁, gaussianReal_of_var_ne_zero m₂ hv₂,
      ← withDensity_mul volume (measurable_gaussianPDF m₂ v₂) (by fun_prop)]
    congr 1
    ext x
    simp only [gaussianPDF, Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₂ v₂ x)]
    congr 1
    simp only [gaussianPDFReal_def]
    have hsqrt_rat : (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ *
        Real.exp (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2) =
        (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ := by
      have h1 : Real.exp (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2) =
          Real.sqrt ((v₂ : ℝ) / (v₁ : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hv₂_pos hv₁_pos)]
        congr 1; ring
      rw [h1, Real.sqrt_div (le_of_lt hv₂_pos),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hsq1 : Real.sqrt (v₁ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv₁_pos)
      have hsq2 : Real.sqrt (v₂ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv₂_pos)
      have hsqp : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp
    calc (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ)))
        = (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ *
            Real.exp (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2) *
            Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) := by rw [hsqrt_rat]
      _ = (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ *
            Real.exp (-(x - m₂) ^ 2 / (2 * (v₂ : ℝ))) *
            Real.exp (g x) := by
          rw [mul_assoc _ (Real.exp _), ← Real.exp_add, mul_assoc _ (Real.exp _), ← Real.exp_add]
          congr 2; dsimp only [g]; ring
  have hac : gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ := by
    rw [hdensity]
    exact withDensity_absolutelyContinuous _ _
  have hllr_ae_nu : llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₂ v₂] g := by
    rw [hdensity]
    exact TauCeti.llr_withDensity_exp (by fun_prop)
  have hllr_ae_mu : llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₁ v₁] g :=
    hac.ae_eq hllr_ae_nu
  have hint_sq1 : Integrable (fun x : ℝ ↦ (x - m₁) ^ 2) (gaussianReal m₁ v₁) := by
    have hmem : MemLp (fun x : ℝ ↦ x - m₁) 2 (gaussianReal m₁ v₁) :=
      (memLp_id_gaussianReal (μ := m₁) (v := v₁) 2).sub (memLp_const m₁)
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hint_sq2 : Integrable (fun x : ℝ ↦ (x - m₂) ^ 2) (gaussianReal m₁ v₁) := by
    have hmem : MemLp (fun x : ℝ ↦ x - m₂) 2 (gaussianReal m₁ v₁) :=
      (memLp_id_gaussianReal (μ := m₁) (v := v₁) 2).sub (memLp_const m₂)
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hint_g : Integrable g (gaussianReal m₁ v₁) :=
    ((integrable_const _).sub (hint_sq1.div_const _)).add (hint_sq2.div_const _)
  have hint_llr : Integrable (llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)) (gaussianReal m₁ v₁) :=
    hint_g.congr hllr_ae_mu.symm
  rw [klDiv_of_ac_of_integrable hac hint_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr_ae_mu]
  have hvar1 : ∫ x : ℝ, (x - m₁) ^ 2 ∂gaussianReal m₁ v₁ = (v₁ : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := m₁) (v := v₁)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    exact h
  have hvar2 : ∫ x : ℝ, (x - m₂) ^ 2 ∂gaussianReal m₁ v₁ = (v₁ : ℝ) + (m₁ - m₂) ^ 2 := by
    have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal m₁ v₁) :=
      (memLp_id_gaussianReal (μ := m₁) (v := v₁) 1).integrable le_rfl
    have hlin : Integrable (fun x : ℝ ↦ x - m₁) (gaussianReal m₁ v₁) :=
      hid.sub (integrable_const m₁)
    have hzero : ∫ x : ℝ, (x - m₁) ∂gaussianReal m₁ v₁ = 0 := by
      rw [integral_sub hid (integrable_const m₁), integral_id_gaussianReal]
      simp
    have hi12 : Integrable (fun x : ℝ ↦ (x - m₁) ^ 2 + 2 * (m₁ - m₂) * (x - m₁))
        (gaussianReal m₁ v₁) := hint_sq1.add (hlin.const_mul _)
    have hexpand : (fun x : ℝ ↦ (x - m₂) ^ 2) =
        fun x : ℝ ↦ (x - m₁) ^ 2 + 2 * (m₁ - m₂) * (x - m₁) + (m₁ - m₂) ^ 2 := by
      ext x; ring
    rw [hexpand, integral_add hi12 (integrable_const _),
      integral_add hint_sq1 (hlin.const_mul _), hvar1, integral_const_mul, hzero]
    simp
  have hint_g_val : ∫ x : ℝ, g x ∂gaussianReal m₁ v₁ =
      ((v₁ : ℝ) / (v₂ : ℝ) - 1 - Real.log ((v₁ : ℝ) / (v₂ : ℝ)) +
        (m₁ - m₂) ^ 2 / (v₂ : ℝ)) / 2 := by
    dsimp only [g]
    have hsub_int : Integrable
        (fun x : ℝ ↦ Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2 - (x - m₁) ^ 2 / (2 * (v₁ : ℝ)))
        (gaussianReal m₁ v₁) := (integrable_const _).sub (hint_sq1.div_const _)
    rw [integral_add hsub_int (hint_sq2.div_const _),
      integral_sub (integrable_const _) (hint_sq1.div_const _),
      integral_div, integral_div, integral_div, hvar1, hvar2]
    simp only [integral_const, probReal_univ, one_smul]
    have hlog_inv : Real.log ((v₂ : ℝ) / (v₁ : ℝ)) = -Real.log ((v₁ : ℝ) / (v₂ : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv]
    field_simp
    ring
  rw [hint_g_val]

/-- Total-variation (`L¹`) upper bound between two 1D Gaussians from Pinsker's inequality
(`Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv`). -/
theorem tvDist_gaussianReal_sq_le (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    tvDist (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ 2 ≤
      (v₁ : ℝ) / (v₂ : ℝ) - 1 - Real.log ((v₁ : ℝ) / (v₂ : ℝ)) +
        (m₁ - m₂) ^ 2 / (v₂ : ℝ) := by
  have hpinsker := Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv
    (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
  rw [klDiv_gaussianReal_eq m₁ m₂ hv₁ hv₂] at hpinsker
  have hle := ENNReal.ofReal_le_ofReal_iff (by
    have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
    have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
    have hlog : Real.log ((v₁ : ℝ) / (v₂ : ℝ)) ≤ (v₁ : ℝ) / (v₂ : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hv₁_pos hv₂_pos)
    have hsq : 0 ≤ (m₁ - m₂) ^ 2 / (v₂ : ℝ) := by positivity
    linarith) |>.mp hpinsker
  linarith

/-- One-sided Chernoff/Gaussian tail bound: for `v > 0` and `t ≥ 0`,
`(gaussianReal m v).real {x | m + t ≤ x} ≤ exp (-t² / (2v))`. -/
theorem gaussianReal_upper_tail_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal m v).real {x : ℝ | m + t ≤ x} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set lam : ℝ := t / (v : ℝ)
  have hlam : 0 ≤ lam := div_nonneg ht (le_of_lt hv_pos)
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := gaussianReal m v) (X := id) (m + t) hlam
    (integrable_exp_mul_gaussianReal lam)
  have hmgf : mgf id (gaussianReal m v) lam = Real.exp (m * lam + (v : ℝ) * lam ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
  refine hmarkov.trans_eq ?_
  rw [hmgf, ← Real.exp_add]
  congr 1
  dsimp only [lam]
  field_simp
  ring

/-- Lower-tail bound for `N(m, v)`: for `v > 0` and `t ≥ 0`,
`(gaussianReal m v).real {x | x ≤ m - t} ≤ exp (-t² / (2v))`. -/
theorem gaussianReal_lower_tail_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal m v).real {x : ℝ | x ≤ m - t} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hneg : (gaussianReal m v).map (fun x : ℝ ↦ -x) = gaussianReal (-m) v := by
    simpa using gaussianReal_map_neg (μ := m) (v := v)
  have hpre : {x : ℝ | x ≤ m - t} = (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (-m + t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hpre, Measure.real_def, ← Measure.map_apply measurable_neg measurableSet_Ici,
    hneg, ← Measure.real_def]
  exact gaussianReal_upper_tail_le (-m) hv ht

/-- Two-sided Gaussian tail bound: for `v > 0` and `t ≥ 0`,
`(gaussianReal m v).real {x | t ≤ |x - m|} ≤ 2 * exp (-t² / (2v))`. -/
theorem gaussianReal_two_sided_tail_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal m v).real {x : ℝ | t ≤ |x - m|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {x : ℝ | t ≤ |x - m|} ⊆ {x : ℝ | m + t ≤ x} ∪ {x : ℝ | x ≤ m - t} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h | h
    · left; linarith
    · right; linarith
  have h1 : (gaussianReal m v).real {x : ℝ | t ≤ |x - m|} ≤
      (gaussianReal m v).real ({x : ℝ | m + t ≤ x} ∪ {x : ℝ | x ≤ m - t}) :=
    measureReal_mono hsub
  have h2 := measureReal_union_le (μ := gaussianReal m v)
    {x : ℝ | m + t ≤ x} {x : ℝ | x ≤ m - t}
  have hu := gaussianReal_upper_tail_le m hv ht
  have hl := gaussianReal_lower_tail_le m hv ht
  linarith

/-- Standard Gaussian CDF lower-tail bound `cdf (gaussianReal 0 1) (-z) ≤ exp (-z² / 2)` for
`z ≥ 0`. -/
theorem cdf_gaussianReal_neg_le_exp {z : ℝ} (hz : 0 ≤ z) :
    cdf (gaussianReal 0 1) (-z) ≤ Real.exp (-z ^ 2 / 2) := by
  rw [cdf_eq_real]
  have h := gaussianReal_lower_tail_le 0 one_ne_zero hz
  simpa [Set.Iic, zero_sub] using h

/-- **Unconditional MLE-centered Bernstein–von Mises bound for the Gaussian location model**:
For every true parameter `θ* : ℝ`, let `θ̂_n(X) = (∑ i, X i) / n` be the exact MLE and `R_n(X)` be
the exact Bayes posterior under prior `N(0, 1)`. Then for every `n ≥ 1`, with `c = |θ*| + 2`:
`P_n[tvDist(R_n(X), N(θ̂_n(X), 1/n)) > c / √n] ≤ 2 exp(-n / 2)`,
which is exponentially small (and in particular `o(1 / √n)` as `n → ∞`). -/
theorem gaussianLocation_bvm_mle_centered (θstar : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal θstar 1).real
        {X : Fin n → ℝ | (|θstar| + 2) / Real.sqrt (n : ℝ) <
          tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
            (gaussianReal ((∑ i : Fin n, X i) / (n : ℝ)) ⟨1 / (n : ℝ), by positivity⟩)} ≤
      2 * Real.exp (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set v₁ : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  set v₂ : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩
  have hv₁_coe : (v₁ : ℝ) = 1 / ((n : ℝ) + 1) := rfl
  have hv₂_coe : (v₂ : ℝ) = 1 / (n : ℝ) := rfl
  have hv₁ : v₁ ≠ 0 := by
    intro h; have h0 : (v₁ : ℝ) = 0 := by simp [h]
    rw [hv₁_coe] at h0; exact (div_pos one_pos hN_pos).ne' h0
  have hv₂ : v₂ ≠ 0 := by
    intro h; have h0 : (v₂ : ℝ) = 0 := by simp [h]
    rw [hv₂_coe] at h0; exact (div_pos one_pos hn_pos).ne' h0
  have hsub : {X : Fin n → ℝ | (|θstar| + 2) / Real.sqrt (n : ℝ) <
      tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
        (gaussianReal ((∑ i : Fin n, X i) / (n : ℝ)) v₂)} ⊆
      {X : Fin n → ℝ | (n : ℝ) ≤ |(∑ i : Fin n, X i) - (n : ℝ) * θstar|} := by
    intro X hX
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_le] at hnot hX
    have hmean_le : |(∑ i : Fin n, X i) / (n : ℝ)| ≤ |θstar| + 1 := by
      have h1 : |(∑ i : Fin n, X i) / (n : ℝ) - θstar| ≤ 1 := by
        rw [show (∑ i : Fin n, X i) / (n : ℝ) - θstar =
            ((∑ i : Fin n, X i) - (n : ℝ) * θstar) / (n : ℝ) by field_simp,
          abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
        exact le_of_lt hnot
      calc |(∑ i : Fin n, X i) / (n : ℝ)|
          = |((∑ i : Fin n, X i) / (n : ℝ) - θstar) + θstar| := by ring_nf
        _ ≤ |(∑ i : Fin n, X i) / (n : ℝ) - θstar| + |θstar| := abs_add_le _ _
        _ ≤ |θstar| + 1 := by linarith
    rw [gaussianLocation_bayesPosterior_eq X] at hX
    have htv_sq := tvDist_gaussianReal_sq_le
      ((∑ i : Fin n, X i) / ((n : ℝ) + 1)) ((∑ i : Fin n, X i) / (n : ℝ)) hv₁ hv₂
    have hrat : (v₁ : ℝ) / (v₂ : ℝ) = (n : ℝ) / ((n : ℝ) + 1) := by
      rw [hv₁_coe, hv₂_coe]; field_simp
    have hlog_part : (v₁ : ℝ) / (v₂ : ℝ) - 1 - Real.log ((v₁ : ℝ) / (v₂ : ℝ)) ≤ 1 / (n : ℝ) := by
      rw [hrat]
      have hlog_inv : -Real.log ((n : ℝ) / ((n : ℝ) + 1)) = Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hlog_le : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ ((n : ℝ) + 1) / (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hN_pos hn_pos)
      have hdiff : (n : ℝ) / ((n : ℝ) + 1) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hN_pos]; linarith
      have hrhs : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
      linarith
    have hmean_part :
        ((∑ i : Fin n, X i) / ((n : ℝ) + 1) - (∑ i : Fin n, X i) / (n : ℝ)) ^ 2 / (v₂ : ℝ) ≤
          (|θstar| + 1) ^ 2 / (n : ℝ) := by
      have heq :
          ((∑ i : Fin n, X i) / ((n : ℝ) + 1) - (∑ i : Fin n, X i) / (n : ℝ)) ^ 2 / (v₂ : ℝ) =
            ((∑ i : Fin n, X i) / (n : ℝ)) ^ 2 * ((n : ℝ) / ((n : ℝ) + 1) ^ 2) := by
        rw [hv₂_coe]
        field_simp
        ring
      rw [heq]
      have hsq_le : ((∑ i : Fin n, X i) / (n : ℝ)) ^ 2 ≤ (|θstar| + 1) ^ 2 := by
        rw [← sq_abs ((∑ i : Fin n, X i) / (n : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hmean_le 2
      have hfrac_le : (n : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hn_pos]
        nlinarith
      calc ((∑ i : Fin n, X i) / (n : ℝ)) ^ 2 * ((n : ℝ) / ((n : ℝ) + 1) ^ 2)
          ≤ (|θstar| + 1) ^ 2 * (1 / (n : ℝ)) :=
            mul_le_mul hsq_le hfrac_le (by positivity) (sq_nonneg _)
        _ = (|θstar| + 1) ^ 2 / (n : ℝ) := by ring
    have htv_sq_le : tvDist (gaussianReal ((∑ i : Fin n, X i) / ((n : ℝ) + 1)) v₁)
        (gaussianReal ((∑ i : Fin n, X i) / (n : ℝ)) v₂) ^ 2 ≤
        ((|θstar| + 2) / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      have hsum_le : 1 / (n : ℝ) + (|θstar| + 1) ^ 2 / (n : ℝ) ≤ (|θstar| + 2) ^ 2 / (n : ℝ) := by
        rw [← add_div, div_le_div_iff_of_pos_right hn_pos]
        nlinarith [abs_nonneg θstar]
      linarith
    have htv_le : tvDist (gaussianReal ((∑ i : Fin n, X i) / ((n : ℝ) + 1)) v₁)
        (gaussianReal ((∑ i : Fin n, X i) / (n : ℝ)) v₂) ≤
        (|θstar| + 2) / Real.sqrt (n : ℝ) := by
      have hnn1 : 0 ≤ tvDist (gaussianReal ((∑ i : Fin n, X i) / ((n : ℝ) + 1)) v₁)
          (gaussianReal ((∑ i : Fin n, X i) / (n : ℝ)) v₂) := tvDist_nonneg
      have hnn2 : 0 ≤ (|θstar| + 2) / Real.sqrt (n : ℝ) := by positivity
      nlinarith
    linarith
  have hmono : (Measure.pi fun _ : Fin n ↦ gaussianReal θstar 1).real
      {X : Fin n → ℝ | (|θstar| + 2) / Real.sqrt (n : ℝ) <
        tvDist (bayesPosterior (gaussianPDFReal 0 1) gaussianLocationDensity X)
          (gaussianReal ((∑ i : Fin n, X i) / (n : ℝ)) v₂)} ≤
      (Measure.pi fun _ : Fin n ↦ gaussianReal θstar 1).real
        {X : Fin n → ℝ | (n : ℝ) ≤ |(∑ i : Fin n, X i) - (n : ℝ) * θstar|} :=
    measureReal_mono hsub
  have hlaw := hasLaw_sum_pi_gaussianReal θstar 1 n
  have hmeas : Measurable (fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have htail_eq : (Measure.pi fun _ : Fin n ↦ gaussianReal θstar 1).real
      {X : Fin n → ℝ | (n : ℝ) ≤ |(∑ i : Fin n, X i) - (n : ℝ) * θstar|} =
      (gaussianReal ((n : ℝ) * θstar) (n : ℝ≥0)).real
        {s : ℝ | (n : ℝ) ≤ |s - (n : ℝ) * θstar|} := by
    have hmeas_set : MeasurableSet {s : ℝ | (n : ℝ) ≤ |s - (n : ℝ) * θstar|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hpre : {X : Fin n → ℝ | (n : ℝ) ≤ |(∑ i : Fin n, X i) - (n : ℝ) * θstar|} =
        (fun X : Fin n → ℝ ↦ ∑ i : Fin n, X i) ⁻¹' {s : ℝ | (n : ℝ) ≤ |s - (n : ℝ) * θstar|} :=
      rfl
    rw [hpre]
    have h1 := hlaw.map_eq
    simp only [mul_one] at h1
    rw [← h1, Measure.real_def, Measure.real_def, Measure.map_apply hmeas hmeas_set]
  rw [htail_eq] at hmono
  have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htail := gaussianReal_two_sided_tail_le ((n : ℝ) * θstar) hn_ne (le_of_lt hn_pos)
  have hexp_eq : -(n : ℝ) ^ 2 / (2 * ((n : ℝ≥0) : ℝ)) = -(n : ℝ) / 2 := by
    simp only [NNReal.coe_natCast]
    field_simp
  rw [hexp_eq] at htail
  exact hmono.trans htail

end Papers.arxiv_2012_03348
