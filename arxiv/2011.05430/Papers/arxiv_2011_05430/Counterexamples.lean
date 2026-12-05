module

/- Source paper attribution (adapted work):
   Adapted from: Alberto Bressan and Wen Shen,
   "Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow",
   arXiv:2011.05430 (v1), https://arxiv.org/abs/2011.05430.
   Copyright (c) 2020 Alberto Bressan and Wen Shen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.BoundedVariation
public import Papers.arxiv_2011_05430.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Stationary Queue Witness and Inflection-Flux Single-Entropy Counterexample

Constructs two explicit analytical profiles accompanying the nonlocal traffic conservation law
$$\partial_t \rho + \partial_x\bigl(\rho \, v(q_\varepsilon)\bigr) = 0, \qquad
  q_\varepsilon(t, x) = \int_x^{+\infty} \varepsilon^{-1} e^{(x - y)/\varepsilon} \rho(t, y) \, dy$$
and its singular local limit $\partial_t \rho + \partial_x\bigl(\rho \, v(\rho)\bigr) = 0$:

1. **Stationary red-light queue witness (`Papers.«arxiv-2011.05430».redLightQueueDensity`)**: the
piecewise
   constant jump profile $\rho_{\mathrm{queue}}(x) = \mathbf{1}_{[0, +\infty)}(x) \in [0, 1]$ has
   exact total variation $\mathrm{TV}(\rho_{\mathrm{queue}}) = 1$, closed-form nonlocal average
   $q_\varepsilon(x) = 1$ on $[0, +\infty)$ and $e^{x/\varepsilon}$ on $(-\infty, 0)$, sharp $L^1$
   smoothing gap $\|q_\varepsilon - \rho_{\mathrm{queue}}\|_{L^1(\mathbb{R})} = \varepsilon$, and
   solves the nonlocal Cauchy problem identically for every $\varepsilon > 0$ with the strictly
   non-affine quadratic velocity `Papers.«arxiv-2011.05430».quadTrafficVelocity`.
2. **Inflection-flux single-entropy counterexample
(`Papers.«arxiv-2011.05430».inflectionTrafficVelocity`,
   `Papers.«arxiv-2011.05430».inflectionShockSol`)**: for the admissible $C^2$ velocity
   $v(\rho) = (3 - \rho)(4 - \rho)$ on $[0, 3]$, the local flux $f(\rho) = \rho \, v(\rho)$ changes
   convexity across $\rho = 7/3 \in (0, 3)$. The Rankine--Hugoniot shock jumping from $8/5$ to
   $29/10$ at speed $\sigma = -389/100$ takes uniformly positive values in $[8/5, 29/10] \subseteq
   [0, 3]$, has uniform spatial total variation $13/10$, belongs to
   $C([0, +\infty); L^1_{\mathrm{loc}}(\mathbb{R}))$, is a genuine weak Cauchy solution, and
   strictly dissipates the quadratic traffic entropy pair $(\eta, \psi)$, yet violates Kružkov's
   entropy inequality at $k = 27/10$.

## Main declarations

* `Papers.«arxiv-2011.05430».redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».redLightQueueDensity_mem_Icc`,
  `Papers.«arxiv-2011.05430».measurable_redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».eVariationOn_redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».boundedVariationOn_redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».nonlocalTrafficAvg_redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».integral_abs_nonlocalTrafficAvg_redLightQueueDensity_sub`,
  `Papers.«arxiv-2011.05430».isNonlocalTrafficSolution_redLightQueue`.
* `Papers.«arxiv-2011.05430».inflectionTrafficVelocity`,
  `Papers.«arxiv-2011.05430».isAdmissibleTrafficVelocity_inflectionTrafficVelocity`,
  `Papers.«arxiv-2011.05430».deriv_deriv_trafficFlux_inflectionTrafficVelocity_one`,
  `Papers.«arxiv-2011.05430».deriv_deriv_trafficFlux_inflectionTrafficVelocity_three`,
  `Papers.«arxiv-2011.05430».not_convexOn_trafficFlux_inflectionTrafficVelocity`,
  `Papers.«arxiv-2011.05430».not_concaveOn_trafficFlux_inflectionTrafficVelocity`.
* `Papers.«arxiv-2011.05430».inflectionInitDensity`,
  `Papers.«arxiv-2011.05430».inflectionShockSpeed`,
  `Papers.«arxiv-2011.05430».inflectionShockSol`,
  `Papers.«arxiv-2011.05430».inflectionShockSol_mem_Icc`,
  `Papers.«arxiv-2011.05430».eVariationOn_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».tendsto_l1_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».isWeakCauchySolution1D_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».quadraticTrafficEntropy_dissipation_nonneg_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».exists_quadraticTrafficEntropy_dissipation_pos_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».not_satisfiesKruzkovEntropy1DOn_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».not_isEntropyAdmissibleWeakSolution1D_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».not_isKruzkovEntropySolution1D_inflectionShockSol`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{1}`, `\label{2}`, `\label{id}`, `\label{TV}`:
  `Papers.«arxiv-2011.05430».redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».eVariationOn_redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».nonlocalTrafficAvg_redLightQueueDensity`,
  `Papers.«arxiv-2011.05430».integral_abs_nonlocalTrafficAvg_redLightQueueDensity_sub`,
  `Papers.«arxiv-2011.05430».isNonlocalTrafficSolution_redLightQueue`.
* `\label{a1}`, `\label{Claw}`, `\label{eep}`:
  `Papers.«arxiv-2011.05430».inflectionTrafficVelocity`,
  `Papers.«arxiv-2011.05430».inflectionShockSol`,
  `Papers.«arxiv-2011.05430».isWeakCauchySolution1D_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».quadraticTrafficEntropy_dissipation_nonneg_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».not_isEntropyAdmissibleWeakSolution1D_inflectionShockSol`,
  `Papers.«arxiv-2011.05430».not_isKruzkovEntropySolution1D_inflectionShockSol`.

## Formalization notes

* In Section 2 (Steps 1 and 3), the secondary citation to De Lellis--Otto--Westdickenberg (2004)
  and Panov (1994) for single-entropy uniqueness requires convexity or concavity of the local flux
  $\rho \mapsto \rho \, v(\rho)$, whereas assumption `(A1)` allows inflection points where a weak
  Cauchy solution can dissipate $(\eta, \psi)$ without satisfying Kružkov entropy admissibility
  (demonstrated by `Papers.«arxiv-2011.05430».inflectionShockSol`), while the paper's main theorem
  itself holds
  unconditionally via renormalization across all convex entropies.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Reusable Helpers for Monotone Step Variations and Traveling Jump Pairings -/

section TravelingJumpHelpers

private lemma eVariationOn_univ_of_monotone_Icc {f : ℝ → ℝ} {a b x₀ x₁ : ℝ}
    (hf : Monotone f) (hmem : ∀ x, f x ∈ Set.Icc a b) (hx₀ : f x₀ = a) (hx₁ : f x₁ = b) :
    eVariationOn f Set.univ = ENNReal.ofReal (b - a) := by
  have hab : a ≤ b := hx₀ ▸ (hmem x₀).2
  refine le_antisymm ?_ ?_
  · rw [eVariationOn.eq_biSup_inter_Icc]
    simp only [Set.mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
    intro p₁ p₂ hp₁ hp₂ _
    rw [(hf.monotoneOn Set.univ).eVariationOn_eq hp₁ hp₂]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (hmem p₂).2 (hmem p₁).1)
  · have hed := eVariationOn.edist_le f (Set.mem_univ x₁) (Set.mem_univ x₀)
    rwa [hx₀, hx₁, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at hed

private lemma integral_Ioi_zero_deriv_eq_neg {ξ : ℝ → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hsupp : HasCompactSupport ξ) :
    ∫ s in Set.Ioi (0 : ℝ), deriv ξ s = -ξ 0 := by
  have hcont : ContinuousWithinAt ξ (Set.Ici 0) 0 := hξ.continuous.continuousWithinAt
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt ξ (deriv ξ s) s := fun s _ ↦
    (hξ.differentiable one_ne_zero s).hasDerivAt
  have hd_cs : HasCompactSupport (deriv ξ) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun s hs ↦
      Classical.byContradiction fun hns ↦ hs (deriv_eq_zero_of_notMem_tsupport hns)
  have hint : IntegrableOn (deriv ξ) (Set.Ioi 0) volume :=
    ((hξ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hd_cs).integrableOn
  have htop : Tendsto ξ atTop (𝓝 0) := by
    have hcs := hsupp
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcs
    exact (hcs.filter_mono atTop_le_cocompact).tendsto
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint htop

private lemma integrable_step_snd_mul_compactSupport (aL aR : ℝ) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Continuous Φ) (hsupp : HasCompactSupport Φ) :
    Integrable (fun q : ℝ × ℝ ↦ (if q.2 < 0 then aL else aR) * Φ q) volume := by
  let B : ℝ := max |aL| |aR|
  have hm : Measurable (fun q : ℝ × ℝ ↦ if q.2 < 0 then aL else aR) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
      measurable_const
  have hΦ_int : Integrable Φ volume := hΦ.integrable_of_hasCompactSupport hsupp
  refine (hΦ_int.norm.const_mul B).mono' (hm.aestronglyMeasurable.mul hΦ.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun q ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs
  · exact le_max_left |aL| |aR|
  · exact le_max_right |aL| |aR|

private def shearHomeomorph (σ : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1, q.2 + σ * q.1)
  invFun p := (p.1, p.2 - σ * p.1)
  left_inv q := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext rfl (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma shearHomeomorph_apply (σ : ℝ) (q : ℝ × ℝ) :
    shearHomeomorph σ q = (q.1, q.2 + σ * q.1) := rfl

private lemma measurePreserving_shearHomeomorph (σ : ℝ) :
    MeasurePreserving (shearHomeomorph σ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product (g := fun τ y ↦ y + σ * τ) (by fun_prop)
    (Eventually.of_forall fun τ ↦ (measurePreserving_add_right volume (σ * τ)).map_eq)

private lemma traveling_jump_cauchy_pairing_eq (σ uL uR : ℝ) (g h : ℝ → ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, g (if x < 0 then uL else uR) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (g (if p.2 < σ * p.1 then uL else uR) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          h (if p.2 < σ * p.1 then uL else uR) * deriv (fun y ↦ φ (p.1, y)) p.2) =
      (∫ t in Set.Ioi (0 : ℝ), φ (t, σ * t)) * (σ * (g uR - g uL) - (h uR - h uL)) := by
  let e := shearHomeomorph σ
  let ψ : ℝ × ℝ → ℝ := φ ∘ e
  have he_cd : ContDiff ℝ 1 (e : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst))
  have hψ : ContDiff ℝ 1 ψ := hφ.comp he_cd
  have hψ_supp : HasCompactSupport ψ := hsupp.comp_homeomorph e
  have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    ext ⟨t, y⟩; simp [e]
  have hemb := (measurePreserving_shearHomeomorph σ).setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × ℝ ↦ g (if p.2 < σ * p.1 then uL else uR) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      h (if p.2 < σ * p.1 then uL else uR) * deriv (fun y ↦ φ (p.1, y)) p.2)
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  rw [← hemb, hpre]
  let hL : ℝ := h uL - σ * g uL
  let hR : ℝ := h uR - σ * g uR
  have hchain : ∀ q : ℝ × ℝ,
      g (if (e q).2 < σ * (e q).1 then uL else uR) * deriv (fun s ↦ φ (s, (e q).2)) (e q).1 +
        h (if (e q).2 < σ * (e q).1 then uL else uR) * deriv (fun y ↦ φ ((e q).1, y)) (e q).2 =
      (if q.2 < 0 then g uL else g uR) * deriv (fun s ↦ ψ (s, q.2)) q.1 +
        (if q.2 < 0 then hL else hR) * deriv (fun z ↦ ψ (q.1, z)) q.2 := fun ⟨t, y⟩ ↦ by
    have hlt : (y + σ * t < σ * t) ↔ y < 0 := by constructor <;> intro h0 <;> linarith
    have hd_ψt : deriv (fun s ↦ ψ (s, y)) t =
        deriv (fun s ↦ φ (s, y + σ * t)) t + σ * deriv (fun w ↦ φ (t, w)) (y + σ * t) := by
      have hd_curve : HasDerivAt (fun s : ℝ ↦ (s, y + σ * s)) (1, σ) t :=
        (hasDerivAt_id t).prodMk (((hasDerivAt_const t y).fun_add
          ((hasDerivAt_id t).const_mul σ)).congr_deriv (by ring))
      have hd_comp := ((hφ.differentiable one_ne_zero (t, y + σ * t)).hasFDerivAt.comp_hasDerivAt
        t hd_curve).deriv
      have hlin : (fderiv ℝ φ (t, y + σ * t)) (1, σ) =
          (fderiv ℝ φ (t, y + σ * t)) (1, 0) + σ * (fderiv ℝ φ (t, y + σ * t)) (0, 1) := by
        have hvec : ((1 : ℝ), σ) = (1, 0) + σ • ((0 : ℝ), (1 : ℝ)) :=
          Prod.ext (by simp) (by simp)
        rw [hvec, map_add, map_smul, smul_eq_mul]
      have hψ_eq : (fun s : ℝ ↦ ψ (s, y)) = φ ∘ fun s ↦ (s, y + σ * s) := rfl
      rw [hψ_eq, hd_comp, hlin, ← deriv_fst_eq_fderiv hφ (t, y + σ * t),
        ← deriv_snd_eq_fderiv hφ (t, y + σ * t)]
    have hd_ψy : deriv (fun z ↦ ψ (t, z)) y = deriv (fun w ↦ φ (t, w)) (y + σ * t) := by
      have hd_curve : HasDerivAt (fun z : ℝ ↦ (t, z + σ * t)) (0, 1) y :=
        (hasDerivAt_const y t).prodMk ((hasDerivAt_id y).add_const (σ * t))
      have hd_comp := ((hφ.differentiable one_ne_zero (t, y + σ * t)).hasFDerivAt.comp_hasDerivAt
        y hd_curve).deriv
      have hψ_eq : (fun z : ℝ ↦ ψ (t, z)) = φ ∘ fun z ↦ (t, z + σ * t) := rfl
      rw [hψ_eq, hd_comp, ← deriv_snd_eq_fderiv hφ (t, y + σ * t)]
    simp only [e, shearHomeomorph_apply, hlt, hL, hR]
    rw [hd_ψt, hd_ψy]
    split_ifs <;> ring
  dsimp only [e] at hchain
  simp_rw [hchain]
  have hdt_c : Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ (s, q.2)) q.1) := by
    rw [show (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ (s, q.2)) q.1) = fun q ↦ fderiv ℝ ψ q (1, 0) from
      funext (deriv_fst_eq_fderiv hψ)]; fun_prop
  have hdy_c : Continuous (fun q : ℝ × ℝ ↦ deriv (fun z ↦ ψ (q.1, z)) q.2) := by
    rw [show (fun q : ℝ × ℝ ↦ deriv (fun z ↦ ψ (q.1, z)) q.2) = fun q ↦ fderiv ℝ ψ q (0, 1) from
      funext (deriv_snd_eq_fderiv hψ)]; fun_prop
  have hdt_cs : HasCompactSupport (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ (s, q.2)) q.1) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun q hq ↦
      Classical.byContradiction fun hnq ↦ hq (by
        dsimp only; rw [deriv_fst_eq_fderiv hψ q, fderiv_eq_zero_of_notMem_tsupport hnq]; simp)
  have hdy_cs : HasCompactSupport (fun q : ℝ × ℝ ↦ deriv (fun z ↦ ψ (q.1, z)) q.2) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun q hq ↦
      Classical.byContradiction fun hnq ↦ hq (by
        dsimp only; rw [deriv_snd_eq_fderiv hψ q, fderiv_eq_zero_of_notMem_tsupport hnq]; simp)
  have hi_t := (integrable_step_snd_mul_compactSupport (g uL) (g uR) hdt_c hdt_cs).integrableOn
    (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  have hi_y := (integrable_step_snd_mul_compactSupport hL hR hdy_c hdy_cs).integrableOn
    (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  rw [integral_add hi_t hi_y]
  have htemp : ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (if q.2 < 0 then g uL else g uR) * deriv (fun s ↦ ψ (s, q.2)) q.1 =
      -(∫ x : ℝ, g (if x < 0 then uL else uR) * φ (0, x)) := by
    have hp_t : Integrable (fun q : ℝ × ℝ ↦
        (if q.2 < 0 then g uL else g uR) * deriv (fun s ↦ ψ (s, q.2)) q.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      change Integrable _ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) at hi_t
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi_t
    change ∫ q, (if q.2 < 0 then g uL else g uR) * deriv (fun s ↦ ψ (s, q.2)) q.1
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ hp_t]
    have hslice : ∀ y : ℝ, ∫ t in Set.Ioi (0 : ℝ),
        (if y < 0 then g uL else g uR) * deriv (fun s ↦ ψ (s, y)) t =
        -(g (if y < 0 then uL else uR) * φ (0, y)) := fun y ↦ by
      rw [integral_const_mul]
      have hcd_y : ContDiff ℝ 1 (fun s : ℝ ↦ ψ (s, y)) :=
        hψ.comp (contDiff_id.prodMk contDiff_const)
      have hcs_y : HasCompactSupport (fun s : ℝ ↦ ψ (s, y)) :=
        HasCompactSupport.of_support_subset_isCompact (hψ_supp.isCompact.image continuous_fst)
          fun s hs ↦ ⟨(s, y), subset_tsupport ψ hs, rfl⟩
      rw [integral_Ioi_zero_deriv_eq_neg hcd_y hcs_y]
      simp only [ψ, Function.comp_def, e, shearHomeomorph_apply, mul_zero, add_zero]
      split_ifs <;> ring
    simp_rw [hslice, integral_neg]
  have hspat : ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (if q.2 < 0 then hL else hR) * deriv (fun z ↦ ψ (q.1, z)) q.2 =
      (∫ t in Set.Ioi (0 : ℝ), φ (t, σ * t)) * (σ * (g uR - g uL) - (h uR - h uL)) := by
    have hp_y : Integrable (fun q : ℝ × ℝ ↦
        (if q.2 < 0 then hL else hR) * deriv (fun z ↦ ψ (q.1, z)) q.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      change Integrable _ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) at hi_y
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi_y
    change ∫ q, (if q.2 < 0 then hL else hR) * deriv (fun z ↦ ψ (q.1, z)) q.2
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ hp_y]
    have hslice : ∀ t : ℝ, ∫ y : ℝ, (if y < 0 then hL else hR) * deriv (fun z ↦ ψ (t, z)) y =
        φ (t, σ * t) * (σ * (g uR - g uL) - (h uR - h uL)) := fun t ↦ by
      have hcd_t : ContDiff ℝ 1 (fun z : ℝ ↦ ψ (t, z)) :=
        hψ.comp (contDiff_const.prodMk contDiff_id)
      have hcs_t : HasCompactSupport (fun z : ℝ ↦ ψ (t, z)) :=
        HasCompactSupport.of_support_subset_isCompact (hψ_supp.isCompact.image continuous_snd)
          fun z hz ↦ ⟨(t, z), subset_tsupport ψ hz, rfl⟩
      have hd_cs_t : HasCompactSupport (deriv fun z ↦ ψ (t, z)) :=
        HasCompactSupport.of_support_subset_isCompact hcs_t.isCompact fun z hz ↦
          Classical.byContradiction fun hnz ↦ hz (deriv_eq_zero_of_notMem_tsupport hnz)
      have hd_int_t : Integrable (deriv fun z ↦ ψ (t, z)) volume :=
        (hcd_t.continuous_deriv le_rfl).integrable_of_hasCompactSupport hd_cs_t
      have hdecomp : (fun y : ℝ ↦ (if y < 0 then hL else hR) * deriv (fun z ↦ ψ (t, z)) y) =
          fun y ↦ hL * deriv (fun z ↦ ψ (t, z)) y +
            (Set.Ici (0 : ℝ)).indicator
              (fun y ↦ (hR - hL) * deriv (fun z ↦ ψ (t, z)) y) y := by
        ext y
        by_cases hy : y < 0
        · simp [hy]
        · rw [Set.indicator_of_mem (show y ∈ Set.Ici (0 : ℝ) from not_lt.mp hy)]
          simp only [hy, ↓reduceIte]; ring
      rw [hdecomp, integral_add (hd_int_t.const_mul hL)
        ((hd_int_t.const_mul (hR - hL)).indicator measurableSet_Ici),
        integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport hcd_t hcs_t, mul_zero,
        zero_add, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_const_mul, integral_Ioi_zero_deriv_eq_neg hcd_t hcs_t]
      simp only [ψ, Function.comp_def, e, shearHomeomorph_apply, zero_add, hL, hR]
      ring
    simp_rw [hslice, integral_mul_const]
  rw [htemp, hspat]; ring

private lemma exists_isNonnegSmoothCompactTestOn_integral_ray_pos (σ : ℝ) :
    ∃ φ : ℝ × ℝ → ℝ, IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ ∧
      0 < ∫ t in Set.Ioi (0 : ℝ), φ (t, σ * t) := by
  let bt : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bx : ContDiffBump σ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ bt p.1 * bx p.2
  have hbt_ts : tsupport (bt : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    rw [bt.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, show bt.rOut = 1 / 2 from rfl] at ht
    exact Set.mem_Ioi.mpr (by linarith [(abs_le.mp ht).1])
  have hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ :=
    isNonnegSmoothCompactTestOn_mul bt.contDiff bt.hasCompactSupport (fun _ ↦ bt.nonneg) hbt_ts
      bx.contDiff bx.hasCompactSupport (fun _ ↦ bx.nonneg)
  refine ⟨φ, hφ, ?_⟩
  let g : ℝ → ℝ := fun t ↦ φ (t, σ * t)
  have hg_cont : Continuous g :=
    hφ.isSmoothCompactTestOn.contDiff.continuous.comp
      (continuous_id.prodMk (continuous_const.mul continuous_id))
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact bt.hasCompactSupport.isCompact fun t ht ↦
      subset_tsupport (bt : ℝ → ℝ) fun h0 ↦ ht (by dsimp only [g, φ]; rw [h0, zero_mul])
  have hg_compl : ∀ t ∉ Set.Ioi (0 : ℝ), g t = 0 := fun t ht ↦ by
    have hnt : t ∉ tsupport (bt : ℝ → ℝ) := fun hm ↦ ht (hbt_ts hm)
    dsimp only [g, φ]
    rw [eq_zero_of_notMem_tsupport hnt, zero_mul]
  have hg1 : g 1 = 1 := by
    dsimp only [g, φ]
    rw [mul_one, bt.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)),
      bx.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), mul_one]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg_compl]
  exact integral_pos_of_integrable_nonneg_ne_zero hg_cont
    (hg_cont.integrable_of_hasCompactSupport hg_cs) (fun t ↦ hφ.nonneg (t, σ * t))
    (show g 1 ≠ 0 by linarith)

end TravelingJumpHelpers

/-! ### Part 1: Stationary Red-Light Queue Nonlocal Witness -/

section RedLightQueue

/-- Piecewise-constant stationary red-light queue density `ρ(x) = 1` on `[0, +∞)` and `0` on
`(-∞, 0)`. -/
def redLightQueueDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Function-level definitional unfolding of `redLightQueueDensity`. -/
theorem redLightQueueDensity_def :
    redLightQueueDensity = fun x ↦ if 0 ≤ x then 1 else 0 := rfl

@[simp, grind =]
theorem redLightQueueDensity_apply (x : ℝ) :
    redLightQueueDensity x = if 0 ≤ x then 1 else 0 := rfl

/-- Non-constancy witness: `redLightQueueDensity` takes distinct values to the left and right of
the origin. -/
theorem redLightQueueDensity_neg_one_ne_one :
    redLightQueueDensity (-1) ≠ redLightQueueDensity 1 := by
  norm_num [redLightQueueDensity_apply]

/-- Range bound `redLightQueueDensity x ∈ [0, 1]` for every `x ∈ ℝ`. -/
theorem redLightQueueDensity_mem_Icc (x : ℝ) :
    redLightQueueDensity x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [redLightQueueDensity_apply]
  split_ifs <;> norm_num

/-- Borel measurability of `redLightQueueDensity` on `ℝ`. -/
theorem measurable_redLightQueueDensity : Measurable redLightQueueDensity := by
  rw [redLightQueueDensity_def]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Monotonicity of `redLightQueueDensity` on `ℝ`. -/
theorem monotone_redLightQueueDensity : Monotone redLightQueueDensity := fun x y hxy ↦ by
  rw [redLightQueueDensity_apply, redLightQueueDensity_apply]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact absurd (hx.trans hxy) hy
  · exact zero_le_one
  · exact le_rfl

/-- Exact spatial total variation `eVariationOn redLightQueueDensity Set.univ = 1`. -/
theorem eVariationOn_redLightQueueDensity :
    eVariationOn redLightQueueDensity Set.univ = 1 := by
  have h := eVariationOn_univ_of_monotone_Icc monotone_redLightQueueDensity
    redLightQueueDensity_mem_Icc (x₀ := -1) (x₁ := 1)
    (by norm_num [redLightQueueDensity_apply]) (by norm_num [redLightQueueDensity_apply])
  simpa using h

/-- Global bounded variation of `redLightQueueDensity` on `ℝ`. -/
theorem boundedVariationOn_redLightQueueDensity :
    BoundedVariationOn redLightQueueDensity Set.univ := by
  rw [BoundedVariationOn, eVariationOn_redLightQueueDensity]
  exact ENNReal.one_ne_top

/-- Closed-form nonlocal weighted average of `redLightQueueDensity` for `ε > 0`:
`1` on `[0, +∞)` and `exp (x / ε)` on `(-∞, 0)`. -/
theorem nonlocalTrafficAvg_redLightQueueDensity {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    nonlocalTrafficAvg ε redLightQueueDensity x =
      if 0 ≤ x then 1 else Real.exp (x / ε) := by
  rw [nonlocalTrafficAvg_apply]
  have hind : (fun y : ℝ ↦ ε⁻¹ * Real.exp ((x - y) / ε) * redLightQueueDensity y) =
      (Set.Ici (0 : ℝ)).indicator (fun y ↦ ε⁻¹ * Real.exp ((x - y) / ε)) := by
    ext y
    by_cases hy : 0 ≤ y
    · simp [redLightQueueDensity_apply, hy]
    · simp [redLightQueueDensity_apply, hy]
  rw [hind, setIntegral_indicator measurableSet_Ici]
  split_ifs with hx
  · rw [Set.inter_eq_left.mpr fun y hy ↦ hx.trans hy.out.le]
    exact integral_expLookahead_Ioi hε x
  · have hx_lt : x < 0 := not_le.mp hx
    rw [Set.inter_eq_right.mpr fun y hy ↦ hx_lt.trans_le hy, integral_Ici_eq_integral_Ioi]
    have hfactor : (fun y : ℝ ↦ ε⁻¹ * Real.exp ((x - y) / ε)) =
        fun y ↦ Real.exp (x / ε) * (ε⁻¹ * Real.exp ((0 - y) / ε)) := by
      ext y; rw [show (x - y) / ε = x / ε + (0 - y) / ε by ring, Real.exp_add]; ring
    rw [hfactor, integral_const_mul, integral_expLookahead_Ioi hε 0, mul_one]

/-- Global $L^1(\mathbb{R})$ integrability of the nonlocal smoothing discrepancy
`x ↦ nonlocalTrafficAvg ε redLightQueueDensity x - redLightQueueDensity x` for `ε > 0`. -/
theorem integrable_nonlocalTrafficAvg_redLightQueueDensity_sub {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ nonlocalTrafficAvg ε redLightQueueDensity x - redLightQueueDensity x)
      volume := by
  have hind : (fun x : ℝ ↦ nonlocalTrafficAvg ε redLightQueueDensity x - redLightQueueDensity x) =
      (Set.Iio (0 : ℝ)).indicator (fun x ↦ Real.exp (x / ε)) := by
    ext x
    rw [nonlocalTrafficAvg_redLightQueueDensity hε x, redLightQueueDensity_apply]
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, not_le.mp hx]
  rw [hind, integrable_indicator_iff measurableSet_Iio]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext y; simp
  have hi_pos : IntegrableOn (fun y : ℝ ↦ Real.exp (-y / ε)) (Set.Ioi (0 : ℝ)) volume := by
    have hker : IntegrableOn (fun y : ℝ ↦ ε * expLookaheadKernel ε y) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_expLookaheadKernel_Ioi_zero hε).const_mul ε
    refine hker.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [expLookaheadKernel_apply]; field_simp [hε.ne']
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  exact (hmp.integrableOn_comp_preimage measurableEmbedding_neg).mp
    (by simpa [Function.comp_def, neg_div, hpre] using hi_pos)

/-- Sharp $L^1(\mathbb{R})$ smoothing identity for `redLightQueueDensity`: for every `ε > 0`,
`∫ x : ℝ, |nonlocalTrafficAvg ε redLightQueueDensity x - redLightQueueDensity x| = ε`. -/
theorem integral_abs_nonlocalTrafficAvg_redLightQueueDensity_sub {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, |nonlocalTrafficAvg ε redLightQueueDensity x - redLightQueueDensity x| = ε := by
  have hind :
      (fun x : ℝ ↦ |nonlocalTrafficAvg ε redLightQueueDensity x - redLightQueueDensity x|) =
        (Set.Iio (0 : ℝ)).indicator (fun x ↦ Real.exp (x / ε)) := by
    ext x
    rw [nonlocalTrafficAvg_redLightQueueDensity hε x, redLightQueueDensity_apply]
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, not_le.mp hx, abs_of_pos (Real.exp_pos _)]
  rw [hind, integral_indicator measurableSet_Iio]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext y; simp
  have hemb := hmp.setIntegral_preimage_emb measurableEmbedding_neg
    (fun x : ℝ ↦ Real.exp (x / ε)) (Set.Iio (0 : ℝ))
  rw [← hemb, hpre]
  have hker : Set.EqOn (fun y : ℝ ↦ Real.exp ((-y) / ε))
      (fun y ↦ ε * expLookaheadKernel ε y) (Set.Ioi (0 : ℝ)) := fun y _ ↦ by
    dsimp only; rw [expLookaheadKernel_apply]; field_simp [hε.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hker, integral_const_mul,
    integral_expLookaheadKernel_Ioi_zero hε, mul_one]

/-- Stationary non-affine BV nonlocal solution witness: for every `ε > 0`, the time-independent
profile `(t, x) ↦ redLightQueueDensity x` solves the nonlocal Cauchy problem with initial datum
`redLightQueueDensity` and strictly non-affine quadratic velocity `quadTrafficVelocity`. -/
theorem isNonlocalTrafficSolution_redLightQueue {ε : ℝ} (hε : 0 < ε) :
    IsNonlocalTrafficSolution ε quadTrafficVelocity redLightQueueDensity
      (fun _ ↦ redLightQueueDensity) := by
  rw [isNonlocalTrafficSolution_iff]
  have hslice_loc : LocallyIntegrable redLightQueueDensity volume :=
    boundedVariationOn_redLightQueueDensity.memLp_top.locallyIntegrable le_top
  have hspacetime_mem :
      MemLp (Function.uncurry (fun _ : ℝ ↦ redLightQueueDensity)) ∞ volume := by
    refine memLp_top_of_bound
      (measurable_redLightQueueDensity.comp measurable_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ ?_)
    have hm := redLightQueueDensity_mem_Icc p.2
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2
  refine ⟨hε, (hspacetime_mem.locallyIntegrable le_top).locallyIntegrableOn _,
    fun _ _ ↦ hslice_loc, fun φ hφ hsupp ↦ ?_⟩
  have hflux_zero : ∀ x : ℝ,
      redLightQueueDensity x *
        quadTrafficVelocity (nonlocalTrafficAvg ε redLightQueueDensity x) = 0 := fun x ↦ by
    rw [nonlocalTrafficAvg_redLightQueueDensity hε x, redLightQueueDensity_apply]
    by_cases hx : 0 ≤ x
    · simp [hx, quadTrafficVelocity_apply]
    · simp [hx]
  have hstep : ∀ x : ℝ, redLightQueueDensity x = if x < 0 then (0 : ℝ) else 1 := fun x ↦ by
    rw [redLightQueueDensity_apply]
    by_cases hx : x < 0
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  have hpair := traveling_jump_cauchy_pairing_eq 0 0 1 id (fun _ ↦ 0) hφ hsupp
  simp only [id_eq, zero_mul, sub_zero, add_zero, mul_zero] at hpair
  simp_rw [hflux_zero, zero_mul, add_zero, hstep]
  exact hpair

end RedLightQueue

/-! ### Part 2: Inflection-Flux Counterexample to Single-Entropy Uniqueness -/

section InflectionCounterexample

/-- Admissible quadratic traffic velocity `v(ρ) = (3 - ρ) * (4 - ρ)` on `[0, 3]` whose associated
local flux `ρ ↦ ρ * v(ρ)` has an interior inflection point at `ρ = 7 / 3 ∈ (0, 3)`. -/
def inflectionTrafficVelocity (ρ : ℝ) : ℝ :=
  (3 - ρ) * (4 - ρ)

/-- Function-level definitional unfolding of `inflectionTrafficVelocity`. -/
theorem inflectionTrafficVelocity_def :
    inflectionTrafficVelocity = fun ρ ↦ (3 - ρ) * (4 - ρ) := rfl

@[simp, grind =]
theorem inflectionTrafficVelocity_apply (ρ : ℝ) :
    inflectionTrafficVelocity ρ = (3 - ρ) * (4 - ρ) := rfl

private lemma contDiff_inflectionTrafficVelocity {n : WithTop ℕ∞} :
    ContDiff ℝ n inflectionTrafficVelocity := by
  rw [inflectionTrafficVelocity_def]
  exact (contDiff_const.sub contDiff_id).mul (contDiff_const.sub contDiff_id)

private lemma hasDerivAt_inflectionTrafficVelocity (ρ : ℝ) :
    HasDerivAt inflectionTrafficVelocity (2 * ρ - 7) ρ := by
  rw [inflectionTrafficVelocity_def]
  exact (((hasDerivAt_const ρ (3 : ℝ)).fun_sub (hasDerivAt_id ρ)).fun_mul
    ((hasDerivAt_const ρ (4 : ℝ)).fun_sub (hasDerivAt_id ρ))).congr_deriv (by dsimp; ring)

/-- `inflectionTrafficVelocity` satisfies `IsAdmissibleTrafficVelocity 3 1` on `[0, 3]`. -/
theorem isAdmissibleTrafficVelocity_inflectionTrafficVelocity :
    IsAdmissibleTrafficVelocity 3 1 inflectionTrafficVelocity := by
  rw [isAdmissibleTrafficVelocity_iff]
  refine ⟨by norm_num, zero_lt_one, contDiff_inflectionTrafficVelocity.contDiffOn, ?_, ?_, ?_⟩
  · intro ρ hρ
    rw [inflectionTrafficVelocity_apply]
    exact mul_nonneg (by linarith [hρ.2]) (by linarith [hρ.2])
  · norm_num [inflectionTrafficVelocity_apply]
  · intro ρ hρ
    rw [HasDerivWithinAt.derivWithin (hasDerivAt_inflectionTrafficVelocity ρ).hasDerivWithinAt
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 3) ρ hρ)]
    linarith [hρ.2]

private lemma hasDerivAt_deriv_trafficFlux_inflection (ρ : ℝ) :
    HasDerivAt (deriv (trafficFlux inflectionTrafficVelocity)) (6 * ρ - 14) ρ := by
  have hd1 : deriv (trafficFlux inflectionTrafficVelocity) = fun s ↦ 3 * s ^ 2 - 14 * s + 12 := by
    ext s
    rw [deriv_trafficFlux (hasDerivAt_inflectionTrafficVelocity s).differentiableAt,
      inflectionTrafficVelocity_apply, (hasDerivAt_inflectionTrafficVelocity s).deriv]
    ring
  rw [hd1]
  exact (((((hasDerivAt_pow 2 ρ).const_mul 3).fun_sub
    ((hasDerivAt_id ρ).const_mul 14)).add_const 12)).congr_deriv (by dsimp; ring)

/-- Concave-regime second derivative witness: at `ρ = 1 ∈ [0, 3]`,
`deriv (deriv (trafficFlux inflectionTrafficVelocity)) 1 = -8 < 0`. -/
theorem deriv_deriv_trafficFlux_inflectionTrafficVelocity_one :
    deriv (deriv (trafficFlux inflectionTrafficVelocity)) 1 = -8 := by
  rw [(hasDerivAt_deriv_trafficFlux_inflection 1).deriv]; norm_num

/-- Convex-regime second derivative witness: at `ρ = 3 ∈ [0, 3]`,
`deriv (deriv (trafficFlux inflectionTrafficVelocity)) 3 = 4 > 0`. -/
theorem deriv_deriv_trafficFlux_inflectionTrafficVelocity_three :
    deriv (deriv (trafficFlux inflectionTrafficVelocity)) 3 = 4 := by
  rw [(hasDerivAt_deriv_trafficFlux_inflection 3).deriv]; norm_num

/-- `trafficFlux inflectionTrafficVelocity` is not convex on `[0, 3]`. -/
theorem not_convexOn_trafficFlux_inflectionTrafficVelocity :
    ¬ ConvexOn ℝ (Set.Icc 0 3) (trafficFlux inflectionTrafficVelocity) := by
  intro hconv
  have hmid := hconv.2 (show (0 : ℝ) ∈ Set.Icc 0 3 by norm_num)
    (show (2 : ℝ) ∈ Set.Icc 0 3 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num [trafficFlux_apply, inflectionTrafficVelocity_apply] at hmid

/-- `trafficFlux inflectionTrafficVelocity` is not concave on `[0, 3]`. -/
theorem not_concaveOn_trafficFlux_inflectionTrafficVelocity :
    ¬ ConcaveOn ℝ (Set.Icc 0 3) (trafficFlux inflectionTrafficVelocity) := by
  intro hconc
  have hmid := hconc.2 (show (2 : ℝ) ∈ Set.Icc 0 3 by norm_num)
    (show (3 : ℝ) ∈ Set.Icc 0 3 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num [trafficFlux_apply, inflectionTrafficVelocity_apply] at hmid

/-- Uniformly positive piecewise-constant Riemann initial density jumping from `8 / 5` on
`(-∞, 0)` to `29 / 10` on `[0, +∞)`. -/
def inflectionInitDensity (x : ℝ) : ℝ :=
  if x < 0 then (8 / 5 : ℝ) else (29 / 10 : ℝ)

/-- Function-level definitional unfolding of `inflectionInitDensity`. -/
theorem inflectionInitDensity_def :
    inflectionInitDensity = fun x ↦ if x < 0 then (8 / 5 : ℝ) else (29 / 10 : ℝ) := rfl

@[simp, grind =]
theorem inflectionInitDensity_apply (x : ℝ) :
    inflectionInitDensity x = if x < 0 then (8 / 5 : ℝ) else (29 / 10 : ℝ) := rfl

/-- Rankine--Hugoniot shock speed connecting left density `8 / 5` and right density `29 / 10`
for `trafficFlux inflectionTrafficVelocity`. -/
def inflectionShockSpeed : ℝ :=
  (trafficFlux inflectionTrafficVelocity (29 / 10) -
    trafficFlux inflectionTrafficVelocity (8 / 5)) / (29 / 10 - 8 / 5)

/-- Definitional unfolding of `inflectionShockSpeed`. -/
theorem inflectionShockSpeed_def :
    inflectionShockSpeed =
      (trafficFlux inflectionTrafficVelocity (29 / 10) -
        trafficFlux inflectionTrafficVelocity (8 / 5)) / (29 / 10 - 8 / 5) := rfl

/-- Exact rational evaluation `inflectionShockSpeed = -389 / 100`. -/
theorem inflectionShockSpeed_eq : inflectionShockSpeed = -389 / 100 := by
  rw [inflectionShockSpeed_def]
  norm_num [trafficFlux_apply, inflectionTrafficVelocity_apply]

/-- Traveling Rankine--Hugoniot shock profile `ρ(t, x) = 8 / 5` for `x < σ * t` and `29 / 10`
for `σ * t ≤ x`, where `σ = inflectionShockSpeed`. -/
def inflectionShockSol (t x : ℝ) : ℝ :=
  if x < inflectionShockSpeed * t then (8 / 5 : ℝ) else (29 / 10 : ℝ)

/-- Function-level definitional unfolding of `inflectionShockSol`. -/
theorem inflectionShockSol_def :
    inflectionShockSol = fun t x ↦
      if x < inflectionShockSpeed * t then (8 / 5 : ℝ) else (29 / 10 : ℝ) := rfl

@[simp, grind =]
theorem inflectionShockSol_apply (t x : ℝ) :
    inflectionShockSol t x =
      if x < inflectionShockSpeed * t then (8 / 5 : ℝ) else (29 / 10 : ℝ) := rfl

/-- Exact initial trace `inflectionShockSol 0 = inflectionInitDensity`. -/
theorem inflectionShockSol_zero : inflectionShockSol 0 = inflectionInitDensity := by
  ext x
  simp [inflectionShockSol_apply, inflectionInitDensity_apply]

/-- Strict uniform positivity and upper bound `inflectionInitDensity x ∈ [8 / 5, 29 / 10]`. -/
theorem inflectionInitDensity_mem_Icc (x : ℝ) :
    inflectionInitDensity x ∈ Set.Icc (8 / 5 : ℝ) (29 / 10) := by
  rw [inflectionInitDensity_apply]
  split_ifs <;> constructor <;> norm_num

/-- Jam-interval containment `inflectionInitDensity x ∈ [0, 3]`. -/
theorem inflectionInitDensity_mem_Icc_jam (x : ℝ) :
    inflectionInitDensity x ∈ Set.Icc (0 : ℝ) 3 :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num) (inflectionInitDensity_mem_Icc x)

/-- Strict uniform positivity and upper bound `inflectionShockSol t x ∈ [8 / 5, 29 / 10]` for all
`(t, x) ∈ ℝ × ℝ`. -/
theorem inflectionShockSol_mem_Icc (t x : ℝ) :
    inflectionShockSol t x ∈ Set.Icc (8 / 5 : ℝ) (29 / 10) := by
  rw [inflectionShockSol_apply]
  split_ifs <;> constructor <;> norm_num

/-- Jam-interval containment `inflectionShockSol t x ∈ [0, 3]` for all `(t, x) ∈ ℝ × ℝ`. -/
theorem inflectionShockSol_mem_Icc_jam (t x : ℝ) :
    inflectionShockSol t x ∈ Set.Icc (0 : ℝ) 3 :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num) (inflectionShockSol_mem_Icc t x)

/-- Spatial monotonicity of `inflectionShockSol t` on `ℝ` for every `t ∈ ℝ`. -/
theorem monotone_inflectionShockSol (t : ℝ) : Monotone (inflectionShockSol t) := fun x y hxy ↦ by
  rw [inflectionShockSol_apply, inflectionShockSol_apply]
  split_ifs with hx hy hy
  · exact le_rfl
  · norm_num
  · exact absurd (hxy.trans_lt hy) (not_lt.mpr (not_lt.mp hx))
  · exact le_rfl

/-- Exact uniform spatial total variation
`eVariationOn (inflectionShockSol t) Set.univ = ENNReal.ofReal (13 / 10)` for every `t ∈ ℝ`. -/
theorem eVariationOn_inflectionShockSol (t : ℝ) :
    eVariationOn (inflectionShockSol t) Set.univ = ENNReal.ofReal (13 / 10) := by
  have hlt : inflectionShockSpeed * t - 1 < inflectionShockSpeed * t := by linarith
  have hnlt : ¬ inflectionShockSpeed * t + 1 < inflectionShockSpeed * t := by linarith
  have h := eVariationOn_univ_of_monotone_Icc (monotone_inflectionShockSol t)
    (inflectionShockSol_mem_Icc t)
    (x₀ := inflectionShockSpeed * t - 1) (x₁ := inflectionShockSpeed * t + 1)
    (by simp [inflectionShockSol_apply, hlt])
    (by simp [inflectionShockSol_apply, hnlt])
  rwa [show (29 / 10 : ℝ) - 8 / 5 = 13 / 10 by norm_num] at h

/-- Uniform global bounded variation `BoundedVariationOn (inflectionShockSol t) Set.univ` for
every `t ∈ ℝ`. -/
theorem boundedVariationOn_inflectionShockSol (t : ℝ) :
    BoundedVariationOn (inflectionShockSol t) Set.univ := by
  rw [BoundedVariationOn, eVariationOn_inflectionShockSol]
  exact ENNReal.ofReal_ne_top

/-- Exact spatial total variation of `inflectionInitDensity`. -/
theorem eVariationOn_inflectionInitDensity :
    eVariationOn inflectionInitDensity Set.univ = ENNReal.ofReal (13 / 10) := by
  rw [← inflectionShockSol_zero]
  exact eVariationOn_inflectionShockSol 0

/-- Global bounded variation of `inflectionInitDensity` on `ℝ`. -/
theorem boundedVariationOn_inflectionInitDensity :
    BoundedVariationOn inflectionInitDensity Set.univ := by
  rw [← inflectionShockSol_zero]
  exact boundedVariationOn_inflectionShockSol 0

private lemma measurable_uncurry_inflectionShockSol :
    Measurable (Function.uncurry inflectionShockSol) := by
  have heq : Function.uncurry inflectionShockSol = fun p : ℝ × ℝ ↦
      if p.2 < inflectionShockSpeed * p.1 then (8 / 5 : ℝ) else (29 / 10 : ℝ) :=
    funext fun ⟨t, x⟩ ↦ inflectionShockSol_apply t x
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
    measurable_const measurable_const

/-- Space-time $L^\infty$ membership of `inflectionShockSol` on `(0, +∞) × ℝ`. -/
theorem memLp_top_inflectionShockSol :
    MemLp (Function.uncurry inflectionShockSol) ∞
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  refine memLp_top_of_bound
    (measurable_uncurry_inflectionShockSol.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) 3 (Eventually.of_forall fun p ↦ ?_)
  have hm := inflectionShockSol_mem_Icc_jam p.1 p.2
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

/-- Local integrability of every spatial slice `inflectionShockSol t` on `ℝ`. -/
theorem locallyIntegrable_inflectionShockSol (t : ℝ) :
    LocallyIntegrable (inflectionShockSol t) volume :=
  (boundedVariationOn_inflectionShockSol t).memLp_top.locallyIntegrable le_top

/-- Exact global $L^1(\mathbb{R})$ Lipschitz time-difference identity for `inflectionShockSol`. -/
theorem eLpNorm_inflectionShockSol_sub_one (t t₀ : ℝ) :
    eLpNorm (fun x ↦ inflectionShockSol t x - inflectionShockSol t₀ x) 1 volume =
      ENNReal.ofReal ((13 / 10) * |inflectionShockSpeed * t - inflectionShockSpeed * t₀|) := by
  let a : ℝ := min (inflectionShockSpeed * t) (inflectionShockSpeed * t₀)
  let b : ℝ := max (inflectionShockSpeed * t) (inflectionShockSpeed * t₀)
  have hm : AEStronglyMeasurable
      (fun x ↦ inflectionShockSol t x - inflectionShockSol t₀ x) volume :=
    ((boundedVariationOn_inflectionShockSol t).measurable.sub
      (boundedVariationOn_inflectionShockSol t₀).measurable).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  have hind : (fun x : ℝ ↦ ‖inflectionShockSol t x - inflectionShockSol t₀ x‖ₑ) =
      (Set.Ico a b).indicator (fun _ ↦ ENNReal.ofReal (13 / 10)) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, inflectionShockSol_apply, inflectionShockSol_apply]
    by_cases hmem : x ∈ Set.Ico a b
    · rw [Set.indicator_of_mem hmem]
      rcases le_total (inflectionShockSpeed * t) (inflectionShockSpeed * t₀) with hle | hle
      · have h1 : ¬ x < inflectionShockSpeed * t :=
          not_lt.mpr ((min_eq_left hle : a = _) ▸ hmem.1)
        have h2 : x < inflectionShockSpeed * t₀ := (max_eq_right hle : b = _) ▸ hmem.2
        simp only [h1, h2, ↓reduceIte]; norm_num
      · have h1 : x < inflectionShockSpeed * t := (max_eq_left hle : b = _) ▸ hmem.2
        have h2 : ¬ x < inflectionShockSpeed * t₀ :=
          not_lt.mpr ((min_eq_right hle : a = _) ▸ hmem.1)
        simp only [h1, h2, ↓reduceIte]; norm_num
    · rw [Set.indicator_of_notMem hmem]
      by_cases hxa : x < a
      · have h1 : x < inflectionShockSpeed * t := hxa.trans_le (min_le_left _ _)
        have h2 : x < inflectionShockSpeed * t₀ := hxa.trans_le (min_le_right _ _)
        simp [h1, h2]
      · have hbx : b ≤ x := not_lt.mp fun hxb ↦ hmem ⟨not_lt.mp hxa, hxb⟩
        have h1 : ¬ x < inflectionShockSpeed * t := not_lt.mpr ((le_max_left _ _).trans hbx)
        have h2 : ¬ x < inflectionShockSpeed * t₀ := not_lt.mpr ((le_max_right _ _).trans hbx)
        simp [h1, h2]
  rw [hind, lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by norm_num)]
  have hba : b - a = |inflectionShockSpeed * t - inflectionShockSpeed * t₀| := by
    dsimp only [a, b]
    rcases le_total (inflectionShockSpeed * t) (inflectionShockSpeed * t₀) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [hba]

/-- $C([0, +\infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ trace continuity of `inflectionShockSol` on
any measurable subset `K ⊆ ℝ` at every `t₀ ∈ ℝ`. -/
theorem tendsto_l1_inflectionShockSol (K : Set ℝ) (t₀ : ℝ) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ inflectionShockSol t x - inflectionShockSol t₀ x) 1
      (volume.restrict K)) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
  have hupper : Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal
        ((13 / 10) * |inflectionShockSpeed * t - inflectionShockSpeed * t₀|))
      (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ ENNReal.ofReal
        ((13 / 10) * |inflectionShockSpeed * t - inflectionShockSpeed * t₀|)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have ht := (hc.continuousWithinAt (s := Set.Ici 0) (x := t₀)).tendsto
    simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
    fun t ↦ ?_
  calc eLpNorm (fun x ↦ inflectionShockSol t x - inflectionShockSol t₀ x) 1 (volume.restrict K)
      ≤ eLpNorm (fun x ↦ inflectionShockSol t x - inflectionShockSol t₀ x) 1 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ENNReal.ofReal ((13 / 10) * |inflectionShockSpeed * t - inflectionShockSpeed * t₀|) :=
        eLpNorm_inflectionShockSol_sub_one t t₀

/-- `inflectionShockSol` is a genuine distributional weak Cauchy solution of
`∂ₜ ρ + ∂ₓ(ρ * inflectionTrafficVelocity(ρ)) = 0` with initial datum `inflectionInitDensity`. -/
theorem isWeakCauchySolution1D_inflectionShockSol :
    IsWeakCauchySolution1D (trafficFlux inflectionTrafficVelocity) inflectionInitDensity
      inflectionShockSol := by
  rw [isWeakCauchySolution1D_iff]
  have hloc_u : LocallyIntegrableOn (Function.uncurry inflectionShockSol)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
    have hm : MemLp (Function.uncurry inflectionShockSol) ∞ volume := by
      refine memLp_top_of_bound measurable_uncurry_inflectionShockSol.aestronglyMeasurable 3
        (Eventually.of_forall fun p ↦ ?_)
      have h := inflectionShockSol_mem_Icc_jam p.1 p.2
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
    exact (hm.locallyIntegrable le_top).locallyIntegrableOn _
  have hloc_f : LocallyIntegrableOn
      (trafficFlux inflectionTrafficVelocity ∘ Function.uncurry inflectionShockSol)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
    have hf_cont : Continuous (trafficFlux inflectionTrafficVelocity) :=
      (contDiff_trafficFlux_of_contDiff
        (contDiff_inflectionTrafficVelocity (n := 1))).continuous
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      hf_cont.continuousOn
    have hm : MemLp
        (trafficFlux inflectionTrafficVelocity ∘ Function.uncurry inflectionShockSol) ∞ volume :=
      memLp_top_of_bound
        (hf_cont.measurable.comp measurable_uncurry_inflectionShockSol).aestronglyMeasurable
        (max Mf 0) (Eventually.of_forall fun p ↦
          (hMf _ (inflectionShockSol_mem_Icc_jam p.1 p.2)).trans (le_max_left Mf 0))
    exact (hm.locallyIntegrable le_top).locallyIntegrableOn _
  refine ⟨hloc_u, hloc_f, fun φ hφ hsupp ↦ ?_⟩
  have hrh : inflectionShockSpeed * ((29 / 10 : ℝ) - 8 / 5) -
      (trafficFlux inflectionTrafficVelocity (29 / 10) -
        trafficFlux inflectionTrafficVelocity (8 / 5)) = 0 := by
    rw [inflectionShockSpeed_eq]
    norm_num [trafficFlux_apply, inflectionTrafficVelocity_apply]
  have hpair := traveling_jump_cauchy_pairing_eq inflectionShockSpeed (8 / 5) (29 / 10)
    id (trafficFlux inflectionTrafficVelocity) hφ hsupp
  simp only [id_eq] at hpair
  rw [hrh, mul_zero] at hpair
  simpa [inflectionInitDensity_apply, inflectionShockSol_apply] using hpair

/-- Closed polynomial evaluation of `quadraticTrafficEntropyFlux inflectionTrafficVelocity`:
`ψ(ρ) = (3 / 4) * ρ ^ 4 - (14 / 3) * ρ ^ 3 + 6 * ρ ^ 2`. -/
theorem quadraticTrafficEntropyFlux_inflectionTrafficVelocity_eq (ρ : ℝ) :
    quadraticTrafficEntropyFlux inflectionTrafficVelocity ρ =
      (3 / 4) * ρ ^ 4 - (14 / 3) * ρ ^ 3 + 6 * ρ ^ 2 := by
  rw [quadraticTrafficEntropyFlux_apply]
  let P : ℝ → ℝ := fun s ↦ (3 / 4) * s ^ 4 - (14 / 3) * s ^ 3 + 6 * s ^ 2
  let p : ℝ → ℝ := fun s ↦ 3 * s ^ 3 - 14 * s ^ 2 + 12 * s
  have hcongr : (fun s : ℝ ↦ s * inflectionTrafficVelocity s +
      s ^ 2 * deriv inflectionTrafficVelocity s) = p := by
    ext s
    rw [inflectionTrafficVelocity_apply, (hasDerivAt_inflectionTrafficVelocity s).deriv]
    dsimp only [p]; ring
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) ρ, HasDerivAt P (p s) s := fun s _ ↦ by
    dsimp only [P, p]
    exact (((((hasDerivAt_pow 4 s).const_mul (3 / 4)).fun_sub
      ((hasDerivAt_pow 3 s).const_mul (14 / 3))).fun_add
      ((hasDerivAt_pow 2 s).const_mul 6))).congr_deriv (by dsimp; ring)
  have hc : Continuous p := by dsimp only [p]; fun_prop
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 ρ)]
  dsimp only [P]; ring

private lemma quadraticTrafficEntropy_jump_inflectionShock :
    inflectionShockSpeed *
        (quadraticTrafficEntropy (29 / 10) - quadraticTrafficEntropy (8 / 5)) -
      (quadraticTrafficEntropyFlux inflectionTrafficVelocity (29 / 10) -
        quadraticTrafficEntropyFlux inflectionTrafficVelocity (8 / 5)) = 2197 / 24000 := by
  rw [inflectionShockSpeed_eq, quadraticTrafficEntropy_apply, quadraticTrafficEntropy_apply,
    quadraticTrafficEntropyFlux_inflectionTrafficVelocity_eq,
    quadraticTrafficEntropyFlux_inflectionTrafficVelocity_eq]
  norm_num

/-- Single-entropy dissipation of `inflectionShockSol`: for every non-negative test function
`φ ∈ C_c^1(ℝ × ℝ)`, `inflectionShockSol` satisfies the boundary-inclusive distributional
entropy inequality for the strictly convex quadratic traffic entropy pair
`(quadraticTrafficEntropy, quadraticTrafficEntropyFlux inflectionTrafficVelocity)`. -/
theorem quadraticTrafficEntropy_dissipation_nonneg_inflectionShockSol {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (hnn : ∀ p, 0 ≤ φ p) :
    0 ≤ (∫ x : ℝ, quadraticTrafficEntropy (inflectionInitDensity x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (quadraticTrafficEntropy (inflectionShockSol p.1 p.2) *
            deriv (fun s ↦ φ (s, p.2)) p.1 +
          quadraticTrafficEntropyFlux inflectionTrafficVelocity (inflectionShockSol p.1 p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have hpair := traveling_jump_cauchy_pairing_eq inflectionShockSpeed (8 / 5) (29 / 10)
    quadraticTrafficEntropy (quadraticTrafficEntropyFlux inflectionTrafficVelocity) hφ hsupp
  rw [quadraticTrafficEntropy_jump_inflectionShock] at hpair
  have heq : (∫ x : ℝ, quadraticTrafficEntropy (inflectionInitDensity x) * φ (0, x)) +
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (quadraticTrafficEntropy (inflectionShockSol p.1 p.2) *
            deriv (fun s ↦ φ (s, p.2)) p.1 +
          quadraticTrafficEntropyFlux inflectionTrafficVelocity (inflectionShockSol p.1 p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2)) =
      (∫ t in Set.Ioi (0 : ℝ), φ (t, inflectionShockSpeed * t)) * (2197 / 24000) := by
    simpa [inflectionInitDensity_apply, inflectionShockSol_apply] using hpair
  rw [heq]
  exact mul_nonneg (integral_nonneg fun t ↦ hnn (t, inflectionShockSpeed * t)) (by norm_num)

/-- Strict interior quadratic entropy dissipation witness: there exists a non-negative smooth
test function `φ ∈ C_c^∞((0, +∞) × ℝ)` on which `inflectionShockSol` has strictly positive
distributional `(quadraticTrafficEntropy, quadraticTrafficEntropyFlux inflectionTrafficVelocity)`
dissipation. -/
theorem exists_quadraticTrafficEntropy_dissipation_pos_inflectionShockSol :
    ∃ φ : ℝ × ℝ → ℝ, IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ ∧
      0 < ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (quadraticTrafficEntropy (inflectionShockSol p.1 p.2) *
            deriv (fun s ↦ φ (s, p.2)) p.1 +
          quadraticTrafficEntropyFlux inflectionTrafficVelocity (inflectionShockSol p.1 p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) := by
  obtain ⟨φ, hφ, hpos⟩ := exists_isNonnegSmoothCompactTestOn_integral_ray_pos inflectionShockSpeed
  refine ⟨φ, hφ, ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hφ0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      lt_irrefl (0 : ℝ) (hφ.isSmoothCompactTestOn.tsupport_subset hm).1
  have hpair := traveling_jump_cauchy_pairing_eq inflectionShockSpeed (8 / 5) (29 / 10)
    quadraticTrafficEntropy (quadraticTrafficEntropyFlux inflectionTrafficVelocity) hφ1
    hφ.isSmoothCompactTestOn.hasCompactSupport
  rw [quadraticTrafficEntropy_jump_inflectionShock] at hpair
  have hint_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (quadraticTrafficEntropy (inflectionShockSol p.1 p.2) *
          deriv (fun s ↦ φ (s, p.2)) p.1 +
        quadraticTrafficEntropyFlux inflectionTrafficVelocity (inflectionShockSol p.1 p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) =
      (∫ t in Set.Ioi (0 : ℝ), φ (t, inflectionShockSpeed * t)) * (2197 / 24000) := by
    simpa [hφ0, inflectionShockSol_apply] using hpair
  rw [hint_eq]
  exact mul_pos hpos (by norm_num)

private lemma kruzkov_jump_inflectionShock_at_27_div_10 :
    inflectionShockSpeed * (|(29 / 10 : ℝ) - 27 / 10| - |(8 / 5 : ℝ) - 27 / 10|) -
      (kruzkovFlux (trafficFlux inflectionTrafficVelocity) (27 / 10) (29 / 10) -
        kruzkovFlux (trafficFlux inflectionTrafficVelocity) (27 / 10) (8 / 5)) = -11 / 125 := by
  rw [inflectionShockSpeed_eq, kruzkovFlux_apply, kruzkovFlux_apply]
  norm_num [trafficFlux_apply, inflectionTrafficVelocity_apply]

/-- Violation of Kružkov's interior entropy inequality on `(0, +∞) × ℝ` for `inflectionShockSol`
(refuted at `k = 27 / 10`). -/
theorem not_satisfiesKruzkovEntropy1DOn_inflectionShockSol :
    ¬ SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (trafficFlux inflectionTrafficVelocity) (Function.uncurry inflectionShockSol) := by
  intro hkruz
  obtain ⟨φ, hφ, hpos⟩ := exists_isNonnegSmoothCompactTestOn_integral_ray_pos inflectionShockSpeed
  have hineq := hkruz.entropy_ineq (27 / 10) hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hφ0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      lt_irrefl (0 : ℝ) (hφ.isSmoothCompactTestOn.tsupport_subset hm).1
  have hpair := traveling_jump_cauchy_pairing_eq inflectionShockSpeed (8 / 5) (29 / 10)
    (fun u ↦ |u - 27 / 10|)
    (kruzkovFlux (trafficFlux inflectionTrafficVelocity) (27 / 10)) hφ1
    hφ.isSmoothCompactTestOn.hasCompactSupport
  rw [kruzkov_jump_inflectionShock_at_27_div_10] at hpair
  have hint_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (|Function.uncurry inflectionShockSol p - 27 / 10| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux (trafficFlux inflectionTrafficVelocity) (27 / 10)
          (Function.uncurry inflectionShockSol p) * deriv (fun w ↦ φ (p.1, w)) p.2) =
      (∫ t in Set.Ioi (0 : ℝ), φ (t, inflectionShockSpeed * t)) * (-11 / 125) := by
    simpa [hφ0, Function.uncurry, inflectionShockSol_apply] using hpair
  rw [hint_eq] at hineq
  have hneg : (∫ t in Set.Ioi (0 : ℝ), φ (t, inflectionShockSpeed * t)) * (-11 / 125) < 0 :=
    mul_neg_of_pos_of_neg hpos (by norm_num)
  linarith

/-- `inflectionShockSol` is not a boundary-inclusive Kružkov entropy-admissible weak solution of
the local traffic Cauchy problem, despite being a genuine weak Cauchy solution that strictly
dissipates the quadratic traffic entropy pair `(η, ψ)`. -/
theorem not_isEntropyAdmissibleWeakSolution1D_inflectionShockSol :
    ¬ IsEntropyAdmissibleWeakSolution1D (trafficFlux inflectionTrafficVelocity)
      inflectionInitDensity inflectionShockSol := fun h ↦
  not_satisfiesKruzkovEntropy1DOn_inflectionShockSol h.satisfiesKruzkovEntropy1DOn

/-- `inflectionShockSol` is not a global 1D Kružkov entropy solution of the local traffic Cauchy
problem, despite satisfying every boundedness, BV, initial-trace, and $L^1_{\mathrm{loc}}$ trace
continuity requirement. -/
theorem not_isKruzkovEntropySolution1D_inflectionShockSol :
    ¬ IsKruzkovEntropySolution1D (trafficFlux inflectionTrafficVelocity)
      inflectionInitDensity inflectionShockSol := fun h ↦
  not_satisfiesKruzkovEntropy1DOn_inflectionShockSol h.satisfiesKruzkovEntropy1DOn

end InflectionCounterexample

end Papers.arxiv_2011_05430
