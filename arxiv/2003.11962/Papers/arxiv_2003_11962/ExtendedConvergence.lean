module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_11962.ExtendedStateSpace
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.MeasureTheory.Group.TranslationOverlap

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Irreducibility, Aperiodicity, and Ergodicity of Indirect-Reconstruction mM-MCMC

This module proves Theorem 1(ii)–(iii), total-variation ergodicity, global Harris recurrence, and
uniqueness of the stationary probability distribution for the extended-state-space indirect
reconstruction mM-MCMC kernel (`extendedMMKernel`, Section 4.2,
,
 of `arXiv:2003.11962v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_11962.extendedAcceptedDensity_pos`,
  `Papers.arxiv_2003_11962.oneStep_pos_extendedMMKernel`,
  `Papers.arxiv_2003_11962.isIrreducible_extendedMMKernel` (Theorem 1(ii)),
  `Papers.arxiv_2003_11962.isAperiodicGeneral_extendedMMKernel` (Theorem 1(iii)).
* `Papers.arxiv_2003_11962.tendsto_pow_markovOp_extendedMMKernel_zero` ($L^2(\eta)$ ergodicity),
  `Papers.arxiv_2003_11962.tendsto_tvDist_pow_extendedMMKernel_comp_zero`,
  `Papers.arxiv_2003_11962.tendsto_tvDist_pow_extendedMMKernel_apply_zero`,
  `Papers.arxiv_2003_11962.tendsto_tvDist_map_fst_pow_extendedMMKernel_gibbsMeasure`,
  `Papers.arxiv_2003_11962.isHarrisRecurrent_extendedMMKernel`,
  `Papers.arxiv_2003_11962.eq_extendedTargetMeasure_of_invariant_extendedMMKernel`,
  `Papers.arxiv_2003_11962.convergence_extendedMMKernel` (Theorem 1).

## Source correspondence

* `main2.tex`:
  * , Theorem 1 (,
    lines 404–460): `oneStep_pos_extendedMMKernel`, `isIrreducible_extendedMMKernel`,
    `isAperiodicGeneral_extendedMMKernel`, `tendsto_tvDist_pow_extendedMMKernel_comp_zero`,
    `tendsto_tvDist_pow_extendedMMKernel_apply_zero`,
    `eq_extendedTargetMeasure_of_invariant_extendedMMKernel`, `convergence_extendedMMKernel`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Strict Positivity, $\eta$-Irreducibility (Theorem 1(ii)), and Aperiodicity
  (Theorem 1(iii)) -/

section IrreducibilityAndAperiodicity

variable {d n : ℕ}

/-- Pointwise strict positivity of `extendedMicroAcceptProb` when $\beta > 0$, $\lambda > 0$,
`boltzmannWeight β V` is integrable, and $\bar{\mu}_0 > 0$ at $z$ and $z'$. -/
theorem extendedMicroAcceptProb_pos {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ} {z z' : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμz : 0 < μ₀Bar z) (hμz' : 0 < μ₀Bar z') :
    0 < extendedMicroAcceptProb β V ξ lam μ₀Bar z z' := by
  have hNz : 0 < indirectNormConst β V ξ lam z := indirectNormConst_pos hβ hlam hV hξ hInt z
  have hNz' : 0 < indirectNormConst β V ξ lam z' := indirectNormConst_pos hβ hlam hV hξ hInt z'
  have hmin : 0 < min (ENNReal.ofReal (indirectNormConst β V ξ lam z) * ENNReal.ofReal (μ₀Bar z'))
      (ENNReal.ofReal (indirectNormConst β V ξ lam z') * ENNReal.ofReal (μ₀Bar z)) :=
    lt_min (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hNz).ne' (ENNReal.ofReal_pos.mpr hμz').ne')
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hNz').ne' (ENNReal.ofReal_pos.mpr hμz).ne')
  rw [← ProbabilityTheory.mul_delayedAcceptanceProb_eq_min
    (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
    (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst β V ξ lam u))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← extendedMicroAcceptProb_apply] at hmin
  exact pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hmin; exact lt_irrefl 0 hmin

/-- Pointwise strict positivity of `coarseAcceptProb` when $\bar{\mu}_0$ and $q_0$ are positive at
$(z, z')$ and $(z', z)$. -/
theorem coarseAcceptProb_pos {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z z' : EuclideanSpace ℝ (Fin n)} (hμz : 0 < μ₀Bar z) (hμz' : 0 < μ₀Bar z')
    (hq1 : 0 < q₀ z z') (hq2 : 0 < q₀ z' z) :
    0 < coarseAcceptProb μ₀Bar q₀ z z' := by
  have hmin : 0 < min (ENNReal.ofReal (μ₀Bar z) * ENNReal.ofReal (q₀ z z'))
      (ENNReal.ofReal (μ₀Bar z') * ENNReal.ofReal (q₀ z' z)) :=
    lt_min (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hμz).ne' (ENNReal.ofReal_pos.mpr hq1).ne')
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hμz').ne' (ENNReal.ofReal_pos.mpr hq2).ne')
  rw [← ProbabilityTheory.mul_mhAcceptProb_eq_min
    (π := fun u ↦ ENNReal.ofReal (μ₀Bar u)) (q := fun u v ↦ ENNReal.ofReal (q₀ u v))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← coarseAcceptProb_def] at hmin
  exact pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hmin; exact lt_irrefl 0 hmin

/-- Strict positivity of `extendedAcceptedDensity` everywhere on
$(\mathbb{R}^d \times \mathbb{R}^n)^2$ under positive $\bar{\mu}_0$ and $q_0$. -/
theorem extendedAcceptedDensity_pos {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (w w' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    0 < extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' := by
  rw [extendedAcceptedDensity_apply]
  exact ENNReal.mul_pos
    (ENNReal.mul_pos
      (ENNReal.mul_pos
        (extendedMicroAcceptProb_pos hβ hlam hV hξ hInt (hμ_pos w.2) (hμ_pos w'.2)).ne'
        (ENNReal.ofReal_pos.mpr (indirectReconstructPDF_pos hβ hlam hV hξ hInt w'.2 w'.1)).ne').ne'
      (coarseAcceptProb_pos (hμ_pos w.2) (hμ_pos w'.2) (hq_pos w.2 w'.2)
        (hq_pos w'.2 w.2)).ne').ne'
    (ENNReal.ofReal_pos.mpr (hq_pos w.2 w'.2)).ne'

/-- At every extended state $w = (x, z)$, `extendedRejectionProb` is strictly less than $1$. -/
theorem extendedRejectionProb_lt_one {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    extendedRejectionProb β V ξ lam μ₀Bar q₀ w < 1 := by
  have hm : Measurable (extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w) :=
    (measurable_uncurry_extendedAcceptedDensity (mul_pos hβ hlam).le hV hξ hInt hμ
      hq).of_uncurry_left
  have hsupp : Function.support (extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w) = univ :=
    eq_univ_of_forall fun w' ↦
      (extendedAcceptedDensity_pos hβ hlam hV hξ hInt hμ_pos hq_pos w w').ne'
  rw [extendedRejectionProb_apply]
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (pos_iff_ne_zero.mp ?_)
  rw [lintegral_pos_iff_support hm, hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne (volume.prod volume))

/-- For any measurable $A \subseteq \mathbb{R}^d \times \mathbb{R}^n$, `extendedTargetMeasure` gives
positive mass to $A$ if and only if product Lebesgue measure gives positive mass to $A$. -/
theorem extendedTargetMeasure_pos_iff {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    {A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    0 < extendedTargetMeasure β V ξ lam A ↔ 0 < (volume.prod volume) A := by
  have hsupp : Function.support (fun w ↦ ENNReal.ofReal (extendedTargetPDF β V ξ lam w)) = univ :=
    eq_univ_of_forall fun w ↦ (ENNReal.ofReal_pos.mpr (extendedTargetPDF_pos hβ hlam hInt w)).ne'
  rw [extendedTargetMeasure_def, withDensity_apply _ hA,
    lintegral_pos_iff_support (measurable_extendedTargetPDF hV hξ).ennreal_ofReal,
    hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Mutual absolute continuity between product Lebesgue measure and `extendedTargetMeasure`. -/
theorem prod_absolutelyContinuous_extendedTargetMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    (volume.prod volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) ≪
      extendedTargetMeasure β V ξ lam :=
  Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ by
    by_contra hpos
    exact ((extendedTargetMeasure_pos_iff hβ hlam hV hξ hInt hA).mpr
      (pos_iff_ne_zero.mpr hpos)).ne' h0

/-- Off-diagonal lower bound $\mathcal{K}_{\mathrm{mM}}^*(A \mid w) \ge \int_{A \setminus \{w\}}
k_{\mathrm{acc}}(w' \mid w)\,\mathrm{d}w'$ from the proof of Theorem 1(ii) (line 450). -/
theorem setLIntegral_diff_singleton_le_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβlam : 0 ≤ β * lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    (∫⁻ w' in A \ {w}, extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume)) ≤
      extendedMMKernel β V ξ lam μ₀Bar q₀ w A := by
  rw [extendedMMKernel_apply' hβlam hV hξ hInt hμ hq w hA]
  exact (lintegral_mono_set sdiff_subset).trans le_self_add

/-- One-step positivity in Theorem 1(ii) (lines 447–452): for every measurable $A$ with
$\eta(A) > 0$ and every state $w = (x, z)$, $\mathcal{K}_{\mathrm{mM}}^*(A \mid w) > 0$. -/
theorem oneStep_pos_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    {A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hηA : 0 < extendedTargetMeasure β V ξ lam A)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    0 < extendedMMKernel β V ξ lam μ₀Bar q₀ w A := by
  have hm : Measurable (extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w) :=
    (measurable_uncurry_extendedAcceptedDensity (mul_pos hβ hlam).le hV hξ hInt hμ
      hq).of_uncurry_left
  have hvolA : 0 < (volume.prod volume) A :=
    (extendedTargetMeasure_pos_iff hβ hlam hV hξ hInt hA).mp hηA
  have hsupp : Function.support (extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w) = univ :=
    eq_univ_of_forall fun w' ↦
      (extendedAcceptedDensity_pos hβ hlam hV hξ hInt hμ_pos hq_pos w w').ne'
  rw [extendedMMKernel_apply' (mul_pos hβ hlam).le hV hξ hInt hμ hq w hA]
  refine lt_of_lt_of_le ?_ le_self_add
  rw [lintegral_pos_iff_support hm, hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact hvolA

/-- **Theorem 1(ii)**: `extendedMMKernel` is $\eta$-irreducible (`Kernel.IsIrreducible`). -/
theorem isIrreducible_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1) :
    Kernel.IsIrreducible (extendedTargetMeasure β V ξ lam)
      (extendedMMKernel β V ξ lam μ₀Bar q₀) := by
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  rw [Kernel.isIrreducible_iff_lintegral_visitCount_pos]
  intro A hA hηA w
  rw [Kernel.lintegral_visitCount_dirac _ w hA]
  refine lt_of_lt_of_le (oneStep_pos_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hA
    hηA w) ?_
  exact le_trans (by rw [zero_add, pow_one])
    (le_tsum (fun n : ℕ ↦ (extendedMMKernel β V ξ lam μ₀Bar q₀ ^ (n + 1)) w A) 0)

/-- **Theorem 1(iii)**: `extendedMMKernel` is aperiodic (`Kernel.IsAperiodicGeneral`) for every
strictly positive macroscopic proposal density $q_0$ and target proxy $\bar{\mu}_0$. -/
theorem isAperiodicGeneral_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1) :
    (extendedMMKernel β V ξ lam μ₀Bar q₀).IsAperiodicGeneral := by
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  set κ := extendedMMKernel β V ξ lam μ₀Bar q₀
  rw [Kernel.isAperiodicGeneral_iff, Kernel.isPeriodic_iff]
  rintro ⟨m, hm, S, hS_meas, hS_ne, hS_disj, hstep⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨(1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i₀, i₁] at hv
    exact Nat.zero_ne_one hv
  have hi₁₂ : i₁ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i₁, i₂] at hv
    by_cases hm2 : m = 2
    · subst hm2; norm_num at hv
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  obtain ⟨w₀, hw₀⟩ := hS_ne i₀
  obtain ⟨w₁, hw₁⟩ := hS_ne i₁
  have h12 : κ w₁ (S i₂) = 1 := hstep i₁ w₁ hw₁
  have h11_zero : κ w₁ (S i₁) = 0 := by
    have hunion : κ w₁ (S i₁) + κ w₁ (S i₂) ≤ 1 := by
      rw [← measure_union (hS_disj hi₁₂) (hS_meas i₂)]
      exact prob_le_one
    rw [h12] at hunion
    exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
      (by simpa using hunion))
  have hη_zero : extendedTargetMeasure β V ξ lam (S i₁) = 0 := by
    by_contra hne
    exact (oneStep_pos_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos (hS_meas i₁)
      (pos_iff_ne_zero.mpr hne) w₁).ne' h11_zero
  have hvol_zero : (volume.prod volume) (S i₁) = 0 := by
    by_contra hne
    exact ((extendedTargetMeasure_pos_iff hβ hlam hV hξ hInt (hS_meas i₁)).mpr
      (pos_iff_ne_zero.mpr hne)).ne' hη_zero
  have hw₀_not : w₀ ∉ S i₁ := Disjoint.notMem_of_mem_left (hS_disj hi₀₁) hw₀
  have h01_zero : κ w₀ (S i₁) = 0 := by
    rw [extendedMMKernel_apply' (mul_pos hβ hlam).le hV hξ hInt hμ hq w₀ (hS_meas i₁),
      Measure.restrict_eq_zero.mpr hvol_zero, lintegral_zero_measure,
      indicator_of_notMem hw₀_not, zero_mul, add_zero]
  have hi₀_succ : (⟨(i₀.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₁ := by
    ext; dsimp only [i₀, i₁]; exact Nat.mod_eq_of_lt hm
  have h01_one : κ w₀ (S i₁) = 1 := hi₀_succ ▸ hstep i₀ w₀ hw₀
  exact zero_ne_one (h01_zero.symm.trans h01_one)

end IrreducibilityAndAperiodicity

/-! ### Part 2: $L^2(\eta)$ Spectral Ergodicity, Total-Variation Convergence, Harris Recurrence,
  and Uniqueness of Stationary Distribution -/

section ErgodicityAndUniqueness

variable {d n : ℕ}

private lemma inner_pow_markovOp_eq_local {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (k : ℕ) (u v : Lp ℝ 2 π) :
    ⟪((ProbabilityTheory.markovOp κ hrev.invariant) ^ k) u, v⟫ =
      ⟪u, ((ProbabilityTheory.markovOp κ hrev.invariant) ^ k) v⟫ := by
  induction k generalizing u v with
  | zero => simp
  | succ j ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    rw [ProbabilityTheory.inner_markovOp_eq hrev, ih, ← mul_apply_eq_comp, ← pow_succ]

private lemma integrable_toReal_rnDeriv_local {E : Type*} [MeasurableSpace E]
    (ν π : Measure E) [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (ν.rnDeriv π x).toReal) π :=
  Measure.integrable_toReal_rnDeriv

private lemma tvDist_pow_comp_le_trunc_add_norm_local {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {ν : Measure E} [IsProbabilityMeasure ν] (hν : ν ≪ π) (m k : ℕ)
    (hgm_lp : MemLp (fun x ↦ min ((ν.rnDeriv π x).toReal) (m : ℝ)) 2 π) :
    let g : E → ℝ := fun x ↦ (ν.rnDeriv π x).toReal
    let gm : E → ℝ := fun x ↦ min (g x) (m : ℝ)
    let c : ℝ := ∫ x, gm x ∂π
    tvDist ((κ ^ k : Kernel E E) ∘ₘ ν) π ≤ 2 * ((∫ x, (g x - gm x) ∂π) +
      ‖((ProbabilityTheory.markovOp κ hrev.invariant) ^ k)
        (hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c))‖) := by
  intro g gm c
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν π).ennreal_toReal
  have hg_int : Integrable g π := Measure.integrable_toReal_rnDeriv
  have hc_le : c ≤ 1 := by
    rw [show (1 : ℝ) = ∫ x, g x ∂π by
      simpa [Measure.real] using (Measure.setIntegral_toReal_rnDeriv hν (s := univ)).symm]
    exact integral_mono (hgm_lp.integrable one_le_two) hg_int fun _ ↦ min_le_left _ _
  let f₀ : Lp ℝ 2 π := hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c)
  have hnn : 0 ≤ (∫ x, (g x - gm x) ∂π) +
      ‖((ProbabilityTheory.markovOp κ hrev.invariant) ^ k) f₀‖ :=
    add_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (min_le_left _ _)) (norm_nonneg _)
  have hetv : etvDist ((κ ^ k : Kernel E E) ∘ₘ ν) π ≤ 2 * ENNReal.ofReal
      ((∫ x, (g x - gm x) ∂π) + ‖((ProbabilityTheory.markovOp κ hrev.invariant) ^ k) f₀‖) := by
    rw [MeasureTheory.etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]; intro A hA
    let hA_fn : E → ℝ := fun x ↦ ((κ ^ k) x A).toReal
    have hhA1 : ∀ x, hA_fn x ≤ 1 := fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hmul : ∀ {w : E → ℝ}, Measurable w → Integrable w π →
        Integrable (fun x ↦ w x * hA_fn x) π := fun hw hi ↦
      hi.norm.mono' (hw.mul ((κ ^ k).measurable_coe hA).ennreal_toReal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right (abs_nonneg _) (hhA1 x))
    have hint_hA : Integrable hA_fn π :=
      (hmul measurable_const (integrable_const 1)).congr (ae_of_all _ fun _ ↦ one_mul _)
    have hL : (((κ ^ k : Kernel E E) ∘ₘ ν) A).toReal = ∫ x, g x * hA_fn x ∂π := by
      conv_lhs => rw [← ν.withDensity_rnDeriv_eq π hν]
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_withDensity_eq_lintegral_mul π (Measure.measurable_rnDeriv ν π)
          ((κ ^ k).measurable_coe hA),
        ← integral_toReal
          ((Measure.measurable_rnDeriv ν π).mul ((κ ^ k).measurable_coe hA)).aemeasurable
          ((Measure.rnDeriv_lt_top ν π).mono fun _ hx ↦ ENNReal.mul_lt_top hx (measure_lt_top _ _))]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_mul)
    have hR : (π A).toReal = ∫ x, hA_fn x ∂π := by
      conv_lhs => rw [← (hrev.invariant.pow k).def]
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        ← integral_toReal ((κ ^ k).measurable_coe hA).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    let indA : E → ℝ := A.indicator (fun _ ↦ 1)
    have hindA_bd : ∀ᵐ x ∂π, ‖indA x‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [indA, hx]
    have hindA_lp : MemLp indA 2 π :=
      MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1 hindA_bd
    have hnorm_ind : ‖hindA_lp.toLp indA‖ ≤ 1 := by
      rw [Lp.norm_toLp]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (by
        simpa using eLpNorm_le_of_ae_bound (p := 2) hindA_lp.aestronglyMeasurable hindA_bd)
    have hinner : ∫ x, (gm x - c) * hA_fn x ∂π =
        ⟪((ProbabilityTheory.markovOp κ hrev.invariant) ^ k) f₀, hindA_lp.toLp indA⟫ := by
      rw [inner_pow_markovOp_eq_local hrev, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hgm_lp.toLp gm) _, MemLp.coeFn_toLp hgm_lp,
        MemLp.coeFn_toLp (memLp_const c),
        ProbabilityTheory.markovOp_pow_coeFn hrev.invariant k (hindA_lp.toLp indA),
        Measure.ae_ae_of_ae_comp (by
          rw [(hrev.invariant.pow k).def]; exact MemLp.coeFn_toLp hindA_lp)]
        with x hsub h1 h2 hpow hcongr
      rw [hsub, Pi.sub_apply, h1, h2, hpow, integral_congr_ae hcongr, integral_indicator hA,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hint_sub : Integrable (fun x ↦ g x - gm x) π := hg_int.sub (hgm_lp.integrable one_le_two)
    have hint_gm : Integrable (fun x ↦ (gm x - c) * hA_fn x) π :=
      hmul ((hg_meas.min measurable_const).sub measurable_const)
        ((hgm_lp.integrable one_le_two).sub (integrable_const c))
    have h1 : (∫ x, g x * hA_fn x ∂π) - ∫ x, hA_fn x ∂π ≤
        (∫ x, (g x - gm x) ∂π) + ∫ x, (gm x - c) * hA_fn x ∂π := by
      rw [← integral_sub (hmul hg_meas hg_int) hint_hA, ← integral_add hint_sub hint_gm]
      exact integral_mono ((hmul hg_meas hg_int).sub hint_hA) (hint_sub.add hint_gm) fun x ↦ by
        dsimp only
        have := mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left (g x) m)) (hhA1 x)
        have := mul_nonpos_of_nonpos_of_nonneg (show c - 1 ≤ 0 by linarith)
          (ENNReal.toReal_nonneg (a := (κ ^ k) x A))
        linarith
    have hcs := (real_inner_le_norm (((ProbabilityTheory.markovOp κ hrev.invariant) ^ k) f₀)
      (hindA_lp.toLp indA)).trans
      ((mul_le_mul_of_nonneg_left hnorm_ind (norm_nonneg _)).trans_eq (mul_one _))
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ A), ← ENNReal.ofReal_toReal (measure_ne_top π A),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal (by rw [hL, hR]; linarith [hinner ▸ h1])
  rw [tvDist]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv

/-- Product Lebesgue domination by the one-step joint transition law $\eta \otimes_m
\mathcal{K}_{\mathrm{mM}}^*$. -/
theorem prod_absolutelyContinuous_compProd_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1) :
    let μW : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) := volume.prod volume
    μW.prod μW ≪
      extendedTargetMeasure β V ξ lam ⊗ₘ extendedMMKernel β V ξ lam μ₀Bar q₀ := by
  intro μW
  have : IsProbabilityMeasure (extendedTargetMeasure β V ξ lam) :=
    isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  let W := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)
  let πE (w : W) := ENNReal.ofReal (extendedTargetPDF β V ξ lam w)
  let acc := extendedAcceptedDensity β V ξ lam μ₀Bar q₀
  have hπE : Measurable πE := (measurable_extendedTargetPDF hV hξ).ennreal_ofReal
  have hacc := measurable_uncurry_extendedAcceptedDensity (mul_pos hβ hlam).le hV hξ hInt hμ hq
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [Measure.compProd_apply hS, extendedTargetMeasure_def,
    lintegral_withDensity_eq_lintegral_mul μW hπE
      (Kernel.measurable_kernel_prodMk_left hS)] at h0
  let g : W × W → ℝ≥0∞ := fun p ↦ πE p.1 * acc p.1 p.2
  have hg_meas : Measurable g := (hπE.comp measurable_fst).mul hacc
  have hle : ∫⁻ p in S, g p ∂(μW.prod μW) ≤
      ∫⁻ w, πE w * extendedMMKernel β V ξ lam μ₀Bar q₀ w (Prod.mk w ⁻¹' S) ∂μW := by
    rw [← lintegral_indicator hS, lintegral_prod _ (hg_meas.indicator hS).aemeasurable]
    refine lintegral_mono fun w ↦ ?_
    have hSw : MeasurableSet (Prod.mk w ⁻¹' S) := hS.preimage measurable_prodMk_left
    have h1 : ∫⁻ w', S.indicator g (w, w') ∂μW =
        πE w * ∫⁻ w' in Prod.mk w ⁻¹' S, acc w w' ∂μW := by
      rw [← lintegral_const_mul (πE w) hacc.of_uncurry_left, ← lintegral_indicator hSw]
      refine lintegral_congr fun w' ↦ ?_
      by_cases hw' : (w, w') ∈ S
      · rw [indicator_of_mem hw', indicator_of_mem (mem_preimage.mpr hw')]
      · simp [hw']
    rw [h1]
    refine mul_le_mul_right ?_ (πE w)
    rw [extendedMMKernel_apply' (mul_pos hβ hlam).le hV hξ hInt hμ hq w hSw]
    exact le_self_add
  simpa [ae_iff] using ((setLIntegral_eq_zero_iff hS hg_meas).mp
    (le_antisymm (hle.trans_eq h0) bot_le)).mono fun p hp hpS ↦
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (extendedTargetPDF_pos hβ hlam hInt p.1)).ne'
        (extendedAcceptedDensity_pos hβ hlam hV hξ hInt hμ_pos hq_pos p.1 p.2).ne').ne' (hp hpS)

/-- **$L^2(\eta)$ ergodicity** of `extendedMMKernel` on mean-zero observables $f \in L^2(\eta)$. -/
theorem tendsto_pow_markovOp_extendedMMKernel_zero {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    {f : Lp ℝ 2 (extendedTargetMeasure β V ξ lam)}
    (hf0 : ∫ w, f w ∂(extendedTargetMeasure β V ξ lam) = 0) :
    Tendsto (fun k : ℕ ↦ ((@ProbabilityTheory.markovOp _ _
      (extendedMMKernel β V ξ lam μ₀Bar q₀)
      (isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le)
      (extendedTargetMeasure β V ξ lam)
      (isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt)
      (invariant_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_le)) ^ k) f)
      atTop (𝓝 0) := by
  let W := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)
  let μW : Measure W := volume.prod volume
  set η := extendedTargetMeasure β V ξ lam
  set κ := extendedMMKernel β V ξ lam μ₀Bar q₀
  have : IsProbabilityMeasure η := isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt
  have : IsMarkovKernel κ := isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  have hrev := isReversible_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos
  have hdom := prod_absolutelyContinuous_compProd_extendedMMKernel hβ hlam hV hξ hInt hμ hq
    hμ_pos hq_pos hq_le
  have hη_ac : η ≪ μW := by
    change extendedTargetMeasure β V ξ lam ≪ μW
    rw [extendedTargetMeasure_def]
    exact withDensity_absolutelyContinuous μW _
  have hsnd : (η ⊗ₘ κ).map Prod.snd = η := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, ← Measure.snd_apply hs, Measure.snd_compProd,
      hrev.invariant.def]
  have hex : ∀ {P : W → Prop}, (∀ᵐ w ∂μW, P w) → ∃ w, P w := fun hP ↦ by
    by_contra h; push Not at h
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne μW) (by simpa [ae_iff, h] using hP)
  have hsub_ae (g : Lp ℝ 2 η) (h0 : ∫ z, (g z.2 - g z.1) ^ 2 ∂(η ⊗ₘ κ) = 0) :
      ∀ᵐ x ∂μW, ∀ᵐ y ∂μW, g y - g x = 0 := by
    have hg1 : MemLp (fun p : W × W ↦ g p.1) 2 (η ⊗ₘ κ) :=
      (Lp.memLp g).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd η κ⟩
    have hg2 : MemLp (fun p : W × W ↦ g p.2) 2 (η ⊗ₘ κ) :=
      (Lp.memLp g).comp_measurePreserving ⟨measurable_snd, hsnd⟩
    exact Measure.ae_ae_of_ae_prod (hdom.ae_eq (((integral_eq_zero_iff_of_nonneg
      (fun _ ↦ sq_nonneg _) (hg2.sub hg1).integrable_sq).mp h0).mono
        fun _ hz ↦ sq_eq_zero_iff.mp hz))
  have hadd_ae (g : Lp ℝ 2 η) (h0 : ∫ z, (g z.2 + g z.1) ^ 2 ∂(η ⊗ₘ κ) = 0) :
      ∀ᵐ x ∂μW, ∀ᵐ y ∂μW, g y + g x = 0 := by
    have hg1 : MemLp (fun p : W × W ↦ g p.1) 2 (η ⊗ₘ κ) :=
      (Lp.memLp g).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd η κ⟩
    have hg2 : MemLp (fun p : W × W ↦ g p.2) 2 (η ⊗ₘ κ) :=
      (Lp.memLp g).comp_measurePreserving ⟨measurable_snd, hsnd⟩
    exact Measure.ae_ae_of_ae_prod (hdom.ae_eq (((integral_eq_zero_iff_of_nonneg
      (fun _ ↦ sq_nonneg _) (hg2.add hg1).integrable_sq).mp h0).mono
        fun _ hz ↦ sq_eq_zero_iff.mp hz))
  let oneLp : Lp ℝ 2 η := (memLp_const (1 : ℝ)).toLp (fun _ : W ↦ (1 : ℝ))
  refine ProbabilityTheory.tendsto_pow_apply_zero_of_isSymmetric_of_norm_le_one
    (ProbabilityTheory.inner_markovOp_eq hrev)
    (ProbabilityTheory.norm_markovOp_le hrev.invariant)
    (K := Submodule.span ℝ {oneLp}) (fun g hg ↦ ?_) (fun g hg ↦ ?_) ?_
  · have h0 := ProbabilityTheory.integral_sq_sub_compProd_eq hrev g
    rw [hg, real_inner_self_eq_norm_sq] at h0
    obtain ⟨w₀, hw₀⟩ := hex (hsub_ae g (by linarith))
    rw [Submodule.mem_span_singleton]; refine ⟨g w₀, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul (g w₀) oneLp, MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
      hη_ac.ae_eq hw₀] with y hsm h1 hy
    simp only [Pi.smul_apply, smul_eq_mul] at hsm; rw [hsm, show oneLp y = 1 from h1]; linarith
  · have h0 := ProbabilityTheory.integral_sq_add_compProd_eq hrev g
    rw [hg, inner_neg_left, real_inner_self_eq_norm_sq] at h0
    have hae := hadd_ae g (by linarith)
    obtain ⟨w₀, hw₀⟩ := hex hae
    obtain ⟨w₁, hw₁_ae, hw₁_eq⟩ := hex (hae.and hw₀)
    obtain ⟨y₀, hy₀_1, hy₀_0⟩ := hex (hw₁_ae.and hw₀)
    refine Lp.ext ?_
    filter_upwards [hη_ac.ae_eq (hw₀.mono fun y hy ↦ show g y = 0 by linarith),
      Lp.coeFn_zero ℝ 2 η] with y hy hz
    rw [hy, hz, Pi.zero_apply]
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, L2.inner_def, ← hf0]
    exact integral_congr_ae ((MemLp.coeFn_toLp (memLp_const (1 : ℝ))).mono fun w hw ↦ by
      dsimp only; rw [show oneLp w = 1 from hw, RCLike.inner_apply, conj_trivial, one_mul])

/-- $m$-step rejection decomposition for `extendedMMKernel`: $(\mathcal{K}_{\mathrm{mM}}^{*\,m})
\circ_m \mu_{\mathrm{init}} = \mu_{\mathrm{init}}.\mathrm{withDensity}(r^m) + \nu_m$ with
$\nu_m \ll \eta$. -/
theorem exists_pow_extendedMMKernel_comp_eq_rejection_add_ac {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (μInit : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)),
      ((extendedMMKernel β V ξ lam μ₀Bar q₀ ^ m : Kernel _ _) ∘ₘ μInit) =
        μInit.withDensity (fun w ↦ extendedRejectionProb β V ξ lam μ₀Bar q₀ w ^ m) + ν ∧
        ν ≪ extendedTargetMeasure β V ξ lam := by
  let W := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)
  let μW : Measure W := volume.prod volume
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  have hacc := measurable_uncurry_extendedAcceptedDensity hβlam hV hξ hInt hμ hq
  let r := extendedRejectionProb β V ξ lam μ₀Bar q₀
  have hr_meas : Measurable r := by
    have hsub : Measurable fun w : W ↦
        1 - ∫⁻ w', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂μW :=
      measurable_const.sub (hacc.lintegral_prod_right' (ν := μW))
    simpa only [r, extendedRejectionProb_def] using hsub
  let κ_acc : Kernel W W :=
    ProbabilityTheory.proposalDensityKernel μW (extendedAcceptedDensity β V ξ lam μ₀Bar q₀)
  let κ_rej : Kernel W W := Kernel.withDensity Kernel.id (fun w _ ↦ r w)
  have hμ_ac_η := prod_absolutelyContinuous_extendedTargetMeasure hβ hlam hV hξ hInt
  have hinv_η := invariant_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_le
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  have hrej_comp : ∀ α : Measure W, κ_rej ∘ₘ α = α.withDensity r := fun α ↦ by
    ext s hs
    rw [Measure.bind_apply hs κ_rej.aemeasurable, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.withDensity_apply _ (show Measurable (Function.uncurry fun u (_ : W) ↦ r u) from
        hr_meas.comp measurable_fst) w, Kernel.id_apply, withDensity_apply _ hs, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.dirac_apply' w hs]
    by_cases hw : w ∈ s <;> simp [hw]
  have hacc_ac : ∀ α : Measure W, κ_acc ∘ₘ α ≪ μW := fun α ↦
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.bind_apply hs κ_acc.aemeasurable]
      exact (lintegral_eq_zero_iff (κ_acc.measurable_coe hs)).mpr (ae_of_all _ fun w ↦ by
        dsimp only [κ_acc, Pi.zero_apply]
        rw [ProbabilityTheory.proposalDensityKernel_apply μW hacc w, withDensity_apply _ hs]
        simp [Measure.restrict_eq_zero.mpr h0])
  induction m with
  | zero => exact ⟨0, by simp [Kernel.one_def], Measure.AbsolutelyContinuous.zero _⟩
  | succ m ih =>
    obtain ⟨ν, hdecomp, hν_ac⟩ := ih
    set κ := extendedMMKernel β V ξ lam μ₀Bar q₀
    refine ⟨κ_acc ∘ₘ (μInit.withDensity (fun w ↦ r w ^ m)) + κ ∘ₘ ν, ?_,
      ((hacc_ac _).trans hμ_ac_η).add_left (hinv_η.def ▸ hν_ac.comp_right κ)⟩
    have h1 : κ ∘ₘ (μInit.withDensity (fun w ↦ r w ^ m)) =
        κ_acc ∘ₘ (μInit.withDensity (fun w ↦ r w ^ m)) +
          μInit.withDensity (fun w ↦ r w ^ (m + 1)) := by
      change extendedMMKernel β V ξ lam μ₀Bar q₀ ∘ₘ (μInit.withDensity fun w ↦ r w ^ m) = _
      rw [extendedMMKernel_def, Measure.add_comp, hrej_comp,
        ← withDensity_mul _ (hr_meas.pow_const m) hr_meas]
      congr 2; ext w; rw [Pi.mul_apply, pow_succ]
    rw [show κ ^ (m + 1) = κ ∘ₖ (κ ^ m) by
      rw [Nat.add_comm m 1, Kernel.pow_add κ 1 m, pow_one],
      ← Measure.comp_assoc, hdecomp, Measure.comp_add, h1]
    abel

private theorem tendsto_tvDist_pow_extendedMMKernel_comp_zero_of_ac {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    {ν : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν] (hν : ν ≪ extendedTargetMeasure β V ξ lam) :
    Tendsto (fun k : ℕ ↦ tvDist
      (((extendedMMKernel β V ξ lam μ₀Bar q₀) ^ k : Kernel _ _) ∘ₘ ν)
      (extendedTargetMeasure β V ξ lam)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (extendedTargetMeasure β V ξ lam) :=
    isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  set η := extendedTargetMeasure β V ξ lam
  have hrev := isReversible_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos
  let g := fun w ↦ (ν.rnDeriv η w).toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν η).ennreal_toReal
  rw [Metric.tendsto_atTop]; intro ε hε
  have htrunc : Tendsto (fun m : ℕ ↦ ∫ w, (g w - min (g w) (m : ℝ)) ∂η) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence g
      (F := fun m w ↦ g w - min (g w) (m : ℝ))
      (fun m ↦ (hg_meas.sub (hg_meas.min measurable_const)).aestronglyMeasurable)
      Measure.integrable_toReal_rnDeriv (fun m ↦ ae_of_all _ fun w ↦ by
        have hnn : 0 ≤ g w - min (g w) (m : ℝ) := sub_nonneg.mpr (min_le_left (g w) (m : ℝ))
        have hmin_nn : 0 ≤ min (g w) (m : ℝ) :=
          le_min (ENNReal.toReal_nonneg (a := ν.rnDeriv η w)) (Nat.cast_nonneg m)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        linarith)
      (ae_of_all _ fun w ↦ by
        obtain ⟨M, hM⟩ := exists_nat_ge (g w)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
        change 0 = g w - min (g w) (m : ℝ)
        rw [min_eq_left (hM.trans (Nat.cast_le.mpr hm)), sub_self])
    simpa only [integral_zero] using h
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htrunc (ε / 4) (by linarith)
  have hm' := hm m le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (min_le_left _ _))] at hm'
  let gm := fun w ↦ min (g w) (m : ℝ)
  have hgm_lp : MemLp gm 2 η := MemLp.of_bound (hg_meas.min measurable_const).aestronglyMeasurable
    m (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min ENNReal.toReal_nonneg (Nat.cast_nonneg m))]
      exact min_le_right _ _)
  set c : ℝ := ∫ w, gm w ∂η
  let f₀ : Lp ℝ 2 η := hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c)
  have hf₀_mean : ∫ w, f₀ w ∂η = 0 := by
    rw [integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub (hgm_lp.toLp gm) _, MemLp.coeFn_toLp hgm_lp,
          MemLp.coeFn_toLp (memLp_const c)] with w hsub h1 h2; rw [hsub, Pi.sub_apply, h1, h2]),
      integral_sub (hgm_lp.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul, sub_self]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_pow_markovOp_extendedMMKernel_zero hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le
      hf₀_mean)) (ε / 4) (by linarith)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hN_k := hN k hk
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg,
    abs_of_nonneg (norm_nonneg _)] at hN_k ⊢
  have := tvDist_pow_comp_le_trunc_add_norm_local hrev hν m k hgm_lp
  linarith

/-- **Total-variation ergodicity** of `extendedMMKernel` from every initial probability measure
`μInit` on $\mathbb{R}^d \times \mathbb{R}^n$. -/
theorem tendsto_tvDist_pow_extendedMMKernel_comp_zero {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (μInit : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μInit] :
    Tendsto (fun k : ℕ ↦ tvDist
      (((extendedMMKernel β V ξ lam μ₀Bar q₀) ^ k : Kernel _ _) ∘ₘ μInit)
      (extendedTargetMeasure β V ξ lam)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (extendedTargetMeasure β V ξ lam) :=
    isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  let W := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)
  let μW : Measure W := volume.prod volume
  set η := extendedTargetMeasure β V ξ lam
  set κ := extendedMMKernel β V ξ lam μ₀Bar q₀
  let r := extendedRejectionProb β V ξ lam μ₀Bar q₀
  have hacc := measurable_uncurry_extendedAcceptedDensity (mul_pos hβ hlam).le hV hξ hInt hμ hq
  have hr_meas : Measurable r := by
    have hsub : Measurable fun w : W ↦
        1 - ∫⁻ w', extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂μW :=
      measurable_const.sub (hacc.lintegral_prod_right' (ν := μW))
    simpa only [r, extendedRejectionProb_def] using hsub
  have hr_lt := extendedRejectionProb_lt_one hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos
  have hrej_tend : Tendsto (fun m : ℕ ↦ ∫⁻ w, r w ^ m ∂μInit) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (μ := μInit) (fun _ ↦ (1 : ℝ≥0∞))
      (fun m ↦ hr_meas.pow_const m) (fun _ ↦ ae_of_all _ fun w ↦ pow_le_one₀ bot_le (hr_lt w).le)
      (by simp) (ae_of_all _ fun w ↦ ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hr_lt w))
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ≥0∞ := ENNReal.ofReal (min (ε / 4) (1 / 2))
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hrej_tend).2 δ
    (ENNReal.ofReal_pos.mpr (lt_min (by linarith) (by norm_num))))
  obtain ⟨νm, hdecomp, hνm_ac⟩ :=
    exists_pow_extendedMMKernel_comp_eq_rejection_add_ac hβ hlam hV hξ hInt hμ hq hμ_pos hq_le
      μInit m
  set ρm : Measure W := μInit.withDensity (fun w ↦ r w ^ m)
  have hρm_univ : ρm univ < δ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hm m le_rfl
  have hsum : ρm univ + νm univ = 1 := by
    simpa [measure_univ] using (congrArg (fun M : Measure W ↦ M univ) hdecomp).symm
  have hνm_le : νm univ ≤ 1 := le_add_self.trans_eq hsum
  have hνm_ne : νm univ ≠ 0 := fun h0 ↦ by
    have h1 : ρm univ = 1 := by simpa [h0] using hsum
    exact (hρm_univ.trans_le ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      (by norm_num))).ne h1
  let νtilde : Measure W := (νm univ)⁻¹ • νm
  have : IsProbabilityMeasure νtilde := ⟨by
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hνm_ne (ne_top_of_le_ne_top ENNReal.one_ne_top hνm_le)]⟩
  have htv_m : tvDist ((κ ^ m : Kernel W W) ∘ₘ μInit) νtilde < ε / 2 := by
    have hetv : etvDist ((κ ^ m : Kernel W W) ∘ₘ μInit) νtilde ≤ 2 * ρm univ := by
      rw [MeasureTheory.etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]; intro A _
      rw [hdecomp, add_apply]
      refine (add_le_add (measure_mono (subset_univ A)) ?_).trans_eq (add_comm _ _)
      rw [smul_apply, smul_eq_mul]
      exact (one_mul _).symm.trans_le (mul_le_mul_left (ENNReal.one_le_inv.mpr hνm_le) _)
    have hlt : 2 * ρm univ < ENNReal.ofReal (ε / 2) :=
      (ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hρm_univ).trans_le
        ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) 2).trans_eq (by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring))
    simpa [ENNReal.toReal_ofReal (half_pos hε).le, tvDist] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hetv.trans_lt hlt)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_tvDist_pow_extendedMMKernel_comp_zero_of_ac hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos
      hq_le (ν := νtilde) (hνm_ac.smul_left (νm univ)⁻¹)) (ε / 2) (half_pos hε)
  refine ⟨m + K, fun k hk ↦ ?_⟩
  have hK_k := hK (k - m) (Nat.le_sub_of_add_le' hk)
  have htri : tvDist ((κ ^ k : Kernel W W) ∘ₘ μInit) η ≤
      tvDist ((κ ^ m : Kernel W W) ∘ₘ μInit) νtilde +
        tvDist ((κ ^ (k - m) : Kernel W W) ∘ₘ νtilde) η := by
    rw [show (κ ^ k : Kernel W W) ∘ₘ μInit =
        (κ ^ (k - m) : Kernel W W) ∘ₘ ((κ ^ m : Kernel W W) ∘ₘ μInit)
      by rw [Measure.comp_assoc, ← Kernel.pow_add, Nat.sub_add_cancel (by omega)]]
    exact (tvDist_triangle ..).trans (add_le_add_left
      (tvDist_comp_le (κ ^ (k - m) : Kernel W W) (measure_univ.trans measure_univ.symm)) _)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hK_k ⊢
  linarith

/-- **Deterministic-start total-variation convergence** of `extendedMMKernel` from any initial
extended state $w_0 = (x_0, z_0) \in \mathbb{R}^d \times \mathbb{R}^n$. -/
theorem tendsto_tvDist_pow_extendedMMKernel_apply_zero {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (w₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ tvDist
      (((extendedMMKernel β V ξ lam μ₀Bar q₀) ^ k : Kernel _ _) w₀)
      (extendedTargetMeasure β V ξ lam)) atTop (𝓝 0) :=
  (tendsto_tvDist_pow_extendedMMKernel_comp_zero hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le
    (Measure.dirac w₀)).congr fun _ ↦
      congrArg (tvDist · _) (Measure.dirac_bind (Kernel.measurable _) w₀)

/-- **Microscopic marginal ergodicity**: the $k$-step microscopic sample distribution converges in
total variation to `gibbsMeasure β V` from any initial extended probability distribution `μInit`. -/
theorem tendsto_tvDist_map_fst_pow_extendedMMKernel_gibbsMeasure {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (μInit : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μInit] :
    Tendsto (fun k : ℕ ↦ tvDist
      ((((extendedMMKernel β V ξ lam μ₀Bar q₀) ^ k : Kernel _ _) ∘ₘ μInit).map Prod.fst)
      (gibbsMeasure β V)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun k ↦ ?_)
    (tendsto_tvDist_pow_extendedMMKernel_comp_zero hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le
      μInit)
  rw [← fst_extendedTargetMeasure hβ hlam hV hξ hInt]
  exact MeasureTheory.tvDist_map_le measurable_fst _ _

/-- **Global Harris recurrence** of `extendedMMKernel` with respect to `extendedTargetMeasure`. -/
theorem isHarrisRecurrent_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1) :
    @Kernel.IsHarrisRecurrent _ _ (extendedMMKernel β V ξ lam μ₀Bar q₀)
      (isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le)
      (extendedTargetMeasure β V ξ lam) := by
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  have : IsProbabilityMeasure (extendedTargetMeasure β V ξ lam) :=
    isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt
  exact Kernel.isHarrisRecurrent_of_tendsto_tvDist
    (invariant_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_le)
    (tendsto_tvDist_pow_extendedMMKernel_apply_zero hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le)

/-- **Uniqueness of the stationary probability distribution** (Theorem 1, line 405): any invariant
probability measure $\pi$ of `extendedMMKernel` equals `extendedTargetMeasure β V ξ lam`. -/
theorem eq_extendedTargetMeasure_of_invariant_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure π]
    (hπ : (extendedMMKernel β V ξ lam μ₀Bar q₀).Invariant π) :
    π = extendedTargetMeasure β V ξ lam := by
  have : IsMarkovKernel (extendedMMKernel β V ξ lam μ₀Bar q₀) :=
    isMarkovKernel_extendedMMKernel hβ hlam hV hξ hInt hμ hq hq_le
  have : IsProbabilityMeasure (extendedTargetMeasure β V ξ lam) :=
    isProbabilityMeasure_extendedTargetMeasure hβ hlam hV hξ hInt
  exact (isHarrisRecurrent_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le
    ).eq_of_invariant (invariant_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_le) hπ

/-- **Theorem 1**: complete convergence theorem for
extended-state-space mM-MCMC with indirect reconstruction — detailed balance (i), unique stationary
probability distribution $\eta$, $\eta$-irreducibility (ii), aperiodicity (iii), and total-variation
ergodicity from every initial extended state. -/
theorem convergence_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hμ_pos : ∀ z, 0 < μ₀Bar z) (hq_pos : ∀ z z', 0 < q₀ z z')
    (hq_prob : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1) :
    let η := extendedTargetMeasure β V ξ lam
    let κ := extendedMMKernel β V ξ lam μ₀Bar q₀
    κ.IsReversible η ∧
      (∀ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
        [IsProbabilityMeasure π], κ.Invariant π ↔ π = η) ∧
      Kernel.IsIrreducible η κ ∧
      κ.IsAperiodicGeneral ∧
      ∀ w₀, Tendsto (fun k : ℕ ↦ tvDist ((κ ^ k : Kernel _ _) w₀) η) atTop (𝓝 0) := by
  have hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1 := fun z ↦ (hq_prob z).le
  refine ⟨isReversible_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos, ?_,
    isIrreducible_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le,
    isAperiodicGeneral_extendedMMKernel hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le,
    tendsto_tvDist_pow_extendedMMKernel_apply_zero hβ hlam hV hξ hInt hμ hq hμ_pos hq_pos hq_le⟩
  intro π _
  exact ⟨eq_extendedTargetMeasure_of_invariant_extendedMMKernel hβ hlam hV hξ hInt hμ hq
    hμ_pos hq_pos hq_le, fun h ↦ h ▸ invariant_extendedMMKernel hβ hlam hV hξ hInt hμ hq
      hμ_pos hq_le⟩

end ErgodicityAndUniqueness

end Papers.arxiv_2003_11962
