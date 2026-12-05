module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09324.MolecularPotentials
public import Papers.arxiv_2002_09324.MicroMacroKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Three-Atom Molecule Gibbs Measure, Free Energy, and mM-MCMC

This module formalizes Section 5.2 of `arXiv:2002.09324v1` together with shared coarse Gaussian
proposals and co-area helper lemmas reused by `ButaneSystem.lean`:

1. **Coarse proposals & co-area helpers**: `coarseGaussianProposal`, radial bond lower bound,
   half-space Hausdorff disintegration, and Theorem 1 ergodicity wrapper.
2. **Three-atom molecule (Section 5.2)**: `IsRegularReactionCoord threeAtomAngleRC`,
   `rcImage_threeAtomAngleRC`, normalizability of `gibbsMeasure β (threeAtomPotential ε)`,
   exact co-area marginal density and `freeEnergy = threeAtomFreeEnergy θ + const`, exact
   reconstruction `microAcceptProb = 1` vs perturbed `threeAtomApproxFreeEnergy2`,
   `threeAtomApproxFreeEnergy3`, and variance-doubled `threeAtomReconDensity2` (`< 1`), plus
   Theorem 1 `microMacroKernel` convergence instantiation.

## Main declarations

* `Papers.«arxiv-2002.09324».coarseGaussianProposal`,
  `Papers.«arxiv-2002.09324».threeAtomFiberConst`,
  `Papers.«arxiv-2002.09324».threeAtomReconDensity1`,
  `Papers.«arxiv-2002.09324».threeAtomReconDensity2`,
  `Papers.«arxiv-2002.09324».threeAtomCoarseTarget`,
  `Papers.«arxiv-2002.09324».isRegularReactionCoord_threeAtomAngleRC`,
  `Papers.«arxiv-2002.09324».rcImage_threeAtomAngleRC`,
  `Papers.«arxiv-2002.09324».isProbabilityMeasure_gibbsMeasure_threeAtomPotential`,
  `Papers.«arxiv-2002.09324».lintegral_gibbsUnnormDensity_threeAtomPotential_rcCoareaMeasure`,
  `Papers.«arxiv-2002.09324».rcMarginalDensity_threeAtomPotential`,
  `Papers.«arxiv-2002.09324».freeEnergy_threeAtomPotential`,
  `Papers.«arxiv-2002.09324».microAcceptProb_threeAtom_exact`,
  `Papers.«arxiv-2002.09324».exists_microAcceptProb_threeAtom_approxFreeEnergy2_lt_one`,
  `Papers.«arxiv-2002.09324».exists_microAcceptProb_threeAtom_approxFreeEnergy3_lt_one`,
  `Papers.«arxiv-2002.09324».exists_microAcceptProb_threeAtom_reconDensity2_lt_one`,
  `Papers.«arxiv-2002.09324».threeAtom_microMacroKernel_convergence`.

## Source correspondence

* `main.tex`:
  * `\label{subsec:threeatom}`, `\label{eq:threeatommacroinvariant}`,
    `\label{eq:threeatomreconstruction}`, `\label{eq:freeenergies}`, `\label{eq:reconstructions}`,
    `\label{eq:coarseproposalmoves}`, Tables 1–4 (lines 476–703).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2002_09324

/-! ### 1. Shared Coarse Proposals and Geometric/Ergodicity Helpers -/

section CoarseAndSharedHelpers

/-- One-dimensional Gaussian transition density on `EuclideanSpace ℝ (Fin 1)` with mean `drift z_0`
and variance `σSq > 0`, modeling both Euler–Maruyama overdamped Langevin proposals
(`drift θ = θ - Δt * A'(θ)`, `σSq = 2 * β⁻¹ * Δt`) and pure Brownian coarse proposals
(`drift θ = θ`, `σSq = 2 * β⁻¹ * Δt`) in `\label{eq:coarseproposalmoves}`. -/
def coarseGaussianProposal (σSq : ℝ) (drift : ℝ → ℝ)
    (z z' : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σSq))⁻¹ *
    Real.exp (-((z' 0 - drift (z 0)) ^ 2) / (2 * σSq)))

/-- Definitional unfold lemma for `coarseGaussianProposal`. -/
theorem coarseGaussianProposal_def (σSq : ℝ) (drift : ℝ → ℝ) :
    coarseGaussianProposal σSq drift = fun z z' ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σSq))⁻¹ *
        Real.exp (-((z' 0 - drift (z 0)) ^ 2) / (2 * σSq))) := by rfl

/-- Pointwise evaluation of `coarseGaussianProposal`. -/
@[simp, grind =]
theorem coarseGaussianProposal_apply (σSq : ℝ) (drift : ℝ → ℝ)
    (z z' : EuclideanSpace ℝ (Fin 1)) :
    coarseGaussianProposal σSq drift z z' =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σSq))⁻¹ *
        Real.exp (-((z' 0 - drift (z 0)) ^ 2) / (2 * σSq))) := by rfl

/-- Joint measurability of `coarseGaussianProposal σSq drift` whenever `drift` is measurable. -/
theorem measurable_uncurry_coarseGaussianProposal (σSq : ℝ) {drift : ℝ → ℝ}
    (hd : Measurable drift) :
    Measurable (Function.uncurry (coarseGaussianProposal σSq drift)) := by
  have hp1 : Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp measurable_fst
  have hp2 : Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp measurable_snd
  exact (measurable_const.mul
    (((hp2.sub (hd.comp hp1)).pow_const 2).neg.div_const (2 * σSq)).exp).ennreal_ofReal

/-- Strict positivity of `coarseGaussianProposal σSq drift` when `0 < σSq`. -/
theorem coarseGaussianProposal_pos {σSq : ℝ} (hσ : 0 < σSq) (drift : ℝ → ℝ)
    (z z' : EuclideanSpace ℝ (Fin 1)) : 0 < coarseGaussianProposal σSq drift z z' := by
  rw [coarseGaussianProposal_apply]
  exact ENNReal.ofReal_pos.mpr
    (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _))

/-- Pointwise finiteness `coarseGaussianProposal σSq drift z z' ≠ ⊤`. -/
theorem coarseGaussianProposal_ne_top (σSq : ℝ) (drift : ℝ → ℝ)
    (z z' : EuclideanSpace ℝ (Fin 1)) : coarseGaussianProposal σSq drift z z' ≠ ⊤ := by
  rw [coarseGaussianProposal_apply]; exact ENNReal.ofReal_ne_top

/-- Normalization `∫⁻ z', coarseGaussianProposal σSq drift z z' = 1` for `0 < σSq`. -/
theorem lintegral_coarseGaussianProposal_eq_one {σSq : ℝ} (hσ : 0 < σSq)
    (drift : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ z', coarseGaussianProposal σSq drift z z' = 1 := by
  let μ := drift (z 0)
  have hb : 0 < (2 * σSq)⁻¹ := inv_pos.mpr (by positivity)
  have hpi : 0 < Real.sqrt (2 * Real.pi * σSq) := Real.sqrt_pos.mpr (by positivity)
  let g : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(2 * σSq)⁻¹ * (t - μ) ^ 2)
  have hg_int : Integrable g volume := ((integrable_exp_neg_mul_sq hb).comp_sub_right μ).const_mul _
  have hint_g : ∫ t, g t = 1 := by
    dsimp [g]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(2 * σSq)⁻¹ * t ^ 2)) μ,
      integral_gaussian ((2 * σSq)⁻¹), div_inv_eq_mul,
      show Real.pi * (2 * σSq) = 2 * Real.pi * σSq by ring, inv_mul_cancel₀ hpi.ne']
  have heq : (fun z' : EuclideanSpace ℝ (Fin 1) ↦ coarseGaussianProposal σSq drift z z') =
      fun z' ↦ ENNReal.ofReal (g (z' 0)) := funext fun z' ↦ by
    rw [coarseGaussianProposal_apply]; dsimp [g, μ]; congr 3; ring
  rw [heq, ← (PiLp.volume_preserving_toLp (Fin 1)).map_eq,
    lintegral_map (by dsimp [g]; fun_prop) (WithLp.measurable_toLp 2 _)]
  have hprod_eq : (fun u : Fin 1 → ℝ ↦ ENNReal.ofReal (g ((WithLp.toLp 2 u) 0))) =
      fun u ↦ ENNReal.ofReal (∏ i : Fin 1, g (u i)) := funext fun u ↦ by simp
  have hprod_int : Integrable (fun u : Fin 1 → ℝ ↦ ∏ i : Fin 1, g (u i)) volume := by
    change Integrable _ (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))
    exact Integrable.fintype_prod fun _ ↦ hg_int
  have hprod_nn : 0 ≤ᵐ[volume] fun u : Fin 1 → ℝ ↦ ∏ i : Fin 1, g (u i) :=
    Eventually.of_forall fun u ↦ Finset.prod_nonneg fun _ _ ↦ by dsimp [g]; positivity
  rw [hprod_eq, ← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn,
    integral_fintype_prod_volume_eq_pow g, Fintype.card_fin, pow_one, hint_g, ENNReal.ofReal_one]

private lemma radial_bond_lower_bound (r r0 : ℝ) :
    (1 / 2 : ℝ) * r ^ 2 - r0 ^ 2 ≤ (r - r0) ^ 2 := by
  have h : 0 ≤ (1 / 2 : ℝ) * (r - 2 * r0) ^ 2 := by positivity
  linarith

private lemma integrable_abs_sub_add_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t : ℝ ↦ (|t - c| + c) * Real.exp (-a * (t - c) ^ 2)) volume := by
  have h1 : Integrable (fun s : ℝ ↦ |s| * Real.exp (-a * s ^ 2)) volume :=
    (integrable_mul_exp_neg_mul_sq ha).norm.congr (Eventually.of_forall fun s ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have h2 : Integrable (fun s : ℝ ↦ (|s| + c) * Real.exp (-a * s ^ 2)) volume :=
    (h1.add ((integrable_exp_neg_mul_sq ha).const_mul c)).congr
      (Eventually.of_forall fun s ↦ by dsimp; ring)
  exact h2.comp_sub_right c

private lemma hausdorff_ball_null_of_lt {k m d : ℕ} (hkm : k < m)
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hf : Isometry f)
    (hcompact : ∀ n : ℕ, μHE[k] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) n) ≠ ⊤) :
    μHE[m] (Set.range f) = 0 := by
  rw [← Set.image_univ, hf.euclideanHausdorffMeasure_image]
  have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin k))) =
      ⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) n := by
    ext t; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right,
      true_iff]
    exact exists_nat_ge ‖t‖
  rw [hcov, measure_iUnion_null_iff]
  intro n
  rcases Measure.euclideanHausdorffMeasure_zero_or_top hkm
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) n) with h0 | htop
  · exact h0
  · exact absurd htop (hcompact n)

private lemma map_restrict_isometry_halfSpace {k m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} (hφ : Isometry φ)
    (H : Set (EuclideanSpace ℝ (Fin k))) :
    (volume.restrict H).map φ = μHE[k].restrict (φ '' H) := by
  ext B hB
  rw [Measure.map_apply hφ.continuous.measurable hB,
    Measure.restrict_apply (hφ.continuous.measurable hB), Measure.restrict_apply hB,
    ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume k, ← hφ.euclideanHausdorffMeasure_image]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨by rintro ⟨p, ⟨hpB, hpH⟩, rfl⟩; exact ⟨hpB, p, hpH, rfl⟩,
    by rintro ⟨hxB, p, hpH, rfl⟩; exact ⟨p, ⟨hxB, hpH⟩, rfl⟩⟩

/-- If `y ↦ ξ y 0` is nowhere differentiable along a level set `rcLevelSet ξ z`, then the
one-dimensional reaction-coordinate co-area measure `rcCoareaMeasure ξ z` vanishes identically. -/
theorem rcCoareaMeasure_eq_zero_of_not_differentiableAt {d : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)} (hξ_m : Measurable ξ)
    {z : EuclideanSpace ℝ (Fin 1)}
    (hnd : ∀ x ∈ rcLevelSet ξ z, ¬ DifferentiableAt ℝ (fun y ↦ ξ y 0) x) :
    rcCoareaMeasure ξ z = 0 := by
  ext B hB
  rw [rcCoareaMeasure_apply _ _ hB, rcSurfaceMeasure_def, Measure.restrict_restrict hB]
  refine (setLIntegral_congr_fun (hB.inter (measurableSet_rcLevelSet hξ_m _))
    fun x ⟨_, hx_lvl⟩ ↦ ?_).trans lintegral_zero
  rw [rcGramMatrix_det_eq_norm_gradient_sq,
    gradient_eq_zero_of_not_differentiableAt (hnd x hx_lvl)]
  simp

/-- Isometric half-space parametrization of `rcCoareaMeasure ξ z` when `Rᶜ ∩ rcLevelSet ξ z` is
`μHE[k]`-null and `embed '' H = R ∩ rcLevelSet ξ z`. -/
theorem lintegral_rcCoareaMeasure_halfSpace {k : ℕ}
    {ξ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin 1)} (hξ_m : Measurable ξ)
    {R : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hR_m : MeasurableSet R)
    {H : Set (EuclideanSpace ℝ (Fin k))} (hH_m : MeasurableSet H)
    {embed : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1))}
    (hembed : Isometry embed) (jac : EuclideanSpace ℝ (Fin k) → ℝ)
    {z : EuclideanSpace ℝ (Fin 1)} (hnull : μHE[k] (Rᶜ ∩ rcLevelSet ξ z) = 0)
    (himg : embed '' H = R ∩ rcLevelSet ξ z)
    (hjac : ∀ p ∈ H, Real.sqrt (rcGramMatrix ξ (embed p)).det = (jac p)⁻¹)
    {f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(rcCoareaMeasure ξ z) =
      ∫⁻ p : EuclideanSpace ℝ (Fin k),
        Set.indicator H (fun q ↦ ENNReal.ofReal (jac q) * f (embed q)) p := by
  let L := rcLevelSet ξ z
  have hL_m : MeasurableSet L := measurableSet_rcLevelSet hξ_m z
  rw [lintegral_rcCoareaMeasure ξ z hf]
  change ∫⁻ x in L, ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x ∂μHE[k] = _
  have hsplit : L = (R ∩ L) ∪ (Rᶜ ∩ L) := by ext x; by_cases hx : x ∈ R <;> simp [hx]
  have hdisj : Disjoint (R ∩ L) (Rᶜ ∩ L) := disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  rw [hsplit, lintegral_union (hR_m.compl.inter hL_m) hdisj,
    setLIntegral_measure_zero _ _ hnull, add_zero]
  change ∫⁻ x in R ∩ rcLevelSet ξ z,
      ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x ∂μHE[k] = _
  rw [← himg]
  have hmeas_w : Measurable (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
      ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x) :=
    (ENNReal.measurable_ofReal.comp (measurable_sqrt_det_rcGramMatrix _).inv).mul hf
  change ∫⁻ x, ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x
      ∂(μHE[k].restrict (embed '' H)) = _
  rw [← map_restrict_isometry_halfSpace hembed H,
    lintegral_map hmeas_w hembed.continuous.measurable, ← lintegral_indicator hH_m]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ H
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hjac p hp, inv_inv]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]

/-- Evaluates `rcMarginalDensity β V ξ z` when the unnormalized fiber integral factors into a
constant `C` times `exp(-β A)`. -/
theorem rcMarginalDensity_eq_of_fiber {d n : ℕ} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} {C : ℝ≥0∞} {A : ℝ}
    (hfiber : ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) =
      C * ENNReal.ofReal (Real.exp (-β * A))) :
    rcMarginalDensity β V ξ z =
      ((gibbsPartitionFun β V).toReal⁻¹ * C.toReal) * Real.exp (-β * A) := by
  rw [rcMarginalDensity_apply, rcMarginalUnnormDensity_apply, hfiber,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_assoc]

/-- Evaluates `freeEnergy β V ξ z` up to the `z`-independent additive log-normalization constant
whenever `rcMarginalDensity β V ξ z` factors as `(Z⁻¹ * C) * exp(-β A)`. -/
theorem freeEnergy_eq_sub_log_of_marginal {d n : ℕ} {β : ℝ} (hβ : 0 < β)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} {C : ℝ≥0∞} {A : ℝ}
    (hmarg : rcMarginalDensity β V ξ z =
      ((gibbsPartitionFun β V).toReal⁻¹ * C.toReal) * Real.exp (-β * A))
    (hZpos : 0 < gibbsPartitionFun β V) (hZtop : gibbsPartitionFun β V ≠ ⊤)
    (hCpos : 0 < C) (hCtop : C ≠ ⊤) :
    freeEnergy β V ξ z =
      A - (1 / β) * Real.log ((gibbsPartitionFun β V).toReal⁻¹ * C.toReal) := by
  have hc_pos : 0 < (gibbsPartitionFun β V).toReal⁻¹ * C.toReal :=
    mul_pos (inv_pos.mpr (ENNReal.toReal_pos hZpos.ne' hZtop))
      (ENNReal.toReal_pos hCpos.ne' hCtop)
  rw [freeEnergy_apply, hmarg, Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hβ.ne']; ring

/-- Sub-probability bound `∫⁻ x', ν x' z ∂(rcCoareaMeasure ξ z) ≤ 1` from a half-space fiber
parametrization normalized by `C = ∫⁻ p, H.indicator fib p`. -/
theorem lintegral_recon_le_one_of_halfSpace {k : ℕ}
    {ξ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin 1)}
    {H : Set (EuclideanSpace ℝ (Fin k))}
    {embed : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1))}
    {jac : EuclideanSpace ℝ (Fin k) → ℝ}
    {ν : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    {C : ℝ≥0∞} (hCpos : 0 < C) (hCtop : C ≠ ⊤) {fib : EuclideanSpace ℝ (Fin k) → ℝ≥0∞}
    (hfib_m : Measurable (H.indicator fib)) (hfib_eq : ∫⁻ p, H.indicator fib p = C)
    {z : EuclideanSpace ℝ (Fin 1)}
    (hco : ∫⁻ x', ν x' z ∂(rcCoareaMeasure ξ z) =
      ∫⁻ p, H.indicator (fun q ↦ ENNReal.ofReal (jac q) * ν (embed q) z) p)
    (hpt : ∀ p ∈ H, ENNReal.ofReal (jac p) * ν (embed p) z = C⁻¹ * fib p) :
    ∫⁻ x', ν x' z ∂(rcCoareaMeasure ξ z) ≤ 1 := by
  rw [hco]
  have heq : (fun p ↦ H.indicator (fun q ↦ ENNReal.ofReal (jac q) * ν (embed q) z) p) =
      fun p ↦ C⁻¹ * H.indicator fib p := funext fun p ↦ by
    by_cases hp : p ∈ H
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hpt p hp]
    · simp [hp]
  rw [heq, lintegral_const_mul _ hfib_m, hfib_eq, ENNReal.inv_mul_cancel hCpos.ne' hCtop]

/-- Establishes `IsRegularReactionCoord ξ` for a scalar-valued reaction coordinate on `ℝ^d` from a
nonvanishing gradient on a full-measure measurable set `U`. -/
theorem isRegularReactionCoord_surj_of_gradient {d : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)} (hξ_m : Measurable ξ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_m : MeasurableSet U) (hU_c : volume Uᶜ = 0)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ x ∈ U, HasGradientAt (fun y ↦ ξ y 0) (g x) x ∧ ‖g x‖ ^ 2 ≠ 0) :
    IsRegularReactionCoord ξ := by
  refine ⟨hξ_m, U, hU_m, hU_c, fun x hx ↦ ?_⟩
  obtain ⟨hgx, hgne⟩ := hg x hx
  have hfd0 : HasFDerivAt (fun y ↦ ξ y 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hgx
  have hfun : ξ = (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv ∘
      fun (y : EuclideanSpace ℝ (Fin d)) (_ : Fin 1) ↦ ξ y 0 := by
    funext y; ext i; fin_cases i; rfl
  have hfd : HasFDerivAt ξ
      ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x))) x := by
    rw [hfun]
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun _ ↦ hfd0)
  refine ⟨hfd.differentiableAt, fun z ↦ ⟨(z 0 / ‖g x‖ ^ 2) • g x, ?_⟩⟩
  rw [hfd.fderiv]; ext i; fin_cases i
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x)
    ((z 0 / ‖g x‖ ^ 2) • g x) = z 0
  rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hgne]

/-- **Theorem 1 unified ergodicity wrapper**: packages `IsMarkovKernel`, `Invariant`,
`IsIrreducible`, `IsAperiodicGeneral`, `IsHarrisRecurrent`, and Birkhoff a.s. Cesàro convergence
for `microMacroKernel` from positivity, finiteness, and sub-probability bounds on `(μ, μBar0, q0,
νBar)`. -/
theorem microMacroKernel_convergence_of_bounds {d n : ℕ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ_m : Measurable μ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    (hZpos : 0 < ∫⁻ x, μ x) (hZtop : ∫⁻ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z')
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤) (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_pos : ∀ y, 0 < νBar y (ξ y))
    (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1) :
    let K := microMacroKernel μ ξ μBar0 q0 νBar
    let πG := normalizedDensityMeasure volume μ
    ∃ _ : IsMarkovKernel K,
      K.Invariant πG ∧ Kernel.IsIrreducible πG K ∧ K.IsAperiodicGeneral ∧
      K.IsHarrisRecurrent πG ∧
      (∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable g πG → ∀ x₀,
        ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x₀) K,
          Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (ω (k + 1))) atTop
            (𝓝 (∫ x, g x ∂πG))) :=
  ⟨isMarkovKernel_microMacroKernel hμ_m hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob,
    invariant_microMacroKernel hμ_m hμ_top hξ hμ0 h0_pos h0_top hq0 hq0_top
      hν hν_pos hν_top hν_prob hq0_prob,
    isIrreducible_microMacroKernel hμ_m hμ_pos hμ_top hξ.1 hμ0 h0_pos h0_top
      hq0 hq0_pos hq0_top hν hν_pos hν_top,
    isAperiodicGeneral_microMacroKernel hμ_m hμ_pos hμ_top hξ hμ0 h0_pos h0_top
      hq0 hq0_pos hq0_top hν hν_pos hν_top hν_prob hq0_prob,
    isHarrisRecurrent_microMacroKernel hμ_m hμ_pos hμ_top hZpos hZtop hξ
      hμ0 h0_pos h0_top hq0 hq0_pos hq0_top hν hν_pos hν_top hν_prob hq0_prob,
    fun hg x₀ ↦ ae_tendsto_cesaro_microMacroKernel hμ_m hμ_pos hμ_top hZpos hZtop hξ
      hμ0 h0_pos h0_top hq0 hq0_pos hq0_top hν hν_pos hν_top hν_prob hq0_prob hg x₀⟩

end CoarseAndSharedHelpers

/-! ### 2. Section 5.2: The Three-Atom Molecule -/

section ThreeAtomSystem

/-- The angle reaction coordinate `threeAtomAngleRC` of the three-atom molecule is regular
(`IsRegularReactionCoord`), being measurable everywhere and differentiable with surjective
derivative on the open full-measure slit domain `threeAtomRegularSet`. -/
theorem isRegularReactionCoord_threeAtomAngleRC :
    IsRegularReactionCoord threeAtomAngleRC := by
  refine isRegularReactionCoord_surj_of_gradient measurable_threeAtomAngleRC
    measurableSet_threeAtomRegularSet volume_threeAtomRegularSet_compl
    (g := gradient threeAtomAngle) fun x hx ↦ ⟨?_, ?_⟩
  · simpa only [threeAtomAngleRC_apply] using by
      rw [gradient_threeAtomAngle hx]; exact hasGradientAt_threeAtomAngle hx
  · rw [norm_gradient_threeAtomAngle hx]
    exact pow_ne_zero 2 (inv_ne_zero (threeAtomBondLength_pos_of_mem hx).ne')

/-- The image `rcImage threeAtomAngleRC` is the half-open interval `(-π, π]` embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem rcImage_threeAtomAngleRC :
    rcImage threeAtomAngleRC =
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioc (-Real.pi) Real.pi} := by
  ext z; rw [mem_rcImage_iff, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨x, rfl⟩; rw [threeAtomAngleRC_apply]; exact threeAtomAngle_mem_Ioc x,
    fun hz ↦ ⟨WithLp.toLp 2 ![1, Real.cos (z 0), Real.sin (z 0)], ?_⟩⟩
  ext i; fin_cases i; rw [threeAtomAngleRC_apply]
  change threeAtomAngle (WithLp.toLp 2 ![1, Real.cos (z 0), Real.sin (z 0)]) = z 0
  rw [threeAtomAngle_apply]; simpa using Complex.arg_cos_add_sin_mul_I hz

/-- Strict positivity of the Gibbs partition function `gibbsPartitionFun β (threeAtomPotential ε)`
for all `β, ε ∈ ℝ`. -/
theorem gibbsPartitionFun_threeAtomPotential_pos (β ε : ℝ) :
    0 < gibbsPartitionFun β (threeAtomPotential ε) :=
  gibbsPartitionFun_pos β (measurable_threeAtomPotential ε)

/-- Finiteness of the Gibbs partition function `gibbsPartitionFun β (threeAtomPotential ε) ≠ ⊤`
whenever `0 < β` and `0 < ε`. -/
theorem gibbsPartitionFun_threeAtomPotential_ne_top {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    gibbsPartitionFun β (threeAtomPotential ε) ≠ ⊤ := by
  have hb0 : 0 < β / (2 * ε) := by positivity
  have hb1 : 0 < β / (4 * ε) := by positivity
  let f0 : ℝ → ℝ := fun t ↦ Real.exp (-(β / (2 * ε)) * (t - 1) ^ 2)
  let f1 : ℝ → ℝ := fun t ↦ Real.exp (-(β / (4 * ε)) * t ^ 2)
  let fi : Fin 3 → ℝ → ℝ := fun i ↦ match i with | 0 => f0 | _ => f1
  have hfi_int : ∀ i : Fin 3, Integrable (fi i) volume := fun i ↦ by
    fin_cases i
    · exact (integrable_exp_neg_mul_sq hb0).comp_sub_right 1
    · exact integrable_exp_neg_mul_sq hb1
    · exact integrable_exp_neg_mul_sq hb1
  have hprod_int : Integrable (fun u : Fin 3 → ℝ ↦ ∏ i : Fin 3, fi i (u i)) volume := by
    change Integrable _ (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ))
    exact Integrable.fintype_prod_dep hfi_int
  have hF_int : Integrable (fun u : Fin 3 → ℝ ↦
      Real.exp (β / (2 * ε)) * ∏ i : Fin 3, fi i (u i)) volume :=
    hprod_int.const_mul _
  have hle (u : Fin 3 → ℝ) : gibbsUnnormDensity β (threeAtomPotential ε) (WithLp.toLp 2 u) ≤
      ENNReal.ofReal (Real.exp (β / (2 * ε)) * ∏ i : Fin 3, fi i (u i)) := by
    rw [gibbsUnnormDensity_apply, threeAtomPotential_apply]; apply ENNReal.ofReal_le_ofReal
    have hrc := radial_bond_lower_bound (threeAtomBondLength (WithLp.toLp 2 u)) 1
    rw [threeAtomBondLength_sq, one_pow] at hrc
    have hmul_rc := mul_le_mul_of_nonneg_left hrc hb0.le
    have hA : 0 ≤ β * threeAtomFreeEnergy (threeAtomAngle (WithLp.toLp 2 u)) :=
      mul_nonneg hβ.le (threeAtomFreeEnergy_nonneg _)
    have hprod_exp : Real.exp (β / (2 * ε)) * ∏ i : Fin 3, fi i (u i) =
        Real.exp (β / (2 * ε) + (-(β / (2 * ε)) * (u 0 - 1) ^ 2 +
          (-(β / (4 * ε)) * (u 1) ^ 2 + -(β / (4 * ε)) * (u 2) ^ 2))) := by
      simp only [Fin.prod_univ_three, fi, f0, f1, ← Real.exp_add]; congr 1; ring
    rw [hprod_exp]; apply Real.exp_le_exp.mpr
    have hsub : (1 / 2 : ℝ) * ((WithLp.toLp 2 u) 1 ^ 2 + (WithLp.toLp 2 u) 2 ^ 2) - 1 =
        1 / 2 * (u 1 ^ 2 + u 2 ^ 2) - 1 := rfl
    have h0eq : ((WithLp.toLp 2 u) 0 - 1) ^ 2 = (u 0 - 1) ^ 2 := rfl
    rw [hsub] at hmul_rc; rw [h0eq]
    have hr_bd : β / (4 * ε) * (u 1) ^ 2 + β / (4 * ε) * (u 2) ^ 2 - β / (2 * ε) ≤
        β * (1 / (2 * ε) * (threeAtomBondLength (WithLp.toLp 2 u) - 1) ^ 2) := by
      calc β / (4 * ε) * (u 1) ^ 2 + β / (4 * ε) * (u 2) ^ 2 - β / (2 * ε)
          = β / (2 * ε) * (1 / 2 * (u 1 ^ 2 + u 2 ^ 2) - 1) := by ring
        _ ≤ β / (2 * ε) * (threeAtomBondLength (WithLp.toLp 2 u) - 1) ^ 2 := hmul_rc
        _ = β * (1 / (2 * ε) * (threeAtomBondLength (WithLp.toLp 2 u) - 1) ^ 2) := by ring
    calc -β * (1 / (2 * ε) * (u 0 - 1) ^ 2 +
          1 / (2 * ε) * (threeAtomBondLength (WithLp.toLp 2 u) - 1) ^ 2 +
          threeAtomFreeEnergy (threeAtomAngle (WithLp.toLp 2 u)))
        = -(β / (2 * ε)) * (u 0 - 1) ^ 2 -
            β * (1 / (2 * ε) * (threeAtomBondLength (WithLp.toLp 2 u) - 1) ^ 2) -
            β * threeAtomFreeEnergy (threeAtomAngle (WithLp.toLp 2 u)) := by ring
      _ ≤ -(β / (2 * ε)) * (u 0 - 1) ^ 2 -
            (β / (4 * ε) * (u 1) ^ 2 + β / (4 * ε) * (u 2) ^ 2 - β / (2 * ε)) - 0 :=
          sub_le_sub (sub_le_sub_left hr_bd _) hA
      _ = _ := by ring
  rw [gibbsPartitionFun_def, ← (PiLp.volume_preserving_toLp (Fin 3)).map_eq,
    lintegral_map (measurable_gibbsUnnormDensity β (measurable_threeAtomPotential ε))
      (WithLp.measurable_toLp 2 _)]
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono hle)
    (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hF_int.2))

/-- For all `0 < β` and `0 < ε`, the three-atom Gibbs measure
`gibbsMeasure β (threeAtomPotential ε)` is a genuine probability measure on `ℝ^3`. -/
theorem isProbabilityMeasure_gibbsMeasure_threeAtomPotential {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) :
    IsProbabilityMeasure (gibbsMeasure β (threeAtomPotential ε)) :=
  isProbabilityMeasure_gibbsMeasure
    (gibbsPartitionFun_threeAtomPotential_pos β ε)
    (gibbsPartitionFun_threeAtomPotential_ne_top hβ hε)

/-- Radial-axial co-area fiber constant
`C_{β,ε} = ∫_{x_a ∈ ℝ} ∫_{r > 0} r exp(-(β/(2ε))(x_a - 1)^2) exp(-(β/(2ε))(r - 1)^2) dr dx_a`
governing the exact fiber mass of `threeAtomPotential` over each angle level set `θ ∈ (-π, π)`. -/
def threeAtomFiberConst (β ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : EuclideanSpace ℝ (Fin 2),
    Set.indicator {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1}
      (fun q ↦ ENNReal.ofReal (q 1 *
        Real.exp (-(β / (2 * ε)) * (q 0 - 1) ^ 2) *
        Real.exp (-(β / (2 * ε)) * (q 1 - 1) ^ 2))) p

/-- Definitional unfold lemma for `threeAtomFiberConst`. -/
theorem threeAtomFiberConst_def (β ε : ℝ) :
    threeAtomFiberConst β ε =
      ∫⁻ p : EuclideanSpace ℝ (Fin 2),
        Set.indicator {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1}
          (fun q ↦ ENNReal.ofReal (q 1 *
            Real.exp (-(β / (2 * ε)) * (q 0 - 1) ^ 2) *
            Real.exp (-(β / (2 * ε)) * (q 1 - 1) ^ 2))) p := by rfl

private lemma measurable_threeAtomFiberIntegrand (β ε : ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (q 1 * Real.exp (-(β / (2 * ε)) * (q 0 - 1) ^ 2) *
        Real.exp (-(β / (2 * ε)) * (q 1 - 1) ^ 2)) := by
  have h0 : Measurable fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have h1 : Measurable fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  exact ((h1.mul (((h0.sub measurable_const).pow_const 2).const_mul (-(β / (2 * ε)))).exp).mul
    (((h1.sub measurable_const).pow_const 2).const_mul (-(β / (2 * ε)))).exp).ennreal_ofReal

/-- Strict positivity of `threeAtomFiberConst β ε` for all `β, ε ∈ ℝ`. -/
theorem threeAtomFiberConst_pos (β ε : ℝ) : 0 < threeAtomFiberConst β ε := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 1}
  have hS_open : IsOpen S := isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
  rw [threeAtomFiberConst_def, lintegral_indicator hS_open.measurableSet,
    setLIntegral_pos_iff (measurable_threeAtomFiberIntegrand β ε)]
  refine (hS_open.measure_pos volume ⟨WithLp.toLp 2 ![1, 1], by simp [S]⟩).trans_le
    (measure_mono fun q (hq : 0 < q 1) ↦ ⟨?_, hq⟩)
  simp only [Function.mem_support, ne_eq]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hq (Real.exp_pos _)) (Real.exp_pos _))).ne'

/-- Finiteness of `threeAtomFiberConst β ε` whenever `0 < β` and `0 < ε`. -/
theorem threeAtomFiberConst_ne_top {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    threeAtomFiberConst β ε ≠ ⊤ := by
  have hb0 : 0 < β / (2 * ε) := by positivity
  let f0 : ℝ → ℝ := fun t ↦ Real.exp (-(β / (2 * ε)) * (t - 1) ^ 2)
  let f1 : ℝ → ℝ := fun t ↦ (|t - 1| + 1) * Real.exp (-(β / (2 * ε)) * (t - 1) ^ 2)
  let fi : Fin 2 → ℝ → ℝ := fun i ↦ match i with | 0 => f0 | _ => f1
  have hprod_int : Integrable (fun u : Fin 2 → ℝ ↦ ∏ i : Fin 2, fi i (u i)) volume := by
    change Integrable _ (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
    exact Integrable.fintype_prod_dep fun i ↦ by
      fin_cases i
      · exact (integrable_exp_neg_mul_sq hb0).comp_sub_right 1
      · exact integrable_abs_sub_add_mul_exp_neg_sq hb0 1
  have hind_m : Measurable (Set.indicator {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1}
      (fun q ↦ ENNReal.ofReal (q 1 * Real.exp (-(β / (2 * ε)) * (q 0 - 1) ^ 2) *
        Real.exp (-(β / (2 * ε)) * (q 1 - 1) ^ 2)))) :=
    (measurable_threeAtomFiberIntegrand β ε).indicator
      (measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable)
  rw [threeAtomFiberConst_def, ← (PiLp.volume_preserving_toLp (Fin 2)).map_eq,
    lintegral_map hind_m (WithLp.measurable_toLp 2 _)]
  have hle (u : Fin 2 → ℝ) : Set.indicator {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1}
      (fun q ↦ ENNReal.ofReal (q 1 * Real.exp (-(β / (2 * ε)) * (q 0 - 1) ^ 2) *
        Real.exp (-(β / (2 * ε)) * (q 1 - 1) ^ 2))) (WithLp.toLp 2 u) ≤
      ENNReal.ofReal (∏ i : Fin 2, fi i (u i)) := by
    by_cases hu : 0 < (WithLp.toLp 2 u) 1
    · rw [Set.indicator_of_mem hu]; apply ENNReal.ofReal_le_ofReal
      simp only [Fin.prod_univ_two, fi, f0, f1]
      change u 1 * Real.exp (-(β / (2 * ε)) * (u 0 - 1) ^ 2) *
          Real.exp (-(β / (2 * ε)) * (u 1 - 1) ^ 2) ≤ _
      calc u 1 * Real.exp (-(β / (2 * ε)) * (u 0 - 1) ^ 2) *
            Real.exp (-(β / (2 * ε)) * (u 1 - 1) ^ 2)
          = u 1 * (Real.exp (-(β / (2 * ε)) * (u 0 - 1) ^ 2) *
            Real.exp (-(β / (2 * ε)) * (u 1 - 1) ^ 2)) := by ring
        _ ≤ (|u 1 - 1| + 1) * (Real.exp (-(β / (2 * ε)) * (u 0 - 1) ^ 2) *
            Real.exp (-(β / (2 * ε)) * (u 1 - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self (u 1 - 1)]) (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hu]; exact bot_le
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono hle)
    (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hprod_int.2))

private def threeAtomRayEmbed (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1 * Real.cos θ, p 1 * Real.sin θ]

private lemma threeAtomRayEmbed_isometry (θ : ℝ) : Isometry (threeAtomRayEmbed θ) :=
  Isometry.of_dist_eq fun p q ↦ by
    simp only [EuclideanSpace.dist_eq, threeAtomRayEmbed, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.dist_eq, sq_abs]
    congr 1; linear_combination (p 1 - q 1) ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma threeAtomRayEmbed_bondLength (θ : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 < p 1) : threeAtomBondLength (threeAtomRayEmbed θ p) = p 1 := by
  rw [threeAtomBondLength_apply]; dsimp [threeAtomRayEmbed]
  rw [show (p 1 * Real.cos θ) ^ 2 + (p 1 * Real.sin θ) ^ 2 = (p 1) ^ 2 by
    linear_combination (p 1) ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hp.le]

private lemma threeAtomRayEmbed_angle {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 1) :
    threeAtomAngle (threeAtomRayEmbed θ p) = θ := by
  rw [threeAtomAngle_apply]; dsimp [threeAtomRayEmbed]
  rw [show ((p 1 * Real.cos θ : ℝ) : ℂ) + ((p 1 * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (p 1 : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring]
  exact Complex.arg_mul_cos_add_sin_mul_I hp hθ

private lemma threeAtomRayEmbed_mem_regularSet {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 1) :
    threeAtomRayEmbed θ p ∈ threeAtomRegularSet := by
  rw [mem_threeAtomRegularSet_iff]; dsimp [threeAtomRayEmbed]
  rcases eq_or_ne θ 0 with rfl | hne
  · left; simpa using hp
  · right; intro h0; rcases mul_eq_zero.mp h0 with hp0 | hsin0
    · exact hp.ne' hp0
    · exact hne ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp hsin0)

private lemma image_threeAtomRayEmbed_halfPlane {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    threeAtomRayEmbed θ '' {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1} =
      threeAtomRegularSet ∩ rcLevelSet threeAtomAngleRC (WithLp.toLp 2 ![θ]) := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_rcLevelSet_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; refine ⟨threeAtomRayEmbed_mem_regularSet hθ hp, ?_⟩
    ext i; fin_cases i; rw [threeAtomAngleRC_apply]
    exact threeAtomRayEmbed_angle ⟨hθ.1, hθ.2.le⟩ hp
  · rintro ⟨hx_reg, hx_lvl⟩
    have hx_ang : threeAtomAngle x = θ := by
      simpa [threeAtomAngleRC_apply] using congr_fun (congr_arg WithLp.ofLp hx_lvl) 0
    refine ⟨WithLp.toLp 2 ![x 0, threeAtomBondLength x],
      threeAtomBondLength_pos_of_mem hx_reg, ?_⟩
    ext i; fin_cases i
    · simp [threeAtomRayEmbed]
    · change threeAtomBondLength x * Real.cos θ = x 1
      rw [← hx_ang, ← threeAtom_coord_one_eq_polar x]
    · change threeAtomBondLength x * Real.sin θ = x 2
      rw [← hx_ang, ← threeAtom_coord_two_eq_polar x]

private lemma rcLevelSet_threeAtomAngleRC_diff_regularSet {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    threeAtomRegularSetᶜ ∩ rcLevelSet threeAtomAngleRC (WithLp.toLp 2 ![θ]) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0 ∧ x 2 = 0} := by
  intro x ⟨hx_nreg, hx_lvl⟩
  rw [Set.mem_compl_iff, mem_threeAtomRegularSet_iff, not_or, not_lt, not_not] at hx_nreg
  have hx_ang : threeAtomAngle x = θ := by
    simpa [threeAtomAngleRC_apply] using congr_fun (congr_arg WithLp.ofLp hx_lvl) 0
  rcases lt_or_eq_of_le hx_nreg.1 with hx1_neg | hx1_zero
  · rw [threeAtomAngle_apply, hx_nreg.2] at hx_ang
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_ofReal_of_neg hx1_neg] at hx_ang
    exact absurd hx_ang.symm hθ.2.ne
  · exact ⟨hx1_zero, hx_nreg.2⟩

private lemma hausdorff2_axis_zero :
    μHE[2] {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0 ∧ x 2 = 0} = 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![t 0, 0, 0]
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    simp [f, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  have hrange : Set.range f = {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0 ∧ x 2 = 0} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨t, rfl⟩; simp [f], fun ⟨hx1, hx2⟩ ↦ ⟨WithLp.toLp 2 ![x 0], ?_⟩⟩
    ext i; fin_cases i <;> simp [f, hx1, hx2]
  rw [← hrange]
  refine hausdorff_ball_null_of_lt (by omega : 1 < 2) hf_iso fun n ↦ ?_
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) n).measure_lt_top.ne

private lemma rcGramMatrix_det_threeAtomAngleRC (x : EuclideanSpace ℝ (Fin 3)) :
    (rcGramMatrix threeAtomAngleRC x).det = ‖gradient threeAtomAngle x‖ ^ 2 := by
  rw [rcGramMatrix_det_eq_norm_gradient_sq,
    show (fun y ↦ threeAtomAngleRC y 0) = threeAtomAngle from funext fun y ↦ by
      rw [threeAtomAngleRC_apply]]

/-- `threeAtomAngle` fails to be differentiable along the open negative branch cut
`{x ∈ ℝ^3 | x 1 < 0 ∧ x 2 = 0}` where `Complex.arg` jumps by `2π`. -/
theorem not_differentiableAt_threeAtomAngle_of_neg_axis {x : EuclideanSpace ℝ (Fin 3)}
    (hx1 : x 1 < 0) (hx2 : x 2 = 0) : ¬ DifferentiableAt ℝ threeAtomAngle x := by
  intro hd
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![x 0, x 1, -t]
  have hγ_cont : Continuous γ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_neg])
  have hγ0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ, hx2]
  have ht1 : Tendsto (threeAtomAngle ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (threeAtomAngle x)) :=
    (hd.continuousAt.tendsto.comp (hγ0 ▸ hγ_cont.tendsto 0)).mono_left nhdsWithin_le_nhds
  let ψ : ℝ → ℂ := fun t ↦ (x 1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I
  have hψ_nhds : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝[{w : ℂ | w.im < 0}] (x 1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((by simp [ψ] : ψ 0 = (x 1 : ℂ)) ▸ (by fun_prop : Continuous ψ).tendsto 0).mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [ψ, ht]⟩
  have ht2 := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (x 1 : ℂ)) (by simp [hx1]) (by simp)).comp hψ_nhds
  rw [show Complex.arg ∘ ψ = threeAtomAngle ∘ γ from
    funext fun t ↦ by simp [threeAtomAngle_apply, γ, ψ]] at ht2
  have hx_pi : threeAtomAngle x = Real.pi := by
    rw [threeAtomAngle_apply, hx2]; simpa using Complex.arg_ofReal_of_neg hx1
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  have heq := tendsto_nhds_unique ht1 ht2
  linarith [Real.pi_pos]

private lemma rcCoareaMeasure_threeAtomAngleRC_pi :
    rcCoareaMeasure threeAtomAngleRC (WithLp.toLp 2 ![Real.pi]) = 0 := by
  refine rcCoareaMeasure_eq_zero_of_not_differentiableAt measurable_threeAtomAngleRC
    fun x hx_lvl ↦ ?_
  have hx_ang : threeAtomAngle x = Real.pi := by
    simpa [threeAtomAngleRC_apply] using congr_fun (congr_arg WithLp.ofLp hx_lvl) 0
  rw [threeAtomAngle_apply, Complex.arg_eq_pi_iff] at hx_ang
  rw [show (fun y ↦ threeAtomAngleRC y 0) = threeAtomAngle from funext fun y ↦ by
    rw [threeAtomAngleRC_apply]]
  exact not_differentiableAt_threeAtomAngle_of_neg_axis
    (by simpa using hx_ang.1) (by simpa using hx_ang.2)

private lemma lintegral_rcCoareaMeasure_threeAtomAngleRC {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(rcCoareaMeasure threeAtomAngleRC (WithLp.toLp 2 ![θ])) =
      ∫⁻ p : EuclideanSpace ℝ (Fin 2),
        Set.indicator {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1}
          (fun q ↦ ENNReal.ofReal (q 1) * f (threeAtomRayEmbed θ q)) p := by
  refine lintegral_rcCoareaMeasure_halfSpace measurable_threeAtomAngleRC
    measurableSet_threeAtomRegularSet
    (measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable)
    (threeAtomRayEmbed_isometry θ) (fun p ↦ p 1)
    (measure_mono_null (rcLevelSet_threeAtomAngleRC_diff_regularSet hθ) hausdorff2_axis_zero)
    (image_threeAtomRayEmbed_halfPlane hθ) (fun p (hp : 0 < p 1) ↦ ?_) hf
  rw [rcGramMatrix_det_threeAtomAngleRC,
    norm_gradient_threeAtomAngle (threeAtomRayEmbed_mem_regularSet hθ hp),
    threeAtomRayEmbed_bondLength θ hp, Real.sqrt_sq (inv_nonneg.mpr hp.le)]

/-- Exact co-area fiber integral of `gibbsUnnormDensity β (threeAtomPotential ε)` over every angle
level set `θ ∈ (-π, π)` (`\label{eq:threeatommacroinvariant}`): the polar Jacobian `r = q 1` from
`‖∇θ‖⁻¹` combines with the vibrational Gaussians in `x_a` and `r_c` into `threeAtomFiberConst β ε`
times `exp(-β A(θ))`. -/
theorem lintegral_gibbsUnnormDensity_threeAtomPotential_rcCoareaMeasure {β ε θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∫⁻ x, gibbsUnnormDensity β (threeAtomPotential ε) x
        ∂(rcCoareaMeasure threeAtomAngleRC (WithLp.toLp 2 ![θ])) =
      threeAtomFiberConst β ε * ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy θ)) := by
  rw [lintegral_rcCoareaMeasure_threeAtomAngleRC hθ
    (measurable_gibbsUnnormDensity β (measurable_threeAtomPotential ε))]
  let Hplus : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 1}
  have hH_m : MeasurableSet Hplus :=
    measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  let fibFn : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    Hplus.indicator fun q ↦ ENNReal.ofReal (q 1 *
      Real.exp (-(β / (2 * ε)) * (q 0 - 1) ^ 2) *
      Real.exp (-(β / (2 * ε)) * (q 1 - 1) ^ 2))
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Hplus.indicator (fun q ↦ ENNReal.ofReal (q 1) *
        gibbsUnnormDensity β (threeAtomPotential ε) (threeAtomRayEmbed θ q)) p) =
      fun p ↦ ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy θ)) * fibFn p := by
    funext p; by_cases hp : p ∈ Hplus
    · have hp_pos : 0 < p 1 := hp
      rw [Set.indicator_of_mem hp]; dsimp only [fibFn]
      rw [Set.indicator_of_mem hp, gibbsUnnormDensity_apply, threeAtomPotential_apply,
        threeAtomRayEmbed_bondLength θ hp_pos, threeAtomRayEmbed_angle ⟨hθ.1, hθ.2.le⟩ hp_pos]
      have hp0 : (threeAtomRayEmbed θ p) 0 = p 0 := rfl
      rw [hp0, ← ENNReal.ofReal_mul hp_pos.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hexp : Real.exp (-β * (1 / (2 * ε) * (p 0 - 1) ^ 2 +
            1 / (2 * ε) * (p 1 - 1) ^ 2 + threeAtomFreeEnergy θ)) =
          Real.exp (-β * threeAtomFreeEnergy θ) *
            (Real.exp (-(β / (2 * ε)) * (p 0 - 1) ^ 2) *
              Real.exp (-(β / (2 * ε)) * (p 1 - 1) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    · simp [fibFn, hp]
  rw [lintegral_congr (congrFun hcongr),
    lintegral_const_mul _ ((measurable_threeAtomFiberIntegrand β ε).indicator hH_m), mul_comm]
  rfl

/-- Exact marginal invariant density `μ_0(θ)` of the angle reaction coordinate on `θ ∈ (-π, π)`
(`\label{eq:threeatommacroinvariant}`, eq. 31): a positive `(β, ε)`-dependent normalization
constant times `exp(-β * threeAtomFreeEnergy θ)`. -/
theorem rcMarginalDensity_threeAtomPotential {β ε θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    rcMarginalDensity β (threeAtomPotential ε) threeAtomAngleRC (WithLp.toLp 2 ![θ]) =
      ((gibbsPartitionFun β (threeAtomPotential ε)).toReal⁻¹ *
        (threeAtomFiberConst β ε).toReal) * Real.exp (-β * threeAtomFreeEnergy θ) :=
  rcMarginalDensity_eq_of_fiber (lintegral_gibbsUnnormDensity_threeAtomPotential_rcCoareaMeasure hθ)

/-- Exact reaction-coordinate free energy `freeEnergy` of the three-atom molecule on `θ ∈ (-π, π)`
(`\label{eq:threeatommacroinvariant}`): equals `threeAtomFreeEnergy θ` up to an explicit
`θ`-independent additive constant. -/
theorem freeEnergy_threeAtomPotential {β ε θ : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    freeEnergy β (threeAtomPotential ε) threeAtomAngleRC (WithLp.toLp 2 ![θ]) =
      threeAtomFreeEnergy θ -
        (1 / β) * Real.log ((gibbsPartitionFun β (threeAtomPotential ε)).toReal⁻¹ *
          (threeAtomFiberConst β ε).toReal) :=
  freeEnergy_eq_sub_log_of_marginal hβ (rcMarginalDensity_threeAtomPotential hθ)
    (gibbsPartitionFun_threeAtomPotential_pos β ε)
    (gibbsPartitionFun_threeAtomPotential_ne_top hβ hε)
    (threeAtomFiberConst_pos β ε) (threeAtomFiberConst_ne_top hβ hε)

/-- Exact normalized fiber reconstruction density `ν̄^1(x | z)` for the three-atom molecule
(`\label{eq:threeatomreconstruction}`, `\label{eq:reconstructions}`): proportional to
`exp(-(β/(2ε))(x_a - 1)^2 - (β/(2ε))(r_c - 1)^2)` normalized by `(threeAtomFiberConst β ε)⁻¹`. -/
def threeAtomReconDensity1 (β ε : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (_z : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  (threeAtomFiberConst β ε)⁻¹ *
    ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (x 0 - 1) ^ 2) *
      Real.exp (-(β / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2))

/-- Definitional unfold lemma for `threeAtomReconDensity1`. -/
theorem threeAtomReconDensity1_def (β ε : ℝ) :
    threeAtomReconDensity1 β ε = fun x _ ↦ (threeAtomFiberConst β ε)⁻¹ *
      ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (x 0 - 1) ^ 2) *
        Real.exp (-(β / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2)) := by rfl

/-- Pointwise evaluation of `threeAtomReconDensity1`. -/
@[simp, grind =]
theorem threeAtomReconDensity1_apply (β ε : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 1)) :
    threeAtomReconDensity1 β ε x z = (threeAtomFiberConst β ε)⁻¹ *
      ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (x 0 - 1) ^ 2) *
        Real.exp (-(β / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2)) := by rfl

/-- Variance-doubled approximate fiber reconstruction density `ν̄^2(x | z)` for the three-atom
molecule (`\label{eq:reconstructions}`, eq. 36 at `β = 1`), defined as
`threeAtomReconDensity1 (β / 2) ε` so that variances on `x_a` and `r_c` double to `2 ε / β`. -/
def threeAtomReconDensity2 (β ε : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  threeAtomReconDensity1 (β / 2) ε x z

/-- Definitional unfold lemma for `threeAtomReconDensity2`. -/
theorem threeAtomReconDensity2_def (β ε : ℝ) :
    threeAtomReconDensity2 β ε = threeAtomReconDensity1 (β / 2) ε := by rfl

/-- Pointwise evaluation of `threeAtomReconDensity2`. -/
@[simp, grind =]
theorem threeAtomReconDensity2_apply (β ε : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 1)) :
    threeAtomReconDensity2 β ε x z = (threeAtomFiberConst (β / 2) ε)⁻¹ *
      ENNReal.ofReal (Real.exp (-((β / 2) / (2 * ε)) * (x 0 - 1) ^ 2) *
        Real.exp (-((β / 2) / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2)) := by rfl

/-- Coarse unnormalized macroscopic target `μ̄_0(z) = threeAtomFiberConst β ε * exp(-β Ā(z_0))`
associated with an approximate free energy `Abar : ℝ → ℝ` (`\label{eq:freeenergies}`). Note the
positive constant prefactor `threeAtomFiberConst β ε` cancels identically in `coarseAcceptProb` and
matches `gibbsUnnormDensity β (threeAtomPotential ε)` when `Abar = threeAtomFreeEnergy`. -/
def threeAtomCoarseTarget (β ε : ℝ) (Abar : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  threeAtomFiberConst β ε * ENNReal.ofReal (Real.exp (-β * Abar (z 0)))

/-- Definitional unfold lemma for `threeAtomCoarseTarget`. -/
theorem threeAtomCoarseTarget_def (β ε : ℝ) (Abar : ℝ → ℝ) :
    threeAtomCoarseTarget β ε Abar =
      fun z ↦ threeAtomFiberConst β ε * ENNReal.ofReal (Real.exp (-β * Abar (z 0))) := by rfl

/-- Pointwise evaluation of `threeAtomCoarseTarget`. -/
@[simp, grind =]
theorem threeAtomCoarseTarget_apply (β ε : ℝ) (Abar : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    threeAtomCoarseTarget β ε Abar z =
      threeAtomFiberConst β ε * ENNReal.ofReal (Real.exp (-β * Abar (z 0))) := by rfl

private lemma measurable_uncurry_threeAtomReconDensity1 (β ε : ℝ) :
    Measurable (Function.uncurry (threeAtomReconDensity1 β ε)) := by
  have hx0 : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp measurable_fst
  have hrc : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦
      threeAtomBondLength p.1 := measurable_threeAtomBondLength.comp measurable_fst
  exact measurable_const.mul
    (((((hx0.sub measurable_const).pow_const 2).const_mul (-(β / (2 * ε)))).exp.mul
      (((hrc.sub measurable_const).pow_const 2).const_mul (-(β / (2 * ε)))).exp).ennreal_ofReal)

private lemma threeAtomReconDensity1_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 1)) :
    0 < threeAtomReconDensity1 β ε x z := by
  rw [threeAtomReconDensity1_apply]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (threeAtomFiberConst_ne_top hβ hε))
    (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _))).ne'

private lemma threeAtomReconDensity1_ne_top (β ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 1)) :
    threeAtomReconDensity1 β ε x z ≠ ⊤ := by
  rw [threeAtomReconDensity1_apply]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (threeAtomFiberConst_pos β ε).ne')
    ENNReal.ofReal_ne_top

private lemma lintegral_threeAtomReconDensity1_le_one {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ x', threeAtomReconDensity1 β ε x' z ∂(rcCoareaMeasure threeAtomAngleRC z) ≤ 1 := by
  have hz_eq : z = WithLp.toLp 2 ![z 0] := by ext i; fin_cases i; simp
  by_cases hz_mem : z 0 ∈ Set.Ioc (-Real.pi) Real.pi
  · rcases lt_or_eq_of_le hz_mem.2 with hz_lt | hz_pi
    · have hH_m : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1} :=
        measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
      refine lintegral_recon_le_one_of_halfSpace (threeAtomFiberConst_pos β ε)
        (threeAtomFiberConst_ne_top hβ hε) ((measurable_threeAtomFiberIntegrand β ε).indicator hH_m)
        rfl (by
          rw [hz_eq]
          exact lintegral_rcCoareaMeasure_threeAtomAngleRC ⟨hz_mem.1, hz_lt⟩
            (measurable_uncurry_threeAtomReconDensity1 β ε).of_uncurry_right)
        fun p hp ↦ ?_
      have hp_pos : 0 < p 1 := hp
      rw [threeAtomReconDensity1_apply, threeAtomRayEmbed_bondLength (z 0) hp_pos]
      have hp0 : (threeAtomRayEmbed (z 0) p) 0 = p 0 := rfl
      rw [hp0, ← mul_assoc, mul_comm (ENNReal.ofReal (p 1)), mul_assoc,
        ← ENNReal.ofReal_mul hp_pos.le]
      congr 2; ring
    · rw [hz_eq, hz_pi, rcCoareaMeasure_threeAtomAngleRC_pi, lintegral_zero_measure]
      exact zero_le_one
  · have hnot : z ∉ rcImage threeAtomAngleRC := by
      rw [rcImage_threeAtomAngleRC, Set.mem_ofPred_eq]; exact hz_mem
    rw [rcCoareaMeasure_eq_zero_of_notMem_rcImage hnot, lintegral_zero_measure]; exact zero_le_one

private lemma gibbsUnnormDensity_threeAtom_eq_exact {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin 3)) :
    gibbsUnnormDensity β (threeAtomPotential ε) y =
      threeAtomCoarseTarget β ε threeAtomFreeEnergy (threeAtomAngleRC y) *
        threeAtomReconDensity1 β ε y (threeAtomAngleRC y) := by
  have hang : (threeAtomAngleRC y) 0 = threeAtomAngle y := by rw [threeAtomAngleRC_apply]
  rw [gibbsUnnormDensity_apply, threeAtomPotential_apply, threeAtomCoarseTarget_apply,
    threeAtomReconDensity1_apply, hang,
    show Real.exp (-β * ((1 / (2 * ε)) * (y 0 - 1) ^ 2 +
        (1 / (2 * ε)) * (threeAtomBondLength y - 1) ^ 2 +
        threeAtomFreeEnergy (threeAtomAngle y))) =
      Real.exp (-β * threeAtomFreeEnergy (threeAtomAngle y)) *
        (Real.exp (-(β / (2 * ε)) * (y 0 - 1) ^ 2) *
          Real.exp (-(β / (2 * ε)) * (threeAtomBondLength y - 1) ^ 2)) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (threeAtomFiberConst β ε), mul_assoc,
    ← mul_assoc (threeAtomFiberConst β ε),
    ENNReal.mul_inv_cancel (threeAtomFiberConst_pos β ε).ne' (threeAtomFiberConst_ne_top hβ hε),
    one_mul]

private lemma threeAtomCoarseTarget_pos {β ε : ℝ} (Abar : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) : 0 < threeAtomCoarseTarget β ε Abar z := by
  rw [threeAtomCoarseTarget_apply]
  exact ENNReal.mul_pos (threeAtomFiberConst_pos β ε).ne'
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

private lemma threeAtomCoarseTarget_ne_top {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (Abar : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) : threeAtomCoarseTarget β ε Abar z ≠ ⊤ := by
  rw [threeAtomCoarseTarget_apply]
  exact ENNReal.mul_ne_top (threeAtomFiberConst_ne_top hβ hε) ENNReal.ofReal_ne_top

/-- Exact reconstruction (`\label{eq:threeatomreconstruction}`): with exact coarse target
`threeAtomCoarseTarget β ε threeAtomFreeEnergy` and exact fiber `threeAtomReconDensity1 β ε`,
the microscopic acceptance probability `microAcceptProb` equals `1` everywhere on `ℝ^3 × ℝ^3`
(analytically explaining the `1` entries in Tables 1–4 for `(Ā^1, ν̄^1)`). -/
theorem microAcceptProb_threeAtom_exact {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (x x' : EuclideanSpace ℝ (Fin 3)) :
    microAcceptProb (gibbsUnnormDensity β (threeAtomPotential ε)) threeAtomAngleRC
      (threeAtomCoarseTarget β ε threeAtomFreeEnergy) (threeAtomReconDensity1 β ε) x x' = 1 :=
  microAcceptProb_eq_one_of_exact (gibbsUnnormDensity_threeAtom_eq_exact hβ hε)
    (fun _ ↦ threeAtomCoarseTarget_pos _ _) (fun _ ↦ threeAtomCoarseTarget_ne_top hβ hε _ _)
    (fun y ↦ threeAtomReconDensity1_pos hβ hε y _)
    (fun y ↦ threeAtomReconDensity1_ne_top β ε y _) x x'

private lemma microAcceptProb_threeAtom_lt_one_of_freeEnergy_diff {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) {Abar : ℝ → ℝ} {x x' : EuclideanSpace ℝ (Fin 3)}
    (hx_eq : x 0 = 1 ∧ threeAtomBondLength x = 1)
    (hx'_eq : x' 0 = 1 ∧ threeAtomBondLength x' = 1)
    (hdiff : threeAtomFreeEnergy (threeAtomAngle x) - Abar (threeAtomAngle x) <
      threeAtomFreeEnergy (threeAtomAngle x') - Abar (threeAtomAngle x')) :
    microAcceptProb (gibbsUnnormDensity β (threeAtomPotential ε)) threeAtomAngleRC
      (threeAtomCoarseTarget β ε Abar) (threeAtomReconDensity1 β ε) x x' < 1 := by
  have hFpos := threeAtomFiberConst_pos β ε
  have hFtop := threeAtomFiberConst_ne_top hβ hε
  rw [microAcceptProb_eq_min_ratio (gibbsUnnormDensity_ne_zero β _ x)
    (gibbsUnnormDensity_ne_top β _ x) (threeAtomCoarseTarget_pos Abar _)
    (threeAtomCoarseTarget_ne_top hβ hε Abar _) (threeAtomCoarseTarget_pos Abar _)
    (threeAtomCoarseTarget_ne_top hβ hε Abar _) (threeAtomReconDensity1_pos hβ hε x _)
    (threeAtomReconDensity1_ne_top β ε x _) (threeAtomReconDensity1_pos hβ hε x' _)
    (threeAtomReconDensity1_ne_top β ε x' _)]
  refine min_lt_of_right_lt ?_
  have hprod (y : EuclideanSpace ℝ (Fin 3)) (hy : y 0 = 1 ∧ threeAtomBondLength y = 1) :
      threeAtomCoarseTarget β ε Abar (threeAtomAngleRC y) *
        threeAtomReconDensity1 β ε y (threeAtomAngleRC y) =
      ENNReal.ofReal (Real.exp (-β * Abar (threeAtomAngle y))) := by
    have hang : (threeAtomAngleRC y) 0 = threeAtomAngle y := by rw [threeAtomAngleRC_apply]
    rw [threeAtomReconDensity1_apply, hy.1, hy.2, sub_self, zero_pow two_ne_zero, mul_zero,
      Real.exp_zero, mul_one, ENNReal.ofReal_one, mul_one, threeAtomCoarseTarget_apply, hang,
      mul_comm (threeAtomFiberConst β ε), mul_assoc,
      ENNReal.mul_inv_cancel hFpos.ne' hFtop, mul_one]
  have hμ_eq (y : EuclideanSpace ℝ (Fin 3)) (hy : y 0 = 1 ∧ threeAtomBondLength y = 1) :
      gibbsUnnormDensity β (threeAtomPotential ε) y =
        ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy (threeAtomAngle y))) := by
    rw [gibbsUnnormDensity_apply, threeAtomPotential_apply, hy.1, hy.2]; simp
  rw [hprod x hx_eq, hprod x' hx'_eq, hμ_eq x hx_eq, hμ_eq x' hx'_eq]
  have hpos_den : 0 < Real.exp (-β * threeAtomFreeEnergy (threeAtomAngle x)) *
      Real.exp (-β * Abar (threeAtomAngle x')) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_div_of_pos hpos_den, ENNReal.ofReal_lt_one, div_lt_one hpos_den,
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  linarith [mul_lt_mul_of_pos_left hdiff hβ]

/-- Perturbed peak-location free energy `Ā^2` (`threeAtomApproxFreeEnergy2`) strictly lowers the
microscopic acceptance rate below `1` on explicit configurations, explaining Tables 1–4. -/
theorem exists_microAcceptProb_threeAtom_approxFreeEnergy2_lt_one {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ x x' : EuclideanSpace ℝ (Fin 3),
      microAcceptProb (gibbsUnnormDensity β (threeAtomPotential ε)) threeAtomAngleRC
        (threeAtomCoarseTarget β ε threeAtomApproxFreeEnergy2)
        (threeAtomReconDensity1 β ε) x x' < 1 := by
  let θ1 : ℝ := Real.pi / 2 + threeAtomWellParam
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, Real.cos θ1, Real.sin θ1]
  let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  refine ⟨x', x, microAcceptProb_threeAtom_lt_one_of_freeEnergy_diff hβ hε
    ⟨rfl, by rw [threeAtomBondLength_apply]; simp [x']⟩
    ⟨rfl, by rw [threeAtomBondLength_apply]; dsimp [x]; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩
    ?_⟩
  have hθ1_mem : θ1 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨threeAtomWellMin_mem_Ioo.2.1, threeAtomWellMin_mem_Ioo.2.2.le⟩
  have hx_ang : threeAtomAngle x = θ1 := by
    have hray : x = threeAtomRayEmbed θ1 (WithLp.toLp 2 ![1, 1]) := by
      ext i; fin_cases i <;> simp [x, threeAtomRayEmbed]
    rw [hray]; exact threeAtomRayEmbed_angle hθ1_mem (by simp)
  rw [threeAtomAngle_init, hx_ang, (threeAtomFreeEnergy_eq_zero_iff θ1).mpr (Or.inr rfl),
    threeAtomApproxFreeEnergy2_apply, threeAtomFreeEnergy_apply,
    threeAtomApproxFreeEnergy2_apply, threeAtomWellParam_eq]
  dsimp [θ1]; rw [threeAtomWellParam_eq]; norm_num

/-- Cosine-perturbed free energy `Ā^3` (`threeAtomApproxFreeEnergy3`) strictly lowers the
microscopic acceptance rate below `1` on explicit configurations, explaining Tables 1–4. -/
theorem exists_microAcceptProb_threeAtom_approxFreeEnergy3_lt_one {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) :
    ∃ x x' : EuclideanSpace ℝ (Fin 3),
      microAcceptProb (gibbsUnnormDensity β (threeAtomPotential ε)) threeAtomAngleRC
        (threeAtomCoarseTarget β ε threeAtomApproxFreeEnergy3)
        (threeAtomReconDensity1 β ε) x x' < 1 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  refine ⟨x, x', microAcceptProb_threeAtom_lt_one_of_freeEnergy_diff hβ hε
    ⟨rfl, by rw [threeAtomBondLength_apply]; simp [x]⟩
    ⟨rfl, by rw [threeAtomBondLength_apply]; simp [x']⟩ ?_⟩
  rw [show threeAtomAngle x = 0 from by rw [threeAtomAngle_apply]; simp [x],
    threeAtomAngle_init, threeAtomApproxFreeEnergy3_apply, threeAtomApproxFreeEnergy3_apply,
    Real.cos_zero, Real.cos_pi_div_two]
  linarith

/-- Variance-doubled reconstruction `ν̄^2` (`threeAtomReconDensity2`) strictly lowers the
microscopic acceptance rate below `1` even when paired with the exact free energy `Ā^1`,
analytically explaining Tables 3–4 (`\label{subsubsec:Anu}`). -/
theorem exists_microAcceptProb_threeAtom_reconDensity2_lt_one {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (Abar : ℝ → ℝ) :
    ∃ x x' : EuclideanSpace ℝ (Fin 3),
      microAcceptProb (gibbsUnnormDensity β (threeAtomPotential ε)) threeAtomAngleRC
        (threeAtomCoarseTarget β ε Abar) (threeAtomReconDensity2 β ε) x x' < 1 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
  refine ⟨x, x', ?_⟩
  have hβ2 : 0 < β / 2 := half_pos hβ
  rw [threeAtomReconDensity2_def, microAcceptProb_eq_min_ratio
    (gibbsUnnormDensity_ne_zero β _ x) (gibbsUnnormDensity_ne_top β _ x)
    (threeAtomCoarseTarget_pos Abar _) (threeAtomCoarseTarget_ne_top hβ hε Abar _)
    (threeAtomCoarseTarget_pos Abar _) (threeAtomCoarseTarget_ne_top hβ hε Abar _)
    (threeAtomReconDensity1_pos hβ2 hε x _) (threeAtomReconDensity1_ne_top (β / 2) ε x _)
    (threeAtomReconDensity1_pos hβ2 hε x' _) (threeAtomReconDensity1_ne_top (β / 2) ε x' _)]
  refine min_lt_of_right_lt ?_
  have hang_x : threeAtomAngle x = 0 := by rw [threeAtomAngle_apply]; simp [x]
  have hang_x' : threeAtomAngle x' = 0 := by rw [threeAtomAngle_apply]; simp [x']
  have hrc_eq : threeAtomAngleRC x = threeAtomAngleRC x' := by
    rw [threeAtomAngleRC_apply, threeAtomAngleRC_apply, hang_x, hang_x']
  have hbl_x : threeAtomBondLength x = 1 := by rw [threeAtomBondLength_apply]; simp [x]
  have hbl_x' : threeAtomBondLength x' = 1 := by rw [threeAtomBondLength_apply]; simp [x']
  let c0 := threeAtomCoarseTarget β ε Abar (threeAtomAngleRC x) * (threeAtomFiberConst (β / 2) ε)⁻¹
  have hc0_pos : c0 ≠ 0 := mul_ne_zero (threeAtomCoarseTarget_pos Abar _).ne'
    (ENNReal.inv_ne_zero.mpr (threeAtomFiberConst_ne_top hβ2 hε))
  have hc0_top : c0 ≠ ⊤ := ENNReal.mul_ne_top (threeAtomCoarseTarget_ne_top hβ hε Abar _)
    (ENNReal.inv_ne_top.mpr (threeAtomFiberConst_pos (β / 2) ε).ne')
  have hfac_x : threeAtomCoarseTarget β ε Abar (threeAtomAngleRC x) *
      threeAtomReconDensity1 (β / 2) ε x (threeAtomAngleRC x) = c0 := by
    rw [threeAtomReconDensity1_apply, hbl_x]
    change threeAtomCoarseTarget β ε Abar (threeAtomAngleRC x) *
      ((threeAtomFiberConst (β / 2) ε)⁻¹ *
        ENNReal.ofReal (Real.exp (-((β / 2) / (2 * ε)) * ((1 : ℝ) - 1) ^ 2) *
          Real.exp (-((β / 2) / (2 * ε)) * (1 - 1) ^ 2))) = c0
    simp [c0]
  have hfac_x' : threeAtomCoarseTarget β ε Abar (threeAtomAngleRC x') *
      threeAtomReconDensity1 (β / 2) ε x' (threeAtomAngleRC x') =
      c0 * ENNReal.ofReal (Real.exp (-(β / (4 * ε)))) := by
    rw [← hrc_eq, threeAtomReconDensity1_apply, hbl_x']
    change threeAtomCoarseTarget β ε Abar (threeAtomAngleRC x) *
      ((threeAtomFiberConst (β / 2) ε)⁻¹ *
        ENNReal.ofReal (Real.exp (-((β / 2) / (2 * ε)) * ((2 : ℝ) - 1) ^ 2) *
          Real.exp (-((β / 2) / (2 * ε)) * (1 - 1) ^ 2))) = _
    rw [show Real.exp (-((β / 2) / (2 * ε)) * ((2 : ℝ) - 1) ^ 2) *
        Real.exp (-((β / 2) / (2 * ε)) * (1 - 1) ^ 2) = Real.exp (-(β / (4 * ε))) by
      simp only [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]; congr 1; ring,
      ← mul_assoc]
  have hμ_x : gibbsUnnormDensity β (threeAtomPotential ε) x =
      ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy 0)) := by
    rw [gibbsUnnormDensity_apply, threeAtomPotential_apply, hbl_x, hang_x]
    change ENNReal.ofReal (Real.exp (-β * ((1 / (2 * ε)) * ((1 : ℝ) - 1) ^ 2 +
      (1 / (2 * ε)) * (1 - 1) ^ 2 + threeAtomFreeEnergy 0))) = _
    simp
  have hμ_x' : gibbsUnnormDensity β (threeAtomPotential ε) x' =
      ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy 0) * Real.exp (-(β / (2 * ε)))) := by
    rw [gibbsUnnormDensity_apply, threeAtomPotential_apply, hbl_x', hang_x']
    change ENNReal.ofReal (Real.exp (-β * ((1 / (2 * ε)) * ((2 : ℝ) - 1) ^ 2 +
      (1 / (2 * ε)) * (1 - 1) ^ 2 + threeAtomFreeEnergy 0))) = _
    rw [← Real.exp_add]; congr 2; ring
  rw [hfac_x, hfac_x', hμ_x, hμ_x',
    show ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy 0)) *
        (c0 * ENNReal.ofReal (Real.exp (-(β / (4 * ε))))) =
      (ENNReal.ofReal (Real.exp (-β * threeAtomFreeEnergy 0)) *
        ENNReal.ofReal (Real.exp (-(β / (4 * ε))))) * c0 by ac_rfl,
    ENNReal.mul_div_mul_right _ _ hc0_pos hc0_top, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hpos_den : 0 < Real.exp (-β * threeAtomFreeEnergy 0) * Real.exp (-(β / (4 * ε))) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [← ENNReal.ofReal_div_of_pos hpos_den, ENNReal.ofReal_lt_one, div_lt_one hpos_den]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (Real.exp_pos _)
  have hq_pos : 0 < β / (4 * ε) := by positivity
  have htwo : β / (2 * ε) = 2 * (β / (4 * ε)) := by ring
  linarith

/-- **Theorem 1 instantiation on the three-atom molecule** (`\label{subsec:threeatom}`):
for any `0 < β`, `0 < ε`, `0 < σSq`, measurable approximate free energy `Abar` (including all
three `threeAtomFreeEnergy`, `threeAtomApproxFreeEnergy2`, `threeAtomApproxFreeEnergy3`),
measurable coarse drift `drift` (covering both Euler–Maruyama Langevin `q_0^1` and Brownian
`q_0^2` proposals in `\label{eq:coarseproposalmoves}`), and positive parameter `0 < β_rec`
(covering both `threeAtomReconDensity1 β ε` at `β_rec = β` and `threeAtomReconDensity2 β ε` at
`β_rec = β / 2`), `microMacroKernel` is a Markov kernel on `ℝ^3` that leaves
`gibbsMeasure β (threeAtomPotential ε)` invariant and is irreducible, general-state-space
aperiodic, Harris recurrent, and Birkhoff ergodic. -/
theorem threeAtom_microMacroKernel_convergence {β ε σSq β_rec : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ : 0 < σSq) (hβ_rec : 0 < β_rec)
    {Abar drift : ℝ → ℝ} (hAbar : Measurable Abar) (hdrift : Measurable drift) :
    let μ := gibbsUnnormDensity β (threeAtomPotential ε)
    let ξ := threeAtomAngleRC
    let μBar0 := threeAtomCoarseTarget β ε Abar
    let q0 := coarseGaussianProposal σSq drift
    let νBar := threeAtomReconDensity1 β_rec ε
    let K := microMacroKernel μ ξ μBar0 q0 νBar
    let πG := gibbsMeasure β (threeAtomPotential ε)
    ∃ _ : IsMarkovKernel K,
      K.Invariant πG ∧ Kernel.IsIrreducible πG K ∧ K.IsAperiodicGeneral ∧
      K.IsHarrisRecurrent πG ∧
      (∀ {g : EuclideanSpace ℝ (Fin 3) → ℝ}, Integrable g πG → ∀ x₀,
        ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x₀) K,
          Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (ω (k + 1))) atTop
            (𝓝 (∫ x, g x ∂πG))) := by
  have hμ0_m : Measurable (threeAtomCoarseTarget β ε Abar) := by
    change Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦
      threeAtomFiberConst β ε * ENNReal.ofReal (Real.exp (-β * Abar (z 0)))
    exact measurable_const.mul (((hAbar.comp
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable).const_mul (-β)).exp.ennreal_ofReal)
  exact microMacroKernel_convergence_of_bounds
    (measurable_gibbsUnnormDensity β (measurable_threeAtomPotential ε))
    (gibbsUnnormDensity_pos β (threeAtomPotential ε))
    (gibbsUnnormDensity_ne_top β (threeAtomPotential ε))
    (gibbsPartitionFun_threeAtomPotential_pos β ε)
    (gibbsPartitionFun_threeAtomPotential_ne_top hβ hε)
    isRegularReactionCoord_threeAtomAngleRC hμ0_m
    (fun _ _ ↦ threeAtomCoarseTarget_pos Abar _) (threeAtomCoarseTarget_ne_top hβ hε Abar)
    (measurable_uncurry_coarseGaussianProposal σSq hdrift)
    (fun _ _ _ _ ↦ coarseGaussianProposal_pos hσ drift _ _)
    (coarseGaussianProposal_ne_top σSq drift)
    (fun z ↦ (lintegral_coarseGaussianProposal_eq_one hσ drift z).le)
    (measurable_uncurry_threeAtomReconDensity1 β_rec ε)
    (fun y ↦ threeAtomReconDensity1_pos hβ_rec hε y _)
    (fun y ↦ threeAtomReconDensity1_ne_top β_rec ε y _)
    (lintegral_threeAtomReconDensity1_le_one hβ_rec hε)

end ThreeAtomSystem

end Papers.arxiv_2002_09324
