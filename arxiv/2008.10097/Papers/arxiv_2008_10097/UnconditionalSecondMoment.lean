module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.PoissonApproximationExt
public import Papers.arxiv_2008_10097.EdgeOrbits
public import Papers.arxiv_2008_10097.PoissonMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Unconditional Second Moment Method and Short-Orbit Obstructions

This module formalizes Section 3 and Appendix A.2 of *Testing Correlation of Unlabeled Random
Graphs* (Wu, Xu,
Yu, `arXiv:2008.10097v4`):

1. Cycle-count bridge & relabeling (`nodeOrbitCount_eq_cycleCount`, `prodRelabelGraphEquiv`).
2. Orbit second-moment formulas (`eq:secondwm`, `eq:seconder`, `eq:1lower2`, `eq:2lower2`,
   `tendsto_gaussian_exp_ge_three_one`, `tendsto_er_exp_ge_three_one`).
3. Poisson bounds on `(N_1, N_2)` (`prop:n1n2_weak_detection`, `eq:n1n2_{a_omega_1,a_0,main}`).
4. Unconditional second-moment impossibility (`thm:unconditional_second_moment`).
5. Short-orbit blow-up (`sec:obstruction`, `eq:second_moment_blow_up_short_orbits`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePermFinUncond (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Measurable singletons on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSingletonClassPermFinUncond (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Cycle-Count Bridge and Measure-Preserving Relabeling -/

/-- For every `σ : Equiv.Perm V` and `m : ℕ`, `nodeOrbitCount σ m` equals `σ.cycleCount m`. -/
private lemma nodeOrbitCount_eq_cycleCount {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (m : ℕ) : nodeOrbitCount σ m = σ.cycleCount m := by
  rw [nodeOrbitCount_def, Equiv.Perm.cycleCount_eq_card_cycleOrbit_filter]

/-- Measurable equivalence on graph pairs `(A, B) ↦ (A, relabelGraph π B)`. -/
def prodRelabelGraphEquiv {V α : Type*} [MeasurableSpace α] (π : Equiv.Perm V) :
    ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)) ≃ᵐ ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :=
  (MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ α) (graphEdgePerm π)⁻¹)

@[simp]
theorem prodRelabelGraphEquiv_apply {V α : Type*} [MeasurableSpace α]
    (π : Equiv.Perm V) (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :
    prodRelabelGraphEquiv π p = (p.1, relabelGraph π p.2) := by
  ext e <;> [rfl; (change (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ α)
    (graphEdgePerm π)⁻¹) p.2 e = _; rw [MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]; rfl)]

/-- Relabeling the second graph by `π : Equiv.Perm V` preserves any i.i.d. null product measure. -/
theorem measurePreserving_prod_relabelGraph {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (μ₀ : Measure α) [SigmaFinite μ₀] (π : Equiv.Perm V) :
    MeasurePreserving (prodRelabelGraphEquiv (α := α) π)
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀))
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)) :=
  (MeasurePreserving.id _).prod
    (measurePreserving_piCongrLeft (fun _ : OffDiagSym2 V ↦ μ₀) (graphEdgePerm π)⁻¹)

/-- Under `(π₁, π₂) ~ uniformMeasure V × uniformMeasure V`, `π₁⁻¹ * π₂` has law `uniformMeasure V`.
-/
theorem map_inv_mul_prod_uniformMeasure (V : Type*) [Finite V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    ((Equiv.Perm.uniformMeasure V).prod (Equiv.Perm.uniformMeasure V)).map
        (fun q : Equiv.Perm V × Equiv.Perm V ↦ q.1⁻¹ * q.2) = Equiv.Perm.uniformMeasure V := by
  refine Measure.ext fun s hs ↦ ?_
  have hmeas : Measurable (fun q : Equiv.Perm V × Equiv.Perm V ↦ q.1⁻¹ * q.2) :=
    measurable_of_finite _
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hslice (π₁ : Equiv.Perm V) : Equiv.Perm.uniformMeasure V (Prod.mk π₁ ⁻¹'
      ((fun q : Equiv.Perm V × Equiv.Perm V ↦ q.1⁻¹ * q.2) ⁻¹' s)) =
      Equiv.Perm.uniformMeasure V s := by
    change Equiv.Perm.uniformMeasure V ((π₁⁻¹ * ·) ⁻¹' s) = _
    rw [← Measure.map_apply (measurable_of_finite _) hs, Equiv.Perm.map_mulLeft_uniformMeasure]
  rw [lintegral_congr hslice, lintegral_const, measure_univ, mul_one]

private lemma prod_mul_prod_eq_prod_edgePairFactor {V α : Type*} [Fintype V] [DecidableEq V]
    (L : α → α → ℝ) (π₁ π₂ : Equiv.Perm V) (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :
    (∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π₁ e))) *
        (∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π₂ e))) =
      ∏ e : OffDiagSym2 V, edgePairFactor L (π₁⁻¹ * π₂) (p.1, relabelGraph π₁ p.2) e := by
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hcomp : graphEdgePerm π₁ (graphEdgePerm (π₁⁻¹ * π₂) e) = graphEdgePerm π₂ e := by
    change (graphEdgePerm π₁ * graphEdgePerm (π₁⁻¹ * π₂)) e = _
    rw [← graphEdgePerm_mul, mul_inv_cancel_left]
  simp only [edgePairFactor_def, relabelGraph_apply, hcomp, mul_comm]

private lemma average_pair_inv_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (g : Equiv.Perm V → ℝ) :
    (((Fintype.card V).factorial : ℝ)⁻¹) ^ 2 *
        ∑ π₁ : Equiv.Perm V, ∑ π₂ : Equiv.Perm V, g (π₁⁻¹ * π₂) =
      ∫ σ, g σ ∂Equiv.Perm.uniformMeasure V := by
  have hsum (π₁ : Equiv.Perm V) :
      ∑ π₂ : Equiv.Perm V, g (π₁⁻¹ * π₂) = ∑ σ : Equiv.Perm V, g σ :=
    Equiv.sum_comp (Equiv.mulLeft π₁⁻¹) g
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
    Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card V))]

private lemma measurable_edgeProd {V α : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace α]
    {L : α → α → ℝ} (hL_meas : Measurable fun q : α × α ↦ L q.1 q.2) (π : Equiv.Perm V) :
    Measurable (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦
      ∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π e))) := by
  refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  have h1 : Measurable (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦ p.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have h2 : Measurable
      (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦ p.2 (graphEdgePerm π e)) :=
    (measurable_pi_apply (graphEdgePerm π e)).comp measurable_snd
  exact hL_meas.comp (h1.prodMk h2)

private lemma mixture_secondMoment_eq_orbitProd {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {L : α → α → ℝ} (hL_meas : Measurable fun q : α × α ↦ L q.1 q.2) (hL_nn : ∀ a b, 0 ≤ L a b)
    (hint_pair : ∀ σ : Equiv.Perm V, Integrable (fun p ↦ ∏ e : OffDiagSym2 V,
      edgePairFactor L σ p e)
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀))) :
    let Q := (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)
    let P := Q.withDensity (fun p ↦ ENNReal.ofReal
      (∫ π, ∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π e))
        ∂Equiv.Perm.uniformMeasure V))
    P ≪ Q ∧ Integrable (fun p ↦ (P.rnDeriv Q p).toReal ^ 2) Q ∧
    ∫ p, (P.rnDeriv Q p).toReal ^ 2 ∂Q =
      ∫ σ, (∏ O ∈ allEdgeOrbits σ, ∫ p, orbitFactor L σ O p ∂Q)
        ∂Equiv.Perm.uniformMeasure V := by
  intro Q P
  let f (π : Equiv.Perm V) (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :=
    ∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π e))
  let g p := (((Fintype.card V).factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm V, f π p
  have hg_eq p : (∫ π, f π p ∂Equiv.Perm.uniformMeasure V) = g p := by
    rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
  have hg_meas : Measurable g := measurable_const.mul
    (Finset.measurable_sum Finset.univ fun π _ ↦ measurable_edgeProd hL_meas π)
  have hg_nn p : 0 ≤ g p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hL_nn _ _)
  have hP' : P = Q.withDensity (fun p ↦ ENNReal.ofReal (g p)) :=
    congrArg (fun h : _ → ℝ ↦ Q.withDensity (fun p ↦ ENNReal.ofReal (h p))) (funext hg_eq)
  have hrn_ae : (fun p ↦ (P.rnDeriv Q p).toReal) =ᵐ[Q] g := by
    rw [hP']; filter_upwards [Q.rnDeriv_withDensity hg_meas.ennreal_ofReal] with p hp
    rw [hp, ENNReal.toReal_ofReal (hg_nn p)]
  have hg_sq_eq : (fun p ↦ g p ^ 2) = fun p ↦ (((Fintype.card V).factorial : ℝ)⁻¹) ^ 2 *
      ∑ π₁ : Equiv.Perm V, ∑ π₂ : Equiv.Perm V, f π₁ p * f π₂ p := funext fun p ↦ by
    dsimp only [g]; rw [mul_pow, sq (∑ π : Equiv.Perm V, f π p), Finset.sum_mul_sum]
  have hcomp_pair (π₁ π₂ : Equiv.Perm V) : (fun p ↦ f π₁ p * f π₂ p) =
      fun p ↦ ∏ e : OffDiagSym2 V, edgePairFactor L (π₁⁻¹ * π₂) (prodRelabelGraphEquiv π₁ p) e :=
    funext fun p ↦ (prodRelabelGraphEquiv_apply π₁ p).symm ▸
      prod_mul_prod_eq_prod_edgePairFactor L π₁ π₂ p
  have hmp_Q (π₁ : Equiv.Perm V) := measurePreserving_prod_relabelGraph (V := V) μ₀ π₁
  have hint_f12 (π₁ π₂ : Equiv.Perm V) : Integrable (fun p ↦ f π₁ p * f π₂ p) Q :=
    (hcomp_pair π₁ π₂) ▸
      ((hmp_Q π₁).integrable_comp_emb (prodRelabelGraphEquiv π₁).measurableEmbedding).mpr
        (hint_pair (π₁⁻¹ * π₂))
  have hint_gsq : Integrable (fun p ↦ g p ^ 2) Q := hg_sq_eq ▸
    (integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint_f12 _ _).const_mul _
  have hrn_sq_ae : (fun p ↦ (P.rnDeriv Q p).toReal ^ 2) =ᵐ[Q] fun p ↦ g p ^ 2 :=
    hrn_ae.mono fun _ hp ↦ by simp only [hp]
  refine ⟨hP' ▸ withDensity_absolutelyContinuous Q _, hint_gsq.congr hrn_sq_ae.symm, ?_⟩
  rw [integral_congr_ae hrn_sq_ae, hg_sq_eq, integral_const_mul,
    integral_finsetSum _ fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦ hint_f12 π₁ π₂]
  rw [Finset.sum_congr rfl fun π₁ _ ↦ (integral_finsetSum _ fun π₂ _ ↦ hint_f12 π₁ π₂).trans
    (Finset.sum_congr rfl fun π₂ _ ↦ (congrArg (integral Q) (hcomp_pair π₁ π₂)).trans
      (((hmp_Q π₁).integral_comp' _).trans (integral_prod_orbitFactor_eq μ₀ hL_meas _)))]
  exact average_pair_inv_mul_eq (fun σ ↦ ∏ O ∈ allEdgeOrbits σ, ∫ p, orbitFactor L σ O p ∂Q)

/-! ### 2. Unconditional Second-Moment Orbit Formulas and `k ≥ 3` Bounds -/

private lemma card_mem_Icc_of_mem_allEdgeOrbits {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {O : Finset (OffDiagSym2 V)} (hO : O ∈ allEdgeOrbits σ) :
    #O ∈ Finset.Icc 1 ((Fintype.card V).choose 2) := by
  rw [allEdgeOrbits_def] at hO
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  rw [Finset.mem_Icc, card_edgeOrbit]
  exact ⟨(graphEdgePerm σ).cycleLength_pos e₀,
    ((graphEdgePerm σ).cycleLength_le_card e₀).trans_eq Sym2.card_subtype_not_diag⟩

/-- Grouping any orbit-length product over `allEdgeOrbits σ` by orbit length
`k ∈ Icc 1 ((Fintype.card V).choose 2)`. -/
theorem prod_allEdgeOrbits_eq_prod_Icc {V M : Type*} [Fintype V] [DecidableEq V] [CommMonoid M]
    (σ : Equiv.Perm V) (φ : ℕ → M) :
    (∏ O ∈ allEdgeOrbits σ, φ (#O)) =
      ∏ k ∈ Finset.Icc 1 ((Fintype.card V).choose 2), (φ k) ^ (edgeOrbitCount σ k) := by
  rw [← Finset.prod_fiberwise_of_maps_to (fun _ hO ↦ card_mem_Icc_of_mem_allEdgeOrbits hO)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_congr rfl (fun _ hO ↦ by rw [(Finset.mem_filter.mp hO).2]),
    Finset.prod_const, ← edgeOrbitCount_def]

private lemma integrable_gaussian_prod_edgePairFactor {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm V) :
    Integrable (fun p ↦ ∏ e : OffDiagSym2 V, edgePairFactor (gaussianEdgeLR ρ) σ p e)
      (gaussianNullMeasure V) := by
  by_contra hnot; have h0 := integral_undef hnot
  rw [gaussianNullMeasure_def, integral_prod_orbitFactor_eq (gaussianReal 0 1)
    (measurable_gaussianEdgeLR ρ) σ, ← gaussianNullMeasure_def] at h0
  refine (Finset.prod_pos fun O hO ↦ ?_).ne' h0
  rw [allEdgeOrbits_def] at hO; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  rw [gaussian_integral_orbitFactor hρ σ e₀]
  have h1 : |ρ ^ (2 * #(edgeOrbit σ e₀))| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg ρ) hρ (Nat.mul_pos (by decide)
      ((card_edgeOrbit σ e₀).symm ▸ (graphEdgePerm σ).cycleLength_pos e₀)).ne'
  exact inv_pos.mpr (by linarith [(abs_lt.mp h1).2])

/-- **Gaussian Wigner unconditional second-moment orbit formula**. -/
theorem gaussian_secondMoment_eq_orbitProd (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianPlantedMeasure V ρ ≪ gaussianNullMeasure V ∧
    Integrable
      (fun p ↦ ((gaussianPlantedMeasure V ρ).rnDeriv (gaussianNullMeasure V) p).toReal ^ 2)
      (gaussianNullMeasure V) ∧
    ∫ p, ((gaussianPlantedMeasure V ρ).rnDeriv (gaussianNullMeasure V) p).toReal ^ 2
        ∂gaussianNullMeasure V =
      ∫ σ, (∏ O ∈ allEdgeOrbits σ, (1 - ρ ^ (2 * #O))⁻¹) ∂Equiv.Perm.uniformMeasure V := by
  rw [gaussianNullMeasure_def, gaussianPlantedMeasure_eq_withDensity V hρ, gaussianNullMeasure_def]
  obtain ⟨hac, hint, heq⟩ := mixture_secondMoment_eq_orbitProd (V := V) (gaussianReal 0 1)
    (measurable_gaussianEdgeLR ρ) (fun a b ↦ (gaussianEdgeLR_pos hρ a b).le)
    (fun σ ↦ by
      rw [← gaussianNullMeasure_def V]; exact integrable_gaussian_prod_edgePairFactor hρ σ)
  refine ⟨hac, hint, heq.trans (integral_congr_ae (ae_of_all _ fun σ ↦
    Finset.prod_congr rfl fun O hO ↦ ?_))⟩
  rw [allEdgeOrbits_def] at hO; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  simpa [gaussianNullMeasure_def V] using gaussian_integral_orbitFactor hρ σ e₀

/-- Grouped orbit-count form of `gaussian_secondMoment_eq_orbitProd`. -/
theorem gaussian_secondMoment_eq_orbitCountProd (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p, ((gaussianPlantedMeasure V ρ).rnDeriv (gaussianNullMeasure V) p).toReal ^ 2
        ∂gaussianNullMeasure V =
      ∫ σ, (∏ k ∈ Finset.Icc 1 ((Fintype.card V).choose 2),
          ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k)) ∂Equiv.Perm.uniformMeasure V :=
  (gaussian_secondMoment_eq_orbitProd V hρ).2.2.trans (integral_congr_ae (ae_of_all _
    fun σ ↦ prod_allEdgeOrbits_eq_prod_Icc σ (fun k ↦ (1 - ρ ^ (2 * k))⁻¹)))

/-- **Erdős–Rényi unconditional second-moment orbit formula**. -/
theorem er_secondMoment_eq_orbitProd (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    erPlantedMeasure V p s ≪ erNullMeasure V p s ∧
    Integrable
      (fun q ↦ ((erPlantedMeasure V p s).rnDeriv (erNullMeasure V p s) q).toReal ^ 2)
      (erNullMeasure V p s) ∧
    ∫ q, ((erPlantedMeasure V p s).rnDeriv (erNullMeasure V p s) q).toReal ^ 2
        ∂erNullMeasure V p s =
      ∫ σ, (∏ O ∈ allEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) ∂Equiv.Perm.uniformMeasure V := by
  rw [erNullMeasure_def, erPlantedMeasure_eq_withDensity V hp hps, erNullMeasure_def]
  obtain ⟨hac, hint, heq⟩ := mixture_secondMoment_eq_orbitProd (V := V)
    (bernoulliMeasure true false (unitIntervalMul p s))
    (measurable_of_finite _) (erEdgeLR_nonneg p s)
    (fun _ ↦ Integrable.of_finite)
  refine ⟨hac, hint, heq.trans (integral_congr_ae (ae_of_all _ fun σ ↦
    Finset.prod_congr rfl fun O hO ↦ ?_))⟩
  rw [allEdgeOrbits_def] at hO; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  simpa [erNullMeasure_def V p s] using er_integral_orbitFactor hp hps σ e₀

/-- Grouped orbit-count form of `er_secondMoment_eq_orbitProd`. -/
theorem er_secondMoment_eq_orbitCountProd (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    ∫ q, ((erPlantedMeasure V p s).rnDeriv (erNullMeasure V p s) q).toReal ^ 2
        ∂erNullMeasure V p s =
      ∫ σ, (∏ k ∈ Finset.Icc 1 ((Fintype.card V).choose 2),
          (1 + erCorr p s ^ (2 * k)) ^ (edgeOrbitCount σ k)) ∂Equiv.Perm.uniformMeasure V :=
  (er_secondMoment_eq_orbitProd V hp hps).2.2.trans (integral_congr_ae (ae_of_all _
    fun σ ↦ prod_allEdgeOrbits_eq_prod_Icc σ (fun k ↦ 1 + erCorr p s ^ (2 * k))))

private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast two_mul_choose_two n ▸ Nat.mul_le_mul_left n (Nat.sub_le n 1)
  linarith

private lemma sum_edgeOrbitCount_Icc_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) :
    ∑ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), edgeOrbitCount σ k ≤
      (Fintype.card V).choose 2 := by
  simp_rw [edgeOrbitCount_def]; let S := (allEdgeOrbits σ).filter fun O ↦ 3 ≤ #O
  have hsum : ∑ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2),
      #{O ∈ allEdgeOrbits σ | #O = k} = #S := by
    rw [Finset.card_eq_sum_card_fiberwise fun O hO ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hO).2,
        (Finset.mem_Icc.mp (card_mem_Icc_of_mem_allEdgeOrbits (Finset.mem_filter.mp hO).1)).2⟩]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card (Finset.ext fun O ↦ ?_)
    simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a, b ▸ (Finset.mem_Icc.mp hk).1⟩, b⟩,
      fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩⟩
  have hcard : #(allEdgeOrbits σ) ≤ (Fintype.card V).choose 2 := by
    rw [allEdgeOrbits_def]
    exact le_trans Finset.card_image_le
      (by rw [Finset.card_univ]; exact (Sym2.card_subtype_not_diag (α := V)).le)
  exact hsum ▸ (Finset.card_filter_le _ _).trans hcard

private lemma edgeOrbitCount_eq_zero_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {k : ℕ} (hk : (Fintype.card V).choose 2 < k) : edgeOrbitCount σ k = 0 := by
  rw [edgeOrbitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun O hO _ ↦ by have := (Finset.mem_Icc.mp (card_mem_Icc_of_mem_allEdgeOrbits hO)).2; omega

private lemma prod_Icc_one_split_one_two_three {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (φ : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 1 ((Fintype.card V).choose 2), (φ k) ^ (edgeOrbitCount σ k)) =
      (φ 1) ^ (edgeOrbitCount σ 1) * (φ 2) ^ (edgeOrbitCount σ 2) *
        ∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), (φ k) ^ (edgeOrbitCount σ k) := by
  set m := max 2 ((Fintype.card V).choose 2)
  have hext (a : ℕ) : (∏ k ∈ Finset.Icc a ((Fintype.card V).choose 2),
      (φ k) ^ (edgeOrbitCount σ k)) = ∏ k ∈ Finset.Icc a m, (φ k) ^ (edgeOrbitCount σ k) :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hk hnot ↦ by
      simp only [Finset.mem_Icc] at hk hnot
      rw [edgeOrbitCount_eq_zero_of_lt σ (by omega), pow_zero]
  rw [hext 1, hext 3, show Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]

/-- **Gaussian `k ≥ 3` orbit-product upper bound**. -/
theorem gaussian_prod_ge_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm V) :
    (∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2),
        ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k)) ≤
      Real.exp ((Fintype.card V : ℝ) ^ 2 * ρ ^ 6 / (2 * (1 - ρ ^ 6))) := by
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hρ6_lt : ρ ^ 6 < 1 := (show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring) ▸
    pow_lt_one₀ (sq_nonneg ρ) hρ2_lt (by decide)
  have h1ρ6 : 0 < 1 - ρ ^ 6 := sub_pos.mpr hρ6_lt
  have hbase_exp : (1 - ρ ^ 6)⁻¹ ≤ Real.exp (ρ ^ 6 / (1 - ρ ^ 6)) :=
    (show (1 - ρ ^ 6)⁻¹ = ρ ^ 6 / (1 - ρ ^ 6) + 1 by field_simp [h1ρ6.ne']; ring) ▸
      Real.add_one_le_exp _
  have hk_lt (k : ℕ) (hk : 3 ≤ k) : ρ ^ (2 * k) < 1 :=
    (pow_mul ρ 2 k).symm ▸ pow_lt_one₀ (sq_nonneg ρ) hρ2_lt (by omega)
  calc (∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2),
          ((1 - ρ ^ (2 * k))⁻¹) ^ (edgeOrbitCount σ k))
      ≤ ∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), ((1 - ρ ^ 6)⁻¹) ^ (edgeOrbitCount σ k) :=
        Finset.prod_le_prod₀ (fun k hk ↦ pow_nonneg
            (inv_nonneg.mpr (by linarith [hk_lt k (Finset.mem_Icc.mp hk).1])) _) fun k hk ↦ by
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1; have hlt := hk_lt k hk3
          have hpow_le : ρ ^ (2 * k) ≤ ρ ^ 6 := (pow_mul ρ 2 k).symm ▸
            (show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring) ▸ pow_le_pow_of_le_one (sq_nonneg ρ) hρ2_lt.le hk3
          exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ h1ρ6 (by linarith)) _
    _ = ((1 - ρ ^ 6)⁻¹) ^ (∑ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), edgeOrbitCount σ k) :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ ((1 - ρ ^ 6)⁻¹) ^ ((Fintype.card V).choose 2) :=
        pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨h1ρ6, sub_le_self 1 (by positivity)⟩)
          (sum_edgeOrbitCount_Icc_three_le σ)
    _ ≤ (Real.exp (ρ ^ 6 / (1 - ρ ^ 6))) ^ ((Fintype.card V).choose 2) :=
        pow_le_pow_left₀ (by positivity) hbase_exp _
    _ = Real.exp (((Fintype.card V).choose 2 : ℝ) * (ρ ^ 6 / (1 - ρ ^ 6))) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((Fintype.card V : ℝ) ^ 2 * ρ ^ 6 / (2 * (1 - ρ ^ 6))) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (choose_two_le_sq_div_two (Fintype.card V))
          (div_nonneg (by positivity) h1ρ6.le)).trans_eq (by field_simp [h1ρ6.ne']))

/-- **Erdős–Rényi `k ≥ 3` orbit-product upper bound**. -/
theorem er_prod_ge_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) :
    (∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2),
        (1 + erCorr p s ^ (2 * k)) ^ (edgeOrbitCount σ k)) ≤
      Real.exp ((Fintype.card V : ℝ) ^ 2 * erCorr p s ^ 6 / 2) := by
  set ρ := erCorr p s; have hρ0 : 0 ≤ ρ := erCorr_nonneg p s; have hρ1 : ρ ≤ 1 := erCorr_le_one p s
  calc (∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), (1 + ρ ^ (2 * k)) ^ (edgeOrbitCount σ k))
      ≤ ∏ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), (1 + ρ ^ 6) ^ (edgeOrbitCount σ k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by positivity) _) fun k hk ↦ pow_le_pow_left₀
          (by positivity) (add_le_add_right (pow_le_pow_of_le_one hρ0 hρ1
            (by have := (Finset.mem_Icc.mp hk).1; omega)) 1) _
    _ = (1 + ρ ^ 6) ^ (∑ k ∈ Finset.Icc 3 ((Fintype.card V).choose 2), edgeOrbitCount σ k) :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + ρ ^ 6) ^ ((Fintype.card V).choose 2) :=
        pow_le_pow_right₀ (by linarith [pow_nonneg hρ0 6]) (sum_edgeOrbitCount_Icc_three_le σ)
    _ ≤ (Real.exp (ρ ^ 6)) ^ ((Fintype.card V).choose 2) :=
        pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ Real.exp ((Fintype.card V : ℝ) ^ 2 * ρ ^ 6 / 2) := (Real.exp_nat_mul _ _).symm ▸
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
          (choose_two_le_sq_div_two (Fintype.card V)) (pow_nonneg hρ0 6)).trans_eq (by ring))

/-- Asymptotic `1 + o(1)` limit for the Gaussian `k ≥ 3` factor under `n^2 * ρ^6 → 0`. -/
theorem tendsto_gaussian_exp_ge_three_one {ρ : ℕ → ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ n) ^ 6) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 2 * (ρ n) ^ 6 / (2 * (1 - (ρ n) ^ 6))))
      atTop (𝓝 1) := by
  have hρ6_zero : Tendsto (fun n : ℕ ↦ (ρ n) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    refine (eventually_ge_atTop 1).mono fun n hn ↦ le_mul_of_one_le_left (by positivity) ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hden : Tendsto (fun n : ℕ ↦ 2 * (1 - (ρ n) ^ 6)) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ6_zero).const_mul 2
  have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ n) ^ 6 / (2 * (1 - (ρ n) ^ 6))) atTop (𝓝 0) :=
    by simpa only [div_eq_mul_inv, zero_mul] using hlim.mul (hden.inv₀ two_ne_zero)
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg

/-- Asymptotic `1 + o(1)` limit for the Erdős–Rényi `k ≥ 3` factor under `n^2 * ρ^6 → 0`. -/
theorem tendsto_er_exp_ge_three_one {ρ : ℕ → ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ n) ^ 6) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 2 * (ρ n) ^ 6 / 2)) atTop (𝓝 1) := by
  have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ n) ^ 6 / 2) atTop (𝓝 0) := by
    simpa using hlim.div_const 2
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg

/-- **Simplified Gaussian unconditional second-moment upper bound**. -/
theorem gaussian_secondMoment_le_exp_n1n2 (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ : ℝ} (hρ : |ρ| < 1) :
    let τ := ρ ^ 2 / (1 - ρ ^ 2)
    ∫ p, ((gaussianPlantedMeasure V ρ).rnDeriv (gaussianNullMeasure V) p).toReal ^ 2
        ∂gaussianNullMeasure V ≤
      Real.exp ((Fintype.card V : ℝ) ^ 2 * ρ ^ 6 / (2 * (1 - ρ ^ 6))) *
        ∫ σ, Real.exp (τ * (edgeOrbitCount σ 1 : ℝ) + τ ^ 2 * (edgeOrbitCount σ 2 : ℝ))
          ∂Equiv.Perm.uniformMeasure V := by
  intro τ; have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have h1ρ4 : 0 < 1 - ρ ^ 4 := (show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring) ▸ by positivity
  have h1_le : (1 - ρ ^ 2)⁻¹ ≤ Real.exp τ :=
    (show (1 - ρ ^ 2)⁻¹ = τ + 1 by dsimp [τ]; field_simp [h1ρ2.ne']; ring) ▸ Real.add_one_le_exp _
  have h2_le : (1 - ρ ^ 4)⁻¹ ≤ Real.exp (τ ^ 2) := by
    have heq : (1 - ρ ^ 4)⁻¹ = ρ ^ 4 / (1 - ρ ^ 4) + 1 := by field_simp [h1ρ4.ne']; ring
    have hdiv : ρ ^ 4 / (1 - ρ ^ 4) ≤ τ ^ 2 :=
      (show τ ^ 2 = ρ ^ 4 / (1 - ρ ^ 2) ^ 2 by dsimp [τ]; rw [div_pow]; ring) ▸
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1ρ2)
          (by nlinarith [sq_nonneg ρ, sq_nonneg (ρ ^ 2)])
    exact (by linarith : (1 - ρ ^ 4)⁻¹ ≤ τ ^ 2 + 1).trans (Real.add_one_le_exp _)
  rw [gaussian_secondMoment_eq_orbitCountProd V hρ, ← integral_const_mul]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  rw [prod_Icc_one_split_one_two_three σ (fun k ↦ (1 - ρ ^ (2 * k))⁻¹), mul_comm (Real.exp _)]
  refine mul_le_mul ?_ (gaussian_prod_ge_three_le hρ σ) ?_ (by positivity)
  · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h1_le _)
      (pow_le_pow_left₀ (by positivity) h2_le _) (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf)
  · refine Finset.prod_nonneg fun k hk ↦ pow_nonneg (inv_nonneg.mpr (by
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlt : ρ ^ (2 * k) < 1 := (pow_mul ρ 2 k).symm ▸
        pow_lt_one₀ (sq_nonneg ρ) (by nlinarith [sq_abs ρ, abs_nonneg ρ]) (by omega)
      linarith)) _

/-- **Simplified Erdős–Rényi unconditional second-moment upper bound**. -/
theorem er_secondMoment_le_exp_n1n2 (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    let ρ := erCorr p s
    ∫ q, ((erPlantedMeasure V p s).rnDeriv (erNullMeasure V p s) q).toReal ^ 2
        ∂erNullMeasure V p s ≤
      Real.exp ((Fintype.card V : ℝ) ^ 2 * ρ ^ 6 / 2) *
        ∫ σ, Real.exp (ρ ^ 2 * (edgeOrbitCount σ 1 : ℝ) + ρ ^ 4 * (edgeOrbitCount σ 2 : ℝ))
          ∂Equiv.Perm.uniformMeasure V := by
  intro ρ; rw [er_secondMoment_eq_orbitCountProd V hp hps, ← integral_const_mul]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  rw [prod_Icc_one_split_one_two_three σ (fun k ↦ 1 + ρ ^ (2 * k)), mul_comm (Real.exp _)]
  have hρ0 : 0 ≤ ρ := erCorr_nonneg p s
  refine mul_le_mul ?_ (er_prod_ge_three_le p s σ)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _) (by positivity)
  have h1_le : 1 + ρ ^ (2 * 1) ≤ Real.exp (ρ ^ 2) := by
    rw [mul_one, add_comm]; exact Real.add_one_le_exp _
  have h2_le : 1 + ρ ^ (2 * 2) ≤ Real.exp (ρ ^ 4) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h1_le _)
    (pow_le_pow_left₀ (by positivity) h2_le _) (by positivity) (by positivity)).trans_eq
    (by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf)

/-! ### 3. Poisson-Approximation Bounds on `N_1` and `N_2` (`prop:n1n2_weak_detection`) -/

/-- Upper bound `N_2 ≤ |V| * n_2 + |V|` used in `prop:n1n2_weak_detection` (`main.tex` L8532). -/
theorem edgeOrbitCount_two_le {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    edgeOrbitCount σ 2 ≤ Fintype.card V * nodeOrbitCount σ 2 + Fintype.card V := by
  let F₁ := Finset.univ.filter (fun v : V ↦ σ.cycleLength v = 1)
  let F₂ := Finset.univ.filter (fun v : V ↦ σ.cycleLength v = 2)
  have hdisj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard12 : nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2 ≤ Fintype.card V := by
    have hc1 : #F₁ = nodeOrbitCount σ 1 := by
      rw [nodeOrbitCount_eq_cycleCount, ← σ.mul_cycleCount_eq_card_filter 1, one_mul]
    have hc2 : #F₂ = 2 * nodeOrbitCount σ 2 :=
      nodeOrbitCount_eq_cycleCount σ 2 ▸ (σ.mul_cycleCount_eq_card_filter 2).symm
    have := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ (F₁ ∪ F₂))
    omega
  have hc4 : 4 * nodeOrbitCount σ 4 ≤ Fintype.card V := by
    have := Finset.card_le_univ (Finset.univ.filter fun v : V ↦ σ.cycleLength v = 4)
    rwa [← σ.mul_cycleCount_eq_card_filter 4, ← nodeOrbitCount_eq_cycleCount] at this
  have hchoose : 2 * (nodeOrbitCount σ 2).choose 2 ≤ nodeOrbitCount σ 2 * nodeOrbitCount σ 2 :=
    two_mul_choose_two _ ▸ Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  rw [edgeOrbitCount_two]; nlinarith [show nodeOrbitCount σ 2 + nodeOrbitCount σ 1 ≤
    Fintype.card V by omega]

private lemma integral_exp_mul_poissonMeasure (lam : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure lam) ∧
    ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂poissonMeasure lam =
      Real.exp ((lam : ℝ) * (Real.exp t - 1)) := by
  have hint := integrable_add_mul_pow_mul_exp_poissonMeasure (lam := lam)
    (a := 1) (b := 0) (α := t) zero_le_one le_rfl (by simp)
  simp only [zero_mul, add_zero, one_pow, one_mul] at hint; refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  have hcongr : (fun k : ℕ ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) *
      Real.exp (t * (k : ℝ))) = fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * (Real.exp t) ^ k :=
    funext fun k ↦ by rw [mul_comm t (k : ℝ), Real.exp_nat_mul]
  rw [hcongr, (TauCeti.Probability.hasSum_pow_poissonMeasure lam (Real.exp t)).tsum_eq,
    mul_comm (Real.exp t - 1)]

private lemma lintegral_mul_poissonCycleMeasure_two {f₀ f₁ : ℕ → ℝ}
    (hf₀ : ∀ k, 0 ≤ f₀ k) (hf₁ : ∀ k, 0 ≤ f₁ k)
    (hi₀ : Integrable f₀ (poissonMeasure 1)) (hi₁ : Integrable f₁ (poissonMeasure (2⁻¹))) :
    ∫⁻ z : Fin 2 → ℕ, ENNReal.ofReal (f₀ (z 0) * f₁ (z 1)) ∂Equiv.Perm.poissonCycleMeasure 2 =
      ENNReal.ofReal ((∫ k, f₀ k ∂poissonMeasure 1) * (∫ k, f₁ k ∂poissonMeasure (2⁻¹))) := by
  let F : Fin 2 → ℕ → ℝ≥0∞ :=
    fun j k ↦ if j = 0 then ENNReal.ofReal (f₀ k) else ENNReal.ofReal (f₁ k)
  simp_rw [show ∀ z : Fin 2 → ℕ, ENNReal.ofReal (f₀ (z 0) * f₁ (z 1)) = ∏ j : Fin 2, F j (z j) from
    fun z ↦ by rw [Fin.prod_univ_two, ENNReal.ofReal_mul (hf₀ (z 0))]; simp [F]]
  rw [Equiv.Perm.poissonCycleMeasure_def,
    TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ measurable_of_countable _),
    Fin.prod_univ_two, show F 0 = fun k ↦ ENNReal.ofReal (f₀ k) by ext k; simp [F],
    show F 1 = fun k ↦ ENNReal.ofReal (f₁ k) by ext k; simp [F],
    show (0 : Fin 2).val + 1 = (1 : ℝ≥0) by simp, inv_one,
    show (((1 : Fin 2).val + 1 : ℝ≥0)⁻¹) = 2⁻¹ by simp; norm_num,
    ← ofReal_integral_eq_lintegral_ofReal hi₀ (ae_of_all _ hf₀),
    ← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ hf₁),
    ← ENNReal.ofReal_mul (integral_nonneg hf₀)]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.sqrt_eq_rpow, Real.log_rpow hx, ← Real.sqrt_eq_rpow] at this; linarith

private lemma exists_n1n2_poisson_decomp {μ ν τ : ℕ → ℝ} {a b : ℕ → ℕ}
    (hμ : ∀ᶠ n in atTop, 0 ≤ μ n) (hν : ∀ᶠ n in atTop, 0 ≤ ν n) (hτ : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ n) ^ 2) atTop (𝓝 0))
    (hb_le : ∀ᶠ n in atTop, 1 ≤ b n ∧ b n ≤ n) (hb_top : Tendsto b atTop atTop)
    (hb_cond : ∀ᶠ n in atTop, μ n * (b n : ℝ) + ν n + 2 - Real.log (b n : ℝ) ≤ 0) :
    ∃ c₁ c₂ err : ℕ → ℝ,
      Tendsto c₁ atTop (𝓝 1) ∧ Tendsto c₂ atTop (𝓝 (Real.exp (harmonic 2 : ℝ))) ∧
      Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        (∫ σ : Equiv.Perm (Fin n),
          (if a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ b n then
            Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
              τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
           else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
        c₁ n * (∫ z : ℕ,
          (if a n ≤ z ∧ z ≤ b n then Real.exp (μ n * (z : ℝ) ^ 2 + ν n * (z : ℝ)) else 0)
          ∂poissonMeasure 1) +
        c₂ n * (∫ z : ℕ,
          (if max (a n) (min (b n) (Nat.sqrt n)) ≤ z ∧ z ≤ b n then
            Real.exp (μ n * (z : ℝ) ^ 2 + ν n * (z : ℝ)) else 0) ∂poissonMeasure 1) + err n := by
  let η : ℕ → ℕ := fun n ↦ min (b n) (Nat.sqrt n)
  let t : ℕ → ℝ := fun n ↦ τ n + (τ n) ^ 2 * (n : ℝ)
  let B : ℕ → ℝ := fun n ↦ Real.exp (μ n * (η n : ℝ) ^ 2 + ν n * (η n : ℝ) + t n * (n : ℝ))
  let m₂ : ℕ → ℝ := fun n ↦ Real.exp (((2⁻¹ : ℝ≥0) : ℝ) * (Real.exp (t n) - 1))
  let c₁ : ℕ → ℝ := fun n ↦ Real.exp ((τ n) ^ 2 * (n : ℝ)) * m₂ n
  let c₂ : ℕ → ℝ := fun n ↦ Real.exp ((τ n) ^ 2 * (n : ℝ)) * Real.exp (harmonic 2 : ℝ) * m₂ n
  let err : ℕ → ℝ := fun n ↦
    Real.exp ((τ n) ^ 2 * (n : ℝ)) * (2 * B n * Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2))
  have hsq : Tendsto (fun n : ℕ ↦ (τ n) ^ 2) atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ le_mul_of_one_le_left (sq_nonneg _)
      (by exact_mod_cast hn)) hτ_lim
  have hτ_zero : Tendsto τ atTop (𝓝 0) := squeeze_zero' hτ
    (hτ.mono fun _ h ↦ (Real.sqrt_sq h).symm.le) (by simpa using hsq.sqrt)
  have hτ2n_zero : Tendsto (fun n : ℕ ↦ (τ n) ^ 2 * (n : ℝ)) atTop (𝓝 0) :=
    hτ_lim.congr fun n ↦ mul_comm (n : ℝ) ((τ n) ^ 2)
  have ht_zero : Tendsto t atTop (𝓝 0) := by simpa [t] using hτ_zero.add hτ2n_zero
  have hexp_τn_one : Tendsto (fun n : ℕ ↦ Real.exp ((τ n) ^ 2 * (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hτ2n_zero
  have hm₂_one : Tendsto m₂ atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦ ((2⁻¹ : ℝ≥0) : ℝ) * (Real.exp (t n) - 1)) atTop (𝓝 0) := by
      simpa using (((Real.continuous_exp.tendsto 0).comp ht_zero).sub_const 1).const_mul
        ((2⁻¹ : ℝ≥0) : ℝ)
    simpa [m₂, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hlog_b_div : Tendsto (fun n : ℕ ↦ Real.log (b n : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hb_top)
    have hx_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hat_half := (Equiv.Perm.tendsto_log_arratiaTavareBound_div_mul_log.comp hx_top).eventually
      (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2)))
    have hlog_half_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp hx_top
    have hexp_neg_zero : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 2
    have hprod_zero : Tendsto
        (fun n : ℕ ↦ 2 * B n * Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
          (Equiv.Perm.arratiaTavareBound_nonneg (by positivity))) ?_ hexp_neg_zero
      filter_upwards [eventually_ge_atTop 6, hμ, hν, hτ, hb_le, hb_cond,
        hlog_b_div.eventually (ge_mem_nhds zero_lt_one),
        hτ_lim.eventually (ge_mem_nhds zero_lt_one), hat_half,
        hlog_half_top.eventually_ge_atTop 24] with
        n hn6 hμn hνn hτn ⟨hb1, hbn⟩ hbcn hlogb1 hτn1 hatn hlog24
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb1
      have hat_pos : 0 < Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2) := by
        rw [Equiv.Perm.arratiaTavareBound_def]
        have h1 : 0 < 1 / ((Nat.ceil ((n : ℝ) / 2)).factorial : ℝ) := by positivity
        have h3 : 0 ≤ 3 * (((n : ℝ) / 2) / Real.exp 1) ^ (-((n : ℝ) / 2)) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
        linarith [show 0 ≤ √(2 * Real.pi * (Nat.ceil ((n : ℝ) / 2) : ℝ)) *
          (2 : ℝ) ^ (Nat.ceil ((n : ℝ) / 2) - 1) /
          ((Nat.ceil ((n : ℝ) / 2) - 1).factorial : ℝ) from by positivity]
      have hlog_at : Real.log (Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2)) ≤
          -(1 / 4 : ℝ) * (n : ℝ) * Real.log ((n : ℝ) / 2) := by
        linarith [(div_lt_iff₀ (mul_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2)
          (by linarith : 0 < Real.log ((n : ℝ) / 2)))).mp hatn]
      have hη_sq : (η n : ℝ) ^ 2 ≤ (n : ℝ) := by
        rw [sq]; exact_mod_cast (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)).trans
          (Nat.sqrt_le n)
      have hμ_le1 : μ n ≤ 1 := ((le_div_iff₀ hb_pos).mpr (by linarith)).trans hlogb1
      have hν_le : ν n ≤ 2 * √(n : ℝ) := ((by nlinarith : ν n ≤ Real.log (b n : ℝ)).trans
        (Real.log_le_log hb_pos (by exact_mod_cast hbn))).trans (log_le_two_mul_sqrt hn_pos)
      have hτn_bd : t n * (n : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have := mul_le_mul_of_nonneg_right (hτn1.trans h1) hn_pos.le
        have : τ n * (n : ℝ) ≤ (n : ℝ) := by nlinarith [sq_nonneg (τ n * (n : ℝ) - (n : ℝ))]
        dsimp [t]; nlinarith
      have h2 : ν n * (η n : ℝ) ≤ 2 * (n : ℝ) := (mul_le_mul hν_le (Real.le_sqrt_of_sq_le hη_sq)
        (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le])
      rw [mul_assoc, show B n * Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2) = Real.exp
          (μ n * (η n : ℝ) ^ 2 + ν n * (η n : ℝ) + t n * (n : ℝ) +
            Real.log (Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2))) by
          rw [Real.exp_add, Real.exp_log hat_pos]]
      gcongr; nlinarith [sq_nonneg (η n : ℝ)]
    simpa [err] using hexp_τn_one.mul hprod_zero
  refine ⟨c₁, c₂, err, by simpa [c₁] using hexp_τn_one.mul hm₂_one,
    by simpa [c₂] using (hexp_τn_one.mul_const (Real.exp (harmonic 2 : ℝ))).mul hm₂_one,
    herr_lim, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hμ, hν, hτ] with n hn3 hμn hνn hτn
  have htn : 0 ≤ t n := by dsimp [t]; positivity
  let g₁ (z : Fin 2 → ℕ) := if (a n ≤ z 0 ∧ z 0 ≤ b n) ∧ z 0 < η n ∧ z 1 ≤ n then
    Real.exp (μ n * (z 0 : ℝ) ^ 2 + ν n * (z 0 : ℝ) + t n * (z 1 : ℝ)) else 0
  let g₂ (z : Fin 2 → ℕ) := if max (a n) (η n) ≤ z 0 ∧ z 0 ≤ b n then
    Real.exp (μ n * (z 0 : ℝ) ^ 2 + ν n * (z 0 : ℝ) + t n * (z 1 : ℝ)) else 0
  have hpt (σ : Equiv.Perm (Fin n)) :
      (if a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ b n then
        Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
          τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
       else 0) ≤
      Real.exp ((τ n) ^ 2 * (n : ℝ)) *
        (g₁ (Equiv.Perm.cycleVec 2 σ) + g₂ (Equiv.Perm.cycleVec 2 σ)) := by
    let z := Equiv.Perm.cycleVec 2 σ
    have hc1 : nodeOrbitCount σ 1 = z 0 := by
      rw [nodeOrbitCount_eq_cycleCount]; simp [z, Equiv.Perm.cycleVec_apply]
    have hc2 : nodeOrbitCount σ 2 = z 1 := by
      rw [nodeOrbitCount_eq_cycleCount]; simp [z, Equiv.Perm.cycleVec_apply]
    have hc2_le : z 1 ≤ n := by
      have hmul : 2 * z 1 = #(Finset.univ.filter fun x : Fin n ↦ σ.cycleLength x = 2) :=
        hc2 ▸ (nodeOrbitCount_eq_cycleCount σ 2).symm ▸
          Equiv.Perm.mul_cycleCount_eq_card_filter σ 2
      have := (Finset.card_le_univ
        (Finset.univ.filter fun x : Fin n ↦ σ.cycleLength x = 2)).trans_eq (Fintype.card_fin n)
      omega
    have hN2 : (edgeOrbitCount σ 2 : ℝ) ≤ (n : ℝ) * (z 1 : ℝ) + (n : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin, hc2] using edgeOrbitCount_two_le σ)
    change (if a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ b n then _ else 0) ≤
      Real.exp ((τ n) ^ 2 * (n : ℝ)) * (g₁ z + g₂ z)
    rw [hc1, hc2]; dsimp only [g₁, g₂]
    split_ifs <;> simp_all <;> try omega
    · rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hN2 (sq_nonneg (τ n)); dsimp [t]; linarith
    · rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hN2 (sq_nonneg (τ n)); dsimp [t]; linarith
  have hint_step1 := (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) hpt).trans_eq (by
    rw [integral_const_mul, integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)])
  have hg₁_nn z : 0 ≤ g₁ z := by dsimp [g₁]; split_ifs <;> positivity
  have hg₁_le_B z : |g₁ z| ≤ B n := by
    rw [abs_of_nonneg (hg₁_nn z)]; dsimp [g₁, B]; split_ifs with hz
    · have : (z 0 : ℝ) ≤ (η n : ℝ) := by exact_mod_cast hz.2.1.le
      have : (z 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hz.2.2
      have : (z 0 : ℝ) ^ 2 ≤ (η n : ℝ) ^ 2 := by gcongr
      exact Real.exp_le_exp.mpr (by nlinarith)
    · exact (Real.exp_pos _).le
  let μ_cv := (Equiv.Perm.uniformMeasure (Fin n)).map (Equiv.Perm.cycleVec 2)
  have hmeas_cv : Measurable (Equiv.Perm.cycleVec 2 : Equiv.Perm (Fin n) → Fin 2 → ℕ) :=
    measurable_of_countable _
  have _ : IsProbabilityMeasure μ_cv :=
    (Measure.isProbabilityMeasure_map_iff hmeas_cv.aemeasurable).mpr inferInstance
  have htv_diff := abs_integral_sub_integral_le_two_mul_probTvDist μ_cv
    (Equiv.Perm.poissonCycleMeasure 2) (measurable_of_countable g₁) (Real.exp_pos _).le
    (ae_of_all _ hg₁_le_B) (ae_of_all _ hg₁_le_B)
  have htv_at : probTvDist μ_cv (Equiv.Perm.poissonCycleMeasure 2) ≤
      Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2) := by
    simpa [μ_cv, Fintype.card_fin] using
      Equiv.Perm.probTvDist_map_cycleVec_poissonCycleMeasure_le (Fin n) (k := 2)
        (by decide) (by rw [Fintype.card_fin]; omega)
  let f₀ : ℕ → ℝ := fun k ↦
    if a n ≤ k ∧ k ≤ b n then Real.exp (μ n * (k : ℝ) ^ 2 + ν n * (k : ℝ)) else 0
  let f₁ : ℕ → ℝ := fun k ↦ Real.exp (t n * (k : ℝ))
  have hf₀_nn (k : ℕ) : 0 ≤ f₀ k := by dsimp [f₀]; split_ifs <;> positivity
  have hf₁_int := integral_exp_mul_poissonMeasure (2⁻¹) (t n)
  have hg₁_int_po : Integrable g₁ (Equiv.Perm.poissonCycleMeasure 2) :=
    (integrable_const (B n)).mono' (measurable_of_countable g₁).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hg₁_le_B z)
  have hg₁_po_le : ∫ z, g₁ z ∂Equiv.Perm.poissonCycleMeasure 2 ≤
      (∫ k, f₀ k ∂poissonMeasure 1) * m₂ n := by
    have hpt_po : ∀ z : Fin 2 → ℕ, ENNReal.ofReal (g₁ z) ≤ ENNReal.ofReal (f₀ (z 0) * f₁ (z 1)) :=
      fun z ↦ ENNReal.ofReal_le_ofReal (by
        dsimp only [g₁, f₀, f₁]; split_ifs with h1 h2
        · rw [← Real.exp_add, add_assoc]
        · exact absurd h1.1 h2
        · positivity
        · positivity)
    have hlint : ∫⁻ z, ENNReal.ofReal (g₁ z) ∂Equiv.Perm.poissonCycleMeasure 2 ≤
        ENNReal.ofReal ((∫ k, f₀ k ∂poissonMeasure 1) * m₂ n) :=
      (lintegral_mono hpt_po).trans_eq (by
        rw [lintegral_mul_poissonCycleMeasure_two hf₀_nn (fun _ ↦ (Real.exp_pos _).le)
          (integrable_exp_quad_indicator_poissonMeasure 1 (μ n) (ν n) (a n) (b n))
          hf₁_int.1, hf₁_int.2])
    rw [← ofReal_integral_eq_lintegral_ofReal hg₁_int_po (ae_of_all _ hg₁_nn)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (integral_nonneg hf₀_nn) (Real.exp_pos _).le)).mp hlint
  have hterm1 : ∫ σ, g₁ (Equiv.Perm.cycleVec 2 σ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (∫ k, f₀ k ∂poissonMeasure 1) * m₂ n +
        2 * B n * Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2) := by
    rw [← integral_map hmeas_cv.aemeasurable (measurable_of_countable g₁).aestronglyMeasurable]
    have hdiff := (le_abs_self _).trans htv_diff
    have h2b : 2 * B n * probTvDist μ_cv (Equiv.Perm.poissonCycleMeasure 2) ≤
        2 * B n * Equiv.Perm.arratiaTavareBound ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left htv_at (by positivity)
    linarith [hg₁_po_le, hdiff, h2b]
  let f₀' : ℕ → ℝ := fun k ↦
    if max (a n) (η n) ≤ k ∧ k ≤ b n then Real.exp (μ n * (k : ℝ) ^ 2 + ν n * (k : ℝ)) else 0
  have hf₀'_nn (k : ℕ) : 0 ≤ f₀' k := by dsimp [f₀']; split_ifs <;> positivity
  have hterm2 : ∫ σ, g₂ (Equiv.Perm.cycleVec 2 σ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      Real.exp (harmonic 2 : ℝ) * ((∫ k, f₀' k ∂poissonMeasure 1) * m₂ n) := by
    have hg₂_eq (z : Fin 2 → ℕ) : g₂ z = f₀' (z 0) * f₁ (z 1) := by
      dsimp only [g₂, f₀', f₁]; split_ifs with h
      · rw [← Real.exp_add, add_assoc]
      · rw [zero_mul]
    have hg₂_nn (σ : Equiv.Perm (Fin n)) : 0 ≤ g₂ (Equiv.Perm.cycleVec 2 σ) := by
      dsimp [g₂]; split_ifs <;> positivity
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (integral_nonneg hf₀'_nn) (Real.exp_pos _).le))).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal (Equiv.Perm.integrable_uniformMeasure _)
      (ae_of_all _ hg₂_nn)]
    refine (Equiv.Perm.lintegral_cycleVec_uniformMeasure_le (V := Fin n) 2
      (fun z ↦ ENNReal.ofReal (g₂ z))).trans_eq ?_
    simp_rw [hg₂_eq]
    rw [lintegral_mul_poissonCycleMeasure_two hf₀'_nn (fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_quad_indicator_poissonMeasure 1 (μ n) (ν n) (max (a n) (η n)) (b n))
      hf₁_int.1, hf₁_int.2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact hint_step1.trans
    ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (Real.exp_pos _).le).trans_eq
      (by dsimp [c₁, c₂, err]; ring))

/-- **Proposition `prop:n1n2_weak_detection`, part 1**. -/
theorem tendsto_integral_exp_n1n2_indicator_zero {μ ν τ : ℕ → ℝ} {a b : ℕ → ℕ}
    (hμ : ∀ᶠ n in atTop, 0 ≤ μ n) (hν : ∀ᶠ n in atTop, 0 ≤ ν n) (hτ : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ n) ^ 2) atTop (𝓝 0))
    (hb_le : ∀ᶠ n in atTop, 1 ≤ b n ∧ b n ≤ n) (hb_top : Tendsto b atTop atTop)
    (hb_cond : ∀ᶠ n in atTop, μ n * (b n : ℝ) + ν n + 2 - Real.log (b n : ℝ) ≤ 0)
    (ha_top : Tendsto a atTop atTop) (ha_cond : ∀ᶠ n in atTop, ν n ≤ Real.log (a n : ℝ) - 3) :
    Tendsto (fun n ↦ ∫ σ : Equiv.Perm (Fin n),
        (if a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ b n then
          Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
            τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, err, hc₁, hc₂, herr, hbd⟩ :=
    exists_n1n2_poisson_decomp hμ hν hτ hτ_lim hb_le hb_top hb_cond
  let ℓ : ℕ → ℕ := fun n ↦ max (a n) (min (b n) (Nat.sqrt n))
  have hℓ_top : Tendsto ℓ atTop atTop := tendsto_atTop_mono (fun _ ↦ le_max_left _ _) ha_top
  have hℓ_cond : ∀ᶠ n in atTop, ν n ≤ Real.log (ℓ n : ℝ) - 3 :=
    (ha_top.eventually_ge_atTop 1).and ha_cond |>.mono fun n ⟨ha1, hacn⟩ ↦ by
      linarith [Real.log_le_log (by exact_mod_cast ha1 : (0 : ℝ) < a n)
        (by exact_mod_cast le_max_left (a n) (min (b n) (Nat.sqrt n)) : (a n : ℝ) ≤ ℓ n)]
  have hi₁ := tendsto_integral_exp_quad_indicator_poissonMeasure_zero (lam := fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ le_rfl) hν ha_top hb_top hb_cond ha_cond
  have hi₂ := tendsto_integral_exp_quad_indicator_poissonMeasure_zero (lam := fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ le_rfl) hν hℓ_top hb_top hb_cond hℓ_cond
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by
    split_ifs <;> positivity) hbd
    (by simpa only [mul_zero, add_zero] using ((hc₁.mul hi₁).add (hc₂.mul hi₂)).add herr)

/-- **Proposition `prop:n1n2_weak_detection`, part 2 (, `1 + o(1)` form)**. -/
theorem exists_integral_exp_n1n2_indicator_le_one_add {μ ν τ : ℕ → ℝ} {b : ℕ → ℕ}
    (hμ : ∀ᶠ n in atTop, 0 ≤ μ n) (hν : ∀ᶠ n in atTop, 0 ≤ ν n) (hτ : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ n) ^ 2) atTop (𝓝 0))
    (hb_le : ∀ᶠ n in atTop, 1 ≤ b n ∧ b n ≤ n) (hb_top : Tendsto b atTop atTop)
    (hb_cond : ∀ᶠ n in atTop, μ n * (b n : ℝ) + ν n + 2 - Real.log (b n : ℝ) ≤ 0)
    (hν_zero : Tendsto ν atTop (𝓝 0)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ b n then
          Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
            τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ 1 + o n := by
  obtain ⟨c₁, c₂, err, hc₁, hc₂, herr, hbd⟩ :=
    exists_n1n2_poisson_decomp (a := fun _ ↦ 0) hμ hν hτ hτ_lim hb_le hb_top hb_cond
  let η : ℕ → ℕ := fun n ↦ min (b n) (Nat.sqrt n)
  have hη_top : Tendsto η atTop atTop := tendsto_atTop.mpr fun B ↦
    ((hb_top.eventually_ge_atTop B).and (eventually_atTop.mpr ⟨B * B, fun _ hn ↦ by
      simpa [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hn⟩)).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
  have hlog_η : Tendsto (fun n : ℕ ↦ Real.log (η n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hη_top)
  have hη_cond : ∀ᶠ n in atTop, ν n ≤ Real.log (η n : ℝ) - 3 := by
    filter_upwards [hν_zero.eventually (ge_mem_nhds zero_lt_one),
      hlog_η.eventually_ge_atTop 4] with _ hν1 hlog4; linarith
  have hi₁ := tendsto_integral_exp_quad_indicator_poissonMeasure_one (lam := fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ le_rfl) hμ hν hb_top hb_cond hν_zero
  have hi₂ := tendsto_integral_exp_quad_indicator_poissonMeasure_zero (lam := fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ le_rfl) hν hη_top hb_top hb_cond hη_cond
  let R : ℕ → ℝ := fun n ↦
    c₁ n * (∫ z : ℕ,
      (if z ≤ b n then Real.exp (μ n * (z : ℝ) ^ 2 + ν n * (z : ℝ)) else 0) ∂poissonMeasure 1) +
    c₂ n * (∫ z : ℕ,
      (if η n ≤ z ∧ z ≤ b n then Real.exp (μ n * (z : ℝ) ^ 2 + ν n * (z : ℝ)) else 0)
      ∂poissonMeasure 1) + err n
  refine ⟨fun n ↦ R n - 1, ?_, hbd.mono fun n hn ↦ ?_⟩
  · simpa only [mul_one, mul_zero, add_zero, sub_self] using
      (((hc₁.mul hi₁).add (hc₂.mul hi₂)).add herr).sub_const 1
  · have hmax : max 0 (min (b n) (Nat.sqrt n)) = η n := Nat.zero_max _
    have hn' : (∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ b n then
          Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
            τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤ R n := by
      simpa only [Nat.zero_le, true_and, hmax] using hn
    linarith

/-- `limsup` formulation of . -/
theorem limsup_integral_exp_n1n2_indicator_le_one {μ ν τ : ℕ → ℝ} {b : ℕ → ℕ}
    (hμ : ∀ᶠ n in atTop, 0 ≤ μ n) (hν : ∀ᶠ n in atTop, 0 ≤ ν n) (hτ : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ n) ^ 2) atTop (𝓝 0))
    (hb_le : ∀ᶠ n in atTop, 1 ≤ b n ∧ b n ≤ n) (hb_top : Tendsto b atTop atTop)
    (hb_cond : ∀ᶠ n in atTop, μ n * (b n : ℝ) + ν n + 2 - Real.log (b n : ℝ) ≤ 0)
    (hν_zero : Tendsto ν atTop (𝓝 0)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ b n then
          Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
            τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ∧
      limsup (fun n ↦ ∫ σ : Equiv.Perm (Fin n),
        (if nodeOrbitCount σ 1 ≤ b n then
          Real.exp (μ n * (nodeOrbitCount σ 1 : ℝ) ^ 2 + ν n * (nodeOrbitCount σ 1 : ℝ) +
            τ n * (nodeOrbitCount σ 2 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
         else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) atTop ≤ 1 := by
  obtain ⟨o, ho, hbd⟩ :=
    exists_integral_exp_n1n2_indicator_le_one_add hμ hν hτ hτ_lim hb_le hb_top hb_cond hν_zero
  refine ⟨?_, ?_⟩
  · refine Filter.isBoundedUnder_of_eventually_le (a := (2 : ℝ)) ?_
    filter_upwards [hbd, ho.eventually (ge_mem_nhds zero_lt_one)] with _ h1 h2; linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le ?_ ?_
    · exact Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun n ↦
        integral_nonneg fun σ : Equiv.Perm (Fin n) ↦ by split_ifs <;> positivity
    · filter_upwards [hbd, ho.eventually (ge_mem_nhds hε)] with _ h1 h2; linarith

private lemma tendsto_log_pow_div_id_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n); positivity) ?_
      ((tendsto_const_nhds (x := (64 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_le : Real.log (n : ℝ) ≤ 4 * √(√(n : ℝ)) := by
      have h1 := log_le_two_mul_sqrt (Real.sqrt_pos.mpr hn_pos)
      have h2 : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
        rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]; norm_num
      linarith
    set s := √(√(n : ℝ)); have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hs4 : (n : ℝ) = s ^ 4 := by
      calc (n : ℝ) = (√(n : ℝ)) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        _ = (s ^ 2) ^ 2 := by rw [(Real.sq_sqrt (Real.sqrt_pos.mpr hn_pos).le).symm]
        _ = s ^ 4 := by ring
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hlog_le 3) hn_pos.le).trans_eq
      (by rw [hs4]; change (4 * s) ^ 3 / s ^ 4 = 64 / s; field_simp [hs_pos.ne']; ring)
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h3, h3⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hlog1
  dsimp at hlog1
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (n : ℝ))]) (by positivity)

/-- **Proposition `prop:n1n2_weak_detection`, part 3**. -/
theorem tendsto_integral_exp_edgeOrbitCount_one {τ : ℕ → ℝ}
    (hτ0 : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hτ_ub : ∀ᶠ n in atTop, τ n ≤ 2 * (Real.log (n : ℝ) - 2) / (n : ℝ)) :
    Tendsto (fun n ↦ ∫ σ : Equiv.Perm (Fin n),
        Real.exp (τ n * (edgeOrbitCount σ 1 : ℝ) + (τ n) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 1) := by
  have hτ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (τ n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using tendsto_log_pow_div_id_zero.1.const_mul 4)
    filter_upwards [eventually_ge_atTop 1, hτ0, hτ_ub] with n hn1 hτn0 hτnub
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hle : τ n ≤ 2 * Real.log (n : ℝ) / (n : ℝ) :=
      hτnub.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτn0 hle 2) hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  obtain ⟨o, ho, hbd⟩ := exists_integral_exp_n1n2_indicator_le_one_add
    (μ := fun n ↦ τ n / 2) (ν := fun _ ↦ 0) (τ := τ) (b := id)
    (by filter_upwards [hτ0] with _ h; positivity) (Eventually.of_forall fun _ ↦ le_rfl)
    hτ0 hτ_lim (by filter_upwards [eventually_ge_atTop 1] with n hn; exact ⟨hn, le_rfl⟩)
    tendsto_id
    (by filter_upwards [eventually_ge_atTop 1, hτ_ub] with n hn1 hτnub
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have h := mul_le_mul_of_nonneg_right hτnub hn_pos.le
        rw [div_mul_cancel₀ _ hn_pos.ne'] at h; dsimp; linarith)
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ho) ?_ ?_
  · filter_upwards [hτ0] with n _
    simpa using integral_mono (integrable_const (1 : ℝ)) (Equiv.Perm.integrable_uniformMeasure _)
      (fun σ : Equiv.Perm (Fin n) ↦ Real.one_le_exp (by positivity))
  · filter_upwards [hτ0, hbd] with n hτn0 hbdn
    refine (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_).trans hbdn
    have hc1_le : nodeOrbitCount σ 1 ≤ n := by
      have := Equiv.Perm.mul_cycleCount_eq_card_filter σ 1
      have := (Finset.card_le_univ
        (Finset.univ.filter fun x : Fin n ↦ σ.cycleLength x = 1)).trans_eq (Fintype.card_fin n)
      rw [nodeOrbitCount_eq_cycleCount]; omega
    simp only [id_eq, hc1_le, ↓reduceIte, zero_mul, add_zero, Real.exp_le_exp]
    have hN1 : (edgeOrbitCount σ 1 : ℝ) ≤
        (nodeOrbitCount σ 1 : ℝ) ^ 2 / 2 + (nodeOrbitCount σ 2 : ℝ) := by
      rw [edgeOrbitCount_one, Nat.cast_add]
      linarith [choose_two_le_sq_div_two (nodeOrbitCount σ 1)]
    linarith [mul_le_mul_of_nonneg_left hN1 hτn0]

/-! ### 4. Impossibility by Unconditional Second Moment (`thm:unconditional_second_moment`) -/

private lemma one_le_integral_rnDeriv_sq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hL2 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ 2) Q) :
    1 ≤ ∫ x, (P.rnDeriv Q x).toReal ^ 2 ∂Q := by
  set L : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hL_int : Integrable L Q := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ x, L x ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have h0 : 0 ≤ ∫ x, (L x - 1) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun x ↦ L x ^ 2 - 2 * L x) Q := hL2.sub (hL_int.const_mul 2)
  rw [show (fun x ↦ (L x - 1) ^ 2) = fun x ↦ (L x ^ 2 - 2 * L x) + 1 from funext fun _ ↦ by ring,
    integral_add hsub_int (integrable_const 1), integral_sub hL2 (hL_int.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0; linarith

private lemma probTvDist_tendsto_zero_of_secondMoment_tendsto_one
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hac : ∀ᶠ n in atTop, P n ≪ Q n)
    (hL2 : ∀ᶠ n in atTop, Integrable (fun x ↦ ((P n).rnDeriv (Q n) x).toReal ^ 2) (Q n))
    (hsm : Tendsto (fun n ↦ ∫ x, ((P n).rnDeriv (Q n) x).toReal ^ 2 ∂Q n) atTop (𝓝 1)) :
    Tendsto (fun n ↦ probTvDist (P n) (Q n)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n ↦ (1 / 2 : ℝ) *
      √((∫ x, ((P n).rnDeriv (Q n) x).toReal ^ 2 ∂Q n) - 1)) atTop (𝓝 0) := by
    simpa using ((by simpa using hsm.sub_const 1 : Tendsto
      (fun n ↦ (∫ x, ((P n).rnDeriv (Q n) x).toReal ^ 2 ∂Q n) - 1) atTop (𝓝 0)).sqrt).const_mul
      (1 / 2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ probTvDist_nonneg _ _) ?_ hsub
  filter_upwards [hac, hL2] with n hacn hL2n
  exact probTvDist_le_half_sqrt_secondMoment_sub_one (P n) (Q n) hacn hL2n

private lemma not_achievesWeakDetection_of_probTvDist_tendsto_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (htv : Tendsto (fun n ↦ probTvDist (P n) (Q n)) atTop (𝓝 0)) :
    ¬ ∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧ AchievesWeakDetection P Q T τ := by
  rintro ⟨T, τ, hT, hweak⟩; rw [achievesWeakDetection_iff] at hweak
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) :=
    isBoundedUnder_of ⟨(2 : ℝ), fun n ↦
      add_le_add measureReal_le_one (measureReal_le_one) |>.trans (by norm_num)⟩
  set L := limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop
  set c := (1 - L) / 2; have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨n, hlt, htvn⟩ := ((eventually_lt_of_limsup_lt (by dsimp [c]; linarith : L < 1 - c)
    hbdd).and (htv.eventually (gt_mem_nhds hc))).exists
  linarith [one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)]

private lemma rho_uncond_asymptotics {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    let δ := min ε 1
    Tendsto (fun n : ℕ ↦ (ρ n) ^ 2) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, |ρ n| < 1) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ n) ^ 6) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (ρ n) ^ 2 ≤ (2 - δ) * Real.log (n : ℝ) / (n : ℝ)) := by
  intro δ; have hδ0 : 0 < δ := lt_min hε zero_lt_one; have hδ_le : δ ≤ ε := min_le_left _ _
  have hρ_δ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (2 - δ) * Real.log (n : ℝ) / (n : ℝ) :=
    (eventually_ge_atTop 1).and hρ |>.mono fun n ⟨hn1, hρn⟩ ↦ hρn.trans (div_le_div_of_nonneg_right
      (by nlinarith [Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]) (by positivity))
  have hρ2_zero : Tendsto (fun n : ℕ ↦ (ρ n) ^ 2) atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hρ_δ.mono fun _ h ↦ h.trans_eq (mul_div_assoc _ _ _))
    (by simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (2 - δ))
  have habs_lt1 : ∀ᶠ n in atTop, |ρ n| < 1 :=
    (hρ2_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ by
      have hsq : |ρ n| ^ 2 < 1 := by rwa [sq_abs]
      nlinarith [abs_nonneg (ρ n)]
  have hn2ρ6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ n) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using tendsto_log_pow_div_id_zero.2.const_mul 8)
    filter_upwards [eventually_ge_atTop 1, hρ_δ] with n hn1 hρn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have h6 : (ρ n) ^ 6 ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) ^ 3 := (show (ρ n) ^ 6 =
      ((ρ n) ^ 2) ^ 3 by ring) ▸ pow_le_pow_left₀ (sq_nonneg _)
        (hρn.trans (div_le_div_of_nonneg_right (by nlinarith) hn_pos.le)) 3
    exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  exact ⟨hρ2_zero, habs_lt1, hn2ρ6, hρ_δ⟩

/-- **Theorem `thm:unconditional_second_moment` (Gaussian second-moment limit)**. -/
theorem gaussian_unconditional_secondMoment_tendsto_one {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    Tendsto (fun n ↦ ∫ p, ((gaussianPlantedMeasure (Fin n) (ρ n)).rnDeriv
        (gaussianNullMeasure (Fin n)) p).toReal ^ 2 ∂gaussianNullMeasure (Fin n)) atTop (𝓝 1) := by
  obtain ⟨hρ2_zero, habs_lt1, hn2ρ6, hρ_δ⟩ := rho_uncond_asymptotics hε hρ
  set δ := min ε 1; have hδ0 : 0 < δ := lt_min hε zero_lt_one; have hδ1 : δ ≤ 1 := min_le_right _ _
  let τ : ℕ → ℝ := fun n ↦ if |ρ n| < 1 then (ρ n) ^ 2 / (1 - (ρ n) ^ 2) else 0
  have hτ0 : ∀ᶠ n in atTop, 0 ≤ τ n := Eventually.of_forall fun n ↦ by
    dsimp [τ]; split_ifs with h
    · have : 0 < 1 - (ρ n) ^ 2 := by nlinarith [sq_abs (ρ n), abs_nonneg (ρ n)]
      positivity
    · exact le_rfl
  have h1_lim : Tendsto (fun n ↦ 1 - (ρ n) ^ 2) atTop (𝓝 1) :=
    by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ2_zero
  have hτ_ub : ∀ᶠ n in atTop, τ n ≤ 2 * (Real.log (n : ℝ) - 2) / (n : ℝ) := by
    have hratio_lt : (2 - δ) / (2 - δ / 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    filter_upwards [eventually_ge_atTop 1, habs_lt1, hρ_δ,
      h1_lim.eventually (Ioi_mem_nhds hratio_lt),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 / δ)] with
      n hn1 hlt1 hρn h1n hlogn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have h1_pos : 0 < 1 - (ρ n) ^ 2 := by nlinarith [sq_abs (ρ n), abs_nonneg (ρ n)]
    rw [show τ n = (ρ n) ^ 2 / (1 - (ρ n) ^ 2) from ite_eq_left hlt1]
    have hcoef : (2 - δ) / (1 - (ρ n) ^ 2) ≤ 2 - δ / 2 :=
      (div_le_iff₀ h1_pos).mpr (by linarith [(div_lt_iff₀ (by linarith : 0 < 2 - δ / 2)).mp h1n])
    have hstep1 : (ρ n) ^ 2 / (1 - (ρ n) ^ 2) ≤ (2 - δ / 2) * Real.log (n : ℝ) / (n : ℝ) :=
      (div_le_div_of_nonneg_right hρn h1_pos.le).trans
        ((by ring : ((2 - δ) * Real.log (n : ℝ) / (n : ℝ)) / (1 - (ρ n) ^ 2) =
            ((2 - δ) / (1 - (ρ n) ^ 2)) * (Real.log (n : ℝ) / (n : ℝ))).trans_le
          ((mul_le_mul_of_nonneg_right hcoef (div_nonneg hlog0 hn_pos.le)).trans_eq (by ring)))
    have hlogn' : 8 / δ ≤ Real.log (n : ℝ) := hlogn
    exact hstep1.trans (div_le_div_of_nonneg_right
      (by linarith [(div_le_iff₀ hδ0).mp hlogn']) hn_pos.le)
  have hprod_lim := (tendsto_gaussian_exp_ge_three_one hn2ρ6).mul
    (tendsto_integral_exp_edgeOrbitCount_one hτ0 hτ_ub)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hprod_lim)
    (habs_lt1.mono fun n hlt1 ↦ one_le_integral_rnDeriv_sq _ _
      (gaussian_secondMoment_eq_orbitProd (Fin n) hlt1).1
      (gaussian_secondMoment_eq_orbitProd (Fin n) hlt1).2.1)
    (habs_lt1.mono fun n hlt1 ↦ (gaussian_secondMoment_le_exp_n1n2 (Fin n) hlt1).trans_eq
      (by rw [Fintype.card_fin]; congr 2; ext σ; rw [show τ n = _ from ite_eq_left hlt1]))

/-- **Theorem `thm:unconditional_second_moment` (Gaussian TV vanishing)**. -/
theorem gaussian_unconditional_probTvDist_tendsto_zero {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    Tendsto
      (fun n ↦ probTvDist (gaussianPlantedMeasure (Fin n) (ρ n)) (gaussianNullMeasure (Fin n)))
      atTop (𝓝 0) :=
  probTvDist_tendsto_zero_of_secondMoment_tendsto_one _ _
    ((rho_uncond_asymptotics hε hρ).2.1.mono fun n h ↦
      (gaussian_secondMoment_eq_orbitProd (Fin n) h).1)
    ((rho_uncond_asymptotics hε hρ).2.1.mono fun n h ↦
      (gaussian_secondMoment_eq_orbitProd (Fin n) h).2.1)
    (gaussian_unconditional_secondMoment_tendsto_one hε hρ)

/-- **Impossibility of weak detection for Gaussian Wigner under `ρ^2 ≤ (2 - ε) * log n / n`**. -/
theorem gaussian_unconditional_weak_impossibility {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (ρ n) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    ¬ ∃ (T : ∀ n, ((OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ)) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianNullMeasure (Fin n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero _ _
    (gaussian_unconditional_probTvDist_tendsto_zero hε hρ)

/-- **Theorem `thm:unconditional_second_moment` (Erdős–Rényi second-moment limit)**. -/
theorem er_unconditional_secondMoment_tendsto_one {ε : ℝ} (hε : 0 < ε)
    {p s : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ))
    (hps : ∀ᶠ n in atTop, (p n : ℝ) * (s n : ℝ) < 1)
    (hρ : ∀ᶠ n : ℕ in atTop, (erCorr (p n) (s n)) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    Tendsto (fun n ↦ ∫ q, ((erPlantedMeasure (Fin n) (p n) (s n)).rnDeriv
        (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
        ∂erNullMeasure (Fin n) (p n) (s n)) atTop (𝓝 1) := by
  let ρ : ℕ → ℝ := fun n ↦ erCorr (p n) (s n)
  obtain ⟨-, -, hn2ρ6, hρ_δ⟩ := rho_uncond_asymptotics hε hρ
  set δ := min ε 1; have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hτ_ub : ∀ᶠ n in atTop, (ρ n) ^ 2 ≤ 2 * (Real.log (n : ℝ) - 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hρ_δ,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / δ)] with
      n hn1 hρn hlogn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlogn' : 4 / δ ≤ Real.log (n : ℝ) := hlogn
    exact hρn.trans (div_le_div_of_nonneg_right (by linarith [(div_le_iff₀ hδ0).mp hlogn'])
      hn_pos.le)
  have hprod_lim := (tendsto_er_exp_ge_three_one hn2ρ6).mul
    (tendsto_integral_exp_edgeOrbitCount_one (Eventually.of_forall fun n ↦ sq_nonneg (ρ n)) hτ_ub)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hprod_lim)
    ((hp.and hps).mono fun n ⟨hpn, hpsn⟩ ↦ one_le_integral_rnDeriv_sq _ _
      (er_secondMoment_eq_orbitProd (Fin n) hpn hpsn).1
      (er_secondMoment_eq_orbitProd (Fin n) hpn hpsn).2.1)
    ((hp.and hps).mono fun n ⟨hpn, hpsn⟩ ↦
      (er_secondMoment_le_exp_n1n2 (Fin n) hpn hpsn).trans_eq
      (by rw [Fintype.card_fin]; congr 2; ext σ; dsimp only [ρ]; ring_nf))

/-- **Theorem `thm:unconditional_second_moment` (Erdős–Rényi TV vanishing)**. -/
theorem er_unconditional_probTvDist_tendsto_zero {ε : ℝ} (hε : 0 < ε)
    {p s : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ))
    (hps : ∀ᶠ n in atTop, (p n : ℝ) * (s n : ℝ) < 1)
    (hρ : ∀ᶠ n : ℕ in atTop, (erCorr (p n) (s n)) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
      (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) :=
  probTvDist_tendsto_zero_of_secondMoment_tendsto_one _ _
    ((hp.and hps).mono fun n ⟨h1, h2⟩ ↦ (er_secondMoment_eq_orbitProd (Fin n) h1 h2).1)
    ((hp.and hps).mono fun n ⟨h1, h2⟩ ↦ (er_secondMoment_eq_orbitProd (Fin n) h1 h2).2.1)
    (er_unconditional_secondMoment_tendsto_one hε hp hps hρ)

/-- **Impossibility of weak detection for Erdős–Rényi under `ρ^2 ≤ (2 - ε) * log n / n`**. -/
theorem er_unconditional_weak_impossibility {ε : ℝ} (hε : 0 < ε)
    {p s : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ))
    (hps : ∀ᶠ n in atTop, (p n : ℝ) * (s n : ℝ) < 1)
    (hρ : ∀ᶠ n : ℕ in atTop, (erCorr (p n) (s n)) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) / (n : ℝ)) :
    ¬ ∃ (T : ∀ n, ((OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool)) → ℝ)
        (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero _ _
    (er_unconditional_probTvDist_tendsto_zero hε hp hps hρ)

/-! ### 5. Obstruction from Short Orbits (`sec:obstruction`) -/

/-- Each pair of distinct `k`-node orbits of `σ` forms `k` distinct `k`-edge orbits (`main.tex`
L3783): `(nodeOrbitCount σ k).choose 2 * k ≤ edgeOrbitCount σ k` for `1 ≤ k`. -/
theorem choose_two_mul_le_edgeOrbitCount {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) {k : ℕ} (hk : 1 ≤ k) :
    (nodeOrbitCount σ k).choose 2 * k ≤ edgeOrbitCount σ k := by
  classical
  have h2k_edge : 2 * (k * edgeOrbitCount σ k) = #{p ∈ (Finset.univ : Finset V).offDiag |
      ∃ h : ¬ s(p.1, p.2).IsDiag, (graphEdgePerm σ).cycleLength ⟨s(p.1, p.2), h⟩ = k} := by
    have hedge : 2 * #{e : OffDiagSym2 V | (graphEdgePerm σ).cycleLength e = k} =
        #{p ∈ (Finset.univ : Finset V).offDiag |
          ∃ h : ¬ s(p.1, p.2).IsDiag, (graphEdgePerm σ).cycleLength ⟨s(p.1, p.2), h⟩ = k} :=
      two_mul_card_filter_offDiagSym2
    rw [← hedge]; congr 1
    rw [edgeOrbitCount_def, allEdgeOrbits_def,
      show edgeOrbit σ = (graphEdgePerm σ).cycleOrbit from funext (edgeOrbit_def σ)]
    exact (card_filter_orbit_eq (graphEdgePerm σ) k).symm
  let Fk : Finset V := Finset.univ.filter fun v ↦ σ.cycleLength v = k
  let T : Finset (V × V) := (Fk ×ˢ Fk).filter fun p ↦ ¬ σ.SameCycle p.1 p.2
  let D : Finset (V × V) := (Fk ×ˢ Fk).filter fun p ↦ σ.SameCycle p.1 p.2
  have hT_sub : T ⊆ (Finset.univ : Finset V).offDiag.filter fun p ↦
      ∃ h : ¬ s(p.1, p.2).IsDiag, (graphEdgePerm σ).cycleLength ⟨s(p.1, p.2), h⟩ = k := by
    intro ⟨u, v⟩ hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hns := (Finset.mem_filter.mp hp).2
    have hu_len := (Finset.mem_filter.mp hu).2; have hv_len := (Finset.mem_filter.mp hv).2
    have huv : u ≠ v := fun h ↦ hns (h ▸ Equiv.Perm.SameCycle.rfl)
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩,
      ⟨by simpa [Sym2.mk_isDiag_iff] using huv,
        (Equiv.Perm.cycleLength_eq_iff (by omega : 0 < k)).mpr
          ⟨Subtype.ext ?_, fun m hm0 hmk hper ↦ ?_⟩⟩⟩
    · rw [graphEdgePerm_pow_apply]; change s((σ ^ k) u, (σ ^ k) v) = s(u, v)
      rw [← hu_len, σ.pow_cycleLength_apply u, hu_len, ← hv_len, σ.pow_cycleLength_apply v]
    · rcases Sym2.eq_iff.mp (by simpa [Subtype.ext_iff, graphEdgePerm_pow_apply] using hper) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ((Equiv.Perm.cycleLength_eq_iff (by omega : 0 < k)).mp hu_len).2 m hm0 hmk h1
      · exact hns ⟨(m : ℤ), by simpa using h1⟩
  have hFk_card : #Fk = k * nodeOrbitCount σ k :=
    nodeOrbitCount_eq_cycleCount σ k ▸ (σ.mul_cycleCount_eq_card_filter k).symm
  have hD_card : #D = #Fk * k := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    have hfib : ∀ u ∈ Fk, #(D.filter fun p ↦ p.1 = u) = k := fun u hu ↦ by
      have hu_len : σ.cycleLength u = k := (Finset.mem_filter.mp hu).2
      rw [Finset.card_bij (fun p _ ↦ p.2)
        (fun ⟨_, _⟩ hp ↦ by
          obtain ⟨hd, hxu⟩ := Finset.mem_filter.mp hp; dsimp at hxu; subst hxu
          exact Equiv.Perm.mem_cycleOrbit_iff.mpr (Finset.mem_filter.mp hd).2)
        (fun _ hp₁ _ hp₂ hy ↦ Prod.ext
          (((Finset.mem_filter.mp hp₁).2).trans ((Finset.mem_filter.mp hp₂).2).symm) hy)
        (fun y hy ↦ let hsc := Equiv.Perm.mem_cycleOrbit_iff.mp hy
          ⟨(u, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hsc.cycleLength_eq.symm.trans hu_len⟩⟩,
            hsc⟩, rfl⟩, rfl⟩), Equiv.Perm.card_cycleOrbit, hu_len]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hTD : #T + #D = #Fk * #Fk := (Finset.card_product Fk Fk) ▸ (add_comm _ _).trans
    (Finset.card_filter_add_card_filter_not fun p : V × V ↦ σ.SameCycle p.1 p.2)
  have h2choose : 2 * (nodeOrbitCount σ k).choose 2 =
      nodeOrbitCount σ k * nodeOrbitCount σ k - nodeOrbitCount σ k := by
    rw [two_mul_choose_two, Nat.mul_sub_left_distrib, mul_one]
  have hle_sq : nodeOrbitCount σ k ≤ nodeOrbitCount σ k * nodeOrbitCount σ k := Nat.le_mul_self _
  have hT_eq : #T = 2 * k * ((nodeOrbitCount σ k).choose 2 * k) := by
    zify [hle_sq] at hTD hFk_card hD_card h2choose ⊢
    rw [hD_card, hFk_card] at hTD; linear_combination hTD - (k : ℤ) ^ 2 * h2choose
  have hT_le : #T ≤ 2 * (k * edgeOrbitCount σ k) :=
    (Finset.card_le_card hT_sub).trans_eq h2k_edge.symm
  rw [hT_eq, show 2 * (k * edgeOrbitCount σ k) = 2 * k * edgeOrbitCount σ k by ring] at hT_le
  exact Nat.le_of_mul_le_mul_left hT_le (by omega)

/-- Exact probability that `σ ~ uniformMeasure V` consists solely of `n / k` cycles of length `k`
when `|V| = n`, `1 ≤ n`, `1 ≤ k`, and `k ∣ n` (`main.tex` L3779). -/
theorem uniformMeasure_real_nodeOrbitCount_div_eq (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {n k : ℕ} (hV : Fintype.card V = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hdvd : k ∣ n) :
    (Equiv.Perm.uniformMeasure V).real {σ : Equiv.Perm V | nodeOrbitCount σ k = n / k} =
      1 / (((n / k).factorial : ℝ) * (k : ℝ) ^ (n / k)) := by
  have hkn := Nat.le_of_dvd (by omega) hdvd; have hk_mul := Nat.mul_div_cancel' hdvd
  let a : Fin n → ℕ := fun j ↦ if j.val + 1 = k then n / k else 0
  let j₀ : Fin n := ⟨k - 1, by omega⟩
  have hj₀_eq (j : Fin n) : j.val + 1 = k ↔ j = j₀ :=
    ⟨fun _ ↦ by ext; dsimp [j₀]; omega, by rintro rfl; dsimp [j₀]; omega⟩
  have hsum_a : ∑ j : Fin n, (j.val + 1) * a j = n := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [a, (hj₀_eq j).not.mpr hj])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)]; simp [a, (hj₀_eq j₀).mpr rfl, j₀, hk_mul]
  have hevent : {σ : Equiv.Perm V | nodeOrbitCount σ k = n / k} =
      {σ : Equiv.Perm V | Equiv.Perm.cycleVec n σ = a} := by
    ext σ; simp only [Set.mem_ofPred_eq, nodeOrbitCount_eq_cycleCount]
    refine ⟨fun hck ↦ funext fun j ↦ ?_, fun hvec ↦ by
      simpa [Equiv.Perm.cycleVec_apply, a, j₀, Nat.sub_add_cancel hk] using congrFun hvec j₀⟩
    rw [Equiv.Perm.cycleVec_apply]; by_cases hj : j.val + 1 = k
    · simp [a, hj, hck]
    · simp only [a, hj, ↓reduceIte]
      have htot := hV ▸ Equiv.Perm.sum_Icc_mul_cycleCount_eq_card σ
      have hpair_le : (j.val + 1) * σ.cycleCount (j.val + 1) + k * σ.cycleCount k ≤
          ∑ ℓ ∈ Finset.Icc 1 n, ℓ * σ.cycleCount ℓ :=
        (Finset.sum_pair (f := fun ℓ : ℕ ↦ ℓ * σ.cycleCount ℓ) hj).symm ▸
          Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_Icc.mpr ⟨hk, hkn⟩)
          fun _ _ _ ↦ Nat.zero_le _
      rw [htot, hck, hk_mul] at hpair_le
      exact (Nat.mul_eq_zero.mp
        (by omega : (j.val + 1) * σ.cycleCount (j.val + 1) = 0)).resolve_left (by omega)
  rw [hevent, Equiv.Perm.uniformMeasure_real_cycleVec_eq_of_le V (by rw [hsum_a, hV]), hV, hsum_a,
    Nat.sub_self, Equiv.Perm.noShortCyclesProb_zero, mul_one,
    Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [a, (hj₀_eq j).not.mpr hj])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
  simp only [a, (hj₀_eq j₀).mpr rfl, ↓reduceIte, j₀]
  rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk,
    mul_comm ((k : ℝ) ^ (n / k))]

/-- Lower bound `n ^ (-(n / k))` on the probability of `n / k` disjoint `k`-cycles (`main.tex`
L3779). -/
theorem uniformMeasure_real_nodeOrbitCount_div_ge (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {n k : ℕ} (hV : Fintype.card V = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hdvd : k ∣ n) :
    (n : ℝ) ^ (-((n / k : ℕ) : ℝ)) ≤
      (Equiv.Perm.uniformMeasure V).real {σ : Equiv.Perm V | nodeOrbitCount σ k = n / k} := by
  rw [uniformMeasure_real_nodeOrbitCount_div_eq V hV hn hk hdvd,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ n), Real.rpow_natCast, ← one_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hfac : ((n / k).factorial : ℝ) ≤ ((n / k : ℕ) : ℝ) ^ (n / k) :=
    by exact_mod_cast Nat.factorial_le_pow (n / k)
  exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq
    ((mul_pow _ _ _).symm.trans (congrArg (· ^ (n / k))
      (by exact_mod_cast (mul_comm (n / k) k).trans (Nat.mul_div_cancel' hdvd))))

private lemma secondMoment_ge_short_orbits_aux {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {n : ℕ} (k : ℕ) (hV : Fintype.card V = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hdvd : k ∣ n)
    (r : ℝ) (hr : 0 ≤ r) (φ : ℕ → ℝ) (hφ1 : ∀ m, 1 ≤ m → 1 ≤ φ m) (hφk : 1 + r ≤ φ k) :
    Real.exp (-((n / k : ℕ) : ℝ) * Real.log (n : ℝ) +
        (((n / k).choose 2 * k : ℕ) : ℝ) * Real.log (1 + r)) ≤
      ∫ σ, (∏ O ∈ allEdgeOrbits σ, φ (#O)) ∂Equiv.Perm.uniformMeasure V := by
  let E : Set (Equiv.Perm V) := {σ | nodeOrbitCount σ k = n / k}
  have horb {σ : Equiv.Perm V} (hσ : σ ∈ E) :
      (1 + r) ^ ((n / k).choose 2 * k) ≤ ∏ O ∈ allEdgeOrbits σ, φ (#O) := by
    by_cases hdiv2 : 2 ≤ n / k
    · have hkn_choose : k ≤ (Fintype.card V).choose 2 := by
        have h2k : 2 * k ≤ n := (Nat.mul_le_mul_right k hdiv2).trans_eq
          ((mul_comm _ _).trans (Nat.mul_div_cancel' hdvd))
        have h2c : 2 * k ≤ n * (n - 1) := by
          rcases eq_or_lt_of_le hk with rfl | hk2
          · simpa using le_trans (by omega : 2 ≤ 2 * (n - 1)) (Nat.mul_le_mul_right _ h2k)
          · exact h2k.trans (Nat.le_mul_of_pos_right n (by omega))
        rw [hV]; have := two_mul_choose_two n; omega
      rw [prod_allEdgeOrbits_eq_prod_Icc σ φ]
      have h1 : ∀ m ∈ Finset.Icc 1 ((Fintype.card V).choose 2),
          1 ≤ (φ m) ^ (edgeOrbitCount σ m) := fun m hm ↦
        one_le_pow₀ (hφ1 m (Finset.mem_Icc.mp hm).1)
      have hrest : (1 : ℝ) ≤ ∏ m ∈ (Finset.Icc 1 ((Fintype.card V).choose 2)).erase k,
          (φ m) ^ (edgeOrbitCount σ m) := by
        simpa using Finset.prod_le_prod₀ (s := (Finset.Icc 1 ((Fintype.card V).choose 2)).erase k)
          (f := fun _ ↦ (1 : ℝ)) (g := fun m ↦ (φ m) ^ (edgeOrbitCount σ m))
          (fun _ _ ↦ zero_le_one) fun m hm ↦ h1 m (Finset.mem_of_mem_erase hm)
      have hsingle : (φ k) ^ (edgeOrbitCount σ k) ≤
          ∏ m ∈ Finset.Icc 1 ((Fintype.card V).choose 2), (φ m) ^ (edgeOrbitCount σ m) := by
        classical rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨hk, hkn_choose⟩)]
        exact le_mul_of_one_le_right
          (zero_le_one.trans (h1 k (Finset.mem_Icc.mpr ⟨hk, hkn_choose⟩))) hrest
      have hNk : (n / k).choose 2 * k ≤ edgeOrbitCount σ k :=
        (hσ ▸ choose_two_mul_le_edgeOrbitCount σ hk)
      exact ((pow_le_pow_left₀ (by positivity) hφk _).trans
        (pow_le_pow_right₀ (by linarith) hNk)).trans hsingle
    · rw [Nat.choose_eq_zero_of_lt (by omega : n / k < 2), zero_mul, pow_zero]
      simpa using Finset.prod_le_prod₀ (s := allEdgeOrbits σ) (f := fun _ ↦ (1 : ℝ))
        (g := fun O ↦ φ (#O)) (fun _ _ ↦ zero_le_one) fun O hO ↦
          hφ1 (#O) (Finset.mem_Icc.mp (card_mem_Icc_of_mem_allEdgeOrbits hO)).1
  have hint : (Equiv.Perm.uniformMeasure V).real E * (1 + r) ^ ((n / k).choose 2 * k) ≤
      ∫ σ, (∏ O ∈ allEdgeOrbits σ, φ (#O)) ∂Equiv.Perm.uniformMeasure V := by
    have hpt : ∀ σ : Equiv.Perm V, E.indicator (fun _ ↦ (1 + r) ^ ((n / k).choose 2 * k)) σ ≤
        ∏ O ∈ allEdgeOrbits σ, φ (#O) := fun σ ↦ by
      by_cases hσ : σ ∈ E
      · rw [Set.indicator_of_mem hσ]; exact horb hσ
      · rw [Set.indicator_of_notMem hσ]; exact Finset.prod_nonneg fun O hO ↦
          zero_le_one.trans (hφ1 (#O) (Finset.mem_Icc.mp (card_mem_Icc_of_mem_allEdgeOrbits hO)).1)
    have h := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) hpt
    rwa [integral_indicator E.toFinite.measurableSet, setIntegral_const, smul_eq_mul] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine le_trans ?_ hint
  rw [Real.exp_add, mul_comm (-((n / k : ℕ) : ℝ)), ← Real.rpow_def_of_pos hn_pos,
    Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (uniformMeasure_real_nodeOrbitCount_div_ge V hV hn hk hdvd) (by positivity)

/-- **Short-orbit lower bound for the Gaussian Wigner second moment**. -/
theorem gaussian_secondMoment_ge_short_orbits (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {n k : ℕ} (hV : Fintype.card V = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hdvd : k ∣ n)
    {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.exp (-((n / k : ℕ) : ℝ) * Real.log (n : ℝ) +
        (((n / k).choose 2 * k : ℕ) : ℝ) * Real.log (1 + ρ ^ (2 * k))) ≤
      ∫ p, ((gaussianPlantedMeasure V ρ).rnDeriv (gaussianNullMeasure V) p).toReal ^ 2
        ∂gaussianNullMeasure V := by
  rw [(gaussian_secondMoment_eq_orbitProd V hρ).2.2]
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hlt (m : ℕ) (hm : 1 ≤ m) : ρ ^ (2 * m) < 1 :=
    (pow_mul ρ 2 m).symm ▸ pow_lt_one₀ (sq_nonneg ρ) hρ2_lt (by omega)
  refine secondMoment_ge_short_orbits_aux k hV hn hk hdvd (ρ ^ (2 * k))
    (by rw [pow_mul]; positivity) (fun m ↦ (1 - ρ ^ (2 * m))⁻¹)
    (fun m hm ↦ one_le_inv_iff₀.mpr ⟨by linarith [hlt m hm],
      by linarith [show 0 ≤ ρ ^ (2 * m) from by rw [pow_mul]; positivity]⟩) ?_
  rw [← one_div, le_div_iff₀ (by linarith [hlt k hk])]; nlinarith [sq_nonneg (ρ ^ (2 * k))]

/-- **Short-orbit lower bound for the Erdős–Rényi second moment**. -/
theorem er_secondMoment_ge_short_orbits (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {n k : ℕ} (hV : Fintype.card V = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hdvd : k ∣ n)
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    let ρ := erCorr p s
    Real.exp (-((n / k : ℕ) : ℝ) * Real.log (n : ℝ) +
        (((n / k).choose 2 * k : ℕ) : ℝ) * Real.log (1 + ρ ^ (2 * k))) ≤
      ∫ q, ((erPlantedMeasure V p s).rnDeriv (erNullMeasure V p s) q).toReal ^ 2
        ∂erNullMeasure V p s :=
  (er_secondMoment_eq_orbitProd V hp hps).2.2 ▸ secondMoment_ge_short_orbits_aux k hV hn hk
    hdvd (erCorr p s ^ (2 * k)) (pow_nonneg (erCorr_nonneg p s) _)
    (fun m ↦ 1 + erCorr p s ^ (2 * m)) (fun m _ ↦ by
      linarith [pow_nonneg (erCorr_nonneg p s) (2 * m)]) le_rfl

private lemma tendsto_short_orbit_exp_atTop {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ} {r : ℕ → ℝ}
    (hk1 : ∀ᶠ n in atTop, 1 ≤ k n) (hdvd : ∀ᶠ n in atTop, k n ∣ n)
    (hk_little : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hr_lb : ∀ᶠ n : ℕ in atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ r n) :
    Tendsto (fun n ↦ Real.exp (-((n / k n : ℕ) : ℝ) * Real.log (n : ℝ) +
        (((n / k n).choose 2 * k n : ℕ) : ℝ) * Real.log (1 + r n))) atTop atTop := by
  let u : ℕ → ℝ := fun n ↦ (2 + ε) * Real.log (n : ℝ) / (n : ℝ)
  have h1u_lim : Tendsto (fun n : ℕ ↦ 1 + u n) atTop (𝓝 1) := by
    simpa [u, mul_div_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (2 + ε))
  have hratio_gt : 1 < (2 + ε) / (2 + ε / 2) := (one_lt_div (by positivity)).mpr (by linarith)
  have hm_top : Tendsto (fun n ↦ ((n / k n : ℕ) : ℝ)) atTop atTop := tendsto_atTop.mpr fun B ↦ by
    have hpos : 0 < max B 1 := by positivity
    filter_upwards [eventually_ge_atTop 1, hk1, hdvd,
      hk_little.eventually (gt_mem_nhds (inv_pos.mpr hpos))] with n hn1 hkn1 hdvdn hlt
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hkn1
    have hmul : ((n / k n : ℕ) : ℝ) * (k n : ℝ) = (n : ℝ) := by
      exact_mod_cast (mul_comm (n / k n) (k n)).trans (Nat.mul_div_cancel' hdvdn)
    rw [show (k n : ℝ) / (n : ℝ) = (((n / k n : ℕ) : ℝ))⁻¹ by
      rw [← hmul, mul_comm, div_mul_eq_div_div, div_self hk_pos.ne', one_div]] at hlt
    have hm_pos : (0 : ℝ) < ((n / k n : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hn1 hdvdn) hkn1
    exact (le_max_left B 1).trans ((inv_lt_inv₀ hm_pos hpos).mp hlt).le
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Real.tendsto_exp_atTop.comp (tendsto_atTop_mono' atTop ?_
    ((hm_top.atTop_mul_atTop₀ hlog_top).atTop_mul_const (by positivity : 0 < ε / 8)))
  filter_upwards [eventually_ge_atTop 2, hk1, hdvd, hr_lb,
    h1u_lim.eventually (gt_mem_nhds hratio_gt),
    hm_top.eventually_ge_atTop ((8 + 2 * ε) / ε), hlog_top.eventually_ge_atTop 0] with
    n hn2 hkn1 hdvdn hrlbn h1un hmn hlog0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu0 : 0 ≤ u n := by dsimp [u]; positivity
  have hlog_u : (2 + ε / 2) * Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (1 + r n) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + u n)
    have h2 : 1 - (1 + u n)⁻¹ = u n / (1 + u n) := by
      field_simp [show 1 + u n ≠ 0 by linarith]; ring
    have h3 : (2 + ε / 2) * Real.log (n : ℝ) / (n : ℝ) ≤ u n / (1 + u n) := by
      dsimp [u]; rw [div_div, le_div_iff₀ (mul_pos hn_pos (by linarith))]
      have := (lt_div_iff₀ (by positivity : 0 < 2 + ε / 2)).mp h1un
      rw [show (2 + ε / 2) * Real.log (n : ℝ) / (n : ℝ) * ((n : ℝ) * (1 + u n)) =
          (2 + ε / 2) * (1 + u n) * Real.log (n : ℝ) by field_simp [hn_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by linarith) hlog0
    linarith [Real.log_le_log (by linarith) (by linarith : 1 + u n ≤ 1 + r n)]
  set m := n / k n; have hm1 : 1 ≤ m := by
    have hge : 1 ≤ (8 + 2 * ε) / ε := by rw [le_div_iff₀ hε]; linarith
    exact_mod_cast hge.trans hmn
  have hchoose_id : (((m.choose 2 * k n : ℕ) : ℝ)) = (n : ℝ) * ((m : ℝ) - 1) / 2 := by
    have hnat : 2 * (m.choose 2 * k n) = n * (m - 1) := by
      rw [show 2 * (m.choose 2 * k n) = (2 * m.choose 2) * k n by ring, two_mul_choose_two]
      nlinarith [(mul_comm m (k n)).trans (Nat.mul_div_cancel' hdvdn)]
    have hcast : (2 : ℝ) * (((m.choose 2 * k n : ℕ) : ℝ)) = (n : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hm1, Nat.cast_one] at hcast; linarith
  have hprod_lb : (n : ℝ) * ((m : ℝ) - 1) / 2 * ((2 + ε / 2) * Real.log (n : ℝ) / (n : ℝ)) ≤
      (((m.choose 2 * k n : ℕ) : ℝ)) * Real.log (1 + r n) :=
    hchoose_id ▸ mul_le_mul_of_nonneg_left hlog_u
      (by have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          positivity)
  have hsimp : -(m : ℝ) * Real.log (n : ℝ) +
      (n : ℝ) * ((m : ℝ) - 1) / 2 * ((2 + ε / 2) * Real.log (n : ℝ) / (n : ℝ)) =
      Real.log (n : ℝ) * ((ε / 4) * (m : ℝ) - (2 + ε / 2) / 2) := by
    field_simp [hn_pos.ne']; ring
  linarith [mul_le_mul_of_nonneg_left (by linarith [(div_le_iff₀ hε).mp hmn] :
    (ε / 8) * (m : ℝ) ≤ (ε / 4) * (m : ℝ) - (2 + ε / 2) / 2) hlog0]

/-- **Divergence of the Gaussian second moment from short orbits (`k = o(n)`)**. -/
theorem gaussian_secondMoment_tendsto_atTop_of_short_orbits {ε : ℝ} (hε : 0 < ε)
    {k : ℕ → ℕ} {ρ : ℕ → ℝ} (hk1 : ∀ᶠ n in atTop, 1 ≤ k n) (hdvd : ∀ᶠ n in atTop, k n ∣ n)
    (hk_little : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hρ_lt : ∀ᶠ n in atTop, |ρ n| < 1)
    (hρ_lb : ∀ᶠ n : ℕ in atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (ρ n) ^ (2 * k n)) :
    Tendsto (fun n ↦ ∫ p, ((gaussianPlantedMeasure (Fin n) (ρ n)).rnDeriv
        (gaussianNullMeasure (Fin n)) p).toReal ^ 2 ∂gaussianNullMeasure (Fin n)) atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop 1, hk1, hdvd, hρ_lt] with n hn1 hkn1 hdvdn hρn
    exact gaussian_secondMoment_ge_short_orbits (Fin n) (Fintype.card_fin n) hn1 hkn1 hdvdn
      hρn) (tendsto_short_orbit_exp_atTop hε hk1 hdvd hk_little hρ_lb)

/-- **Divergence of the Erdős–Rényi second moment from short orbits (`k = o(n)`)**. -/
theorem er_secondMoment_tendsto_atTop_of_short_orbits {ε : ℝ} (hε : 0 < ε)
    {k : ℕ → ℕ} {p s : ℕ → unitInterval} (hk1 : ∀ᶠ n in atTop, 1 ≤ k n)
    (hdvd : ∀ᶠ n in atTop, k n ∣ n)
    (hk_little : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ)) (hps : ∀ᶠ n in atTop, (p n : ℝ) * (s n : ℝ) < 1)
    (hρ_lb : ∀ᶠ n : ℕ in atTop,
      (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (erCorr (p n) (s n)) ^ (2 * k n)) :
    Tendsto (fun n ↦ ∫ q, ((erPlantedMeasure (Fin n) (p n) (s n)).rnDeriv
        (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
        ∂erNullMeasure (Fin n) (p n) (s n)) atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop 1, hk1, hdvd, hp, hps] with n hn1 hkn1 hdvdn hpn hpsn
    exact er_secondMoment_ge_short_orbits (Fin n) (Fintype.card_fin n) hn1 hkn1 hdvdn hpn
      hpsn) (tendsto_short_orbit_exp_atTop hε hk1 hdvd hk_little hρ_lb)

/-- **Fixed-point (`k = 1`) blow-up of the Gaussian unconditional second moment**. -/
theorem gaussian_secondMoment_tendsto_atTop_of_fixedPoints {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ_lt : ∀ᶠ n in atTop, |ρ n| < 1)
    (hρ_lb : ∀ᶠ n : ℕ in atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (ρ n) ^ 2) :
    Tendsto (fun n ↦ ∫ p, ((gaussianPlantedMeasure (Fin n) (ρ n)).rnDeriv
        (gaussianNullMeasure (Fin n)) p).toReal ^ 2 ∂gaussianNullMeasure (Fin n)) atTop atTop :=
  gaussian_secondMoment_tendsto_atTop_of_short_orbits (k := fun _ ↦ 1) hε
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ one_dvd _)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    hρ_lt (by simpa using hρ_lb)

/-- **Fixed-point (`k = 1`) blow-up of the Erdős–Rényi unconditional second moment**. -/
theorem er_secondMoment_tendsto_atTop_of_fixedPoints {ε : ℝ} (hε : 0 < ε)
    {p s : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ))
    (hps : ∀ᶠ n in atTop, (p n : ℝ) * (s n : ℝ) < 1)
    (hρ_lb : ∀ᶠ n : ℕ in atTop,
      (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (erCorr (p n) (s n)) ^ 2) :
    Tendsto (fun n ↦ ∫ q, ((erPlantedMeasure (Fin n) (p n) (s n)).rnDeriv
        (erNullMeasure (Fin n) (p n) (s n)) q).toReal ^ 2
        ∂erNullMeasure (Fin n) (p n) (s n)) atTop atTop :=
  er_secondMoment_tendsto_atTop_of_short_orbits (k := fun _ ↦ 1) hε
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ one_dvd _)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    hp hps (by simpa using hρ_lb)

end Papers.arxiv_2008_10097
