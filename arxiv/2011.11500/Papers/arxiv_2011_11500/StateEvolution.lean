module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.NormalTailBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2011_11500.AMP
public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Planted $k$-Densest Sub-Hypergraph: AMP Gaussian Moments and State Evolution

This module formalizes the exact Gaussian message moments, multidimensional and factorized
state-evolution maps, tangent-bifurcation analysis, and asymptotic $\gamma(\beta_{\mathrm{AMP}}) /
\gamma_{\mathrm{AMP}} \to 1$ convergence of Luca Corinzia, Paolo Penna, Wojciech Szpankowski,
and Joachim M. Buhmann, *Statistical and computational thresholds for the planted $k$-densest
sub-hypergraph problem* (`arXiv:2011.11500v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_11500.hasLaw_ampRescaledTensor_apply`,
  `Papers.arxiv_2011_11500.integral_ampRescaledTensor_apply`,
  `Papers.arxiv_2011_11500.variance_ampRescaledTensor_apply`,
  `Papers.arxiv_2011_11500.integral_ampRescaledTensor_sq_apply`: exact Gaussian laws and
  moments of the rescaled observation entries $S_e$.
* `Papers.arxiv_2011_11500.hasLaw_ampFullMessageX`,
  `Papers.arxiv_2011_11500.integral_ampFullMessageX_eq`,
  `Papers.arxiv_2011_11500.variance_ampFullMessageX_eq`,
  `Papers.arxiv_2011_11500.integral_ampFullMessageA_eq`: exact Gaussian distribution and
  state-evolution moments of the AMP messages $x_i^{(t)}$ and $A_i^{(t)}$.
* `Papers.arxiv_2011_11500.seMultiOrderTensor`, `Papers.arxiv_2011_11500.seMultiMap`,
  `Papers.arxiv_2011_11500.seFactorizedMap`,
  `Papers.arxiv_2011_11500.bernoulliGaussianMGF_eq`,
  `Papers.arxiv_2011_11500.seAsymptoticMap`, `Papers.arxiv_2011_11500.seLinearMap`,
  `Papers.arxiv_2011_11500.betaAMP`, `Papers.arxiv_2011_11500.seAsymptoticMap_tangency`,
  `Papers.arxiv_2011_11500.normalizedSNR_betaAMP_eq`,
  `Papers.arxiv_2011_11500.tendsto_normalizedSNR_betaAMP_div_gammaAMP_one`: multidimensional and
  single-letter state evolution, tangent-bifurcation threshold, and convergence of
  $\gamma(\beta_{\mathrm{AMP}}) / \gamma_{\mathrm{AMP}} \to 1$.

## Source correspondence

* `sections/amp.tex`:
  * Lines 48--53: `seMultiOrderTensor`, `seMultiMap`.
  * Eq. (14), Claim 1: `seFactorizedMap`,
    `tendsto_normalizedSNR_betaAMP_div_gammaAMP_one`.
* `appendix/appendix_amp.tex`:
  * Eq. (39), Eq. (40), Eq. (41):
    `integral_ampFullMessageX_eq`, `variance_ampFullMessageX_eq`, `integral_ampFullMessageA_eq`.
  * Lines 111--117: `seMultiMap`, `bernoulliGaussianMGF_eq`, `seAsymptoticMap`, `betaAMP`,
    `seAsymptoticMap_tangency`, `normalizedSNR_betaAMP_eq`.

## Source notation notes

* `sections/amp.tex:59` omits the exponent `d - 1` on `m_t` inside `\hat{m}_t` (likewise omitted
  in `\hat{m}_t = \beta^2 \binom{p-1}{d-1} m_t` at `appendix/appendix_amp.tex:115`, while the
  resulting critical bias `\beta_{\mathrm{AMP}}` on line 116 reflects the `m_t^{d-1}` scaling).
* `appendix/appendix_amp.tex:90,100--101,116,119` write `\binom{n-1}{d-1}` for
  `\binom{p-1}{d-1}`, omit the outer factor `\beta^2 \binom{p-1}{d-1}` on
  `\mathbb{E}_Z[S_{i i_2 \dots i_h}^2]` (present on line 92), and use residual `h` for `d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2011_11500

private lemma prod_solutionIndicator_eq_ite {p k d : ℕ} (x : Solution p k) (e : Hyperedge p d) :
    (∏ j ∈ e.verts, solutionIndicator x j) = if e ∈ solutionEdges d x then 1 else 0 := by
  by_cases he : e ∈ solutionEdges d x
  · simp only [he, ↓reduceIte]
    exact Finset.prod_eq_one fun j hj ↦ by
      simp [solutionIndicator_apply, mem_solutionEdges_iff.mp he hj]
  · simp only [he, ↓reduceIte]
    obtain ⟨a, hae, hax⟩ := Finset.not_subset.mp fun h ↦ he (mem_solutionEdges_iff.mpr h)
    exact Finset.prod_eq_zero hae (by simp [solutionIndicator_apply, hax])

private lemma prod_solutionIndicator_sq_eq_ite {p k d : ℕ} (x : Solution p k) (e : Hyperedge p d) :
    (∏ j ∈ e.verts, (solutionIndicator x j) ^ 2) = if e ∈ solutionEdges d x then 1 else 0 := by
  simp_rw [sq, solutionIndicator_mul_self]
  exact prod_solutionIndicator_eq_ite x e

/-- Exact Gaussian law of each rescaled observation entry $S_e$ under `obsLaw d β x`. -/
theorem hasLaw_ampRescaledTensor_apply {p k d : ℕ} (β : ℝ) (x : Solution p k)
    (e : Hyperedge p d) :
    HasLaw (fun Y : ObsVec p d ↦ ampRescaledTensor p d β Y e)
      (gaussianReal
        (β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ) *
          (if e ∈ solutionEdges d x then β else 0))
        (NNReal.mk ((β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ)) ^ 2) (sq_nonneg _) * 1))
      (obsLaw d β x) := by
  let μ₀ : Hyperedge p d → ℝ := fun e' ↦ if e' ∈ solutionEdges d x then β else 0
  have heval : HasLaw (fun Y : ObsVec p d ↦ Y e) (gaussianReal (μ₀ e) 1) (obsLaw d β x) :=
    { aemeasurable := (measurable_pi_apply e).aemeasurable
      map_eq := by rw [obsLaw_def]; exact (measurePreserving_eval _ e).map_eq }
  have hmul := ProbabilityTheory.gaussianReal_const_mul heval
    (β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))
  simpa only [ampRescaledTensor_apply, μ₀] using hmul

/-- Exact expectation $\mathbb{E}[S_e] = \beta^2 \sqrt{\binom{p-1}{d-1}} \prod_{j \in e} x_j$
under `obsLaw d β x`. -/
theorem integral_ampRescaledTensor_apply {p k d : ℕ} (β : ℝ) (x : Solution p k)
    (e : Hyperedge p d) :
    (∫ Y : ObsVec p d, ampRescaledTensor p d β Y e ∂(obsLaw d β x)) =
      β ^ 2 * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ) *
        ∏ j ∈ e.verts, solutionIndicator x j := by
  have hl := hasLaw_ampRescaledTensor_apply β x e
  rw [hl.integral_eq, ProbabilityTheory.integral_id_gaussianReal, prod_solutionIndicator_eq_ite]
  by_cases he : e ∈ solutionEdges d x
  · simp [he, sq]; ring
  · simp [he]

/-- Exact variance $\mathrm{Var}(S_e) = \beta^2 \binom{p-1}{d-1}$ under `obsLaw d β x`. -/
theorem variance_ampRescaledTensor_apply {p k d : ℕ} (β : ℝ) (x : Solution p k)
    (e : Hyperedge p d) :
    Var[fun Y : ObsVec p d ↦ ampRescaledTensor p d β Y e; obsLaw d β x] =
      β ^ 2 * (Nat.choose (p - 1) (d - 1) : ℝ) := by
  have hl := hasLaw_ampRescaledTensor_apply β x e
  rw [← ProbabilityTheory.variance_id_map hl.aemeasurable, hl.map_eq,
    ProbabilityTheory.variance_id_gaussianReal]
  simp only [NNReal.coe_mk, mul_one, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Exact second moment $\mathbb{E}[S_e^2] = \beta^2 \binom{p-1}{d-1} (\beta^2 \prod_{j \in e}
x_j^2 + 1)$ under `obsLaw d β x` (restoring the outer $\beta^2 \binom{p-1}{d-1}$ omitted in
`appendix/appendix_amp.tex:100`, matching line 92). -/
theorem integral_ampRescaledTensor_sq_apply {p k d : ℕ} (β : ℝ) (x : Solution p k)
    (e : Hyperedge p d) :
    (∫ Y : ObsVec p d, (ampRescaledTensor p d β Y e) ^ 2 ∂(obsLaw d β x)) =
      β ^ 2 * (Nat.choose (p - 1) (d - 1) : ℝ) *
        (β ^ 2 * (∏ j ∈ e.verts, (solutionIndicator x j) ^ 2) + 1) := by
  have hl := hasLaw_ampRescaledTensor_apply β x e
  have hmem : MemLp (fun Y : ObsVec p d ↦ ampRescaledTensor p d β Y e) 2 (obsLaw d β x) :=
    (MeasureTheory.memLp_map_measure_iff aestronglyMeasurable_id hl.aemeasurable).mp
      (hl.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)
  have hsub := ProbabilityTheory.variance_eq_sub hmem
  have h_expect_sq :
      (obsLaw d β x)[(fun Y : ObsVec p d ↦ ampRescaledTensor p d β Y e) ^ 2] =
        Var[fun Y : ObsVec p d ↦ ampRescaledTensor p d β Y e; obsLaw d β x] +
          (∫ Y : ObsVec p d, ampRescaledTensor p d β Y e ∂(obsLaw d β x)) ^ 2 := by
    change _ = _ + ((obsLaw d β x)[fun Y ↦ ampRescaledTensor p d β Y e]) ^ 2
    linarith
  rw [show (fun Y : ObsVec p d ↦ (ampRescaledTensor p d β Y e) ^ 2) =
      (fun Y : ObsVec p d ↦ ampRescaledTensor p d β Y e) ^ 2 from rfl, h_expect_sq,
    variance_ampRescaledTensor_apply, integral_ampRescaledTensor_apply,
    prod_solutionIndicator_eq_ite, prod_solutionIndicator_sq_eq_ite]
  by_cases he : e ∈ solutionEdges d x
  · simp only [he, ↓reduceIte, mul_one]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  · simp [he]

/-- Exact Gaussian law of the full AMP message $x_i^{(t)}$ under `obsLaw d β x` when `xHatCav` is
fixed and `1 ≤ d ≤ p`. -/
theorem hasLaw_ampFullMessageX {p k d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p) (β : ℝ)
    (x : Solution p k) (xHatCav : Fin p → Hyperedge p d → ℝ) (i : Fin p) :
    HasLaw (fun Y : ObsVec p d ↦ ampFullMessageX (ampRescaledTensor p d β Y) xHatCav i)
      (gaussianReal
        (β ^ 2 * solutionIndicator x i *
          ∑ e ∈ incidentEdges p d i, ∏ j ∈ e.verts.erase i, (solutionIndicator x j * xHatCav j e))
        (NNReal.mk
          (β ^ 2 * ∑ e ∈ incidentEdges p d i, ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))))
      (obsLaw d β x) := by
  have hC_pos : 0 < Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega : d - 1 ≤ p - 1)))
  let c : Hyperedge p d → ℝ := fun e ↦ β * ∏ j ∈ e.verts.erase i, xHatCav j e
  have hfun : (fun Y : ObsVec p d ↦ ampFullMessageX (ampRescaledTensor p d β Y) xHatCav i) =
      fun Y ↦ ∑ e ∈ incidentEdges p d i, c e * Y e := by
    funext Y
    rw [ampFullMessageX_def]
    simp_rw [ampRescaledTensor_apply]
    have hmul_sum : (∑ e ∈ incidentEdges p d i, β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ) *
          Y e * ∏ j ∈ e.verts.erase i, xHatCav j e) =
        Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ) * ∑ e ∈ incidentEdges p d i, c e * Y e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp [c]; ring
    rw [hmul_sum, ← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
  let P := obsLaw d β x
  let μ₀ : Hyperedge p d → ℝ := fun e ↦ if e ∈ solutionEdges d x then β else 0
  have h_indep_coord : iIndepFun (fun e (Y : ObsVec p d) ↦ Y e) P := by
    rw [show P = Measure.pi fun e : Hyperedge p d ↦ gaussianReal (μ₀ e) 1 from obsLaw_def d β x]
    exact iIndepFun_pi (X := fun _ (r : ℝ) ↦ r) (fun _ ↦ aemeasurable_id)
  have h_indep : iIndepFun (fun e (Y : ObsVec p d) ↦ c e * Y e) P :=
    (h_indep_coord.comp (fun e r ↦ c e * r) fun e ↦ measurable_const.mul measurable_id).congr
      fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have h_law : ∀ e ∈ incidentEdges p d i,
      HasLaw (fun Y : ObsVec p d ↦ c e * Y e)
        (gaussianReal (c e * μ₀ e) (NNReal.mk ((c e) ^ 2) (sq_nonneg _) * 1)) P := by
    intro e _
    have heval : HasLaw (fun Y : ObsVec p d ↦ Y e) (gaussianReal (μ₀ e) 1) P :=
      { aemeasurable := (measurable_pi_apply e).aemeasurable
        map_eq := by
          rw [show P = Measure.pi fun e' : Hyperedge p d ↦ gaussianReal (μ₀ e') 1 from
            obsLaw_def d β x]
          exact (measurePreserving_eval _ e).map_eq }
    exact ProbabilityTheory.gaussianReal_const_mul heval (c e)
  have hsum_law :=
    ProbabilityTheory.gaussianReal_sum_of_iIndepFun h_indep (incidentEdges p d i) h_law
  have hmean : (∑ e ∈ incidentEdges p d i, c e * μ₀ e) = β ^ 2 * solutionIndicator x i *
      ∑ e ∈ incidentEdges p d i, ∏ j ∈ e.verts.erase i, (solutionIndicator x j * xHatCav j e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hi : i ∈ e.verts := mem_incidentEdges_iff.mp he
    have h1 : solutionIndicator x i * ∏ j ∈ e.verts.erase i, solutionIndicator x j =
        if e ∈ solutionEdges d x then 1 else 0 := by
      rw [Finset.mul_prod_erase _ _ hi, prod_solutionIndicator_eq_ite]
    have hμ : μ₀ e =
        β * (solutionIndicator x i * ∏ j ∈ e.verts.erase i, solutionIndicator x j) := by
      rw [h1]
      by_cases hex : e ∈ solutionEdges d x <;>
        simp only [μ₀, hex, ↓reduceIte, mul_one, mul_zero]
    rw [hμ]; dsimp [c]; rw [Finset.prod_mul_distrib]; ring
  have hvar : (∑ e ∈ incidentEdges p d i, (NNReal.mk ((c e) ^ 2) (sq_nonneg _) * 1)) =
      NNReal.mk
        (β ^ 2 * ∑ e ∈ incidentEdges p d i, ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2)
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) := by
    ext; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp [c]; rw [mul_one, mul_pow, Finset.prod_pow]
  rw [hfun]
  exact
    { aemeasurable := (Finset.measurable_sum _ fun e _ ↦
        measurable_const.mul (measurable_pi_apply e)).aemeasurable
      map_eq := by rw [hsum_law, hmean, hvar] }

/-- Exact state-evolution expectation identity Eq. (39) under `obsLaw d β x`:
$\mathbb{E}_{\mathbf{Z}}[x_i^{(t)}] = \beta^2 x_i \sum_{e \ni i} \prod_{j \in e \setminus \{i\}}
x_j \hat{x}_{j \to e}^{(t)}$. -/
theorem integral_ampFullMessageX_eq {p k d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p) (β : ℝ)
    (x : Solution p k) (xHatCav : Fin p → Hyperedge p d → ℝ) (i : Fin p) :
    (∫ Y : ObsVec p d, ampFullMessageX (ampRescaledTensor p d β Y) xHatCav i ∂(obsLaw d β x)) =
      β ^ 2 * solutionIndicator x i *
        ∑ e ∈ incidentEdges p d i,
          ∏ j ∈ e.verts.erase i, (solutionIndicator x j * xHatCav j e) := by
  rw [(hasLaw_ampFullMessageX hd hdp β x xHatCav i).integral_eq,
    ProbabilityTheory.integral_id_gaussianReal]

/-- Exact state-evolution variance identity Eq. (40) under `obsLaw d β x`:
$\mathrm{Var}_{\mathbf{Z}}[x_i^{(t)}] = \beta^2 \sum_{e \ni i} \prod_{j \in e \setminus \{i\}}
(\hat{x}_{j \to e}^{(t)})^2$. -/
theorem variance_ampFullMessageX_eq {p k d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p) (β : ℝ)
    (x : Solution p k) (xHatCav : Fin p → Hyperedge p d → ℝ) (i : Fin p) :
    Var[fun Y : ObsVec p d ↦ ampFullMessageX (ampRescaledTensor p d β Y) xHatCav i;
        obsLaw d β x] =
      β ^ 2 * ∑ e ∈ incidentEdges p d i, ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2 := by
  have hl := hasLaw_ampFullMessageX hd hdp β x xHatCav i
  rw [← ProbabilityTheory.variance_id_map hl.aemeasurable, hl.map_eq,
    ProbabilityTheory.variance_id_gaussianReal]
  rfl

/-- Exact state-evolution precision expectation Eq. (41) under `obsLaw d β x`:
$\mathbb{E}_{\mathbf{Z}}[A_i^{(t)}] = \beta^2 \sum_{e \ni i} (\beta^2 \prod_{j \in e} x_j^2 + 1)
\prod_{j \in e \setminus \{i\}} (\hat{x}_{j \to e}^{(t)})^2$. -/
theorem integral_ampFullMessageA_eq {p k d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p) (β : ℝ)
    (x : Solution p k) (xHatCav : Fin p → Hyperedge p d → ℝ) (i : Fin p) :
    (∫ Y : ObsVec p d, ampFullMessageA (ampRescaledTensor p d β Y) xHatCav i ∂(obsLaw d β x)) =
      β ^ 2 * ∑ e ∈ incidentEdges p d i,
        (β ^ 2 * (∏ j ∈ e.verts, (solutionIndicator x j) ^ 2) + 1) *
          ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2 := by
  have hC_pos : (0 : ℝ) < (Nat.choose (p - 1) (d - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : d - 1 ≤ p - 1))
  let term : Hyperedge p d → ObsVec p d → ℝ := fun e Y ↦
    (ampRescaledTensor p d β Y e) ^ 2 * ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2
  have h_int_term : ∀ e ∈ incidentEdges p d i, Integrable (term e) (obsLaw d β x) := fun e _ ↦ by
    have hl := hasLaw_ampRescaledTensor_apply β x e
    exact ((MeasureTheory.memLp_map_measure_iff aestronglyMeasurable_id hl.aemeasurable).mp
      (hl.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal 2)).integrable_sq.mul_const _
  rw [show (fun Y : ObsVec p d ↦ ampFullMessageA (ampRescaledTensor p d β Y) xHatCav i) =
      fun Y ↦ (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ * ∑ e ∈ incidentEdges p d i, term e Y by
        funext Y; rw [ampFullMessageA_def],
    integral_const_mul, MeasureTheory.integral_finsetSum _ h_int_term]
  have heach : ∀ e ∈ incidentEdges p d i, (∫ Y : ObsVec p d, term e Y ∂(obsLaw d β x)) =
      (Nat.choose (p - 1) (d - 1) : ℝ) * (β ^ 2 * (β ^ 2 *
        (∏ j ∈ e.verts, (solutionIndicator x j) ^ 2) + 1) *
          ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2) := fun e _ ↦ by
    dsimp [term]; rw [integral_mul_const, integral_ampRescaledTensor_sq_apply]; ring
  rw [Finset.sum_congr rfl heach, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hC_pos.ne',
    one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Order-$d$ indicator tensor $\mathbf{1}$ with entries `1` when $i_2 < \dots < i_d$ and `0`
otherwise (`sections/amp.tex:50`). -/
def seMultiOrderTensor (p d : ℕ) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ if ∀ a b : Fin d, 0 < (a : ℕ) → a < b → idx a < idx b then 1 else 0

theorem seMultiOrderTensor_def (p d : ℕ) :
    seMultiOrderTensor p d =
      fun idx ↦ if ∀ a b : Fin d, 0 < (a : ℕ) → a < b → idx a < idx b then 1 else 0 := by
  rfl

/-- Multidimensional state-evolution overlap update
$\mathbf{m}^{(t+1)} = \binom{p-1}{d-1}^{-1} \mathbb{E}_{\mathbf{x}, \mathbf{z}}[\mathbf{1}\{
\mathbf{x} \circ f(\hat{\mathbf{m}}, \hat{\mathbf{m}} \circ \mathbf{x} +
\hat{\mathbf{m}}^{\circ 1/2} \circ \mathbf{z})\}]$
(`sections/amp.tex:52`, `appendix/appendix_amp.tex:112`). -/
def seMultiMap {p k d : ℕ} (β : ℝ) (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (m : Fin p → ℝ) (i : Fin p) : ℝ :=
  let mHat : Fin p → ℝ := fun j ↦ β ^ 2 * (Nat.choose (p - 1) (d - 1) : ℝ) * m j
  let mHatSqrt : Fin p → ℝ := fun j ↦ Real.sqrt (mHat j)
  (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
    ∫ x : Solution p k, ∫ z : Fin p → ℝ,
      tensorMap (seMultiOrderTensor p d)
        (vecMul (solutionIndicator x)
          (f mHat (fun j ↦ mHat j * solutionIndicator x j + mHatSqrt j * z j))) i
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) ∂(uniformPrior p k)

theorem seMultiMap_def {p k d : ℕ} (β : ℝ) (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (m : Fin p → ℝ) :
    seMultiMap (p := p) (k := k) (d := d) β f m = fun i ↦
      let mHat : Fin p → ℝ := fun j ↦ β ^ 2 * (Nat.choose (p - 1) (d - 1) : ℝ) * m j
      let mHatSqrt : Fin p → ℝ := fun j ↦ Real.sqrt (mHat j)
      (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
        ∫ x : Solution p k, ∫ z : Fin p → ℝ,
          tensorMap (seMultiOrderTensor p d)
            (vecMul (solutionIndicator x)
              (f mHat (fun j ↦ mHat j * solutionIndicator x j + mHatSqrt j * z j))) i
          ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) ∂(uniformPrior p k) := by
  rfl

/-- Single-letter factorized state evolution map (Eq. (14), `sections/amp.tex:57`)
for a scalar prior `pPrior` and scalar threshold `f`. -/
def seFactorizedMap (pPrior : Measure ℝ) (f : ℝ → ℝ → ℝ) (mHat : ℝ) : ℝ :=
  ∫ x, ∫ z, x * f mHat (mHat * x + Real.sqrt mHat * z) ∂(gaussianReal 0 1) ∂pPrior

theorem seFactorizedMap_def (pPrior : Measure ℝ) (f : ℝ → ℝ → ℝ) (mHat : ℝ) :
    seFactorizedMap pPrior f mHat =
      ∫ x, ∫ z, x * f mHat (mHat * x + Real.sqrt mHat * z) ∂(gaussianReal 0 1) ∂pPrior := by
  rfl

/-- Exact Gaussian MGF identity underlying the sparse state-evolution approximation
$\mathbb{E}_z[\exp(\hat{m}/2 + \sqrt{\hat{m}} z)] = e^{\hat{m}}$
(`appendix/appendix_amp.tex:115`). -/
theorem bernoulliGaussianMGF_eq {mHat : ℝ} (hm : 0 ≤ mHat) :
    (∫ z : ℝ, Real.exp (mHat / 2 + Real.sqrt mHat * z) ∂(gaussianReal 0 1)) = Real.exp mHat := by
  rw [show (fun z : ℝ ↦ Real.exp (mHat / 2 + Real.sqrt mHat * z)) =
      fun z ↦ Real.exp (mHat / 2) * Real.exp (Real.sqrt mHat * z) from
      funext fun z ↦ Real.exp_add _ _, integral_const_mul]
  have hmgf : (∫ z : ℝ, Real.exp (Real.sqrt mHat * z) ∂(gaussianReal 0 1)) =
      Real.exp ((Real.sqrt mHat) ^ 2 / 2) := by
    simpa [mgf, id] using congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1))
      (Real.sqrt mHat)
  rw [hmgf, Real.sq_sqrt hm, ← Real.exp_add]
  congr 1; ring

/-- Sparse asymptotic state-evolution map $m \mapsto \delta^2 \exp(c m^{d - 1})$
(`appendix/appendix_amp.tex:115-116`). -/
def seAsymptoticMap (δ c : ℝ) (d : ℕ) (m : ℝ) : ℝ := δ ^ 2 * Real.exp (c * m ^ (d - 1))

theorem seAsymptoticMap_def (δ c : ℝ) (d : ℕ) (m : ℝ) :
    seAsymptoticMap δ c d m = δ ^ 2 * Real.exp (c * m ^ (d - 1)) := by
  rfl

/-- Linearized $d = 2$ state-evolution map $m \mapsto \delta^2 \exp(c m)$. -/
def seLinearMap (δ c m : ℝ) : ℝ := δ ^ 2 * Real.exp (c * m)

theorem seLinearMap_def (δ c m : ℝ) : seLinearMap δ c m = δ ^ 2 * Real.exp (c * m) := by
  rfl

/-- Analytical critical bias $\beta_{\mathrm{AMP}} = \sqrt{\frac{1}{e(d-1)}
\frac{p^{2(d-1)}}{\binom{p-1}{d-1} k^{2(d-1)}}}$ (`appendix/appendix_amp.tex:116`, where `h` stands
for `d`). -/
def betaAMP (p k d : ℕ) : ℝ :=
  Real.sqrt ((1 / (Real.exp 1 * ((d : ℝ) - 1))) *
    ((p : ℝ) ^ (2 * (d - 1)) / ((Nat.choose (p - 1) (d - 1) : ℝ) * (k : ℝ) ^ (2 * (d - 1)))))

theorem betaAMP_def (p k d : ℕ) :
    betaAMP p k d = Real.sqrt ((1 / (Real.exp 1 * ((d : ℝ) - 1))) * ((p : ℝ) ^ (2 * (d - 1)) /
      ((Nat.choose (p - 1) (d - 1) : ℝ) * (k : ℝ) ^ (2 * (d - 1))))) := by
  rfl

/-- Lower tangency inequality: at the critical coupling
$c_{\mathrm{crit}} = (e(d-1)\delta^{2(d-1)})^{-1}$, we have $m \le \delta^2 \exp(c_{\mathrm{crit}}
m^{d-1})$ for all $m > 0$. -/
theorem le_seAsymptoticMap_crit {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 < m) :
    m ≤ seAsymptoticMap δ (1 / (Real.exp 1 * ((d : ℝ) - 1) * δ ^ (2 * (d - 1)))) d m := by
  let d' : ℕ := d - 1
  have hd_real : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd'_eq : ((d' : ℕ) : ℝ) = (d : ℝ) - 1 := by
    dsimp [d']; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  let c_crit : ℝ := 1 / (Real.exp 1 * ((d : ℝ) - 1) * δ ^ (2 * d'))
  let t : ℝ := ((d : ℝ) - 1) * c_crit * m ^ d'
  have hexp_ge : Real.exp 1 * t ≤ Real.exp t := by
    have h1 := Real.add_one_le_exp (t - 1)
    rw [Real.exp_sub, sub_add_cancel] at h1
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos 1)).mp h1
  have hpow_le : m ^ d' ≤ (seAsymptoticMap δ c_crit d m) ^ d' := by
    rw [seAsymptoticMap_def, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    rw [show (d' : ℝ) * (c_crit * m ^ d') = t by dsimp [t]; rw [hd'_eq]; ring]
    have hcoeff : Real.exp 1 * t * δ ^ (2 * d') = m ^ d' := by
      dsimp [t, c_crit]; field_simp [hd_real.ne', (pow_pos hδ (2 * d')).ne']
    calc m ^ d' = Real.exp 1 * t * δ ^ (2 * d') := hcoeff.symm
      _ ≤ Real.exp t * δ ^ (2 * d') := mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      _ = δ ^ (2 * d') * Real.exp t := mul_comm _ _
  exact le_of_pow_le_pow_left₀ (by omega : d' ≠ 0)
    (mul_nonneg (sq_nonneg δ) (Real.exp_pos _).le) hpow_le

/-- Tangent-bifurcation theorem for `seAsymptoticMap` (`appendix/appendix_amp.tex:115-116`):
for `2 ≤ d` and `0 < δ`, with $c_{\mathrm{crit}} = (e(d-1)\delta^{2(d-1)})^{-1}$ and
$m_{\mathrm{crit}} = \delta^2 e^{1/(d-1)}$, $m_{\mathrm{crit}}$ is a fixed point with derivative
`1`, and for all $c > c_{\mathrm{crit}}$ and $m > 0$ we have $m < \delta^2 \exp(c m^{d-1})$. -/
theorem seAsymptoticMap_tangency {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    let c_crit := 1 / (Real.exp 1 * ((d : ℝ) - 1) * δ ^ (2 * (d - 1)))
    let m_crit := δ ^ 2 * Real.exp (1 / ((d : ℝ) - 1))
    seAsymptoticMap δ c_crit d m_crit = m_crit ∧
      HasDerivAt (seAsymptoticMap δ c_crit d) 1 m_crit ∧
      ∀ c > c_crit, ∀ m > 0, m < seAsymptoticMap δ c d m := by
  intro c_crit m_crit
  have hd_real : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hm_pow : m_crit ^ (d - 1) = δ ^ (2 * (d - 1)) * Real.exp 1 := by
    dsimp [m_crit]
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, hd_sub, mul_one_div_cancel hd_real.ne']
  have hcm : c_crit * m_crit ^ (d - 1) = 1 / ((d : ℝ) - 1) := by
    dsimp [c_crit]; rw [hm_pow]; field_simp [hd_real.ne', (pow_pos hδ (2 * (d - 1))).ne']
  have hfp : seAsymptoticMap δ c_crit d m_crit = m_crit := by rw [seAsymptoticMap_def, hcm]
  have hderiv : HasDerivAt (seAsymptoticMap δ c_crit d) 1 m_crit := by
    have hpow : HasDerivAt (fun m : ℝ ↦ m ^ (d - 1))
        (((d - 1 : ℕ) : ℝ) * m_crit ^ (d - 1 - 1)) m_crit :=
      hasDerivAt_pow (d - 1) m_crit
    have hfull := (hpow.const_mul c_crit).exp.const_mul (δ ^ 2)
    have hsub1 : (d - 1 : ℕ) - 1 + 1 = d - 1 := by omega
    have hslope : δ ^ 2 * (Real.exp (c_crit * m_crit ^ (d - 1)) *
        (c_crit * (((d - 1 : ℕ) : ℝ) * m_crit ^ (d - 1 - 1)))) = 1 := by
      calc _ = seAsymptoticMap δ c_crit d m_crit *
              (c_crit * ((d : ℝ) - 1) * m_crit ^ (d - 1 - 1)) := by
            rw [seAsymptoticMap_def, hd_sub]; ring
        _ = m_crit * (c_crit * ((d : ℝ) - 1) * m_crit ^ (d - 1 - 1)) := by rw [hfp]
        _ = c_crit * ((d : ℝ) - 1) * (m_crit ^ (d - 1 - 1) * m_crit) := by ring
        _ = c_crit * ((d : ℝ) - 1) * m_crit ^ (d - 1) := by rw [← pow_succ, hsub1]
        _ = 1 := by
            rw [mul_assoc, mul_comm ((d : ℝ) - 1) _, ← mul_assoc, hcm,
              one_div_mul_cancel hd_real.ne']
    rw [hslope] at hfull
    exact hfull
  refine ⟨hfp, hderiv, fun c hc m hm ↦ (le_seAsymptoticMap_crit hd hδ hm).trans_lt ?_⟩
  rw [seAsymptoticMap_def, seAsymptoticMap_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc
    (pow_pos hm (d - 1)))) (sq_pos_of_pos hδ)

/-- Tangent-bifurcation theorem for the $d = 2$ linear map `seLinearMap` (`m ↦ δ^2 exp(c m)`). -/
theorem seLinearMap_tangency {δ : ℝ} (hδ : 0 < δ) :
    let c_crit := 1 / (Real.exp 1 * δ ^ 2)
    let m_crit := δ ^ 2 * Real.exp 1
    seLinearMap δ c_crit m_crit = m_crit ∧
      HasDerivAt (seLinearMap δ c_crit) 1 m_crit ∧
      ∀ c > c_crit, ∀ m > 0, m < seLinearMap δ c m := by
  have h2 := seAsymptoticMap_tangency (d := 2) le_rfl hδ
  have hc : ((1 : ℝ) / (Real.exp 1 * ((2 : ℝ) - 1) * δ ^ (2 * (2 - 1)))) =
      1 / (Real.exp 1 * δ ^ 2) := by
    norm_num
  have hm : δ ^ 2 * Real.exp (1 / ((2 : ℝ) - 1)) = δ ^ 2 * Real.exp 1 := by
    norm_num
  have hfn : seAsymptoticMap δ (1 / (Real.exp 1 * δ ^ 2)) 2 =
      seLinearMap δ (1 / (Real.exp 1 * δ ^ 2)) :=
    funext fun m ↦ by simp [seAsymptoticMap_def, seLinearMap_def]
  dsimp only at h2
  simp only [Nat.cast_ofNat] at h2
  rw [hc, hm, hfn] at h2
  simpa only [seAsymptoticMap_def, seLinearMap_def, Nat.add_one_sub_one, pow_one] using h2

/-- Exact finite-$(p, k, d)$ identity linking `normalizedSNR p k d (betaAMP p k d)` and
`gammaAMP p k d` (`appendix/appendix_amp.tex:116-117`, Claim 1). -/
theorem normalizedSNR_betaAMP_eq {p k d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) (hdk : d ≤ k) :
    normalizedSNR p k d (betaAMP p k d) =
      gammaAMP p k d * Real.sqrt ((d : ℝ) * (Nat.choose k d : ℝ) /
        ((k : ℝ) * (Nat.choose (p - 1) (d - 1) : ℝ)) * ((p : ℝ) / (k : ℝ)) ^ (d - 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hdk)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rw [normalizedSNR_def, betaAMP_def, gammaAMP_def, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  by_cases hC0 : Nat.choose (p - 1) (d - 1) = 0
  · simp [hC0]
  · have hC_pos : (0 : ℝ) < Nat.choose (p - 1) (d - 1) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    have hpow_eq : ((p : ℝ) / (k : ℝ)) ^ (d - 1) * ((p : ℝ) / (k : ℝ)) ^ (d - 1) =
        (p : ℝ) ^ (2 * (d - 1)) / (k : ℝ) ^ (2 * (d - 1)) := by
      rw [← pow_add, ← two_mul, div_pow]
    calc (1 / (Real.exp 1 * ((d : ℝ) - 1))) * ((p : ℝ) ^ (2 * (d - 1)) /
            ((Nat.choose (p - 1) (d - 1) : ℝ) * (k : ℝ) ^ (2 * (d - 1)))) *
          ((Nat.choose k d : ℝ) / (k : ℝ) * (1 / (2 * Real.log p)))
        = (1 / (2 * Real.exp 1)) * ((p : ℝ) ^ (2 * (d - 1)) / (k : ℝ) ^ (2 * (d - 1))) *
            (1 / ((d : ℝ) * ((d : ℝ) - 1) * Real.log p)) *
            ((d : ℝ) * (Nat.choose k d : ℝ) / ((k : ℝ) * (Nat.choose (p - 1) (d - 1) : ℝ))) := by
          field_simp [hd_pos.ne', hd1_pos.ne', hk_pos.ne', hC_pos.ne', hlog_pos.ne']
      _ = (1 / (2 * Real.exp 1)) * ((p : ℝ) / (k : ℝ)) ^ (d - 1) *
            (1 / ((d : ℝ) * ((d : ℝ) - 1) * Real.log p)) * ((d : ℝ) * (Nat.choose k d : ℝ) /
              ((k : ℝ) * (Nat.choose (p - 1) (d - 1) : ℝ)) * ((p : ℝ) / (k : ℝ)) ^ (d - 1)) := by
          rw [← hpow_eq]; ring

/-- Asymptotic justification of Claim 1: for fixed `d ≥ 2` and `k p → ∞`
with `k p ≤ p`, the normalized SNR at `betaAMP p (k p) d` satisfies
`normalizedSNR p (k p) d (betaAMP p (k p) d) / gammaAMP p (k p) d → 1`. -/
theorem tendsto_normalizedSNR_betaAMP_div_gammaAMP_one {d : ℕ} (hd : 2 ≤ d)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) (hkp : ∀ᶠ p in atTop, k p ≤ p) :
    Tendsto (fun p ↦ normalizedSNR p (k p) d (betaAMP p (k p) d) / gammaAMP p (k p) d)
      atTop (𝓝 1) := by
  have h_desc_ratio : ∀ {n : ℕ}, d ≤ n →
      (((n - 1).descFactorial (d - 1) : ℝ) / (n : ℝ) ^ (d - 1)) =
        ∏ j : Fin (d - 1), (1 - ((j : ℝ) + 1) / (n : ℝ)) := fun {n} hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hn)
    have hprod_desc : ((n - 1).descFactorial (d - 1) : ℝ) =
        ∏ j ∈ Finset.range (d - 1), ((n : ℝ) - ((j : ℝ) + 1)) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < d - 1 := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    rw [hprod_desc, ← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (n : ℝ) - ((j : ℝ) + 1)) (d - 1),
      show (n : ℝ) ^ (d - 1) = ∏ _j : Fin (d - 1), (n : ℝ) by simp, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hn_pos.ne']
  have hlim_k : Tendsto
      (fun p : ℕ ↦ ∏ j : Fin (d - 1), (1 - ((j : ℝ) + 1) / (k p : ℝ))) atTop (𝓝 1) := by
    have hterm : ∀ j : Fin (d - 1),
        Tendsto (fun p : ℕ ↦ (1 : ℝ) - ((j : ℝ) + 1) / (k p : ℝ)) atTop (𝓝 1) := fun j ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ((j : ℝ) + 1))).div_atTop
          (tendsto_natCast_atTop_atTop.comp hk_top))
    simpa using tendsto_finsetProd Finset.univ fun j _ ↦ hterm j
  have hlim_p : Tendsto
      (fun p : ℕ ↦ ∏ j : Fin (d - 1), (1 - ((j : ℝ) + 1) / (p : ℝ))) atTop (𝓝 1) := by
    have hterm : ∀ j : Fin (d - 1),
        Tendsto (fun p : ℕ ↦ (1 : ℝ) - ((j : ℝ) + 1) / (p : ℝ)) atTop (𝓝 1) := fun j ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ((j : ℝ) + 1))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using tendsto_finsetProd Finset.univ fun j _ ↦ hterm j
  have hsqrt_lim : Tendsto (fun p : ℕ ↦ Real.sqrt
        ((∏ j : Fin (d - 1), (1 - ((j : ℝ) + 1) / (k p : ℝ))) /
          (∏ j : Fin (d - 1), (1 - ((j : ℝ) + 1) / (p : ℝ))))) atTop (𝓝 1) := by
    simpa using (hlim_k.div hlim_p one_ne_zero).sqrt
  refine hsqrt_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hk_top.eventually_ge_atTop d, hkp] with p hp hdk hkp_le
  have hdp : d ≤ p := hdk.trans hkp_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hk_pos : (0 : ℝ) < k p := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hdk)
  have hγ_pos : 0 < gammaAMP p (k p) d := by
    rw [gammaAMP_def]
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hd_real : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact Real.sqrt_pos.mpr (by positivity)
  rw [normalizedSNR_betaAMP_eq hp hd hdk, mul_div_cancel_left₀ _ hγ_pos.ne']
  congr 1
  have hfac_ne : ((Nat.factorial (d - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc_k : (d : ℝ) * (Nat.choose (k p) d : ℝ) / (k p : ℝ) =
      (((k p - 1).descFactorial (d - 1) : ℝ) / ((Nat.factorial (d - 1) : ℕ) : ℝ)) := by
    have hk_succ : (k p).descFactorial d = k p * (k p - 1).descFactorial (d - 1) := by
      have h := Nat.succ_descFactorial_succ (k p - 1) (d - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k p), Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    have hd_fact : Nat.factorial d = d * Nat.factorial (d - 1) := by
      have h := Nat.factorial_succ (d - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    have heq_real : (d : ℝ) * (Nat.choose (k p) d : ℝ) * ((Nat.factorial (d - 1) : ℕ) : ℝ) =
        (k p : ℝ) * ((k p - 1).descFactorial (d - 1) : ℝ) := by
      exact_mod_cast (show d * Nat.choose (k p) d * Nat.factorial (d - 1) =
          k p * (k p - 1).descFactorial (d - 1) by
        rw [← hk_succ, Nat.descFactorial_eq_factorial_mul_choose (k p) d, hd_fact]; ring)
    field_simp [hk_pos.ne', hfac_ne]
    exact heq_real
  have hdesc_p : (Nat.choose (p - 1) (d - 1) : ℝ) =
      ((p - 1).descFactorial (d - 1) : ℝ) / ((Nat.factorial (d - 1) : ℕ) : ℝ) := by
    have hreal : (Nat.choose (p - 1) (d - 1) : ℝ) * ((Nat.factorial (d - 1) : ℕ) : ℝ) =
        ((p - 1).descFactorial (d - 1) : ℝ) := by
      exact_mod_cast (Nat.mul_comm _ _).trans
        (Nat.descFactorial_eq_factorial_mul_choose (p - 1) (d - 1)).symm
    field_simp [hfac_ne]
    exact hreal
  rw [← h_desc_ratio hdk, ← h_desc_ratio hdp,
    show (d : ℝ) * (Nat.choose (k p) d : ℝ) / ((k p : ℝ) * (Nat.choose (p - 1) (d - 1) : ℝ)) *
        ((p : ℝ) / (k p : ℝ)) ^ (d - 1) =
      (((d : ℝ) * (Nat.choose (k p) d : ℝ) / (k p : ℝ)) / (Nat.choose (p - 1) (d - 1) : ℝ)) *
        ((p : ℝ) ^ (d - 1) / (k p : ℝ) ^ (d - 1)) by rw [div_pow]; ring,
    hdesc_k, hdesc_p]
  have hden_ne : ((p - 1).descFactorial (d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega : d - 1 ≤ p - 1)).ne'
  field_simp [hfac_ne, hden_ne, hk_pos.ne', hp_pos.ne']

end Papers.arxiv_2011_11500

end
