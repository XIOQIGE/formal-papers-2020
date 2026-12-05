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

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import PaperLib.InformationTheory.KullbackLeibler.GeneralizedFano
import PaperLib.Probability.GaussianTail.NormalComparison
import PaperLib.Probability.GaussianTail.NormalTailBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2011_11500.AsymptoticLemmas
import Papers.arxiv_2011_11500.GaussianLemmas
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Planted $k$-Densest Sub-Hypergraph: Impossibility Lower Bounds

This module formalizes the statistical impossibility lower bounds and dependent Gaussian score
structure of Luca Corinzia, Paolo Penna, Wojciech Szpankowski, and Joachim M. Buhmann,
*Statistical and computational thresholds for the planted $k$-densest sub-hypergraph problem*
(`arXiv:2011.11500v1`):

1. **Joint Gaussian law, covariance, and vanishing correlation** (Lemma 4):
   proves that the centered sub-hypergraph score vector of any finite family of candidate
   solutions under `obsLaw d β x` has a multivariate Gaussian law with overlap-binomial
   covariance matrix `overlapChooseMatrix d sol`, computes the exact score variance, covariance,
   and correlation, and derives vanishing correlation for both $d \to \infty$ (with
   $r \le \lambda k$, $\lambda < 1$) and $r / k \to 0$ (with $1 \le d \le k$).
2. **Concentration bounds on coverages and planted scores** (Lemma 5,
   Lemma 6): proves the Gaussian maximum lower-tail vanishing theorem
   over coverages unconditionally via `ProbabilityTheory.harper_normal_comparison`, refutes the
   $\Delta = \Omega(\binom{k}{d} / \log p)$ threshold of Lemma 6 via
   a concrete counterexample at $d_p = 1$, $k_p = \lfloor \sqrt{p} \rfloor$, $\beta_p = 0$,
   $\Delta_p = \binom{k_p}{d_p} / \log p$, and establishes the repaired upper-tail concentration
   under $\Delta_p \in \omega(\binom{k_p}{d_p} / \log p)$.
3. **Impossibility theorems and non-vacuity** (Lemma 7, Theorem 2,
   Theorem 3): proves vanishing exact recovery probability from a positive
   coverage rate unconditionally via `ProbabilityTheory.harper_normal_comparison`, derives
   `Tendsto exactRecoveryProb 0` for $\gamma < \sqrt{1 - \alpha_k}$ (and $\gamma <
   \gamma_{\mathrm{LB},\mathrm{G}}$) when $d \to \infty$, proves the unconditional Fano upper
   bound $\limsup P_r \le 2\gamma^2 / (1 - \alpha_k) < 1$ for any estimator and any $d$ when
   $\gamma < \gamma_{\mathrm{LB},\mathrm{F}}$, and constructs a concrete non-vacuity witness.

All results are formalized unconditionally under standard Lean axioms; in particular,
Lemma 5, Lemma 7, and Theorem 2 are proved
unconditionally via `ProbabilityTheory.harper_normal_comparison`.

## Formalization notes

* In `appendix/postponed_proofs_reloaded.tex` (Lemma 5, lines 109--117) of `arXiv:2011.11500v1`,
  divergence of the coverage cardinality $|\mathcal{C}(r_p)| \to \infty$ is left implicit until
  line 212 of the proof; `tendsto_prob_max_coverage_le_zero` makes
  `(hC_card : Tendsto (fun p ↦ (C p).card) atTop atTop)` explicit (otherwise a constant-size
  2-block partition coverage $\mathcal{C}(1)$ of $\mathcal{C}_{2m, m}$ with $d \ge 2$ and
  $\beta = 0$ has $\rho(1) = 0$ and lower-tail probability $\ge 1/4$).
* In `appendix/postponed_proofs_reloaded.tex` (Lemma 6, lines 121--128) of `arXiv:2011.11500v1`,
  the condition $\Delta = \Omega(\binom{k}{d} / \log p)$ does not force the planted upper-tail
  probability to vanish (`exists_planted_score_upper_tail_not_tendsto_zero`); the repaired
  condition $\Delta \in \omega(\binom{k}{d} / \log p)$ holds in
  `tendsto_prob_planted_score_gt_zero`.
* In `appendix/postponed_proofs_reloaded.tex` (lines 183--185), the proof of Lemma 4 writes
  $\beta^2 \binom{k}{d}$ in place of $\binom{k}{d}$ for the score variance; the stated correlation
  formula $\binom{r}{d} / \binom{k}{d}$ is unaffected (`correlation_subhypergraphScore`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology MatrixOrder Matrix Papers.arxiv_2011_11500

/-! ### 1. Joint Multivariate Gaussian Law, Covariance, and Vanishing Correlation -/

/-- Exact multivariate Gaussian law of the unfolded observation vector `Y : ObsVec p d` embedded
into `EuclideanSpace ℝ (Hyperedge p d)` under `obsLaw d β x` (Eq. (25)). -/
theorem hasLaw_toLp_obsLaw {p k : ℕ} (d : ℕ) (β : ℝ) (x : Solution p k) :
    HasLaw (WithLp.toLp 2 : ObsVec p d → EuclideanSpace ℝ (Hyperedge p d))
      (multivariateGaussian
        (WithLp.toLp 2 fun e : Hyperedge p d ↦ if e ∈ solutionEdges d x then β else 0) 1)
      (obsLaw d β x) where
  aemeasurable :=
    (EuclideanSpace.equiv (Hyperedge p d) ℝ).symm.continuous.measurable.aemeasurable
  map_eq := by
    rw [obsLaw_def, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]

/-- Covariance matrix $S_{ij} = \binom{\langle \mathbf{x}_i, \mathbf{x}_j \rangle}{d}$ of the
sub-hypergraph scores for a family of candidate solutions `sol : ι → Solution p k`. -/
def overlapChooseMatrix {p k : ℕ} (d : ℕ) {ι : Type*} (sol : ι → Solution p k) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (Nat.choose (solutionOverlap (sol i) (sol j)) d : ℝ)

theorem overlapChooseMatrix_def {p k : ℕ} (d : ℕ) {ι : Type*} (sol : ι → Solution p k) :
    overlapChooseMatrix d sol =
      Matrix.of fun i j ↦ (Nat.choose (solutionOverlap (sol i) (sol j)) d : ℝ) := by
  rfl

@[simp, grind =]
theorem overlapChooseMatrix_apply {p k : ℕ} (d : ℕ) {ι : Type*} (sol : ι → Solution p k)
    (i j : ι) :
    overlapChooseMatrix d sol i j = (Nat.choose (solutionOverlap (sol i) (sol j)) d : ℝ) := by
  rfl

private def incMat {p k : ℕ} (d : ℕ) {ι : Type*} (sol : ι → Solution p k) :
    Matrix ι (Hyperedge p d) ℝ :=
  Matrix.of fun i e ↦ if e ∈ solutionEdges d (sol i) then 1 else 0

private lemma incMat_mul_one_mul_transpose {p k : ℕ} (d : ℕ) {ι : Type*}
    (sol : ι → Solution p k) :
    incMat d sol * (1 : Matrix (Hyperedge p d) (Hyperedge p d) ℝ) * (incMat d sol)ᵀ =
      overlapChooseMatrix d sol := by
  ext i j
  rw [Matrix.mul_one, Matrix.mul_apply, overlapChooseMatrix_apply]
  simp_rw [Matrix.transpose_apply]
  have hterm : ∀ e : Hyperedge p d,
      incMat d sol i e * incMat d sol j e =
        if e ∈ solutionEdges d (sol i) ∩ solutionEdges d (sol j) then (1 : ℝ) else 0 := by
    intro e
    simp only [incMat, Matrix.of_apply, Finset.mem_inter]
    by_cases hi : e ∈ solutionEdges d (sol i) <;>
      by_cases hj : e ∈ solutionEdges d (sol j) <;> simp [hi, hj]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, card_inter_solutionEdges, nsmul_eq_mul, mul_one]

/-- The overlap-binomial covariance matrix `overlapChooseMatrix d sol` is positive semidefinite
for every family `sol : ι → Solution p k`. -/
theorem posSemidef_overlapChooseMatrix {p k : ℕ} (d : ℕ) {ι : Type*}
    (sol : ι → Solution p k) :
    (overlapChooseMatrix d sol).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, overlapChooseMatrix_apply, star_trivial,
      solutionOverlap_comm]
  · have hentry : ∀ i j : ι, overlapChooseMatrix d sol i j =
        ∑ e : Hyperedge p d, incMat d sol i e * incMat d sol j e := by
      intro i j
      have h := congrFun (congrFun (incMat_mul_one_mul_transpose d sol) i) j
      rw [Matrix.mul_one, Matrix.mul_apply] at h
      simpa [Matrix.transpose_apply] using h.symm
    calc
      0 ≤ ∑ e : Hyperedge p d, (v.sum fun i xi ↦ xi * incMat d sol i e) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      _ = v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * overlapChooseMatrix d sol i j * xj := by
        simp_rw [sq, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, hentry, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [star_trivial]
        ring

/-- Joint centered multivariate Gaussian law of the sub-hypergraph scores for any finite family
`sol : ι → Solution p k` under `obsLaw d β x`:
`WithLp.toLp 2 (fun i ↦ S(sol i) - β * choose ⟨x, sol i⟩ d) ~ N(0, overlapChooseMatrix d sol)`. -/
theorem hasLaw_centered_subhypergraphScore_family {p k : ℕ} (d : ℕ) (β : ℝ) (x : Solution p k)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (sol : ι → Solution p k) :
    HasLaw
      (fun Y : ObsVec p d ↦
        WithLp.toLp 2 fun i ↦
          subhypergraphScore d Y (sol i) - β * (Nat.choose (solutionOverlap x (sol i)) d : ℝ))
      (multivariateGaussian 0 (overlapChooseMatrix d sol)) (obsLaw d β x) := by
  let μ₀ : EuclideanSpace ℝ (Hyperedge p d) :=
    WithLp.toLp 2 fun e : Hyperedge p d ↦ if e ∈ solutionEdges d x then β else 0
  let mVec : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ β * (Nat.choose (solutionOverlap x (sol i)) d : ℝ)
  let L : Matrix ι (Hyperedge p d) ℝ := incMat d sol
  have hlin_mean : L.toEuclideanLin μ₀ = mVec := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, L, incMat, Matrix.of_apply, μ₀,
      mVec, WithLp.ofLp_toLp]
    have hterm : ∀ e : Hyperedge p d,
        (if e ∈ solutionEdges d (sol i) then (1 : ℝ) else 0) *
            (if e ∈ solutionEdges d x then β else 0) =
          if e ∈ solutionEdges d x ∩ solutionEdges d (sol i) then β else 0 := by
      intro e
      simp only [Finset.mem_inter]
      by_cases hi : e ∈ solutionEdges d (sol i) <;>
        by_cases hx : e ∈ solutionEdges d x <;> simp [hi, hx]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, card_inter_solutionEdges, nsmul_eq_mul, mul_comm]
  let g : EuclideanSpace ℝ (Hyperedge p d) → EuclideanSpace ℝ ι :=
    fun z ↦ L.toEuclideanLin z + (-mVec)
  have hg_meas : Measurable g := by
    change Measurable (fun z : EuclideanSpace ℝ (Hyperedge p d) ↦
      L.toEuclideanLin.toContinuousLinearMap z + (-mVec))
    fun_prop
  have hfun_eq : (fun Y : ObsVec p d ↦
      WithLp.toLp 2 fun i ↦
        subhypergraphScore d Y (sol i) - β * (Nat.choose (solutionOverlap x (sol i)) d : ℝ)) =
      g ∘ (WithLp.toLp 2) := by
    ext Y i
    simp only [Function.comp_apply, g, PiLp.add_apply, PiLp.neg_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, L, incMat, Matrix.of_apply, mVec, subhypergraphScore_def]
    have hterm : ∀ e : Hyperedge p d,
        (if e ∈ solutionEdges d (sol i) then (1 : ℝ) else 0) * Y e =
          if e ∈ solutionEdges d (sol i) then Y e else 0 := by
      intro e
      by_cases hi : e ∈ solutionEdges d (sol i) <;> simp [hi]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  have htoLp_meas : Measurable (WithLp.toLp 2 : ObsVec p d → EuclideanSpace ℝ (Hyperedge p d)) :=
    (EuclideanSpace.equiv (Hyperedge p d) ℝ).symm.continuous.measurable
  have hbase := hasLaw_toLp_obsLaw (p := p) (k := k) d β x
  rw [hfun_eq]
  refine ⟨(hg_meas.comp htoLp_meas).aemeasurable, ?_⟩
  rw [← Measure.map_map hg_meas htoLp_meas, hbase.map_eq]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian μ₀
    (Matrix.PosSemidef.one (n := Hyperedge p d) (R := ℝ)) L (-mVec)
  rw [hlin_mean, add_neg_cancel, incMat_mul_one_mul_transpose] at haff
  exact haff

/-- Variance of `subhypergraphScore d Y x'` under `obsLaw d β x`: $\mathrm{Var}(S(\mathbf{x}'))
= \binom{k}{d}$ (Lemma 4). -/
theorem variance_subhypergraphScore {p k : ℕ} (d : ℕ) (β : ℝ) (x x' : Solution p k) :
    Var[fun Y : ObsVec p d ↦ subhypergraphScore d Y x'; obsLaw d β x] = (Nat.choose k d : ℝ) := by
  have h := (hasLaw_subhypergraphScore d β x x').variance_eq
  rw [variance_id_gaussianReal] at h
  simpa using h

/-- Covariance of two sub-hypergraph scores under `obsLaw d β x`:
$\mathrm{Cov}(S(\mathbf{x}'), S(\mathbf{x}'')) =
\binom{\langle \mathbf{x}', \mathbf{x}'' \rangle}{d}$ (Lemma 4). -/
theorem covariance_subhypergraphScore {p k : ℕ} (d : ℕ) (β : ℝ) (x x' x'' : Solution p k) :
    cov[fun Y : ObsVec p d ↦ subhypergraphScore d Y x',
        fun Y : ObsVec p d ↦ subhypergraphScore d Y x''; obsLaw d β x] =
      (Nat.choose (solutionOverlap x' x'') d : ℝ) := by
  let sol : Fin 2 → Solution p k := ![x', x'']
  let m₀ : ℝ := β * (Nat.choose (solutionOverlap x x') d : ℝ)
  let m₁ : ℝ := β * (Nat.choose (solutionOverlap x x'') d : ℝ)
  have hfam := hasLaw_centered_subhypergraphScore_family d β x sol
  have hcov := hfam.covariance_fun_comp
    (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (by fun_prop) (by fun_prop)
  rw [covariance_eval_multivariateGaussian (posSemidef_overlapChooseMatrix d sol) 0 1,
    overlapChooseMatrix_apply] at hcov
  have hi' : Integrable (fun Y : ObsVec p d ↦ subhypergraphScore d Y x') (obsLaw d β x) :=
    (hasLaw_subhypergraphScore d β x x').integrable
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hi'' : Integrable (fun Y : ObsVec p d ↦ subhypergraphScore d Y x'') (obsLaw d β x) :=
    (hasLaw_subhypergraphScore d β x x'').integrable
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  change cov[fun Y : ObsVec p d ↦ subhypergraphScore d Y x' - m₀,
      fun Y : ObsVec p d ↦ subhypergraphScore d Y x'' - m₁; obsLaw d β x] =
    (Nat.choose (solutionOverlap x' x'') d : ℝ) at hcov
  rw [← hcov, covariance_sub_const_left hi' m₀, covariance_sub_const_right hi'' m₁]

/-- Pearson correlation between two sub-hypergraph scores under `obsLaw d β x` when `d ≤ k`:
$\rho_{S(\mathbf{x}'), S(\mathbf{x}'')} = \binom{\langle \mathbf{x}', \mathbf{x}'' \rangle}{d} /
\binom{k}{d}$ (Lemma 4). -/
theorem correlation_subhypergraphScore {p k d : ℕ} (hdk : d ≤ k) (β : ℝ)
    (x x' x'' : Solution p k) :
    cov[fun Y : ObsVec p d ↦ subhypergraphScore d Y x',
        fun Y : ObsVec p d ↦ subhypergraphScore d Y x''; obsLaw d β x] /
      Real.sqrt (Var[fun Y : ObsVec p d ↦ subhypergraphScore d Y x'; obsLaw d β x] *
        Var[fun Y : ObsVec p d ↦ subhypergraphScore d Y x''; obsLaw d β x]) =
      (Nat.choose (solutionOverlap x' x'') d : ℝ) / (Nat.choose k d : ℝ) := by
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  rw [covariance_subhypergraphScore, variance_subhypergraphScore, variance_subhypergraphScore,
    ← sq, Real.sqrt_sq hchoose_pos.le]

/-- Exact falling-factorial ratio bound: $\binom{r}{d} / \binom{k}{d} \le (r / k)^d$ for all
`r ≤ k` and `d ≤ k`. -/
theorem choose_div_choose_le_pow_div {r k d : ℕ} (hrk : r ≤ k) (hdk : d ≤ k) :
    (Nat.choose r d : ℝ) / (Nat.choose k d : ℝ) ≤ ((r : ℝ) / (k : ℝ)) ^ d := by
  rcases lt_or_ge r d with hrd | hdr
  · rw [Nat.choose_eq_zero_of_lt hrd, Nat.cast_zero, zero_div]
    positivity
  · rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
    · simp
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le hd_pos hdk
      have h_desc : ∀ n : ℕ, d ≤ n →
          (Nat.choose n d : ℝ) * (Nat.factorial d : ℝ) =
            ∏ i ∈ Finset.range d, ((n : ℝ) - i) := by
        intro n hn
        have h1 : Nat.choose n d * Nat.factorial d = Nat.descFactorial n d :=
          (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n d).symm
        have h2 : (Nat.descFactorial n d : ℝ) = ∏ i ∈ Finset.range d, ((n : ℝ) - i) := by
          rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hn
          rw [Nat.cast_sub hin]
        have h1' :
            (Nat.choose n d : ℝ) * (Nat.factorial d : ℝ) = (Nat.descFactorial n d : ℝ) := by
          exact_mod_cast h1
        exact h1'.trans h2
      have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hdiv_eq : (Nat.choose r d : ℝ) / (Nat.choose k d : ℝ) =
          ∏ i ∈ Finset.range d, (((r : ℝ) - i) / ((k : ℝ) - i)) := by
        rw [← mul_div_mul_right _ _ hfac_ne, h_desc r hdr, h_desc k hdk, Finset.prod_div_distrib]
      rw [hdiv_eq, show ((r : ℝ) / (k : ℝ)) ^ d = ∏ _i ∈ Finset.range d, ((r : ℝ) / (k : ℝ)) by
        rw [Finset.prod_const, Finset.card_range]]
      refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hid : i < d := Finset.mem_range.mp hi
        have hir : (i : ℝ) ≤ r := by exact_mod_cast hid.le.trans hdr
        have hik : (i : ℝ) < k := by exact_mod_cast lt_of_lt_of_le hid hdk
        exact div_nonneg (sub_nonneg.mpr hir) (sub_pos.mpr hik).le
      · have hid : i < d := Finset.mem_range.mp hi
        have hik : (i : ℝ) < k := by exact_mod_cast lt_of_lt_of_le hid hdk
        have hki_pos : 0 < (k : ℝ) - i := sub_pos.mpr hik
        have hrk_real : (r : ℝ) ≤ k := by exact_mod_cast hrk
        rw [div_le_div_iff₀ hki_pos hk_pos]
        nlinarith

/-- Vanishing correlation in the growing-order regime (Lemma 4, Case 1):
when $d_p \to \infty$, $d_p \le k_p$, and $r_p \le \lambda k_p$ with $\lambda \in [0, 1)$,
$\binom{r_p}{d_p} / \binom{k_p}{d_p} \to 0$. This covers both $d_p \in o(\sqrt{k_p})$ with
$\lambda < 1$ and general $d_p \to \infty$. -/
theorem tendsto_overlapChoose_div_zero_of_tendsto_atTop {r k d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hdk : ∀ᶠ p in atTop, d p ≤ k p)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hr_le : ∀ᶠ p in atTop, (r p : ℝ) ≤ lam * (k p : ℝ)) :
    Tendsto (fun p ↦ (Nat.choose (r p) (d p) : ℝ) / (Nat.choose (k p) (d p) : ℝ))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun p ↦ lam ^ d p) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀ hlam₁).comp hd
  refine squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall fun p ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hd.eventually_ge_atTop 1, hdk, hr_le] with p hd1 hdk_p hrk_p
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast lt_of_lt_of_le hd1 hdk_p
    have hr_le_k_real : (r p : ℝ) ≤ k p := by nlinarith
    have hr_le_k : r p ≤ k p := by exact_mod_cast hr_le_k_real
    have hdiv_le : (r p : ℝ) / (k p : ℝ) ≤ lam := (div_le_iff₀ hk_pos).mpr hrk_p
    have hpow_le : ((r p : ℝ) / (k p : ℝ)) ^ d p ≤ lam ^ d p :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hk_pos.le) hdiv_le (d p)
    exact (choose_div_choose_le_pow_div hr_le_k hdk_p).trans hpow_le

/-- Vanishing correlation in the sublinear-overlap regime (Lemma 4, Case 2):
when $1 \le d_p \le k_p$ and $r_p / k_p \to 0$, $\binom{r_p}{d_p} / \binom{k_p}{d_p} \to 0$. -/
theorem tendsto_overlapChoose_div_zero_of_div_zero {r k d : ℕ → ℕ}
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p)
    (hrk : Tendsto (fun p ↦ (r p : ℝ) / (k p : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun p ↦ (Nat.choose (r p) (d p) : ℝ) / (Nat.choose (k p) (d p) : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hrk
  · exact Eventually.of_forall fun p ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hdom, hrk.eventually (gt_mem_nhds one_pos)] with p ⟨hd1, hdk⟩ hlt1
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast lt_of_lt_of_le hd1 hdk
    have hr_lt_k_real : (r p : ℝ) < k p := (div_lt_one hk_pos).mp hlt1
    have hrk_nat : r p ≤ k p := by exact_mod_cast hr_lt_k_real.le
    have hpow_le : ((r p : ℝ) / (k p : ℝ)) ^ d p ≤ (r p : ℝ) / (k p : ℝ) :=
      pow_le_of_le_one (div_nonneg (Nat.cast_nonneg _) hk_pos.le) hlt1.le (by omega)
    exact (choose_div_choose_le_pow_div hrk_nat hdk).trans hpow_le

/-! ### 2. Lower Bound Concentration Lemmas -/

private noncomputable def harperBound (δ ε : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(1 / 12 : ℝ) * (n : ℝ) ^ (δ / 20) / Real.sqrt (Real.log n)) +
    (n : ℝ) ^ (-(δ ^ 2 / (50 * ε)))

private lemma tendsto_harperBound_atTop_zero {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun p ↦ harperBound δ ε (N p)) atTop (𝓝 0) := by
  have hN_real : Tendsto (fun p ↦ (N p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hterm1 :
      Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 12 : ℝ) * x ^ (δ / 20) / Real.sqrt (Real.log x)))
        atTop (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ ↦ Real.log x ^ (1 / 2 : ℝ) / x ^ (δ / 20)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (1 / 2 : ℝ)
        (by positivity : 0 < δ / 20)).tendsto_div_nhds_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ (1 / 2 : ℝ) / x ^ (δ / 20) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    have hinv :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos).inv_tendsto_nhdsGT_zero
    have hscaled :
        Tendsto (fun x : ℝ ↦ (1 / 12 : ℝ) * x ^ (δ / 20) / Real.sqrt (Real.log x))
          atTop atTop := by
      refine (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 12)).congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      simp only [Pi.inv_apply, inv_div, ← Real.sqrt_eq_rpow]
      ring
    exact Real.tendsto_exp_atBot.comp <|
      (tendsto_neg_atTop_atBot.comp hscaled).congr fun x ↦ by simp only [Function.comp_apply]; ring
  have hterm2 : Tendsto (fun x : ℝ ↦ x ^ (-(δ ^ 2 / (50 * ε)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity : 0 < δ ^ 2 / (50 * ε))
  have hsum : Tendsto (fun p ↦ harperBound δ ε (N p)) atTop (𝓝 (0 + 0)) :=
    (hterm1.comp hN_real).add (hterm2.comp hN_real)
  rwa [add_zero] at hsum

private lemma harper_delta_pos {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < min (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2)) :=
  lt_min (by norm_num) (by nlinarith)

private lemma mul_sqrt_two_log_le_harper {σ η : ℝ} (hσ : 0 ≤ σ) (hη₁ : η ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 - η) * σ * Real.sqrt (2 * Real.log n) ≤
      σ * Real.sqrt ((2 - min (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2))) * Real.log n) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hδ : 2 * (1 - η) ^ 2 ≤ 2 - min (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2)) := by
    linarith [min_le_right (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2))]
  have hrad :
      (1 - η) ^ 2 * (2 * Real.log n) ≤
        (2 - min (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2))) * Real.log n := by
    rw [show (1 - η) ^ 2 * (2 * Real.log n) = (2 * (1 - η) ^ 2) * Real.log n by ring]
    exact mul_le_mul_of_nonneg_right hδ hlog
  have hsq : (1 - η) * Real.sqrt (2 * Real.log n) ≤
      Real.sqrt ((2 - min (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2))) * Real.log n) := by
    calc
      (1 - η) * Real.sqrt (2 * Real.log n)
          = Real.sqrt ((1 - η) ^ 2) * Real.sqrt (2 * Real.log n) := by
            rw [Real.sqrt_sq (by linarith : 0 ≤ 1 - η)]
      _ = Real.sqrt ((1 - η) ^ 2 * (2 * Real.log n)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt ((2 - min (1 / 100 : ℝ) (2 * (1 - (1 - η) ^ 2))) * Real.log n) :=
          Real.sqrt_le_sqrt hrad
  rw [show (1 - η) * σ * Real.sqrt (2 * Real.log n) = σ * ((1 - η) * Real.sqrt (2 * Real.log n))
    by ring]
  exact mul_le_mul_of_nonneg_left hsq hσ

private lemma overlapChoose_div_le_of_coverage {p k d r : ℕ} {C : Finset (Solution p k)}
    (hcov : IsCoverageWithOverlap r C) (hdk : d ≤ k) {ε_h : ℝ}
    (hcorr : (Nat.choose r d : ℝ) / (Nat.choose k d : ℝ) ≤ ε_h)
    {N : ℕ} {sol : Fin N → Solution p k} (hinj : Function.Injective sol)
    (hmem : ∀ i : Fin N, sol i ∈ C) {i j : Fin N} (hij : i ≠ j) :
    (Nat.choose (solutionOverlap (sol i) (sol j)) d : ℝ) / (Nat.choose k d : ℝ) ≤ ε_h := by
  have hov_lt : solutionOverlap (sol i) (sol j) < r :=
    ((isCoverageWithOverlap_def _ _).mp hcov).1 (sol i) (hmem i) (sol j) (hmem j)
      (fun h ↦ hij (hinj h))
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  have hchoose_le : (Nat.choose (solutionOverlap (sol i) (sol j)) d : ℝ) ≤ Nat.choose r d :=
    Nat.cast_le.mpr (Nat.choose_le_choose d hov_lt.le)
  exact (div_le_div_of_nonneg_right hchoose_le hchoose_pos.le).trans hcorr

private lemma prob_max_centered_subhypergraphScore_le_harper {p k d N : ℕ} (hn : 2 ≤ N)
    (hdk : d ≤ k) (β : ℝ) (x : Solution p k) (sol : Fin N → Solution p k) {δ_h ε_h : ℝ}
    (hε_h : 0 < ε_h) (hεδ : 100 * ε_h ≤ δ_h) (hδ_h : δ_h ≤ 1 / 100)
    (hoff : ∀ i j : Fin N, i ≠ j →
      (Nat.choose (solutionOverlap (sol i) (sol j)) d : ℝ) / (Nat.choose k d : ℝ) ≤ ε_h)
    {t : ℝ} (ht : t ≤ Real.sqrt (Nat.choose k d : ℝ) * Real.sqrt ((2 - δ_h) * Real.log N)) :
    (obsLaw d β x).real {Y | ∀ i : Fin N, subhypergraphScore d Y (sol i) -
        β * (Nat.choose (solutionOverlap x (sol i)) d : ℝ) ≤ t} ≤
      harperBound δ_h ε_h N := by
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  let σ : ℝ := Real.sqrt (Nat.choose k d : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hchoose_pos
  have hσ_sq : σ ^ 2 = (Nat.choose k d : ℝ) := Real.sq_sqrt hchoose_pos.le
  let X_c : ObsVec p d → EuclideanSpace ℝ (Fin N) := fun Y ↦ WithLp.toLp 2 fun i ↦
    subhypergraphScore d Y (sol i) - β * (Nat.choose (solutionOverlap x (sol i)) d : ℝ)
  have hX_c := hasLaw_centered_subhypergraphScore_family d β x sol
  let L : Matrix (Fin N) (Fin N) ℝ := σ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)
  let Z : ObsVec p d → EuclideanSpace ℝ (Fin N) := fun Y ↦ L.toEuclideanLin (X_c Y)
  let S_norm : Matrix (Fin N) (Fin N) ℝ := (σ ^ 2)⁻¹ • overlapChooseMatrix d sol
  have hS_norm_psd : S_norm.PosSemidef :=
    (posSemidef_overlapChooseMatrix d sol).smul (inv_nonneg.mpr (sq_nonneg σ))
  have hdiag_norm : ∀ i : Fin N, S_norm i i = 1 := fun i ↦ by
    simp [S_norm, hσ_sq, hchoose_pos.ne']
  have hoff_norm : ∀ i j : Fin N, i ≠ j → S_norm i j ≤ ε_h := fun i j hij ↦ by
    simpa [S_norm, hσ_sq, div_eq_inv_mul] using hoff i j hij
  have hZ_law : HasLaw Z (multivariateGaussian 0 S_norm) (obsLaw d β x) := by
    let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun z ↦ L.toEuclideanLin z + 0
    have hg_meas : Measurable g := by
      change Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦
        L.toEuclideanLin.toContinuousLinearMap z + 0)
      fun_prop
    rw [show Z = g ∘ X_c from by ext Y i; simp [Z, g]]
    refine ⟨hg_meas.aemeasurable.comp_aemeasurable hX_c.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hX_c.aemeasurable, hX_c.map_eq]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian 0
      (posSemidef_overlapChooseMatrix d sol) L 0
    have hcov_eq : L * overlapChooseMatrix d sol * L.transpose = S_norm := by
      ext i j; simp [L, S_norm, sq, mul_assoc]
    simpa [g, hcov_eq] using haff
  have hsub : {Y : ObsVec p d | ∀ i : Fin N, subhypergraphScore d Y (sol i) -
        β * (Nat.choose (solutionOverlap x (sol i)) d : ℝ) ≤ t} ⊆
      {Y : ObsVec p d | ∀ i : Fin N, Z Y i ≤ Real.sqrt ((2 - δ_h) * Real.log N)} := by
    intro Y hY i
    have hZ_apply : Z Y i = σ⁻¹ * (X_c Y i) := by simp [Z, L]
    rw [hZ_apply]
    calc σ⁻¹ * (X_c Y i) ≤ σ⁻¹ * t := mul_le_mul_of_nonneg_left (hY i) (inv_nonneg.mpr hσ_pos.le)
      _ ≤ σ⁻¹ * (σ * Real.sqrt ((2 - δ_h) * Real.log N)) :=
          mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hσ_pos.le)
      _ = Real.sqrt ((2 - δ_h) * Real.log N) := by
          rw [← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul]
  exact (measureReal_mono hsub).trans
    (harper_normal_comparison hn hε_h hεδ hδ_h hS_norm_psd hdiag_norm hoff_norm hZ_law)

/-- Lower-tail vanishing of the maximum score over a diverging coverage `\mathcal{C}(r_p)`
with vanishing correlation (Lemma 5). -/
theorem tendsto_prob_max_coverage_le_zero
    {k d r : ℕ → ℕ} {β : ℕ → ℝ} (x : ∀ p, Solution p (k p))
    (C : ∀ p, Finset (Solution p (k p)))
    (hC_cov : ∀ᶠ p in atTop, IsCoverageWithOverlap (r p) (C p))
    (hC_card : Tendsto (fun p ↦ (C p).card) atTop atTop)
    (hdk : ∀ᶠ p in atTop, d p ≤ k p) (hβ : ∀ᶠ p in atTop, 0 ≤ β p)
    (hcorr : Tendsto (fun p ↦ (Nat.choose (r p) (d p) : ℝ) / (Nat.choose (k p) (d p) : ℝ))
      atTop (𝓝 0))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun p ↦ (obsLaw (d p) (β p) (x p)).real
        {Y | ∀ xHat ∈ C p, subhypergraphScore (d p) Y xHat ≤
          (1 - ε) * Real.sqrt (Nat.choose (k p) (d p)) * Real.sqrt (2 * Real.log (C p).card)})
      atTop (𝓝 0) := by
  classical
  let δ_h : ℝ := min (1 / 100) (2 * (1 - (1 - ε) ^ 2))
  have hδ_h_pos : 0 < δ_h := harper_delta_pos hε₀ hε₁
  have hδ_h_le : δ_h ≤ 1 / 100 := min_le_left _ _
  let ε_h : ℝ := δ_h / 100
  have hε_h_pos : 0 < ε_h := by positivity
  have hεδ : 100 * ε_h ≤ δ_h := by dsimp [ε_h]; linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_harperBound_atTop_zero hδ_h_pos hε_h_pos hC_card)
  filter_upwards [hC_cov, hC_card.eventually_ge_atTop 2, hdk, hβ,
    hcorr.eventually (gt_mem_nhds hε_h_pos)] with p hcov hC2 hdk_p hβ_p hcorr_p
  let sol : Fin (C p).card → Solution p (k p) := fun i ↦ ((C p).equivFin.symm i).1
  have hsol_inj : Function.Injective sol := fun i j hij ↦
    (C p).equivFin.symm.injective (Subtype.ext hij)
  have hoff : ∀ i j : Fin (C p).card, i ≠ j →
      (Nat.choose (solutionOverlap (sol i) (sol j)) (d p) : ℝ) /
        (Nat.choose (k p) (d p) : ℝ) ≤ ε_h := fun i j hij ↦
    overlapChoose_div_le_of_coverage hcov hdk_p hcorr_p.le hsol_inj
      (fun m ↦ ((C p).equivFin.symm m).2) hij
  set thr : ℝ :=
    (1 - ε) * Real.sqrt (Nat.choose (k p) (d p)) * Real.sqrt (2 * Real.log (C p).card)
  have hthr_le : thr ≤
      Real.sqrt (Nat.choose (k p) (d p) : ℝ) * Real.sqrt ((2 - δ_h) * Real.log (C p).card) :=
    mul_sqrt_two_log_le_harper (Real.sqrt_nonneg _) hε₁.le (by omega : 1 ≤ (C p).card)
  have hsub : {Y : ObsVec p (d p) | ∀ xHat ∈ C p, subhypergraphScore (d p) Y xHat ≤ thr} ⊆
      {Y : ObsVec p (d p) | ∀ i : Fin (C p).card, subhypergraphScore (d p) Y (sol i) -
        β p * (Nat.choose (solutionOverlap (x p) (sol i)) (d p) : ℝ) ≤ thr} := by
    intro Y hY i
    have hm_nonneg : 0 ≤ β p * (Nat.choose (solutionOverlap (x p) (sol i)) (d p) : ℝ) :=
      mul_nonneg hβ_p (Nat.cast_nonneg _)
    linarith [hY (sol i) ((C p).equivFin.symm i).2]
  exact (measureReal_mono hsub).trans
    (prob_max_centered_subhypergraphScore_le_harper hC2 hdk_p (β p) (x p) sol hε_h_pos hεδ hδ_h_le
      hoff hthr_le)

private lemma prob_planted_score_gt_eq_gaussianQ {p k d : ℕ} (hp : 2 ≤ p) (hdk : d ≤ k)
    (β : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (x : Solution p k) :
    (obsLaw d β x).real
        {Y | (Nat.choose k d : ℝ) * β + Real.sqrt (2 * Δ * Real.log p) <
          subhypergraphScore d Y x} =
      gaussianQ (Real.sqrt (2 * Δ * Real.log p / (Nat.choose k d : ℝ))) := by
  have hlaw := hasLaw_subhypergraphScore d β x x
  rw [solutionOverlap_self, mul_comm β _] at hlaw
  rw [hlaw.measureReal_eq (p := fun r : ℝ ↦
      (Nat.choose k d : ℝ) * β + Real.sqrt (2 * Δ * Real.log p) < r) measurableSet_Ioi]
  have hv : (0 : ℝ≥0) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have heq : {r : ℝ | (Nat.choose k d : ℝ) * β + Real.sqrt (2 * Δ * Real.log p) < r} =
      Set.Ioi ((Nat.choose k d : ℝ) * β + Real.sqrt (2 * Δ * Real.log p)) := rfl
  rw [heq, gaussianReal_real_Ioi_eq_gaussianQ _ hv _, ← Real.sqrt_div (by positivity)]
  simp

/-- Counterexample refuting Lemma 6 (`postponed_proofs_reloaded.tex`,
lines 121--128) under the literal $\Delta = \Omega(\binom{k}{d} / \log p)$ hypothesis:
at $d_p = 1$, $k_p = \lfloor \sqrt{p} \rfloor$, $\beta_p = 0$, and $\Delta_p = \binom{k_p}{d_p} /
\log p$, the planted upper-tail probability equals $Q(\sqrt{2}) > 0$ for all $p \ge 4$ and
therefore does not converge to $0$. -/
theorem exists_planted_score_upper_tail_not_tendsto_zero :
    ∃ (k d : ℕ → ℕ) (β Δ : ℕ → ℝ) (x : ∀ p, Solution p (k p)),
      (∀ p, d p ≤ k p → k p ≤ p) ∧
      (∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p) ∧
      (∀ᶠ p in atTop, 0 ≤ β p ∧ 0 < Δ p ∧
        (Nat.choose (k p) (d p) : ℝ) / Real.log p ≤ Δ p) ∧
      (∀ᶠ p in atTop,
        (obsLaw (d p) (β p) (x p)).real
          {Y | (Nat.choose (k p) (d p) : ℝ) * β p + Real.sqrt (2 * Δ p * Real.log p) <
            subhypergraphScore (d p) Y (x p)} = gaussianQ (Real.sqrt 2)) ∧
      ¬ Tendsto (fun p ↦
          (obsLaw (d p) (β p) (x p)).real
            {Y | (Nat.choose (k p) (d p) : ℝ) * β p + Real.sqrt (2 * Δ p * Real.log p) <
              subhypergraphScore (d p) Y (x p)})
        atTop (𝓝 0) := by
  let k : ℕ → ℕ := fun p ↦ Nat.sqrt p
  let d : ℕ → ℕ := fun _ ↦ 1
  let β : ℕ → ℝ := fun _ ↦ 0
  let Δ : ℕ → ℝ := fun p ↦ (Nat.choose (k p) (d p) : ℝ) / Real.log p
  have hk_le_p : ∀ p, k p ≤ p := fun p ↦ Nat.sqrt_le_self p
  let x : ∀ p, Solution p (k p) := fun p ↦ (nonempty_solution_of_le (hk_le_p p)).some
  have hev_dom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p := by
    filter_upwards [eventually_ge_atTop 4] with p hp
    have hsq : 1 ≤ Nat.sqrt p := Nat.sqrt_pos.mpr (by omega)
    exact ⟨le_rfl, hsq, hk_le_p p⟩
  have hev_Δ : ∀ᶠ p in atTop, 0 ≤ β p ∧ 0 < Δ p ∧
      (Nat.choose (k p) (d p) : ℝ) / Real.log p ≤ Δ p := by
    filter_upwards [eventually_ge_atTop 4] with p hp
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsq : 1 ≤ Nat.sqrt p := Nat.sqrt_pos.mpr (by omega)
    have hchoose_pos : (0 : ℝ) < Nat.choose (k p) (d p) := Nat.cast_pos.mpr (Nat.choose_pos hsq)
    exact ⟨le_rfl, div_pos hchoose_pos hlog_pos, le_rfl⟩
  have hev_eq : ∀ᶠ p in atTop,
      (obsLaw (d p) (β p) (x p)).real
        {Y | (Nat.choose (k p) (d p) : ℝ) * β p + Real.sqrt (2 * Δ p * Real.log p) <
          subhypergraphScore (d p) Y (x p)} = gaussianQ (Real.sqrt 2) := by
    filter_upwards [eventually_ge_atTop 4, hev_dom, hev_Δ] with p hp ⟨_, hdk, _⟩ ⟨_, hΔ_pos, _⟩
    rw [prob_planted_score_gt_eq_gaussianQ (by omega) hdk (β p) hΔ_pos.le (x p)]
    have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    have hchoose_ne : (Nat.choose (k p) (d p) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos hdk)).ne'
    have harg : 2 * Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ) = 2 := by
      dsimp only [Δ]
      field_simp [hlog_ne, hchoose_ne]
    rw [harg]
  refine ⟨k, d, β, Δ, x, fun p _ ↦ hk_le_p p, hev_dom, hev_Δ, hev_eq, fun hlim ↦ ?_⟩
  have hpos : 0 < gaussianQ (Real.sqrt 2) := gaussianQ_pos _
  have hev_lt := hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨p, hp_lt, hp_eq⟩ := (hev_lt.and hev_eq).exists
  linarith

/-- Repaired upper-tail concentration for the planted score (Lemma 6):
whenever $\Delta_p \in \omega(\binom{k_p}{d_p} / \log p)$ and $d_p \le k_p$,
$\mathbb{P}_{\mathbf{x}}(S(\mathbf{x}) > \binom{k_p}{d_p}\beta_p + \sqrt{2\Delta_p\log p}) \to 0$.
-/
theorem tendsto_prob_planted_score_gt_zero {k d : ℕ → ℕ} {β Δ : ℕ → ℝ}
    (x : ∀ p, Solution p (k p)) (hdk : ∀ᶠ p in atTop, d p ≤ k p)
    (hΔ_pos : ∀ᶠ p in atTop, 0 < Δ p)
    (hΔ_omega : Tendsto (fun p ↦ Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ))
      atTop atTop) :
    Tendsto (fun p ↦ (obsLaw (d p) (β p) (x p)).real
        {Y | (Nat.choose (k p) (d p) : ℝ) * β p + Real.sqrt (2 * Δ p * Real.log p) <
          subhypergraphScore (d p) Y (x p)})
      atTop (𝓝 0) := by
  have hq_lim : Tendsto (fun p ↦
      gaussianQ (Real.sqrt (2 * Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ))))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun p ↦
        Real.sqrt (2 * Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ))) atTop atTop := by
      have hmul : Tendsto (fun p ↦
          2 * (Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ))) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_two hΔ_omega
      exact (Real.tendsto_sqrt_atTop.comp hmul).congr fun p ↦ congrArg Real.sqrt (by ring)
    exact tendsto_gaussianQ_atTop.comp hsqrt
  refine hq_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hdk, hΔ_pos] with p hp hdk_p hΔ_p
  exact (prob_planted_score_gt_eq_gaussianQ hp hdk_p (β p) hΔ_p.le (x p)).symm

/-! ### 3. Main Lower Bound Theorems and Non-Vacuity Witness -/

private lemma measurableSet_est_eq {p k d : ℕ} {est : ObsVec p d → Solution p k}
    (hest : Measurable est) :
    MeasurableSet {ω : Solution p k × ObsVec p d | est ω.2 = ω.1} := by
  have heq : {ω : Solution p k × ObsVec p d | est ω.2 = ω.1} =
      ⋃ x : Solution p k, ({x} : Set (Solution p k)) ×ˢ (est ⁻¹' {x}) := by
    ext ⟨x, Y⟩
    simp [eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun x ↦
    (measurableSet_singleton x).prod (hest (measurableSet_singleton x))

/-- Coverage-rate impossibility lemma (Lemma 7): if $\mathcal{C}(r_p)$ is a coverage
with $\alpha_{C(r_p)} \ge c_{\mathrm{rate}} > 0$ and vanishing score correlation, then any MLE
achieves vanishing exact recovery probability whenever
$\gamma_p \le (1 - \varepsilon) \sqrt{\alpha_{C(r_p)} / k_p}$. -/
theorem tendsto_exactRecoveryProb_zero_of_coverage_rate
    {k d r : ℕ → ℕ} (C : ∀ p, Finset (Solution p (k p)))
    (hC_cov : ∀ᶠ p in atTop, IsCoverageWithOverlap (r p) (C p))
    {c_rate : ℝ} (hc_rate : 0 < c_rate)
    (hC_rate : ∀ᶠ p in atTop, c_rate ≤ logRatio p ((C p).card : ℝ))
    (hcorr : Tendsto (fun p ↦ (Nat.choose (r p) (d p) : ℝ) / (Nat.choose (k p) (d p) : ℝ))
      atTop (𝓝 0))
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {γ : ℕ → ℝ}
    (hγ : ∀ᶠ p in atTop,
      0 ≤ γ p ∧ γ p ≤ (1 - ε) * Real.sqrt (logRatio p ((C p).card : ℝ) / (k p : ℝ)))
    (est : ∀ p, ObsVec p (d p) → Solution p (k p))
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p)) :
    Tendsto (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) (γ p)) (est p))
      atTop (𝓝 0) := by
  have hlog_atTop : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC_card_atTop : Tendsto (fun p ↦ (C p).card) atTop atTop := by
    have hreal : Tendsto (fun p ↦ ((C p).card : ℝ)) atTop atTop := by
      have hexp : Tendsto (fun p : ℕ ↦ Real.exp (c_rate * Real.log p)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc_rate hlog_atTop)
      refine tendsto_atTop_mono' atTop ?_ hexp
      filter_upwards [eventually_ge_atTop 2, hC_rate] with p hp hrate
      have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
      have hC_pos : (0 : ℝ) < (C p).card := by
        by_contra hle
        have hC0 : (C p).card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (not_lt.mp hle))
        rw [hC0, Nat.cast_zero, logRatio_def, Real.log_zero, zero_div] at hrate
        linarith
      rw [logRatio_def, le_div_iff₀ hlog_pos] at hrate
      exact (Real.exp_le_exp.mpr hrate).trans_eq (Real.exp_log hC_pos)
    exact tendsto_natCast_atTop_iff.mp hreal
  let N (p : ℕ) : ℕ := (C p).card - 1
  have hN_atTop : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨P, hP⟩ := tendsto_atTop_atTop.mp hC_card_atTop (b + 1)
    refine ⟨P, fun p hp ↦ ?_⟩
    have h1 := hP p hp
    dsimp only [N]
    omega
  let δ_h : ℝ := min (1 / 100) (2 * (1 - (1 - ε / 2) ^ 2))
  have hδ_h_pos : 0 < δ_h := harper_delta_pos (by linarith) (by linarith)
  have hδ_h_le : δ_h ≤ 1 / 100 := min_le_left _ _
  let ε_h : ℝ := δ_h / 100
  have hε_h_pos : 0 < ε_h := by positivity
  have hεδ : 100 * ε_h ≤ δ_h := by dsimp [ε_h]; linarith
  let q_max (p : ℕ) : ℝ := harperBound δ_h ε_h (N p)
  have hq_max_lim : Tendsto q_max atTop (𝓝 0) :=
    tendsto_harperBound_atTop_zero hδ_h_pos hε_h_pos hN_atTop
  let Δ (p : ℕ) : ℝ := (ε ^ 2 / 16) * c_rate * (Nat.choose (k p) (d p) : ℝ)
  let q_tail (p : ℕ) : ℝ :=
    gaussianQ (Real.sqrt (2 * Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ)))
  have hq_tail_lim : Tendsto q_tail atTop (𝓝 0) := by
    have harg : Tendsto (fun p ↦ 2 * Δ p * Real.log p / (Nat.choose (k p) (d p) : ℝ))
        atTop atTop := by
      have hconst : Tendsto (fun p : ℕ ↦ (ε ^ 2 / 8 * c_rate) * Real.log p) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) hlog_atTop
      refine hconst.congr' ?_
      filter_upwards [hdom] with p ⟨_, hdk_p, _⟩
      have hchoose_ne : (Nat.choose (k p) (d p) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos hdk_p)).ne'
      dsimp only [Δ]
      field_simp [hchoose_ne]
      ring
    exact tendsto_gaussianQ_atTop.comp (Real.tendsto_sqrt_atTop.comp harg)
  let c_ratio : ℝ := ((1 - 3 * ε / 4) / (1 - ε / 2)) ^ 2
  have hc_ratio_lt : c_ratio < 1 := by
    have h1 : 0 < 1 - ε / 2 := by linarith
    have h2 : 1 - 3 * ε / 4 < 1 - ε / 2 := by linarith
    have h3 : (1 - 3 * ε / 4) / (1 - ε / 2) < 1 := (div_lt_one h1).mpr h2
    rcases le_or_gt 0 (1 - 3 * ε / 4) with hnn | hneg
    · have h0 : 0 ≤ (1 - 3 * ε / 4) / (1 - ε / 2) := div_nonneg hnn h1.le
      dsimp [c_ratio]
      nlinarith
    · have h0 : -1 < (1 - 3 * ε / 4) / (1 - ε / 2) := by
        rw [lt_div_iff₀ h1]
        linarith
      dsimp [c_ratio]
      nlinarith
  have hev_log_N : ∀ᶠ p in atTop,
      (1 - 3 * ε / 4) * Real.sqrt (Real.log ((C p).card : ℝ)) ≤
        (1 - ε / 2) * Real.sqrt (Real.log (N p)) := by
    have hlogM_atTop : Tendsto (fun p ↦ Real.log ((C p).card : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hC_card_atTop)
    filter_upwards [hC_card_atTop.eventually_ge_atTop 3,
      hlogM_atTop.eventually_ge_atTop (Real.log 2 / (1 - c_ratio))] with p hC3 hlogM
    have hC_pos : (0 : ℝ) < (C p).card := by exact_mod_cast (by omega : 0 < (C p).card)
    have h1mc : 0 < 1 - c_ratio := sub_pos.mpr hc_ratio_lt
    have hlog2 : Real.log 2 ≤ (1 - c_ratio) * Real.log ((C p).card : ℝ) :=
      (div_le_iff₀' h1mc).mp hlogM
    have hhalf_le : ((C p).card : ℝ) / 2 ≤ (N p : ℝ) := by
      dsimp only [N]
      rw [Nat.cast_sub (by omega : 1 ≤ (C p).card), Nat.cast_one]
      have h3 : (3 : ℝ) ≤ (C p).card := by exact_mod_cast hC3
      linarith
    have hlog_N : c_ratio * Real.log ((C p).card : ℝ) ≤ Real.log (N p) := by
      have h1 : Real.log ((C p).card : ℝ) - Real.log 2 ≤ Real.log (N p) := by
        rw [← Real.log_div hC_pos.ne' two_ne_zero]
        exact Real.log_le_log (by positivity) hhalf_le
      linarith
    have hsq_le : (1 - 3 * ε / 4) ^ 2 * Real.log ((C p).card : ℝ) ≤
        (1 - ε / 2) ^ 2 * Real.log (N p) := by
      have h1me_pos : 0 < 1 - ε / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_N (sq_nonneg (1 - ε / 2))
      have hcr : (1 - ε / 2) ^ 2 * c_ratio = (1 - 3 * ε / 4) ^ 2 := by
        dsimp [c_ratio]
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h1me_pos.ne')]
      rwa [← mul_assoc, hcr] at hmul
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith : 0 ≤ 1 - ε / 2)] at hsqrt_le
    rcases le_or_gt 0 (1 - 3 * ε / 4) with hnn | hneg
    · rwa [Real.sqrt_sq hnn] at hsqrt_le
    · have hle0 : (1 - 3 * ε / 4) * Real.sqrt (Real.log ((C p).card : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.sqrt_nonneg _)
      exact hle0.trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hsum_lim : Tendsto (fun p ↦ q_tail p + q_max p) atTop (𝓝 0) := by
    simpa only [add_zero] using hq_tail_lim.add hq_max_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by
      rw [exactRecoveryProb_def]
      exact measureReal_nonneg) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 2, hC_cov, hC_rate, hdom, hγ, hest,
    hcorr.eventually (gt_mem_nhds hε_h_pos), hC_card_atTop.eventually_ge_atTop 3,
    hev_log_N] with p hp hcov hrate ⟨hd1, hdk_p, hkp⟩ ⟨hγ0, hγ_ub⟩ hest_p hcorr_p hC3 hlogN
  have hN2 : 2 ≤ N p := by dsimp [N]; omega
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hk_pos : (0 : ℝ) < k p := by exact_mod_cast lt_of_lt_of_le hd1 hdk_p
  have hchoose_pos : (0 : ℝ) < Nat.choose (k p) (d p) := Nat.cast_pos.mpr (Nat.choose_pos hdk_p)
  let σ_p : ℝ := Real.sqrt (Nat.choose (k p) (d p) : ℝ)
  have hσ_pos : 0 < σ_p := Real.sqrt_pos.mpr hchoose_pos
  let β_p : ℝ := biasOfSNR p (k p) (d p) (γ p)
  have hβ_nonneg : 0 ≤ β_p := by
    dsimp [β_p]; rw [biasOfSNR_def]; exact mul_nonneg hγ0 (Real.sqrt_nonneg _)
  let t_p : ℝ := (Nat.choose (k p) (d p) : ℝ) * β_p + Real.sqrt (2 * Δ p * Real.log p)
  have ht_sig : (Nat.choose (k p) (d p) : ℝ) * β_p ≤
      (1 - ε) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) := by
    have hbeta_eq : (Nat.choose (k p) (d p) : ℝ) * β_p =
        γ p * σ_p * Real.sqrt (2 * (k p : ℝ) * Real.log p) := by
      dsimp [β_p, σ_p]
      rw [biasOfSNR_def]
      calc
        (Nat.choose (k p) (d p) : ℝ) *
            (γ p * Real.sqrt (2 * (k p : ℝ) * Real.log p / (Nat.choose (k p) (d p) : ℝ)))
            = γ p * ((Real.sqrt (Nat.choose (k p) (d p) : ℝ) *
                Real.sqrt (Nat.choose (k p) (d p) : ℝ)) *
                (Real.sqrt (2 * (k p : ℝ) * Real.log p) /
                  Real.sqrt (Nat.choose (k p) (d p) : ℝ))) := by
              rw [Real.mul_self_sqrt hchoose_pos.le, Real.sqrt_div (by positivity)]
              ring
        _ = γ p * Real.sqrt (Nat.choose (k p) (d p) : ℝ) *
              Real.sqrt (2 * (k p : ℝ) * Real.log p) := by
            field_simp [hσ_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hγ_ub
      (mul_nonneg hσ_pos.le (Real.sqrt_nonneg (2 * (k p : ℝ) * Real.log p)))
    have hsqrt_prod :
        Real.sqrt (logRatio p ((C p).card : ℝ) / (k p : ℝ)) *
            Real.sqrt (2 * (k p : ℝ) * Real.log p) =
          Real.sqrt (2 * Real.log ((C p).card : ℝ)) := by
      rw [← Real.sqrt_mul (div_nonneg (hc_rate.le.trans hrate) hk_pos.le)]
      congr 1; rw [logRatio_def]; field_simp [hk_pos.ne', hlog_pos.ne']
    calc
      (Nat.choose (k p) (d p) : ℝ) * β_p
          = γ p * (σ_p * Real.sqrt (2 * (k p : ℝ) * Real.log p)) := by rw [hbeta_eq]; ring
      _ ≤ (1 - ε) * Real.sqrt (logRatio p ((C p).card : ℝ) / (k p : ℝ)) *
            (σ_p * Real.sqrt (2 * (k p : ℝ) * Real.log p)) := hmul
      _ = (1 - ε) * σ_p * (Real.sqrt (logRatio p ((C p).card : ℝ) / (k p : ℝ)) *
            Real.sqrt (2 * (k p : ℝ) * Real.log p)) := by ring
      _ = (1 - ε) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) := by rw [hsqrt_prod]
  have ht_noise : Real.sqrt (2 * Δ p * Real.log p) ≤
      (ε / 4) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) := by
    have hcrate_log : c_rate * Real.log p ≤ Real.log ((C p).card : ℝ) := by
      rwa [logRatio_def, le_div_iff₀ hlog_pos] at hrate
    have hrad : 2 * Δ p * Real.log p ≤
        (ε / 4) ^ 2 * ((Nat.choose (k p) (d p) : ℝ) * (2 * Real.log ((C p).card : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hcrate_log
        (show 0 ≤ (ε ^ 2 / 8) * (Nat.choose (k p) (d p) : ℝ) by positivity)
      dsimp [Δ]; linarith
    calc
      Real.sqrt (2 * Δ p * Real.log p)
          ≤ Real.sqrt ((ε / 4) ^ 2 * ((Nat.choose (k p) (d p) : ℝ) *
              (2 * Real.log ((C p).card : ℝ)))) := Real.sqrt_le_sqrt hrad
      _ = (ε / 4) * (σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
              Real.sqrt_mul hchoose_pos.le]
      _ = (ε / 4) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) := by ring
  have ht_le_harper : t_p ≤ σ_p * Real.sqrt ((2 - δ_h) * Real.log (N p)) := by
    have h1 : t_p ≤ (1 - 3 * ε / 4) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) := by
      dsimp only [t_p]; linarith [ht_sig, ht_noise]
    have h2 : (1 - 3 * ε / 4) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) ≤
        (1 - ε / 2) * σ_p * Real.sqrt (2 * Real.log (N p)) := by
      have hmul := mul_le_mul_of_nonneg_left hlogN (mul_nonneg (Real.sqrt_nonneg 2) hσ_pos.le)
      rw [show (1 - 3 * ε / 4) * σ_p * Real.sqrt (2 * Real.log ((C p).card : ℝ)) =
            Real.sqrt 2 * σ_p * ((1 - 3 * ε / 4) * Real.sqrt (Real.log ((C p).card : ℝ))) by
          rw [Real.sqrt_mul zero_le_two]; ring,
        show (1 - ε / 2) * σ_p * Real.sqrt (2 * Real.log (N p)) =
            Real.sqrt 2 * σ_p * ((1 - ε / 2) * Real.sqrt (Real.log (N p))) by
          rw [Real.sqrt_mul zero_le_two]; ring]
      exact hmul
    exact h1.trans (h2.trans (mul_sqrt_two_log_le_harper hσ_pos.le (by linarith) (by omega)))
  have h_ptwise : ∀ x : Solution p (k p),
      (obsLaw (d p) β_p x).real {Y | est p Y = x} ≤ q_tail p + q_max p := by
    intro x
    let Cx := (C p).erase x
    have hCx_ge : N p ≤ Cx.card := by
      dsimp [N, Cx]
      by_cases hx : x ∈ C p
      · rw [Finset.card_erase_of_mem hx]
      · rw [Finset.erase_eq_self.mpr hx]; omega
    let sol_x : Fin (N p) → Solution p (k p) :=
      fun i ↦ (Cx.equivFin.symm (Fin.castLE hCx_ge i)).1
    have hsol_inj : Function.Injective sol_x := fun i j hij ↦
      Fin.castLE_injective hCx_ge (Cx.equivFin.symm.injective (Subtype.ext hij))
    have hsol_mem : ∀ i : Fin (N p), sol_x i ∈ C p := fun i ↦
      Finset.mem_of_mem_erase (Cx.equivFin.symm (Fin.castLE hCx_ge i)).2
    have hoff_x : ∀ i j : Fin (N p), i ≠ j →
        (Nat.choose (solutionOverlap (sol_x i) (sol_x j)) (d p) : ℝ) /
          (Nat.choose (k p) (d p) : ℝ) ≤ ε_h := fun i j hij ↦
      overlapChoose_div_le_of_coverage hcov hdk_p hcorr_p.le hsol_inj hsol_mem hij
    have h_harper_x :
        (obsLaw (d p) β_p x).real {Y | ∀ i : Fin (N p),
          subhypergraphScore (d p) Y (sol_x i) -
            β_p * (Nat.choose (solutionOverlap x (sol_x i)) (d p) : ℝ) ≤ t_p} ≤ q_max p :=
      prob_max_centered_subhypergraphScore_le_harper hN2 hdk_p β_p x sol_x hε_h_pos hεδ hδ_h_le
        hoff_x ht_le_harper
    have hN_nonempty : (Finset.univ : Finset (Fin (N p))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let B_x : ObsVec p (d p) → ℝ := fun Y ↦
      Finset.univ.sup' hN_nonempty fun i : Fin (N p) ↦ subhypergraphScore (d p) Y (sol_x i)
    have hsub_est : {Y : ObsVec p (d p) | est p Y = x} ⊆
        {Y | B_x Y ≤ subhypergraphScore (d p) Y x} := by
      intro Y hY
      simp only [Set.mem_ofPred_eq] at hY ⊢
      refine Finset.sup'_le hN_nonempty _ fun i _ ↦ ?_
      rw [← hY]
      exact ((isMLEEstimator_def _ _).mp hest_p).2 Y (sol_x i)
    have hsplit := prob_le_prob_gt_add_prob_le (P := obsLaw (d p) β_p x)
      (fun Y ↦ subhypergraphScore (d p) Y x) B_x t_p
    have htail_x : (obsLaw (d p) β_p x).real {Y | t_p < subhypergraphScore (d p) Y x} =
        q_tail p :=
      prob_planted_score_gt_eq_gaussianQ hp hdk_p β_p (by dsimp [Δ]; positivity) x
    have hsub_harper : {Y : ObsVec p (d p) | B_x Y ≤ t_p} ⊆
        {Y | ∀ i : Fin (N p),
          subhypergraphScore (d p) Y (sol_x i) -
            β_p * (Nat.choose (solutionOverlap x (sol_x i)) (d p) : ℝ) ≤ t_p} := by
      intro Y hY i
      simp only [Set.mem_ofPred_eq] at hY
      have hle_t : subhypergraphScore (d p) Y (sol_x i) ≤ t_p :=
        (Finset.le_sup' (fun j : Fin (N p) ↦ subhypergraphScore (d p) Y (sol_x j))
          (Finset.mem_univ i)).trans hY
      have hm_nonneg : 0 ≤ β_p * (Nat.choose (solutionOverlap x (sol_x i)) (d p) : ℝ) :=
        mul_nonneg hβ_nonneg (Nat.cast_nonneg _)
      linarith
    calc
      (obsLaw (d p) β_p x).real {Y | est p Y = x}
          ≤ (obsLaw (d p) β_p x).real {Y | B_x Y ≤ subhypergraphScore (d p) Y x} :=
            measureReal_mono hsub_est
      _ ≤ (obsLaw (d p) β_p x).real {Y | t_p < subhypergraphScore (d p) Y x} +
            (obsLaw (d p) β_p x).real {Y | B_x Y ≤ t_p} := hsplit
      _ ≤ q_tail p + q_max p := by
            rw [htail_x]
            exact add_le_add le_rfl ((measureReal_mono hsub_harper).trans h_harper_x)
  rw [exactRecoveryProb_def, jointPlantedLaw_real_eq_avg hkp β_p
    (measurableSet_est_eq ((isMLEEstimator_def _ _).mp hest_p).1)]
  have hchoose_pk_pos : (0 : ℝ) < Nat.choose p (k p) := Nat.cast_pos.mpr (Nat.choose_pos hkp)
  calc
    (∑ x : Solution p (k p), (obsLaw (d p) β_p x).real {Y | est p Y = x}) /
        (Nat.choose p (k p) : ℝ)
        ≤ (∑ _x : Solution p (k p), (q_tail p + q_max p)) / (Nat.choose p (k p) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h_ptwise x)
            hchoose_pk_pos.le
    _ = q_tail p + q_max p := by
        simp only [Finset.sum_const, Finset.card_univ, card_solution, nsmul_eq_mul]
        field_simp [hchoose_pk_pos.ne']

private lemma eventually_le_of_hasRate {k : ℕ → ℕ} {αk : ℝ} (hk : HasRate k αk)
    (hα₀ : 0 < αk) (hα₁ : αk < 1) :
    (∀ᶠ p in atTop, 1 ≤ k p ∧ k p ≤ p) ∧ Tendsto k atTop atTop := by
  have hk_lim : Tendsto (fun p ↦ logRatio p (k p : ℝ)) atTop (𝓝 αk) := (hasRate_def _ _).mp hk
  have hlog_atTop : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk_real_atTop : Tendsto (fun p ↦ (k p : ℝ)) atTop atTop := by
    have hexp : Tendsto (fun p : ℕ ↦ Real.exp ((αk / 2) * Real.log p)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (half_pos hα₀) hlog_atTop)
    refine tendsto_atTop_mono' atTop ?_ hexp
    filter_upwards [eventually_ge_atTop 2,
      hk_lim.eventually (lt_mem_nhds (by linarith : αk / 2 < αk))] with p hp hgt
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hk_pos : (0 : ℝ) < k p := by
      by_contra hle
      have hk0 : k p = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (not_lt.mp hle))
      rw [hk0, Nat.cast_zero, logRatio_def, Real.log_zero, zero_div] at hgt
      linarith
    rw [logRatio_def, lt_div_iff₀ hlog_pos] at hgt
    exact (Real.exp_le_exp.mpr hgt.le).trans_eq (Real.exp_log hk_pos)
  have hk_atTop : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hk_real_atTop
  have hev : ∀ᶠ p in atTop, 1 ≤ k p ∧ k p ≤ p := by
    filter_upwards [eventually_ge_atTop 2, hk_atTop.eventually_ge_atTop 1,
      hk_lim.eventually (gt_mem_nhds hα₁)] with p hp hk1 hlt1
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
    rw [logRatio_def, div_lt_one hlog_pos] at hlt1
    have hkp_real : (k p : ℝ) < p := (Real.log_lt_log_iff hk_pos (by positivity)).mp hlt1
    exact ⟨hk1, by exact_mod_cast hkp_real.le⟩
  exact ⟨hev, hk_atTop⟩

/-- Impossibility lower bound below $\sqrt{1 - \alpha_k}$ (Theorem 2):
for $\alpha_k \in (0, 1)$, $d_p \to \infty$ with $d_p \le k_p$, and
$0 \le \gamma < \sqrt{1 - \alpha_k}$, any MLE satisfies $P_r \to 0$. -/
theorem tendsto_exactRecoveryProb_zero_of_lt_sqrt_one_sub
    {k d : ℕ → ℕ} {αk γ : ℝ} (hk : HasRate k αk) (hα₀ : 0 < αk) (hα₁ : αk < 1)
    (hd : Tendsto d atTop atTop) (hdk : ∀ᶠ p in atTop, d p ≤ k p)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p))
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < Real.sqrt (1 - αk)) :
    Tendsto (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p))
      atTop (𝓝 0) := by
  classical
  have h1α_pos : 0 < 1 - αk := sub_pos.mpr hα₁
  have hγ_sq : γ ^ 2 < 1 - αk := (Real.lt_sqrt hγ₀).mp hγ₁
  let lam : ℝ := (γ ^ 2 / (1 - αk) + 1) / 2
  have hlam₀ : 0 < lam := by dsimp [lam]; positivity
  have hlam₁ : lam < 1 := by
    have hq : γ ^ 2 / (1 - αk) < 1 := (div_lt_one h1α_pos).mpr hγ_sq
    dsimp [lam]; linarith
  have hγ_lt_lam : γ < Real.sqrt (lam * (1 - αk)) := by
    rw [Real.lt_sqrt hγ₀]
    have hq : γ ^ 2 < lam * (1 - αk) := by
      dsimp [lam]
      have heq : (γ ^ 2 / (1 - αk) + 1) / 2 * (1 - αk) = (γ ^ 2 + (1 - αk)) / 2 := by
        field_simp [h1α_pos.ne']
      linarith
    exact hq
  let R : ℝ := Real.sqrt (lam * (1 - αk))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos hlam₀ h1α_pos)
  let c₁ : ℝ := (γ / R + 1) / 2
  have hc₁_lt : c₁ < 1 := by
    have h1 : γ / R < 1 := (div_lt_one hR_pos).mpr hγ_lt_lam
    dsimp [c₁]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let ε : ℝ := (1 - c₁) / 2
  have hε₀ : 0 < ε := by dsimp [ε]; linarith
  have hε₁ : ε < 1 := by dsimp [ε]; linarith
  let r : ℕ → ℕ := fun p ↦ Nat.floor (lam * (k p : ℝ))
  have hr_le : ∀ᶠ p in atTop, (r p : ℝ) ≤ lam * (k p : ℝ) :=
    Eventually.of_forall fun p ↦ Nat.floor_le (by positivity)
  obtain ⟨hkp_dom, hk_atTop⟩ := eventually_le_of_hasRate hk hα₀ hα₁
  have hlog_atTop : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr_div_k_lim : Tendsto (fun p ↦ (r p : ℝ) / (k p : ℝ)) atTop (𝓝 lam) := by
    have hsub : Tendsto (fun p ↦ lam - 1 / (k p : ℝ)) atTop (𝓝 (lam - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hk_atTop))
    rw [sub_zero] at hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
    · filter_upwards [hkp_dom] with p ⟨hk1, _⟩
      have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
      have hfloor_gt : lam * (k p : ℝ) - 1 < (r p : ℝ) :=
        Nat.sub_one_lt_floor (lam * (k p : ℝ))
      rw [le_div_iff₀ hk_pos]
      have h1 : (lam - 1 / (k p : ℝ)) * (k p : ℝ) = lam * (k p : ℝ) - 1 := by
        field_simp [hk_pos.ne']
      linarith
    · filter_upwards [hkp_dom] with p ⟨hk1, _⟩
      have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
      exact (div_le_iff₀ hk_pos).mpr (Nat.floor_le (by positivity))
  have hr_omega : Tendsto (fun p ↦ ((r p : ℝ) * Real.log p) / (k p : ℝ)) atTop atTop := by
    have hmul : Tendsto (fun p ↦ ((r p : ℝ) / (k p : ℝ)) * Real.log p) atTop atTop :=
      Tendsto.pos_mul_atTop hlam₀ hr_div_k_lim hlog_atTop
    exact hmul.congr fun p ↦ by ring
  have hev_cov := eventually_coverage_logRatio_ge hk hα₀ hα₁ hlam₀ hlam₁ hr_le hr_omega
    (δ := ε) hε₀
  let C (p : ℕ) : Finset (Solution p (k p)) :=
    if h : ∃ C : Finset (Solution p (k p)),
        IsCoverageWithOverlap (r p) C ∧ 2 ≤ C.card ∧
          (1 - ε) * (r p : ℝ) * (1 - αk) ≤ logRatio p (C.card : ℝ)
    then h.choose else ∅
  have hC_spec : ∀ᶠ p in atTop,
      IsCoverageWithOverlap (r p) (C p) ∧ 2 ≤ (C p).card ∧
        (1 - ε) * (r p : ℝ) * (1 - αk) ≤ logRatio p ((C p).card : ℝ) := by
    filter_upwards [hev_cov] with p hp
    simp only [C, hp, ↓reduceDIte]
    exact hp.choose_spec
  have hC_cov : ∀ᶠ p in atTop, IsCoverageWithOverlap (r p) (C p) :=
    hC_spec.mono fun _ h ↦ h.1
  let c_rate : ℝ := (1 - ε) ^ 2 * lam * (1 - αk)
  have hc_rate_pos : 0 < c_rate := by
    have h1me : 0 < 1 - ε := by linarith
    positivity
  have hev_r_ge : ∀ᶠ p in atTop, (1 - ε) * lam * (k p : ℝ) ≤ (r p : ℝ) := by
    have hlt : (1 - ε) * lam < lam := by nlinarith
    filter_upwards [hkp_dom, hr_div_k_lim.eventually (lt_mem_nhds hlt)] with p ⟨hk1, _⟩ hgt
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
    exact (le_div_iff₀ hk_pos).mp hgt.le
  have hC_rate : ∀ᶠ p in atTop, c_rate ≤ logRatio p ((C p).card : ℝ) := by
    filter_upwards [hC_spec, hev_r_ge, hkp_dom] with p ⟨_, _, hlog⟩ hr_ge ⟨hk1, _⟩
    have hk_ge1 : (1 : ℝ) ≤ k p := by exact_mod_cast hk1
    have h1me : 0 ≤ 1 - ε := by linarith
    have hmul : c_rate * (k p : ℝ) ≤ (1 - ε) * (r p : ℝ) * (1 - αk) := by
      have h1 : (1 - ε) * (1 - αk) * ((1 - ε) * lam * (k p : ℝ)) ≤
          (1 - ε) * (1 - αk) * (r p : ℝ) :=
        mul_le_mul_of_nonneg_left hr_ge (mul_nonneg h1me h1α_pos.le)
      dsimp [c_rate]; linarith
    have hle1 : c_rate ≤ c_rate * (k p : ℝ) := le_mul_of_one_le_right hc_rate_pos.le hk_ge1
    exact hle1.trans (hmul.trans hlog)
  have hcorr : Tendsto (fun p ↦ (Nat.choose (r p) (d p) : ℝ) / (Nat.choose (k p) (d p) : ℝ))
      atTop (𝓝 0) :=
    tendsto_overlapChoose_div_zero_of_tendsto_atTop hd hdk hlam₀.le hlam₁ hr_le
  have hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p := by
    filter_upwards [hd.eventually_ge_atTop 1, hdk, hkp_dom] with p hd1 hdk_p ⟨_, hkp⟩
    exact ⟨hd1, hdk_p, hkp⟩
  have hγ_ub : ∀ᶠ p in atTop,
      0 ≤ (fun _ : ℕ ↦ γ) p ∧
        (fun _ : ℕ ↦ γ) p ≤ (1 - ε) * Real.sqrt (logRatio p ((C p).card : ℝ) / (k p : ℝ)) := by
    filter_upwards [hC_spec, hev_r_ge, hkp_dom] with p ⟨_, _, hlog⟩ hr_ge ⟨hk1, _⟩
    refine ⟨hγ₀, ?_⟩
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
    have h1me : 0 ≤ 1 - ε := by linarith
    have hdiv_ge : (1 - ε) ^ 2 * lam * (1 - αk) ≤ logRatio p ((C p).card : ℝ) / (k p : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have h1 : (1 - ε) * (1 - αk) * ((1 - ε) * lam * (k p : ℝ)) ≤
          (1 - ε) * (1 - αk) * (r p : ℝ) :=
        mul_le_mul_of_nonneg_left hr_ge (mul_nonneg h1me h1α_pos.le)
      linarith
    have hsqrt_ge : (1 - ε) * R ≤ Real.sqrt (logRatio p ((C p).card : ℝ) / (k p : ℝ)) := by
      have hmul_eq : (1 - ε) ^ 2 * (lam * (1 - αk)) ≤
          logRatio p ((C p).card : ℝ) / (k p : ℝ) := by linarith
      have hsq := Real.sqrt_le_sqrt hmul_eq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1me] at hsq
      exact hsq
    have hprod_ge : c₁ * R ≤ (1 - ε) ^ 2 * R := by
      have hsq : c₁ ≤ (1 - ε) ^ 2 := by
        dsimp [ε]
        nlinarith [sq_nonneg (1 - c₁)]
      exact mul_le_mul_of_nonneg_right hsq hR_pos.le
    have hγ_le_c₁ : γ ≤ c₁ * R := by
      dsimp [c₁]
      have hlt : γ < ((γ / R + 1) / 2) * R := by
        have heq : (γ / R + 1) / 2 * R = (γ + R) / 2 := by field_simp [hR_pos.ne']
        rw [heq]
        have h1 : γ < R := hγ_lt_lam
        linarith
      exact hlt.le
    have h2 := mul_le_mul_of_nonneg_left hsqrt_ge h1me
    rw [← mul_assoc, ← sq] at h2
    exact hγ_le_c₁.trans (hprod_ge.trans h2)
  exact tendsto_exactRecoveryProb_zero_of_coverage_rate C hC_cov hc_rate_pos hC_rate hcorr
    hdom hε₀ hε₁ hγ_ub est hest

/-- Impossibility lower bound below $\gamma_{\mathrm{LB},\mathrm{G}}$
(Theorem 2, Eq. (9)): for any `subSqrtRegime : Bool`,
$\alpha_k \in (0, 1)$, $d_p \to \infty$ with $d_p \le k_p$, and
$0 \le \gamma < \gamma_{\mathrm{LB},\mathrm{G}}$, any MLE satisfies $P_r \to 0$. -/
theorem tendsto_exactRecoveryProb_zero_of_lt_gammaLBG
    (subSqrtRegime : Bool) {k d : ℕ → ℕ} {αk γ : ℝ} (hk : HasRate k αk)
    (hα₀ : 0 < αk) (hα₁ : αk < 1) (hd : Tendsto d atTop atTop)
    (hdk : ∀ᶠ p in atTop, d p ≤ k p)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p))
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < gammaLBG subSqrtRegime αk) :
    Tendsto (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p))
      atTop (𝓝 0) := by
  have hle : gammaLBG subSqrtRegime αk ≤ Real.sqrt (1 - αk) := by
    rw [gammaLBG_def]
    split_ifs
    · exact le_rfl
    · have hexp_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.exp 1) :=
        Real.one_le_sqrt.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).le
      exact div_le_self (Real.sqrt_nonneg _) hexp_ge1
  exact tendsto_exactRecoveryProb_zero_of_lt_sqrt_one_sub hk hα₀ hα₁ hd hdk est hest hγ₀
    (hγ₁.trans_le hle)

/-- Unconditional Fano lower bound on exact recovery (Theorem 3):
for **any** `k d : ℕ → ℕ` with $\alpha_k \in (0, 1)$, any measurable estimator sequence `est`, and
any $0 \le \gamma$,
$\limsup_{p \to \infty} P_r \le \frac{2 \gamma^2}{1 - \alpha_k}$. -/
theorem limsup_exactRecoveryProb_le_of_nonneg {k d : ℕ → ℕ} {αk γ : ℝ}
    (hk : HasRate k αk) (hα₀ : 0 < αk) (hα₁ : αk < 1)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p))
    (hest : ∀ᶠ p in atTop, Measurable (est p))
    (hγ₀ : 0 ≤ γ) :
    Filter.limsup (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p)) atTop ≤
      2 * γ ^ 2 / (1 - αk) := by
  obtain ⟨hkp_dom, hk_atTop⟩ := eventually_le_of_hasRate hk hα₀ hα₁
  have hk_lim : Tendsto (fun p ↦ logRatio p (k p : ℝ)) atTop (𝓝 αk) := (hasRate_def _ _).mp hk
  have hlog_atTop : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let upper (p : ℕ) : ℝ :=
    (2 * γ ^ 2 + Real.log 2 / ((k p : ℝ) * Real.log p)) / (1 - logRatio p (k p : ℝ))
  have hupper_lim : Tendsto upper atTop (𝓝 (2 * γ ^ 2 / (1 - αk))) := by
    have hprod_atTop : Tendsto (fun p ↦ (k p : ℝ) * Real.log p) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.comp hk_atTop) hlog_atTop
    have hnum : Tendsto (fun p ↦ 2 * γ ^ 2 + Real.log 2 / ((k p : ℝ) * Real.log p))
        atTop (𝓝 (2 * γ ^ 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hprod_atTop)
    have hden : Tendsto (fun p ↦ 1 - logRatio p (k p : ℝ)) atTop (𝓝 (1 - αk)) :=
      tendsto_const_nhds.sub hk_lim
    rw [add_zero] at hnum
    exact hnum.div hden (sub_ne_zero.mpr hα₁.ne')
  have hev_le : ∀ᶠ p in atTop,
      exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p) ≤ upper p := by
    have hev_rate_lt : ∀ᶠ p in atTop, logRatio p (k p : ℝ) < (1 + αk) / 2 :=
      hk_lim.eventually (gt_mem_nhds (by linarith))
    have hlog_choose_atTop : Tendsto (fun p ↦ Real.log (Nat.choose p (k p) : ℝ)) atTop atTop := by
      have hc : 0 < (1 - αk) / 2 := by linarith
      have hlow : Tendsto (fun p ↦ ((k p : ℝ) * ((1 - αk) / 2)) * Real.log p) atTop atTop :=
        (Tendsto.atTop_mul_const hc (tendsto_natCast_atTop_atTop.comp hk_atTop)).atTop_mul_atTop₀
          hlog_atTop
      refine tendsto_atTop_mono' atTop ?_ hlow
      filter_upwards [eventually_ge_atTop 2, hkp_dom, hev_rate_lt] with p hp ⟨hk1, hkp⟩ hrate
      have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
      have h1 := (log_choose_bounds hk1 hkp).1
      have h2 : (Real.log p - Real.log (k p)) = (1 - logRatio p (k p : ℝ)) * Real.log p := by
        rw [logRatio_def]
        field_simp [hlog_pos.ne']
      rw [h2] at h1
      have h3 : (1 - αk) / 2 ≤ 1 - logRatio p (k p : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (k p))) hlog_pos.le
      linarith
    filter_upwards [eventually_ge_atTop 2, hkp_dom, hest, hev_rate_lt,
      hlog_choose_atTop.eventually_ge_atTop (Real.log 2)] with
      p hp ⟨hk1, hkp⟩ hest_p hrate hch_big
    have _ : Nonempty (Solution p (k p)) := nonempty_solution_of_le hkp
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
    have h2_le_choose : 2 ≤ Nat.choose p (k p) := by
      have hchoose_pos : (0 : ℝ) < Nat.choose p (k p) := Nat.cast_pos.mpr (Nat.choose_pos hkp)
      have hle2 : (2 : ℝ) ≤ (Nat.choose p (k p) : ℝ) :=
        (Real.log_le_log_iff zero_lt_two hchoose_pos).mp hch_big
      exact_mod_cast hle2
    have hcard : 2 ≤ Fintype.card (Solution p (k p)) := by
      rwa [card_solution]
    let β_p : ℝ := biasOfSNR p (k p) (d p) γ
    let P := jointPlantedLaw p (k p) (d p) β_p
    have _ : ProbabilityTheory.IsMarkovKernel
        (ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw (p := p) (k := k p) (d p) β_p)) :=
      ⟨fun z ↦ by change IsProbabilityMeasure (obsLaw (d p) β_p z); infer_instance⟩
    have hfst : P.map Prod.fst = uniformPrior p (k p) := by
      dsimp [P]
      rw [jointPlantedLaw_def]
      exact Measure.fst_compProd (uniformPrior p (k p))
        (ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw (p := p) (k := k p) (d p) β_p))
    have hunif : ∀ x : Solution p (k p),
        (P.map Prod.fst) {x} = (Fintype.card (Solution p (k p)) : ℝ≥0∞)⁻¹ := by
      intro x
      rw [hfst, uniformPrior_def,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hjoint : P.map (fun ω : Solution p (k p) × ObsVec p (d p) ↦ (ω.1, ω.2)) =
        (P.map Prod.fst) ⊗ₘ ProbabilityTheory.Kernel.ofFunOfCountable
          (obsLaw (p := p) (k := k p) (d p) β_p) := by
      have hmap_id :
          P.map (fun ω : Solution p (k p) × ObsVec p (d p) ↦ (ω.1, ω.2)) = P := Measure.map_id
      rw [hmap_id, hfst]
      dsimp [P]
      exact jointPlantedLaw_def p (k p) (d p) β_p
    let D_max : ℝ := 2 * γ ^ 2 * (k p : ℝ) * Real.log p
    have hD_le : ∀ x₁ x₂ : Solution p (k p),
        (InformationTheory.klDiv (obsLaw (d p) β_p x₁) (obsLaw (d p) β_p x₂)).toReal ≤ D_max := by
      intro x₁ x₂
      refine (toReal_klDiv_obsLaw_le (d p) β_p x₁ x₂).trans ?_
      by_cases hdk_p : d p ≤ k p
      · have hchoose_pos : (0 : ℝ) < Nat.choose (k p) (d p) :=
          Nat.cast_pos.mpr (Nat.choose_pos hdk_p)
        have hsq : β_p ^ 2 =
            γ ^ 2 * ((2 * (k p : ℝ) * Real.log p) / (Nat.choose (k p) (d p) : ℝ)) := by
          dsimp [β_p]
          rw [biasOfSNR_def, mul_pow, Real.sq_sqrt (by positivity)]
        rw [hsq]
        have heq : (Nat.choose (k p) (d p) : ℝ) *
            (γ ^ 2 * (2 * (k p : ℝ) * Real.log p / (Nat.choose (k p) (d p) : ℝ))) = D_max := by
          dsimp [D_max]
          field_simp [hchoose_pos.ne']
        exact heq.le
      · have h0 : Nat.choose (k p) (d p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.cast_zero, zero_mul]
        dsimp [D_max]
        positivity
    have hD_fin : ∀ x₁ x₂ : Solution p (k p),
        InformationTheory.klDiv (obsLaw (d p) β_p x₁) (obsLaw (d p) β_p x₂) ≠ ∞ :=
      fun x₁ x₂ ↦ klDiv_obsLaw_ne_top (d p) β_p x₁ x₂
    have hfano := InformationTheory.verdu_generalized_fano_error_ge hcard hunif hjoint hD_le
      hD_fin hest_p
    have hmeas_eq := measurableSet_est_eq hest_p
    have hcompl : {ω : Solution p (k p) × ObsVec p (d p) | est p ω.2 = ω.1}ᶜ =
        {ω : Solution p (k p) × ObsVec p (d p) | est p ω.2 ≠ ω.1} := by
      ext ω; simp
    have herr_eq : P.real {ω | est p ω.2 ≠ ω.1} =
        1 - exactRecoveryProb (d p) β_p (est p) := by
      rw [exactRecoveryProb_def, ← probReal_compl_eq_one_sub hmeas_eq, hcompl]
    rw [herr_eq, card_solution] at hfano
    have hrec_le : exactRecoveryProb (d p) β_p (est p) ≤
        (D_max + Real.log 2) / Real.log (Nat.choose p (k p) : ℝ) := by
      linarith
    have hlog_choose_lb :
        (k p : ℝ) * (1 - logRatio p (k p : ℝ)) * Real.log p ≤
          Real.log (Nat.choose p (k p) : ℝ) := by
      have h1 := (log_choose_bounds hk1 hkp).1
      have h2 : (k p : ℝ) * (Real.log p - Real.log (k p)) =
          (k p : ℝ) * (1 - logRatio p (k p : ℝ)) * Real.log p := by
        rw [logRatio_def]
        field_simp [hlog_pos.ne']
      linarith
    have hden_pos : 0 < (k p : ℝ) * (1 - logRatio p (k p : ℝ)) * Real.log p := by
      have h1ml : 0 < 1 - logRatio p (k p : ℝ) := by linarith
      positivity
    have hnum_nonneg : 0 ≤ D_max + Real.log 2 := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      have hD_nonneg : 0 ≤ D_max :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hγ₀ 2)) (Nat.cast_nonneg _))
          hlog_pos.le
      exact add_nonneg hD_nonneg hlog2
    have hdiv_le : (D_max + Real.log 2) / Real.log (Nat.choose p (k p) : ℝ) ≤
        (D_max + Real.log 2) / ((k p : ℝ) * (1 - logRatio p (k p : ℝ)) * Real.log p) :=
      div_le_div_of_nonneg_left hnum_nonneg hden_pos hlog_choose_lb
    have hupper_eq :
        (D_max + Real.log 2) / ((k p : ℝ) * (1 - logRatio p (k p : ℝ)) * Real.log p) =
          upper p := by
      dsimp [D_max, upper]
      field_simp [hk_pos.ne', hlog_pos.ne']
    exact hrec_le.trans (hdiv_le.trans_eq hupper_eq)
  have h_le_limsup := Filter.limsup_le_limsup hev_le
    (Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ by
        rw [exactRecoveryProb_def]
        exact measureReal_nonneg) |> Filter.IsBoundedUnder.isCoboundedUnder_le)
    hupper_lim.isBoundedUnder_le
  exact h_le_limsup.trans_eq hupper_lim.limsup_eq

/-- Strict sub-unity impossibility bound below $\gamma_{\mathrm{LB},\mathrm{F}}$
(Theorem 3): for **any** `k d : ℕ → ℕ` with $\alpha_k \in (0, 1)$, any measurable
estimator sequence `est`, and any $0 \le \gamma < \gamma_{\mathrm{LB},\mathrm{F}}$,
$\limsup_{p \to \infty} P_r < 1$. -/
theorem limsup_exactRecoveryProb_lt_one_of_lt_gammaLBF {k d : ℕ → ℕ} {αk γ : ℝ}
    (hk : HasRate k αk) (hα₀ : 0 < αk) (hα₁ : αk < 1)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p))
    (hest : ∀ᶠ p in atTop, Measurable (est p))
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < gammaLBF αk) :
    Filter.limsup (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p)) atTop <
      1 := by
  have h1α_pos : 0 < 1 - αk := sub_pos.mpr hα₁
  have hγ_sq : γ ^ 2 < (1 - αk) / 2 := by
    rw [gammaLBF_def] at hγ₁
    exact (Real.lt_sqrt hγ₀).mp hγ₁
  have hlt1 : 2 * γ ^ 2 / (1 - αk) < 1 := by
    rw [div_lt_one h1α_pos]
    linarith
  exact (limsup_exactRecoveryProb_le_of_nonneg hk hα₀ hα₁ est hest hγ₀).trans_lt hlt1

private lemma hasRate_natSqrt : HasRate (fun p ↦ Nat.sqrt p) (1 / 2) := by
  rw [hasRate_def]
  have hbound : ∀ᶠ p : ℕ in atTop,
      Real.log (Real.sqrt p / 2) / Real.log p ≤ logRatio p (Nat.sqrt p : ℝ) ∧
        logRatio p (Nat.sqrt p : ℝ) ≤ Real.log (Real.sqrt p) / Real.log p := by
    filter_upwards [eventually_ge_atTop 4] with p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsq_pos : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
    have hle_sqrt : (Nat.sqrt p : ℝ) ≤ Real.sqrt p := by
      rw [Real.le_sqrt' (by positivity)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le p : Nat.sqrt p ^ 2 ≤ p)
    have hge_half : Real.sqrt p / 2 ≤ (Nat.sqrt p : ℝ) := by
      have hlt : Real.sqrt p < (Nat.sqrt p : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt p : p < (Nat.sqrt p + 1) ^ 2)
      have h1 : (1 : ℝ) ≤ Nat.sqrt p := by exact_mod_cast (by omega : 1 ≤ Nat.sqrt p)
      linarith
    rw [logRatio_def]
    refine ⟨div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hge_half) hlog_pos.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle_sqrt) hlog_pos.le⟩
  have hupper : Tendsto (fun p : ℕ ↦ Real.log (Real.sqrt p) / Real.log p) atTop (𝓝 (1 / 2)) := by
    have hev : ∀ᶠ p : ℕ in atTop, Real.log (Real.sqrt p) / Real.log p = (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with p hp
      have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
      field_simp [hlog_ne]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlower :
      Tendsto (fun p : ℕ ↦ Real.log (Real.sqrt p / 2) / Real.log p) atTop (𝓝 (1 / 2)) := by
    have hev : ∀ᶠ p : ℕ in atTop,
        Real.log (Real.sqrt p / 2) / Real.log p = (1 / 2 : ℝ) - Real.log 2 / Real.log p := by
      filter_upwards [eventually_ge_atTop 2] with p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
      rw [Real.log_div (Real.sqrt_pos.mpr hp_pos).ne' two_ne_zero, Real.sqrt_eq_rpow,
        Real.log_rpow hp_pos]
      field_simp [hlog_ne]
    have hlim_sub : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) - Real.log 2 / Real.log p) atTop
        (𝓝 ((1 / 2 : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [sub_zero] at hlim_sub
    exact hlim_sub.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma nat_sq_succ_le_two_pow {m : ℕ} (hm : 6 ≤ m) : (m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1 + 1) ^ 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith
    calc
      (n + 1 + 1) ^ 2 ≤ 2 * (n + 1) ^ 2 := h1
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

/-- Non-vacuity witness showing that all hypotheses of
`tendsto_exactRecoveryProb_zero_of_lt_gammaLBG` and
`limsup_exactRecoveryProb_lt_one_of_lt_gammaLBF` are jointly inhabited by `k p = Nat.sqrt p`,
`d p = Nat.log 2 p + 1`, `αk = 1 / 2`, `γ = 1 / 4`, and `est = canonicalMLE`. -/
theorem exists_nonvacuous_lowerBound_witness :
    ∃ (k d : ℕ → ℕ) (αk γ : ℝ) (est : ∀ p, ObsVec p (d p) → Solution p (k p)),
      HasRate k αk ∧ 0 < αk ∧ αk < 1 ∧
        Tendsto d atTop atTop ∧ (∀ᶠ p in atTop, d p ≤ k p) ∧
        (∀ᶠ p in atTop, IsMLEEstimator (d p) (est p)) ∧
        (∀ᶠ p in atTop, Measurable (est p)) ∧
        0 ≤ γ ∧ γ < Real.sqrt (1 - αk) ∧
        (∀ b : Bool, γ < gammaLBG b αk) ∧ γ < gammaLBF αk ∧
        Filter.limsup (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p))
          atTop < 1 ∧
        Tendsto (fun p ↦ exactRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (est p))
          atTop (𝓝 0) := by
  let k : ℕ → ℕ := fun p ↦ Nat.sqrt p
  let d : ℕ → ℕ := fun p ↦ Nat.log 2 p + 1
  let est : ∀ p, ObsVec p (d p) → Solution p (k p) := fun p ↦
    let _ := nonempty_solution_of_le (Nat.sqrt_le_self p)
    canonicalMLE p (k p) (d p)
  have hd_atTop : Tendsto d atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 ^ b, fun p hp ↦ ?_⟩
    have hle : b ≤ Nat.log 2 p := Nat.le_log_of_pow_le one_lt_two hp
    dsimp [d]; omega
  have hdk : ∀ᶠ p in atTop, d p ≤ k p := by
    filter_upwards [eventually_ge_atTop 64] with p hp
    have hlog6 : 6 ≤ Nat.log 2 p := Nat.le_log_of_pow_le one_lt_two (by norm_num at *; exact hp)
    have hpow_le : 2 ^ (Nat.log 2 p) ≤ p := Nat.pow_log_le_self 2 (by omega)
    have hsq : (Nat.log 2 p + 1) ^ 2 ≤ p := (nat_sq_succ_le_two_pow hlog6).trans hpow_le
    rw [Nat.le_sqrt]
    simpa [sq] using hsq
  have hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p) :=
    Eventually.of_forall fun p ↦
      let _ := nonempty_solution_of_le (Nat.sqrt_le_self p)
      isMLEEstimator_canonicalMLE p (k p) (d p)
  have hmeas : ∀ᶠ p in atTop, Measurable (est p) :=
    hest.mono fun _ h ↦ ((isMLEEstimator_def _ _).mp h).1
  have hlt_sqrt : (1 / 4 : ℝ) < Real.sqrt (1 - 1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlt_lbg : ∀ b : Bool, (1 / 4 : ℝ) < gammaLBG b (1 / 2) := by
    intro b
    rw [gammaLBG_def]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hden_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
      rw [lt_div_iff₀ hden_pos]
      have hsq : ((1 / 4 : ℝ) * Real.sqrt (Real.exp 1)) ^ 2 < (Real.sqrt (1 - 1 / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Real.exp_pos 1).le, Real.sq_sqrt (by norm_num)]
        linarith
      nlinarith [Real.sqrt_nonneg (1 - 1 / 2 : ℝ), Real.sqrt_nonneg (Real.exp 1)]
    · simpa using hlt_sqrt
  have hlt_lbf : (1 / 4 : ℝ) < gammaLBF (1 / 2) := by
    rw [gammaLBF_def, Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨k, d, 1 / 2, 1 / 4, est, hasRate_natSqrt, by norm_num, by norm_num,
    hd_atTop, hdk, hest, hmeas, by norm_num, hlt_sqrt, hlt_lbg, hlt_lbf, ?_, ?_⟩
  · exact limsup_exactRecoveryProb_lt_one_of_lt_gammaLBF hasRate_natSqrt (by norm_num)
      (by norm_num) est hmeas (by norm_num) hlt_lbf
  · exact tendsto_exactRecoveryProb_zero_of_lt_sqrt_one_sub hasRate_natSqrt (by norm_num)
      (by norm_num) hd_atTop hdk est hest (by norm_num) hlt_sqrt

end Papers.arxiv_2011_11500

end
