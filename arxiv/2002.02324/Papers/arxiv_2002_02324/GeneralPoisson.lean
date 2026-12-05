module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Gilad Reti, "Poisson summation
   formulas involving the sum-of-squares function", arXiv:2002.02324 (v2),
   https://arxiv.org/abs/2002.02324. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02324.HadamardRadial
public import Papers.arxiv_2002_02324.LocallyFiniteAtomic

import PaperLib.Analysis.Distribution.TemperedSupport
import Papers.arxiv_2002_02324.RadialFourier
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# General Radial Poisson Summation Formulas for Locally Finite Measures

This module formalizes the general one-dimensional radial Poisson summation theorems, the
modulated-shifted integer lattice corollary, distributional continuity and $(\eta, \xi) \to (0, 0)$
limits, and intended-domain non-vacuity witnesses from Nir Lev and Gilad Reti, *Poisson summation
formulas involving the sum-of-squares function* (`arXiv:2002.02324v2`, `main.tex`, Sections
2.4–2.6 and 5.1–5.3):

1. **Tempered radial projection (`Papers.arxiv_2002_02324.radialSigmaTemperedCLM`)**: pullback
   along `Papers.arxiv_2002_02324.oddPartRadialCLM k`, oddness in $\mathcal{S}'(\mathbb{R},
   \mathbb{C})$, compact-support preservation, and agreement with
   `Papers.arxiv_2002_02324.radialSigmaDist` on classical test functions.
2. **Fourier evaluation and 1D Fourier identity**: evaluation of
   `Papers.arxiv_2002_02324.radialSigmaTemperedCLM` when $\widehat{f}$ has compact support in odd
   dimensions $k \ge 3$, and identification of
   $\mathcal{F}(\mathrm{radialSigmaTemperedCLM}\;k\;\mu)$ with
   `Papers.arxiv_2002_02324.radialDualDist`.
3. **General and origin-free radial Poisson summation**: subtype series over
   $\Lambda \setminus \{0\}$, $S \setminus \{0\}$, $\Lambda$, and $S$, unique characterizations,
   and support bounds.
4. **Modulated-shifted lattice corollary, continuity, and witnesses**: unguarded $\mathbb{Z}^k$
   series for $\eta, \xi \in \mathbb{R}^k \setminus \mathbb{Z}^k$, joint continuity and $(0, 0)$
   limits, and explicit off-lattice witnesses `Papers.arxiv_2002_02324.halfShiftVec` and
   `Papers.arxiv_2002_02324.quarterInvDimVec`.

## Main declarations

* `Papers.arxiv_2002_02324.radialSigmaTemperedCLM`,
  `Papers.arxiv_2002_02324.isOddTempered_radialSigmaTemperedCLM`,
  `Papers.arxiv_2002_02324.hasCompactSupport_oddPartRadialCLM`,
  `Papers.arxiv_2002_02324.toDistributionLM_radialSigmaTemperedCLM`,
  `Papers.arxiv_2002_02324.radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier`,
  `Papers.arxiv_2002_02324.toDistributionLM_fourier_radialSigmaTemperedCLM`.
* `Papers.arxiv_2002_02324.existsUnique_tempered_radialSigma_fourier`,
  `Papers.arxiv_2002_02324.existsUnique_tempered_originFree_radialSigma_fourier`,
  `Papers.arxiv_2002_02324.existsUnique_tempered_shiftedLattice_radialSigma_fourier`.
* `Papers.arxiv_2002_02324.continuous_modulatedShiftedComb`,
  `Papers.arxiv_2002_02324.tendsto_modulatedShiftedComb_zero_zero`,
  `Papers.arxiv_2002_02324.tendsto_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero`,
  `Papers.arxiv_2002_02324.tendsto_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero`.
* `Papers.arxiv_2002_02324.halfShiftVec`, `Papers.arxiv_2002_02324.quarterInvDimVec`,
  `Papers.arxiv_2002_02324.radialSigmaTemperedCLM_modulatedShiftedComb_halfShiftVec_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2002.02324v2`):
  * Eq. (5.1): `Papers.arxiv_2002_02324.radialSigmaTemperedCLM`,
    `Papers.arxiv_2002_02324.isOddTempered_radialSigmaTemperedCLM`,
    `Papers.arxiv_2002_02324.hasCompactSupport_oddPartRadialCLM`,
    `Papers.arxiv_2002_02324.radialSigmaTemperedCLM_apply_of_hasCompactSupport`,
    `Papers.arxiv_2002_02324.toDistributionLM_radialSigmaTemperedCLM`.
  * Eqs. (5.2)–(5.3), (5.5), (5.8)–(5.9):
    `radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier`,
    `radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier_of_zero_eq_zero`,
    `toDistributionLM_fourier_radialSigmaTemperedCLM`.
  * Theorem 5.1, Eqs. (5.6)–(5.7), Theorem 2.3, Eqs. (2.6)–(2.7):
    `radialSigmaDist_apply_subtype_diff_zero`, `radialDualDist_apply_subtype_diff_zero`,
    `existsUnique_tempered_radialSigma_fourier`,
    `existsUnique_tempered_originFree_radialSigma_fourier`,
    `dsupport_radialSigmaTemperedCLM_subset_of_zero_notMem`,
    `dsupport_fourier_radialSigmaTemperedCLM_subset_of_zero_notMem`.
  * Corollary 2.4, Eqs. (2.8)–(2.9) and Section 2.6:
    `toDistributionLM_radialSigmaTemperedCLM_modulatedShiftedComb_apply`,
    `toDistributionLM_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_apply`,
    `existsUnique_tempered_shiftedLattice_radialSigma_fourier`,
    `continuous_modulatedShiftedComb`,
    `tendsto_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero`,
    `tendsto_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2002_02324

/-! ### 1. Tempered Radial Projection Operator -/

section RadialSigmaTempered

/-- Continuous `ℂ`-linear radial projection operator `μ ↦ (f ↦ μ (oddPartRadialCLM k f))` from
`𝓢'(EuclideanSpace ℝ (Fin k), ℂ)` into `𝓢'(ℝ, ℂ)`. -/
def radialSigmaTemperedCLM (k : ℕ) : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (oddPartRadialCLM k)

/-- Definitional unfolding of `Papers.arxiv_2002_02324.radialSigmaTemperedCLM`. -/
theorem radialSigmaTemperedCLM_def (k : ℕ) :
    radialSigmaTemperedCLM k = PointwiseConvergenceCLM.precomp ℂ (oddPartRadialCLM k) := by
  rw [radialSigmaTemperedCLM]

@[simp, grind =]
theorem radialSigmaTemperedCLM_apply (k : ℕ) (μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)) (f : 𝓢(ℝ, ℂ)) :
    radialSigmaTemperedCLM k μ f = μ (oddPartRadialCLM k f) := by
  rw [radialSigmaTemperedCLM_def]; rfl

/-- Reflecting a one-dimensional Schwartz function negates `oddPartRadialCLM k f`. -/
theorem oddPartRadialCLM_reflectSchwartzCLE (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    oddPartRadialCLM k (reflectSchwartzCLE ℝ f) = -oddPartRadialCLM k f := by
  have heven : -(oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) =
      (oddPartEvenFactorCLM (reflectSchwartzCLE ℝ f) : 𝓢(ℝ, ℂ)) := by
    rw [coe_oddPartEvenFactorCLM (reflectSchwartzCLE ℝ f)]
    refine eq_hadamardCLM_of_mul_eq fun t ↦ ?_
    rw [neg_apply, mul_neg, mul_oddPartEvenFactorCLM_apply, oddDiffVanishingCLM_apply,
      reflectSchwartzCLE_apply, reflectSchwartzCLE_apply, neg_neg]; ring
  ext x; rw [oddPartRadialCLM_apply, neg_apply, oddPartRadialCLM_apply, ← heven, neg_apply]

/-- For every dimension `k` and tempered distribution `μ ∈ 𝓢'(ℝ^k, ℂ)`, the radial projection
`radialSigmaTemperedCLM k μ` is an odd one-dimensional tempered distribution. -/
theorem isOddTempered_radialSigmaTemperedCLM (k : ℕ) (μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)) :
    IsOddTempered (radialSigmaTemperedCLM k μ) := by
  rw [isOddTempered_iff]; intro f
  rw [radialSigmaTemperedCLM_apply, oddPartRadialCLM_reflectSchwartzCLE, map_neg,
    radialSigmaTemperedCLM_apply]

/-- If `f ∈ 𝓢(ℝ, ℂ)` has compact support, then its radial odd-part lift `oddPartRadialCLM k f` on
`EuclideanSpace ℝ (Fin k)` also has compact support. -/
theorem hasCompactSupport_oddPartRadialCLM (k : ℕ) {f : 𝓢(ℝ, ℂ)}
    (hf : HasCompactSupport (f : ℝ → ℂ)) :
    HasCompactSupport
      ((oddPartRadialCLM k f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) : EuclideanSpace ℝ (Fin k) → ℂ) := by
  obtain ⟨R₀, hR₀⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have htsupp : tsupport (f : ℝ → ℂ) ⊆ Metric.closedBall (0 : ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R) fun x hx ↦ ?_
  by_contra hnot
  have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR_pos.trans hgt)
  have hpos_not : ‖x‖ ∉ tsupport (f : ℝ → ℂ) := fun hm ↦ by
    have hle : |‖x‖| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using htsupp hm
    rw [abs_of_nonneg (norm_nonneg x)] at hle; linarith
  have hneg_not : -‖x‖ ∉ tsupport (f : ℝ → ℂ) := fun hm ↦ by
    have hle : |-‖x‖| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using htsupp hm
    rw [abs_neg, abs_of_nonneg (norm_nonneg x)] at hle; linarith
  refine Function.mem_support.mp hx ?_
  rw [oddPartRadialCLM_apply_of_ne_zero k f hx_ne,
    image_eq_zero_of_notMem_tsupport hpos_not, image_eq_zero_of_notMem_tsupport hneg_not]; simp

/-- Evaluation of `radialSigmaTemperedCLM k μ` on a compactly supported Schwartz function
`f ∈ 𝓢(ℝ, ℂ)` when `μ` restricts to `atomicDistribution a ha` on classical test functions. -/
theorem radialSigmaTemperedCLM_apply_of_hasCompactSupport (k : ℕ)
    {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a ha)
    {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ)) :
    radialSigmaTemperedCLM k μ f = 2 * a 0 * deriv (f : ℝ → ℂ) 0 +
      ∑' x : EuclideanSpace ℝ (Fin k),
        if x = 0 then 0 else (a x / (‖x‖ : ℂ)) * (f ‖x‖ - f (-‖x‖)) := by
  have hG_comp := hasCompactSupport_oddPartRadialCLM k hf
  have hfin := finite_support_mul_of_hasCompactSupport ha hG_comp
  have hsum : Summable fun x : EuclideanSpace ℝ (Fin k) ↦ a x * oddPartRadialCLM k f x :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
  rw [radialSigmaTemperedCLM_apply, apply_eq_tsum_of_toDistributionLM_eq_atomic ha hμ hG_comp,
    hsum.tsum_eq_add_tsum_ite 0, oddPartRadialCLM_zero,
    show a 0 * (2 * deriv (f : ℝ → ℂ) 0) = 2 * a 0 * deriv (f : ℝ → ℂ) 0 by ring]
  congr 1; refine tsum_congr fun x ↦ ?_
  split_ifs with hx0
  · rfl
  · rw [oddPartRadialCLM_apply_of_ne_zero k f hx0]; ring

/-- Restricting `radialSigmaTemperedCLM k μ` to classical test functions via
`TemperedDistribution.toDistributionLM` yields `radialSigmaDist a ha` whenever `μ` restricts to
`atomicDistribution a ha`. -/
theorem toDistributionLM_radialSigmaTemperedCLM (k : ℕ)
    {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a ha) :
    TemperedDistribution.toDistributionLM (radialSigmaTemperedCLM k μ) = radialSigmaDist a ha := by
  ext φ
  have hcoe : (TestFunction.toSchwartzCLM φ : ℝ → ℂ) = Complex.ofRealCLM ∘ (φ : ℝ → ℝ) :=
    funext fun _ ↦ TestFunction.toSchwartzCLM_apply φ _
  have hf_comp : HasCompactSupport ((TestFunction.toSchwartzCLM φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    rw [hcoe]; exact φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hderiv0 : deriv ((TestFunction.toSchwartzCLM φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 =
      ((deriv (φ : ℝ → ℝ) 0 : ℝ) : ℂ) := by
    rw [hcoe, (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (φ.contDiff.differentiable (by simp) 0).hasDerivAt).deriv]; rfl
  have h0_eq : 2 * a 0 * ((deriv (φ : ℝ → ℝ) 0 : ℝ) : ℂ) =
      -2 * a 0 * complexDeltaDeriv 0 1 φ := by
    rw [complexDeltaDeriv_apply, pow_one, iteratedDeriv_one]; ring
  rw [TemperedDistribution.toDistributionLM_apply,
    radialSigmaTemperedCLM_apply_of_hasCompactSupport k ha hμ hf_comp,
    radialSigmaDist_apply, hderiv0, h0_eq]
  simp only [TestFunction.toSchwartzCLM_apply]

end RadialSigmaTempered

/-! ### 2. Compactly Supported Fourier Evaluation and One-Dimensional Fourier Identity -/

section RadialFourierIdentity

private lemma iteratedDeriv_ofReal_comp_neg (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ (ψ (-s) : ℂ)) t = complexDeltaDeriv (-t) j ψ := by
  have h_ofReal : ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ (m : ℕ) (a : ℝ),
      iteratedDeriv m (fun s : ℝ ↦ (g s : ℂ)) a = ((iteratedDeriv m g a : ℝ) : ℂ) := by
    intro g hg m; induction m generalizing g with
    | zero => intro a; simp
    | succ m ih =>
      intro a; rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd : deriv (fun s : ℝ ↦ (g s : ℂ)) = fun s : ℝ ↦ ((deriv g s : ℝ) : ℂ) :=
        funext fun s ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
          (hg.differentiable (by simp) s).hasDerivAt).deriv
      rw [hd]
      exact ih (deriv g) ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using hg) |>.2.2) a
  rw [iteratedDeriv_comp_neg j (fun s : ℝ ↦ (ψ s : ℂ)) t, h_ofReal ψ ψ.contDiff j (-t),
    complexDeltaDeriv_apply, Complex.real_smul]
  push_cast; rfl

/-- Evaluation of `radialSigmaTemperedCLM k μ f` in odd dimensions `k ≥ 3` on any Schwartz function
`f ∈ 𝓢(ℝ, ℂ)` whose one-dimensional Fourier transform `𝓕 f` has compact support, when `𝓕 μ`
restricts on classical test functions to `atomicDistribution b hb`. -/
theorem radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : IsLocallyFiniteSet (Function.support b)) {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b hb)
    {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) :
    radialSigmaTemperedCLM k μ f =
      2 * Complex.I * b 0 * (alphaCoeff k : ℂ) *
          iteratedDeriv (k - 2) ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
        Complex.I * ∑' s : EuclideanSpace ℝ (Fin k),
          if s = 0 then 0
          else (b s / (‖s‖ : ℂ) ^ (k - 2)) * ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
            (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
              (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖s‖ -
                (-1 : ℂ) ^ j * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-‖s‖)) := by
  have hFG_comp := hasCompactSupport_fourier_oddPartRadialCLM hk_odd hk_ge hf
  have hfin := finite_support_mul_of_hasCompactSupport hb hFG_comp
  have hsum : Summable fun s : EuclideanSpace ℝ (Fin k) ↦ b s * (𝓕 (oddPartRadialCLM k f)) s :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun s hs ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hs
  rw [radialSigmaTemperedCLM_apply, ← fourier_fourier_oddPartRadialCLM k f,
    ← TemperedDistribution.fourier_apply,
    apply_eq_tsum_of_toDistributionLM_eq_atomic hb hμ_hat hFG_comp,
    hsum.tsum_eq_add_tsum_ite 0, fourier_oddPartRadialCLM_zero hk_odd hk_ge f, ← tsum_mul_left]
  congr 1
  · ring
  · refine tsum_congr fun s ↦ ?_
    split_ifs with hs0
    · simp
    · rw [fourier_oddPartRadialCLM_of_ne_zero hk_odd hk_ge f hs0]; ring

/-- Origin-free specialization (`b 0 = 0`) of
`radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier` in odd dimensions `k ≥ 3`. -/
theorem radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier_of_zero_eq_zero {k : ℕ}
    (hk_odd : Odd k) (hk_ge : 3 ≤ k) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : IsLocallyFiniteSet (Function.support b)) (hb0 : b 0 = 0)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b hb)
    {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) :
    radialSigmaTemperedCLM k μ f = Complex.I * ∑' s : EuclideanSpace ℝ (Fin k),
      if s = 0 then 0
      else (b s / (‖s‖ : ℂ) ^ (k - 2)) * ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
          (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖s‖ -
            (-1 : ℂ) ^ j * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-‖s‖)) := by
  rw [radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier hk_odd hk_ge hb hμ_hat hf, hb0]
  ring

/-- In odd dimensions `k ≥ 3`, if `𝓕 μ` restricts on classical test functions to
`atomicDistribution b hb`, then `𝓕 (radialSigmaTemperedCLM k μ)` restricts on classical test
functions to `radialDualDist k b hb`. -/
theorem toDistributionLM_fourier_radialSigmaTemperedCLM {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {b : EuclideanSpace ℝ (Fin k) → ℂ} (hb : IsLocallyFiniteSet (Function.support b))
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b hb) :
    TemperedDistribution.toDistributionLM (𝓕 (radialSigmaTemperedCLM k μ)) =
      radialDualDist k b hb := by
  ext ψ
  let f : 𝓢(ℝ, ℂ) := 𝓕 (TestFunction.toSchwartzCLM ψ)
  have hFf : 𝓕 f = reflectSchwartzCLE ℝ (TestFunction.toSchwartzCLM ψ) :=
    fourier_fourier_schwartz_eq_reflectSchwartzCLE (TestFunction.toSchwartzCLM ψ)
  have hFf_coe : ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = fun s : ℝ ↦ (ψ (-s) : ℂ) := funext fun s ↦ by
    rw [hFf, reflectSchwartzCLE_apply, TestFunction.toSchwartzCLM_apply]
  have hf_comp : HasCompactSupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    have hcomp : ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = (Complex.ofRealCLM ∘ (ψ : ℝ → ℝ)) ∘ Neg.neg :=
      hFf_coe
    rw [hcomp]
    exact (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph (Homeomorph.neg ℝ)
  rw [TemperedDistribution.toDistributionLM_apply, TemperedDistribution.fourier_apply]
  change radialSigmaTemperedCLM k μ f = radialDualDist k b hb ψ
  rw [radialSigmaTemperedCLM_apply_of_hasCompactSupport_fourier hk_odd hk_ge hb hμ_hat hf_comp,
    radialDualDist_apply]
  have h0 : iteratedDeriv (k - 2) ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 = complexDeltaDeriv 0 (k - 2) ψ := by
    rw [hFf_coe, iteratedDeriv_ofReal_comp_neg, neg_zero]
  rw [h0, sub_eq_add_neg, ← mul_neg, ← tsum_neg]; congr 2
  refine tsum_congr fun s ↦ ?_
  split_ifs with hs0
  · simp
  · rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hFf_coe, iteratedDeriv_ofReal_comp_neg, iteratedDeriv_ofReal_comp_neg, neg_neg]; ring

end RadialFourierIdentity

/-! ### 3. General Radial Poisson Summation Allowing the Origin -/

section GeneralRadialPoisson

/-- Subtype reindexing of `radialSigmaDist` over `↑(Λ \ {0})` when `Function.support a ⊆ Λ`. -/
theorem radialSigmaDist_apply_subtype_diff_zero {k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin k))}
    (hΛ : IsLocallyFiniteSet Λ) {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : Function.support a ⊆ Λ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialSigmaDist a (hΛ.mono ha) φ = -2 * a 0 * complexDeltaDeriv 0 1 φ +
      ∑' x : ↑(Λ \ {0}), (a x / (‖(x : EuclideanSpace ℝ (Fin k))‖ : ℂ)) *
        ((φ ‖(x : EuclideanSpace ℝ (Fin k))‖ : ℂ) -
          (φ (-‖(x : EuclideanSpace ℝ (Fin k))‖) : ℂ)) := by
  rw [radialSigmaDist_apply]; congr 1
  have htsum := (Subtype.val_injective (p := (· ∈ Λ \ {0}))).tsum_eq
    (f := fun x : EuclideanSpace ℝ (Fin k) ↦
      if x = 0 then (0 : ℂ) else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)))
    (fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_cases hx0 : x = 0
      · simp [hx0] at hx
      · exact Subtype.range_coe.symm ▸ ⟨ha fun h0 ↦ hx (by simp [hx0, h0]), hx0⟩)
  rw [← htsum]; exact tsum_congr fun x ↦ ite_eq_right x.2.2

/-- Subtype reindexing of `radialDualDist` over `↑(S \ {0})` when `Function.support b ⊆ S`. -/
theorem radialDualDist_apply_subtype_diff_zero (k : ℕ) {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsLocallyFiniteSet S) {b : EuclideanSpace ℝ (Fin k) → ℂ} (hb : Function.support b ⊆ S)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialDualDist k b (hS.mono hb) φ =
      2 * Complex.I * b 0 * (alphaCoeff k : ℂ) * complexDeltaDeriv 0 (k - 2) φ -
        Complex.I * ∑' s : ↑(S \ {0}),
          (b s / (‖(s : EuclideanSpace ℝ (Fin k))‖ : ℂ) ^ (k - 2)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (‖(s : EuclideanSpace ℝ (Fin k))‖ : ℂ) ^ j *
                ((-1 : ℂ) ^ j * complexDeltaDeriv ‖(s : EuclideanSpace ℝ (Fin k))‖ j φ -
                  complexDeltaDeriv (-‖(s : EuclideanSpace ℝ (Fin k))‖) j φ) := by
  rw [radialDualDist_apply]; congr 2
  have htsum := (Subtype.val_injective (p := (· ∈ S \ {0}))).tsum_eq
    (f := fun s : EuclideanSpace ℝ (Fin k) ↦
      if s = 0 then (0 : ℂ)
      else (b s / (‖s‖ : ℂ) ^ (k - 2)) * ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
          ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ - complexDeltaDeriv (-‖s‖) j φ))
    (fun s hs ↦ by
      rw [Function.mem_support] at hs
      by_cases hs0 : s = 0
      · simp [hs0] at hs
      · exact Subtype.range_coe.symm ▸ ⟨hb fun h0 ↦ hs (by simp [hs0, h0]), hs0⟩)
  rw [← htsum]; exact tsum_congr fun s ↦ ite_eq_right s.2.2

/-- General one-dimensional radial Poisson summation formula in odd dimensions `k ≥ 3` allowing the
origin to belong to `Λ` or `S`: there exists a unique tempered distribution `σ ∈ 𝓢'(ℝ, ℂ)`
restricting to `radialSigmaDist a` whose Fourier transform `𝓕 σ` restricts to `radialDualDist k b`.
-/
theorem existsUnique_tempered_radialSigma_fourier {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {Λ S : Set (EuclideanSpace ℝ (Fin k))} (hΛ : IsLocallyFiniteSet Λ) (hS : IsLocallyFiniteSet S)
    {a b : EuclideanSpace ℝ (Fin k) → ℂ} (ha : Function.support a ⊆ Λ) (hb : Function.support b ⊆ S)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a (hΛ.mono ha))
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b (hS.mono hb)) :
    ∃! σ : 𝓢'(ℝ, ℂ),
      TemperedDistribution.toDistributionLM σ = radialSigmaDist a (hΛ.mono ha) ∧
      TemperedDistribution.toDistributionLM (𝓕 σ) = radialDualDist k b (hS.mono hb) := by
  refine ⟨radialSigmaTemperedCLM k μ,
    ⟨toDistributionLM_radialSigmaTemperedCLM k (hΛ.mono ha) hμ,
      toDistributionLM_fourier_radialSigmaTemperedCLM hk_odd hk_ge (hS.mono hb) hμ_hat⟩, ?_⟩
  rintro σ' ⟨hσ', -⟩
  exact TemperedDistribution.toDistributionLM_injective
    (hσ'.trans (toDistributionLM_radialSigmaTemperedCLM k (hΛ.mono ha) hμ).symm)

/-- Distributional support bound `dsupport (radialSigmaTemperedCLM k μ) ⊆ insert 0 {±‖x‖ : x ∈ Λ}`.
-/
theorem dsupport_radialSigmaTemperedCLM_subset (k : ℕ) {Λ : Set (EuclideanSpace ℝ (Fin k))}
    (hΛ : IsLocallyFiniteSet Λ) {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : Function.support a ⊆ Λ)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a (hΛ.mono ha)) :
    Distribution.dsupport (radialSigmaTemperedCLM k μ) ⊆
      insert (0 : ℝ) {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖} := by
  rw [TemperedDistribution.dsupport_eq_dsupport_toDistributionLM,
    toDistributionLM_radialSigmaTemperedCLM k (hΛ.mono ha) hμ]
  exact dsupport_radialSigmaDist_subset (hΛ.mono ha) hΛ ha

/-- Distributional support bound
`dsupport (𝓕 (radialSigmaTemperedCLM k μ)) ⊆ insert 0 {±‖s‖ : s ∈ S}` in odd dimensions `k ≥ 3`. -/
theorem dsupport_fourier_radialSigmaTemperedCLM_subset {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsLocallyFiniteSet S)
    {b : EuclideanSpace ℝ (Fin k) → ℂ} (hb : Function.support b ⊆ S)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b (hS.mono hb)) :
    Distribution.dsupport (𝓕 (radialSigmaTemperedCLM k μ) : 𝓢'(ℝ, ℂ)) ⊆
      insert (0 : ℝ) {t : ℝ | ∃ s ∈ S, t = ‖s‖ ∨ t = -‖s‖} := by
  rw [TemperedDistribution.dsupport_eq_dsupport_toDistributionLM,
    toDistributionLM_fourier_radialSigmaTemperedCLM hk_odd hk_ge (hS.mono hb) hμ_hat]
  exact dsupport_radialDualDist_subset k (hS.mono hb) hS hb

end GeneralRadialPoisson

/-! ### 4. Origin-Free Radial Poisson Summation and Locally Finite Support Bounds -/

section OriginFreeRadialPoisson

/-- Origin-free subtype reindexing of `radialSigmaDist` over `↑Λ` when `0 ∉ Λ` and
`Function.support a ⊆ Λ`. -/
theorem radialSigmaDist_apply_subtype_of_zero_notMem {k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin k))}
    (hΛ : IsLocallyFiniteSet Λ) (h0Λ : (0 : EuclideanSpace ℝ (Fin k)) ∉ Λ)
    {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : Function.support a ⊆ Λ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialSigmaDist a (hΛ.mono ha) φ = ∑' x : Λ, (a x / (‖(x : EuclideanSpace ℝ (Fin k))‖ : ℂ)) *
      ((φ ‖(x : EuclideanSpace ℝ (Fin k))‖ : ℂ) - (φ (-‖(x : EuclideanSpace ℝ (Fin k))‖) : ℂ)) := by
  have ha0 : a 0 = 0 := by by_contra hne; exact h0Λ (ha hne)
  rw [radialSigmaDist_apply_subtype_diff_zero hΛ ha φ, ha0, mul_zero, zero_mul, zero_add]
  exact tsum_congr_set_coe
    (fun x : EuclideanSpace ℝ (Fin k) ↦
      (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ))) (Set.sdiff_singleton_eq_self h0Λ)

/-- Origin-free subtype reindexing of `radialDualDist` over `↑S` when `0 ∉ S` and
`Function.support b ⊆ S`. -/
theorem radialDualDist_apply_subtype_of_zero_notMem (k : ℕ) {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsLocallyFiniteSet S) (h0S : (0 : EuclideanSpace ℝ (Fin k)) ∉ S)
    {b : EuclideanSpace ℝ (Fin k) → ℂ} (hb : Function.support b ⊆ S) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialDualDist k b (hS.mono hb) φ = -Complex.I * ∑' s : S,
      (b s / (‖(s : EuclideanSpace ℝ (Fin k))‖ : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖(s : EuclideanSpace ℝ (Fin k))‖ : ℂ) ^ j *
            ((-1 : ℂ) ^ j * complexDeltaDeriv ‖(s : EuclideanSpace ℝ (Fin k))‖ j φ -
              complexDeltaDeriv (-‖(s : EuclideanSpace ℝ (Fin k))‖) j φ) := by
  have hb0 : b 0 = 0 := by by_contra hne; exact h0S (hb hne)
  rw [radialDualDist_apply_subtype_diff_zero k hS hb φ, hb0]
  have hcoe := tsum_congr_set_coe
    (fun s : EuclideanSpace ℝ (Fin k) ↦
      (b s / (‖s‖ : ℂ) ^ (k - 2)) * ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
          ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ - complexDeltaDeriv (-‖s‖) j φ))
    (Set.sdiff_singleton_eq_self h0S)
  rw [hcoe]; ring

/-- Origin-free one-dimensional radial Poisson summation formula in odd dimensions `k ≥ 3`: when
`0 ∉ Λ` and `0 ∉ S`, there exists a unique tempered distribution `σ ∈ 𝓢'(ℝ, ℂ)` whose action and
one-dimensional Fourier transform are given by the pure shell series over `Λ` and `S`. -/
theorem existsUnique_tempered_originFree_radialSigma_fourier {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) {Λ S : Set (EuclideanSpace ℝ (Fin k))} (hΛ : IsLocallyFiniteSet Λ)
    (hS : IsLocallyFiniteSet S) (h0Λ : (0 : EuclideanSpace ℝ (Fin k)) ∉ Λ)
    (h0S : (0 : EuclideanSpace ℝ (Fin k)) ∉ S) {a b : EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : Function.support a ⊆ Λ) (hb : Function.support b ⊆ S)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a (hΛ.mono ha))
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b (hS.mono hb)) :
    ∃! σ : 𝓢'(ℝ, ℂ),
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), TemperedDistribution.toDistributionLM σ φ =
        ∑' x : Λ, (a x / (‖(x : EuclideanSpace ℝ (Fin k))‖ : ℂ)) *
          ((φ ‖(x : EuclideanSpace ℝ (Fin k))‖ : ℂ) -
            (φ (-‖(x : EuclideanSpace ℝ (Fin k))‖) : ℂ))) ∧
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), TemperedDistribution.toDistributionLM (𝓕 σ) φ =
        -Complex.I * ∑' s : S,
          (b s / (‖(s : EuclideanSpace ℝ (Fin k))‖ : ℂ) ^ (k - 2)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (‖(s : EuclideanSpace ℝ (Fin k))‖ : ℂ) ^ j *
                ((-1 : ℂ) ^ j * complexDeltaDeriv ‖(s : EuclideanSpace ℝ (Fin k))‖ j φ -
                  complexDeltaDeriv (-‖(s : EuclideanSpace ℝ (Fin k))‖) j φ)) := by
  refine ⟨radialSigmaTemperedCLM k μ,
    ⟨fun φ ↦ by
      rw [toDistributionLM_radialSigmaTemperedCLM k (hΛ.mono ha) hμ,
        radialSigmaDist_apply_subtype_of_zero_notMem hΛ h0Λ ha],
     fun φ ↦ by
      rw [toDistributionLM_fourier_radialSigmaTemperedCLM hk_odd hk_ge (hS.mono hb) hμ_hat,
        radialDualDist_apply_subtype_of_zero_notMem k hS h0S hb]⟩, ?_⟩
  rintro σ' ⟨hσ', -⟩; refine TemperedDistribution.toDistributionLM_injective ?_; ext φ
  rw [hσ' φ, toDistributionLM_radialSigmaTemperedCLM k (hΛ.mono ha) hμ,
    radialSigmaDist_apply_subtype_of_zero_notMem hΛ h0Λ ha]

/-- Origin-free distributional support bound: when `0 ∉ Λ`,
`dsupport (radialSigmaTemperedCLM k μ) ⊆ {± ‖x‖ : x ∈ Λ}`. -/
theorem dsupport_radialSigmaTemperedCLM_subset_of_zero_notMem (k : ℕ)
    {Λ : Set (EuclideanSpace ℝ (Fin k))} (hΛ : IsLocallyFiniteSet Λ)
    (h0Λ : (0 : EuclideanSpace ℝ (Fin k)) ∉ Λ) {a : EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : Function.support a ⊆ Λ) {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a (hΛ.mono ha)) :
    Distribution.dsupport (radialSigmaTemperedCLM k μ) ⊆
      {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖} := by
  rw [TemperedDistribution.dsupport_eq_dsupport_toDistributionLM,
    toDistributionLM_radialSigmaTemperedCLM k (hΛ.mono ha) hμ]
  exact dsupport_radialSigmaDist_subset_of_zero_notMem (hΛ.mono ha) hΛ ha h0Λ

/-- Origin-free distributional support bound in odd dimensions `k ≥ 3`: when `0 ∉ S`,
`dsupport (𝓕 (radialSigmaTemperedCLM k μ)) ⊆ {± ‖s‖ : s ∈ S}`. -/
theorem dsupport_fourier_radialSigmaTemperedCLM_subset_of_zero_notMem {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsLocallyFiniteSet S)
    (h0S : (0 : EuclideanSpace ℝ (Fin k)) ∉ S) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : Function.support b ⊆ S) {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b (hS.mono hb)) :
    Distribution.dsupport (𝓕 (radialSigmaTemperedCLM k μ) : 𝓢'(ℝ, ℂ)) ⊆
      {t : ℝ | ∃ s ∈ S, t = ‖s‖ ∨ t = -‖s‖} := by
  rw [TemperedDistribution.dsupport_eq_dsupport_toDistributionLM,
    toDistributionLM_fourier_radialSigmaTemperedCLM hk_odd hk_ge (hS.mono hb) hμ_hat]
  exact dsupport_radialDualDist_subset_of_zero_notMem k (hS.mono hb) hS hb h0S

/-- The distributional support of `radialSigmaTemperedCLM k μ` is locally finite in `ℝ` whenever
`μ` restricts to an atomic distribution of locally finite support. -/
theorem isLocallyFiniteSet_dsupport_radialSigmaTemperedCLM (k : ℕ)
    {Λ : Set (EuclideanSpace ℝ (Fin k))} (hΛ : IsLocallyFiniteSet Λ)
    {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : Function.support a ⊆ Λ)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a (hΛ.mono ha)) :
    IsLocallyFiniteSet (Distribution.dsupport (radialSigmaTemperedCLM k μ)) :=
  (isLocallyFiniteSet_insert_zero_radialPM hΛ).mono
    (dsupport_radialSigmaTemperedCLM_subset k hΛ ha hμ)

/-- In odd dimensions `k ≥ 3`, `dsupport (𝓕 (radialSigmaTemperedCLM k μ))` is locally finite in `ℝ`
whenever `𝓕 μ` restricts to an atomic distribution of locally finite support. -/
theorem isLocallyFiniteSet_dsupport_fourier_radialSigmaTemperedCLM {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsLocallyFiniteSet S)
    {b : EuclideanSpace ℝ (Fin k) → ℂ} (hb : Function.support b ⊆ S)
    {μ : 𝓢'(EuclideanSpace ℝ (Fin k), ℂ)}
    (hμ_hat : TemperedDistribution.toDistributionLM (𝓕 μ) = atomicDistribution b (hS.mono hb)) :
    IsLocallyFiniteSet (Distribution.dsupport (𝓕 (radialSigmaTemperedCLM k μ) : 𝓢'(ℝ, ℂ))) :=
  (isLocallyFiniteSet_insert_zero_radialPM hS).mono
    (dsupport_fourier_radialSigmaTemperedCLM_subset hk_odd hk_ge hS hb hμ_hat)

end OriginFreeRadialPoisson

/-! ### 5. Modulated-Shifted Integer Lattice Corollary -/

section ModulatedShiftedRadialPoisson

/-- Classical test-function evaluation of `radialSigmaTemperedCLM k (modulatedShiftedComb η ξ)` as
an unguarded `ℤ^k` series when `η ∉ ℤ^k`. -/
theorem toDistributionLM_radialSigmaTemperedCLM_modulatedShiftedComb_apply {k : ℕ}
    {η : EuclideanSpace ℝ (Fin k)} (hη : η ∉ intLatticeRange k)
    (ξ : EuclideanSpace ℝ (Fin k)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TemperedDistribution.toDistributionLM
        (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ)) φ =
      ∑' m : Fin k → ℤ,
        (Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) /
          (‖MeasureTheory.intLatticePoint m + η‖ : ℂ)) *
          ((φ ‖MeasureTheory.intLatticePoint m + η‖ : ℂ) -
            (φ (-‖MeasureTheory.intLatticePoint m + η‖) : ℂ)) := by
  rw [toDistributionLM_radialSigmaTemperedCLM k (isLocallyFiniteSet_modulatedShiftedWeight η ξ)
      (toDistributionLM_modulatedShiftedComb η ξ),
    radialSigmaDist_modulatedShiftedWeight_apply,
    modulatedShiftedWeight_apply_zero_of_notMem hη ξ, mul_zero, zero_mul, zero_add]
  exact tsum_congr fun m ↦ ite_eq_right (intLatticePoint_add_ne_zero_of_notMem hη m)

/-- Classical test-function evaluation of
`𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ))` in odd dimensions `k ≥ 3` as an unguarded
`ℤ^k` series when `ξ ∉ ℤ^k`. -/
theorem toDistributionLM_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_apply {k : ℕ}
    (hk_odd : Odd k) (hk_ge : 3 ≤ k) (η : EuclideanSpace ℝ (Fin k))
    {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ∉ intLatticeRange k) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TemperedDistribution.toDistributionLM
        (𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ))) φ =
      -Complex.I * Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) *
        ∑' m : Fin k → ℤ,
          (Complex.exp (-2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, η⟫ : ℂ)) /
            (‖MeasureTheory.intLatticePoint m + ξ‖ : ℂ) ^ (k - 2)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (‖MeasureTheory.intLatticePoint m + ξ‖ : ℂ) ^ j *
                ((-1 : ℂ) ^ j * complexDeltaDeriv ‖MeasureTheory.intLatticePoint m + ξ‖ j φ -
                  complexDeltaDeriv (-‖MeasureTheory.intLatticePoint m + ξ‖) j φ) := by
  let c : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ))
  have hc_supp : IsLocallyFiniteSet (Function.support (c • modulatedShiftedWeight ξ (-η))) :=
    (isLocallyFiniteSet_modulatedShiftedWeight ξ (-η)).mono (Function.support_const_smul_subset _ _)
  rw [toDistributionLM_fourier_radialSigmaTemperedCLM hk_odd hk_ge hc_supp
      (toDistributionLM_fourier_modulatedShiftedComb η ξ),
    radialDualDist_const_smul k c (modulatedShiftedWeight ξ (-η))
      (isLocallyFiniteSet_modulatedShiftedWeight ξ (-η)),
    smul_apply, smul_eq_mul, radialDualDist_modulatedShiftedWeight_apply,
    modulatedShiftedWeight_apply_zero_of_notMem hξ (-η)]
  simp only [c, mul_zero, zero_mul, zero_sub, mul_neg]
  rw [← neg_mul, ← mul_assoc,
    show -(Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ))) * Complex.I =
      -Complex.I * Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) by ring]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [ite_eq_right (intLatticePoint_add_ne_zero_of_notMem hξ m), inner_neg_right,
    Complex.ofReal_neg]
  congr 3; ring

/-- Modulated-shifted integer lattice radial Poisson summation formula in odd dimensions `k ≥ 3`
for any two off-lattice vectors `η, ξ ∈ ℝ^k \ ℤ^k`. -/
theorem existsUnique_tempered_shiftedLattice_radialSigma_fourier {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) {η ξ : EuclideanSpace ℝ (Fin k)}
    (hη : η ∉ intLatticeRange k) (hξ : ξ ∉ intLatticeRange k) :
    ∃! σ : 𝓢'(ℝ, ℂ),
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), TemperedDistribution.toDistributionLM σ φ =
        ∑' m : Fin k → ℤ,
          (Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) /
            (‖MeasureTheory.intLatticePoint m + η‖ : ℂ)) *
            ((φ ‖MeasureTheory.intLatticePoint m + η‖ : ℂ) -
              (φ (-‖MeasureTheory.intLatticePoint m + η‖) : ℂ))) ∧
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), TemperedDistribution.toDistributionLM (𝓕 σ) φ =
        -Complex.I * Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) *
          ∑' m : Fin k → ℤ,
            (Complex.exp (-2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, η⟫ : ℂ)) /
              (‖MeasureTheory.intLatticePoint m + ξ‖ : ℂ) ^ (k - 2)) *
              ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
                (betaCoeff j k : ℂ) * (‖MeasureTheory.intLatticePoint m + ξ‖ : ℂ) ^ j *
                  ((-1 : ℂ) ^ j * complexDeltaDeriv ‖MeasureTheory.intLatticePoint m + ξ‖ j φ -
                    complexDeltaDeriv (-‖MeasureTheory.intLatticePoint m + ξ‖) j φ)) := by
  refine ⟨radialSigmaTemperedCLM k (modulatedShiftedComb η ξ),
    ⟨toDistributionLM_radialSigmaTemperedCLM_modulatedShiftedComb_apply hη ξ,
      toDistributionLM_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_apply hk_odd hk_ge η
        hξ⟩, ?_⟩
  rintro σ' ⟨hσ', -⟩; refine TemperedDistribution.toDistributionLM_injective ?_; ext φ
  exact (hσ' φ).trans
    (toDistributionLM_radialSigmaTemperedCLM_modulatedShiftedComb_apply hη ξ φ).symm

end ModulatedShiftedRadialPoisson

/-! ### 6. Distributional Continuity and Limits as `(η, ξ) → (0, 0)` -/

section ModulatedShiftedContinuity

private lemma summable_one_add_norm_intLatticePoint_pow_inv_aux (k : ℕ) :
    Summable fun m : Fin k → ℤ ↦ ((1 + ‖MeasureTheory.intLatticePoint m‖) ^ (k + 1))⁻¹ := by
  let b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := EuclideanSpace.basisFun (Fin k) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range b.toBasis)
  let e : (Fin k → ℤ) ≃ₗ[ℤ] L := (b.toBasis.restrictScalars ℤ).equivFun.symm
  have hrank : Module.finrank ℤ L = k := by
    rw [Module.finrank_eq_card_basis (b.toBasis.restrictScalars ℤ), Fintype.card_fin]
  have hlat : Summable fun ℓ : L ↦ ((1 + ‖(ℓ : EuclideanSpace ℝ (Fin k))‖) ^ (k + 1))⁻¹ :=
    ZLattice.summable_one_add_norm_pow_inv L (r := k + 1) (by omega)
  refine (e.toEquiv.summable_iff.mpr hlat).congr fun m ↦ ?_
  have hcoe : ((e m : L) : EuclideanSpace ℝ (Fin k)) = MeasureTheory.intLatticePoint m := by
    ext i
    have hrepr : b.repr ((e m : L) : EuclideanSpace ℝ (Fin k)) i = m i := by
      dsimp only [e]
      rw [← b.coe_toBasis_repr_apply, ← b.toBasis.restrictScalars_repr_apply ℤ,
        ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      simp
    simpa [b] using hrepr
  dsimp only [Function.comp_def, LinearEquiv.coe_toEquiv]; rw [hcoe]

private lemma norm_exp_two_pi_I_mul_ofReal_aux (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Joint continuity of the modulated-shifted integer lattice Dirac comb
`(η, ξ) ↦ modulatedShiftedComb η ξ` into `𝓢'(ℝ^k, ℂ)`. -/
theorem continuous_modulatedShiftedComb (k : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      modulatedShiftedComb p.1 p.2 := by
  refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ ?_
  rw [continuous_iff_continuousAt]; intro p₀
  let R : ℝ := ‖p₀.1‖ + 1
  let U : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) := {p | ‖p.1‖ < R}
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hp₀ : p₀ ∈ U := by change ‖p₀.1‖ < ‖p₀.1‖ + 1; linarith
  let r : ℕ := k + 1
  let s : Finset (ℕ × ℕ) := Finset.Iic (r, 0)
  let P : ℝ := (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin k)) ℂ)) φ
  let u : (Fin k → ℤ) → ℝ := fun m ↦
    ((2 * (1 + R)) ^ r * P) * ((1 + ‖MeasureTheory.intLatticePoint m‖) ^ r)⁻¹
  have hu : Summable u := (summable_one_add_norm_intLatticePoint_pow_inv_aux k).mul_left _
  let term : (Fin k → ℤ) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℂ := fun m p ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, p.2⟫ : ℂ)) *
      φ (MeasureTheory.intLatticePoint m + p.1)
  have hterm_cont : ∀ m : Fin k → ℤ, ContinuousOn (term m) U := fun m ↦
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_snd)))).mul
      (φ.continuous.comp (continuous_const.add continuous_fst))).continuousOn
  have hdom : ∀ (m : Fin k → ℤ) (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)),
      p ∈ U → ‖term m p‖ ≤ u m := by
    intro m p hp
    have hpR : ‖p.1‖ ≤ R := le_of_lt hp
    dsimp only [term, u]; rw [norm_mul, norm_exp_two_pi_I_mul_ofReal_aux, one_mul]
    set x : EuclideanSpace ℝ (Fin k) := MeasureTheory.intLatticePoint m
    have hpeetre : 1 + ‖x‖ ≤ (1 + R) * (1 + ‖x + p.1‖) := by
      have htri := norm_sub_le (x + p.1) p.1
      rw [add_sub_cancel_right] at htri
      nlinarith [norm_nonneg p.1, norm_nonneg (x + p.1)]
    have hdecay : (1 + ‖x + p.1‖) ^ r * ‖φ (x + p.1)‖ ≤ 2 ^ r * P := by
      have hfam : schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin k)) ℂ =
          fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2 :=
        funext fun ⟨a, b⟩ ↦ SchwartzMap.schwartzSeminormFamily_apply _ _ _ a b
      simpa [s, P, hfam] using
        φ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r, 0)) (k := r) (n := 0)
          le_rfl le_rfl (x + p.1)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ r)]
    calc ‖φ (x + p.1)‖ * (1 + ‖x‖) ^ r
        ≤ ‖φ (x + p.1)‖ * ((1 + R) ^ r * (1 + ‖x + p.1‖) ^ r) := by rw [← mul_pow]; gcongr
      _ = (1 + R) ^ r * ((1 + ‖x + p.1‖) ^ r * ‖φ (x + p.1)‖) := by ring
      _ ≤ (1 + R) ^ r * (2 ^ r * P) := by gcongr
      _ = (2 * (1 + R)) ^ r * P := by rw [mul_pow]; ring
  exact ((continuousOn_tsum hterm_cont hu hdom).congr
    fun p _ ↦ modulatedShiftedComb_apply p.1 p.2 φ).continuousAt (hU_open.mem_nhds hp₀)

/-- Joint continuity of `(η, ξ) ↦ radialSigmaTemperedCLM k (modulatedShiftedComb η ξ)`. -/
theorem continuous_radialSigmaTemperedCLM_modulatedShiftedComb (k : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2) :=
  (radialSigmaTemperedCLM k).continuous.comp (continuous_modulatedShiftedComb k)

/-- Joint continuity of `(η, ξ) ↦ 𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ))`. -/
theorem continuous_fourier_radialSigmaTemperedCLM_modulatedShiftedComb (k : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2)) :=
  FourierTransform.continuous_fourier.comp
    (continuous_radialSigmaTemperedCLM_modulatedShiftedComb k)

/-- Distributional limit `modulatedShiftedComb η ξ → modulatedShiftedComb 0 0` at `(0, 0)`. -/
theorem tendsto_modulatedShiftedComb_zero_zero (k : ℕ) :
    Tendsto
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ modulatedShiftedComb p.1 p.2)
      (𝓝 (0, 0)) (𝓝 (modulatedShiftedComb 0 0)) :=
  (continuous_modulatedShiftedComb k).continuousAt.tendsto

/-- Distributional limit of `radialSigmaTemperedCLM k (modulatedShiftedComb η ξ)` at `(0, 0)`. -/
theorem tendsto_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero (k : ℕ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2))
      (𝓝 (0, 0)) (𝓝 (radialSigmaTemperedCLM k (modulatedShiftedComb 0 0))) :=
  (continuous_radialSigmaTemperedCLM_modulatedShiftedComb k).continuousAt.tendsto

/-- Distributional limit of `𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ))` at `(0, 0)`.
-/
theorem tendsto_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero (k : ℕ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2)))
      (𝓝 (0, 0)) (𝓝 (𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb 0 0)))) :=
  (continuous_fourier_radialSigmaTemperedCLM_modulatedShiftedComb k).continuousAt.tendsto

end ModulatedShiftedContinuity

/-! ### 7. Intended-Domain Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Constant half-shift vector `(1/2, …, 1/2)` in `EuclideanSpace ℝ (Fin k)`. -/
def halfShiftVec (k : ℕ) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ : Fin k ↦ (1 / 2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2002_02324.halfShiftVec`. -/
theorem halfShiftVec_def (k : ℕ) :
    halfShiftVec k = WithLp.toLp 2 (fun _ : Fin k ↦ (1 / 2 : ℝ)) := by rw [halfShiftVec]

@[simp, grind =]
theorem halfShiftVec_apply {k : ℕ} (i : Fin k) : halfShiftVec k i = (1 / 2 : ℝ) := by
  rw [halfShiftVec_def]

/-- Euclidean norm of `halfShiftVec k`: `‖halfShiftVec k‖ = √k / 2`. -/
theorem norm_halfShiftVec (k : ℕ) : ‖halfShiftVec k‖ = Real.sqrt k / 2 := by
  have hsq : ‖halfShiftVec k‖ ^ 2 = (Real.sqrt k / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [halfShiftVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Constant modulation vector `(1/(4k), …, 1/(4k))` in `EuclideanSpace ℝ (Fin k)`. -/
def quarterInvDimVec (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun _ : Fin k ↦ (1 / (4 * (k : ℝ)) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2002_02324.quarterInvDimVec`. -/
theorem quarterInvDimVec_def (k : ℕ) :
    quarterInvDimVec k = WithLp.toLp 2 (fun _ : Fin k ↦ (1 / (4 * (k : ℝ)) : ℝ)) := by
  rw [quarterInvDimVec]

@[simp, grind =]
theorem quarterInvDimVec_apply {k : ℕ} (i : Fin k) :
    quarterInvDimVec k i = (1 / (4 * (k : ℝ)) : ℝ) := by rw [quarterInvDimVec_def]

/-- For every dimension `k ≥ 1`, `halfShiftVec k` lies outside the integer lattice `ℤ^k`. -/
theorem halfShiftVec_notMem_intLatticeRange {k : ℕ} (hk : 1 ≤ k) :
    halfShiftVec k ∉ intLatticeRange k := by
  intro hmem; obtain ⟨m, hm⟩ := mem_intLatticeRange.mp hmem
  let i₀ : Fin k := ⟨0, hk⟩
  have hcoord : (m i₀ : ℝ) = 1 / 2 := by
    simpa [halfShiftVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i₀) hm
  have hint : (2 * m i₀ : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m i₀ : ℝ) = 1)
  omega

/-- For every dimension `k ≥ 1`, `quarterInvDimVec k` lies outside the integer lattice `ℤ^k`. -/
theorem quarterInvDimVec_notMem_intLatticeRange {k : ℕ} (hk : 1 ≤ k) :
    quarterInvDimVec k ∉ intLatticeRange k := by
  intro hmem; obtain ⟨m, hm⟩ := mem_intLatticeRange.mp hmem
  let i₀ : Fin k := ⟨0, hk⟩
  have hcoord : (m i₀ : ℝ) = 1 / (4 * (k : ℝ)) := by
    simpa [quarterInvDimVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i₀) hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hpos : (0 : ℝ) < (m i₀ : ℝ) := by rw [hcoord]; positivity
  have hlt1 : (m i₀ : ℝ) < 1 := by
    rw [hcoord, div_lt_one (by positivity)]
    linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have hm_pos : 0 < m i₀ := by exact_mod_cast hpos
  have hm_lt : m i₀ < 1 := by exact_mod_cast hlt1
  omega

private lemma norm_intLatticePoint_add_halfShiftVec_of_mem {k : ℕ} {m : Fin k → ℤ}
    (hm : ∀ i : Fin k, m i = 0 ∨ m i = -1) :
    ‖MeasureTheory.intLatticePoint m + halfShiftVec k‖ = Real.sqrt k / 2 := by
  have hsq : ‖MeasureTheory.intLatticePoint m + halfShiftVec k‖ ^ 2 = (Real.sqrt k / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hterm : ∀ i : Fin k,
        ((MeasureTheory.intLatticePoint m + halfShiftVec k) i) ^ 2 = (1 / 4 : ℝ) := fun i ↦ by
      simp only [PiLp.add_apply, MeasureTheory.intLatticePoint_apply, halfShiftVec_apply]
      rcases hm i with hi | hi <;> rw [hi] <;> norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_sq_intLatticePoint_add_halfShiftVec_ge_of_not_forall {k : ℕ}
    {m : Fin k → ℤ} (hm : ¬ ∀ i : Fin k, m i = 0 ∨ m i = -1) :
    (k : ℝ) / 4 + 2 ≤ ‖MeasureTheory.intLatticePoint m + halfShiftVec k‖ ^ 2 := by
  push Not at hm; obtain ⟨i₀, hi₀, hi₁⟩ := hm
  have h_all : ∀ j : Fin k,
      (1 / 4 : ℝ) ≤ ((MeasureTheory.intLatticePoint m + halfShiftVec k) j) ^ 2 := fun j ↦ by
    simp only [PiLp.add_apply, MeasureTheory.intLatticePoint_apply, halfShiftVec_apply]
    have hodd : (1 : ℤ) ≤ (2 * m j + 1) ^ 2 := by
      have hpos : 0 < (2 * m j + 1) ^ 2 := sq_pos_of_ne_zero (by omega)
      omega
    linarith [show (1 : ℝ) ≤ (2 * (m j : ℝ) + 1) ^ 2 by exact_mod_cast hodd]
  have h_i₀ : (9 / 4 : ℝ) ≤ ((MeasureTheory.intLatticePoint m + halfShiftVec k) i₀) ^ 2 := by
    simp only [PiLp.add_apply, MeasureTheory.intLatticePoint_apply, halfShiftVec_apply]
    have h9 : (9 : ℤ) ≤ (2 * m i₀ + 1) ^ 2 := by
      rcases le_or_gt (m i₀) (-2) with hle | hgt
      · nlinarith
      · have hge1 : 1 ≤ m i₀ := by omega
        nlinarith
    linarith [show (9 : ℝ) ≤ (2 * (m i₀ : ℝ) + 1) ^ 2 by exact_mod_cast h9]
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have herase : ((k - 1 : ℕ) : ℝ) * (1 / 4) ≤
      ∑ j ∈ Finset.univ.erase i₀,
        ((MeasureTheory.intLatticePoint m + halfShiftVec k) j) ^ 2 := by
    have hcard : (Finset.univ.erase i₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    calc ((k - 1 : ℕ) : ℝ) * (1 / 4)
        = ∑ _j ∈ Finset.univ.erase i₀, (1 / 4 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀,
          ((MeasureTheory.intLatticePoint m + halfShiftVec k) j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ h_all j
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (Fin.pos i₀), Nat.cast_one]
  rw [hcast] at herase; linarith

/-- Intended-domain joint non-vacuity witness: for every dimension `k ≥ 1`, the radial projection
`radialSigmaTemperedCLM k (modulatedShiftedComb (halfShiftVec k) (quarterInvDimVec k))` is a
genuinely nonzero tempered distribution in `𝓢'(ℝ, ℂ)`. -/
theorem radialSigmaTemperedCLM_modulatedShiftedComb_halfShiftVec_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    radialSigmaTemperedCLM k (modulatedShiftedComb (halfShiftVec k) (quarterInvDimVec k)) ≠ 0 := by
  intro hzero
  set η : EuclideanSpace ℝ (Fin k) := halfShiftVec k
  set ξ : EuclideanSpace ℝ (Fin k) := quarterInvDimVec k
  have hη : η ∉ intLatticeRange k := halfShiftVec_notMem_intLatticeRange hk
  let r₀ : ℝ := Real.sqrt k / 2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr₀_pos : 0 < r₀ := div_pos (Real.sqrt_pos.mpr hk_pos) two_pos
  have hr₀_sq : r₀ ^ 2 = (k : ℝ) / 4 := by
    dsimp only [r₀]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
  let r₁ : ℝ := Real.sqrt (r₀ ^ 2 + 2)
  have hr₀_lt_r₁ : r₀ < r₁ := by
    rw [← Real.sqrt_sq hr₀_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  let δ : ℝ := min (r₀ / 2) ((r₁ - r₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (half_pos (sub_pos.mpr hr₀_lt_r₁))
  let ρ : ContDiffBump r₀ := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, fun _ _ ↦ trivial⟩
  have hφ_tsupp : tsupport (φ : ℝ → ℝ) = Metric.closedBall r₀ δ := ρ.tsupport_eq
  have hφ_r₀ : φ r₀ = 1 :=
    ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ_pos).le)
  have hφ_neg : ∀ m : Fin k → ℤ, φ (-‖MeasureTheory.intLatticePoint m + η‖) = 0 := fun m ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    rw [hφ_tsupp, Metric.mem_closedBall, Real.dist_eq] at hmem
    linarith [(abs_le.mp hmem).1, min_le_left (r₀ / 2) ((r₁ - r₀) / 2),
      norm_nonneg (MeasureTheory.intLatticePoint m + η)]
  let B : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ ({0, -1} : Finset ℤ)
  have hmem_B : ∀ m : Fin k → ℤ, m ∈ B ↔ ∀ i : Fin k, m i = 0 ∨ m i = -1 := fun m ↦ by
    simp [B, Fintype.mem_piFinset]
  have hφ_out : ∀ m : Fin k → ℤ, m ∉ B → φ ‖MeasureTheory.intLatticePoint m + η‖ = 0 :=
    fun m hm ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      rw [hφ_tsupp, Metric.mem_closedBall, Real.dist_eq] at hmem
      have hsq_ge := norm_sq_intLatticePoint_add_halfShiftVec_ge_of_not_forall
        ((hmem_B m).not.mp hm)
      have hr₁_le : r₁ ≤ ‖MeasureTheory.intLatticePoint m + η‖ := by
        dsimp only [r₁]; rw [hr₀_sq]; exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq_ge⟩
      linarith [(abs_le.mp hmem).2, min_le_right (r₀ / 2) ((r₁ - r₀) / 2)]
  have heval_zero : TemperedDistribution.toDistributionLM
      (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ)) φ = 0 := by
    rw [hzero, map_zero, zero_apply]
  rw [toDistributionLM_radialSigmaTemperedCLM_modulatedShiftedComb_apply hη ξ φ,
    tsum_eq_sum (s := B) (fun m hm ↦ by simp [hφ_out m hm, hφ_neg m])] at heval_zero
  let w : ℤ → ℂ := fun a ↦ Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (1 / (4 * (k : ℂ)))))
  have hfactor : ∀ m : Fin k → ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) =
        ∏ i : Fin k, w (m i) := fun m ↦ by
    have hinner : ⟪MeasureTheory.intLatticePoint m, ξ⟫ =
        ∑ i : Fin k, (m i : ℝ) * (1 / (4 * (k : ℝ))) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ξ, quarterInvDimVec_apply, mul_comm]
    rw [hinner, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [w]; push_cast; ring
  have hsum_eval :
      (∑ m ∈ B,
        (Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) /
          (‖MeasureTheory.intLatticePoint m + η‖ : ℂ)) *
          ((φ ‖MeasureTheory.intLatticePoint m + η‖ : ℂ) -
            (φ (-‖MeasureTheory.intLatticePoint m + η‖) : ℂ))) =
      (1 / (r₀ : ℂ)) * (w 0 + w (-1)) ^ k := by
    trans (1 / (r₀ : ℂ)) * ∑ m ∈ B, ∏ i : Fin k, w (m i)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hnorm := norm_intLatticePoint_add_halfShiftVec_of_mem ((hmem_B m).mp hm)
      rw [hφ_neg m, show η = halfShiftVec k from rfl, hnorm,
        show (Real.sqrt k / 2 : ℝ) = r₀ from rfl, hφ_r₀, hfactor m]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_one]; ring
    · rw [← Finset.sum_pow', Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  rw [hsum_eval] at heval_zero
  have hw_ne : w 0 + w (-1) ≠ 0 := by
    intro hw0
    let θ : ℝ := -(Real.pi / (2 * (k : ℝ)))
    have hw_neg1 : w (-1) = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [w, θ]; congr 1
      have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
      push_cast; field_simp [hk_ne]; ring
    have hcos_nn : 0 ≤ Real.cos θ := by
      refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
      · dsimp only [θ]; rw [neg_le_neg_iff]
        exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos
          (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
      · dsimp only [θ]
        linarith [neg_nonpos.mpr (div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * k)),
          Real.pi_pos]
    have hre : 0 < (w 0 + w (-1)).re := by
      have hw_zero : w 0 = 1 := by simp [w]
      rw [hw_zero, hw_neg1, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]; linarith
    rw [hw0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  exact mul_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hr₀_pos.ne'))
    (pow_ne_zero k hw_ne) heval_zero

/-- For every dimension `k ≥ 1`, the one-dimensional Fourier transform
`𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb (halfShiftVec k) (quarterInvDimVec k)))` is
nonzero in `𝓢'(ℝ, ℂ)`. -/
theorem fourier_radialSigmaTemperedCLM_modulatedShiftedComb_halfShiftVec_ne_zero {k : ℕ}
    (hk : 1 ≤ k) :
    𝓕 (radialSigmaTemperedCLM k
      (modulatedShiftedComb (halfShiftVec k) (quarterInvDimVec k))) ≠ 0 := by
  intro h0
  have hinv := congrArg (𝓕⁻ · : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) h0
  rw [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] at hinv
  exact radialSigmaTemperedCLM_modulatedShiftedComb_halfShiftVec_ne_zero hk hinv

end Witnesses

end Papers.arxiv_2002_02324

end
