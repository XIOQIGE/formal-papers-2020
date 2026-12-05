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

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Papers.arxiv_2002_02324.Defs

import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Locally Finite Pure Point Distributions and Modulated Lattice Combs

Distribution-theoretic infrastructure on $\mathbb{R}^k$ and $\mathbb{R}$ for Nir Lev and Gilad
Reti, *Poisson summation formulas involving the sum-of-squares function* (`arXiv:2002.02324v2`):

1. Locally finite subsets `Papers.arxiv_2002_02324.IsLocallyFiniteSet` (sets whose intersection
   with every compact set is finite), closed-ball characterizations and closedness in proper metric
   spaces, local finiteness of radial norm projections $\{\pm |x| : x \in \Lambda\}$ on
   $\mathbb{R}$, and local finiteness of shifted integer lattices
   $\mathbb{Z}^k + \eta \subseteq \mathbb{R}^k$.
2. Shifted one-dimensional tempered and classical Dirac derivatives
   `Papers.arxiv_2002_02324.temperedDeltaDeriv` and `Papers.arxiv_2002_02324.complexDeltaDeriv`,
   their evaluation via `iteratedDeriv`, their agreement under
   `TemperedDistribution.toDistributionLM`, and compactly supported test-function witnesses on
   $(-1/2, 1/2)$ separating higher Dirac derivatives at the origin from $\delta'_0$.
3. Locally finite pure point classical distributions `Papers.arxiv_2002_02324.atomicDistribution` on
   real normed spaces, the evaluation bridge from tempered distributions on compactly supported
   complex Schwartz functions, and the one-dimensional radial distributions
   `Papers.arxiv_2002_02324.radialSigmaDist` and `Papers.arxiv_2002_02324.radialDualDist` together
   with their origin-free specializations and distributional support bounds.
4. Modulated-shifted integer lattice combs `Papers.arxiv_2002_02324.modulatedShiftedComb`
   ($\mu_{(\eta, \xi)}$) in $\mathcal{S}'(\mathbb{R}^k)$, multidimensional twisted-shifted Poisson
   summation duality
   $\widehat{\mu}_{(\eta, \xi)} = e^{-2\pi i \langle \eta, \xi \rangle} \mu_{(\xi, -\eta)}$, and
   the classical restriction bridge to `Papers.arxiv_2002_02324.atomicDistribution` with weight
   `Papers.arxiv_2002_02324.modulatedShiftedWeight`.

## Main declarations

- `Papers.arxiv_2002_02324.IsLocallyFiniteSet`: locally finite subsets of a topological space, with
  `Papers.arxiv_2002_02324.isLocallyFiniteSet_iff_inter_closedBall_finite`,
  `Papers.arxiv_2002_02324.IsLocallyFiniteSet.isClosed`,
  `Papers.arxiv_2002_02324.isLocallyFiniteSet_radialPM`,
  `Papers.arxiv_2002_02324.isLocallyFiniteSet_insert_zero_radialPM`, and
  `Papers.arxiv_2002_02324.isLocallyFiniteSet_range_intLatticePoint_add`.
- `Papers.arxiv_2002_02324.temperedDeltaDeriv`, `Papers.arxiv_2002_02324.complexDeltaDeriv`:
  shifted one-dimensional tempered and classical Dirac derivatives $\delta_a^{(j)}$, with
  `Papers.arxiv_2002_02324.toDistributionLM_temperedDeltaDeriv` and
  `Papers.arxiv_2002_02324.exists_testFunction_tsupport_Ioo_iteratedDeriv_zero`.
- `Papers.arxiv_2002_02324.atomicDistribution`, `Papers.arxiv_2002_02324.radialSigmaDist`,
  `Papers.arxiv_2002_02324.radialDualDist`: locally finite pure point classical distributions and
  radial image and dual distributions, with `Papers.arxiv_2002_02324.smul_atomicDistribution`,
  `Papers.arxiv_2002_02324.apply_eq_tsum_of_toDistributionLM_eq_atomic`,
  `Papers.arxiv_2002_02324.radialSigmaDist_const_smul`,
  `Papers.arxiv_2002_02324.dsupport_radialSigmaDist_subset`,
  `Papers.arxiv_2002_02324.dsupport_radialSigmaDist_subset_of_zero_notMem`,
  `Papers.arxiv_2002_02324.radialDualDist_const_smul`,
  `Papers.arxiv_2002_02324.dsupport_radialDualDist_subset`, and
  `Papers.arxiv_2002_02324.dsupport_radialDualDist_subset_of_zero_notMem`.
- `Papers.arxiv_2002_02324.intLatticeRange`, `Papers.arxiv_2002_02324.modulatedShiftedComb`,
  `Papers.arxiv_2002_02324.modulatedShiftedWeight`: the integer lattice
  $\mathbb{Z}^k \subseteq \mathbb{R}^k$, the modulated-shifted Dirac comb $\mu_{(\eta, \xi)}$,
  multidimensional Poisson duality `Papers.arxiv_2002_02324.fourier_modulatedShiftedComb` and
  `Papers.arxiv_2002_02324.fourier_modulatedShiftedComb_zero_zero`, the atomic restriction
  identities `Papers.arxiv_2002_02324.toDistributionLM_modulatedShiftedComb` and
  `Papers.arxiv_2002_02324.toDistributionLM_fourier_modulatedShiftedComb`, and lattice radial
  evaluations `Papers.arxiv_2002_02324.radialSigmaDist_modulatedShiftedWeight_apply` and
  `Papers.arxiv_2002_02324.radialDualDist_modulatedShiftedWeight_apply`.

## Source correspondence

`main.tex` (`arXiv:2002.02324v2`):
- Section 1, Theorem 2.3: `IsLocallyFiniteSet`,
  `isLocallyFiniteSet_iff_inter_closedBall_finite`, `IsLocallyFiniteSet.isClosed`,
  `isLocallyFiniteSet_radialPM`, `isLocallyFiniteSet_insert_zero_radialPM`,
  `isLocallyFiniteSet_range_intLatticePoint_add`.
- Eqs. (2.1), (2.5), (5.7): `temperedDeltaDeriv`, `complexDeltaDeriv`,
  `toDistributionLM_temperedDeltaDeriv`, `exists_testFunction_tsupport_Ioo_iteratedDeriv_zero`.
- Eqs. (2.6)–(2.7), (5.6)–(5.7): `atomicDistribution`, `smul_atomicDistribution`,
  `apply_eq_tsum_of_toDistributionLM_eq_atomic`, `radialSigmaDist`,
  `radialSigmaDist_apply_of_zero_eq_zero`, `radialSigmaDist_const_smul`,
  `dsupport_radialSigmaDist_subset`, `dsupport_radialSigmaDist_subset_of_zero_notMem`,
  `radialDualDist`, `radialDualDist_apply_of_zero_eq_zero`, `radialDualDist_const_smul`,
  `dsupport_radialDualDist_subset`, `dsupport_radialDualDist_subset_of_zero_notMem`.
- Corollary 2.4, Theorem 5.2: `intLatticeRange`, `modulatedShiftedComb`,
  `fourier_modulatedShiftedComb`, `fourier_modulatedShiftedComb_zero_zero`,
  `modulatedShiftedWeight`, `toDistributionLM_modulatedShiftedComb`,
  `toDistributionLM_fourier_modulatedShiftedComb`,
  `radialSigmaDist_modulatedShiftedWeight_apply`,
  `radialDualDist_modulatedShiftedWeight_apply`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2002_02324

/-! ### Locally finite subsets -/

section LocallyFiniteSet

/-- A subset `Λ` of a topological space `E` is locally finite if `Λ ∩ K` is finite for every
compact subset `K ⊆ E`. -/
def IsLocallyFiniteSet {E : Type*} [TopologicalSpace E] (Λ : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → (Λ ∩ K).Finite

/-- Definitional characterization of `Papers.arxiv_2002_02324.IsLocallyFiniteSet`. -/
theorem isLocallyFiniteSet_def {E : Type*} [TopologicalSpace E] (Λ : Set E) :
    IsLocallyFiniteSet Λ ↔ ∀ K : Set E, IsCompact K → (Λ ∩ K).Finite := by
  rw [IsLocallyFiniteSet]

/-- The empty set is locally finite in every topological space. -/
@[simp, grind .]
theorem isLocallyFiniteSet_empty {E : Type*} [TopologicalSpace E] :
    IsLocallyFiniteSet (∅ : Set E) :=
  fun K _ ↦ by simp

/-- Any subset of a locally finite set is locally finite. -/
theorem IsLocallyFiniteSet.mono {E : Type*} [TopologicalSpace E] {Λ₁ Λ₂ : Set E}
    (hΛ₂ : IsLocallyFiniteSet Λ₂) (hsub : Λ₁ ⊆ Λ₂) : IsLocallyFiniteSet Λ₁ :=
  fun K hK ↦ (hΛ₂ K hK).subset (Set.inter_subset_inter_left K hsub)

/-- The union of two locally finite sets is locally finite. -/
theorem IsLocallyFiniteSet.union {E : Type*} [TopologicalSpace E] {Λ₁ Λ₂ : Set E}
    (h₁ : IsLocallyFiniteSet Λ₁) (h₂ : IsLocallyFiniteSet Λ₂) :
    IsLocallyFiniteSet (Λ₁ ∪ Λ₂) :=
  fun K hK ↦ by
    rw [Set.union_inter_distrib_right]
    exact (h₁ K hK).union (h₂ K hK)

/-- Every finite subset of a topological space is locally finite. -/
theorem IsLocallyFiniteSet.of_finite {E : Type*} [TopologicalSpace E] {Λ : Set E} (h : Λ.Finite) :
    IsLocallyFiniteSet Λ :=
  fun _ _ ↦ h.subset Set.inter_subset_left

/-- Every singleton subset of a topological space is locally finite. -/
@[simp, grind .]
theorem isLocallyFiniteSet_singleton {E : Type*} [TopologicalSpace E] (x : E) :
    IsLocallyFiniteSet ({x} : Set E) :=
  IsLocallyFiniteSet.of_finite (Set.finite_singleton x)

/-- Inserting a single point into a locally finite set preserves local finiteness. -/
theorem IsLocallyFiniteSet.insert {E : Type*} [TopologicalSpace E] (x : E) {Λ : Set E}
    (hΛ : IsLocallyFiniteSet Λ) : IsLocallyFiniteSet (insert x Λ) := by
  rw [← Set.singleton_union]
  exact (isLocallyFiniteSet_singleton x).union hΛ

/-- In a proper pseudometric space with a distinguished origin, `Λ` is locally finite if and only
if `Λ ∩ closedBall 0 R` is finite for every radius `R : ℝ`. -/
theorem isLocallyFiniteSet_iff_inter_closedBall_finite {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] [Zero E] {Λ : Set E} :
    IsLocallyFiniteSet Λ ↔ ∀ R : ℝ, (Λ ∩ Metric.closedBall 0 R).Finite := by
  refine ⟨fun hΛ R ↦ hΛ _ (isCompact_closedBall 0 R), fun hball K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  exact (hball R).subset (Set.inter_subset_inter_right Λ hR)

/-- Every locally finite subset of a proper metric space is closed. -/
theorem IsLocallyFiniteSet.isClosed {E : Type*} [MetricSpace E] [ProperSpace E] {Λ : Set E}
    (hΛ : IsLocallyFiniteSet Λ) : IsClosed Λ := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hF : (Λ ∩ Metric.closedBall x 1).Finite := hΛ _ (isCompact_closedBall x 1)
  have hx_cl : x ∈ closure (Λ ∩ Metric.closedBall x 1) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro U hU
    obtain ⟨y, hyU_ball, hyΛ⟩ :=
      hx (U ∩ Metric.ball x 1) (Filter.inter_mem hU (Metric.ball_mem_nhds x one_pos))
    exact ⟨y, hyU_ball.1, hyΛ, Metric.ball_subset_closedBall hyU_ball.2⟩
  rw [hF.isClosed.closure_eq] at hx_cl
  exact hx_cl.1

/-- For any locally finite subset `Λ ⊆ ℝ^k`, the signed radial projection
`{t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖}` is locally finite in `ℝ`. -/
theorem isLocallyFiniteSet_radialPM {k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin k))}
    (hΛ : IsLocallyFiniteSet Λ) :
    IsLocallyFiniteSet {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖} := by
  rw [isLocallyFiniteSet_iff_inter_closedBall_finite]
  intro R
  have hS : (Λ ∩ Metric.closedBall 0 R).Finite :=
    isLocallyFiniteSet_iff_inter_closedBall_finite.mp hΛ R
  refine (((hS.image fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖).union
      (hS.image fun x : EuclideanSpace ℝ (Fin k) ↦ -‖x‖))).subset ?_
  rintro t ⟨⟨x, hxΛ, rfl | rfl⟩, htR⟩
  · refine Or.inl ⟨x, ⟨hxΛ, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at htR ⊢
    simpa [Real.norm_of_nonneg (norm_nonneg x)] using htR
  · refine Or.inr ⟨x, ⟨hxΛ, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at htR ⊢
    simpa [norm_neg, Real.norm_of_nonneg (norm_nonneg x)] using htR

/-- For any locally finite subset `Λ ⊆ ℝ^k`, inserting `0` into the signed radial projection
`{t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖}` yields a locally finite subset of `ℝ`. -/
theorem isLocallyFiniteSet_insert_zero_radialPM {k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin k))}
    (hΛ : IsLocallyFiniteSet Λ) :
    IsLocallyFiniteSet (insert (0 : ℝ) {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖}) :=
  (isLocallyFiniteSet_radialPM hΛ).insert 0

/-- For every dimension `k` and shift vector `η ∈ ℝ^k`, the shifted integer lattice
`{m + η : m ∈ ℤ^k}` is locally finite in `EuclideanSpace ℝ (Fin k)`. -/
theorem isLocallyFiniteSet_range_intLatticePoint_add (k : ℕ) (η : EuclideanSpace ℝ (Fin k)) :
    IsLocallyFiniteSet (Set.range fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η) := by
  rw [isLocallyFiniteSet_iff_inter_closedBall_finite]
  intro R
  let M : ℤ := ⌈max 0 (R + ‖η‖)⌉₊
  let box : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-M) M
  refine (box.finite_toSet.image
      (fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η)).subset ?_
  rintro y ⟨⟨m, rfl⟩, hyR⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hyR
  refine ⟨m, ?_, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hnorm_m : ‖MeasureTheory.intLatticePoint m‖ ≤ R + ‖η‖ := by
    have h := norm_sub_le (MeasureTheory.intLatticePoint m + η) η
    rw [add_sub_cancel_right] at h
    linarith
  have hi : |(m i : ℝ)| ≤ (M : ℝ) := by
    have hcoord : |(m i : ℝ)| ≤ ‖MeasureTheory.intLatticePoint m‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (MeasureTheory.intLatticePoint m) i
    have hle : R + ‖η‖ ≤ (M : ℝ) := by
      exact_mod_cast (le_max_right 0 (R + ‖η‖)).trans (Nat.le_ceil _)
    exact hcoord.trans (hnorm_m.trans hle)
  have hi_int : |m i| ≤ M := by exact_mod_cast hi
  exact abs_le.mp hi_int

end LocallyFiniteSet

/-! ### Shifted one-dimensional classical and tempered Dirac derivatives -/

section DeltaDeriv1D

/-- The `j`-th distributional derivative `(∂_1)^[j] δ_a` of the tempered Dirac delta distribution
at `a ∈ ℝ` in `𝓢'(ℝ, ℂ)`. -/
def temperedDeltaDeriv (a : ℝ) (j : ℕ) : 𝓢'(ℝ, ℂ) :=
  (LineDeriv.lineDerivOp (1 : ℝ))^[j] (TemperedDistribution.delta a)

/-- Definitional unfolding of `Papers.arxiv_2002_02324.temperedDeltaDeriv`. -/
theorem temperedDeltaDeriv_def (a : ℝ) (j : ℕ) :
    temperedDeltaDeriv a j =
      (LineDeriv.lineDerivOp (1 : ℝ))^[j] (TemperedDistribution.delta a) := by
  rw [temperedDeltaDeriv]

@[simp, grind =]
theorem temperedDeltaDeriv_zero (a : ℝ) :
    temperedDeltaDeriv a 0 = TemperedDistribution.delta a := by
  rw [temperedDeltaDeriv_def, Function.iterate_zero_apply]

/-- Successor step for `Papers.arxiv_2002_02324.temperedDeltaDeriv` via directional differentiation
along `1 : ℝ`. -/
theorem temperedDeltaDeriv_succ (a : ℝ) (j : ℕ) :
    temperedDeltaDeriv a (j + 1) = ∂_{(1 : ℝ)} (temperedDeltaDeriv a j) := by
  rw [temperedDeltaDeriv_def, temperedDeltaDeriv_def, Function.iterate_succ_apply']

@[simp, grind =]
theorem temperedDeltaDeriv_apply (a : ℝ) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    temperedDeltaDeriv a j φ = (-1 : ℂ) ^ j * iteratedDeriv j (φ : ℝ → ℂ) a := by
  induction j generalizing φ with
  | zero => simp
  | succ j ih =>
    rw [temperedDeltaDeriv_succ, TemperedDistribution.lineDerivOp_apply_apply, map_neg, ih,
      iteratedDeriv_succ']
    have hderiv : ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv (φ : ℝ → ℂ) := by
      ext t
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    rw [hderiv, pow_succ']
    ring

/-- The distributional support of `temperedDeltaDeriv a j` is contained in `{a}`. -/
theorem dsupport_temperedDeltaDeriv_subset (a : ℝ) (j : ℕ) :
    Distribution.dsupport (temperedDeltaDeriv a j) ⊆ {a} := by
  induction j with
  | zero =>
    rw [temperedDeltaDeriv_zero, Distribution.TemperedDistribution.dsupport_delta]
  | succ j ih =>
    rw [temperedDeltaDeriv_succ]
    exact (Distribution.TemperedDistribution.dsupport_lineDerivOp_subset (1 : ℝ)).trans ih

/-- The `j`-th complex-valued classical Dirac derivative `δ_a^{(j)}` at `a ∈ ℝ` in
`𝓓'((⊤ : Opens ℝ), ℂ)`. -/
def complexDeltaDeriv (a : ℝ) (j : ℕ) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.deltaDerivSMul a j (1 : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2002_02324.complexDeltaDeriv` via
`Distribution.deltaDerivSMul`. -/
theorem complexDeltaDeriv_def (a : ℝ) (j : ℕ) :
    complexDeltaDeriv a j = Distribution.deltaDerivSMul a j (1 : ℂ) := by
  rw [complexDeltaDeriv]

@[simp, grind =]
theorem complexDeltaDeriv_apply (a : ℝ) (j : ℕ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    complexDeltaDeriv a j φ =
      (-1 : ℂ) ^ j * ((iteratedDeriv j (φ : ℝ → ℝ) a : ℝ) : ℂ) := by
  rw [complexDeltaDeriv_def, Distribution.deltaDerivSMul_apply, Complex.real_smul, mul_one]
  push_cast
  rfl

/-- The distributional support of `complexDeltaDeriv a j` is contained in `{a}`. -/
theorem dsupport_complexDeltaDeriv_subset (a : ℝ) (j : ℕ) :
    Distribution.dsupport (complexDeltaDeriv a j) ⊆ {a} := by
  rw [complexDeltaDeriv_def]
  exact Distribution.dsupport_deltaDerivSMul_subset a j (1 : ℂ)

private lemma tsupport_iteratedDeriv_subset (j : ℕ) (f : ℝ → ℝ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ']
    exact (ih (deriv f)).trans (tsupport_deriv_subset (f := f))

/-- Evaluating `complexDeltaDeriv a j` on a test function `φ` whose topological support omits `a`
yields `0`. -/
theorem complexDeltaDeriv_apply_eq_zero_of_notMem_tsupport {a : ℝ} (j : ℕ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (ha : a ∉ tsupport φ) :
    complexDeltaDeriv a j φ = 0 := by
  have h0 : iteratedDeriv j (φ : ℝ → ℝ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ha (tsupport_iteratedDeriv_subset j _ hmem)
  simp [h0]

private lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) (a : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ (f t : ℂ)) a = ((iteratedDeriv j f a : ℝ) : ℂ) := by
  induction j generalizing f a with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ) := by
      ext t
      have hcomp : (fun s : ℝ ↦ (f s : ℂ)) = ⇑Complex.ofRealCLM ∘ f := rfl
      rw [hcomp, (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hf.differentiable (by simp) t).hasDerivAt).deriv, Complex.ofRealCLM_apply]
    rw [hd]
    exact ih ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using hf) |>.2.2) a

/-- Restricting the tempered Dirac derivative `temperedDeltaDeriv a j` to classical test functions
via `TemperedDistribution.toDistributionLM` yields `complexDeltaDeriv a j`. -/
theorem toDistributionLM_temperedDeltaDeriv (a : ℝ) (j : ℕ) :
    TemperedDistribution.toDistributionLM (temperedDeltaDeriv a j) = complexDeltaDeriv a j := by
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, temperedDeltaDeriv_apply,
    complexDeltaDeriv_apply]
  have hcoe : (TestFunction.toSchwartzCLM φ : ℝ → ℂ) = fun t : ℝ ↦ (φ t : ℂ) :=
    funext fun _ ↦ rfl
  rw [hcoe, iteratedDeriv_ofReal φ.contDiff j a]

/-- Local separation witness at the origin: for every integer `m ≥ 2`, there exists a smooth real
test function `φ` supported inside `(-1/2, 1/2)` satisfying `φ^{(m)}(0) = m!` and `φ'(0) = 0`. -/
theorem exists_testFunction_tsupport_Ioo_iteratedDeriv_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      tsupport φ ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      iteratedDeriv m (φ : ℝ → ℝ) 0 = (m.factorial : ℝ) ∧
      deriv (φ : ℝ → ℝ) 0 = 0 := by
  let U : Opens ℝ := ⟨Set.Ioo (-1 / 2 : ℝ) (1 / 2), isOpen_Ioo⟩
  have h0U : (0 : ℝ) ∈ U := by change (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2); norm_num
  obtain ⟨χ₀, hχ₀, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (isCompact_singleton (x := (0 : ℝ))) (singleton_subset_iff.mpr h0U)
  let χ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.monoCLM ℝ χ₀
  have hU_le : U ≤ (⊤ : Opens ℝ) := le_top
  have hχ_coe : (χ : ℝ → ℝ) = (χ₀ : ℝ → ℝ) := by
    simp [χ, TestFunction.monoCLM_apply, hU_le]
  have hχ_one : (χ : ℝ → ℝ) =ᶠ[𝓝 0] 1 := by
    rw [hχ_coe]
    exact (nhdsSet_singleton (x := (0 : ℝ)) ▸ hχ₀).mono fun _ hx ↦ hx
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := (m.factorial : ℝ) • TestFunction.taylorBasis 0 χ m
  have hφ_coe : (φ : ℝ → ℝ) = (m.factorial : ℝ) • (TestFunction.taylorBasis 0 χ m : ℝ → ℝ) := rfl
  have h1m : 1 ≠ m := by omega
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hφ_coe]
    refine (tsupport_smul_subset_right (fun _ : ℝ ↦ (m.factorial : ℝ))
        (TestFunction.taylorBasis 0 χ m : ℝ → ℝ)).trans
      ((TestFunction.tsupport_taylorBasis_subset 0 χ m).trans ?_)
    rw [hχ_coe]
    exact χ₀.tsupport_subset
  · simp [hφ_coe, iteratedDeriv_const_smul_field,
      TestFunction.iteratedDeriv_taylorBasis_eq hχ_one]
  · rw [← iteratedDeriv_one]
    simp [hφ_coe, iteratedDeriv_const_smul_field,
      TestFunction.iteratedDeriv_taylorBasis_eq hχ_one, h1m]

end DeltaDeriv1D

/-! ### Locally finite pure point and radial distributions -/

section LocallyFiniteDistributions

/-- General constructor assembling a classical distribution in `𝓓'((⊤ : Opens G), ℂ)` from an
indexed family of classical distributions `D : X → 𝓓'((⊤ : Opens G), ℂ)` that is locally finite on
compact subsets of `G`. -/
private def locallyFiniteSumDist {X G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : X → 𝓓'((⊤ : Opens G), ℂ))
    (hfin : ∀ K : Set G, IsCompact K →
      ∃ S : Set X, S.Finite ∧ ∀ x ∉ S, ∀ φ : 𝓓((⊤ : Opens G), ℝ), tsupport φ ⊆ K → D x φ = 0) :
    𝓓'((⊤ : Opens G), ℂ) :=
  UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℂ {A : Set 𝓓((⊤ : Opens G), ℝ) | IsCompact A}
    (TestFunction.limitCLM ℝ
      (fun φ ↦ ∑' x : X, D x φ)
      (fun K K_sub_Ω ↦
        ∑ x ∈ (hfin K.1 K.2).choose_spec.1.toFinset,
          ((UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℂ
              {A : Set 𝓓((⊤ : Opens G), ℝ) | IsCompact A}).symm (D x) ∘L
            TestFunction.ofSupportedInCLM ℝ K_sub_Ω))
      (fun K K_sub_Ω f ↦ by
        rw [sum_apply, tsum_eq_sum]
        · exact Finset.sum_congr rfl fun _ _ ↦ rfl
        · intro x hx
          have hxS : x ∉ (hfin K.1 K.2).choose := by
            simpa only [Set.Finite.mem_toFinset] using hx
          exact (hfin K.1 K.2).choose_spec.2 x hxS (TestFunction.ofSupportedIn K_sub_Ω f)
            f.tsupport_subset))

private lemma locallyFiniteSumDist_apply {X G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : X → 𝓓'((⊤ : Opens G), ℂ))
    (hfin : ∀ K : Set G, IsCompact K →
      ∃ S : Set X, S.Finite ∧ ∀ x ∉ S, ∀ φ : 𝓓((⊤ : Opens G), ℝ), tsupport φ ⊆ K → D x φ = 0)
    (φ : 𝓓((⊤ : Opens G), ℝ)) :
    locallyFiniteSumDist D hfin φ = ∑' x : X, D x φ := by
  rw [locallyFiniteSumDist]
  rfl

/-- If `a : E → ℂ` has locally finite support and `g : E → ℂ` has compact support, then the
pointwise product `x ↦ a x * g x` has finite support. -/
theorem finite_support_mul_of_hasCompactSupport {E : Type*} [TopologicalSpace E]
    {a : E → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    {g : E → ℂ} (hg : HasCompactSupport g) :
    (Function.support fun x : E ↦ a x * g x).Finite := by
  refine (ha (tsupport g) hg).subset fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  exact ⟨left_ne_zero_of_mul hx, subset_tsupport g (right_ne_zero_of_mul hx)⟩

/-- If `a : E → ℂ` has locally finite support, then for every test function
`φ : 𝓓((⊤ : Opens E), ℝ)` the summand `x ↦ a x * (φ x : ℂ)` has finite support. -/
theorem finite_support_mul_testFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (Function.support fun x : E ↦ a x * (φ x : ℂ)).Finite :=
  finite_support_mul_of_hasCompactSupport ha (φ.hasCompactSupport.comp_left Complex.ofReal_zero)

private lemma atomic_hfin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℂ} (ha : IsLocallyFiniteSet (Function.support a)) :
    ∀ K : Set E, IsCompact K →
      ∃ S : Set E, S.Finite ∧ ∀ x ∉ S, ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport φ ⊆ K →
        (Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (a x))
          (Distribution.delta x : 𝓓'((⊤ : Opens E), ℝ))) φ = 0 := by
  intro K hK
  refine ⟨Function.support a ∩ K, ha K hK, fun x hx φ hφK ↦ ?_⟩
  rw [Distribution.mapCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Distribution.delta_apply, Complex.real_smul, mul_comm]
  by_cases hax : a x = 0
  · simp [hax]
  · have hxK : x ∉ K := fun hm ↦ hx ⟨hax, hm⟩
    have hx_supp : x ∉ tsupport φ := fun hm ↦ hxK (hφK hm)
    simp [image_eq_zero_of_notMem_tsupport hx_supp]

/-- Pure point classical distribution `∑_{x ∈ E} a(x) δ_x` in `𝓓'((⊤ : Opens E), ℂ)` associated
with a weight `a : E → ℂ` of locally finite support. -/
def atomicDistribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℂ) (ha : IsLocallyFiniteSet (Function.support a)) : 𝓓'((⊤ : Opens E), ℂ) :=
  locallyFiniteSumDist
    (fun x : E ↦ Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (a x))
      (Distribution.delta x : 𝓓'((⊤ : Opens E), ℝ)))
    (atomic_hfin ha)

@[simp, grind =]
theorem atomicDistribution_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℂ) (ha : IsLocallyFiniteSet (Function.support a)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    atomicDistribution a ha φ = ∑' x : E, a x * (φ x : ℂ) := by
  rw [atomicDistribution, locallyFiniteSumDist_apply]
  refine tsum_congr fun x ↦ ?_
  rw [Distribution.mapCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Distribution.delta_apply, Complex.real_smul, mul_comm]

/-- Function-level characterization of `Papers.arxiv_2002_02324.atomicDistribution`. -/
theorem atomicDistribution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℂ) (ha : IsLocallyFiniteSet (Function.support a)) :
    ⇑(atomicDistribution a ha) = fun φ : 𝓓((⊤ : Opens E), ℝ) ↦ ∑' x : E, a x * (φ x : ℂ) :=
  funext (atomicDistribution_apply a ha)

/-- Scalar multiplication commutes with `Papers.arxiv_2002_02324.atomicDistribution`. -/
theorem smul_atomicDistribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (a : E → ℂ) (ha : IsLocallyFiniteSet (Function.support a)) :
    c • atomicDistribution a ha =
      atomicDistribution (c • a) (ha.mono (Function.support_const_smul_subset c a)) := by
  ext φ
  rw [smul_apply, smul_eq_mul, atomicDistribution_apply, atomicDistribution_apply, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp [Pi.smul_apply, mul_assoc]

/-- If a tempered distribution `μ ∈ 𝓢'(E, ℂ)` restricts on classical test functions to
`atomicDistribution a ha`, then for every compactly supported Schwartz function `G ∈ 𝓢(E, ℂ)` one
has `μ G = ∑' x : E, a x * G x`. -/
theorem apply_eq_tsum_of_toDistributionLM_eq_atomic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : E → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    {μ : 𝓢'(E, ℂ)} (hμ : TemperedDistribution.toDistributionLM μ = atomicDistribution a ha)
    {G : 𝓢(E, ℂ)} (hG : HasCompactSupport (G : E → ℂ)) :
    μ G = ∑' x : E, a x * G x := by
  let φRe : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ (G x).re, Complex.reCLM.contDiff.comp (G.smooth ⊤),
      hG.comp_left Complex.zero_re, fun _ _ ↦ trivial⟩
  let φIm : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ (G x).im, Complex.imCLM.contDiff.comp (G.smooth ⊤),
      hG.comp_left Complex.zero_im, fun _ _ ↦ trivial⟩
  have hsplit :
      G = TestFunction.toSchwartzCLM φRe + Complex.I • TestFunction.toSchwartzCLM φIm := by
    ext x
    change G x = ((G x).re : ℂ) + Complex.I * ((G x).im : ℂ)
    simpa [mul_comm] using (Complex.re_add_im (G x)).symm
  have hfinRe := finite_support_mul_testFunction ha φRe
  have hfinIm := finite_support_mul_testFunction ha φIm
  have hsumRe : Summable fun x : E ↦ a x * (φRe x : ℂ) :=
    summable_of_ne_finset_zero (s := hfinRe.toFinset) fun x hx ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
  have hsumIm : Summable fun x : E ↦ a x * (φIm x : ℂ) :=
    summable_of_ne_finset_zero (s := hfinIm.toFinset) fun x hx ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, smul_eq_mul,
    ← TemperedDistribution.toDistributionLM_apply, ← TemperedDistribution.toDistributionLM_apply,
    hμ, atomicDistribution_apply, atomicDistribution_apply, ← tsum_mul_left,
    ← hsumRe.tsum_add (hsumIm.mul_left Complex.I)]
  refine tsum_congr fun x ↦ ?_
  have hre : (φRe x : ℂ) = ((G x).re : ℂ) := rfl
  have him : (φIm x : ℂ) = ((G x).im : ℂ) := rfl
  rw [hre, him]
  calc a x * ((G x).re : ℂ) + Complex.I * (a x * ((G x).im : ℂ))
      = a x * (((G x).re : ℂ) + ((G x).im : ℂ) * Complex.I) := by ring
    _ = a x * G x := by rw [Complex.re_add_im]

/-- On a proper real normed space, if `Function.support a ⊆ Λ` with `Λ` locally finite, then the
distributional support of `atomicDistribution a ha` is contained in `Λ`. -/
theorem dsupport_atomicDistribution_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {a : E → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    {Λ : Set E} (hΛ : IsLocallyFiniteSet Λ) (hsupp : Function.support a ⊆ Λ) :
    Distribution.dsupport (atomicDistribution a ha) ⊆ Λ := by
  intro x hx
  refine (Distribution.mem_dsupport_iff x).mp hx Λ (fun φ hφ ↦ ?_) hΛ.isClosed
  rw [atomicDistribution_apply]
  have hzero : ∀ y : E, a y * (φ y : ℂ) = 0 := fun y ↦ by
    by_cases hay : a y = 0
    · simp [hay]
    · have hyΛ : y ∈ Λ := hsupp hay
      have hy_not : y ∉ tsupport φ := fun hm ↦ hφ hm hyΛ
      simp [image_eq_zero_of_notMem_tsupport hy_not]
  simp [hzero]

private def radialSigmaTermDist {k : ℕ} (a : EuclideanSpace ℝ (Fin k) → ℂ)
    (x : EuclideanSpace ℝ (Fin k)) : 𝓓'((⊤ : Opens ℝ), ℂ) := by
  classical
  exact if x = 0 then 0
    else (a x / (‖x‖ : ℂ)) • (complexDeltaDeriv ‖x‖ 0 - complexDeltaDeriv (-‖x‖) 0)

private lemma radialSigmaTermDist_apply {k : ℕ} (a : EuclideanSpace ℝ (Fin k) → ℂ)
    (x : EuclideanSpace ℝ (Fin k)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialSigmaTermDist a x φ =
      if x = 0 then 0 else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)) := by
  classical
  rw [radialSigmaTermDist]
  split_ifs with hx
  · rfl
  · rw [smul_apply, sub_apply, complexDeltaDeriv_apply, complexDeltaDeriv_apply,
      iteratedDeriv_zero, pow_zero, one_mul, one_mul, smul_eq_mul]

private lemma notMem_tsupport_norm_of_notMem_closedBall {k : ℕ}
    {x : EuclideanSpace ℝ (Fin k)} {R : ℝ} (hxR : x ∉ Metric.closedBall 0 R)
    {K : Set ℝ} (hKR : K ⊆ Metric.closedBall 0 R)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφK : tsupport φ ⊆ K) :
    ‖x‖ ∉ tsupport φ ∧ -‖x‖ ∉ tsupport φ := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxR
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hle := hKR (hφK hm)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg x)] at hle
    linarith
  · have hle := hKR (hφK hm)
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg,
      Real.norm_of_nonneg (norm_nonneg x)] at hle
    linarith

private lemma radialSigma_hfin {k : ℕ} {a : EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsLocallyFiniteSet (Function.support a)) :
    ∀ K : Set ℝ, IsCompact K →
      ∃ S : Set (EuclideanSpace ℝ (Fin k)), S.Finite ∧
        ∀ x ∉ S, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport φ ⊆ K →
          radialSigmaTermDist a x φ = 0 := by
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Function.support a ∩ Metric.closedBall 0 R,
    isLocallyFiniteSet_iff_inter_closedBall_finite.mp ha R, fun x hx φ hφK ↦ ?_⟩
  rw [radialSigmaTermDist_apply]
  split_ifs with hx0
  · rfl
  · by_cases hax : a x = 0
    · simp [hax]
    · have hxR : x ∉ Metric.closedBall 0 R := fun hm ↦ hx ⟨hax, hm⟩
      obtain ⟨hpos, hneg⟩ := notMem_tsupport_norm_of_notMem_closedBall hxR hKR hφK
      simp [image_eq_zero_of_notMem_tsupport hpos, image_eq_zero_of_notMem_tsupport hneg]

/-- For every weight `a : ℝ^k → ℂ` of locally finite support and test function
`φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the nonzero-node radial shell summand
`x ↦ (a x / ‖x‖) * (φ ‖x‖ - φ (-‖x‖))` has finite support. -/
theorem finite_support_radialSigmaTerm {k : ℕ} {a : EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsLocallyFiniteSet (Function.support a)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (Function.support fun x : EuclideanSpace ℝ (Fin k) ↦
      if x = 0 then (0 : ℂ)
      else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ))).Finite := by
  obtain ⟨S, hS_fin, hS_zero⟩ := radialSigma_hfin ha (tsupport φ) φ.hasCompactSupport
  refine hS_fin.subset fun x hx ↦ ?_
  by_contra hxS
  apply hx
  simpa only [radialSigmaTermDist_apply] using hS_zero x hxS φ Subset.rfl

/-- One-dimensional radial distribution
`-2 a(0) δ'_0 + ∑_{x ∈ ℝ^k \ {0}} (a(x) / ‖x‖) (δ_{‖x‖} - δ_{-‖x‖})`
in `𝓓'((⊤ : Opens ℝ), ℂ)` associated with a locally finitely supported weight `a : ℝ^k → ℂ`. -/
def radialSigmaDist {k : ℕ} (a : EuclideanSpace ℝ (Fin k) → ℂ)
    (ha : IsLocallyFiniteSet (Function.support a)) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  (-2 * a 0) • complexDeltaDeriv 0 1 + locallyFiniteSumDist (radialSigmaTermDist a)
    (radialSigma_hfin ha)

@[simp, grind =]
theorem radialSigmaDist_apply {k : ℕ} (a : EuclideanSpace ℝ (Fin k) → ℂ)
    (ha : IsLocallyFiniteSet (Function.support a)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialSigmaDist a ha φ =
      -2 * a 0 * complexDeltaDeriv 0 1 φ +
        ∑' x : EuclideanSpace ℝ (Fin k),
          if x = 0 then 0 else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)) := by
  rw [radialSigmaDist, add_apply, smul_apply, smul_eq_mul, locallyFiniteSumDist_apply]
  congr 1
  exact tsum_congr fun x ↦ radialSigmaTermDist_apply a x φ

/-- Function-level characterization of `Papers.arxiv_2002_02324.radialSigmaDist`. -/
theorem radialSigmaDist_def {k : ℕ} (a : EuclideanSpace ℝ (Fin k) → ℂ)
    (ha : IsLocallyFiniteSet (Function.support a)) :
    ⇑(radialSigmaDist a ha) = fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
      -2 * a 0 * complexDeltaDeriv 0 1 φ +
        ∑' x : EuclideanSpace ℝ (Fin k),
          if x = 0 then 0 else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)) :=
  funext (radialSigmaDist_apply a ha)

/-- When `a 0 = 0`, the origin derivative term in `radialSigmaDist a ha` vanishes. -/
theorem radialSigmaDist_apply_of_zero_eq_zero {k : ℕ} {a : EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsLocallyFiniteSet (Function.support a)) (ha0 : a 0 = 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialSigmaDist a ha φ =
      ∑' x : EuclideanSpace ℝ (Fin k),
        if x = 0 then 0 else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)) := by
  rw [radialSigmaDist_apply, ha0, mul_zero, zero_mul, zero_add]

/-- Scalar multiplication commutes with `Papers.arxiv_2002_02324.radialSigmaDist`. -/
theorem radialSigmaDist_const_smul {k : ℕ} (c : ℂ) (a : EuclideanSpace ℝ (Fin k) → ℂ)
    (ha : IsLocallyFiniteSet (Function.support a))
    {hca : IsLocallyFiniteSet (Function.support (c • a))} :
    radialSigmaDist (c • a) hca = c • radialSigmaDist a ha := by
  ext φ
  have hfin := finite_support_radialSigmaTerm ha φ
  have hsum : Summable fun x : EuclideanSpace ℝ (Fin k) ↦
      if x = 0 then (0 : ℂ)
      else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)) :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
  rw [radialSigmaDist_apply, smul_apply, smul_eq_mul, radialSigmaDist_apply, mul_add,
    ← tsum_mul_left]
  congr 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine tsum_congr fun x ↦ ?_
    split_ifs with hx0
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring

private lemma radialSigmaTerm_eq_zero_of_subset {k : ℕ}
    {a : EuclideanSpace ℝ (Fin k) → ℂ} {Λ : Set (EuclideanSpace ℝ (Fin k))}
    (hsupp : Function.support a ⊆ Λ) (M : Set ℝ)
    (hM : ∀ x ∈ Λ, ‖x‖ ∈ M ∧ -‖x‖ ∈ M)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport φ ⊆ Mᶜ) (x : EuclideanSpace ℝ (Fin k)) :
    (if x = 0 then (0 : ℂ) else (a x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ))) = 0 := by
  split_ifs with hx0
  · rfl
  · by_cases hax : a x = 0
    · simp [hax]
    · obtain ⟨hpM, hnM⟩ := hM x (hsupp hax)
      have hp : ‖x‖ ∉ tsupport φ := fun hm ↦ hφ hm hpM
      have hn : -‖x‖ ∉ tsupport φ := fun hm ↦ hφ hm hnM
      simp [image_eq_zero_of_notMem_tsupport hp, image_eq_zero_of_notMem_tsupport hn]

/-- If `Function.support a ⊆ Λ` with `Λ ⊆ ℝ^k` locally finite, then the distributional support of
`radialSigmaDist a ha` is contained in `insert 0 {± ‖x‖ : x ∈ Λ}`. -/
theorem dsupport_radialSigmaDist_subset {k : ℕ} {a : EuclideanSpace ℝ (Fin k) → ℂ}
    (ha : IsLocallyFiniteSet (Function.support a))
    {Λ : Set (EuclideanSpace ℝ (Fin k))} (hΛ : IsLocallyFiniteSet Λ)
    (hsupp : Function.support a ⊆ Λ) :
    Distribution.dsupport (radialSigmaDist a ha) ⊆
      insert (0 : ℝ) {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖} := by
  set M : Set ℝ := insert (0 : ℝ) {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖}
  intro t ht
  refine (Distribution.mem_dsupport_iff t).mp ht M (fun φ hφ ↦ ?_)
    (isLocallyFiniteSet_insert_zero_radialPM hΛ).isClosed
  rw [radialSigmaDist_apply]
  have h0_not : (0 : ℝ) ∉ tsupport φ := fun hm ↦ hφ hm (Set.mem_insert 0 _)
  rw [complexDeltaDeriv_apply_eq_zero_of_notMem_tsupport 1 h0_not, mul_zero, zero_add]
  have hzero := radialSigmaTerm_eq_zero_of_subset hsupp M
    (fun x hxΛ ↦ ⟨Set.mem_insert_of_mem 0 ⟨x, hxΛ, Or.inl rfl⟩,
      Set.mem_insert_of_mem 0 ⟨x, hxΛ, Or.inr rfl⟩⟩) hφ
  simp [hzero]

/-- If `Function.support a ⊆ Λ` with `Λ ⊆ ℝ^k` locally finite and `0 ∉ Λ`, then the distributional
support of `radialSigmaDist a ha` is contained in `{± ‖x‖ : x ∈ Λ}`. -/
theorem dsupport_radialSigmaDist_subset_of_zero_notMem {k : ℕ}
    {a : EuclideanSpace ℝ (Fin k) → ℂ} (ha : IsLocallyFiniteSet (Function.support a))
    {Λ : Set (EuclideanSpace ℝ (Fin k))} (hΛ : IsLocallyFiniteSet Λ)
    (hsupp : Function.support a ⊆ Λ) (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∉ Λ) :
    Distribution.dsupport (radialSigmaDist a ha) ⊆
      {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖} := by
  have ha0 : a 0 = 0 := by by_contra hne; exact h0 (hsupp hne)
  set M₀ : Set ℝ := {t : ℝ | ∃ x ∈ Λ, t = ‖x‖ ∨ t = -‖x‖}
  intro t ht
  refine (Distribution.mem_dsupport_iff t).mp ht M₀ (fun φ hφ ↦ ?_)
    (isLocallyFiniteSet_radialPM hΛ).isClosed
  rw [radialSigmaDist_apply_of_zero_eq_zero ha ha0]
  have hzero := radialSigmaTerm_eq_zero_of_subset hsupp M₀
    (fun x hxΛ ↦ ⟨⟨x, hxΛ, Or.inl rfl⟩, ⟨x, hxΛ, Or.inr rfl⟩⟩) hφ
  simp [hzero]

private def radialDualTermDist (k : ℕ) (b : EuclideanSpace ℝ (Fin k) → ℂ)
    (s : EuclideanSpace ℝ (Fin k)) : 𝓓'((⊤ : Opens ℝ), ℂ) := by
  classical
  exact if s = 0 then 0
    else (b s / (‖s‖ : ℂ) ^ (k - 2)) •
      ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        ((betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j) •
          ((-1 : ℂ) ^ j • complexDeltaDeriv ‖s‖ j - complexDeltaDeriv (-‖s‖) j)

private lemma radialDualTermDist_apply (k : ℕ) (b : EuclideanSpace ℝ (Fin k) → ℂ)
    (s : EuclideanSpace ℝ (Fin k)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialDualTermDist k b s φ =
      if s = 0 then 0
      else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
            ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ - complexDeltaDeriv (-‖s‖) j φ) := by
  classical
  rw [radialDualTermDist]
  split_ifs with hs
  · rfl
  · simp [sum_apply, smul_eq_mul]

private lemma radialDualShell_eq_zero {k : ℕ} {s : EuclideanSpace ℝ (Fin k)}
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hpos : ‖s‖ ∉ tsupport φ) (hneg : -‖s‖ ∉ tsupport φ) :
    ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
      (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
        ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ - complexDeltaDeriv (-‖s‖) j φ) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [complexDeltaDeriv_apply_eq_zero_of_notMem_tsupport j hpos,
      complexDeltaDeriv_apply_eq_zero_of_notMem_tsupport j hneg]
    simp

private lemma radialDual_hfin (k : ℕ) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : IsLocallyFiniteSet (Function.support b)) :
    ∀ K : Set ℝ, IsCompact K →
      ∃ S : Set (EuclideanSpace ℝ (Fin k)), S.Finite ∧
        ∀ s ∉ S, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport φ ⊆ K →
          radialDualTermDist k b s φ = 0 := by
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Function.support b ∩ Metric.closedBall 0 R,
    isLocallyFiniteSet_iff_inter_closedBall_finite.mp hb R, fun s hs φ hφK ↦ ?_⟩
  rw [radialDualTermDist_apply]
  split_ifs with hs0
  · rfl
  · by_cases hbs : b s = 0
    · simp [hbs]
    · have hsR : s ∉ Metric.closedBall 0 R := fun hm ↦ hs ⟨hbs, hm⟩
      obtain ⟨hpos, hneg⟩ := notMem_tsupport_norm_of_notMem_closedBall hsR hKR hφK
      rw [radialDualShell_eq_zero hpos hneg, mul_zero]

/-- For every weight `b : ℝ^k → ℂ` of locally finite support and test function
`φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the nonzero-node radial dual summand in `radialDualDist k b hb` has
finite support. -/
theorem finite_support_radialDualTerm (k : ℕ) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : IsLocallyFiniteSet (Function.support b)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (Function.support fun s : EuclideanSpace ℝ (Fin k) ↦
      if s = 0 then (0 : ℂ)
      else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
            ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
              complexDeltaDeriv (-‖s‖) j φ)).Finite := by
  obtain ⟨S, hS_fin, hS_zero⟩ := radialDual_hfin k hb (tsupport φ) φ.hasCompactSupport
  refine hS_fin.subset fun s hs ↦ ?_
  by_contra hsS
  apply hs
  simpa only [radialDualTermDist_apply] using hS_zero s hsS φ Subset.rfl

/-- One-dimensional radial dual distribution
`2 i b(0) α_k δ_0^{(k-2)} - i ∑_{s ≠ 0} (b(s) / ‖s‖^{k-2}) ∑_{j=0}^{(k-3)/2} β_{j,k} ‖s‖^j
((-1)^j δ_{‖s‖}^{(j)} - δ_{-‖s‖}^{(j)})`
in `𝓓'((⊤ : Opens ℝ), ℂ)` associated with dimension `k` and locally finitely supported
weight `b`. -/
def radialDualDist (k : ℕ) (b : EuclideanSpace ℝ (Fin k) → ℂ)
    (hb : IsLocallyFiniteSet (Function.support b)) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  (2 * Complex.I * b 0 * (alphaCoeff k : ℂ)) • complexDeltaDeriv 0 (k - 2) -
    Complex.I • locallyFiniteSumDist (radialDualTermDist k b) (radialDual_hfin k hb)

@[simp, grind =]
theorem radialDualDist_apply (k : ℕ) (b : EuclideanSpace ℝ (Fin k) → ℂ)
    (hb : IsLocallyFiniteSet (Function.support b)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialDualDist k b hb φ =
      2 * Complex.I * b 0 * (alphaCoeff k : ℂ) * complexDeltaDeriv 0 (k - 2) φ -
        Complex.I * ∑' s : EuclideanSpace ℝ (Fin k),
          if s = 0 then 0
          else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
                ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
                  complexDeltaDeriv (-‖s‖) j φ) := by
  rw [radialDualDist, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    locallyFiniteSumDist_apply]
  congr 2
  exact tsum_congr fun s ↦ radialDualTermDist_apply k b s φ

/-- Function-level characterization of `Papers.arxiv_2002_02324.radialDualDist`. -/
theorem radialDualDist_def (k : ℕ) (b : EuclideanSpace ℝ (Fin k) → ℂ)
    (hb : IsLocallyFiniteSet (Function.support b)) :
    ⇑(radialDualDist k b hb) = fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
      2 * Complex.I * b 0 * (alphaCoeff k : ℂ) * complexDeltaDeriv 0 (k - 2) φ -
        Complex.I * ∑' s : EuclideanSpace ℝ (Fin k),
          if s = 0 then 0
          else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
                ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
                  complexDeltaDeriv (-‖s‖) j φ) :=
  funext (radialDualDist_apply k b hb)

/-- When `b 0 = 0`, the origin derivative term in `radialDualDist k b hb` vanishes. -/
theorem radialDualDist_apply_of_zero_eq_zero (k : ℕ) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : IsLocallyFiniteSet (Function.support b)) (hb0 : b 0 = 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialDualDist k b hb φ =
      -Complex.I * ∑' s : EuclideanSpace ℝ (Fin k),
        if s = 0 then 0
        else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
          ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
            (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
              ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
                complexDeltaDeriv (-‖s‖) j φ) := by
  rw [radialDualDist_apply, hb0]
  ring

/-- Scalar multiplication commutes with `Papers.arxiv_2002_02324.radialDualDist`. -/
theorem radialDualDist_const_smul (k : ℕ) (c : ℂ) (b : EuclideanSpace ℝ (Fin k) → ℂ)
    (hb : IsLocallyFiniteSet (Function.support b))
    {hcb : IsLocallyFiniteSet (Function.support (c • b))} :
    radialDualDist k (c • b) hcb = c • radialDualDist k b hb := by
  ext φ
  have hfin := finite_support_radialDualTerm k hb φ
  have hsum : Summable fun s : EuclideanSpace ℝ (Fin k) ↦
      if s = 0 then (0 : ℂ)
      else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
            ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
              complexDeltaDeriv (-‖s‖) j φ) :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun s hs ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hs
  have hpull :
      (∑' s : EuclideanSpace ℝ (Fin k),
        if s = 0 then (0 : ℂ)
        else ((c • b) s / (‖s‖ : ℂ) ^ (k - 2)) *
          ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
            (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
              ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
                complexDeltaDeriv (-‖s‖) j φ)) =
        c * ∑' s : EuclideanSpace ℝ (Fin k),
          if s = 0 then (0 : ℂ)
          else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
                ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
                  complexDeltaDeriv (-‖s‖) j φ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    split_ifs with hs0
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
  rw [radialDualDist_apply, smul_apply, smul_eq_mul, radialDualDist_apply, hpull]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma radialDualTerm_eq_zero_of_subset (k : ℕ)
    {b : EuclideanSpace ℝ (Fin k) → ℂ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hsupp : Function.support b ⊆ S) (M : Set ℝ)
    (hM : ∀ s ∈ S, ‖s‖ ∈ M ∧ -‖s‖ ∈ M)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport φ ⊆ Mᶜ) (s : EuclideanSpace ℝ (Fin k)) :
    (if s = 0 then (0 : ℂ)
    else (b s / (‖s‖ : ℂ) ^ (k - 2)) *
      ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
          ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
            complexDeltaDeriv (-‖s‖) j φ)) = 0 := by
  split_ifs with hs0
  · rfl
  · by_cases hbs : b s = 0
    · simp [hbs]
    · obtain ⟨hpM, hnM⟩ := hM s (hsupp hbs)
      have hp : ‖s‖ ∉ tsupport φ := fun hm ↦ hφ hm hpM
      have hn : -‖s‖ ∉ tsupport φ := fun hm ↦ hφ hm hnM
      rw [radialDualShell_eq_zero hp hn, mul_zero]

/-- If `Function.support b ⊆ S` with `S ⊆ ℝ^k` locally finite, then the distributional support of
`radialDualDist k b hb` is contained in `insert 0 {± ‖s‖ : s ∈ S}`. -/
theorem dsupport_radialDualDist_subset (k : ℕ) {b : EuclideanSpace ℝ (Fin k) → ℂ}
    (hb : IsLocallyFiniteSet (Function.support b))
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsLocallyFiniteSet S)
    (hsupp : Function.support b ⊆ S) :
    Distribution.dsupport (radialDualDist k b hb) ⊆
      insert (0 : ℝ) {t : ℝ | ∃ s ∈ S, t = ‖s‖ ∨ t = -‖s‖} := by
  set M : Set ℝ := insert (0 : ℝ) {t : ℝ | ∃ s ∈ S, t = ‖s‖ ∨ t = -‖s‖}
  intro t ht
  refine (Distribution.mem_dsupport_iff t).mp ht M (fun φ hφ ↦ ?_)
    (isLocallyFiniteSet_insert_zero_radialPM hS).isClosed
  rw [radialDualDist_apply]
  have h0_not : (0 : ℝ) ∉ tsupport φ := fun hm ↦ hφ hm (Set.mem_insert 0 _)
  rw [complexDeltaDeriv_apply_eq_zero_of_notMem_tsupport (k - 2) h0_not, mul_zero, zero_sub]
  have hzero := radialDualTerm_eq_zero_of_subset k hsupp M
    (fun s hsS ↦ ⟨Set.mem_insert_of_mem 0 ⟨s, hsS, Or.inl rfl⟩,
      Set.mem_insert_of_mem 0 ⟨s, hsS, Or.inr rfl⟩⟩) hφ
  simp only [hzero, tsum_zero, mul_zero, neg_zero]

/-- If `Function.support b ⊆ S` with `S ⊆ ℝ^k` locally finite and `0 ∉ S`, then the distributional
support of `radialDualDist k b hb` is contained in `{± ‖s‖ : s ∈ S}`. -/
theorem dsupport_radialDualDist_subset_of_zero_notMem (k : ℕ)
    {b : EuclideanSpace ℝ (Fin k) → ℂ} (hb : IsLocallyFiniteSet (Function.support b))
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsLocallyFiniteSet S)
    (hsupp : Function.support b ⊆ S) (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∉ S) :
    Distribution.dsupport (radialDualDist k b hb) ⊆
      {t : ℝ | ∃ s ∈ S, t = ‖s‖ ∨ t = -‖s‖} := by
  have hb0 : b 0 = 0 := by by_contra hne; exact h0 (hsupp hne)
  set M₀ : Set ℝ := {t : ℝ | ∃ s ∈ S, t = ‖s‖ ∨ t = -‖s‖}
  intro t ht
  refine (Distribution.mem_dsupport_iff t).mp ht M₀ (fun φ hφ ↦ ?_)
    (isLocallyFiniteSet_radialPM hS).isClosed
  rw [radialDualDist_apply_of_zero_eq_zero k hb hb0]
  have hzero := radialDualTerm_eq_zero_of_subset k hsupp M₀
    (fun s hsS ↦ ⟨⟨s, hsS, Or.inl rfl⟩, ⟨s, hsS, Or.inr rfl⟩⟩) hφ
  simp only [hzero, tsum_zero, mul_zero]

end LocallyFiniteDistributions

/-! ### Modulated-shifted integer lattice combs and Poisson duality -/

section ModulatedShiftedComb

/-- The integer lattice `ℤ^k` embedded in `EuclideanSpace ℝ (Fin k)` as the range of
`MeasureTheory.intLatticePoint`. -/
def intLatticeRange (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  Set.range (MeasureTheory.intLatticePoint (d := k))

/-- Definitional unfolding of `Papers.arxiv_2002_02324.intLatticeRange`. -/
theorem intLatticeRange_def (k : ℕ) :
    intLatticeRange k = Set.range (MeasureTheory.intLatticePoint (d := k)) := by
  rw [intLatticeRange]

@[simp, grind =]
theorem mem_intLatticeRange {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ intLatticeRange k ↔ ∃ m : Fin k → ℤ, MeasureTheory.intLatticePoint m = x := by
  rw [intLatticeRange_def, Set.mem_range]

private lemma intLatticePoint_neg {k : ℕ} (m : Fin k → ℤ) :
    MeasureTheory.intLatticePoint (-m) = -MeasureTheory.intLatticePoint m := by
  ext i
  simp

/-- The origin belongs to the integer lattice `intLatticeRange k`. -/
@[grind .]
theorem zero_mem_intLatticeRange (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈ intLatticeRange k := by
  rw [mem_intLatticeRange]
  exact ⟨0, MeasureTheory.intLatticePoint_zero⟩

/-- The integer lattice `intLatticeRange k` is invariant under negation. -/
@[grind =]
theorem neg_mem_intLatticeRange_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} :
    -x ∈ intLatticeRange k ↔ x ∈ intLatticeRange k := by
  simp only [mem_intLatticeRange]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    exact ⟨-m, by rw [intLatticePoint_neg, hm, neg_neg]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨-m, intLatticePoint_neg m⟩

/-- If `η ∉ ℤ^k`, then `m + η ≠ 0` for every integer vector `m ∈ ℤ^k`. -/
theorem intLatticePoint_add_ne_zero_of_notMem {k : ℕ} {η : EuclideanSpace ℝ (Fin k)}
    (hη : η ∉ intLatticeRange k) (m : Fin k → ℤ) :
    MeasureTheory.intLatticePoint m + η ≠ 0 := by
  intro h0
  apply hη
  rw [mem_intLatticeRange]
  refine ⟨-m, ?_⟩
  rw [intLatticePoint_neg]
  exact neg_eq_iff_add_eq_zero.mpr h0

private def stdOrthonormalBasisFin (k : ℕ) :
    OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
  EuclideanSpace.basisFun (Fin k) ℝ

private abbrev stdIntSubmodule (k : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
  Submodule.span ℤ (Set.range (stdOrthonormalBasisFin k).toBasis)

private def intLatticeSpanEquiv (k : ℕ) : (Fin k → ℤ) ≃ₗ[ℤ] stdIntSubmodule k :=
  ((stdOrthonormalBasisFin k).toBasis.restrictScalars ℤ).equivFun.symm

private lemma coe_intLatticeSpanEquiv {k : ℕ} (m : Fin k → ℤ) :
    ((intLatticeSpanEquiv k m : stdIntSubmodule k) : EuclideanSpace ℝ (Fin k)) =
      MeasureTheory.intLatticePoint m := by
  ext i
  have hrepr :
      (stdOrthonormalBasisFin k).repr
          ((intLatticeSpanEquiv k m : stdIntSubmodule k) : EuclideanSpace ℝ (Fin k)) i = m i := by
    rw [← (stdOrthonormalBasisFin k).coe_toBasis_repr_apply,
      ← (stdOrthonormalBasisFin k).toBasis.restrictScalars_repr_apply ℤ, intLatticeSpanEquiv,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  simpa [stdOrthonormalBasisFin] using hrepr

private lemma norm_exp_two_pi_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- For every `η, ξ ∈ ℝ^k` and Schwartz function `φ ∈ 𝓢(ℝ^k, ℂ)`, the modulated-shifted lattice
series `m ↦ e^{2π i ⟪m, ξ⟫} φ(m + η)` is absolutely summable over `ℤ^k`. -/
theorem summable_norm_modulatedShiftedComb_term {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k))
    (φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    Summable fun m : Fin k → ℤ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
        φ (MeasureTheory.intLatticePoint m + η)‖ := by
  have hlat : Summable fun ℓ : stdIntSubmodule k ↦ ‖φ (η + (ℓ : EuclideanSpace ℝ (Fin k)))‖ :=
    ZLattice.summable_norm_poisson_left (stdIntSubmodule k) φ η
  refine ((intLatticeSpanEquiv k).toEquiv.summable_iff.mpr hlat).congr fun m ↦ ?_
  dsimp only [Function.comp_def, LinearEquiv.coe_toEquiv]
  rw [coe_intLatticeSpanEquiv, add_comm η, norm_mul, norm_exp_two_pi_I_mul_ofReal, one_mul]

/-- For every `η, ξ ∈ ℝ^k` and Schwartz function `φ ∈ 𝓢(ℝ^k, ℂ)`, the modulated-shifted lattice
series `m ↦ e^{2π i ⟪m, ξ⟫} φ(m + η)` is summable over `ℤ^k`. -/
theorem summable_modulatedShiftedComb_term {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k))
    (φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    Summable fun m : Fin k → ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
        φ (MeasureTheory.intLatticePoint m + η) :=
  (summable_norm_modulatedShiftedComb_term η ξ φ).of_norm

private lemma summable_one_add_norm_intLatticePoint_pow_inv (k : ℕ) :
    Summable fun m : Fin k → ℤ ↦
      ((1 + ‖MeasureTheory.intLatticePoint m‖) ^ (k + 1))⁻¹ := by
  have hrank : Module.finrank ℤ (stdIntSubmodule k) = k := by
    rw [Module.finrank_eq_card_basis ((stdOrthonormalBasisFin k).toBasis.restrictScalars ℤ),
      Fintype.card_fin]
  have hlat : Summable fun ℓ : stdIntSubmodule k ↦
      ((1 + ‖(ℓ : EuclideanSpace ℝ (Fin k))‖) ^ (k + 1))⁻¹ :=
    ZLattice.summable_one_add_norm_pow_inv (stdIntSubmodule k) (r := k + 1) (by omega)
  refine ((intLatticeSpanEquiv k).toEquiv.summable_iff.mpr hlat).congr fun m ↦ ?_
  dsimp only [Function.comp_def, LinearEquiv.coe_toEquiv]
  rw [coe_intLatticeSpanEquiv]

/-- The modulated-shifted integer lattice Dirac comb
`μ_{(η, ξ)} = ∑_{m ∈ ℤ^k} e^{2π i ⟪m, ξ⟫} δ_{m + η}` as a tempered distribution in
`𝓢'(EuclideanSpace ℝ (Fin k), ℂ)`. -/
def modulatedShiftedComb {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    𝓢'(EuclideanSpace ℝ (Fin k), ℂ) :=
  let Φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) →ₗ[ℂ] ℂ :=
    { toFun φ := ∑' m : Fin k → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
          φ (MeasureTheory.intLatticePoint m + η)
      map_add' φ ψ := by
        have hφ := summable_modulatedShiftedComb_term η ξ φ
        have hψ := summable_modulatedShiftedComb_term η ξ ψ
        rw [← hφ.tsum_add hψ]
        exact tsum_congr fun m ↦ by simp [mul_add]
      map_smul' c φ := by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by simp [mul_left_comm] }
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    { toLinearMap := Φ
      cont := by
        let r : ℕ := k + 1
        let s : Finset (ℕ × ℕ) := Finset.Iic (r, 0)
        have hinv : Summable fun m : Fin k → ℤ ↦
            ((1 + ‖MeasureTheory.intLatticePoint m‖) ^ r)⁻¹ :=
          summable_one_add_norm_intLatticePoint_pow_inv k
        let S₀ : ℝ := ∑' m : Fin k → ℤ, ((1 + ‖MeasureTheory.intLatticePoint m‖) ^ r)⁻¹
        have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
        let C : ℝ := (2 * (1 + ‖η‖)) ^ r * S₀
        have hC : 0 ≤ C := by positivity
        refine WithSeminorms.continuous_of_isBounded
          (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin k)) ℂ)
          (norm_withSeminorms ℂ ℂ) Φ (fun _ ↦ ⟨s, ⟨C, hC⟩, fun φ ↦ ?_⟩)
        change ‖Φ φ‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin k)) ℂ)) φ
        set P : ℝ := (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin k)) ℂ)) φ
        refine (norm_tsum_le_tsum_norm (summable_norm_modulatedShiftedComb_term η ξ φ)).trans ?_
        have hdom : ∀ m : Fin k → ℤ,
            ‖Complex.exp
                (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
              φ (MeasureTheory.intLatticePoint m + η)‖ ≤
              ((2 * (1 + ‖η‖)) ^ r * P) * ((1 + ‖MeasureTheory.intLatticePoint m‖) ^ r)⁻¹ := by
          intro m
          rw [norm_mul, norm_exp_two_pi_I_mul_ofReal, one_mul]
          set x : EuclideanSpace ℝ (Fin k) := MeasureTheory.intLatticePoint m
          have hpeetre : 1 + ‖x‖ ≤ (1 + ‖η‖) * (1 + ‖x + η‖) := by
            have htri := norm_sub_le (x + η) η
            rw [add_sub_cancel_right] at htri
            nlinarith [norm_nonneg η, norm_nonneg (x + η)]
          have hdecay : (1 + ‖x + η‖) ^ r * ‖φ (x + η)‖ ≤ 2 ^ r * P := by
            have hfam :
                schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin k)) ℂ =
                  fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2 :=
              funext fun ⟨a, b⟩ ↦ SchwartzMap.schwartzSeminormFamily_apply _ _ _ a b
            simpa [s, P, hfam] using
              φ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r, 0)) (k := r) (n := 0)
                le_rfl le_rfl (x + η)
          have hpos : 0 < (1 + ‖x‖) ^ r := by positivity
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          calc ‖φ (x + η)‖ * (1 + ‖x‖) ^ r
              ≤ ‖φ (x + η)‖ * ((1 + ‖η‖) ^ r * (1 + ‖x + η‖) ^ r) := by
                rw [← mul_pow]
                gcongr
            _ = (1 + ‖η‖) ^ r * ((1 + ‖x + η‖) ^ r * ‖φ (x + η)‖) := by ring
            _ ≤ (1 + ‖η‖) ^ r * (2 ^ r * P) := by gcongr
            _ = (2 * (1 + ‖η‖)) ^ r * P := by rw [mul_pow]; ring
        refine ((summable_norm_modulatedShiftedComb_term η ξ φ).tsum_le_tsum hdom
          (hinv.mul_left _)).trans_eq ?_
        rw [tsum_mul_left]
        dsimp only [C, S₀]
        ring }

@[simp, grind =]
theorem modulatedShiftedComb_apply {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k))
    (φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    modulatedShiftedComb η ξ φ =
      ∑' m : Fin k → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
          φ (MeasureTheory.intLatticePoint m + η) := by
  rw [modulatedShiftedComb]
  rfl

/-- Function-level characterization of `Papers.arxiv_2002_02324.modulatedShiftedComb`. -/
theorem modulatedShiftedComb_def {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    ⇑(modulatedShiftedComb η ξ) = fun φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) ↦
      ∑' m : Fin k → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
          φ (MeasureTheory.intLatticePoint m + η) :=
  funext (modulatedShiftedComb_apply η ξ)

/-- **Multidimensional twisted-shifted Poisson summation duality**: the distributional Fourier
transform of `μ_{(η, ξ)}` is `e^{-2π i ⟪η, ξ⟫} μ_{(ξ, -η)}`. -/
theorem fourier_modulatedShiftedComb {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    𝓕 (modulatedShiftedComb η ξ) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) • modulatedShiftedComb ξ (-η) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, modulatedShiftedComb_apply, smul_apply, smul_eq_mul,
    modulatedShiftedComb_apply]
  let g : EuclideanSpace ℝ (Fin k) → ℂ :=
    fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪x, η⟫ : ℂ))
  have hg_temp : g.HasTemperateGrowth := by
    have heq : g = fun x : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp ((⟪x, (-(2 * Real.pi)) • η⟫ : ℂ) * Complex.I) := by
      ext x
      dsimp only [g]
      congr 1
      rw [real_inner_smul_right]
      push_cast
      ring
    rw [heq]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  let f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := SchwartzMap.smulLeftCLM ℂ g φ
  have hf_apply : ∀ x : EuclideanSpace ℝ (Fin k), f x = g x * φ x := fun x ↦ by
    simpa [f] using SchwartzMap.smulLeftCLM_apply_apply hg_temp φ x
  have hF : ∀ y : EuclideanSpace ℝ (Fin k),
      𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) y = (𝓕 φ) (y + η) := by
    intro y
    have hmod : (f : EuclideanSpace ℝ (Fin k) → ℂ) =
        fun x ↦ Real.fourierChar ⟪x, -η⟫ • (φ x : ℂ) := by
      ext x
      rw [hf_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_neg_right]
      dsimp only [g]
      congr 2
      push_cast
      ring
    rw [hmod, TauCeti.fourier_fourierChar_smul, sub_neg_eq_add, SchwartzMap.fourier_coe]
  have hps := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis f (stdOrthonormalBasisFin k) ξ
  rw [← (stdOrthonormalBasisFin k).coe_toBasis] at hps
  have hlhs :
      ∑' ℓ : stdIntSubmodule k, f (ξ + (ℓ : EuclideanSpace ℝ (Fin k))) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) *
          ∑' m : Fin k → ℤ,
            Complex.exp
                (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, -η⟫ : ℂ)) *
              φ (MeasureTheory.intLatticePoint m + ξ) := by
    rw [← (intLatticeSpanEquiv k).toEquiv.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [LinearEquiv.coe_toEquiv, coe_intLatticeSpanEquiv, hf_apply]
    have hexp :
        g (ξ + MeasureTheory.intLatticePoint m) =
          Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) *
            Complex.exp
              (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, -η⟫ : ℂ)) := by
      dsimp only [g]
      rw [← Complex.exp_add]
      congr 1
      rw [inner_add_left, real_inner_comm ξ η, inner_neg_right]
      push_cast
      ring
    rw [hexp, add_comm ξ, mul_assoc]
  have hrhs :
      ∑' ℓ : stdIntSubmodule k,
          𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ) (ℓ : EuclideanSpace ℝ (Fin k)) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, (ℓ : EuclideanSpace ℝ (Fin k))⟫ : ℂ)) =
        ∑' m : Fin k → ℤ,
          Complex.exp
              (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) *
            (𝓕 φ) (MeasureTheory.intLatticePoint m + η) := by
    rw [← (intLatticeSpanEquiv k).toEquiv.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [LinearEquiv.coe_toEquiv, coe_intLatticeSpanEquiv, hF,
      real_inner_comm ξ (MeasureTheory.intLatticePoint m), mul_comm]
  exact (hrhs.symm.trans hps.symm).trans hlhs

/-- **Multidimensional Poisson summation in distribution form**: the unshifted integer lattice
comb `modulatedShiftedComb 0 0` is invariant under the distributional Fourier transform. -/
@[simp]
theorem fourier_modulatedShiftedComb_zero_zero {k : ℕ} :
    𝓕 (modulatedShiftedComb (0 : EuclideanSpace ℝ (Fin k)) 0) = modulatedShiftedComb 0 0 := by
  rw [fourier_modulatedShiftedComb]
  simp

/-- Atomic weight function on `ℝ^k` assigning `e^{2π i ⟪m, ξ⟫}` to `m + η` (`m ∈ ℤ^k`) and `0` off
the shifted lattice `ℤ^k + η`. -/
def modulatedShiftedWeight {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) → ℂ :=
  Function.extend (fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η)
    (fun m : Fin k → ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)))
    0

/-- Definitional unfolding of `Papers.arxiv_2002_02324.modulatedShiftedWeight`. -/
theorem modulatedShiftedWeight_def {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    modulatedShiftedWeight η ξ =
      Function.extend (fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η)
        (fun m : Fin k → ℤ ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)))
        0 := by
  rw [modulatedShiftedWeight]

private lemma intLatticePoint_add_injective {k : ℕ} (η : EuclideanSpace ℝ (Fin k)) :
    Function.Injective (fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η) :=
  (add_left_injective η).comp MeasureTheory.intLatticePoint_injective

@[simp, grind =]
theorem modulatedShiftedWeight_apply_intLatticePoint_add {k : ℕ}
    (η ξ : EuclideanSpace ℝ (Fin k)) (m : Fin k → ℤ) :
    modulatedShiftedWeight η ξ (MeasureTheory.intLatticePoint m + η) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) := by
  rw [modulatedShiftedWeight_def]
  exact (intLatticePoint_add_injective η).extend_apply _ _ m

/-- Off the shifted lattice `ℤ^k + η`, `modulatedShiftedWeight η ξ` evaluates to `0`. -/
theorem modulatedShiftedWeight_apply_of_notMem_range {k : ℕ}
    (η ξ x : EuclideanSpace ℝ (Fin k))
    (hx : x ∉ Set.range fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η) :
    modulatedShiftedWeight η ξ x = 0 := by
  rw [modulatedShiftedWeight_def, Function.extend_apply' _ _ _ hx, Pi.zero_apply]

/-- The support of `modulatedShiftedWeight η ξ` is the shifted integer lattice `ℤ^k + η`. -/
@[simp, grind =]
theorem support_modulatedShiftedWeight {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    Function.support (modulatedShiftedWeight η ξ) =
      Set.range fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η := by
  ext x
  rw [Function.mem_support]
  by_cases hx : x ∈ Set.range fun m : Fin k → ℤ ↦ MeasureTheory.intLatticePoint m + η
  · obtain ⟨m, rfl⟩ := hx
    rw [modulatedShiftedWeight_apply_intLatticePoint_add]
    exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ Complex.exp_ne_zero _⟩
  · rw [modulatedShiftedWeight_apply_of_notMem_range η ξ x hx]
    simp [hx]

/-- The support of `modulatedShiftedWeight η ξ` is locally finite in `ℝ^k`. -/
theorem isLocallyFiniteSet_modulatedShiftedWeight {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    IsLocallyFiniteSet (Function.support (modulatedShiftedWeight η ξ)) := by
  rw [support_modulatedShiftedWeight]
  exact isLocallyFiniteSet_range_intLatticePoint_add k η

/-- For `η = 0`, `modulatedShiftedWeight 0 ξ` takes the value `1` at the origin. -/
@[simp, grind =]
theorem modulatedShiftedWeight_zero_left_apply_zero {k : ℕ} (ξ : EuclideanSpace ℝ (Fin k)) :
    modulatedShiftedWeight 0 ξ 0 = 1 := by
  simpa using modulatedShiftedWeight_apply_intLatticePoint_add 0 ξ 0

/-- For `η = 0` and `ξ = 0`, `modulatedShiftedWeight 0 0` equals `1` at every integer lattice
point. -/
@[simp, grind =]
theorem modulatedShiftedWeight_zero_zero_intLatticePoint {k : ℕ} (m : Fin k → ℤ) :
    modulatedShiftedWeight (0 : EuclideanSpace ℝ (Fin k)) 0 (MeasureTheory.intLatticePoint m) =
      1 := by
  simpa using modulatedShiftedWeight_apply_intLatticePoint_add 0 0 m

/-- If `η ∉ ℤ^k`, then `modulatedShiftedWeight η ξ` vanishes at the origin. -/
theorem modulatedShiftedWeight_apply_zero_of_notMem {k : ℕ} {η : EuclideanSpace ℝ (Fin k)}
    (hη : η ∉ intLatticeRange k) (ξ : EuclideanSpace ℝ (Fin k)) :
    modulatedShiftedWeight η ξ 0 = 0 := by
  refine modulatedShiftedWeight_apply_of_notMem_range η ξ 0 ?_
  rintro ⟨m, hm⟩
  exact intLatticePoint_add_ne_zero_of_notMem hη m hm

/-- Restricting the tempered lattice comb `modulatedShiftedComb η ξ` to classical test functions
via `TemperedDistribution.toDistributionLM` yields the pure point distribution
`atomicDistribution (modulatedShiftedWeight η ξ) _`. -/
theorem toDistributionLM_modulatedShiftedComb {k : ℕ} (η ξ : EuclideanSpace ℝ (Fin k)) :
    TemperedDistribution.toDistributionLM (modulatedShiftedComb η ξ) =
      atomicDistribution (modulatedShiftedWeight η ξ)
        (isLocallyFiniteSet_modulatedShiftedWeight η ξ) := by
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, modulatedShiftedComb_apply,
    atomicDistribution_apply]
  have htsum := (intLatticePoint_add_injective η).tsum_eq
    (f := fun x : EuclideanSpace ℝ (Fin k) ↦ modulatedShiftedWeight η ξ x * (φ x : ℂ))
    (fun x hx ↦ by
      rw [Function.mem_support] at hx
      have hne : modulatedShiftedWeight η ξ x ≠ 0 := left_ne_zero_of_mul hx
      rwa [← support_modulatedShiftedWeight])
  rw [← htsum]
  refine tsum_congr fun m ↦ ?_
  rw [modulatedShiftedWeight_apply_intLatticePoint_add, TestFunction.toSchwartzCLM_apply]

/-- Classical atomic restriction of the Fourier transform `𝓕 (modulatedShiftedComb η ξ)`. -/
theorem toDistributionLM_fourier_modulatedShiftedComb {k : ℕ}
    (η ξ : EuclideanSpace ℝ (Fin k)) :
    TemperedDistribution.toDistributionLM (𝓕 (modulatedShiftedComb η ξ)) =
      atomicDistribution
        (Complex.exp (-2 * Real.pi * Complex.I * (⟪η, ξ⟫ : ℂ)) •
          modulatedShiftedWeight ξ (-η))
        ((isLocallyFiniteSet_modulatedShiftedWeight ξ (-η)).mono
          (Function.support_const_smul_subset _ _)) := by
  rw [fourier_modulatedShiftedComb, map_smul, toDistributionLM_modulatedShiftedComb,
    smul_atomicDistribution]

/-- Reindexing `radialSigmaDist` of `modulatedShiftedWeight η ξ` over `m : Fin k → ℤ`. -/
theorem radialSigmaDist_modulatedShiftedWeight_apply {k : ℕ}
    (η ξ : EuclideanSpace ℝ (Fin k)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialSigmaDist (modulatedShiftedWeight η ξ)
        (isLocallyFiniteSet_modulatedShiftedWeight η ξ) φ =
      -2 * modulatedShiftedWeight η ξ 0 * complexDeltaDeriv 0 1 φ +
        ∑' m : Fin k → ℤ,
          if MeasureTheory.intLatticePoint m + η = 0 then 0
          else (Complex.exp
              (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) /
            (‖MeasureTheory.intLatticePoint m + η‖ : ℂ)) *
              ((φ ‖MeasureTheory.intLatticePoint m + η‖ : ℂ) -
                (φ (-‖MeasureTheory.intLatticePoint m + η‖) : ℂ)) := by
  rw [radialSigmaDist_apply]
  congr 1
  have htsum := (intLatticePoint_add_injective η).tsum_eq
    (f := fun x : EuclideanSpace ℝ (Fin k) ↦
      if x = 0 then (0 : ℂ)
      else (modulatedShiftedWeight η ξ x / (‖x‖ : ℂ)) * ((φ ‖x‖ : ℂ) - (φ (-‖x‖) : ℂ)))
    (fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      split_ifs with hx0
      · rfl
      · simp [modulatedShiftedWeight_apply_of_notMem_range η ξ x hnot])
  rw [← htsum]
  refine tsum_congr fun m ↦ ?_
  rw [modulatedShiftedWeight_apply_intLatticePoint_add]

/-- Reindexing `radialDualDist` of `modulatedShiftedWeight η ξ` over `m : Fin k → ℤ`. -/
theorem radialDualDist_modulatedShiftedWeight_apply (k : ℕ)
    (η ξ : EuclideanSpace ℝ (Fin k)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialDualDist k (modulatedShiftedWeight η ξ)
        (isLocallyFiniteSet_modulatedShiftedWeight η ξ) φ =
      2 * Complex.I * modulatedShiftedWeight η ξ 0 * (alphaCoeff k : ℂ) *
          complexDeltaDeriv 0 (k - 2) φ -
        Complex.I * ∑' m : Fin k → ℤ,
          if MeasureTheory.intLatticePoint m + η = 0 then 0
          else (Complex.exp
              (2 * Real.pi * Complex.I * (⟪MeasureTheory.intLatticePoint m, ξ⟫ : ℂ)) /
            (‖MeasureTheory.intLatticePoint m + η‖ : ℂ) ^ (k - 2)) *
              ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
                (betaCoeff j k : ℂ) * (‖MeasureTheory.intLatticePoint m + η‖ : ℂ) ^ j *
                  ((-1 : ℂ) ^ j *
                      complexDeltaDeriv ‖MeasureTheory.intLatticePoint m + η‖ j φ -
                    complexDeltaDeriv (-‖MeasureTheory.intLatticePoint m + η‖) j φ) := by
  rw [radialDualDist_apply]
  congr 2
  have htsum := (intLatticePoint_add_injective η).tsum_eq
    (f := fun s : EuclideanSpace ℝ (Fin k) ↦
      if s = 0 then (0 : ℂ)
      else (modulatedShiftedWeight η ξ s / (‖s‖ : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖s‖ : ℂ) ^ j *
            ((-1 : ℂ) ^ j * complexDeltaDeriv ‖s‖ j φ -
              complexDeltaDeriv (-‖s‖) j φ))
    (fun s hs ↦ by
      rw [Function.mem_support] at hs
      by_contra hnot
      apply hs
      split_ifs with hs0
      · rfl
      · simp [modulatedShiftedWeight_apply_of_notMem_range η ξ s hnot])
  rw [← htsum]
  refine tsum_congr fun m ↦ ?_
  rw [modulatedShiftedWeight_apply_intLatticePoint_add]

end ModulatedShiftedComb

end Papers.arxiv_2002_02324
