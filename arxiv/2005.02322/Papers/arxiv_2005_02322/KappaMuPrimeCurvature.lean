module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibakar Dey, "Almost Kenmotsu metric as
   Ricci-Yamabe soliton", arXiv:2005.02322, https://arxiv.org/abs/2005.02322. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_02322.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# `(k, μ)'`-Almost Kenmotsu Eigenspaces, Spectral Projectors, and Adapted Bases (`arXiv:2005.02322`)

Formalizes the Section 3 spectral decomposition of `h'`, the positive eigenvalue `δ = √(-(k + 1))`,
smooth orthogonal spectral projectors `P₊, P₋`, eigenspace dimensions `n`, spectrum `{0, δ, -δ}`,
and existence of adapted orthonormal bases `{ξ, e_i, φ e_i}` in Dibakar Dey, *"Almost Kenmotsu
metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».deltaOf`: the positive eigenvalue parameter `δ = √(-(k + 1))`.
- `Papers.«arxiv-2005.02322».hPrime_eigenvalue_sq`, `kappa_lt_neg_one_of_hPrime_ne_zero`,
  `mu_eq_neg_two_of_hPrime_ne_zero`, `hPrime_ne_zero_forall`.
- `Papers.«arxiv-2005.02322».hPrimeProjPos`, `hPrimeProjNeg`: smooth spectral projectors onto the
  orthogonal eigenspaces `[δ]'` and `[-δ]'`, together with dimension theorems
  (`finrank_hPrimeEigenspace_pos`, `finrank_hPrimeEigenspace_neg`), spectrum theorem
  (`hPrime_eigenvalues_eq`), and adapted basis (`exists_adaptedOrthonormalBasis_hPrime`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

/-! ### 1. Eigenvalues, Spectral Projectors, and Adapted Orthonormal Bases -/

section DeltaAndEigenvalues

/-- The positive eigenvalue parameter `δ = √(-(k + 1))` of `h'` on a `(k, μ)'`-almost Kenmotsu
manifold (`main.tex` line 189). -/
@[expose] def deltaOf (k : ℝ) : ℝ := Real.sqrt (-(k + 1))

/-- Unfolding lemma for `deltaOf`. -/
theorem deltaOf_def (k : ℝ) : deltaOf k = Real.sqrt (-(k + 1)) := rfl

/-- For `k ≤ -1`, `(deltaOf k) ^ 2 = -(k + 1)`. -/
theorem deltaOf_sq {k : ℝ} (hk : k ≤ -1) : deltaOf k ^ 2 = -(k + 1) := by
  rw [deltaOf_def]
  exact Real.sq_sqrt (by linarith)

/-- For `k < -1`, `0 < deltaOf k`. -/
theorem deltaOf_pos {k : ℝ} (hk : k < -1) : 0 < deltaOf k := by
  rw [deltaOf_def]
  exact Real.sqrt_pos.mpr (by linarith)

/-- For `k < -1`, `deltaOf k ≠ 0`. -/
theorem deltaOf_ne_zero {k : ℝ} (hk : k < -1) : deltaOf k ≠ 0 :=
  (deltaOf_pos hk).ne'

end DeltaAndEigenvalues

section ProjectorDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mem_hPrimeEigenspace_neg_of_mem {S : AlmostContactMetricStructure I M}
    {δ : ℝ} {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S δ x) :
    -u ∈ hPrimeEigenspace S δ x :=
  (hPrimeEigenspace S δ x).neg_mem hu

/-- Spectral projector onto `[δ]'_x` for `k < -1`:
`P₊ = (1 / 2) (-φ² + δ⁻¹ h')`. -/
@[expose] def hPrimeProjPos (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (-(S.φ x).comp (S.φ x) + (deltaOf k)⁻¹ • S.hPrime x)

/-- Spectral projector onto `[-δ]'_x` for `k < -1`:
`P₋ = (1 / 2) (-φ² - δ⁻¹ h')`. -/
@[expose] def hPrimeProjNeg (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (-(S.φ x).comp (S.φ x) - (deltaOf k)⁻¹ • S.hPrime x)

/-- Unfolding lemma for `hPrimeProjPos`. -/
theorem hPrimeProjPos_def (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M) :
    hPrimeProjPos S k x =
      (1 / 2 : ℝ) • (-(S.φ x).comp (S.φ x) + (deltaOf k)⁻¹ • S.hPrime x) := rfl

/-- Unfolding lemma for `hPrimeProjNeg`. -/
theorem hPrimeProjNeg_def (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M) :
    hPrimeProjNeg S k x =
      (1 / 2 : ℝ) • (-(S.φ x).comp (S.φ x) - (deltaOf k)⁻¹ • S.hPrime x) := rfl

/-- Evaluation formula for `hPrimeProjPos`. -/
@[simp]
theorem hPrimeProjPos_apply (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M)
    (u : TangentSpace I x) :
    hPrimeProjPos S k x u =
      (1 / 2 : ℝ) • (-S.φ x (S.φ x u) + (deltaOf k)⁻¹ • S.hPrime x u) := rfl

/-- Evaluation formula for `hPrimeProjNeg`. -/
@[simp]
theorem hPrimeProjNeg_apply (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M)
    (u : TangentSpace I x) :
    hPrimeProjNeg S k x u =
      (1 / 2 : ℝ) • (-S.φ x (S.φ x u) - (deltaOf k)⁻¹ • S.hPrime x u) := rfl

private theorem hPrime_comp_φ_sq_eq (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    S.hPrime x (S.φ x (S.φ x u)) = -S.hPrime x u := by
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, S.hPrime_ξ, smul_zero, add_zero]

/-- `hPrimeProjPos` fixes elements of `[δ]'_x`. -/
theorem hPrimeProjPos_eq_self {S : AlmostContactMetricStructure I M} {k : ℝ} (hk : k < -1)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (deltaOf k) x) :
    hPrimeProjPos S k x u = u := by
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  rw [mem_hPrimeEigenspace] at hu
  simp only [hPrimeProjPos_apply, S.φ_apply_φ, hu.1, zero_smul, add_zero, neg_neg, hu.2,
    smul_smul, inv_mul_cancel₀ hδ, one_smul]
  module

/-- `hPrimeProjNeg` fixes elements of `[-δ]'_x`. -/
theorem hPrimeProjNeg_eq_self {S : AlmostContactMetricStructure I M} {k : ℝ} (hk : k < -1)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x) :
    hPrimeProjNeg S k x u = u := by
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  rw [mem_hPrimeEigenspace] at hu
  simp only [hPrimeProjNeg_apply, S.φ_apply_φ, hu.1, zero_smul, add_zero, neg_neg, hu.2,
    neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hδ, one_smul, sub_neg_eq_add]
  module

/-- `hPrimeProjPos` annihilates `[-δ]'_x`. -/
theorem hPrimeProjPos_of_mem_neg {S : AlmostContactMetricStructure I M} {k : ℝ} (hk : k < -1)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x) :
    hPrimeProjPos S k x u = 0 := by
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  rw [mem_hPrimeEigenspace] at hu
  simp only [hPrimeProjPos_apply, S.φ_apply_φ, hu.1, zero_smul, add_zero, neg_neg, hu.2,
    neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hδ, one_smul, add_neg_cancel, smul_zero]

/-- `hPrimeProjNeg` annihilates `[δ]'_x`. -/
theorem hPrimeProjNeg_of_mem_pos {S : AlmostContactMetricStructure I M} {k : ℝ} (hk : k < -1)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (deltaOf k) x) :
    hPrimeProjNeg S k x u = 0 := by
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  rw [mem_hPrimeEigenspace] at hu
  simp only [hPrimeProjNeg_apply, S.φ_apply_φ, hu.1, zero_smul, add_zero, neg_neg, hu.2,
    smul_smul, inv_mul_cancel₀ hδ, one_smul, sub_self, smul_zero]

/-- `hPrimeProjPos` annihilates `ξ`. -/
theorem hPrimeProjPos_ξ (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M) :
    hPrimeProjPos S k x (S.ξ x) = 0 := by
  simp [hPrimeProjPos_apply]

/-- `hPrimeProjNeg` annihilates `ξ`. -/
theorem hPrimeProjNeg_ξ (S : AlmostContactMetricStructure I M) (k : ℝ) (x : M) :
    hPrimeProjNeg S k x (S.ξ x) = 0 := by
  simp [hPrimeProjNeg_apply]

/-- Orthogonal eigenspace decomposition `u = η(u) ξ + P₊ u + P₋ u`. -/
theorem eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg (S : AlmostContactMetricStructure I M)
    (k : ℝ) (x : M) (u : TangentSpace I x) :
    u = S.η x u • S.ξ x + hPrimeProjPos S k x u + hPrimeProjNeg S k x u := by
  simp only [hPrimeProjPos_apply, hPrimeProjNeg_apply, S.φ_apply_φ]
  module

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem finrank_contactDist {S : AlmostContactMetricStructure I M} {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ (contactDist S x) = 2 * n := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
  have hrange : LinearMap.range (S.η x) = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
  have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  rw [hrange, finrank_top, Module.finrank_self, htx] at hsum
  rw [contactDist_def]
  omega

end ProjectorDefs

section EigenspaceStructure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a `(k, μ)'`-almost Kenmotsu manifold, any nonzero horizontal eigenvector `u ∈ 𝓓_x` of
`h'_x` with eigenvalue `δ₀` satisfies `δ₀ ^ 2 = -(k + 1)` (`main.tex` line 189). -/
theorem hPrime_eigenvalue_sq {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {x : M} {u : TangentSpace I x} (hu0 : u ≠ 0)
    (huD : u ∈ contactDist S x) {δ₀ : ℝ} (hu : S.hPrime x u = δ₀ • u) :
    δ₀ ^ 2 = -(k + 1) := by
  have hsq := hKM.hPrime_sq_eq x u
  rw [hu, map_smul, hu, smul_smul, S.φ_apply_φ, (mem_contactDist S x u).mp huD, zero_smul,
    add_zero, smul_neg, ← neg_smul] at hsq
  have hdiff : (δ₀ ^ 2 - -(k + 1)) • u = 0 := by
    rw [sub_smul, neg_smul, sub_neg_eq_add, show δ₀ ^ 2 = δ₀ * δ₀ from sq δ₀, hsq,
      neg_smul, neg_add_cancel]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hu0)

/-- Existence of a nonzero horizontal eigenvector of `h'` forces `k ≤ -1` and
`δ₀ = deltaOf k ∨ δ₀ = -deltaOf k` (`main.tex` line 189). -/
theorem kappa_le_neg_one_and_eigenvalue_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {x : M} {u : TangentSpace I x} (hu0 : u ≠ 0)
    (huD : u ∈ contactDist S x) {δ₀ : ℝ} (hu : S.hPrime x u = δ₀ • u) :
    k ≤ -1 ∧ (δ₀ = deltaOf k ∨ δ₀ = -deltaOf k) := by
  have hsq := hPrime_eigenvalue_sq hKM hu0 huD hu
  have hk : k ≤ -1 := by nlinarith [sq_nonneg δ₀]
  have hdsq : δ₀ ^ 2 = deltaOf k ^ 2 := by rw [hsq, deltaOf_sq hk]
  exact ⟨hk, sq_eq_sq_iff_eq_or_eq_neg.mp hdsq⟩

/-- On a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` at some point, necessarily `k < -1`. -/
theorem kappa_lt_neg_one_of_hPrime_ne_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x : M, S.hPrime x ≠ 0) :
    k < -1 := by
  obtain ⟨x, hx⟩ := hne
  have hux : ∃ u : TangentSpace I x, S.hPrime x u ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hx (LinearMap.ext h0)
  obtain ⟨u, hu⟩ := hux
  let v : TangentSpace I x := u - S.η x u • S.ξ x
  have hvη : S.η x v = 0 := by simp [v]
  have hhv : S.hPrime x v = S.hPrime x u := by simp [v, S.hPrime_ξ]
  have hv0 : v ≠ 0 := fun hz ↦ hu (by rw [← hhv, hz, map_zero])
  have hpos_v : 0 < inner ℝ v v :=
    lt_of_le_of_ne real_inner_self_nonneg fun hz ↦ hv0 (inner_self_eq_zero.mp hz.symm)
  have hpos_hv : 0 < inner ℝ (S.hPrime x v) (S.hPrime x v) :=
    lt_of_le_of_ne real_inner_self_nonneg fun hz ↦
      hu (by rw [← hhv]; exact inner_self_eq_zero.mp hz.symm)
  rw [hKM.isAlmostKenmotsu.inner_hPrime_right, hKM.hPrime_sq_eq, S.φ_apply_φ, hvη, zero_smul,
    add_zero, smul_neg, inner_neg_left, real_inner_smul_left] at hpos_hv
  nlinarith

/-- On a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` at some point, necessarily `μ = -2`. -/
theorem mu_eq_neg_two_of_hPrime_ne_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x : M, S.hPrime x ≠ 0) :
    μ = -2 :=
  hKM.mu_eq_neg_two hne

/-- In dimension `2 * n + 1`, if `h' ≠ 0` at some point then `0 < n`. -/
theorem finrank_pos_of_hPrime_ne_zero {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (_hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x : M, S.hPrime x ≠ 0) :
    0 < n := by
  by_contra hn0
  have hn : n = 0 := by omega
  obtain ⟨x, hx⟩ := hne
  have hdim1 : Module.finrank ℝ (TangentSpace I x) = 1 := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim, hn]
  have hker0 : LinearMap.ker (S.η x) = ⊥ := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hrange : LinearMap.range (S.η x) = ⊤ :=
      eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
    rw [hrange, finrank_top, Module.finrank_self, hdim1] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  apply hx
  ext u
  have hu : u - S.η x u • S.ξ x ∈ LinearMap.ker (S.η x) := by simp
  rw [hker0, Submodule.mem_bot, sub_eq_zero] at hu
  rw [hu, map_smul, S.hPrime_ξ, smul_zero, LinearMap.zero_apply]

/-- On a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold, if `h' ≠ 0` at some point,
then `h'_x ≠ 0` at every point `x : M`. -/
theorem hPrime_ne_zero_forall {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) (x : M) :
    S.hPrime x ≠ 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hn := finrank_pos_of_hPrime_ne_zero hKM hdim hne
  have h1dim : 1 < Module.finrank ℝ (TangentSpace I x) := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]; omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hrange : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
      simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨u, huη⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  have hu_ne : u ≠ 0 := fun h0 ↦ hu0 (Subtype.ext h0)
  have hpos_u : 0 < inner ℝ u u :=
    lt_of_le_of_ne real_inner_self_nonneg fun hz ↦ hu_ne (inner_self_eq_zero.mp hz.symm)
  intro hzx
  have hsq := hKM.hPrime_sq_eq x u
  rw [hzx] at hsq
  simp only [LinearMap.zero_apply, S.φ_apply_φ, LinearMap.mem_ker.mp huη, zero_smul, add_zero,
    smul_neg, eq_comm, neg_eq_zero, smul_eq_zero] at hsq
  rcases hsq with hk1 | hu0'
  · linarith
  · exact hu_ne hu0'

/-- For `k < -1`, `hPrimeProjPos S k x u` lies in the `δ`-eigenspace `[δ]'_x`. -/
theorem hPrimeProjPos_mem_hPrimeEigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (x : M)
    (u : TangentSpace I x) :
    hPrimeProjPos S k x u ∈ hPrimeEigenspace S (deltaOf k) x := by
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  have hδsq : deltaOf k ^ 2 = -(k + 1) := deltaOf_sq hk.le
  rw [mem_hPrimeEigenspace]
  refine ⟨?_, ?_⟩
  · simp [hPrimeProjPos_apply, hKM.isAlmostKenmotsu.η_hPrime]
  · simp only [hPrimeProjPos_apply, map_smul, map_add, map_neg, hPrime_comp_φ_sq_eq, neg_neg,
      hKM.hPrime_sq_eq, smul_add, smul_neg, smul_smul]
    have hc1 : 1 / 2 * (deltaOf k)⁻¹ * (k + 1) = -(deltaOf k * (1 / 2)) := by
      have : -(k + 1) = deltaOf k * deltaOf k := by rw [← sq, hδsq]
      field_simp [hδ]; linarith
    have hc2 : deltaOf k * (1 / 2 * (deltaOf k)⁻¹) = 1 / 2 := by field_simp [hδ]
    rw [hc1, hc2, neg_smul]
    module

/-- For `k < -1`, `hPrimeProjNeg S k x u` lies in the `(-δ)`-eigenspace `[-δ]'_x`. -/
theorem hPrimeProjNeg_mem_hPrimeEigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (x : M)
    (u : TangentSpace I x) :
    hPrimeProjNeg S k x u ∈ hPrimeEigenspace S (-deltaOf k) x := by
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  have hδsq : deltaOf k ^ 2 = -(k + 1) := deltaOf_sq hk.le
  rw [mem_hPrimeEigenspace]
  refine ⟨?_, ?_⟩
  · simp [hPrimeProjNeg_apply, hKM.isAlmostKenmotsu.η_hPrime]
  · simp only [hPrimeProjNeg_apply, map_smul, map_sub, map_neg, hPrime_comp_φ_sq_eq, neg_neg,
      hKM.hPrime_sq_eq, smul_sub, smul_neg, smul_smul]
    have hc1 : 1 / 2 * (deltaOf k)⁻¹ * (k + 1) = -(deltaOf k * (1 / 2)) := by
      have : -(k + 1) = deltaOf k * deltaOf k := by rw [← sq, hδsq]
      field_simp [hδ]; linarith
    have hc2 : -deltaOf k * (1 / 2 * (deltaOf k)⁻¹) = -(1 / 2 : ℝ) := by field_simp [hδ]
    rw [hc1, hc2, neg_smul, neg_smul]
    module

/-- Smoothness of `x ↦ hPrimeProjPos S k x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_hPrimeProjPos_apply (S : AlmostContactMetricStructure I M) (k : ℝ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ hPrimeProjPos S k x (X x)) := by
  have h1 : CMDiff ∞ (T% fun x ↦ -S.φ x (S.φ x (X x))) :=
    (S.contMDiff_φ_apply (S.contMDiff_φ_apply hX)).neg_section
  have h2 : CMDiff ∞ (T% fun x ↦ (deltaOf k)⁻¹ • S.hPrime x (X x)) :=
    contMDiff_const.smul_section (S.contMDiff_hPrime_apply hX)
  exact (contMDiff_const.smul_section (h1.add_section h2)).congr fun x ↦
    congrArg (TotalSpace.mk' E x) rfl

/-- Smoothness of `x ↦ hPrimeProjNeg S k x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_hPrimeProjNeg_apply (S : AlmostContactMetricStructure I M) (k : ℝ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ hPrimeProjNeg S k x (X x)) := by
  have h1 : CMDiff ∞ (T% fun x ↦ -S.φ x (S.φ x (X x))) :=
    (S.contMDiff_φ_apply (S.contMDiff_φ_apply hX)).neg_section
  have h2 : CMDiff ∞ (T% fun x ↦ (deltaOf k)⁻¹ • S.hPrime x (X x)) :=
    contMDiff_const.smul_section (S.contMDiff_hPrime_apply hX)
  exact (contMDiff_const.smul_section (h1.sub_section h2)).congr fun x ↦
    congrArg (TotalSpace.mk' E x) rfl

/-- Any vector in `[δ]'_x` is orthogonal to any vector in `[-δ]'_x` when `k < -1`. -/
theorem inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg
    {S : AlmostContactMetricStructure I M}
    {k μ : ℝ} (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) {x : M}
    {u v : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (-deltaOf k) x) :
    inner ℝ u v = 0 := by
  rw [mem_hPrimeEigenspace] at hu hv
  have hδ : deltaOf k ≠ 0 := deltaOf_ne_zero hk
  have hi : deltaOf k * inner ℝ u v = -deltaOf k * inner ℝ u v := by
    calc
      deltaOf k * inner ℝ u v = inner ℝ (deltaOf k • u) v := (real_inner_smul_left u v _).symm
      _ = inner ℝ (S.hPrime x u) v := by rw [hu.2]
      _ = inner ℝ u (S.hPrime x v) := hKM.isAlmostKenmotsu.inner_hPrime_left x u v
      _ = inner ℝ u ((-deltaOf k) • v) := by rw [hv.2]
      _ = -deltaOf k * inner ℝ u v := real_inner_smul_right u v (-deltaOf k)
  have h2 : (2 * deltaOf k) * inner ℝ u v = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hδ)

/-- Mutual orthogonality of the spectral projections `P₊ u` and `P₋ v` when `k < -1`. -/
theorem inner_hPrimeProjPos_hPrimeProjNeg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (hPrimeProjPos S k x u) (hPrimeProjNeg S k x v) = 0 :=
  inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk
    (hPrimeProjPos_mem_hPrimeEigenspace hKM hk x u)
    (hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x v)

private def phiEquivPosNeg (S : AlmostContactMetricStructure I M) (hAK : S.IsAlmostKenmotsu)
    (δ : ℝ) (x : M) :
    hPrimeEigenspace S δ x ≃ₗ[ℝ] hPrimeEigenspace S (-δ) x where
  toFun u := ⟨S.φ x u, φ_mem_hPrimeEigenspace_neg hAK u.2⟩
  invFun v := ⟨-S.φ x v, mem_hPrimeEigenspace_neg_of_mem
    (by simpa only [neg_neg] using φ_mem_hPrimeEigenspace_neg hAK v.2)⟩
  map_add' u₁ u₂ := by ext; simp [map_add]
  map_smul' c u := by ext; simp [map_smul]
  left_inv u := by
    ext
    have huη : S.η x (u : TangentSpace I x) = 0 := (mem_hPrimeEigenspace S δ x u).mp u.2 |>.1
    simp [S.φ_apply_φ, huη]
  right_inv v := by
    ext
    have hvη : S.η x (v : TangentSpace I x) = 0 := (mem_hPrimeEigenspace S (-δ) x v).mp v.2 |>.1
    simp [S.φ_apply_φ, hvη]

/-- On a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `k < -1`, the positive
eigenspace `[δ]'_x` has dimension `n`. -/
theorem finrank_hPrimeEigenspace_pos {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ (hPrimeEigenspace S (deltaOf k) x) = n := by
  have hsup : hPrimeEigenspace S (deltaOf k) x ⊔ hPrimeEigenspace S (-deltaOf k) x =
      contactDist S x := by
    apply le_antisymm
    · refine sup_le ?_ ?_ <;> (rw [hPrimeEigenspace_def]; exact inf_le_left)
    · intro u hu
      have huη : S.η x u = 0 := (mem_contactDist S x u).mp hu
      have hdec := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S k x u
      rw [huη, zero_smul, zero_add] at hdec
      rw [hdec]
      exact Submodule.add_mem_sup (hPrimeProjPos_mem_hPrimeEigenspace hKM hk x u)
        (hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x u)
  have hinf : hPrimeEigenspace S (deltaOf k) x ⊓ hPrimeEigenspace S (-deltaOf k) x = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_inf] at hu
    have hi := inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu.1 hu.2
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp hi
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (hPrimeEigenspace S (deltaOf k) x) (hPrimeEigenspace S (-deltaOf k) x)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_contactDist hdim x] at hsum
  have heq : Module.finrank ℝ (hPrimeEigenspace S (deltaOf k) x) =
      Module.finrank ℝ (hPrimeEigenspace S (-deltaOf k) x) :=
    (phiEquivPosNeg S hKM.isAlmostKenmotsu (deltaOf k) x).finrank_eq
  omega

/-- On a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `k < -1`, the negative
eigenspace `[-δ]'_x` has dimension `n`. -/
theorem finrank_hPrimeEigenspace_neg {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ (hPrimeEigenspace S (-deltaOf k) x) = n := by
  rw [← (phiEquivPosNeg S hKM.isAlmostKenmotsu (deltaOf k) x).finrank_eq]
  exact finrank_hPrimeEigenspace_pos hKM hk hdim x

/-- On a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, the spectrum
of `h'_x` at every `x : M` is `{0, δ, -δ}` (`main.tex` line 189). -/
theorem hPrime_eigenvalues_eq {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) (x : M) :
    {lam : ℝ | ∃ u : TangentSpace I x, u ≠ 0 ∧ S.hPrime x u = lam • u} =
      {0, deltaOf k, -deltaOf k} := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hn := finrank_pos_of_hPrime_ne_zero hKM hdim hne
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu0, hu⟩
    rcases eq_or_ne lam 0 with rfl | hlam
    · exact Or.inl rfl
    · right
      have hη : S.η x u = 0 := by
        have h0 := hKM.isAlmostKenmotsu.η_hPrime x u
        rw [hu, map_smul, smul_eq_mul, mul_eq_zero] at h0
        exact h0.resolve_left hlam
      exact (kappa_le_neg_one_and_eigenvalue_eq hKM hu0 hη hu).2
  · rintro (rfl | rfl | rfl)
    · refine ⟨S.ξ x, ?_, by simp⟩
      intro h0
      have hn1 := S.norm_ξ x
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    · have hpos : 0 < Module.finrank ℝ (hPrimeEigenspace S (deltaOf k) x) := by
        rw [finrank_hPrimeEigenspace_pos hKM hk hdim x]; exact hn
      have : Nontrivial (hPrimeEigenspace S (deltaOf k) x) := Module.finrank_pos_iff.mp hpos
      obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : hPrimeEigenspace S (deltaOf k) x)
      exact ⟨u, fun h0 ↦ hu0 (Subtype.ext h0), (mem_hPrimeEigenspace S (deltaOf k) x u).mp hu |>.2⟩
    · have hpos : 0 < Module.finrank ℝ (hPrimeEigenspace S (-deltaOf k) x) := by
        rw [finrank_hPrimeEigenspace_neg hKM hk hdim x]; exact hn
      have : Nontrivial (hPrimeEigenspace S (-deltaOf k) x) := Module.finrank_pos_iff.mp hpos
      obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : hPrimeEigenspace S (-deltaOf k) x)
      exact ⟨u, fun h0 ↦ hu0 (Subtype.ext h0),
        (mem_hPrimeEigenspace S (-deltaOf k) x u).mp hu |>.2⟩

/-- Existence of an adapted orthonormal basis `{ξ, e_0..e_{n-1}, φ e_0..φ e_{n-1}}` of
`T_x M` with `e_i ∈ [δ]'_x` and `φ e_i ∈ [-δ]'_x` (`main.tex` line 190). -/
theorem exists_adaptedOrthonormalBasis_hPrime
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    ∃ (e : Fin n → TangentSpace I x)
      (b : OrthonormalBasis (Unit ⊕ Fin n ⊕ Fin n) ℝ (TangentSpace I x)),
      (∀ i, e i ∈ hPrimeEigenspace S (deltaOf k) x) ∧
      (∀ i, S.φ x (e i) ∈ hPrimeEigenspace S (-deltaOf k) x) ∧
      b (Sum.inl ()) = S.ξ x ∧
      (∀ i, b (Sum.inr (Sum.inl i)) = e i) ∧
      (∀ i, b (Sum.inr (Sum.inr i)) = S.φ x (e i)) := by
  have hfin_pos : Module.finrank ℝ (hPrimeEigenspace S (deltaOf k) x) = n :=
    finrank_hPrimeEigenspace_pos hKM hk hdim x
  let bpos := stdOrthonormalBasis ℝ (hPrimeEigenspace S (deltaOf k) x)
  let e : Fin n → TangentSpace I x := fun i ↦ (bpos (Fin.cast hfin_pos.symm i) : TangentSpace I x)
  have he_mem : ∀ i, e i ∈ hPrimeEigenspace S (deltaOf k) x := fun i ↦ (bpos _).2
  have hφe_mem : ∀ i, S.φ x (e i) ∈ hPrimeEigenspace S (-deltaOf k) x :=
    fun i ↦ φ_mem_hPrimeEigenspace_neg hKM.isAlmostKenmotsu (he_mem i)
  have he_inner : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    change inner ℝ (bpos (Fin.cast hfin_pos.symm i)) (bpos (Fin.cast hfin_pos.symm j)) = _
    rw [bpos.inner_eq_ite]
    simp [Fin.ext_iff]
  have hφe_inner : ∀ i j, inner ℝ (S.φ x (e i)) (S.φ x (e j)) = if i = j then 1 else 0 := by
    intro i j
    have hiη := (mem_hPrimeEigenspace S (deltaOf k) x (e i)).mp (he_mem i) |>.1
    have hjη := (mem_hPrimeEigenspace S (deltaOf k) x (e j)).mp (he_mem j) |>.1
    rw [S.inner_φ_φ', hiη, hjη, mul_zero, sub_zero, he_inner]
  let v : Unit ⊕ Fin n ⊕ Fin n → TangentSpace I x :=
    Sum.elim (fun _ ↦ S.ξ x) (Sum.elim e (fun i ↦ S.φ x (e i)))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (_ | i | i) (_ | j | j) <;> simp only [v, Sum.elim_inl, Sum.elim_inr]
    · simp
    · simp [(mem_hPrimeEigenspace S (deltaOf k) x (e j)).mp (he_mem j) |>.1]
    · simp [S.η_φ]
    · simp [(mem_hPrimeEigenspace S (deltaOf k) x (e i)).mp (he_mem i) |>.1]
    · simpa [Sum.inr.injEq, Sum.inl.injEq] using he_inner i j
    · simpa [Sum.inr.injEq] using
        inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk (he_mem i) (hφe_mem j)
    · simp [S.η_φ]
    · simpa [Sum.inr.injEq, real_inner_comm] using
        inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk (he_mem j) (hφe_mem i)
    · simpa [Sum.inr.injEq] using hφe_inner i j
  have hcard : Fintype.card (Unit ⊕ Fin n ⊕ Fin n) = Module.finrank ℝ (TangentSpace I x) := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
    simp; omega
  let bas : Module.Basis (Unit ⊕ Fin n ⊕ Fin n) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent hcard
  have hbas : (bas : Unit ⊕ Fin n ⊕ Fin n → TangentSpace I x) = v := by
    ext idx; simp [bas]
  let b : OrthonormalBasis (Unit ⊕ Fin n ⊕ Fin n) ℝ (TangentSpace I x) :=
    bas.toOrthonormalBasis (hbas.symm ▸ hv_orth)
  refine ⟨e, b, he_mem, hφe_mem, ?_, ?_, ?_⟩
  · simp [b, hbas, v]
  · intro i; simp [b, hbas, v]
  · intro i; simp [b, hbas, v]

end EigenspaceStructure

end Papers.arxiv_2005_02322

end
