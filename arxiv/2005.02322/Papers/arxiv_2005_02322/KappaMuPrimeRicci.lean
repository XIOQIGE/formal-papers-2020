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

public import Papers.arxiv_2005_02322.KappaMuPrimeHorizCurvature

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# `(k, μ)'`-Almost Kenmotsu Ricci, Scalar, and Lie-Derivative Identities (`arXiv:2005.02322`)

Formalizes Wang–Liu's Ricci operator, Ricci tensor, and scalar curvature formulas (eq. (3.1),
`r = 2n(k - 2n)`), the `(k, μ)'`-nullity curvature specializations (3.2)–(3.3), the Reeb Ricci
and `∇ η` identities (3.4)–(3.5), Lemma 3.1 (alternating covariant derivative of `S`), and
Lemma 3.2 (`(𝓛_X h') Y = 0` on `[δ]'` and `[-δ]'`) from Section 3 of Dibakar Dey, *"Almost
Kenmotsu metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».ricciOperator_eq`, `ricciTensor_eq`, `scalarCurvature_eq`:
  Wang–Liu eq. (3.1), Ricci tensor formula, and `r = 2n(k - 2n)`.
- `Papers.«arxiv-2005.02322».curvatureTensor_ξ_eq_neg_two`,
  `curvatureTensor_ξ_left_eq_neg_two`, `ricciTensor_ξ_right`, `ricciTensor_ξ_left`,
  `covDeriv_eta_eq`: Section 3 eqs. (3.2)–(3.5).
- `Papers.«arxiv-2005.02322».derivRicciTensor_eq`, `derivBilinearTensor_ricciTensor_eq`,
  `derivRicciTensor_alternating_eq`: Lemma 3.1 (`main.tex` line 215).
- `Papers.«arxiv-2005.02322».lieDerivEndo_hPrime_of_mem_eigenspace`,
  `mlieBracket_sub_hPrime_of_mem_eigenspace`, `mlieBracket_mem_hPrimeEigenspace`:
  Lemma 3.2 (`main.tex` line 222) and Frobenius involutivity of `[±δ]'`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section Section3Ricci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_hPrime_sec (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ S.hPrime x (X x)) :=
  fun _ hX ↦ S.contMDiff_hPrime_apply hX

private theorem sig_ne_zero {k : ℝ} (hk : k < -1) (s : Bool) :
    (if s then deltaOf k else -deltaOf k) ≠ 0 := by
  cases s <;> simp [deltaOf_ne_zero hk]

private theorem inner_eq_zero_of_mem_hPrimeEigenspace_bool
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (s : Bool) {x : M}
    {u v : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x) :
    inner ℝ u v = 0 := by
  cases s
  · rw [real_inner_comm]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hv hu
  · exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu hv

private theorem curvatureTensor_mem_hPrimeEigenspace'
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S σ x)
    (hv : v ∈ hPrimeEigenspace S σ x)
    (hw : w ∈ hPrimeEigenspace S σ x) :
    (leviCivitaConnection I M).curvatureTensor x u v w ∈ hPrimeEigenspace S σ x := by
  have hu' := (mem_hPrimeEigenspace S σ x u).mp hu
  have hv' := (mem_hPrimeEigenspace S σ x v).mp hv
  have hw' := (mem_hPrimeEigenspace S σ x w).mp hw
  have hric := ricciIdentity_hPrime_contactDist hKM hne hu'.1 hv'.1 hw'.1
  rw [hu'.2, hv'.2, hw'.2, real_inner_smul_left, real_inner_smul_left, map_smul] at hric
  have h0 : σ • (leviCivitaConnection I M).curvatureTensor x u v w -
      S.hPrime x ((leviCivitaConnection I M).curvatureTensor x u v w) = 0 := by
    rw [hric]; module
  exact (mem_hPrimeEigenspace_iff_of_ne_zero hKM.isAlmostKenmotsu hσ x _).mpr
    (sub_eq_zero.mp h0).symm

private theorem curvatureTensor_hPrime_same'
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      (k - 2 * (if s then deltaOf k else -deltaOf k)) • (inner ℝ v w • u - inner ℝ u w • v) := by
  cases s
  · simpa only [Bool.false_eq_true, ↓reduceIte, mul_neg, sub_neg_eq_add] using
      curvatureTensor_hPrimeNeg hKM hne hu hv hw
  · exact curvatureTensor_hPrimePos hKM hne hu hv hw

private theorem curvatureTensor_hPrime_mixed'
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = (k + 2) • inner ℝ u w • v := by
  cases s
  · exact curvatureTensor_hPrimeNeg_pos_neg hKM hne hu hv hw
  · exact curvatureTensor_hPrimePos_neg_pos hKM hne hu hv hw

/-- **Equation (3.2)** (`main.tex` line 196): on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`,
`R(u, v) ξ = k(η(v) u - η(u) v) - 2(η(v) h' u - η(u) h' v)`. -/
theorem curvatureTensor_ξ_eq_neg_two
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      k • (S.η x v • u - S.η x u • v) -
        (2 : ℝ) • (S.η x v • S.hPrime x u - S.η x u • S.hPrime x v) := by
  rw [hKM.curvatureTensor_ξ_eq, mu_eq_neg_two_of_hPrime_ne_zero hKM hne, neg_smul,
    ← sub_eq_add_neg]

/-- **Equation (3.3)** (`main.tex` line 201): on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`,
`R(ξ, u) v = k(⟪u, v⟫ ξ - η(v) u) - 2(⟪h' u, v⟫ ξ - η(v) h' u)`. -/
theorem curvatureTensor_ξ_left_eq_neg_two
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v =
      k • (inner ℝ u v • S.ξ x - S.η x v • u) -
        (2 : ℝ) • (inner ℝ (S.hPrime x u) v • S.ξ x - S.η x v • S.hPrime x u) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [hmc.inner_curvatureTensor_swap_pairs ht, curvatureTensor_ξ_eq_neg_two hKM hne]
  simp only [inner_sub_left, real_inner_smul_left, S.inner_ξ_left]
  rw [real_inner_comm w u, real_inner_comm v u,
    hKM.isAlmostKenmotsu.inner_hPrime_left x w u, real_inner_comm w (S.hPrime x u),
    hKM.isAlmostKenmotsu.inner_hPrime_left x v u, real_inner_comm v (S.hPrime x u)]
  ring

/-- **Equation (3.5)** (`main.tex` line 209): on a `(k, μ)'`-almost Kenmotsu manifold,
`(∇_U η)(V) = U(η(V)) - η(∇_U V) = ⟪U, V⟫ - η(U) η(V) + ⟪h' U, V⟫`. -/
theorem covDeriv_eta_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ)
    {U V : Π y : M, TangentSpace I y} {x : M} (hVd : MDiffAt (T% V) x) :
    mvfderiv I (fun y ↦ S.η y (V y)) x (U x) -
        S.η x (leviCivitaConnection I M V x (U x)) =
      inner ℝ (U x) (V x) - S.η x (U x) * S.η x (V x) +
        inner ℝ (S.hPrime x (U x)) (V x) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hfun : (fun y ↦ S.η y (V y)) = fun y ↦ inner ℝ (S.ξ y) (V y) :=
    funext fun y ↦ (S.inner_ξ_left y (V y)).symm
  rw [hfun, hmc.mvfderiv_inner_eq U (S.mdifferentiableAt_ξ x) hVd]
  dsimp only
  rw [hKM.isAlmostKenmotsu.covDeriv_ξ_eq_hPrime, S.inner_ξ_left]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]
  ring

private theorem inner_ξ_curvatureTensor_ξ_of_hPrimeEigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {σ : ℝ} {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S σ x)
    (v : TangentSpace I x) :
    inner ℝ (S.ξ x) ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v) =
      (k - 2 * σ) * inner ℝ u v := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hu' := (mem_hPrimeEigenspace S σ x u).mp hu
  rw [real_inner_comm _ (S.ξ x), hmc.inner_curvatureTensor_eq_neg,
    (leviCivitaConnection I M).curvatureTensor_antisymm x (S.ξ x) u, LinearMap.neg_apply,
    inner_neg_right, neg_neg, ← S.jacobiOp_apply, real_inner_comm _ v, hKM.jacobiOp_eq,
    mu_eq_neg_two_of_hPrime_ne_zero hKM hne, S.φ_apply_φ, hu'.1, hu'.2, zero_smul, add_zero]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
  ring

/-- **Equation (3.4)** (`main.tex` line 205): `S(u, ξ) = 2nk η(u)`. -/
theorem ricciTensor_ξ_right
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = 2 * (n : ℝ) * k * S.η x u := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hμ := mu_eq_neg_two_of_hPrime_ne_zero hKM hne
  obtain ⟨e, b, he, hφe, hξ, hb1, hb2⟩ := exists_adaptedOrthonormalBasis_hPrime hKM hk hdim x
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u (S.ξ x), Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [hξ, hb1, hb2, hKM.curvatureTensor_ξ_eq, hμ]
  have h0 : inner ℝ (S.ξ x) (k • (S.η x u • S.ξ x - S.η x (S.ξ x) • u) +
      (-2 : ℝ) • (S.η x u • S.hPrime x (S.ξ x) - S.η x (S.ξ x) • S.hPrime x u)) = 0 := by
    rw [S.inner_ξ_left]
    simp only [map_add, map_sub, map_smul, S.η_ξ, hKM.isAlmostKenmotsu.η_hPrime, smul_eq_mul,
      mul_one, mul_zero, sub_self, add_zero]
    ring
  have h1 : ∀ i : Fin n,
      inner ℝ (e i) (k • (S.η x u • e i - S.η x (e i) • u) +
        (-2 : ℝ) • (S.η x u • S.hPrime x (e i) - S.η x (e i) • S.hPrime x u)) =
        (k - 2 * deltaOf k) * S.η x u := fun i ↦ by
    have hei := (mem_hPrimeEigenspace S (deltaOf k) x (e i)).mp (he i)
    have hnorm : inner ℝ (e i) (e i) = 1 := by
      simpa [hb1] using b.inner_eq_one (Sum.inr (Sum.inl i))
    simp only [hei.1, hei.2, zero_smul, sub_zero, inner_add_right, real_inner_smul_right, hnorm]
    ring
  have h2 : ∀ i : Fin n,
      inner ℝ (S.φ x (e i)) (k • (S.η x u • S.φ x (e i) - S.η x (S.φ x (e i)) • u) +
        (-2 : ℝ) • (S.η x u • S.hPrime x (S.φ x (e i)) - S.η x (S.φ x (e i)) • S.hPrime x u)) =
        (k + 2 * deltaOf k) * S.η x u := fun i ↦ by
    have hφei := (mem_hPrimeEigenspace S (-deltaOf k) x (S.φ x (e i))).mp (hφe i)
    have hnorm : inner ℝ (S.φ x (e i)) (S.φ x (e i)) = 1 := by
      simpa [hb2] using b.inner_eq_one (Sum.inr (Sum.inr i))
    simp only [hφei.1, hφei.2, zero_smul, sub_zero, inner_add_right, real_inner_smul_right, hnorm]
    ring
  simp only [h0, h1, h2, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Symmetric form of Equation (3.4) (`main.tex` line 205): `S(ξ, u) = 2nk η(u)`. -/
theorem ricciTensor_ξ_left
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) u = 2 * (n : ℝ) * k * S.η x u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [hmc.ricciTensor_comm _ ht, ricciTensor_ξ_right hKM hdim hne x u]

private theorem ricciTensor_hPrime_same
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      -(2 * (n : ℝ)) * (1 + (if s then deltaOf k else -deltaOf k)) * inner ℝ u v := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hu' := (mem_hPrimeEigenspace S _ x u).mp hu
  obtain ⟨e, b, he, hφe, hξ, hb1, hb2⟩ := exists_adaptedOrthonormalBasis_hPrime hKM hk hdim x
  let f : Fin n → TangentSpace I x := if s then e else fun i ↦ S.φ x (e i)
  let g : Fin n → TangentSpace I x := if s then (fun i ↦ S.φ x (e i)) else e
  have hf : ∀ i, f i ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x := by
    intro i; cases s <;> simp [f, he, hφe]
  have hg : ∀ i, g i ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x := by
    intro i; cases s <;> simp [g, he, hφe]
  have hfnorm : ∀ i, inner ℝ (f i) (f i) = 1 := fun i ↦ by
    cases s
    · simpa [f, hb2] using b.inner_eq_one (Sum.inr (Sum.inr i))
    · simpa [f, hb1] using b.inner_eq_one (Sum.inr (Sum.inl i))
  have hgnorm : ∀ i, inner ℝ (g i) (g i) = 1 := fun i ↦ by
    cases s
    · simpa [g, hb1] using b.inner_eq_one (Sum.inr (Sum.inl i))
    · simpa [g, hb2] using b.inner_eq_one (Sum.inr (Sum.inr i))
  have hpars : ∑ i : Fin n, inner ℝ u (f i) * inner ℝ (f i) v = inner ℝ u v := by
    have hfull := b.sum_inner_mul_inner u v
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at hfull
    simp only [hξ, hb1, hb2, S.inner_ξ_right, hu'.1, zero_mul, zero_add] at hfull
    have hzero : ∀ i : Fin n, inner ℝ u (g i) = 0 := fun i ↦
      inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hu (hg i)
    cases s
    · change ∀ i : Fin n, inner ℝ u (e i) = 0 at hzero
      simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add] at hfull
      exact hfull
    · change ∀ i : Fin n, inner ℝ u (S.φ x (e i)) = 0 at hzero
      simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero] at hfull
      exact hfull
  have h1 : ∀ i : Fin n,
      inner ℝ (f i) ((leviCivitaConnection I M).curvatureTensor x (f i) u v) =
        (k - 2 * (if s then deltaOf k else -deltaOf k)) *
          (inner ℝ u v - inner ℝ u (f i) * inner ℝ (f i) v) := fun i ↦ by
    rw [curvatureTensor_hPrime_same' hKM hne s (hf i) hu hv, inner_smul_right, inner_sub_right,
      inner_smul_right, inner_smul_right, hfnorm i, real_inner_comm (f i) u]
    ring
  have h2 : ∀ i : Fin n,
      inner ℝ (g i) ((leviCivitaConnection I M).curvatureTensor x (g i) u v) =
        -(k + 2) * inner ℝ u v := fun i ↦ by
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (g i) u, LinearMap.neg_apply,
      curvatureTensor_hPrime_mixed' hKM hne s hu (hg i) hv, inner_neg_right, inner_smul_right,
      inner_smul_right, hgnorm i]
    ring
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u v, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [hξ, hb1, hb2]
  have hswap :
      (∑ i : Fin n, inner ℝ (e i) ((leviCivitaConnection I M).curvatureTensor x (e i) u v)) +
        ∑ i : Fin n, inner ℝ (S.φ x (e i))
          ((leviCivitaConnection I M).curvatureTensor x (S.φ x (e i)) u v) =
      (∑ i : Fin n, inner ℝ (f i) ((leviCivitaConnection I M).curvatureTensor x (f i) u v)) +
        ∑ i : Fin n, inner ℝ (g i) ((leviCivitaConnection I M).curvatureTensor x (g i) u v) := by
    cases s
    · dsimp only [f, g]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [add_comm]
    · rfl
  rw [hswap, inner_ξ_curvatureTensor_ξ_of_hPrimeEigenspace hKM hne hu v]
  simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpars]
  ring

private theorem ricciTensor_hPrimePos_neg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (-deltaOf k) x) :
    (leviCivitaConnection I M).ricciTensor x u v = 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  obtain ⟨e, b, he, hφe, hξ, hb1, hb2⟩ := exists_adaptedOrthonormalBasis_hPrime hKM hk hdim x
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u v, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [hξ, hb1, hb2]
  have h0 : inner ℝ (S.ξ x) ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v) = 0 := by
    rw [inner_ξ_curvatureTensor_ξ_of_hPrimeEigenspace hKM hne hu v,
      inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu hv, mul_zero]
  have h1 : ∀ i : Fin n,
      inner ℝ (e i) ((leviCivitaConnection I M).curvatureTensor x (e i) u v) = 0 := fun i ↦ by
    rw [curvatureTensor_hPrimePos_neg hKM hne (he i) hu hv, inner_zero_right]
  have h2 : ∀ i : Fin n,
      inner ℝ (S.φ x (e i))
        ((leviCivitaConnection I M).curvatureTensor x (S.φ x (e i)) u v) = 0 := fun i ↦ by
    rw [real_inner_comm, hmc.inner_curvatureTensor_swap_pairs ht, real_inner_comm]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu
      (curvatureTensor_mem_hPrimeEigenspace' hKM hne (sig_ne_zero hk false) hv (hφe i) (hφe i))
  simp [h0, h1, h2]

/-- **Wang–Liu Ricci tensor formula** (`main.tex` lines 190–194) on a `(2n + 1)`-dimensional
`(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`:
`S(u, v) = -2n ⟪u, v⟫ + 2n(k + 1) η(u) η(v) - 2n ⟪h' u, v⟫`. -/
theorem ricciTensor_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      -(2 * (n : ℝ)) * inner ℝ u v + 2 * (n : ℝ) * (k + 1) * S.η x u * S.η x v -
        2 * (n : ℝ) * inner ℝ (S.hPrime x u) v := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hu1 := hPrimeProjPos_mem_hPrimeEigenspace hKM hk x u
  have hu2 := hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x u
  have hv1 := hPrimeProjPos_mem_hPrimeEigenspace hKM hk x v
  have hv2 := hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x v
  have hu1' := (mem_hPrimeEigenspace S (deltaOf k) x _).mp hu1
  have hu2' := (mem_hPrimeEigenspace S (-deltaOf k) x _).mp hu2
  have hv1' := (mem_hPrimeEigenspace S (deltaOf k) x _).mp hv1
  have hv2' := (mem_hPrimeEigenspace S (-deltaOf k) x _).mp hv2
  have hu := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S k x u
  have hv := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S k x v
  have hξl : ∀ z, (leviCivitaConnection I M).ricciTensor x (S.ξ x) z =
      2 * (n : ℝ) * k * S.η x z := ricciTensor_ξ_left hKM hdim hne x
  have h11 := ricciTensor_hPrime_same hKM hdim hne true hu1 hv1
  simp only [↓reduceIte] at h11
  have h22 := ricciTensor_hPrime_same hKM hdim hne false hu2 hv2
  simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] at h22
  have h12 := ricciTensor_hPrimePos_neg hKM hdim hne hu1 hv2
  have h21 : (leviCivitaConnection I M).ricciTensor x (hPrimeProjNeg S k x u)
      (hPrimeProjPos S k x v) = 0 := by
    rw [hmc.ricciTensor_comm _ ht]; exact ricciTensor_hPrimePos_neg hKM hdim hne hv1 hu2
  have ho12 := inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu1 hv2
  have ho21 : inner ℝ (hPrimeProjNeg S k x u) (hPrimeProjPos S k x v) = 0 := by
    rw [real_inner_comm]; exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hv1 hu2
  have h_in : inner ℝ u v = S.η x u * S.η x v +
      inner ℝ (hPrimeProjPos S k x u) (hPrimeProjPos S k x v) +
      inner ℝ (hPrimeProjNeg S k x u) (hPrimeProjNeg S k x v) := by
    conv_lhs => rw [hu, hv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      S.inner_ξ_left, S.inner_ξ_right, map_smul, S.η_ξ, smul_eq_mul, mul_one,
      hu1'.1, hu2'.1, hv1'.1, hv2'.1, ho12, ho21, mul_zero, add_zero, zero_add]
    ring
  have h_hin : inner ℝ (S.hPrime x u) v =
      deltaOf k * inner ℝ (hPrimeProjPos S k x u) (hPrimeProjPos S k x v) -
        deltaOf k * inner ℝ (hPrimeProjNeg S k x u) (hPrimeProjNeg S k x v) := by
    conv_lhs => rw [hu, hv]
    simp only [map_add, map_smul, S.hPrime_ξ, smul_zero, zero_add, hu1'.2, hu2'.2,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      S.inner_ξ_right, hu1'.1, hu2'.1, ho12, ho21, mul_zero, add_zero]
    ring
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hξl, ricciTensor_ξ_right hKM hdim hne, hu1'.1, hu2'.1, hv1'.1, hv2'.1, S.η_ξ]
  rw [h11, h22, h12, h21, h_in, h_hin]
  ring

/-- **Wang–Liu eq. (3.1)** (`main.tex` line 192) on a `(2n + 1)`-dimensional `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0`: `Q u = -2n u + 2n(k + 1) η(u) ξ - 2n h' u`. -/
theorem ricciOperator_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      -((2 * (n : ℝ)) • u) + (2 * (n : ℝ) * (k + 1)) • S.η x u • S.ξ x -
        (2 * (n : ℝ)) • S.hPrime x u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, ricciTensor_eq hKM hdim hne x u v]
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    S.inner_ξ_left]
  ring

/-- **Scalar curvature formula** (`main.tex` line 194) on a `(2n + 1)`-dimensional
`(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`: `r = 2n(k - 2n)`. -/
theorem scalarCurvature_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = 2 * (n : ℝ) * (k - 2 * (n : ℝ)) := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  obtain ⟨e, b, he, hφe, hξ, hb1, hb2⟩ := exists_adaptedOrthonormalBasis_hPrime hKM hk hdim x
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [hξ, hb1, hb2, ricciTensor_eq hKM hdim hne]
  have h1 : ∀ i : Fin n,
      -(2 * (n : ℝ)) * inner ℝ (e i) (e i) + 2 * (n : ℝ) * (k + 1) * S.η x (e i) * S.η x (e i) -
        2 * (n : ℝ) * inner ℝ (S.hPrime x (e i)) (e i) = -2 * (n : ℝ) * (1 + deltaOf k) :=
    fun i ↦ by
      have hei := (mem_hPrimeEigenspace S (deltaOf k) x (e i)).mp (he i)
      have hnorm : inner ℝ (e i) (e i) = 1 := by
        simpa [hb1] using b.inner_eq_one (Sum.inr (Sum.inl i))
      rw [hei.1, hei.2, real_inner_smul_left, hnorm]
      ring
  have h2 : ∀ i : Fin n,
      -(2 * (n : ℝ)) * inner ℝ (S.φ x (e i)) (S.φ x (e i)) +
        2 * (n : ℝ) * (k + 1) * S.η x (S.φ x (e i)) * S.η x (S.φ x (e i)) -
        2 * (n : ℝ) * inner ℝ (S.hPrime x (S.φ x (e i))) (S.φ x (e i)) =
        -2 * (n : ℝ) * (1 - deltaOf k) := fun i ↦ by
    have hφei := (mem_hPrimeEigenspace S (-deltaOf k) x (S.φ x (e i))).mp (hφe i)
    have hnorm : inner ℝ (S.φ x (e i)) (S.φ x (e i)) = 1 := by
      simpa [hb2] using b.inner_eq_one (Sum.inr (Sum.inr i))
    rw [hφei.1, hφei.2, real_inner_smul_left, hnorm]
    ring
  simp only [h1, h2, S.inner_ξ_ξ, S.η_ξ, S.hPrime_ξ, inner_zero_left, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Covariant derivative of the Ricci tensor** (`(∇_w S)(u, v)`, direction `w` last per
`CovariantDerivative.derivRicciTensor`):
`derivRicciTensor x u v w = 2n(k + 2)(⟪h' w, u⟫ η(v) + ⟪h' w, v⟫ η(u))`. -/
theorem derivRicciTensor_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u v w =
      2 * (n : ℝ) * (k + 2) *
        (inner ℝ (S.hPrime x w) u * S.η x v + inner ℝ (S.hPrime x w) v * S.η x u) := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
  have hhUd : MDiffAt (T% fun y ↦ S.hPrime y (U y)) x :=
    (S.contMDiff_hPrime_apply hU).contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hIUV : MDiffAt (fun y ↦ inner ℝ (U y) (V y)) x := mdifferentiableAt_inner hUd hVd
  have hIhUV : MDiffAt (fun y ↦ inner ℝ (S.hPrime y (U y)) (V y)) x :=
    mdifferentiableAt_inner hhUd hVd
  have hηU : MDiffAt (fun y ↦ S.η y (U y)) x :=
    (S.contMDiff_η_apply hU).contMDiffAt.mdifferentiableAt (by simp)
  have hηV : MDiffAt (fun y ↦ S.η y (V y)) x :=
    (S.contMDiff_η_apply hV).contMDiffAt.mdifferentiableAt (by simp)
  have hη_der : ∀ {Z : Π y : M, TangentSpace I y}, MDiffAt (T% Z) x →
      mvfderiv I (fun y ↦ S.η y (Z y)) x (W x) =
        inner ℝ (W x - S.η x (W x) • S.ξ x + S.hPrime x (W x)) (Z x) + S.η x (cov Z x (W x)) :=
    fun {Z} hZd ↦ by
      have hfun : (fun y ↦ S.η y (Z y)) = fun y ↦ inner ℝ (S.ξ y) (Z y) :=
        funext fun y ↦ (S.inner_ξ_left y (Z y)).symm
      rw [hfun, hmc.mvfderiv_inner_eq W hξd hZd]
      dsimp only
      rw [hKM.isAlmostKenmotsu.covDeriv_ξ_eq_hPrime, S.inner_ξ_left]
  let c1 : ℝ := -(2 * (n : ℝ))
  let c2 : ℝ := 2 * (n : ℝ) * (k + 1)
  let c3 : ℝ := 2 * (n : ℝ)
  have hfun_ric : (fun y ↦ cov.ricciTensor y (U y) (V y)) =
      ((fun _ ↦ c1) * (fun y ↦ inner ℝ (U y) (V y)) +
        ((fun _ ↦ c2) * (fun y ↦ S.η y (U y))) * (fun y ↦ S.η y (V y))) -
      (fun _ ↦ c3) * (fun y ↦ inner ℝ (S.hPrime y (U y)) (V y)) :=
    funext fun y ↦ by
      simpa only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] using
        ricciTensor_eq hKM hdim hne y (U y) (V y)
  have h_sub := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (mvfderiv_sub
      ((mdifferentiableAt_const (c := c1).mul hIUV).add
        ((mdifferentiableAt_const (c := c2).mul hηU).mul hηV))
      (mdifferentiableAt_const (c := c3).mul hIhUV))
  have h_add := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (mvfderiv_add (mdifferentiableAt_const (c := c1).mul hIUV)
      ((mdifferentiableAt_const (c := c2).mul hηU).mul hηV))
  have h_mul1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (mvfderiv_mul (mdifferentiableAt_const (c := c1)) hIUV)
  have h_mul2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (mvfderiv_mul (mdifferentiableAt_const (c := c2).mul hηU) hηV)
  have h_mul2a := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (mvfderiv_mul (mdifferentiableAt_const (c := c2)) hηU)
  have h_mul3 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (mvfderiv_mul (mdifferentiableAt_const (c := c3)) hIhUV)
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
    add_zero] at h_sub h_add h_mul1 h_mul2 h_mul2a h_mul3
  rw [cov.derivRicciTensor_apply hUd hVd (W x), hfun_ric, h_sub, h_add, h_mul1, h_mul2, h_mul2a,
    h_mul3, hmc.mvfderiv_inner_eq W hUd hVd, hmc.mvfderiv_inner_eq W hhUd hVd]
  dsimp only [c1, c2, c3]
  rw [hη_der hUd, hη_der hVd]
  have hcde : cov (fun y ↦ S.hPrime y (U y)) x (W x) =
      covDerivEndo S.hPrime x (W x) (U x) + S.hPrime x (cov U x (W x)) := by
    rw [covDerivEndo_apply (contMDiff_hPrime_sec S) hUd (W x)]; abel
  rw [hcde, covDerivEndo_hPrime_eq hKM hne x (W x) (U x),
    ricciTensor_eq hKM hdim hne x (cov U x (W x)) (V x),
    ricciTensor_eq hKM hdim hne x (U x) (cov V x (W x))]
  simp only [Pi.mul_apply, inner_add_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]
  ring

/-- `derivBilinearTensor` formulation of `(∇_w S)(u, v)` (`main.tex` line 218 context):
`derivBilinearTensor (fun y ↦ (ricciTensor y).toContinuousBilinearMap) x u v w =
2n(k + 2)(⟪h' w, u⟫ η(v) + ⟪h' w, v⟫ η(u))`. -/
theorem derivBilinearTensor_ricciTensor_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor
        (fun y ↦ ((leviCivitaConnection I M).ricciTensor y).toContinuousBilinearMap) x u v w =
      2 * (n : ℝ) * (k + 2) *
        (inner ℝ (S.hPrime x w) u * S.η x v + inner ℝ (S.hPrime x w) v * S.η x u) := by
  rw [← (leviCivitaConnection I M).derivRicciTensor_def]
  exact derivRicciTensor_eq hKM hdim hne x u v w

/-- **Lemma 3.1** (`main.tex` lines 215–220): on a `(2n + 1)`-dimensional `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0`,
`(∇_z S)(x, y) - (∇_x S)(y, z) - (∇_y S)(x, z) = -4n(k + 2) ⟪h' x, y⟫ η(z)`. -/
theorem derivRicciTensor_alternating_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (p : M) (x y z : TangentSpace I p) :
    (leviCivitaConnection I M).derivRicciTensor p x y z -
        (leviCivitaConnection I M).derivRicciTensor p y z x -
        (leviCivitaConnection I M).derivRicciTensor p x z y =
      -4 * (n : ℝ) * (k + 2) * inner ℝ (S.hPrime p x) y * S.η p z := by
  have hzx : inner ℝ (S.hPrime p z) x = inner ℝ (S.hPrime p x) z := by
    rw [hKM.isAlmostKenmotsu.inner_hPrime_left, real_inner_comm]
  have hzy : inner ℝ (S.hPrime p z) y = inner ℝ (S.hPrime p y) z := by
    rw [hKM.isAlmostKenmotsu.inner_hPrime_left, real_inner_comm]
  have hyx : inner ℝ (S.hPrime p y) x = inner ℝ (S.hPrime p x) y := by
    rw [hKM.isAlmostKenmotsu.inner_hPrime_left, real_inner_comm]
  rw [derivRicciTensor_eq hKM hdim hne p x y z, derivRicciTensor_eq hKM hdim hne p y z x,
    derivRicciTensor_eq hKM hdim hne p x z y, hzx, hzy, hyx]
  ring

/-- **Lemma 3.2** (`main.tex` lines 222–224): on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`,
for any smooth vector field `X` and vector field `Y` everywhere in an eigenspace `[δ₀]'` of `h'`
(in particular `[δ]'` or `[-δ]'`), `(𝓛_X h') Y = 0`. -/
theorem lieDerivEndo_hPrime_of_mem_eigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {δ₀ : ℝ} {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (hXmem : ∀ y : M, X y ∈ hPrimeEigenspace S δ₀ y)
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S δ₀ y) (p : M) :
    lieDerivEndo X S.hPrime p (Y p) = 0 := by
  have hX' := (mem_hPrimeEigenspace S δ₀ p (X p)).mp (hXmem p)
  have hY' := (mem_hPrimeEigenspace S δ₀ p (Y p)).mp (hYmem p)
  have hc1 := covDerivEndo_hPrime_eq hKM hne p (X p) (Y p)
  rw [hX'.1, hY'.1, hX'.2] at hc1
  simp only [mul_zero, zero_smul, sub_zero, add_zero] at hc1
  have hXd : MDiffAt (T% X) p := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ S.hPrime y (X y)) = (fun _ : M ↦ δ₀) • X := by
    funext y; exact ((mem_hPrimeEigenspace S δ₀ y (X y)).mp (hXmem y)).2
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hcde := covDerivEndo_apply (contMDiff_hPrime_sec S) hXd (Y p)
  rw [hfun, hcov.leibniz hXd mdifferentiableAt_const (Set.mem_univ p), mvfderiv_const] at hcde
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul,
    add_zero] at hcde
  rw [covDerivEndo_hPrime_eq hKM hne p (Y p) (X p), hY'.1, hX'.1, hY'.2] at hcde
  simp only [mul_zero, sub_zero, zero_smul, add_zero] at hcde
  have hinner : inner ℝ ((k + 1) • X p - δ₀ • X p) (Y p) =
      inner ℝ ((k + 1) • Y p - δ₀ • Y p) (X p) := by
    simp only [inner_sub_left, real_inner_smul_left, real_inner_comm (X p) (Y p)]
  rw [lieDerivEndo_def, hY'.2, map_smul, hc1, hinner, hcde]
  module

/-- **Lemma 3.2 (Lie-bracket form)**: for smooth vector fields `X, Y` in `[δ₀]'`,
`[X, h' Y] - h'[X, Y] = 0`. -/
theorem mlieBracket_sub_hPrime_of_mem_eigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {δ₀ : ℝ} {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hXmem : ∀ y : M, X y ∈ hPrimeEigenspace S δ₀ y)
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S δ₀ y) (p : M) :
    mlieBracket I X (fun y ↦ S.hPrime y (Y y)) p - S.hPrime p (mlieBracket I X Y p) = 0 := by
  rw [← lieDerivEndo_eq_mlieBracket (contMDiff_hPrime_sec S) hX hY p]
  exact lieDerivEndo_hPrime_of_mem_eigenspace hKM hne hX hXmem hYmem p

/-- **Lemma 3.2 (Frobenius involutivity of `[δ]'` and `[-δ]'`)**: for smooth vector fields `X, Y`
in a nonzero eigenspace `[δ₀]'` (`δ₀ ≠ 0`, in particular `δ₀ = ±δ`), `[X, Y]` lies in `[δ₀]'`. -/
theorem mlieBracket_mem_hPrimeEigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hXmem : ∀ y : M, X y ∈ hPrimeEigenspace S δ₀ y)
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S δ₀ y) (p : M) :
    mlieBracket I X Y p ∈ hPrimeEigenspace S δ₀ p := by
  have hfun : (fun y ↦ S.hPrime y (Y y)) = (fun _ : M ↦ δ₀) • Y := by
    funext y; exact ((mem_hPrimeEigenspace S δ₀ y (Y y)).mp (hYmem y)).2
  have hbr := mlieBracket_sub_hPrime_of_mem_eigenspace hKM hne hX hY hXmem hYmem p
  rw [hfun, mlieBracket_smul_right mdifferentiableAt_const
    (hY.contMDiffAt.mdifferentiableAt (by simp)), mvfderiv_const, zero_apply, zero_smul,
    zero_add, sub_eq_zero] at hbr
  exact (mem_hPrimeEigenspace_iff_of_ne_zero hKM.isAlmostKenmotsu hδ₀ p _).mpr hbr.symm

end Section3Ricci

end Papers.arxiv_2005_02322

end
