module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Factors for
   Describing the Control Ability of Linear Discrete-time Systems", arXiv:2004.07982 (v1),
   https://arxiv.org/abs/2004.07982v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Convex.Zonoid.Basic
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Control Regions, Symmetric Zonotopes, and Analytical Factors

This module establishes the foundational definitions and finite-horizon geometric bridges for
`arXiv:2004.07982v1` (Mingwang Zhao, *"Analytical Factors for Describing the Control Ability of
Linear Discrete-time Systems"*), working directly on the canonical carriers
`Matrix.controlTrajectory`, `Convex.zonotope`, and `ConvexBody.symmZonotope`.

## Main declarations

* `nullControlRegion`, `reachRegion`, `minNullControlTime`: unit-input discrete-time null
  controllability region $R^c_N$, reachability region $R^d_N$, and minimum steering time.
* `symmUnitZonotope`, `symmUnitZonotope_eq_image_symmZonotope`,
  `symmUnitZonotope_eq_affine_zonotope`, `volume_symmUnitZonotope`,
  `reachRegion_eq_symmUnitZonotope`, `reachRegion_singleInput_eq_symmUnitZonotope`,
  `nullControlRegion_eq_inv_image_reachRegion`: identification of $R^d_N$ with the `[-1, 1]`
  symmetric zonotope (`ConvexBody.symmZonotope`), exact `2^n` Lebesgue volume scaling relative to
  `[0, 1]` zonotopes, and the invertible-state transformation $P^c_N(A) = A^{-1} P^d_N(A^{-1})$.
* `shapeFactorDistinct`, `circumscribedSideDistinct`, `modalControllabilityDistinct`,
  `shapeFactorJordan`, `circumscribedSideJordan`, `circumscribedSideJordanPaper`,
  `modalControllabilityJordan`: the three classes of analytical control-ability factors from
  Sections 2.3 and 4.

## Source correspondence

* Section 2.1 (`paper04.tex:190-224`, Eqs. (1)-(8)): `nullControlRegion`, `reachRegion`,
  `nullControlRegion_eq_inv_image_reachRegion`.
* Section 2.3 (`paper04.tex:264-270`, Eqs. (11)-(13)): `shapeFactorDistinct`,
  `circumscribedSideDistinct`, `modalControllabilityDistinct`.
* Section 4 (`paper04.tex:630-646`, Eqs. (41)-(43)): `shapeFactorJordan`,
  `circumscribedSideJordan`, `circumscribedSideJordanPaper`, `modalControllabilityJordan`.

## Formalization notes

See `Papers/arxiv_2004_07982/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2004_07982.Errata` for discrepancies in the `[-1, 1]` vs `[0, 1]` `2^n`
normalization factor and the all-negative sign case in Eq. (42) (`circumscribedSideJordan` vs
`circumscribedSideJordanPaper`).
-/

public section

open scoped ENNReal BigOperators Matrix Topology Pointwise
open MeasureTheory Set Finset

namespace Papers.arxiv_2004_07982

/-! ### 1. Unit-Input Discrete-Time Control and Reachability Regions -/

section ControlRegions

/-- Discrete-time $N$-step unit-input null-controllability region $R^c_N$ for
$x_{k+1} = A x_k + B u_k$ with input constraint $\|u_k\|_\infty \le 1$ (Eqs. (2), (4), (6), (7)).
-/
def nullControlRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) : Set (Fin n → ℝ) :=
  {x₀ : Fin n → ℝ |
    ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ‖u k‖ ≤ 1) ∧ Matrix.controlTrajectory A B x₀ u N = 0}

/-- Definitional unfolding of `nullControlRegion`. -/
theorem nullControlRegion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    nullControlRegion A B N =
      {x₀ : Fin n → ℝ |
        ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ‖u k‖ ≤ 1) ∧ Matrix.controlTrajectory A B x₀ u N = 0} :=
  (rfl)

/-- Membership criterion for `nullControlRegion`. -/
@[simp]
theorem mem_nullControlRegion_iff {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) (x₀ : Fin n → ℝ) :
    x₀ ∈ nullControlRegion A B N ↔
      ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ‖u k‖ ≤ 1) ∧ Matrix.controlTrajectory A B x₀ u N = 0 :=
  Iff.rfl

/-- Discrete-time $N$-step unit-input reachability region $R^d_N$ from the origin for
$x_{k+1} = A x_k + B u_k$ with input constraint $\|u_k\|_\infty \le 1$ (Eqs. (3), (5), (6), (8)).
-/
def reachRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ‖u k‖ ≤ 1) ∧ Matrix.controlTrajectory A B 0 u N = x}

/-- Definitional unfolding of `reachRegion`. -/
theorem reachRegion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    reachRegion A B N =
      {x : Fin n → ℝ |
        ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ‖u k‖ ≤ 1) ∧ Matrix.controlTrajectory A B 0 u N = x} :=
  (rfl)

/-- Membership criterion for `reachRegion`. -/
@[simp]
theorem mem_reachRegion_iff {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) (x : Fin n → ℝ) :
    x ∈ reachRegion A B N ↔
      ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ‖u k‖ ≤ 1) ∧ Matrix.controlTrajectory A B 0 u N = x :=
  Iff.rfl

/-- The origin belongs to `nullControlRegion A B N` for every horizon `N`. -/
theorem zero_mem_nullControlRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    (0 : Fin n → ℝ) ∈ nullControlRegion A B N :=
  ⟨0, fun _ _ ↦ by simp, Matrix.controlTrajectory_zero_init_zero_control A B N⟩

/-- The origin belongs to `reachRegion A B N` for every horizon `N`. -/
theorem zero_mem_reachRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    (0 : Fin n → ℝ) ∈ reachRegion A B N :=
  ⟨0, fun _ _ ↦ by simp, Matrix.controlTrajectory_zero_init_zero_control A B N⟩

/-- `nullControlRegion` is monotone nondecreasing in the horizon `N`: extending a steering
control by zeros keeps the state at `0`. -/
theorem nullControlRegion_mono {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    Monotone (nullControlRegion A B) := by
  intro N₁ N₂ hN x₀ hx₀
  rw [mem_nullControlRegion_iff] at hx₀ ⊢
  obtain ⟨u, hu, htraj⟩ := hx₀
  let u' : ℕ → Fin r → ℝ := fun k ↦ if k < N₁ then u k else 0
  have hu' : ∀ k < N₂, ‖u' k‖ ≤ 1 := by
    intro k _
    dsimp only [u']
    split_ifs with hk
    · exact hu k hk
    · simp
  have htraj₁ : Matrix.controlTrajectory A B x₀ u' N₁ = 0 :=
    (Matrix.controlTrajectory_congr (u := u') (v := u) fun k hk ↦ by simp [u', hk]).trans htraj
  have htail : ∀ d : ℕ, Matrix.controlTrajectory A B x₀ u' (N₁ + d) = 0 := by
    intro d
    induction d with
    | zero => simpa using htraj₁
    | succ d ih =>
      rw [← add_assoc, Matrix.controlTrajectory_succ, ih, Matrix.mulVec_zero, zero_add]
      have hge : ¬ N₁ + d < N₁ := by omega
      simp [u', hge]
  refine ⟨u', hu', ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact htail d

/-- `reachRegion` is monotone nondecreasing in the horizon `N`: prepending zero inputs keeps
the state at `0` before replaying the control sequence. -/
theorem reachRegion_mono {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    Monotone (reachRegion A B) := by
  intro N₁ N₂ hN x hx
  rw [mem_reachRegion_iff] at hx ⊢
  obtain ⟨u, hu, htraj⟩ := hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  let u' : ℕ → Fin r → ℝ := fun k ↦ if k < d then 0 else u (k - d)
  refine ⟨u', ?_, ?_⟩
  · intro k hk
    dsimp only [u']
    split_ifs with hkd
    · simp
    · exact hu (k - d) (by omega)
  · rw [add_comm N₁ d, Matrix.controlTrajectory_add_time]
    have hd0 : Matrix.controlTrajectory A B 0 u' d = 0 := by
      rw [Matrix.controlTrajectory_congr (u := u') (v := 0) (fun k hk ↦ by simp [u', hk])]
      exact Matrix.controlTrajectory_zero_init_zero_control A B d
    rw [hd0]
    have hshift : ∀ k < N₁, (fun j ↦ u' (d + j)) k = u k := by
      intro k _
      have hnot : ¬ d + k < d := by omega
      simp [u', hnot]
    rw [Matrix.controlTrajectory_congr (u := fun j ↦ u' (d + j)) (v := u) hshift]
    exact htraj

/-- Minimum steering horizon (time-optimal control cost) needed to drive `x₀` to `0` under
`‖u_k‖_∞ ≤ 1`. Only meaningful when `∃ N, x₀ ∈ nullControlRegion A B N`. -/
noncomputable def minNullControlTime {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (x₀ : Fin n → ℝ) : ℕ :=
  sInf {N : ℕ | x₀ ∈ nullControlRegion A B N}

/-- Definitional unfolding of `minNullControlTime`. -/
theorem minNullControlTime_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (x₀ : Fin n → ℝ) :
    minNullControlTime A B x₀ = sInf {N : ℕ | x₀ ∈ nullControlRegion A B N} :=
  (rfl)

/-- Whenever `x₀` can be steered to `0` in finite time, the minimum steering time achieves
null controllability. -/
theorem minNullControlTime_mem {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {x₀ : Fin n → ℝ}
    (h : ∃ N, x₀ ∈ nullControlRegion A B N) :
    x₀ ∈ nullControlRegion A B (minNullControlTime A B x₀) :=
  Nat.sInf_mem (s := {N : ℕ | x₀ ∈ nullControlRegion A B N}) h

/-- Any horizon `N` at which `x₀ ∈ nullControlRegion A B N` bounds `minNullControlTime A B x₀`. -/
theorem minNullControlTime_le {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {x₀ : Fin n → ℝ} {N : ℕ}
    (hN : x₀ ∈ nullControlRegion A B N) :
    minNullControlTime A B x₀ ≤ N :=
  Nat.sInf_le hN

/-- Single-column input matrix formed from a vector `b : Fin n → ℝ`. -/
def singleInputMatrix {n : ℕ} (b : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ b i

/-- Entrywise evaluation of `singleInputMatrix`. -/
@[simp]
theorem singleInputMatrix_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    singleInputMatrix b i j = b i :=
  (rfl)

/-- Matrix-vector product of `singleInputMatrix b` with a `Fin 1 → ℝ` input vector. -/
@[simp]
theorem singleInputMatrix_mulVec {n : ℕ} (b : Fin n → ℝ) (u : Fin 1 → ℝ) :
    singleInputMatrix b *ᵥ u = u 0 • b := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

end ControlRegions

/-! ### 2. Symmetric `[-1, 1]` Zonotopes and Bridges to `Convex.zonotope` -/

section SymmZonotopes

/-- Symmetric `[-1, 1]`-zonotope in `Fin n → ℝ` generated by `v : ι → Fin n → ℝ` over `s`. -/
def symmUnitZonotope {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ c : ι → ℝ, (∀ i ∈ s, |c i| ≤ 1) ∧ ∑ i ∈ s, c i • v i = x}

/-- Definitional unfolding of `symmUnitZonotope`. -/
theorem symmUnitZonotope_def {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℝ) :
    symmUnitZonotope s v =
      {x : Fin n → ℝ | ∃ c : ι → ℝ, (∀ i ∈ s, |c i| ≤ 1) ∧ ∑ i ∈ s, c i • v i = x} :=
  (rfl)

/-- Membership criterion for `symmUnitZonotope`. -/
@[simp]
theorem mem_symmUnitZonotope_iff {n : ℕ} {ι : Type*} {s : Finset ι} {v : ι → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ symmUnitZonotope s v ↔ ∃ c : ι → ℝ, (∀ i ∈ s, |c i| ≤ 1) ∧ ∑ i ∈ s, c i • v i = x :=
  Iff.rfl

private lemma mem_convexBody_symmZonotope_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (v : ι → E) (x : E) :
    x ∈ (ConvexBody.symmZonotope s v : Set E) ↔
      ∃ c : ι → ℝ, (∀ i ∈ s, |c i| ≤ 1) ∧ ∑ i ∈ s, c i • v i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [ConvexBody.symmZonotope_empty, ConvexBody.coe_zero, Set.mem_zero]
    simp [eq_comm]
  | insert a s ha ih =>
    have hcoe : (ConvexBody.symmZonotope (insert a s) v : Set E) =
        ((ConvexBody.originSegment (v a) + ConvexBody.symmZonotope s v : ConvexBody E) :
          Set E) := by
      rw [Finset.insert_eq, ConvexBody.symmZonotope_union (Finset.disjoint_singleton_left.mpr ha),
        ConvexBody.symmZonotope_singleton]
    rw [hcoe, ConvexBody.coe_add, Set.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [ConvexBody.coe_originSegment, segment_eq_image] at hy
      obtain ⟨t, ht, hty⟩ := hy
      have hyc : ∃ c₀ : ℝ, |c₀| ≤ 1 ∧ c₀ • v a = y := by
        refine ⟨2 * t - 1, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [← hty, sub_smul, one_smul]
        module
      obtain ⟨c₀, hc₀, rfl⟩ := hyc
      obtain ⟨c, hc, rfl⟩ := (ih z).mp hz
      refine ⟨fun i ↦ if i = a then c₀ else c i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hc₀]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [hne, hc i his]
      · rw [Finset.sum_insert ha]
        dsimp only
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hne]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c a • v a, ?_, ∑ i ∈ s, c i • v i, (ih _).mpr ?_,
        (Finset.sum_insert (f := fun i ↦ c i • v i) ha).symm⟩
      · rw [ConvexBody.coe_originSegment, segment_eq_image]
        obtain ⟨hc1, hc2⟩ := abs_le.mp (hc a (Finset.mem_insert_self a s))
        refine ⟨(c a + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        module
      · exact ⟨c, fun i hi ↦ hc i (Finset.mem_insert_of_mem hi), rfl⟩

/-- Bridge identifying `symmUnitZonotope` with the canonical `ConvexBody.symmZonotope` from
`PaperLib.Geometry.Convex.Zonoid.Basic` via `EuclideanSpace.equiv`. -/
theorem symmUnitZonotope_eq_image_symmZonotope {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin n → ℝ) :
    symmUnitZonotope s v =
      (EuclideanSpace.equiv (Fin n) ℝ) ''
        (ConvexBody.symmZonotope s (fun i ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (v i)) :
          Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  simp only [mem_symmUnitZonotope_iff, Set.mem_image, mem_convexBody_symmZonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (∑ i ∈ s, c i • v i), ⟨c, hc, ?_⟩,
      (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply _⟩
    simp [map_sum, map_smul]
  · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    rw [← hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_smul]
    rfl

/-- Linear-map covariance for `symmUnitZonotope`. -/
theorem image_linearMap_symmUnitZonotope {n m : ℕ} {ι : Type*}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (s : Finset ι) (v : ι → Fin n → ℝ) :
    f '' symmUnitZonotope s v = symmUnitZonotope s (f ∘ v) := by
  ext y
  simp only [Set.mem_image, mem_symmUnitZonotope_iff, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, by simp [map_sum, map_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨∑ i ∈ s, c i • v i, ⟨c, hc, rfl⟩, by simp [map_sum, map_smul]⟩

/-- Affine equivalence between `Convex.zonotope s v` (over `[0, 1]`) and `symmUnitZonotope s v`
(over `[-1, 1]`): `y ↦ 2 • y - ∑ i ∈ s, v i`. -/
theorem symmUnitZonotope_eq_affine_zonotope {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin n → ℝ) :
    symmUnitZonotope s v =
      (fun y : Fin n → ℝ ↦ (2 : ℝ) • y - ∑ i ∈ s, v i) '' Convex.zonotope s v := by
  ext x
  simp only [mem_symmUnitZonotope_iff, Set.mem_image, Convex.mem_zonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ i ∈ s, ((c i + 1) / 2) • v i, ⟨fun i ↦ (c i + 1) / 2, fun i hi ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.mp (hc i hi)
      exact ⟨by linarith, by linarith⟩
    · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      module
  · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun i ↦ 2 * c i - 1, fun i hi ↦ ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith [(hc i hi).1], by linarith [(hc i hi).2]⟩
    · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      module

/-- Volume scaling under `y ↦ 2 • y - a` on `Fin n → ℝ`. -/
theorem volume_affine_two_sub {n : ℕ} (a : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    volume ((fun y : Fin n → ℝ ↦ (2 : ℝ) • y - a) '' S) =
      ENNReal.ofReal ((2 : ℝ) ^ n) * volume S := by
  let T : Set (Fin n → ℝ) := (2 : ℝ) • S
  have himg : (fun y : Fin n → ℝ ↦ (2 : ℝ) • y - a) '' S = (-a +ᵥ ·) '' T := by
    ext x
    simp only [Set.mem_image, T, Set.mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(2 : ℝ) • y, ⟨y, hy, rfl⟩, (sub_eq_neg_add ((2 : ℝ) • y) a).symm⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, sub_eq_neg_add ((2 : ℝ) • y) a⟩
  have htrans : volume ((-a +ᵥ ·) '' T) = volume T := by
    have hpre : (-a +ᵥ ·) '' T = (fun z : Fin n → ℝ ↦ a + z) ⁻¹' T := by
      ext z
      simp only [Set.mem_image, vadd_eq_add, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, h⟩
        have hzw : a + z = w := by linear_combination -h
        exact hzw ▸ hw
      · intro hz
        exact ⟨a + z, hz, by abel⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  rw [himg, htrans, MeasureTheory.Measure.addHaar_smul, Module.finrank_fin_fun]
  have hpow : |(2 : ℝ) ^ n| = (2 : ℝ) ^ n := abs_of_nonneg (by positivity)
  rw [hpow]

/-- Exact Lebesgue volume scaling between `symmUnitZonotope` (`[-1, 1]`) and `Convex.zonotope`
(`[0, 1]`): `volume (symmUnitZonotope s v) = ENNReal.ofReal (2 ^ n) * volume (Convex.zonotope s v)`.
-/
theorem volume_symmUnitZonotope {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℝ) :
    volume (symmUnitZonotope s v) =
      ENNReal.ofReal ((2 : ℝ) ^ n) * volume (Convex.zonotope s v) := by
  rw [symmUnitZonotope_eq_affine_zonotope, volume_affine_two_sub]

/-- Real-valued Lebesgue volume scaling between `symmUnitZonotope` and `Convex.zonotope`. -/
theorem toReal_volume_symmUnitZonotope {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℝ) :
    (volume (symmUnitZonotope s v)).toReal =
      (2 : ℝ) ^ n * (volume (Convex.zonotope s v)).toReal := by
  rw [volume_symmUnitZonotope, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Linear-image scaling of Lebesgue volume on `Fin n → ℝ` under `M.mulVecLin`. -/
theorem volume_image_mulVecLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n → ℝ)) :
    volume (M.mulVecLin '' S) = ENNReal.ofReal |M.det| * volume S := by
  have hHaar : (Pi.basisFun ℝ (Fin n)).addHaar = (volume : Measure (Fin n → ℝ)) :=
    Module.Basis.addHaar_basisFun (Fin n)
  have hlin : M.mulVecLin = Matrix.toLin' M := LinearMap.ext fun _ ↦ rfl
  rw [← hHaar, Measure.addHaar_image_linearMap]
  congr 2
  rw [hlin, LinearMap.det_toLin']

/-- `reachRegion A B N` is the `[-1, 1]` symmetric zonotope generated by columns `(A ^ k * B).col j`
for `k : Fin N` and `j : Fin r`. -/
theorem reachRegion_eq_symmUnitZonotope {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    reachRegion A B N =
      symmUnitZonotope Finset.univ (fun p : Fin N × Fin r ↦ (A ^ p.1.1 * B).col p.2) := by
  ext x
  simp only [mem_reachRegion_iff, mem_symmUnitZonotope_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun p ↦ u (N - 1 - p.1.1) p.2, fun p ↦ ?_, ?_⟩
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mp (hu _ (by omega)) p.2
    · rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add]
      rw [Fintype.sum_prod_type,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ (N - 1 - k) * B) *ᵥ u k)]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrev : (Fin.revPerm k : ℕ) = N - 1 - k.1 := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have hback : N - 1 - (N - 1 - k.1) = k.1 := by omega
      dsimp only
      rw [hrev, hback]
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨c, hc, rfl⟩
    let u : ℕ → Fin r → ℝ := fun k j ↦ if hk : k < N then c (⟨N - 1 - k, by omega⟩, j) else 0
    refine ⟨u, fun k hk ↦ ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp [u, hk, hc]
    · rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add]
      rw [Fintype.sum_prod_type,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ (N - 1 - k) * B) *ᵥ u k)]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrev : (Fin.revPerm k : ℕ) = N - 1 - k.1 := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have hlt : N - 1 - k.1 < N := by omega
      have hback : N - 1 - (N - 1 - k.1) = k.1 := by omega
      have hu_eq : ∀ j : Fin r, u (N - 1 - k.1) j = c (k, j) := by
        intro j
        simp only [u, hlt, ↓reduceDIte]
        have hfin : (⟨N - 1 - (N - 1 - k.1), by omega⟩ : Fin N) = k := Fin.ext hback
        rw [hfin]
      dsimp only
      rw [hrev, hback]
      ext i
      simp [Matrix.mulVec, dotProduct, hu_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm]

/-- Single-input specialization of `reachRegion_eq_symmUnitZonotope`. -/
theorem reachRegion_singleInput_eq_symmUnitZonotope {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (N : ℕ) :
    reachRegion A (singleInputMatrix b) N =
      symmUnitZonotope Finset.univ (fun k : Fin N ↦ (A ^ k.1) *ᵥ b) := by
  rw [reachRegion_eq_symmUnitZonotope]
  ext x
  simp only [mem_symmUnitZonotope_iff, Finset.mem_univ, forall_true_left, Fintype.sum_prod_type,
    Fin.sum_univ_one]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun k ↦ c (k, 0), fun k ↦ hc (k, 0), ?_⟩
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (c (k, 0) • ·) ?_
    ext i
    simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun p ↦ c p.1, fun p ↦ hc p.1, ?_⟩
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k • ·) ?_
    ext i
    simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma isUnit_det_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit A.det := by
  obtain ⟨u, hu⟩ := hA
  refine ⟨⟨u.val.det, u.inv.det, ?_, ?_⟩, congrArg Matrix.det hu⟩
  · rw [← Matrix.det_mul, u.val_inv, Matrix.det_one]
  · rw [← Matrix.det_mul, u.inv_val, Matrix.det_one]

private lemma inv_pow_mul_pow_eq_inv_succ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : ∀ {N k : ℕ}, k < N → A⁻¹ ^ N * A ^ (N - 1 - k) = A⁻¹ * A⁻¹ ^ k := by
  have hAdet : IsUnit A.det := isUnit_det_of_isUnit hA
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  intro N
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    by_cases hlast : k = N
    · subst hlast
      simp [pow_succ']
    · have hklt : k < N := by omega
      have hsub : N + 1 - 1 - k = (N - 1 - k) + 1 := by omega
      rw [hsub, pow_succ (A⁻¹) N, pow_succ' A (N - 1 - k), Matrix.mul_assoc,
        ← Matrix.mul_assoc A⁻¹ A, hAinvA, Matrix.one_mul]
      exact ih hklt

/-- Section 2.1 (`paper04.tex:224`): when `A` is invertible (`IsUnit A`), the null-controllability
region $R^c_N(A, B)$ equals $A^{-1}(R^d_N(A^{-1}, B))$. -/
theorem nullControlRegion_eq_inv_image_reachRegion {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    nullControlRegion A B N = (A⁻¹).mulVecLin '' reachRegion A⁻¹ B N := by
  have hAdet : IsUnit A.det := isUnit_det_of_isUnit hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hinvpow : ∀ m : ℕ, A⁻¹ ^ m * A ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', pow_succ]
      calc A⁻¹ * A⁻¹ ^ m * (A ^ m * A)
          = A⁻¹ * (A⁻¹ ^ m * A ^ m) * A := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ihm, Matrix.mul_one, hAinvA]
  have hpowinv : ∀ m : ℕ, A ^ m * A⁻¹ ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', pow_succ]
      calc A * A ^ m * (A⁻¹ ^ m * A⁻¹)
          = A * (A ^ m * A⁻¹ ^ m) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ihm, Matrix.mul_one, hAAinv]
  ext x₀
  simp only [mem_nullControlRegion_iff, Set.mem_image, mem_reachRegion_iff]
  constructor
  · rintro ⟨u, hu, htraj⟩
    let v : ℕ → Fin r → ℝ := fun k ↦ if k < N then -u (N - 1 - k) else 0
    refine ⟨Matrix.controlTrajectory A⁻¹ B 0 v N, ⟨v, fun k hk ↦ ?_, rfl⟩, ?_⟩
    · simp only [v, hk, ↓reduceIte, norm_neg]
      exact hu _ (by omega)
    · have hmul := congr_arg (fun z ↦ (A⁻¹ ^ N) *ᵥ z) htraj
      rw [Matrix.mulVec_zero, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, hinvpow N, Matrix.one_mulVec, Matrix.mulVec_sum] at hmul
      have hneg : x₀ = -∑ k ∈ Finset.range N, (A⁻¹ ^ N) *ᵥ ((A ^ (N - 1 - k) * B) *ᵥ u k) :=
        eq_neg_of_add_eq_zero_left hmul
      rw [hneg, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
        Matrix.mulVecLin_apply, Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ -((A⁻¹ ^ N) *ᵥ ((A ^ (N - 1 - k) * B) *ᵥ u k)))]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ A⁻¹ *ᵥ ((A⁻¹ ^ (N - 1 - k) * B) *ᵥ v k))]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrev : (Fin.revPerm k : ℕ) = N - 1 - k.1 := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have hrev_lt : N - 1 - k.1 < N := by omega
      have hback : N - 1 - (N - 1 - k.1) = k.1 := by omega
      have hv_eq : v (N - 1 - k.1) = -u k.1 := by
        simp [v, hrev_lt, hback]
      rw [hrev, hback, hv_eq, Matrix.mulVec_neg, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [← Matrix.mul_assoc]
      rw [inv_pow_mul_pow_eq_inv_succ hA k.2]
  · rintro ⟨y, ⟨v, hv, hy⟩, hxy⟩
    let u : ℕ → Fin r → ℝ := fun k ↦ if k < N then -v (N - 1 - k) else 0
    refine ⟨u, fun k hk ↦ ?_, ?_⟩
    · simp only [u, hk, ↓reduceIte, norm_neg]
      exact hv _ (by omega)
    · rw [Matrix.controlTrajectory_eq_pow_add_sum]
      have hx₀ : x₀ = A⁻¹ *ᵥ y := hxy.symm
      rw [hx₀, ← hy, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
        Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
      have hs₁ : (∑ k : Fin N, A ^ N *ᵥ (A⁻¹ *ᵥ ((A⁻¹ ^ (N - 1 - k.1) * B) *ᵥ v k.1))) =
          ∑ k : Fin N, (A ^ k.1 * B) *ᵥ v k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        have hpoweq : A ^ N * A⁻¹ * A⁻¹ ^ (N - 1 - k.1) = A ^ k.1 := by
          calc A ^ N * A⁻¹ * A⁻¹ ^ (N - 1 - k.1)
              = A ^ (k.1 + (N - 1 - k.1 + 1)) * A⁻¹ * A⁻¹ ^ (N - 1 - k.1) := by
                congr 3; omega
            _ = A ^ k.1 * (A ^ (N - 1 - k.1) * A) * A⁻¹ * A⁻¹ ^ (N - 1 - k.1) := by
                rw [pow_add, pow_succ]
            _ = A ^ k.1 * A ^ (N - 1 - k.1) * (A * A⁻¹) * A⁻¹ ^ (N - 1 - k.1) := by
                simp only [Matrix.mul_assoc]
            _ = A ^ k.1 * (A ^ (N - 1 - k.1) * A⁻¹ ^ (N - 1 - k.1)) := by
                rw [hAAinv, Matrix.mul_one, Matrix.mul_assoc]
            _ = A ^ k.1 := by rw [hpowinv, Matrix.mul_one]
        rw [hpoweq]
      have hs₂ : (∑ k : Fin N, (A ^ (N - 1 - k.1) * B) *ᵥ u k.1) =
          -∑ k : Fin N, (A ^ k.1 * B) *ᵥ v k.1 := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrev : (Fin.revPerm k : ℕ) = N - 1 - k.1 := by
          rw [Fin.revPerm_apply, Fin.val_rev]; omega
        have hrev_lt : N - 1 - k.1 < N := by omega
        have hback : N - 1 - (N - 1 - k.1) = k.1 := by omega
        have hu_eq : u (N - 1 - k.1) = -v k.1 := by simp [u, hrev_lt, hback]
        rw [hrev, hback, hu_eq, Matrix.mulVec_neg]
      calc (∑ k : Fin N, (A ^ N *ᵥ (A⁻¹ *ᵥ ((A⁻¹ ^ (N - 1 - k.1) * B) *ᵥ v k.1)) +
            (A ^ (N - 1 - k.1) * B) *ᵥ u k.1))
          = (∑ k : Fin N, A ^ N *ᵥ (A⁻¹ *ᵥ ((A⁻¹ ^ (N - 1 - k.1) * B) *ᵥ v k.1))) +
            (∑ k : Fin N, (A ^ (N - 1 - k.1) * B) *ᵥ u k.1) := Finset.sum_add_distrib
        _ = (∑ k : Fin N, (A ^ k.1 * B) *ᵥ v k.1) + (-∑ k : Fin N, (A ^ k.1 * B) *ᵥ v k.1) := by
            rw [hs₁, hs₂]
        _ = 0 := add_neg_cancel _

end SymmZonotopes

/-! ### 3. Analytical Control-Ability Factors (Sections 2.3 and 4) -/

section AnalyticalFactors

/-- Shape / eigenvalue-evenness factor $F_1$ for $n$ distinct real eigenvalues (Eq. (11)). -/
noncomputable def shapeFactorDistinct {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ j₁ : Fin n, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)|

/-- Circumscribed-hypercube half-side factor $F_{2,i}$ for distinct eigenvalues (Eq. (12)). -/
noncomputable def circumscribedSideDistinct {n : ℕ} (beta lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  |beta i| / (1 - lam i)

/-- Modal controllability factor $F_{3,i}$ for distinct eigenvalues (Eq. (13)). -/
def modalControllabilityDistinct {n : ℕ} (beta : Fin n → ℝ) (i : Fin n) : ℝ :=
  |beta i|

/-- Shape / eigenvalue-evenness factor $F_1$ for $q$ Jordan blocks of sizes `r i` and eigenvalues
`lam i` (Eq. (41)). -/
noncomputable def shapeFactorJordan {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ) : ℝ :=
  |∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
      ((lam i - lam j) / (1 - lam i * lam j)) ^ (r i * r j)| *
    |∏ i : Fin q, (1 - lam i ^ 2)⁻¹ ^ (r i * (r i - 1) / 2)|

/-- Corrected circumscribed-hypercube half-side factor $F_{2,i,j}$ for Jordan block `i` and row
`j : Fin (r i)`, summing `|beta i k| / (1 - lam i) ^ (k.1 - j.1 + 1)` over `k ≥ j` (repairs
the all-negative cancellation bug in Eq. (42)). -/
noncomputable def circumscribedSideJordan {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) (j : Fin (r i)) : ℝ :=
  ∑ s ∈ Finset.range (r i - j.1),
    (if h : j.1 + s < r i then |beta i ⟨j.1 + s, h⟩| else 0) / (1 - lam i) ^ (s + 1)

/-- Literal formula from Eq. (42) (`paper04.tex:636-643`) defined by backward recursion, retained
for discrepancy comparison in `Errata`. -/
noncomputable def circumscribedSideJordanPaper {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) : ℕ → ℝ
  | 0 => if h : 0 < r i then |beta i ⟨r i - 1, by omega⟩| / (1 - lam i) else 0
  | d + 1 =>
    if h : d + 1 < r i then
      |beta i ⟨r i - 1 - (d + 1), by omega⟩ + circumscribedSideJordanPaper r lam beta i d| /
        (1 - lam i)
    else 0

/-- Modal controllability factor $F_{3,i}$ for Jordan block `i` of size `r i` (Eq. (43)). -/
def modalControllabilityJordan {q : ℕ} (r : Fin q → ℕ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) : ℝ :=
  if h : 0 < r i then |beta i ⟨r i - 1, by omega⟩| ^ r i else 1

/-- Definitional unfolding of `shapeFactorDistinct`. -/
theorem shapeFactorDistinct_def {n : ℕ} (lam : Fin n → ℝ) :
    shapeFactorDistinct lam =
      |∏ j₁ : Fin n, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)| :=
  (rfl)

/-- Definitional unfolding of `circumscribedSideDistinct`. -/
theorem circumscribedSideDistinct_def {n : ℕ} (beta lam : Fin n → ℝ) (i : Fin n) :
    circumscribedSideDistinct beta lam i = |beta i| / (1 - lam i) :=
  (rfl)

/-- Definitional unfolding of `modalControllabilityDistinct`. -/
theorem modalControllabilityDistinct_def {n : ℕ} (beta : Fin n → ℝ) (i : Fin n) :
    modalControllabilityDistinct beta i = |beta i| :=
  (rfl)

/-- Definitional unfolding of `shapeFactorJordan`. -/
theorem shapeFactorJordan_def {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ) :
    shapeFactorJordan r lam =
      |∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
          ((lam i - lam j) / (1 - lam i * lam j)) ^ (r i * r j)| *
        |∏ i : Fin q, (1 - lam i ^ 2)⁻¹ ^ (r i * (r i - 1) / 2)| :=
  (rfl)

/-- Backward recurrence satisfied by `circumscribedSideJordan` at the last row `j = r i - 1`. -/
theorem circumscribedSideJordan_last {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) (hri : 0 < r i) :
    circumscribedSideJordan r lam beta i ⟨r i - 1, by omega⟩ =
      |beta i ⟨r i - 1, by omega⟩| / (1 - lam i) := by
  rw [circumscribedSideJordan, show r i - (r i - 1) = 1 by omega, Finset.sum_range_one]
  simp [hri]

/-- Step recurrence for `circumscribedSideJordan` from row `j + 1` to row `j`. -/
theorem circumscribedSideJordan_step {q : ℕ} {r : Fin q → ℕ} (lam : Fin q → ℝ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) {j : ℕ} (hj : j + 1 < r i) :
    circumscribedSideJordan r lam beta i ⟨j, by omega⟩ =
      (|beta i ⟨j, by omega⟩| +
          circumscribedSideJordan r lam beta i ⟨j + 1, hj⟩) / (1 - lam i) := by
  have hsub : r i - j = (r i - (j + 1)) + 1 := by omega
  rw [circumscribedSideJordan, hsub, Finset.sum_range_succ']
  have h0 : j < r i := by omega
  simp only [add_zero, zero_add, pow_one, h0, ↓reduceDIte, circumscribedSideJordan]
  rw [add_comm]
  conv_rhs => rw [add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s < r i - (j + 1) := Finset.mem_range.mp hs
  have h1 : j + (s + 1) < r i := by omega
  have h2 : j + 1 + s < r i := by omega
  simp only [h1, h2, ↓reduceDIte]
  rw [div_div, pow_succ]
  have hidx : (⟨j + (s + 1), h1⟩ : Fin (r i)) = ⟨j + 1 + s, h2⟩ := by
    ext; simp; omega
  rw [hidx]

end AnalyticalFactors

end Papers.arxiv_2004_07982
