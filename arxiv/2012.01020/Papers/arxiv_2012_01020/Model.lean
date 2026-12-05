module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi and Amir G. Aghdam,
   "A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains",
   arXiv:2012.01020 (v1), https://arxiv.org/abs/2012.01020v1. Original paper copyright (c) 2020
   Jalal Arabneydi and Amir G. Aghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Control.MeanFieldGame.Entropic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Mean-Field Coupled Markov Chains: Spaces, Empirical Distributions, Dynamics, and Lipschitz Bounds

Formalization of Sections I.B, II, and III (up to Lemma 1) of Jalal Arabneydi and Amir G. Aghdam,
*"A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains"*
(`arXiv:2012.01020v1`).

## Main declarations

- **Spaces**: `unitCube`, `quantizedCube`,
  `quantizedCubeFinset`, `empiricalSimplex`,
  `empiricalSimplexFinset`.
- **Empirical distributions**: `empiricalDist`, `canonStateVec`,
  `exists_perm_of_empiricalDist_eq`,
  `empiricalDist_eq_empiricalFiniteMeasure_real`.
- **System model & strategies**: `MeanFieldModel`,
  `MeanFieldModel.transProb`, `MeanFieldModel.teamStepCost`,
  `MFSStrategy`, `DecentralizedStrategy`,
  `MeanFieldModel.mfsStatePath`,
  `MeanFieldModel.decentralizedStatePath`.
- **Population realizations & Problem 1**: `MeanFieldModel.IsPopulationRealization`,
  `CanonicalSampleSpace`, `MeanFieldModel.canonicalMeasure`,
  `MeanFieldModel.isPopulationRealization_canonical`,
  `MeanFieldModel.expectedCost`, `MeanFieldModel.decentralizedCost`,
  `MeanFieldModel.optimalMFSCost`, `MeanFieldModel.popExpectedCost`,
  `MeanFieldModel.popDecentralizedCost`,
  `MeanFieldModel.popOptimalMFSCost`,
  `MeanFieldModel.IsProblemSolution`.
- **Aggregate operators & Lemma 1**: `MeanFieldModel.hatF`,
  `MeanFieldModel.hatC`, `MeanFieldModel.IsMeanFieldLipschitz`,
  `MeanFieldModel.exists_lipschitz_hatF_hatC`,
  `MeanFieldModel.hatFLipConst`, `MeanFieldModel.hatCLipConst`,
  `MeanFieldModel.transProb_eq_of_fintype_of_isMeanFieldLipschitz`.

## Source correspondence

- Section I.B, Table I & Eq. (1): `unitCube`, `quantizedCube`, `empiricalSimplex`,
  `ProbabilityTheory.discreteSimplex`.
- Section II, `\eqref{eq:mean-field}`–`\eqref{eq:no-sharing}`, :
  `empiricalDist`, `MeanFieldModel`, `MeanFieldModel.transProb`, `MeanFieldModel.teamStepCost`,
  `MFSStrategy`, `DecentralizedStrategy`, `MeanFieldModel.expectedCost`,
  `MeanFieldModel.optimalMFSCost`, `MeanFieldModel.IsProblemSolution`.
- Section III, , `\eqref{eq:mean-field-f}`,
  `\eqref{eq:mean-field-cost}`, : `MeanFieldModel.IsMeanFieldLipschitz`,
  `MeanFieldModel.hatF`, `MeanFieldModel.hatC`, `MeanFieldModel.exists_lipschitz_hatF_hatC`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory PaperLib
open scoped ENNReal

namespace Papers.arxiv_2012_01020

/-! ### Spaces of Probability Vectors, Unit Cubes, and Uniform Quantizations -/

/-- Product unit cube $\mathcal{I}(\mathcal{X}) = [0, 1]^{\mathcal{X}}$ of `[0, 1]`-valued
functions on `X`. -/
def unitCube (X : Type*) : Set (X → ℝ) := Set.Icc 0 1

lemma unitCube_def (X : Type*) : unitCube X = Set.Icc 0 1 := rfl

section Spaces

variable {X : Type*}

@[simp, grind =] lemma mem_unitCube_iff {p : X → ℝ} :
    p ∈ unitCube X ↔ ∀ x : X, p x ∈ Set.Icc (0 : ℝ) 1 := by
  simp [unitCube, Set.mem_Icc, Pi.le_def, forall_and]

/-- The zero vector belongs to `unitCube X`. -/
theorem zero_mem_unitCube : (0 : X → ℝ) ∈ unitCube X := by simp

/-- `ProbabilityTheory.discreteSimplex X` is contained in `unitCube X`. -/
theorem discreteSimplex_subset_unitCube [Fintype X] :
    ProbabilityTheory.discreteSimplex X ⊆ unitCube X := fun _ hp ↦
  mem_unitCube_iff.mpr fun x ↦ ProbabilityTheory.mem_Icc_of_mem_discreteSimplex hp x

/-- Every vector in `unitCube X` has supremum norm at most `1`. -/
theorem norm_le_one_of_mem_unitCube [Fintype X] {z : X → ℝ} (hz : z ∈ unitCube X) : ‖z‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (mem_unitCube_iff.mp hz x).1]
  exact (mem_unitCube_iff.mp hz x).2

/-- Any two vectors in `unitCube X` lie at supremum distance at most `1`. -/
theorem norm_sub_le_one_of_mem_unitCube [Fintype X] {z₁ z₂ : X → ℝ}
    (hz₁ : z₁ ∈ unitCube X) (hz₂ : z₂ ∈ unitCube X) : ‖z₁ - z₂‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro x
  have h1 := mem_unitCube_iff.mp hz₁ x; have h2 := mem_unitCube_iff.mp hz₂ x
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Uniformly `1 / n`-quantized unit cube $\mathcal{Q}_n$. -/
def quantizedCube (X : Type*) (n : ℕ) : Set (X → ℝ) :=
  {p | ∀ x : X, ∃ k ≤ n, p x = (k : ℝ) / (n : ℝ)}

lemma quantizedCube_def (X : Type*) (n : ℕ) :
    quantizedCube X n = {p | ∀ x : X, ∃ k ≤ n, p x = (k : ℝ) / (n : ℝ)} := rfl

@[simp, grind =] lemma mem_quantizedCube_iff {n : ℕ} {p : X → ℝ} :
    p ∈ quantizedCube X n ↔ ∀ x : X, ∃ k ≤ n, p x = (k : ℝ) / (n : ℝ) := Iff.rfl

/-- Every vector in `quantizedCube X n` lies in `unitCube X` (including `n = 0` via `x / 0 = 0`). -/
theorem quantizedCube_subset_unitCube {n : ℕ} : quantizedCube X n ⊆ unitCube X := by
  intro p hp; rw [mem_unitCube_iff]; intro x
  rcases hp x with ⟨k, hkn, hpx⟩; rw [hpx]
  refine ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hkn)

/-- Finite set realizing `quantizedCube X n` for finite `X`. -/
noncomputable def quantizedCubeFinset (X : Type*) [Fintype X] (n : ℕ) : Finset (X → ℝ) := by
  classical
  exact (Fintype.piFinset fun _ : X ↦ Finset.range (n + 1)).image fun k x ↦ (k x : ℝ) / (n : ℝ)

@[simp] lemma mem_quantizedCubeFinset [Fintype X] {n : ℕ} {p : X → ℝ} :
    p ∈ quantizedCubeFinset X n ↔ p ∈ quantizedCube X n := by
  classical
  simp only [quantizedCubeFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, mem_quantizedCube_iff]
  refine ⟨fun ⟨k, hk, h⟩ x ↦ h ▸ ⟨k x, hk x, rfl⟩, fun hp ↦ ?_⟩
  choose k hk hpk using hp; exact ⟨k, hk, funext fun x ↦ (hpk x).symm⟩

/-- Coercing `quantizedCubeFinset X n` to `Set (X → ℝ)` yields `quantizedCube X n`. -/
@[simp] theorem coe_quantizedCubeFinset (X : Type*) [Fintype X] (n : ℕ) :
    (quantizedCubeFinset X n : Set (X → ℝ)) = quantizedCube X n :=
  Set.ext fun _ ↦ mem_quantizedCubeFinset

/-- The zero vector belongs to `quantizedCube X n`. -/
theorem zero_mem_quantizedCube {n : ℕ} : (0 : X → ℝ) ∈ quantizedCube X n :=
  fun _ ↦ ⟨0, Nat.zero_le n, by simp⟩

/-- `quantizedCubeFinset X n` is nonempty, witnessed by `0 : X → ℝ`. -/
theorem quantizedCubeFinset_nonempty (X : Type*) [Fintype X] (n : ℕ) :
    (quantizedCubeFinset X n).Nonempty := ⟨0, mem_quantizedCubeFinset.mpr zero_mem_quantizedCube⟩

/-- Empirical probability simplex $\mathcal{M}_n$ of `1 / n`-quantized distributions on `X`. -/
def empiricalSimplex (X : Type*) [Fintype X] (n : ℕ) : Set (X → ℝ) :=
  {p | (∀ x : X, ∃ k ≤ n, p x = (k : ℝ) / (n : ℝ)) ∧ ∑ x : X, p x = 1}

lemma empiricalSimplex_def (X : Type*) [Fintype X] (n : ℕ) : empiricalSimplex X n =
    {p | (∀ x : X, ∃ k ≤ n, p x = (k : ℝ) / (n : ℝ)) ∧ ∑ x : X, p x = 1} := rfl

@[simp, grind =] lemma mem_empiricalSimplex_iff [Fintype X] {n : ℕ} {p : X → ℝ} :
    p ∈ empiricalSimplex X n ↔
      (∀ x : X, ∃ k ≤ n, p x = (k : ℝ) / (n : ℝ)) ∧ ∑ x : X, p x = 1 := Iff.rfl

/-- `empiricalSimplex X n` equals `ProbabilityTheory.discreteSimplex X ∩ quantizedCube X n`. -/
theorem empiricalSimplex_eq_inter (X : Type*) [Fintype X] (n : ℕ) :
    empiricalSimplex X n = ProbabilityTheory.discreteSimplex X ∩ quantizedCube X n := by
  ext p
  simp only [mem_empiricalSimplex_iff, Set.mem_inter_iff,
    ProbabilityTheory.mem_discreteSimplex_iff, mem_quantizedCube_iff]
  exact ⟨fun ⟨hq, hs⟩ ↦ ⟨⟨fun x ↦ (mem_unitCube_iff.mp (quantizedCube_subset_unitCube hq) x).1,
    hs⟩, hq⟩, fun ⟨⟨_, hs⟩, hq⟩ ↦ ⟨hq, hs⟩⟩

/-- `empiricalSimplex X n` is contained in `ProbabilityTheory.discreteSimplex X`. -/
theorem empiricalSimplex_subset_discreteSimplex [Fintype X] {n : ℕ} :
    empiricalSimplex X n ⊆ ProbabilityTheory.discreteSimplex X :=
  (empiricalSimplex_eq_inter X n).trans_subset Set.inter_subset_left

/-- `empiricalSimplex X n` is contained in `quantizedCube X n`. -/
theorem empiricalSimplex_subset_quantizedCube [Fintype X] {n : ℕ} :
    empiricalSimplex X n ⊆ quantizedCube X n :=
  (empiricalSimplex_eq_inter X n).trans_subset Set.inter_subset_right

/-- Finite set realizing `empiricalSimplex X n`. -/
noncomputable def empiricalSimplexFinset (X : Type*) [Fintype X] (n : ℕ) : Finset (X → ℝ) := by
  classical
  exact (quantizedCubeFinset X n).filter fun p ↦ ∑ x : X, p x = 1

@[simp]
lemma mem_empiricalSimplexFinset [Fintype X] {n : ℕ} {p : X → ℝ} :
    p ∈ empiricalSimplexFinset X n ↔ p ∈ empiricalSimplex X n := by
  classical simp [empiricalSimplexFinset]

/-- Coercing `empiricalSimplexFinset X n` to `Set (X → ℝ)` yields `empiricalSimplex X n`. -/
@[simp] theorem coe_empiricalSimplexFinset (X : Type*) [Fintype X] (n : ℕ) :
    (empiricalSimplexFinset X n : Set (X → ℝ)) = empiricalSimplex X n :=
  Set.ext fun _ ↦ mem_empiricalSimplexFinset

end Spaces

/-! ### Empirical State Distribution of a Finite Population -/

/-- Empirical distribution $m(x) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}(x^i = x)$ of `xs`. -/
noncomputable def empiricalDist {X : Type*} {n : ℕ} (xs : Fin n → X) (x : X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ({x} : Set X).indicator 1 (xs i)

lemma empiricalDist_def {X : Type*} {n : ℕ} (xs : Fin n → X) :
    empiricalDist xs = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ({x} : Set X).indicator 1 (xs i) := rfl

lemma empiricalDist_apply {X : Type*} {n : ℕ} (xs : Fin n → X) (x : X) :
    empiricalDist xs x = (n : ℝ)⁻¹ * ∑ i : Fin n, ({x} : Set X).indicator 1 (xs i) := rfl

section EmpiricalDist

variable {X : Type*}

private lemma indicator_singleton_one_apply [DecidableEq X] (x y : X) :
    ({x} : Set X).indicator (1 : X → ℝ) y = if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [h]

private lemma sum_indicator_singleton_eq_card [DecidableEq X] {n : ℕ} (xs : Fin n → X) (x : X) :
    (∑ i : Fin n, ({x} : Set X).indicator (1 : X → ℝ) (xs i)) =
      ((Finset.univ.filter fun i : Fin n ↦ xs i = x).card : ℝ) := by
  simp_rw [indicator_singleton_one_apply]; simp

/-- `empiricalDist xs x` is nonnegative for all `x`. -/
theorem empiricalDist_nonneg {n : ℕ} (xs : Fin n → X) (x : X) : 0 ≤ empiricalDist xs x := by
  classical rw [empiricalDist_apply, sum_indicator_singleton_eq_card]; positivity

/-- `empiricalDist xs x ≤ 1` for all `x`. -/
theorem empiricalDist_le_one {n : ℕ} (xs : Fin n → X) (x : X) : empiricalDist xs x ≤ 1 := by
  classical
  rw [empiricalDist_apply, sum_indicator_singleton_eq_card, inv_mul_eq_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (div_le_one (Nat.cast_pos.mpr hn)).mpr ?_
    exact_mod_cast (Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ xs i = x)).trans_eq
      (Fintype.card_fin n)

/-- Every empirical distribution lies in `unitCube X`. -/
theorem empiricalDist_mem_unitCube {n : ℕ} (xs : Fin n → X) : empiricalDist xs ∈ unitCube X :=
  mem_unitCube_iff.mpr fun x ↦ ⟨empiricalDist_nonneg xs x, empiricalDist_le_one xs x⟩

/-- Integrating a function `g : X → ℝ` against `empiricalDist xs` equals the empirical average of
`g ∘ xs` when `0 < n`. -/
theorem sum_empiricalDist_mul [Fintype X] {n : ℕ} (hn : 0 < n) (xs : Fin n → X) (g : X → ℝ) :
    ∑ x : X, empiricalDist xs x * g x = (n : ℝ)⁻¹ * ∑ i : Fin n, g (xs i) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply mul_left_cancel₀ hn0
  rw [Finset.mul_sum, mul_inv_cancel_left₀ hn0]
  have hterm : ∀ x : X, (n : ℝ) * (empiricalDist xs x * g x) =
      ∑ i : Fin n, if xs i = x then g x else 0 := fun x ↦ by
    rw [empiricalDist_apply, ← mul_assoc, mul_inv_cancel_left₀ hn0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [indicator_singleton_one_apply]; split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The coordinates of `empiricalDist xs` sum to `1` when `0 < n`. -/
@[simp]
theorem sum_empiricalDist [Fintype X] {n : ℕ} (hn : 0 < n) (xs : Fin n → X) :
    ∑ x : X, empiricalDist xs x = 1 := by
  have h := sum_empiricalDist_mul hn xs (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- When `0 < n`, `empiricalDist xs` belongs to `ProbabilityTheory.discreteSimplex X`. -/
theorem empiricalDist_mem_discreteSimplex [Fintype X] {n : ℕ} (hn : 0 < n) (xs : Fin n → X) :
    empiricalDist xs ∈ ProbabilityTheory.discreteSimplex X :=
  ProbabilityTheory.mem_discreteSimplex_iff.mpr ⟨empiricalDist_nonneg xs, sum_empiricalDist hn xs⟩

/-- When `0 < n`, `empiricalDist xs` belongs to `empiricalSimplex X n`. -/
theorem empiricalDist_mem_empiricalSimplex [Fintype X] {n : ℕ} (hn : 0 < n) (xs : Fin n → X) :
    empiricalDist xs ∈ empiricalSimplex X n := by
  classical
  refine ⟨fun x ↦ ⟨(Finset.univ.filter fun i : Fin n ↦ xs i = x).card,
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n), ?_⟩, sum_empiricalDist hn xs⟩
  rw [empiricalDist_apply, sum_indicator_singleton_eq_card, inv_mul_eq_div]

/-- `empiricalDist` is invariant under permutations of the agent index set `Fin n`. -/
@[simp]
theorem empiricalDist_comp_equiv {n : ℕ} (xs : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    empiricalDist (xs ∘ σ) = empiricalDist xs := by
  ext x; simp only [empiricalDist_apply, Function.comp_apply]
  congr 1; exact Equiv.sum_comp σ fun i ↦ ({x} : Set X).indicator (1 : X → ℝ) (xs i)

/-- Two population vectors `xs, ys : Fin n → X` (`0 < n`) with equal empirical distributions differ
by a permutation of `Fin n`. -/
theorem exists_perm_of_empiricalDist_eq {n : ℕ} (hn : 0 < n) {xs ys : Fin n → X}
    (h : empiricalDist xs = empiricalDist ys) :
    ∃ σ : Equiv.Perm (Fin n), xs ∘ σ = ys := by
  classical
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hcard : ∀ x : X, Fintype.card {i : Fin n // ys i = x} =
      Fintype.card {i : Fin n // xs i = x} := fun x ↦ by
    have hx := congr_fun h x
    rw [empiricalDist_apply, empiricalDist_apply, sum_indicator_singleton_eq_card,
      sum_indicator_singleton_eq_card] at hx
    simpa [Fintype.card_subtype] using Nat.cast_injective (mul_left_cancel₀ hn0 hx.symm)
  let e : ∀ x : X, {i : Fin n // ys i = x} ≃ {i : Fin n // xs i = x} :=
    fun x ↦ Fintype.equivOfCardEq (hcard x)
  exact ⟨(Equiv.sigmaFiberEquiv ys).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv xs)),
    funext fun i ↦ (e (ys i) ⟨i, rfl⟩).2⟩

/-- Every distribution `m ∈ empiricalSimplex X n` (`0 < n`) is realized as `empiricalDist xs` for
some population state vector `xs : Fin n → X`. -/
theorem exists_empiricalDist_eq_of_mem_empiricalSimplex [Fintype X] {n : ℕ} (hn : 0 < n)
    {m : X → ℝ} (hm : m ∈ empiricalSimplex X n) :
    ∃ xs : Fin n → X, empiricalDist xs = m := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  choose k hkn hmk using hm.1
  have hsum_real : (∑ x : X, (k x : ℝ)) = (n : ℝ) := by
    have hs := hm.2; simp_rw [hmk, div_eq_mul_inv, ← Finset.sum_mul] at hs
    exact (mul_inv_eq_one₀ hn0).mp hs
  have hsum_nat : ∑ x : X, k x = n := by exact_mod_cast hsum_real
  let φ : Fin n ≃ Σ x : X, Fin (k x) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hsum_nat])
  refine ⟨fun i ↦ (φ i).1, funext fun x₀ ↦ ?_⟩
  rw [empiricalDist_apply, sum_indicator_singleton_eq_card, hmk x₀, inv_mul_eq_div]; congr 1
  let ψ₁ : {i : Fin n // (φ i).1 = x₀} ≃ {p : Σ x : X, Fin (k x) // p.1 = x₀} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨φ i, hi⟩, invFun := fun ⟨p, hp⟩ ↦ ⟨φ.symm p, by simp [hp]⟩
      left_inv := fun ⟨i, _⟩ ↦ by simp, right_inv := fun ⟨p, _⟩ ↦ by simp }
  let ψ₂ : {p : Σ x : X, Fin (k x) // p.1 = x₀} ≃ Fin (k x₀) :=
    { toFun := fun ⟨⟨_, j⟩, hx⟩ ↦ hx ▸ j, invFun := fun j ↦ ⟨⟨x₀, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨_, j⟩, rfl⟩; rfl, right_inv := fun _ ↦ rfl }
  have hsub : Fintype.card {i : Fin n // (φ i).1 = x₀} = k x₀ := by
    simpa using Fintype.card_congr (ψ₁.trans ψ₂)
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (φ i).1 = x₀).card = k x₀ := by
    simpa [Fintype.card_subtype] using hsub
  exact_mod_cast hfilt

/-- Canonical representative population vector `Fin n → X` realizing `m ∈ empiricalSimplex X n`. -/
noncomputable def canonStateVec [Fintype X] {n : ℕ} (hn : 0 < n) {m : X → ℝ}
    (hm : m ∈ empiricalSimplex X n) : Fin n → X :=
  (exists_empiricalDist_eq_of_mem_empiricalSimplex hn hm).choose

@[simp]
theorem empiricalDist_canonStateVec [Fintype X] {n : ℕ} (hn : 0 < n) {m : X → ℝ}
    (hm : m ∈ empiricalSimplex X n) :
    empiricalDist (canonStateVec hn hm) = m :=
  (exists_empiricalDist_eq_of_mem_empiricalSimplex hn hm).choose_spec

/-- Bridge to `TauCeti.Probability.empiricalFiniteMeasure`: on any measurable space with measurable
singletons, the real singleton mass of `empiricalFiniteMeasure xs` equals `empiricalDist xs x`. -/
theorem empiricalDist_eq_empiricalFiniteMeasure_real [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (xs : Fin n → X) (x : X) :
    (TauCeti.Probability.empiricalFiniteMeasure xs : Measure X).real {x} = empiricalDist xs x := by
  classical
  rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_singleton x),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    empiricalDist_apply]; congr 1
  rw [ENNReal.toReal_sum (fun i _ ↦ by by_cases h : xs i = x <;> simp [h])]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : xs i = x <;> simp [h]

end EmpiricalDist

/-! ### Mean-Field Coupled Markov Chain System and Information Structures -/

/-- Homogeneous finite-horizon mean-field coupled Markov chain model over finite state space `X`,
finite action space `U`, measurable local noise space `W`, and horizon `T`. -/
@[ext]
structure MeanFieldModel (X U W : Type*) [Fintype X] [Fintype U] [MeasurableSpace W]
    (T : ℕ) where
  /-- Per-step state transition map $f_t(x, u, w, z)$ (`\eqref{eq:model1}`). -/
  step : Fin T → X → U → W → (X → ℝ) → X
  /-- Per-step individual cost $\ell_t(x, u, z) \ge 0$. -/
  cost : Fin T → X → U → (X → ℝ) → ℝ
  /-- Common probability mass function of initial agent states $x^i_1$. -/
  initLaw : X → ℝ
  /-- Common probability distribution of per-step local noises $w^i_t$. -/
  noiseLaw : Fin T → ProbabilityMeasure W
  /-- Measurability of transition fibers $\{w \mid f_t(x, u, w, z) = y\}$. -/
  measurableSet_step_eq : ∀ t x u z y, MeasurableSet {w : W | step t x u w z = y}
  /-- Nonnegativity of per-step individual costs $\ell_t(x, u, z) \ge 0$. -/
  cost_nonneg : ∀ t x u z, 0 ≤ cost t x u z
  /-- Nonnegativity of initial state probabilities. -/
  initLaw_nonneg : ∀ x, 0 ≤ initLaw x
  /-- Normalization $\sum_{x \in \mathcal{X}} \mathbb{P}(x^i_1 = x) = 1$. -/
  sum_initLaw : ∑ x : X, initLaw x = 1

/-- Homogeneous mean-field sharing (MFS) strategy $u^i_t = g_t(x^i_t, m_t)$. -/
abbrev MFSStrategy (X U : Type*) (T : ℕ) := Fin T → X → (X → ℝ) → U

/-- Homogeneous fully decentralized strategy $u^i_t = \gamma_t(x^i_t)$. -/
abbrev DecentralizedStrategy (X U : Type*) (T : ℕ) := Fin T → X → U

/-- View a fully decentralized strategy as a mean-field sharing strategy ignoring the mean-field
argument. -/
def DecentralizedStrategy.toMFSStrategy {X U : Type*} {T : ℕ}
    (γ : DecentralizedStrategy X U T) : MFSStrategy X U T :=
  fun t x _ ↦ γ t x

@[simp]
lemma DecentralizedStrategy.toMFSStrategy_apply {X U : Type*} {T : ℕ}
    (γ : DecentralizedStrategy X U T) (t : Fin T) (x : X) (z : X → ℝ) :
    DecentralizedStrategy.toMFSStrategy γ t x z = γ t x := rfl

section ModelDynamics

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- The initial state distribution `M.initLaw` belongs to `ProbabilityTheory.discreteSimplex X`. -/
theorem MeanFieldModel.initLaw_mem_discreteSimplex (M : MeanFieldModel X U W T) :
    M.initLaw ∈ ProbabilityTheory.discreteSimplex X :=
  ProbabilityTheory.mem_discreteSimplex_iff.mpr ⟨M.initLaw_nonneg, M.sum_initLaw⟩

/-- The initial state distribution `M.initLaw` belongs to `unitCube X`. -/
theorem MeanFieldModel.initLaw_mem_unitCube (M : MeanFieldModel X U W T) :
    M.initLaw ∈ unitCube X :=
  discreteSimplex_subset_unitCube M.initLaw_mem_discreteSimplex

/-- Controlled Markov transition probability $\mathbb{P}(y \mid x, u, z)$ (`\eqref{eq:model2}`,
`\eqref{eq:relation-models}`). -/
noncomputable def MeanFieldModel.transProb (M : MeanFieldModel X U W T)
    (t : Fin T) (y x : X) (u : U) (z : X → ℝ) : ℝ :=
  (M.noiseLaw t : Measure W).real {w : W | M.step t x u w z = y}

lemma MeanFieldModel.transProb_def (M : MeanFieldModel X U W T)
    (t : Fin T) (y x : X) (u : U) (z : X → ℝ) :
    M.transProb t y x u z = (M.noiseLaw t : Measure W).real {w : W | M.step t x u w z = y} := rfl

/-- Transition probabilities are nonnegative. -/
theorem MeanFieldModel.transProb_nonneg (M : MeanFieldModel X U W T)
    (t : Fin T) (y x : X) (u : U) (z : X → ℝ) : 0 ≤ M.transProb t y x u z :=
  measureReal_nonneg

/-- Transition probabilities are bounded above by `1`. -/
theorem MeanFieldModel.transProb_le_one (M : MeanFieldModel X U W T)
    (t : Fin T) (y x : X) (u : U) (z : X → ℝ) : M.transProb t y x u z ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Transition probabilities sum to `1` over the next state `y : X`. -/
@[simp]
theorem MeanFieldModel.sum_transProb (M : MeanFieldModel X U W T)
    (t : Fin T) (x : X) (u : U) (z : X → ℝ) : ∑ y : X, M.transProb t y x u z = 1 := by
  simp only [MeanFieldModel.transProb_def]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset X))
      (fun y : X ↦ {w : W | M.step t x u w z = y}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hw1 hw2 ↦ hne (hw1.symm.trans hw2)
  rw [← measureReal_biUnion_finset hdisj (fun y _ ↦ M.measurableSet_step_eq t x u z y)]
  have hunion : (⋃ y ∈ (Finset.univ : Finset X), {w : W | M.step t x u w z = y}) = Set.univ := by
    ext w; simp
  rw [hunion, probReal_univ]

/-- For fixed `(t, x, u, z)`, `y ↦ M.transProb t y x u z` belongs to
`ProbabilityTheory.discreteSimplex X`. -/
theorem MeanFieldModel.transProb_mem_discreteSimplex (M : MeanFieldModel X U W T)
    (t : Fin T) (x : X) (u : U) (z : X → ℝ) :
    (fun y ↦ M.transProb t y x u z) ∈ ProbabilityTheory.discreteSimplex X :=
  ProbabilityTheory.mem_discreteSimplex_iff.mpr
    ⟨fun y ↦ M.transProb_nonneg t y x u z, M.sum_transProb t x u z⟩

/-- Finite-noise representation `\eqref{eq:relation-models}` of `M.transProb`. -/
theorem MeanFieldModel.transProb_eq_sum_fintype [Fintype W] [MeasurableSingletonClass W]
    (M : MeanFieldModel X U W T) (t : Fin T) (y x : X) (u : U) (z : X → ℝ) :
    M.transProb t y x u z =
      ∑ w : W, ({y} : Set X).indicator 1 (M.step t x u w z) *
        (M.noiseLaw t : Measure W).real {w} := by
  classical
  rw [MeanFieldModel.transProb_def]
  let S : Finset W := Finset.univ.filter fun w : W ↦ M.step t x u w z = y
  have hset : {w : W | M.step t x u w z = y} = ⋃ w ∈ S, ({w} : Set W) := by ext w; simp [S]
  have hdisj : Set.PairwiseDisjoint (↑S) (fun w : W ↦ ({w} : Set W)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hset, measureReal_biUnion_finset hdisj (fun w _ ↦ measurableSet_singleton w),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [indicator_singleton_one_apply]; split_ifs <;> simp

/-- Per-step average team cost $c_t(\mathbf{x}_t, \mathbf{u}_t) =
\frac{1}{n} \sum_{i=1}^n \ell_t(x^i_t, u^i_t, m_t)$. -/
noncomputable def MeanFieldModel.teamStepCost (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (xs : Fin n → X) (us : Fin n → U) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, M.cost t (xs i) (us i) (empiricalDist xs)

lemma MeanFieldModel.teamStepCost_def (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (xs : Fin n → X) (us : Fin n → U) :
    M.teamStepCost t xs us =
      (n : ℝ)⁻¹ * ∑ i : Fin n, M.cost t (xs i) (us i) (empiricalDist xs) := rfl

/-- Per-step team cost is nonnegative. -/
theorem MeanFieldModel.teamStepCost_nonneg (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (xs : Fin n → X) (us : Fin n → U) : 0 ≤ M.teamStepCost t xs us :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ M.cost_nonneg t (xs i) (us i) (empiricalDist xs))

/-- Pathwise state trajectory `(x_0, …, x_T)` of `n` agents under MFS strategy `g`, initial state
vector `xInit`, and noise sequence `wSeq`. -/
noncomputable def MeanFieldModel.mfsStatePath (M : MeanFieldModel X U W T) {n : ℕ}
    (g : MFSStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) :
    Fin (T + 1) → Fin n → X :=
  Fin.induction xInit fun t xs i ↦
    let m := empiricalDist xs; M.step t (xs i) (g t (xs i) m) (wSeq t i) m

@[simp]
theorem MeanFieldModel.mfsStatePath_zero (M : MeanFieldModel X U W T) {n : ℕ}
    (g : MFSStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) :
    M.mfsStatePath g xInit wSeq 0 = xInit := by simp [MeanFieldModel.mfsStatePath]

@[simp]
theorem MeanFieldModel.mfsStatePath_succ (M : MeanFieldModel X U W T) {n : ℕ}
    (g : MFSStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) (t : Fin T) :
    M.mfsStatePath g xInit wSeq t.succ = fun i ↦
      let xs := M.mfsStatePath g xInit wSeq t.castSucc
      let m := empiricalDist xs
      M.step t (xs i) (g t (xs i) m) (wSeq t i) m := by simp [MeanFieldModel.mfsStatePath]

/-- Causality (prefix determinism): `M.mfsStatePath g xInit wSeq k` depends on `wSeq s` only for
`s.val < k.val`. -/
theorem MeanFieldModel.mfsStatePath_eq_of_prefix (M : MeanFieldModel X U W T) {n : ℕ}
    (g : MFSStrategy X U T) (xInit : Fin n → X) (wSeq₁ wSeq₂ : Fin T → Fin n → W)
    (k : Fin (T + 1)) (hw : ∀ s : Fin T, s.val < k.val → wSeq₁ s = wSeq₂ s) :
    M.mfsStatePath g xInit wSeq₁ k = M.mfsStatePath g xInit wSeq₂ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp [ih fun s hs ↦ hw s (Nat.lt_succ_of_lt hs), hw t (Nat.lt_succ_self t.val)]

/-- Pathwise empirical distribution trajectory `m_k = empiricalDist (x_k)` under MFS strategy
`g`. -/
noncomputable def MeanFieldModel.mfsMeanFieldPath (M : MeanFieldModel X U W T) {n : ℕ}
    (g : MFSStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W)
    (k : Fin (T + 1)) : X → ℝ :=
  empiricalDist (M.mfsStatePath g xInit wSeq k)

@[simp]
lemma MeanFieldModel.mfsMeanFieldPath_apply (M : MeanFieldModel X U W T) {n : ℕ}
    (g : MFSStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) (k : Fin (T + 1)) :
    M.mfsMeanFieldPath g xInit wSeq k = empiricalDist (M.mfsStatePath g xInit wSeq k) := rfl

/-- Pathwise state trajectory of `n` agents under fully decentralized strategy `γ`. -/
noncomputable def MeanFieldModel.decentralizedStatePath (M : MeanFieldModel X U W T) {n : ℕ}
    (γ : DecentralizedStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) :
    Fin (T + 1) → Fin n → X :=
  M.mfsStatePath (DecentralizedStrategy.toMFSStrategy γ) xInit wSeq

lemma MeanFieldModel.decentralizedStatePath_def (M : MeanFieldModel X U W T) {n : ℕ}
    (γ : DecentralizedStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) :
    M.decentralizedStatePath γ xInit wSeq =
      M.mfsStatePath (DecentralizedStrategy.toMFSStrategy γ) xInit wSeq := rfl

@[simp]
theorem MeanFieldModel.decentralizedStatePath_zero (M : MeanFieldModel X U W T) {n : ℕ}
    (γ : DecentralizedStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) :
    M.decentralizedStatePath γ xInit wSeq 0 = xInit :=
  M.mfsStatePath_zero (DecentralizedStrategy.toMFSStrategy γ) xInit wSeq

@[simp]
theorem MeanFieldModel.decentralizedStatePath_succ (M : MeanFieldModel X U W T) {n : ℕ}
    (γ : DecentralizedStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) (t : Fin T) :
    M.decentralizedStatePath γ xInit wSeq t.succ = fun i ↦
      let xs := M.decentralizedStatePath γ xInit wSeq t.castSucc
      let m := empiricalDist xs
      M.step t (xs i) (γ t (xs i)) (wSeq t i) m :=
  M.mfsStatePath_succ (DecentralizedStrategy.toMFSStrategy γ) xInit wSeq t

/-- Pathwise empirical distribution trajectory under fully decentralized strategy `γ`. -/
noncomputable def MeanFieldModel.decentralizedMeanFieldPath (M : MeanFieldModel X U W T) {n : ℕ}
    (γ : DecentralizedStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W)
    (k : Fin (T + 1)) : X → ℝ :=
  empiricalDist (M.decentralizedStatePath γ xInit wSeq k)

@[simp] lemma MeanFieldModel.decentralizedMeanFieldPath_apply (M : MeanFieldModel X U W T) {n : ℕ}
    (γ : DecentralizedStrategy X U T) (xInit : Fin n → X) (wSeq : Fin T → Fin n → W)
    (k : Fin (T + 1)) :
    M.decentralizedMeanFieldPath γ xInit wSeq k =
      empiricalDist (M.decentralizedStatePath γ xInit wSeq k) := rfl

end ModelDynamics

/-! ### Population Realizations, Canonical Sample Space, and Problem 1 -/

/-- Canonical sample space carrying initial agent states and local noise realizations. -/
@[ext] structure CanonicalSampleSpace (X W : Type*) (n T : ℕ) where
  /-- Initial state vector `(x^1_1, …, x^n_1)` across the `n` agents. -/
  init : Fin n → X
  /-- Per-step local noise realizations `(w^i_t)_{t, i}`. -/
  noise : Fin T → Fin n → W

/-- Measurable space on `CanonicalSampleSpace X W n T`. -/
instance instMeasurableSpaceCanonicalSampleSpace {X W : Type*} [MeasurableSpace W] {n T : ℕ} :
    MeasurableSpace (CanonicalSampleSpace X W n T) :=
  (⊤ : MeasurableSpace (Fin n → X)).comap CanonicalSampleSpace.init ⊔
    MeasurableSpace.comap CanonicalSampleSpace.noise inferInstance

/-- Initial state random vector on `CanonicalSampleSpace X W n T`. -/
def canonicalInit {X W : Type*} {n T : ℕ} (ω : CanonicalSampleSpace X W n T) : Fin n → X := ω.init

@[simp] lemma canonicalInit_apply {X W : Type*} {n T : ℕ} (ω : CanonicalSampleSpace X W n T) :
    canonicalInit ω = ω.init := rfl

/-- Step-`t` local noise random vector on `CanonicalSampleSpace X W n T`. -/
def canonicalNoise {X W : Type*} {n T : ℕ} (t : Fin T)
    (ω : CanonicalSampleSpace X W n T) : Fin n → W := ω.noise t

@[simp] lemma canonicalNoise_apply {X W : Type*} {n T : ℕ} (t : Fin T)
    (ω : CanonicalSampleSpace X W n T) : canonicalNoise t ω = ω.noise t := rfl

private lemma measurable_canonicalEmbed {X W : Type*} [MeasurableSpace W] {n T : ℕ}
    (xs : Fin n → X) :
    Measurable (fun w : Fin T → Fin n → W ↦ (⟨xs, w⟩ : CanonicalSampleSpace X W n T)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun w ↦ (⟨xs, w⟩ : CanonicalSampleSpace X W n T))
    ((⊤ : MeasurableSpace (Fin n → X)).comap CanonicalSampleSpace.init ⊔
      MeasurableSpace.comap CanonicalSampleSpace.noise inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact sup_le (measurable_iff_comap_le.mp (@measurable_const _ _ ⊤ _ xs))
    (measurable_iff_comap_le.mp measurable_id)

private lemma measurableSet_canonicalInit_eq {X W : Type*} [MeasurableSpace W] {n T : ℕ}
    (xs : Fin n → X) : MeasurableSet {ω : CanonicalSampleSpace X W n T | canonicalInit ω = xs} :=
  le_sup_left (a := (⊤ : MeasurableSpace (Fin n → X)).comap CanonicalSampleSpace.init) _
    ⟨{xs}, trivial, rfl⟩

private lemma measurable_canonicalNoise_coord {X W : Type*} [MeasurableSpace W] {n T : ℕ}
    (t : Fin T) (i : Fin n) :
    Measurable (fun ω : CanonicalSampleSpace X W n T ↦ canonicalNoise t ω i) := by
  have hnoise : Measurable (CanonicalSampleSpace.noise :
      CanonicalSampleSpace X W n T → Fin T → Fin n → W) := Measurable.of_comap_le le_sup_right
  exact ((measurable_pi_apply i).comp (measurable_pi_apply t)).comp hnoise

section PopulationRealization

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Predicate stating that `(Ω, P, xInit, noise)` realizes the `n`-agent primitive random variables
of `M` with independent i.i.d. initial states `xInit ∼ M.initLaw^⊗n` and mutually independent
per-step i.i.d. noises `noise t ∼ (M.noiseLaw t)^⊗n`. -/
def MeanFieldModel.IsPopulationRealization (M : MeanFieldModel X U W T) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ xs : Fin n → X, MeasurableSet {ω | xInit ω = xs}) ∧
  (∀ t : Fin T, ∀ i : Fin n, Measurable (fun ω ↦ noise t ω i)) ∧
  (∀ (xs : Fin n → X) (A : Fin T → Fin n → Set W), (∀ t i, MeasurableSet (A t i)) →
    P ({ω | xInit ω = xs} ∩ ⋂ t : Fin T, ⋂ i : Fin n, {ω | noise t ω i ∈ A t i}) =
      ENNReal.ofReal (∏ i : Fin n, M.initLaw (xs i)) *
        ∏ t : Fin T, ∏ i : Fin n, (M.noiseLaw t : Measure W) (A t i))

lemma MeanFieldModel.isPopulationRealization_def (M : MeanFieldModel X U W T) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W) :
    M.IsPopulationRealization n P xInit noise ↔
      IsProbabilityMeasure P ∧
      (∀ xs : Fin n → X, MeasurableSet {ω | xInit ω = xs}) ∧
      (∀ t : Fin T, ∀ i : Fin n, Measurable (fun ω ↦ noise t ω i)) ∧
      (∀ (xs : Fin n → X) (A : Fin T → Fin n → Set W), (∀ t i, MeasurableSet (A t i)) →
        P ({ω | xInit ω = xs} ∩ ⋂ t : Fin T, ⋂ i : Fin n, {ω | noise t ω i ∈ A t i}) =
          ENNReal.ofReal (∏ i : Fin n, M.initLaw (xs i)) *
            ∏ t : Fin T, ∏ i : Fin n, (M.noiseLaw t : Measure W) (A t i)) := Iff.rfl

namespace MeanFieldModel.IsPopulationRealization

variable {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}

/-- The underlying probability measure `P` of a population realization is a probability measure. -/
theorem isProbabilityMeasure (hReal : M.IsPopulationRealization n P xInit noise) :
    IsProbabilityMeasure P := hReal.1

/-- Every initial state fiber `{ω | xInit ω = xs}` is measurable. -/
theorem measurableSet_xInit_eq (hReal : M.IsPopulationRealization n P xInit noise)
    (xs : Fin n → X) : MeasurableSet {ω | xInit ω = xs} := hReal.2.1 xs

/-- Every coordinate local noise `ω ↦ noise t ω i` is measurable. -/
theorem measurable_noise (hReal : M.IsPopulationRealization n P xInit noise)
    (t : Fin T) (i : Fin n) : Measurable (fun ω ↦ noise t ω i) := hReal.2.2.1 t i

/-- Exact product measure formula on joint `(xInit, noise)` cylinder events. -/
theorem measure_cylinder (hReal : M.IsPopulationRealization n P xInit noise)
    (xs : Fin n → X) {A : Fin T → Fin n → Set W} (hA : ∀ t i, MeasurableSet (A t i)) :
    P ({ω | xInit ω = xs} ∩ ⋂ t : Fin T, ⋂ i : Fin n, {ω | noise t ω i ∈ A t i}) =
      ENNReal.ofReal (∏ i : Fin n, M.initLaw (xs i)) *
        ∏ t : Fin T, ∏ i : Fin n, (M.noiseLaw t : Measure W) (A t i) := hReal.2.2.2 xs A hA

/-- `ENNReal`-valued probability of `{ω | xInit ω = xs}`. -/
theorem measure_xInit_eq (hReal : M.IsPopulationRealization n P xInit noise) (xs : Fin n → X) :
    P {ω | xInit ω = xs} = ENNReal.ofReal (∏ i : Fin n, M.initLaw (xs i)) := by
  have h := hReal.measure_cylinder xs (A := fun _ _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
  simpa [Set.ofPred_true] using h

/-- Real-valued probability of `{ω | xInit ω = xs}` equals `∏ i, M.initLaw (xs i)`. -/
theorem measureReal_xInit_eq (hReal : M.IsPopulationRealization n P xInit noise)
    (xs : Fin n → X) : P.real {ω | xInit ω = xs} = ∏ i : Fin n, M.initLaw (xs i) := by
  rw [Measure.real, hReal.measure_xInit_eq xs,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ M.initLaw_nonneg (xs i))]

private lemma sum_prod_initLaw_eq_one (M : MeanFieldModel X U W T) (n : ℕ) :
    (∑ xs : Fin n → X, ENNReal.ofReal (∏ i : Fin n, M.initLaw (xs i))) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun xs _ ↦ Finset.prod_nonneg fun i _ ↦ M.initLaw_nonneg (xs i)),
    ← Fintype.prod_sum fun _ x ↦ M.initLaw x, Finset.prod_const, M.sum_initLaw, one_pow,
    ENNReal.ofReal_one]

/-- Marginal cylinder law of the full noise array across all steps and agents. -/
theorem measure_noise_cylinder (hReal : M.IsPopulationRealization n P xInit noise)
    {A : Fin T → Fin n → Set W} (hA : ∀ t i, MeasurableSet (A t i)) :
    P (⋂ t : Fin T, ⋂ i : Fin n, {ω | noise t ω i ∈ A t i}) =
      ∏ t : Fin T, ∏ i : Fin n, (M.noiseLaw t : Measure W) (A t i) := by
  let E : Set Ω := ⋂ t : Fin T, ⋂ i : Fin n, {ω | noise t ω i ∈ A t i}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun i ↦ hReal.measurable_noise t i (hA t i)
  have hpart : E = ⋃ xs ∈ (Finset.univ : Finset (Fin n → X)), ({ω | xInit ω = xs} ∩ E) := by
    ext ω; simp [E]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → X)))
      (fun xs : Fin n → X ↦ {ω | xInit ω = xs} ∩ E) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  change P E = _
  rw [hpart, measure_biUnion_finset hdisj
    (fun xs _ ↦ (hReal.measurableSet_xInit_eq xs).inter hE_meas)]
  simp_rw [E, hReal.measure_cylinder _ hA, ← Finset.sum_mul, sum_prod_initLaw_eq_one, one_mul]

/-- Step-`t` joint noise cylinder law across the `n` agents. -/
theorem measure_noise_step (hReal : M.IsPopulationRealization n P xInit noise)
    (t : Fin T) (B : Fin n → Set W) (hB : ∀ i, MeasurableSet (B i)) :
    P (⋂ i : Fin n, {ω | noise t ω i ∈ B i}) =
      ∏ i : Fin n, (M.noiseLaw t : Measure W) (B i) := by
  classical
  let A : Fin T → Fin n → Set W := fun s i ↦ if s = t then B i else Set.univ
  have hA : ∀ s i, MeasurableSet (A s i) := fun s i ↦ by
    by_cases hst : s = t <;> simp [A, hst, hB i]
  have hset : (⋂ i : Fin n, {ω | noise t ω i ∈ B i}) =
      ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ A s i} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, A]
    refine ⟨fun h s i ↦ ?_, fun h i ↦ by simpa using h t i⟩
    by_cases hst : s = t <;> simp [hst, h i]
  rw [hset, hReal.measure_noise_cylinder hA, Finset.prod_eq_single t]
  · simp [A]
  · intro s _ hst; simp [A, hst]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Each single-agent noise `ω ↦ noise t ω i` has distribution `M.noiseLaw t`. -/
theorem map_noise_coord (hReal : M.IsPopulationRealization n P xInit noise)
    (t : Fin T) (i : Fin n) :
    Measure.map (fun ω ↦ noise t ω i) P = (M.noiseLaw t : Measure W) := by
  classical
  ext S hS; rw [Measure.map_apply (hReal.measurable_noise t i) hS]
  let B : Fin n → Set W := fun j ↦ if j = i then S else Set.univ
  have hB : ∀ j, MeasurableSet (B j) := fun j ↦ by by_cases hji : j = i <;> simp [B, hji, hS]
  have hpre : (fun ω ↦ noise t ω i) ⁻¹' S = ⋂ j : Fin n, {ω | noise t ω j ∈ B j} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, B]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hji : j = i <;> simp [hji, h]
  rw [hpre, hReal.measure_noise_step t B hB, Finset.prod_eq_single i]
  · simp [B]
  · intro j _ hji; simp [B, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- At each time step `t`, the `n` agents' local noises `(ω ↦ noise t ω i)_{i : Fin n}` are
mutually independent under `P`. -/
theorem iIndepFun_noise (hReal : M.IsPopulationRealization n P xInit noise) (t : Fin T) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ noise t ω i) P := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let B : Fin n → Set W := fun i ↦ if i ∈ S then sets i else Set.univ
  have hB : ∀ i, MeasurableSet (B i) := fun i ↦
    if hi : i ∈ S then by simpa [B, hi] using hsets i hi else by simp [B, hi]
  have hinter : (⋂ i ∈ S, (fun ω ↦ noise t ω i) ⁻¹' sets i) =
      ⋂ i : Fin n, {ω | noise t ω i ∈ B i} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, B]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ by simpa [hi] using h i⟩
    by_cases hi : i ∈ S
    · simpa [hi] using h i hi
    · simp [hi]
  rw [hinter, hReal.measure_noise_step t B hB, ← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [B, hi, ↓reduceIte, ← hReal.map_noise_coord t i,
      Measure.map_apply (hReal.measurable_noise t i) (hsets i hi)]
  · intro i _ hi; simp [B, hi]

omit [MeasurableSpace Ω] in
private lemma mfsStatePath_succ_event_eq (g : MFSStrategy X U T) (t : Fin T) (ys : Fin n → X) :
    {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys} =
      ⋃ xs ∈ (Finset.univ : Finset (Fin n → X)),
        ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
          ⋂ i : Fin n, {ω | noise t ω i ∈
            {w : W | M.step t (xs i) (g t (xs i) (empiricalDist xs)) w
              (empiricalDist xs) = ys i}}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun h ↦ ⟨_, ⟨trivial, rfl, fun i ↦ ?_⟩⟩, ?_⟩
  · simpa [MeanFieldModel.mfsStatePath_succ] using congr_fun h i
  · rintro ⟨xs, _, hxs, hstep⟩; ext i; simpa [MeanFieldModel.mfsStatePath_succ, hxs] using hstep i

/-- Every state-trajectory fiber `{ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs}` is
measurable. -/
theorem measurableSet_mfsStatePath_eq (hReal : M.IsPopulationRealization n P xInit noise)
    (g : MFSStrategy X U T) (k : Fin (T + 1)) (xs : Fin n → X) :
    MeasurableSet {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs} := by
  induction k using Fin.induction generalizing xs with
  | zero => simpa [MeanFieldModel.mfsStatePath_zero] using hReal.measurableSet_xInit_eq xs
  | succ t ih =>
    rw [mfsStatePath_succ_event_eq]
    exact Finset.measurableSet_biUnion _ fun xs₀ _ ↦ (ih xs₀).inter <|
      MeasurableSet.iInter fun i ↦ hReal.measurable_noise t i
        (M.measurableSet_step_eq t (xs₀ i) (g t (xs₀ i) (empiricalDist xs₀))
          (empiricalDist xs₀) (xs i))

private theorem measure_mfsStatePath_inter_future
    (hReal : M.IsPopulationRealization n P xInit noise)
    (g : MFSStrategy X U T) (k : Fin (T + 1)) (xs : Fin n → X)
    {A : Fin T → Fin n → Set W} (hA : ∀ s i, MeasurableSet (A s i))
    (hpast : ∀ s : Fin T, s.val < k.val → ∀ i, A s i = Set.univ) :
    P ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs} ∩
        ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ A s i}) =
      P {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs} *
        ∏ s : Fin T, ∏ i : Fin n, (M.noiseLaw s : Measure W) (A s i) := by
  classical
  induction k using Fin.induction generalizing xs A with
  | zero =>
    simp only [MeanFieldModel.mfsStatePath_zero]
    rw [hReal.measure_cylinder xs hA, hReal.measure_xInit_eq xs]
  | succ t ih =>
    let F : (Fin n → X) → (Fin n → X) → Fin n → Set W := fun xs₀ ys₀ i ↦
      {w : W | M.step t (xs₀ i) (g t (xs₀ i) (empiricalDist xs₀)) w (empiricalDist xs₀) = ys₀ i}
    have hF_meas : ∀ xs₀ ys₀ i, MeasurableSet (F xs₀ ys₀ i) := fun xs₀ ys₀ i ↦
      M.measurableSet_step_eq t (xs₀ i) (g t (xs₀ i) (empiricalDist xs₀))
        (empiricalDist xs₀) (ys₀ i)
    have hfut_meas : MeasurableSet (⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ A s i}) :=
      MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun i ↦
        hReal.measurable_noise s i (hA s i)
    have hpiece : ∀ xs₀ : Fin n → X, ∀ B : Fin T → Fin n → Set W,
        (∀ s i, MeasurableSet (B s i)) →
        (∀ s : Fin T, s.val < (t.succ).val → ∀ i, B s i = Set.univ) →
        P (({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} ∩
            ⋂ i : Fin n, {ω | noise t ω i ∈ F xs₀ xs i}) ∩
            ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ B s i}) =
          (P {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} *
            ∏ i : Fin n, (M.noiseLaw t : Measure W) (F xs₀ xs i)) *
            ∏ s : Fin T, ∏ i : Fin n, (M.noiseLaw s : Measure W) (B s i) := by
      intro xs₀ B hB hBpast
      let B' : Fin T → Fin n → Set W := fun s i ↦ if s = t then F xs₀ xs i else B s i
      have hB'_meas : ∀ s i, MeasurableSet (B' s i) := fun s i ↦ by
        by_cases hst : s = t <;> simp [B', hst, hF_meas xs₀ xs i, hB s i]
      have hB'_past : ∀ s : Fin T, s.val < t.castSucc.val → ∀ i, B' s i = Set.univ := by
        intro s hs i
        have hst : s ≠ t := fun h ↦ by subst h; simp at hs
        simp [B', hst, hBpast s (Nat.lt_succ_of_lt hs) i]
      have hBt : ∀ i, B t i = Set.univ := hBpast t (Nat.lt_succ_self t.val)
      have hset_eq : (({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} ∩
            ⋂ i : Fin n, {ω | noise t ω i ∈ F xs₀ xs i}) ∩
            ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ B s i}) =
          ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} ∩
            ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ B' s i}) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, B']
        refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun s i ↦ ?_⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i ↦ by simpa using h2 t i⟩, fun s i ↦ ?_⟩⟩
        · by_cases hst : s = t
          · subst hst; simpa using h2 i
          · simpa [hst] using h3 s i
        · by_cases hst : s = t
          · simp [hst, hBt i]
          · have hs := h2 s i; simpa [hst] using hs
      rw [hset_eq, ih xs₀ hB'_meas hB'_past, mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ
          (fun s ↦ ∏ i : Fin n, (M.noiseLaw s : Measure W) (B s i)) (Finset.mem_univ t)]
      have hBt1 : (∏ i : Fin n, (M.noiseLaw t : Measure W) (B t i)) = 1 := by simp [hBt]
      have hB't : (∏ i : Fin n, (M.noiseLaw t : Measure W) (B' t i)) =
          ∏ i : Fin n, (M.noiseLaw t : Measure W) (F xs₀ xs i) := by simp [B']
      have herase :
          (∏ s ∈ Finset.univ.erase t, ∏ i : Fin n, (M.noiseLaw s : Measure W) (B' s i)) =
            ∏ s ∈ Finset.univ.erase t, ∏ i : Fin n, (M.noiseLaw s : Measure W) (B s i) :=
        Finset.prod_congr rfl fun s hs ↦ by simp [B', Finset.ne_of_mem_erase hs]
      rw [hBt1, one_mul, hB't, herase]
    have hmeas_piece : ∀ xs₀ : Fin n → X, MeasurableSet
        ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} ∩
          ⋂ i : Fin n, {ω | noise t ω i ∈ F xs₀ xs i}) := fun xs₀ ↦
      (hReal.measurableSet_mfsStatePath_eq g t.castSucc xs₀).inter
        (MeasurableSet.iInter fun i ↦ hReal.measurable_noise t i (hF_meas xs₀ xs i))
    have hdisj_fut : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → X)))
        (fun xs₀ : Fin n → X ↦
          ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} ∩
            ⋂ i : Fin n, {ω | noise t ω i ∈ F xs₀ xs i}) ∩
            ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ A s i}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.1.symm.trans h2.1.1)
    have hdisj_base : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → X)))
        (fun xs₀ : Fin n → X ↦
          {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs₀} ∩
            ⋂ i : Fin n, {ω | noise t ω i ∈ F xs₀ xs i}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    rw [mfsStatePath_succ_event_eq, Set.iUnion₂_inter,
      measure_biUnion_finset hdisj_fut (fun xs₀ _ ↦ (hmeas_piece xs₀).inter hfut_meas)]
    simp_rw [hpiece _ A hA hpast, ← Finset.sum_mul]; congr 1
    rw [measure_biUnion_finset hdisj_base (fun xs₀ _ ↦ hmeas_piece xs₀)]
    refine Finset.sum_congr rfl fun xs₀ _ ↦ ?_
    have huniv := hpiece xs₀ (fun _ _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
      (fun _ _ _ ↦ rfl)
    simp only [Set.mem_univ, Set.ofPred_true, Set.iInter_univ, Set.inter_univ, measure_univ,
      Finset.prod_const_one, mul_one] at huniv
    exact huniv.symm

/-- Exact one-step Markov transition probability for the `n`-agent MFS state trajectory. -/
theorem measureReal_mfsStatePath_succ_eq (hReal : M.IsPopulationRealization n P xInit noise)
    (g : MFSStrategy X U T) (t : Fin T) (xs ys : Fin n → X) :
    P.real ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
        {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys}) =
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
        ∏ i : Fin n, M.transProb t (ys i) (xs i)
          (g t (xs i) (empiricalDist xs)) (empiricalDist xs) := by
  classical
  let F : Fin n → Set W := fun i ↦
    {w : W | M.step t (xs i) (g t (xs i) (empiricalDist xs)) w (empiricalDist xs) = ys i}
  let A : Fin T → Fin n → Set W := fun s i ↦ if s = t then F i else Set.univ
  have hA : ∀ s i, MeasurableSet (A s i) := fun s i ↦
    if hst : s = t then by
      subst hst
      simpa only [A, ↓reduceIte, F] using
        M.measurableSet_step_eq s (xs i) (g s (xs i) (empiricalDist xs)) (empiricalDist xs) (ys i)
    else by simp [A, hst]
  have hpast : ∀ s : Fin T, s.val < t.castSucc.val → ∀ i, A s i = Set.univ := fun s hs i ↦ by
    have hst : s ≠ t := fun h ↦ by subst h; simp at hs
    simp [A, hst]
  have hset : ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
        {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys}) =
      ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
        ⋂ s : Fin T, ⋂ i : Fin n, {ω | noise s ω i ∈ A s i}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, A]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun s i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, funext fun i ↦ ?_⟩⟩
    · by_cases hst : s = t
      · subst hst; simpa [F, MeanFieldModel.mfsStatePath_succ, h1] using congr_fun h2 i
      · simp [hst]
    · simpa [F, MeanFieldModel.mfsStatePath_succ, h1] using h2 t i
  rw [hset, Measure.real, hReal.measure_mfsStatePath_inter_future g t.castSucc xs hA hpast,
    ENNReal.toReal_mul, ← Measure.real]; congr 1
  rw [Finset.prod_eq_single t]
  · simp [A, ENNReal.toReal_prod]; rfl
  · intro s _ hst; simp [A, hst]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma integral_comp_fintype {α : Type*} [Fintype α] [IsProbabilityMeasure P]
    (f : Ω → α) (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (φ : α → ℝ) :
    ∫ ω, φ (f ω) ∂P = ∑ a : α, P.real {ω | f ω = a} * φ a := by
  classical
  have hEq : (fun ω ↦ φ (f ω)) = fun ω ↦ ∑ a : α, ({ω' | f ω' = a}).indicator (fun _ ↦ φ a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hEq, integral_finsetSum _ fun a _ ↦ (integrable_const (φ a)).indicator (hf a)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_indicator_const (φ a) (hf a), smul_eq_mul]

private lemma integrable_comp_fintype {α : Type*} [Finite α] [IsProbabilityMeasure P]
    (f : Ω → α) (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (φ : α → ℝ) :
    Integrable (fun ω ↦ φ (f ω)) P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hEq : (fun ω ↦ φ (f ω)) = fun ω ↦ ∑ a : α, ({ω' | f ω' = a}).indicator (fun _ ↦ φ a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hEq]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_const (μ := P) (φ a)).indicator (hf a)

/-- Bochner integral of any function of `M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k`
reduces to the finite state-space sum weighted by `P.real`. -/
theorem integral_comp_mfsStatePath_eq (hReal : M.IsPopulationRealization n P xInit noise)
    (g : MFSStrategy X U T) (k : Fin (T + 1)) (φ : (Fin n → X) → ℝ) :
    ∫ ω, φ (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k) ∂P =
      ∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs} * φ xs := by
  have _ : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  exact integral_comp_fintype _ (hReal.measurableSet_mfsStatePath_eq g k) φ

/-- Bochner integral of any function of consecutive states `(x_t, x_{t+1})` reduces to the finite
sum weighted by `P.real` and the product Markov kernel `∏ i, M.transProb`. -/
theorem integral_comp_mfsStatePath_pair_eq (hReal : M.IsPopulationRealization n P xInit noise)
    (g : MFSStrategy X U T) (t : Fin T) (φ : (Fin n → X) → (Fin n → X) → ℝ) :
    ∫ ω, φ (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc)
        (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ) ∂P =
      ∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
          ∑ ys : Fin n → X,
            (∏ i : Fin n, M.transProb t (ys i) (xs i)
              (g t (xs i) (empiricalDist xs)) (empiricalDist xs)) * φ xs ys := by
  have _ : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  have hpair_set : ∀ xs ys : Fin n → X,
      {ω | (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc,
        M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ) = (xs, ys)} =
      ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
        {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys}) := fun xs ys ↦ by
    ext ω; simp [Prod.ext_iff]
  have hmeas : ∀ p : (Fin n → X) × (Fin n → X), MeasurableSet
      {ω | (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc,
        M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ) = p} := fun ⟨xs, ys⟩ ↦ by
    rw [hpair_set xs ys]
    exact (hReal.measurableSet_mfsStatePath_eq g t.castSucc xs).inter
      (hReal.measurableSet_mfsStatePath_eq g t.succ ys)
  rw [integral_comp_fintype
    (fun ω ↦ (M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc,
      M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ)) hmeas (fun p ↦ φ p.1 p.2),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ys _ ↦ by
    rw [hpair_set xs ys, hReal.measureReal_mfsStatePath_succ_eq g t xs ys, mul_assoc]

/-- Chapman–Kolmogorov one-step marginal recursion for `mfsStatePath`. -/
theorem measureReal_mfsStatePath_succ_sum (hReal : M.IsPopulationRealization n P xInit noise)
    (g : MFSStrategy X U T) (t : Fin T) (ys : Fin n → X) :
    P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys} =
      ∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
          ∏ i : Fin n, M.transProb t (ys i) (xs i)
            (g t (xs i) (empiricalDist xs)) (empiricalDist xs) := by
  have _ : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  have hpart : {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys} =
      ⋃ xs ∈ (Finset.univ : Finset (Fin n → X)),
        ({ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
          {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys}) := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → X)))
      (fun xs : Fin n → X ↦
        {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} ∩
          {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.succ = ys}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hpart, measureReal_biUnion_finset hdisj
    (fun xs _ ↦ (hReal.measurableSet_mfsStatePath_eq g t.castSucc xs).inter
      (hReal.measurableSet_mfsStatePath_eq g t.succ ys))]
  exact Finset.sum_congr rfl fun xs _ ↦ hReal.measureReal_mfsStatePath_succ_eq g t xs ys

/-- Any two population realizations of `M` induce identical state-trajectory marginal laws at all
steps `k : Fin (T + 1)`. -/
theorem measureReal_mfsStatePath_eq_of_realization
    (hReal₁ : M.IsPopulationRealization n P xInit noise)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    {xInit₂ : Ω₂ → Fin n → X} {noise₂ : Fin T → Ω₂ → Fin n → W}
    (hReal₂ : M.IsPopulationRealization n P₂ xInit₂ noise₂)
    (g : MFSStrategy X U T) (k : Fin (T + 1)) (xs : Fin n → X) :
    P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs} =
      P₂.real {ω | M.mfsStatePath g (xInit₂ ω) (fun s ↦ noise₂ s ω) k = xs} := by
  induction k using Fin.induction generalizing xs with
  | zero =>
    simp [MeanFieldModel.mfsStatePath_zero, hReal₁.measureReal_xInit_eq,
      hReal₂.measureReal_xInit_eq]
  | succ t ih =>
    rw [hReal₁.measureReal_mfsStatePath_succ_sum g t xs,
      hReal₂.measureReal_mfsStatePath_succ_sum g t xs]
    exact Finset.sum_congr rfl fun xs₀ _ ↦ by rw [ih xs₀]

end MeanFieldModel.IsPopulationRealization

/-- Canonical product probability measure on `CanonicalSampleSpace X W n T` realizing `M` for
population size `n`. -/
noncomputable def MeanFieldModel.canonicalMeasure (M : MeanFieldModel X U W T) (n : ℕ) :
    Measure (CanonicalSampleSpace X W n T) :=
  let μNoise : Measure (Fin T → Fin n → W) :=
    Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin n ↦ (M.noiseLaw t : Measure W)
  ∑ xs : Fin n → X, ENNReal.ofReal (∏ i : Fin n, M.initLaw (xs i)) •
    Measure.map (fun w ↦ (⟨xs, w⟩ : CanonicalSampleSpace X W n T)) μNoise

/-- `(CanonicalSampleSpace X W n T, M.canonicalMeasure n, canonicalInit, canonicalNoise)` is a
valid `IsPopulationRealization` of `M` for every population size `n : ℕ`. -/
theorem MeanFieldModel.isPopulationRealization_canonical (M : MeanFieldModel X U W T) (n : ℕ) :
    M.IsPopulationRealization n (M.canonicalMeasure n) canonicalInit canonicalNoise := by
  refine ⟨⟨?_⟩, measurableSet_canonicalInit_eq, measurable_canonicalNoise_coord, ?_⟩
  · dsimp only [MeanFieldModel.canonicalMeasure]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_canonicalEmbed _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
    exact IsPopulationRealization.sum_prod_initLaw_eq_one M n
  · intro xs A hA; classical
    let S : Set (CanonicalSampleSpace X W n T) :=
      {ω | canonicalInit ω = xs} ∩ ⋂ t : Fin T, ⋂ i : Fin n, {ω | canonicalNoise t ω i ∈ A t i}
    have hS : MeasurableSet S := (measurableSet_canonicalInit_eq xs).inter
      (MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun i ↦
        measurable_canonicalNoise_coord t i (hA t i))
    change M.canonicalMeasure n S = _; dsimp only [MeanFieldModel.canonicalMeasure]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_canonicalEmbed _) hS]
    rw [Finset.sum_eq_single xs]
    · congr 1
      have hpre : (fun w : Fin T → Fin n → W ↦ (⟨xs, w⟩ : CanonicalSampleSpace X W n T)) ⁻¹' S =
          Set.univ.pi fun t : Fin T ↦ Set.univ.pi (A t) := by ext w; simp [S]
      rw [hpre, Measure.pi_pi]
      exact Finset.prod_congr rfl fun t _ ↦ Measure.pi_pi _ (A t)
    · intro xs' _ hne
      have h0 : (fun w : Fin T → Fin n → W ↦ (⟨xs', w⟩ : CanonicalSampleSpace X W n T)) ⁻¹' S =
          ∅ := by ext w; simp [S, hne]
      simp [h0]
    · intro hxs; exact absurd (Finset.mem_univ xs) hxs

/-- Expected total team cost
$J(\mathbf{g}) = \mathbb{E}[\sum_{t=1}^T c_t(\mathbf{x}_t, \mathbf{u}_t)]$ under MFS strategy `g`
(`\eqref{eq:total cost}`). -/
noncomputable def MeanFieldModel.expectedCost (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (g : MFSStrategy X U T) : ℝ :=
  ∫ ω, ∑ t : Fin T,
    let xs := M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc
    M.teamStepCost t xs (fun i ↦ g t (xs i) (empiricalDist xs)) ∂P

lemma MeanFieldModel.expectedCost_def (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (g : MFSStrategy X U T) :
    M.expectedCost P xInit noise g = ∫ ω, ∑ t : Fin T,
      let xs := M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc
      M.teamStepCost t xs (fun i ↦ g t (xs i) (empiricalDist xs)) ∂P := rfl

/-- Expected total team cost under a fully decentralized strategy `γ`. -/
noncomputable def MeanFieldModel.decentralizedCost (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (γ : DecentralizedStrategy X U T) : ℝ :=
  M.expectedCost P xInit noise (DecentralizedStrategy.toMFSStrategy γ)

lemma MeanFieldModel.decentralizedCost_def (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (γ : DecentralizedStrategy X U T) :
    M.decentralizedCost P xInit noise γ =
      M.expectedCost P xInit noise (DecentralizedStrategy.toMFSStrategy γ) := rfl

/-- Optimal total cost $J^\ast = \inf_{\mathbf{g}} J(\mathbf{g})$ over all homogeneous mean-field
sharing strategies. -/
noncomputable def MeanFieldModel.optimalMFSCost (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) : ℝ :=
  ⨅ g : MFSStrategy X U T, M.expectedCost P xInit noise g

lemma MeanFieldModel.optimalMFSCost_def (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) :
    M.optimalMFSCost P xInit noise = ⨅ g : MFSStrategy X U T, M.expectedCost P xInit noise g := rfl

/-- Expected total team cost evaluated on the canonical population realization of size `n`. -/
noncomputable def MeanFieldModel.popExpectedCost (M : MeanFieldModel X U W T) (n : ℕ)
    (g : MFSStrategy X U T) : ℝ :=
  M.expectedCost (M.canonicalMeasure n) canonicalInit canonicalNoise g

lemma MeanFieldModel.popExpectedCost_def (M : MeanFieldModel X U W T) (n : ℕ)
    (g : MFSStrategy X U T) :
    M.popExpectedCost n g = M.expectedCost (M.canonicalMeasure n) canonicalInit canonicalNoise g :=
  rfl

/-- Expected decentralized team cost on the canonical population realization of size `n`. -/
noncomputable def MeanFieldModel.popDecentralizedCost (M : MeanFieldModel X U W T) (n : ℕ)
    (γ : DecentralizedStrategy X U T) : ℝ :=
  M.decentralizedCost (M.canonicalMeasure n) canonicalInit canonicalNoise γ

lemma MeanFieldModel.popDecentralizedCost_def (M : MeanFieldModel X U W T) (n : ℕ)
    (γ : DecentralizedStrategy X U T) :
    M.popDecentralizedCost n γ =
      M.decentralizedCost (M.canonicalMeasure n) canonicalInit canonicalNoise γ := rfl

/-- Optimal MFS cost $J^\ast$ evaluated on the canonical population realization of size `n`. -/
noncomputable def MeanFieldModel.popOptimalMFSCost (M : MeanFieldModel X U W T) (n : ℕ) : ℝ :=
  M.optimalMFSCost (M.canonicalMeasure n) canonicalInit canonicalNoise

lemma MeanFieldModel.popOptimalMFSCost_def (M : MeanFieldModel X U W T) (n : ℕ) :
    M.popOptimalMFSCost n = M.optimalMFSCost (M.canonicalMeasure n) canonicalInit canonicalNoise :=
  rfl

/-- Expected total cost is nonnegative on any measure space. -/
theorem MeanFieldModel.expectedCost_nonneg (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (g : MFSStrategy X U T) :
    0 ≤ M.expectedCost P xInit noise g :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun t _ ↦ M.teamStepCost_nonneg t _ _

/-- Optimal MFS cost is bounded above by the expected cost of any MFS strategy `g`. -/
theorem MeanFieldModel.optimalMFSCost_le_expectedCost (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (g : MFSStrategy X U T) :
    M.optimalMFSCost P xInit noise ≤ M.expectedCost P xInit noise g :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun g' ↦ M.expectedCost_nonneg P xInit noise g'⟩ g

/-- Optimal MFS cost is bounded above by the expected cost of any decentralized strategy `γ`. -/
theorem MeanFieldModel.optimalMFSCost_le_decentralizedCost (M : MeanFieldModel X U W T) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (xInit : Ω → Fin n → X)
    (noise : Fin T → Ω → Fin n → W) (γ : DecentralizedStrategy X U T) :
    M.optimalMFSCost P xInit noise ≤ M.decentralizedCost P xInit noise γ :=
  M.optimalMFSCost_le_expectedCost P xInit noise (DecentralizedStrategy.toMFSStrategy γ)

/-- Under any population realization `hReal`, `expectedCost` decomposes into the finite sum over
`t : Fin T` of step expectations. -/
theorem MeanFieldModel.IsPopulationRealization.expectedCost_eq_sum
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (g : MFSStrategy X U T) :
    M.expectedCost P xInit noise g = ∑ t : Fin T, ∑ xs : Fin n → X,
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
        M.teamStepCost t xs (fun i ↦ g t (xs i) (empiricalDist xs)) := by
  have _ : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  rw [MeanFieldModel.expectedCost_def, integral_finsetSum _ fun t _ ↦
    IsPopulationRealization.integrable_comp_fintype _
      (hReal.measurableSet_mfsStatePath_eq g t.castSucc)
      (fun xs ↦ M.teamStepCost t xs (fun i ↦ g t (xs i) (empiricalDist xs)))]
  exact Finset.sum_congr rfl fun t _ ↦ hReal.integral_comp_mfsStatePath_eq g t.castSucc
    (fun xs ↦ M.teamStepCost t xs (fun i ↦ g t (xs i) (empiricalDist xs)))

/-- Realization invariance of `expectedCost`: every population realization agrees with
`M.popExpectedCost n g`. -/
theorem MeanFieldModel.IsPopulationRealization.expectedCost_eq_popExpectedCost
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (g : MFSStrategy X U T) :
    M.expectedCost P xInit noise g = M.popExpectedCost n g := by
  have hCan := M.isPopulationRealization_canonical n
  rw [MeanFieldModel.popExpectedCost_def, hReal.expectedCost_eq_sum g, hCan.expectedCost_eq_sum g]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun xs _ ↦ by
    rw [hReal.measureReal_mfsStatePath_eq_of_realization hCan g t.castSucc xs]

/-- Realization invariance of `decentralizedCost`. -/
theorem MeanFieldModel.IsPopulationRealization.decentralizedCost_eq_popDecentralizedCost
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (γ : DecentralizedStrategy X U T) :
    M.decentralizedCost P xInit noise γ = M.popDecentralizedCost n γ :=
  hReal.expectedCost_eq_popExpectedCost (DecentralizedStrategy.toMFSStrategy γ)

/-- Realization invariance of `optimalMFSCost`. -/
theorem MeanFieldModel.IsPopulationRealization.optimalMFSCost_eq_popOptimalMFSCost
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) :
    M.optimalMFSCost P xInit noise = M.popOptimalMFSCost n :=
  iInf_congr fun g ↦ hReal.expectedCost_eq_popExpectedCost g

/-- Problem 1 (, `\eqref{eq:approximation error-definition}`): a fully
decentralized strategy `γ` is an `ε`-approximate team-optimal solution for population size `n` if
`|J(γ) - J^*| ≤ ε`. -/
def MeanFieldModel.IsProblemSolution (M : MeanFieldModel X U W T) (n : ℕ)
    (γ : DecentralizedStrategy X U T) (ε : ℝ) : Prop :=
  |M.popDecentralizedCost n γ - M.popOptimalMFSCost n| ≤ ε

lemma MeanFieldModel.isProblemSolution_def (M : MeanFieldModel X U W T) (n : ℕ)
    (γ : DecentralizedStrategy X U T) (ε : ℝ) :
    M.IsProblemSolution n γ ε ↔ |M.popDecentralizedCost n γ - M.popOptimalMFSCost n| ≤ ε := Iff.rfl

@[simp, grind =]
lemma MeanFieldModel.isProblemSolution_iff (M : MeanFieldModel X U W T) (n : ℕ)
    (γ : DecentralizedStrategy X U T) (ε : ℝ) :
    M.IsProblemSolution n γ ε ↔ |M.popDecentralizedCost n γ - M.popOptimalMFSCost n| ≤ ε := Iff.rfl

/-- Realization-independent characterization of `IsProblemSolution` on any population realization
`hReal`. -/
theorem MeanFieldModel.IsPopulationRealization.isProblemSolution_iff
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise)
    (γ : DecentralizedStrategy X U T) (ε : ℝ) :
    M.IsProblemSolution n γ ε ↔
      |M.decentralizedCost P xInit noise γ - M.optimalMFSCost P xInit noise| ≤ ε := by
  rw [MeanFieldModel.isProblemSolution_iff, hReal.decentralizedCost_eq_popDecentralizedCost γ,
    hReal.optimalMFSCost_eq_popOptimalMFSCost]

end PopulationRealization

section AggregateOperators

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-! ### Aggregate Mean-Field Operators, Lipschitz Assumption, and Lemma 1 -/

/-- Deterministic mean-field transition operator
$\hat{f}_t(z, \gamma)(y) = \sum_{x \in \mathcal{X}} z(x) \mathbb{P}(y \mid x, \gamma(x), z)$
(`\eqref{eq:mean-field-f}`). -/
noncomputable def MeanFieldModel.hatF (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) (y : X) : ℝ :=
  ∑ x : X, z x * M.transProb t y x (γ x) z

lemma MeanFieldModel.hatF_def (M : MeanFieldModel X U W T) (t : Fin T) (z : X → ℝ) (γ : X → U) :
    M.hatF t z γ = fun y ↦ ∑ x : X, z x * M.transProb t y x (γ x) z := rfl

@[simp]
lemma MeanFieldModel.hatF_apply (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) (y : X) :
    M.hatF t z γ y = ∑ x : X, z x * M.transProb t y x (γ x) z := rfl

/-- Summing `M.hatF t z γ y` over `y : X` preserves the total mass `∑ x, z x`. -/
theorem MeanFieldModel.sum_hatF (M : MeanFieldModel X U W T) (t : Fin T) (z : X → ℝ) (γ : X → U) :
    ∑ y : X, M.hatF t z γ y = ∑ x : X, z x := by
  simp only [MeanFieldModel.hatF_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, M.sum_transProb, mul_one]

/-- `M.hatF t z γ` maps `ProbabilityTheory.discreteSimplex X` into itself. -/
theorem MeanFieldModel.hatF_mem_discreteSimplex (M : MeanFieldModel X U W T)
    (t : Fin T) {z : X → ℝ} (hz : z ∈ ProbabilityTheory.discreteSimplex X) (γ : X → U) :
    M.hatF t z γ ∈ ProbabilityTheory.discreteSimplex X := by
  rw [ProbabilityTheory.mem_discreteSimplex_iff] at hz ⊢
  exact ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hz.1 x) (M.transProb_nonneg t y x (γ x) z), by rw [M.sum_hatF, hz.2]⟩

/-- Aggregate mean-field per-step cost
$\hat{c}_t(z, \gamma) = \sum_{x \in \mathcal{X}} z(x) \ell_t(x, \gamma(x), z)$
(`\eqref{eq:mean-field-cost}`). -/
noncomputable def MeanFieldModel.hatC (M : MeanFieldModel X U W T)
    (t : Fin T) (z : X → ℝ) (γ : X → U) : ℝ :=
  ∑ x : X, z x * M.cost t x (γ x) z

lemma MeanFieldModel.hatC_def (M : MeanFieldModel X U W T) (t : Fin T) (z : X → ℝ) (γ : X → U) :
    M.hatC t z γ = ∑ x : X, z x * M.cost t x (γ x) z := rfl

/-- `M.hatC t z γ` is nonnegative whenever `z` is coordinatewise nonnegative (in particular on
`unitCube X`). -/
theorem MeanFieldModel.hatC_nonneg (M : MeanFieldModel X U W T)
    (t : Fin T) {z : X → ℝ} (hz : z ∈ unitCube X) (γ : X → U) : 0 ≤ M.hatC t z γ :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (mem_unitCube_iff.mp hz x).1 (M.cost_nonneg t x (γ x) z)

/-- Under homogeneous local control `us i = γ (xs i)` (`0 < n`), the average team cost equals
`M.hatC t (empiricalDist xs) γ`. -/
theorem MeanFieldModel.teamStepCost_eq_hatC (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (xs : Fin n → X) (γ : X → U) :
    M.teamStepCost t xs (fun i ↦ γ (xs i)) = M.hatC t (empiricalDist xs) γ :=
  (sum_empiricalDist_mul hn xs fun x ↦ M.cost t x (γ x) (empiricalDist xs)).symm

/-- Lipschitz continuity of transition probabilities and per-step costs in the mean-field argument
over `unitCube X`. -/
def MeanFieldModel.IsMeanFieldLipschitz (M : MeanFieldModel X U W T) : Prop :=
  ∃ K₁ K₂ : Fin T → ℝ,
    (∀ t, 0 < K₁ t) ∧ (∀ t, 0 < K₂ t) ∧
    (∀ t y x u, ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
      |M.transProb t y x u z₁ - M.transProb t y x u z₂| ≤ K₁ t * ‖z₁ - z₂‖) ∧
    (∀ t x u, ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
      |M.cost t x u z₁ - M.cost t x u z₂| ≤ K₂ t * ‖z₁ - z₂‖)

lemma MeanFieldModel.isMeanFieldLipschitz_def (M : MeanFieldModel X U W T) :
    M.IsMeanFieldLipschitz ↔
      ∃ K₁ K₂ : Fin T → ℝ,
        (∀ t, 0 < K₁ t) ∧ (∀ t, 0 < K₂ t) ∧
        (∀ t y x u, ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
          |M.transProb t y x u z₁ - M.transProb t y x u z₂| ≤ K₁ t * ‖z₁ - z₂‖) ∧
        (∀ t x u, ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
          |M.cost t x u z₁ - M.cost t x u z₂| ≤ K₂ t * ‖z₁ - z₂‖) := Iff.rfl

private lemma sum_mul_sub_le_of_unitCube {z₁ z₂ : X → ℝ} (hz₂ : z₂ ∈ unitCube X)
    {φ₁ φ₂ : X → ℝ} {B L : ℝ} (hB : ∀ x, 0 ≤ φ₁ x ∧ φ₁ x ≤ B)
    (hL : ∀ x, |φ₁ x - φ₂ x| ≤ L * ‖z₁ - z₂‖) :
    |∑ x : X, z₁ x * φ₁ x - ∑ x : X, z₂ x * φ₂ x| ≤
      ((Fintype.card X : ℝ) * (B + L) + 1) * ‖z₁ - z₂‖ := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ x : X, |z₁ x * φ₁ x - z₂ x * φ₂ x| ≤ (B + L) * ‖z₁ - z₂‖ := fun x ↦ by
    have hsplit : z₁ x * φ₁ x - z₂ x * φ₂ x =
        (z₁ x - z₂ x) * φ₁ x + z₂ x * (φ₁ x - φ₂ x) := by ring
    rw [hsplit]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have hx_norm : |z₁ x - z₂ x| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) x
    have hφ1 : |φ₁ x| ≤ B := by rw [abs_of_nonneg (hB x).1]; exact (hB x).2
    have hz2_le : |z₂ x| ≤ 1 := by
      rw [abs_of_nonneg (mem_unitCube_iff.mp hz₂ x).1]; exact (mem_unitCube_iff.mp hz₂ x).2
    have hp1 := mul_le_mul hx_norm hφ1 (abs_nonneg _) (norm_nonneg _)
    have hp2 := mul_le_mul hz2_le (hL x) (abs_nonneg _) zero_le_one
    linarith
  calc |∑ x : X, (z₁ x * φ₁ x - z₂ x * φ₂ x)|
    _ ≤ ∑ x : X, |z₁ x * φ₁ x - z₂ x * φ₂ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, (B + L) * ‖z₁ - z₂‖ := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (Fintype.card X : ℝ) * ((B + L) * ‖z₁ - z₂‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card X : ℝ) * (B + L) + 1) * ‖z₁ - z₂‖ := by
        have := norm_nonneg (z₁ - z₂); nlinarith

/-- Lipschitz continuity of the aggregate operators `hatF` and `hatC` on `unitCube X` uniformly in
the local policy `γ : X → U`. -/
theorem MeanFieldModel.exists_lipschitz_hatF_hatC (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    ∃ K₃ K₄ : Fin T → ℝ, (∀ t, 0 < K₃ t) ∧ (∀ t, 0 < K₄ t) ∧
      (∀ t (γ : X → U), ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
        ‖M.hatF t z₁ γ - M.hatF t z₂ γ‖ ≤ K₃ t * ‖z₁ - z₂‖) ∧
      (∀ t (γ : X → U), ∀ z₁ ∈ unitCube X, ∀ z₂ ∈ unitCube X,
        |M.hatC t z₁ γ - M.hatC t z₂ γ| ≤ K₄ t * ‖z₁ - z₂‖) := by
  rcases hLip with ⟨K₁, K₂, hK₁, hK₂, hLipP, hLipC⟩
  let C₀ : Fin T → ℝ := fun t ↦ ∑ x : X, ∑ u : U, M.cost t x u 0
  have hC₀_nonneg : ∀ t, 0 ≤ C₀ t := fun t ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun u _ ↦ M.cost_nonneg t x u 0
  have hcost_le : ∀ t x u, ∀ z ∈ unitCube X, M.cost t x u z ≤ C₀ t + K₂ t := fun t x u z hz ↦ by
    have h0le : M.cost t x u 0 ≤ C₀ t :=
      (Finset.single_le_sum (fun u' _ ↦ M.cost_nonneg t x u' 0) (Finset.mem_univ u)).trans
        (Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun u' _ ↦ M.cost_nonneg t x' u' 0)
          (Finset.mem_univ x))
    have hdiff := hLipC t x u z hz 0 zero_mem_unitCube; rw [sub_zero] at hdiff
    have hle1 := (le_abs_self _).trans
      (hdiff.trans (mul_le_of_le_one_right (hK₂ t).le (norm_le_one_of_mem_unitCube hz)))
    linarith
  refine ⟨fun t ↦ (Fintype.card X : ℝ) * (1 + K₁ t) + 1,
    fun t ↦ (Fintype.card X : ℝ) * (C₀ t + K₂ t + K₂ t) + 1,
    fun t ↦ by have := hK₁ t; positivity,
    fun t ↦ by have := hK₂ t; have := hC₀_nonneg t; positivity,
    fun t γ z₁ hz₁ z₂ hz₂ ↦ ?_, fun t γ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by have := hK₁ t; positivity)]; intro y
    rw [Pi.sub_apply, Real.norm_eq_abs, MeanFieldModel.hatF_apply, MeanFieldModel.hatF_apply]
    exact sum_mul_sub_le_of_unitCube hz₂
      (fun x ↦ ⟨M.transProb_nonneg t y x (γ x) z₁, M.transProb_le_one t y x (γ x) z₁⟩)
      (fun x ↦ hLipP t y x (γ x) z₁ hz₁ z₂ hz₂)
  · exact sum_mul_sub_le_of_unitCube hz₂
      (fun x ↦ ⟨M.cost_nonneg t x (γ x) z₁, hcost_le t x (γ x) z₁ hz₁⟩)
      (fun x ↦ hLipC t x (γ x) z₁ hz₁ z₂ hz₂)

/-- Chosen positive Lipschitz constant $K^3_t$ for `M.hatF t` under `M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.hatFLipConst (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : Fin T → ℝ := (M.exists_lipschitz_hatF_hatC hLip).choose

/-- Chosen positive Lipschitz constant $K^4_t$ for `M.hatC t` under `M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.hatCLipConst (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : Fin T → ℝ :=
  (M.exists_lipschitz_hatF_hatC hLip).choose_spec.choose

/-- `M.hatFLipConst hLip t` is strictly positive. -/
theorem MeanFieldModel.hatFLipConst_pos (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) : 0 < M.hatFLipConst hLip t :=
  (M.exists_lipschitz_hatF_hatC hLip).choose_spec.choose_spec.1 t

/-- `M.hatCLipConst hLip t` is strictly positive. -/
theorem MeanFieldModel.hatCLipConst_pos (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) : 0 < M.hatCLipConst hLip t :=
  (M.exists_lipschitz_hatF_hatC hLip).choose_spec.choose_spec.2.1 t

/-- Uniform Lipschitz bound on `M.hatF t` in supremum norm over `unitCube X`. -/
theorem MeanFieldModel.norm_hatF_sub_le (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) (γ : X → U)
    {z₁ z₂ : X → ℝ} (hz₁ : z₁ ∈ unitCube X) (hz₂ : z₂ ∈ unitCube X) :
    ‖M.hatF t z₁ γ - M.hatF t z₂ γ‖ ≤ M.hatFLipConst hLip t * ‖z₁ - z₂‖ :=
  (M.exists_lipschitz_hatF_hatC hLip).choose_spec.choose_spec.2.2.1 t γ z₁ hz₁ z₂ hz₂

/-- Uniform Lipschitz bound on `M.hatC t` over `unitCube X`. -/
theorem MeanFieldModel.abs_hatC_sub_le (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) (γ : X → U)
    {z₁ z₂ : X → ℝ} (hz₁ : z₁ ∈ unitCube X) (hz₂ : z₂ ∈ unitCube X) :
    |M.hatC t z₁ γ - M.hatC t z₂ γ| ≤ M.hatCLipConst hLip t * ‖z₁ - z₂‖ :=
  (M.exists_lipschitz_hatF_hatC hLip).choose_spec.choose_spec.2.2.2 t γ z₁ hz₁ z₂ hz₂

/-- When the noise space `W` is finite with measurable singletons, `z ↦ M.transProb t y x u z`
takes finitely many values; under `M.IsMeanFieldLipschitz`, convexity of `unitCube X` forces
`M.transProb t y x u` to be constant on `unitCube X`. -/
theorem MeanFieldModel.transProb_eq_of_fintype_of_isMeanFieldLipschitz
    [Finite W] [MeasurableSingletonClass W] (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) (y x : X) (u : U)
    {z₁ z₂ : X → ℝ} (hz₁ : z₁ ∈ unitCube X) (hz₂ : z₂ ∈ unitCube X) :
    M.transProb t y x u z₁ = M.transProb t y x u z₂ := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  by_contra hne
  rcases hLip with ⟨K₁, _, hK₁, _, hLipP, _⟩
  let V : Finset ℝ := (Finset.univ : Finset (Finset W)).image fun s ↦
    ∑ w ∈ s, (M.noiseLaw t : Measure W).real {w}
  have hmemV : ∀ z : X → ℝ, M.transProb t y x u z ∈ V := fun z ↦ by
    refine Finset.mem_image.mpr ⟨Finset.univ.filter fun w ↦ M.step t x u w z = y,
      Finset.mem_univ _, ?_⟩
    rw [M.transProb_eq_sum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [indicator_singleton_one_apply]; split_ifs <;> simp
  let D : Finset ℝ := ((V ×ˢ V).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2|
  have hD_nonempty : D.Nonempty := ⟨_, Finset.mem_image.mpr
    ⟨(M.transProb t y x u z₁, M.transProb t y x u z₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmemV z₁, hmemV z₂⟩, hne⟩, rfl⟩⟩
  let δ : ℝ := D.min' hD_nonempty
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff D hD_nonempty).mpr fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hab).2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K₁ t * ‖z₂ - z₁‖ / δ)
  let N : ℕ := max 1 N₀
  have hN_posR : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀))
  have hstep_lt : K₁ t * ‖z₂ - z₁‖ / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_posR]
    have hmul := (div_lt_iff₀ hδ_pos).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_right 1 N₀)))
    linarith
  let seg : ℕ → (X → ℝ) := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) • z₁ + ((k : ℝ) / (N : ℝ)) • z₂
  have hseg_mem : ∀ k ≤ N, seg k ∈ unitCube X := fun k hk ↦ mem_unitCube_iff.mpr fun x' ↦ by
    have h1 := mem_unitCube_iff.mp hz₁ x'; have h2 := mem_unitCube_iff.mp hz₂ x'
    have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_posR.le
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_posR).mpr (Nat.cast_le.mpr hk)
    simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
  have hconst : ∀ k ≤ N, M.transProb t y x u (seg k) = M.transProb t y x u (seg 0) := by
    intro k hk; induction k with
    | zero => rfl
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      rw [← ih hm_le]; by_contra hm_ne
      have hδ_le : δ ≤ |M.transProb t y x u (seg (m + 1)) - M.transProb t y x u (seg m)| :=
        Finset.min'_le D _ (Finset.mem_image.mpr ⟨(M.transProb t y x u (seg (m + 1)),
          M.transProb t y x u (seg m)), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hmemV _, hmemV _⟩, hm_ne⟩, rfl⟩)
      have hseg_diff : seg (m + 1) - seg m = ((N : ℝ)⁻¹) • (z₂ - z₁) := by
        ext x'
        simp only [seg, Nat.cast_add, Nat.cast_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      have hnorm_diff : ‖seg (m + 1) - seg m‖ = ‖z₂ - z₁‖ / (N : ℝ) := by
        rw [hseg_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_posR.le),
          inv_mul_eq_div]
      have hlip := hLipP t y x u (seg (m + 1)) (hseg_mem (m + 1) hk) (seg m) (hseg_mem m hm_le)
      rw [hnorm_diff, ← mul_div_assoc] at hlip
      linarith
  have heq := hconst N le_rfl
  simp only [seg, Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero,
    div_self hN_posR.ne', sub_self, zero_add] at heq
  exact hne heq.symm

end AggregateOperators

end Papers.arxiv_2012_01020
