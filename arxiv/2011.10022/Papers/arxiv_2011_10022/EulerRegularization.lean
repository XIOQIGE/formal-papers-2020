module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Starting Guess via Total Variation Regularized Euler Discretization

Forward Euler discretization with total variation (TV) regularization, smooth positive-negative
variable splitting, lower-summation-index discrepancy counterexample, and sharp repaired global
minimizer and infimum equivalence (`arXiv:2011.10022`, Section 5) under standard Lean axioms.

## Main declarations

* `abs_le_add_of_eq_sub`, `isLeast_splitSumSet`, `sInf_splitSumSet`, `isLeast_vecSplitSumSet`,
  `sInf_vecSplitSumSet`.
* `eulerGridTime`, `discreteTV`, `IsTVDifferenceSplit`, `eulerRollout`, `eulerTVObjective`,
  `smoothEulerTVObjective`, `literalSmoothEulerTVObjective`,
  `smoothEulerTVObjective_eq_literal_add`.
* `erratum_literalSmoothEulerTV_min_lt_eulerTV_min`, `tvPosPart`, `tvNegPart`,
  `eulerTVObjective_le_smoothEulerTVObjective`,
  `minimizer_eulerTVObjective_of_smoothEulerTVObjective`,
  `isLeast_smoothEulerTVObjective_iff`, `sInf_smoothEulerTVObjective_eq`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 5 (`\label{starting}`,
  `\label{D}`, `\label{SD}`, lines 1400–1467).

## Formalization notes

* In Section 5, Equation `(5.2)` (`\label{SD}`, lines 1437–1448), the objective writes
  `$\sum_{i=1}^m \sum_{j=1}^{N-2} (v_{ij} + w_{ij})$` while the split constraints range over
  `$0 \le l \le N - 2$` and `(5.1)` (`\label{D}`, line 1423) sums `$|u_{ij} - u_{i,j-1}|$` over
  `$1 \le j \le N - 1$` (i.e., `$0 \le l \le N - 2$`).
  `erratum_literalSmoothEulerTV_min_lt_eulerTV_min`
  exhibits a smooth planar system with compact control set `$[0, 1]$`, `$N = 2$`, `$m = 1$`,
  `$T = 2$`, `$h = 1$`, and `$\rho = 2 > 0$` where `(5.1)` has minimum `$0$` while literal `(5.2)`
  has minimum `$-1 < 0$`. Starting the objective sum at `$j = 0$` (`smoothEulerTVObjective`)
  restores exact equivalence (`isLeast_smoothEulerTVObjective_iff`,
  `sInf_smoothEulerTVObjective_eq`).
-/

public section

namespace Papers.arxiv_2011_10022

/-! ### 1. Scalar and Vector $\ell^1$ Positive-Negative Split -/

section L1PositiveNegativeSplit

/-- Any decomposition `u = v - w` into nonnegative reals `v, w` bounds `|u|` above by `v + w`. -/
theorem abs_le_add_of_eq_sub {u v w : ℝ} (h : u = v - w) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |u| ≤ v + w := by
  subst h; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every real number equals the difference of its positive and negative parts. -/
theorem sub_max_neg_eq (u : ℝ) : max u 0 - max (-u) 0 = u := by
  rcases le_total 0 u with hu | hu
  · simp [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
  · simp [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]

/-- The sum of the positive and negative parts of a real number equals its absolute value. -/
theorem add_max_neg_eq_abs (u : ℝ) : max u 0 + max (-u) 0 = |u| := by
  rcases le_total 0 u with hu | hu
  · simp [abs_of_nonneg hu, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
  · simp [abs_of_nonpos hu, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]

/-- Under `u = v - w`, equality `|u| = v + w` holds iff `v = max u 0` and `w = max (-u) 0`. -/
theorem abs_eq_add_iff_of_eq_sub {u v w : ℝ} (h : u = v - w) :
    |u| = v + w ↔ v = max u 0 ∧ w = max (-u) 0 := by
  have hsub := sub_max_neg_eq u
  have hadd := add_max_neg_eq_abs u
  refine ⟨fun habs ↦ ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact hadd.symm

/-- For every `u : ℝ`, the set of sums `v + w` over nonnegative splits `u = v - w` is nonempty. -/
theorem nonempty_splitSumSet (u : ℝ) :
    {r : ℝ | ∃ v w : ℝ, u = v - w ∧ 0 ≤ v ∧ 0 ≤ w ∧ r = v + w}.Nonempty :=
  ⟨|u|, max u 0, max (-u) 0, (sub_max_neg_eq u).symm, le_max_right u 0, le_max_right (-u) 0,
    (add_max_neg_eq_abs u).symm⟩

/-- For every `u : ℝ`, the set of sums `v + w` over nonnegative splits `u = v - w` is bounded
below. -/
theorem bddBelow_splitSumSet (u : ℝ) :
    BddBelow {r : ℝ | ∃ v w : ℝ, u = v - w ∧ 0 ≤ v ∧ 0 ≤ w ∧ r = v + w} := by
  refine ⟨|u|, ?_⟩
  rintro r ⟨v, w, huv, hv, hw, rfl⟩
  exact abs_le_add_of_eq_sub huv hv hw

/-- Variational characterization of `|u|` as the least element of `v + w` over nonnegative splits
`u = v - w`. -/
theorem isLeast_splitSumSet (u : ℝ) :
    IsLeast {r : ℝ | ∃ v w : ℝ, u = v - w ∧ 0 ≤ v ∧ 0 ≤ w ∧ r = v + w} |u| := by
  refine ⟨⟨max u 0, max (-u) 0, (sub_max_neg_eq u).symm, le_max_right u 0, le_max_right (-u) 0,
    (add_max_neg_eq_abs u).symm⟩, ?_⟩
  rintro r ⟨v, w, huv, hv, hw, rfl⟩
  exact abs_le_add_of_eq_sub huv hv hw

/-- Infimum identity `sInf {v + w | u = v - w, 0 ≤ v, 0 ≤ w} = |u|` for `u : ℝ`. -/
theorem sInf_splitSumSet (u : ℝ) :
    sInf {r : ℝ | ∃ v w : ℝ, u = v - w ∧ 0 ≤ v ∧ 0 ≤ w ∧ r = v + w} = |u| :=
  (isLeast_splitSumSet u).csInf_eq

private lemma sum_abs_le_sum_add_of_eq_sub {ι : Type*} [Fintype ι] {u v w : ι → ℝ}
    (h : ∀ i, u i = v i - w i ∧ 0 ≤ v i ∧ 0 ≤ w i) :
    (∑ i, |u i|) ≤ ∑ i, (v i + w i) :=
  Finset.sum_le_sum fun i _ ↦ abs_le_add_of_eq_sub (h i).1 (h i).2.1 (h i).2.2

/-- Under a coordinatewise nonnegative split `u i = v i - w i`, `∑ i, |u i| = ∑ i, (v i + w i)`
holds iff `v` and `w` equal the coordinatewise positive and negative parts of `u`. -/
theorem sum_abs_eq_sum_add_iff_of_eq_sub {ι : Type*} [Fintype ι] {u v w : ι → ℝ}
    (h : ∀ i, u i = v i - w i ∧ 0 ≤ v i ∧ 0 ≤ w i) :
    (∑ i, |u i|) = (∑ i, (v i + w i)) ↔
      ∀ i, v i = max (u i) 0 ∧ w i = max (-u i) 0 := by
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ ↦ abs_le_add_of_eq_sub (h i).1 (h i).2.1 (h i).2.2)]
  exact ⟨fun heq i ↦ (abs_eq_add_iff_of_eq_sub (h i).1).mp (heq i (Finset.mem_univ i)),
    fun hparts i _ ↦ (abs_eq_add_iff_of_eq_sub (h i).1).mpr (hparts i)⟩

/-- Variational characterization of the finite $\ell^1$ norm `∑ i, |u i|` as the least sum
`∑ i, (v i + w i)` over coordinatewise nonnegative splits `u = v - w`. -/
theorem isLeast_vecSplitSumSet {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    IsLeast {r : ℝ | ∃ v w : ι → ℝ,
      (∀ i, u i = v i - w i ∧ 0 ≤ v i ∧ 0 ≤ w i) ∧ r = ∑ i, (v i + w i)} (∑ i, |u i|) := by
  refine ⟨⟨fun i ↦ max (u i) 0, fun i ↦ max (-u i) 0,
    fun i ↦ ⟨(sub_max_neg_eq (u i)).symm, le_max_right _ 0, le_max_right _ 0⟩,
    (Finset.sum_congr rfl fun i _ ↦ add_max_neg_eq_abs (u i)).symm⟩, ?_⟩
  rintro r ⟨v, w, hsplit, rfl⟩
  exact sum_abs_le_sum_add_of_eq_sub hsplit

/-- Infimum identity for the finite $\ell^1$ norm over coordinatewise nonnegative splits. -/
theorem sInf_vecSplitSumSet {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    sInf {r : ℝ | ∃ v w : ι → ℝ,
      (∀ i, u i = v i - w i ∧ 0 ≤ v i ∧ 0 ≤ w i) ∧ r = ∑ i, (v i + w i)} = ∑ i, |u i| :=
  (isLeast_vecSplitSumSet u).csInf_eq

end L1PositiveNegativeSplit

/-! ### 2. Euler Rollout and Nonsmooth vs Smooth TV-Regularized Objectives -/
-- Corresponds to Equations (5.1) `\label{D}` and (5.2) `\label{SD}` in `paper.tex` lines 1419–1456.

section GridAndDiscreteTV

/-- Uniform Euler grid node `t_j = j * (T / N)` on `[0, T]` with `N` mesh subintervals. -/
noncomputable def eulerGridTime (T : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ := (j.1 : ℝ) * (T / N)

lemma eulerGridTime_def (T : ℝ) (N : ℕ) :
    eulerGridTime T N = fun j ↦ (j.1 : ℝ) * (T / N) := by rfl

@[simp, grind =]
lemma eulerGridTime_apply (T : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    eulerGridTime T N j = (j.1 : ℝ) * (T / N) := by rfl

/-- The initial Euler grid node `eulerGridTime T N 0` equals `0`. -/
theorem eulerGridTime_zero (T : ℝ) (N : ℕ) : eulerGridTime T N 0 = 0 := by simp

/-- For any positive mesh count `N ≠ 0`, the terminal Euler grid node equals the horizon `T`. -/
theorem eulerGridTime_last (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    eulerGridTime T N (Fin.last N) = T := by
  rw [eulerGridTime_apply, Fin.val_last, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)]

/-- Discrete anisotropic total variation of `u : Fin N → Fin m → ℝ`, summing
`|u_{j+1,i} - u_{j,i}|` over all steps `0 ≤ j < N - 1` and components `0 ≤ i < m`. -/
def discreteTV {N m : ℕ} (u : Fin N → Fin m → ℝ) : ℝ :=
  ∑ j : Fin (N - 1), ∑ i : Fin m, |u ⟨j.1 + 1, by omega⟩ i - u ⟨j.1, by omega⟩ i|

lemma discreteTV_def {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    discreteTV u =
      ∑ j : Fin (N - 1), ∑ i : Fin m, |u ⟨j.1 + 1, by omega⟩ i - u ⟨j.1, by omega⟩ i| := by rfl

@[simp, grind =]
lemma discreteTV_zero {m : ℕ} (u : Fin 0 → Fin m → ℝ) : discreteTV u = 0 := by
  simp [discreteTV_def]

@[simp, grind =]
lemma discreteTV_succ {n m : ℕ} (u : Fin (n + 1) → Fin m → ℝ) :
    discreteTV u = ∑ j : Fin n, ∑ i : Fin m, |u j.succ i - u j.castSucc i| := by rfl

/-- Component-outer sum representation of `discreteTV`. -/
theorem discreteTV_eq_sum_coord {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    discreteTV u =
      ∑ i : Fin m, ∑ j : Fin (N - 1), |u ⟨j.1 + 1, by omega⟩ i - u ⟨j.1, by omega⟩ i| := by
  rw [discreteTV_def, Finset.sum_comm]

/-- Discrete total variation is nonnegative for every control sequence. -/
theorem discreteTV_nonneg {N m : ℕ} (u : Fin N → Fin m → ℝ) : 0 ≤ discreteTV u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Discrete total variation vanishes iff the control sequence `u` is constant across time. -/
theorem discreteTV_eq_zero_iff {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    discreteTV u = 0 ↔ ∀ j₁ j₂ : Fin N, u j₁ = u j₂ := by
  rw [discreteTV_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro hstep
    have hadj : ∀ (k : ℕ) (hk : k + 1 < N), u ⟨k + 1, hk⟩ = u ⟨k, by omega⟩ := fun k hk ↦ by
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        (hstep ⟨k, by omega⟩ (Finset.mem_univ _))
      ext i; exact sub_eq_zero.mp (abs_eq_zero.mp (hk0 i (Finset.mem_univ i)))
    have hle : ∀ {a b : ℕ} (ha : a < N) (hb : b < N), a ≤ b → u ⟨a, ha⟩ = u ⟨b, hb⟩ := by
      intro a b ha hb hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => rfl
      | succ d ih => exact (ih (by omega) (Nat.le_add_right a d)).trans (hadj (a + d) hb).symm
    intro j₁ j₂
    rcases le_total j₁.1 j₂.1 with h12 | h21
    · exact hle j₁.2 j₂.2 h12
    · exact (hle j₂.2 j₁.2 h21).symm
  · intro hconst l _
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [congrFun (hconst ⟨l.1 + 1, by omega⟩ ⟨l.1, by omega⟩) i]

/-- Nonnegative difference-splitting feasibility predicate
`u_{l+1,i} - u_{l,i} = v_{l,i} - w_{l,i}` with `0 ≤ v_{l,i}` and `0 ≤ w_{l,i}` for all
`l : Fin (N - 1)` and `i : Fin m`. -/
def IsTVDifferenceSplit {N m : ℕ} (u : Fin N → Fin m → ℝ)
    (v w : Fin (N - 1) → Fin m → ℝ) : Prop :=
  ∀ (l : Fin (N - 1)) (i : Fin m),
    u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i = v l i - w l i ∧ 0 ≤ v l i ∧ 0 ≤ w l i

lemma isTVDifferenceSplit_def {N m : ℕ} (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ) :
    IsTVDifferenceSplit u v w =
      ∀ (l : Fin (N - 1)) (i : Fin m),
        u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i = v l i - w l i ∧
          0 ≤ v l i ∧ 0 ≤ w l i := by rfl

@[simp, grind =]
lemma isTVDifferenceSplit_iff {N m : ℕ} {u : Fin N → Fin m → ℝ} {v w : Fin (N - 1) → Fin m → ℝ} :
    IsTVDifferenceSplit u v w ↔
      ∀ (l : Fin (N - 1)) (i : Fin m),
        u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i = v l i - w l i ∧
          0 ≤ v l i ∧ 0 ≤ w l i := Iff.rfl

end GridAndDiscreteTV

section EulerRolloutObjectives

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward Euler state trajectory `x : Fin (N + 1) → E` generated from initial state `x₀` with
step size `h`, dynamics `f : E → U → E`, and discrete control sequence `u : Fin N → U`. -/
@[expose] def eulerRollout {U : Type*} {N : ℕ} (x₀ : E) (h : ℝ) (f : E → U → E) (u : Fin N → U) :
    Fin (N + 1) → E :=
  Fin.induction x₀ fun j xj ↦ xj + h • f xj (u j)

lemma eulerRollout_def {U : Type*} {N : ℕ} (x₀ : E) (h : ℝ) (f : E → U → E) (u : Fin N → U) :
    eulerRollout x₀ h f u = Fin.induction x₀ fun j xj ↦ xj + h • f xj (u j) := by rfl

@[simp, grind =]
lemma eulerRollout_zero {U : Type*} {N : ℕ} (x₀ : E) (h : ℝ) (f : E → U → E) (u : Fin N → U) :
    eulerRollout x₀ h f u 0 = x₀ := by rfl

@[simp, grind =]
lemma eulerRollout_succ {U : Type*} {N : ℕ} (x₀ : E) (h : ℝ) (f : E → U → E) (u : Fin N → U)
    (j : Fin N) :
    eulerRollout x₀ h f u j.succ =
      eulerRollout x₀ h f u j.castSucc + h • f (eulerRollout x₀ h f u j.castSucc) (u j) := by
  simp [eulerRollout_def]

/-- Nonsmooth TV-regularized forward Euler terminal-cost objective `C(x_N) + ρ * discreteTV u`. -/
def eulerTVObjective {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E)
    (ρ : ℝ) (u : Fin N → Fin m → ℝ) : ℝ :=
  C (eulerRollout x₀ h f u (Fin.last N)) + ρ * discreteTV u

lemma eulerTVObjective_def {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E)
    (ρ : ℝ) :
    eulerTVObjective C x₀ h f ρ =
      fun u ↦ C (eulerRollout x₀ h f u (Fin.last N)) + ρ * discreteTV u := by rfl

@[simp, grind =]
lemma eulerTVObjective_apply {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E)
    (ρ : ℝ) (u : Fin N → Fin m → ℝ) :
    eulerTVObjective C x₀ h f ρ u =
      C (eulerRollout x₀ h f u (Fin.last N)) + ρ * discreteTV u := by rfl

/-- Repaired smooth TV-regularized Euler objective summing `v l i + w l i` over all difference
indices `l : Fin (N - 1)` (`0 ≤ l ≤ N - 2`) and components `i : Fin m`. -/
def smoothEulerTVObjective {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E)
    (ρ : ℝ) (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ) : ℝ :=
  C (eulerRollout x₀ h f u (Fin.last N)) + ρ * ∑ l : Fin (N - 1), ∑ i : Fin m, (v l i + w l i)

lemma smoothEulerTVObjective_def {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → (Fin m → ℝ) → E) (ρ : ℝ) :
    smoothEulerTVObjective C x₀ h f ρ =
      fun u v w ↦ C (eulerRollout x₀ h f u (Fin.last N)) +
        ρ * ∑ l : Fin (N - 1), ∑ i : Fin m, (v l i + w l i) := by rfl

@[simp, grind =]
lemma smoothEulerTVObjective_apply {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → (Fin m → ℝ) → E) (ρ : ℝ) (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ) :
    smoothEulerTVObjective C x₀ h f ρ u v w =
      C (eulerRollout x₀ h f u (Fin.last N)) +
        ρ * ∑ l : Fin (N - 1), ∑ i : Fin m, (v l i + w l i) := by rfl

/-- Literal un-repaired smooth TV objective summing `v_{l+1,i} + w_{l+1,i}` only over
`l : Fin (N - 2)` (i.e., `1 ≤ j ≤ N - 2`), omitting the `j = 0` difference term. -/
def literalSmoothEulerTVObjective {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → (Fin m → ℝ) → E) (ρ : ℝ) (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ) : ℝ :=
  C (eulerRollout x₀ h f u (Fin.last N)) +
    ρ * ∑ l : Fin (N - 2), ∑ i : Fin m, (v ⟨l.1 + 1, by omega⟩ i + w ⟨l.1 + 1, by omega⟩ i)

lemma literalSmoothEulerTVObjective_def {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → (Fin m → ℝ) → E) (ρ : ℝ) :
    literalSmoothEulerTVObjective C x₀ h f ρ =
      fun u v w ↦ C (eulerRollout x₀ h f u (Fin.last N)) +
        ρ * ∑ l : Fin (N - 2),
          ∑ i : Fin m, (v ⟨l.1 + 1, by omega⟩ i + w ⟨l.1 + 1, by omega⟩ i) := by rfl

@[simp, grind =]
lemma literalSmoothEulerTVObjective_apply {N m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → (Fin m → ℝ) → E) (ρ : ℝ) (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ) :
    literalSmoothEulerTVObjective C x₀ h f ρ u v w =
      C (eulerRollout x₀ h f u (Fin.last N)) +
        ρ * ∑ l : Fin (N - 2),
          ∑ i : Fin m, (v ⟨l.1 + 1, by omega⟩ i + w ⟨l.1 + 1, by omega⟩ i) := by rfl

/-- For `N = n + 2` mesh intervals (`2 ≤ N`), `smoothEulerTVObjective` equals
`literalSmoothEulerTVObjective` plus the omitted `j = 0` penalty
`ρ * ∑ i, (v 0 i + w 0 i)`. -/
theorem smoothEulerTVObjective_eq_literal_add {n m : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → (Fin m → ℝ) → E) (ρ : ℝ) (u : Fin (n + 2) → Fin m → ℝ)
    (v w : Fin (n + 1) → Fin m → ℝ) :
    smoothEulerTVObjective C x₀ h f ρ u v w =
      literalSmoothEulerTVObjective C x₀ h f ρ u v w + ρ * ∑ i : Fin m, (v 0 i + w 0 i) := by
  rw [smoothEulerTVObjective_apply, literalSmoothEulerTVObjective_apply]
  change C (eulerRollout x₀ h f u (Fin.last (n + 2))) +
      ρ * ∑ l : Fin (n + 1), ∑ i : Fin m, (v l i + w l i) =
    C (eulerRollout x₀ h f u (Fin.last (n + 2))) +
      ρ * ∑ l : Fin n, ∑ i : Fin m, (v l.succ i + w l.succ i) + ρ * ∑ i : Fin m, (v 0 i + w 0 i)
  rw [Fin.sum_univ_succ]; ring

end EulerRolloutObjectives

/-! ### 3. Erratum Counterexample and Repaired Smooth-Nonsmooth Equivalence -/
-- Counterexample to literal `(5.2)` `\label{SD}` (`paper.tex` line 1437) and sharp repaired
-- equivalence (`paper.tex` lines 1433–1453).

section ErratumAndCanonicalSplit

/-- **Counterexample to the un-repaired lower summation limit**: on `E = ℝ × ℝ` with `N = 2`,
`m = 1`, `T = 2`, `h = 2 / 2 = 1`, `ρ = 2 > 0`, `x₀ = (0, 0)`, `f (x₁, x₂) u = (u 0, x₁)`,
closed bounded constraint sets `U_ad j = {u | u 0 ∈ Set.Icc 0 1}`, and linear terminal cost
`C (x₁, x₂) = 2 * x₂ - x₁`, `eulerTVObjective` has minimum value `0` (attained at
`u = 0`), whereas `literalSmoothEulerTVObjective` has strictly smaller minimum
value `-1` (attained at `u 0 = ![0], u 1 = ![1], v 0 = ![1], w 0 = ![0]`). -/
theorem erratum_literalSmoothEulerTV_min_lt_eulerTV_min :
    let x₀ : ℝ × ℝ := (0, 0)
    let h : ℝ := (2 : ℝ) / (2 : ℕ)
    let ρ : ℝ := 2
    let f : (ℝ × ℝ) → (Fin 1 → ℝ) → (ℝ × ℝ) := fun x u ↦ (u 0, x.1)
    let U_ad : Fin 2 → Set (Fin 1 → ℝ) := fun _ ↦ {u : Fin 1 → ℝ | u 0 ∈ Set.Icc 0 1}
    let C : (ℝ × ℝ) → ℝ := fun x ↦ 2 * x.2 - x.1
    (0 < ρ ∧ h = 1 ∧ ∀ j, IsClosed (U_ad j) ∧ Bornology.IsBounded (U_ad j)) ∧
      ((∀ u : Fin 2 → Fin 1 → ℝ, (∀ j, u j ∈ U_ad j) → 0 ≤ eulerTVObjective C x₀ h f ρ u) ∧
        (∀ j, (0 : Fin 2 → Fin 1 → ℝ) j ∈ U_ad j) ∧
        eulerTVObjective C x₀ h f ρ (0 : Fin 2 → Fin 1 → ℝ) = 0 ∧
        IsLeast {val : ℝ | ∃ u : Fin 2 → Fin 1 → ℝ,
          (∀ j, u j ∈ U_ad j) ∧ val = eulerTVObjective C x₀ h f ρ u} 0) ∧
      ((∃ (u : Fin 2 → Fin 1 → ℝ) (v w : Fin 1 → Fin 1 → ℝ),
          (∀ j, u j ∈ U_ad j) ∧ IsTVDifferenceSplit u v w ∧
            literalSmoothEulerTVObjective C x₀ h f ρ u v w = -1) ∧
        IsLeast {val : ℝ | ∃ (u : Fin 2 → Fin 1 → ℝ) (v w : Fin 1 → Fin 1 → ℝ),
          (∀ j, u j ∈ U_ad j) ∧ IsTVDifferenceSplit u v w ∧
            val = literalSmoothEulerTVObjective C x₀ h f ρ u v w} (-1)) := by
  intro x₀ h ρ f U_ad C
  have hh : h = 1 := by norm_num [h]
  have hroll : ∀ u : Fin 2 → Fin 1 → ℝ,
      C (eulerRollout x₀ h f u (Fin.last 2)) = u 0 0 - u 1 0 := fun u ↦ by
    have hx1 : eulerRollout x₀ h f u 1 = (u 0 0, 0) := by
      rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, eulerRollout_succ]
      change eulerRollout x₀ h f u 0 + h • f (eulerRollout x₀ h f u 0) (u 0) = _
      rw [eulerRollout_zero, hh]; simp [x₀, f]
    have hx2 : eulerRollout x₀ h f u (Fin.last 2) = (u 0 0 + u 1 0, u 0 0) := by
      rw [show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, eulerRollout_succ]
      change eulerRollout x₀ h f u 1 + h • f (eulerRollout x₀ h f u 1) (u 1) = _
      rw [hx1, hh]; simp [f]
    rw [hx2]; dsimp [C]; ring
  have htv : ∀ u : Fin 2 → Fin 1 → ℝ, discreteTV u = |u 1 0 - u 0 0| := fun u ↦ by
    rw [discreteTV_succ, Fin.sum_univ_one, Fin.sum_univ_one]; rfl
  have hnonneg : ∀ u : Fin 2 → Fin 1 → ℝ, 0 ≤ eulerTVObjective C x₀ h f ρ u := fun u ↦ by
    rw [eulerTVObjective_apply, hroll u, htv u]
    have h1 : u 1 0 - u 0 0 ≤ |u 1 0 - u 0 0| := le_abs_self _
    have h2 : 0 ≤ |u 1 0 - u 0 0| := abs_nonneg _
    dsimp [ρ]; linarith
  let u₀ : Fin 2 → Fin 1 → ℝ := 0
  have hadm0 : ∀ j, u₀ j ∈ U_ad j := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hval0 : eulerTVObjective C x₀ h f ρ u₀ = 0 := by
    rw [eulerTVObjective_apply, hroll u₀, htv u₀]; simp [u₀]
  let u_ce : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]
  let v_ce : Fin 1 → Fin 1 → ℝ := ![![1]]
  let w_ce : Fin 1 → Fin 1 → ℝ := ![![0]]
  have hadm_ce : ∀ j, u_ce j ∈ U_ad j := fun j ↦ by fin_cases j <;> simp [U_ad, u_ce]
  have hsplit_ce : IsTVDifferenceSplit u_ce v_ce w_ce := fun l i ↦ by
    fin_cases l; fin_cases i; simp [u_ce, v_ce, w_ce]
  have hlit_eq : ∀ (u : Fin 2 → Fin 1 → ℝ) (v w : Fin 1 → Fin 1 → ℝ),
      literalSmoothEulerTVObjective C x₀ h f ρ u v w = u 0 0 - u 1 0 := fun u v w ↦ by
    rw [literalSmoothEulerTVObjective_apply, hroll u]; simp
  have hlit_ce : literalSmoothEulerTVObjective C x₀ h f ρ u_ce v_ce w_ce = -1 := by
    rw [hlit_eq]; simp [u_ce]
  refine ⟨⟨by norm_num [ρ], hh, fun _ ↦ ?_⟩,
    ⟨fun u _ ↦ hnonneg u, hadm0, hval0, ⟨⟨u₀, hadm0, hval0.symm⟩, ?_⟩⟩,
    ⟨⟨u_ce, v_ce, w_ce, hadm_ce, hsplit_ce, hlit_ce⟩,
      ⟨⟨u_ce, v_ce, w_ce, hadm_ce, hsplit_ce, hlit_ce.symm⟩, ?_⟩⟩⟩
  · refine ⟨isClosed_Icc.preimage (continuous_apply 0), ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Subsingleton.elim i 0, Real.norm_of_nonneg hu.1]; exact hu.2
  · rintro val ⟨u, _, rfl⟩; exact hnonneg u
  · rintro val ⟨u, v, w, hu, _, rfl⟩
    rw [hlit_eq]; linarith [(hu 0).1, (hu 1).2]

/-- Canonical positive-part split `v_{l,i} = max (u_{l+1,i} - u_{l,i}) 0` of control increments. -/
def tvPosPart {N m : ℕ} (u : Fin N → Fin m → ℝ) (l : Fin (N - 1)) (i : Fin m) : ℝ :=
  max (u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i) 0

lemma tvPosPart_def {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    tvPosPart u = fun l i ↦ max (u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i) 0 := by rfl

@[simp, grind =]
lemma tvPosPart_apply {N m : ℕ} (u : Fin N → Fin m → ℝ) (l : Fin (N - 1)) (i : Fin m) :
    tvPosPart u l i = max (u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i) 0 := by rfl

/-- Canonical negative-part split `w_{l,i} = max (-(u_{l+1,i} - u_{l,i})) 0` of control increments.
-/
def tvNegPart {N m : ℕ} (u : Fin N → Fin m → ℝ) (l : Fin (N - 1)) (i : Fin m) : ℝ :=
  max (-(u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i)) 0

lemma tvNegPart_def {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    tvNegPart u = fun l i ↦ max (-(u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i)) 0 := by rfl

@[simp, grind =]
lemma tvNegPart_apply {N m : ℕ} (u : Fin N → Fin m → ℝ) (l : Fin (N - 1)) (i : Fin m) :
    tvNegPart u l i = max (-(u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i)) 0 := by rfl

/-- `(tvPosPart u, tvNegPart u)` satisfies `IsTVDifferenceSplit` for every `u`. -/
theorem isTVDifferenceSplit_tvPosPart_tvNegPart {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    IsTVDifferenceSplit u (tvPosPart u) (tvNegPart u) := fun l i ↦
  ⟨(sub_max_neg_eq (u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i)).symm,
    le_max_right _ 0, le_max_right _ 0⟩

/-- Summing `tvPosPart u l i + tvNegPart u l i` recovers `discreteTV u` exactly. -/
theorem sum_tvPosPart_add_tvNegPart {N m : ℕ} (u : Fin N → Fin m → ℝ) :
    (∑ l : Fin (N - 1), ∑ i : Fin m, (tvPosPart u l i + tvNegPart u l i)) = discreteTV u := by
  rw [discreteTV_def]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ add_max_neg_eq_abs _

/-- Any feasible difference split `(v, w)` bounds `discreteTV u` above by
`∑ l, ∑ i, (v l i + w l i)`. -/
theorem discreteTV_le_sum_of_isTVDifferenceSplit {N m : ℕ} {u : Fin N → Fin m → ℝ}
    {v w : Fin (N - 1) → Fin m → ℝ} (hsplit : IsTVDifferenceSplit u v w) :
    discreteTV u ≤ ∑ l : Fin (N - 1), ∑ i : Fin m, (v l i + w l i) := by
  rw [discreteTV_def]
  exact Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦
    abs_le_add_of_eq_sub (hsplit l i).1 (hsplit l i).2.1 (hsplit l i).2.2

/-- Nontrivial positive and negative witnesses for `IsTVDifferenceSplit` on
`Fin 3 → Fin 2 → ℝ` (`N = 3, m = 2`). -/
theorem witness_isTVDifferenceSplit :
    (∃ (u : Fin 3 → Fin 2 → ℝ) (v w : Fin 2 → Fin 2 → ℝ),
      u 0 ≠ u 1 ∧ IsTVDifferenceSplit u v w ∧ discreteTV u = 3) ∧
      (∃ (u : Fin 3 → Fin 2 → ℝ) (v w : Fin 2 → Fin 2 → ℝ), ¬ IsTVDifferenceSplit u v w) := by
  let u : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![2, 0], ![2, 0]]
  refine ⟨⟨u, tvPosPart u, tvNegPart u, ?_, isTVDifferenceSplit_tvPosPart_tvNegPart u, ?_⟩,
    ⟨u, 0, 0, ?_⟩⟩
  · intro h01; have hc := congrFun h01 0; norm_num [u] at hc
  · rw [discreteTV_succ, Fin.sum_univ_two]; simp [Fin.sum_univ_two, u]; norm_num
  · intro hbad; have h00 := (hbad 0 0).1; norm_num [u] at h00

end ErratumAndCanonicalSplit

section RepairedEquivalence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N m : ℕ}

/-- Evaluating `smoothEulerTVObjective` at `(tvPosPart u, tvNegPart u)` recovers
`eulerTVObjective` identically. -/
theorem smoothEulerTVObjective_tvPosPart_tvNegPart
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) (ρ : ℝ) (u : Fin N → Fin m → ℝ) :
    smoothEulerTVObjective C x₀ h f ρ u (tvPosPart u) (tvNegPart u) =
      eulerTVObjective C x₀ h f ρ u := by
  rw [smoothEulerTVObjective_apply, eulerTVObjective_apply, sum_tvPosPart_add_tvNegPart]

/-- For `0 ≤ ρ`, every feasible difference split `(v, w)` satisfies
`eulerTVObjective C x₀ h f ρ u ≤ smoothEulerTVObjective C x₀ h f ρ u v w`. -/
theorem eulerTVObjective_le_smoothEulerTVObjective
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {u : Fin N → Fin m → ℝ} {v w : Fin (N - 1) → Fin m → ℝ}
    (hsplit : IsTVDifferenceSplit u v w) :
    eulerTVObjective C x₀ h f ρ u ≤ smoothEulerTVObjective C x₀ h f ρ u v w := by
  rw [eulerTVObjective_apply, smoothEulerTVObjective_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (discreteTV_le_sum_of_isTVDifferenceSplit hsplit) hρ) _

/-- For `0 < ρ` and any feasible split `(v, w)` of `u`, `smoothEulerTVObjective` equals
`eulerTVObjective` iff `v = tvPosPart u` and `w = tvNegPart u`. -/
theorem smoothEulerTVObjective_eq_eulerTVObjective_iff
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 < ρ)
    {u : Fin N → Fin m → ℝ} {v w : Fin (N - 1) → Fin m → ℝ}
    (hsplit : IsTVDifferenceSplit u v w) :
    smoothEulerTVObjective C x₀ h f ρ u v w = eulerTVObjective C x₀ h f ρ u ↔
      v = tvPosPart u ∧ w = tvNegPart u := by
  constructor
  · intro heq
    rw [smoothEulerTVObjective_apply, eulerTVObjective_apply, add_right_inj,
      mul_eq_mul_left_iff] at heq
    have hsum : (∑ l : Fin (N - 1), ∑ i : Fin m, |u ⟨l.1 + 1, by omega⟩ i - u ⟨l.1, by omega⟩ i|) =
        ∑ l : Fin (N - 1), ∑ i : Fin m, (v l i + w l i) :=
      (heq.resolve_right (ne_of_gt hρ)).symm
    have houter := (Finset.sum_eq_sum_iff_of_le fun l _ ↦ Finset.sum_le_sum fun i _ ↦
      abs_le_add_of_eq_sub (hsplit l i).1 (hsplit l i).2.1 (hsplit l i).2.2).mp hsum
    have hcoord : ∀ l i, v l i = tvPosPart u l i ∧ w l i = tvNegPart u l i := fun l i ↦ by
      have hinner := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
        abs_le_add_of_eq_sub (hsplit l k).1 (hsplit l k).2.1 (hsplit l k).2.2).mp
          (houter l (Finset.mem_univ l)) i (Finset.mem_univ i)
      exact (abs_eq_add_iff_of_eq_sub (hsplit l i).1).mp hinner
    exact ⟨funext fun l ↦ funext fun i ↦ (hcoord l i).1,
      funext fun l ↦ funext fun i ↦ (hcoord l i).2⟩
  · rintro ⟨rfl, rfl⟩; exact smoothEulerTVObjective_tvPosPart_tvNegPart C x₀ h f ρ u

/-- If `(u, v, w)` globally minimizes `smoothEulerTVObjective` over `U_ad` for
`0 ≤ ρ`, then `u` globally minimizes `eulerTVObjective` with equal value. -/
theorem minimizer_eulerTVObjective_of_smoothEulerTVObjective
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U_ad : Fin N → Set (Fin m → ℝ)) {u : Fin N → Fin m → ℝ} {v w : Fin (N - 1) → Fin m → ℝ}
    (hadm : ∀ j, u j ∈ U_ad j) (hsplit : IsTVDifferenceSplit u v w)
    (hmin : ∀ (u' : Fin N → Fin m → ℝ) (v' w' : Fin (N - 1) → Fin m → ℝ),
      (∀ j, u' j ∈ U_ad j) → IsTVDifferenceSplit u' v' w' →
        smoothEulerTVObjective C x₀ h f ρ u v w ≤ smoothEulerTVObjective C x₀ h f ρ u' v' w') :
    smoothEulerTVObjective C x₀ h f ρ u v w = eulerTVObjective C x₀ h f ρ u ∧
      ∀ u' : Fin N → Fin m → ℝ, (∀ j, u' j ∈ U_ad j) →
        eulerTVObjective C x₀ h f ρ u ≤ eulerTVObjective C x₀ h f ρ u' := by
  have hval : smoothEulerTVObjective C x₀ h f ρ u v w = eulerTVObjective C x₀ h f ρ u :=
    le_antisymm
      (by simpa only [smoothEulerTVObjective_tvPosPart_tvNegPart] using
        hmin u (tvPosPart u) (tvNegPart u) hadm (isTVDifferenceSplit_tvPosPart_tvNegPart u))
      (eulerTVObjective_le_smoothEulerTVObjective C x₀ h f hρ hsplit)
  refine ⟨hval, fun u' hu' ↦ ?_⟩
  rw [← hval, ← smoothEulerTVObjective_tvPosPart_tvNegPart C x₀ h f ρ u']
  exact hmin u' (tvPosPart u') (tvNegPart u') hu' (isTVDifferenceSplit_tvPosPart_tvNegPart u')

/-- For `0 ≤ ρ`, `u` globally minimizes `eulerTVObjective` over `U_ad` iff
`(u, tvPosPart u, tvNegPart u)` globally minimizes `smoothEulerTVObjective`. -/
theorem minimizer_smoothEulerTVObjective_tvPosPart_iff
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U_ad : Fin N → Set (Fin m → ℝ)) (u : Fin N → Fin m → ℝ) :
    ((∀ j, u j ∈ U_ad j) ∧
        ∀ (u' : Fin N → Fin m → ℝ) (v' w' : Fin (N - 1) → Fin m → ℝ),
          (∀ j, u' j ∈ U_ad j) → IsTVDifferenceSplit u' v' w' →
            smoothEulerTVObjective C x₀ h f ρ u (tvPosPart u) (tvNegPart u) ≤
              smoothEulerTVObjective C x₀ h f ρ u' v' w') ↔
      ((∀ j, u j ∈ U_ad j) ∧
        ∀ u' : Fin N → Fin m → ℝ, (∀ j, u' j ∈ U_ad j) →
          eulerTVObjective C x₀ h f ρ u ≤ eulerTVObjective C x₀ h f ρ u') := by
  refine ⟨fun ⟨hadm, hmin⟩ ↦ ⟨hadm, (minimizer_eulerTVObjective_of_smoothEulerTVObjective
    C x₀ h f hρ U_ad hadm (isTVDifferenceSplit_tvPosPart_tvNegPart u) hmin).2⟩, ?_⟩
  rintro ⟨hadm, hmin⟩
  refine ⟨hadm, fun u' v' w' hu' hsplit' ↦ ?_⟩
  rw [smoothEulerTVObjective_tvPosPart_tvNegPart]
  exact (hmin u' hu').trans (eulerTVObjective_le_smoothEulerTVObjective C x₀ h f hρ hsplit')

/-- Equivalence of `IsLeast` optimal values between `smoothEulerTVObjective` and
`eulerTVObjective` over any control constraint family `U_ad` when `0 ≤ ρ`. -/
theorem isLeast_smoothEulerTVObjective_iff
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U_ad : Fin N → Set (Fin m → ℝ)) (μ : ℝ) :
    IsLeast {val : ℝ | ∃ (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ),
        (∀ j, u j ∈ U_ad j) ∧ IsTVDifferenceSplit u v w ∧
          val = smoothEulerTVObjective C x₀ h f ρ u v w} μ ↔
      IsLeast {val : ℝ | ∃ u : Fin N → Fin m → ℝ,
        (∀ j, u j ∈ U_ad j) ∧ val = eulerTVObjective C x₀ h f ρ u} μ := by
  constructor
  · rintro ⟨⟨u, v, w, hadm, hsplit, rfl⟩, hlb⟩
    obtain ⟨hval, hmin_u⟩ := minimizer_eulerTVObjective_of_smoothEulerTVObjective
      C x₀ h f hρ U_ad hadm hsplit (fun u' v' w' hu' hs' ↦ hlb ⟨u', v', w', hu', hs', rfl⟩)
    rw [hval]; refine ⟨⟨u, hadm, rfl⟩, ?_⟩; rintro val ⟨u', hu', rfl⟩; exact hmin_u u' hu'
  · rintro ⟨⟨u, hadm, rfl⟩, hlb⟩
    refine ⟨⟨u, tvPosPart u, tvNegPart u, hadm, isTVDifferenceSplit_tvPosPart_tvNegPart u,
      (smoothEulerTVObjective_tvPosPart_tvNegPart C x₀ h f ρ u).symm⟩, ?_⟩
    rintro val ⟨u', v', w', hu', hsplit', rfl⟩
    exact (hlb ⟨u', hu', rfl⟩).trans
      (eulerTVObjective_le_smoothEulerTVObjective C x₀ h f hρ hsplit')

/-- Equivalence of `BddBelow` between the feasible objective sets of
`smoothEulerTVObjective` and `eulerTVObjective` when `0 ≤ ρ`. -/
theorem bddBelow_smoothEulerTVObjective_iff
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U_ad : Fin N → Set (Fin m → ℝ)) :
    BddBelow {val : ℝ | ∃ (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ),
        (∀ j, u j ∈ U_ad j) ∧ IsTVDifferenceSplit u v w ∧
          val = smoothEulerTVObjective C x₀ h f ρ u v w} ↔
      BddBelow {val : ℝ | ∃ u : Fin N → Fin m → ℝ,
        (∀ j, u j ∈ U_ad j) ∧ val = eulerTVObjective C x₀ h f ρ u} := by
  constructor
  · rintro ⟨b, hb⟩; refine ⟨b, ?_⟩; rintro val ⟨u, hu, rfl⟩
    exact hb ⟨u, tvPosPart u, tvNegPart u, hu, isTVDifferenceSplit_tvPosPart_tvNegPart u,
      (smoothEulerTVObjective_tvPosPart_tvNegPart C x₀ h f ρ u).symm⟩
  · rintro ⟨b, hb⟩; refine ⟨b, ?_⟩; rintro val ⟨u, v, w, hu, hsplit, rfl⟩
    exact (hb ⟨u, hu, rfl⟩).trans
      (eulerTVObjective_le_smoothEulerTVObjective C x₀ h f hρ hsplit)

/-- Equality of `sInf` optimal values between `smoothEulerTVObjective` and
`eulerTVObjective` over any nonempty bounded-below constraint family `U_ad` when
`0 ≤ ρ`. -/
theorem sInf_smoothEulerTVObjective_eq
    (C : E → ℝ) (x₀ : E) (h : ℝ) (f : E → (Fin m → ℝ) → E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U_ad : Fin N → Set (Fin m → ℝ))
    (hadm : ∃ u : Fin N → Fin m → ℝ, ∀ j, u j ∈ U_ad j)
    (hbdd : BddBelow {val : ℝ | ∃ u : Fin N → Fin m → ℝ,
      (∀ j, u j ∈ U_ad j) ∧ val = eulerTVObjective C x₀ h f ρ u}) :
    sInf {val : ℝ | ∃ (u : Fin N → Fin m → ℝ) (v w : Fin (N - 1) → Fin m → ℝ),
        (∀ j, u j ∈ U_ad j) ∧ IsTVDifferenceSplit u v w ∧
          val = smoothEulerTVObjective C x₀ h f ρ u v w} =
      sInf {val : ℝ | ∃ u : Fin N → Fin m → ℝ,
        (∀ j, u j ∈ U_ad j) ∧ val = eulerTVObjective C x₀ h f ρ u} := by
  obtain ⟨u₀, hu₀⟩ := hadm
  have hbdd_sm := (bddBelow_smoothEulerTVObjective_iff C x₀ h f hρ U_ad).mpr hbdd
  apply le_antisymm
  · refine le_csInf ⟨eulerTVObjective C x₀ h f ρ u₀, u₀, hu₀, rfl⟩ ?_
    rintro val ⟨u, hu, rfl⟩
    exact csInf_le hbdd_sm ⟨u, tvPosPart u, tvNegPart u, hu,
      isTVDifferenceSplit_tvPosPart_tvNegPart u,
      (smoothEulerTVObjective_tvPosPart_tvNegPart C x₀ h f ρ u).symm⟩
  · refine le_csInf ⟨smoothEulerTVObjective C x₀ h f ρ u₀ (tvPosPart u₀) (tvNegPart u₀),
      u₀, tvPosPart u₀, tvNegPart u₀, hu₀, isTVDifferenceSplit_tvPosPart_tvNegPart u₀, rfl⟩ ?_
    rintro val ⟨u, v, w, hu, hsplit, rfl⟩
    exact (csInf_le hbdd ⟨u, hu, rfl⟩).trans
      (eulerTVObjective_le_smoothEulerTVObjective C x₀ h f hρ hsplit)

end RepairedEquivalence

end Papers.arxiv_2011_10022
