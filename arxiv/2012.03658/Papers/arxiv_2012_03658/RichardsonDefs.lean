module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Richardson Extrapolation Vectors, Model Groups, and Pathwise Expansion

This module defines the Richardson extrapolation (RE) down-shift matrix, coefficient vectors,
model groups, and pathwise $L^2$ asymptotic expansion assumption used in the asymptotic analysis
of multilevel best linear unbiased estimators under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_03658.downShiftMatrix`: the $L \times L$ down-shift matrix $D$.
- `Papers.arxiv_2012_03658.reVector`: the Richardson extrapolation coefficient vectors
  $v^{k, q}$.
- `Papers.arxiv_2012_03658.reVector_two_eq_single`,
  `Papers.arxiv_2012_03658.reModelGroup_two_eq`: exact coincidence of $\mathrm{RE}, 2$ with
  multilevel Monte Carlo (MLMC).
- `Papers.arxiv_2012_03658.reModelGroup`: the coupled model groups $S^k$.
- `Papers.arxiv_2012_03658.HasPathwiseExpansion`: the pathwise $L^2$ asymptotic expansion and
  geometric model-cost assumption.
- `Papers.arxiv_2012_03658.HasPathwiseExpansion.of_le`: truncation of a pathwise $L^2$
  asymptotic expansion of order $q$ to any lower order $1 \le s \le q$.

## Source correspondence

- Down-shift matrix $D$ and RE vectors `reVector`: `\label{equation_re_vectors}`.
- RE model groups `reModelGroup`: `\label{equation_re_model_groups}`.
- Pathwise $L^2$ asymptotic expansion `HasPathwiseExpansion`: `\label{assumption_re_expansion}`,
  `\label{equation_re_geometric_cost}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03658

open scoped BigOperators
open MeasureTheory Matrix

/-! ### Down-shift matrix and Richardson extrapolation vectors -/

/-- The $L \times L$ down-shift matrix $D$ with ones on the first subdiagonal and zeros
elsewhere. -/
def downShiftMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

lemma downShiftMatrix_def (L : ℕ) :
    downShiftMatrix L = Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0 := by
  rfl

@[simp, grind =]
lemma downShiftMatrix_apply (L : ℕ) (i j : Fin L) :
    downShiftMatrix L i j = if i.val = j.val + 1 then 1 else 0 := by
  rfl

/-- Multiplying a vector by the down-shift matrix shifts every entry down by one index,
inserting `0` in the first entry. -/
lemma downShiftMatrix_mulVec_apply {L : ℕ} (v : Fin L → ℝ) (i : Fin L) :
    (downShiftMatrix L *ᵥ v) i = if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with h
  · let j₀ : Fin L := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, downShiftMatrix_apply, Nat.sub_add_cancel h]
    · intro j _ hj
      have hne : i.val ≠ j.val + 1 := by
        intro heq
        apply hj
        apply Fin.ext
        change j.val = i.val - 1
        omega
      simp [downShiftMatrix_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · apply Finset.sum_eq_zero
    intro j _
    have hne : i.val ≠ j.val + 1 := by omega
    simp [downShiftMatrix_apply, hne]

@[simp]
lemma downShiftMatrix_mulVec_zero {L : ℕ} (v : Fin L → ℝ) (i : Fin L) (hi : i.val = 0) :
    (downShiftMatrix L *ᵥ v) i = 0 := by
  rw [downShiftMatrix_mulVec_apply]
  simp [hi]

lemma downShiftMatrix_mulVec_succ {L : ℕ} (v : Fin L → ℝ) (i : Fin L) (hi : 0 < i.val) :
    (downShiftMatrix L *ᵥ v) i = v ⟨i.val - 1, by omega⟩ := by
  rw [downShiftMatrix_mulVec_apply, dite_eq_left hi]

/-- The Richardson extrapolation coefficient vector $v^{k, q} \in \mathbb{R}^L$ associated
with extrapolation rates $\gamma$, level index $k$, and order $q$. -/
noncomputable def reVector (L : ℕ) (γ : ℕ → ℝ) : ℕ → ℕ → (Fin L → ℝ)
  | 0, _ => 0
  | 1, _ => fun i ↦ if i.val = 0 then 1 else 0
  | k + 1, q =>
    if k + 1 < q then
      ((2 : ℝ) ^ γ (k + 1) - 1)⁻¹ •
        (((2 : ℝ) ^ γ (k + 1)) • (downShiftMatrix L *ᵥ reVector L γ k q) - reVector L γ k q)
    else
      downShiftMatrix L *ᵥ reVector L γ k q

@[simp, grind =]
lemma reVector_zero (L : ℕ) (γ : ℕ → ℝ) (q : ℕ) : reVector L γ 0 q = 0 := by
  rfl

@[simp, grind =]
lemma reVector_one (L : ℕ) (γ : ℕ → ℝ) (q : ℕ) :
    reVector L γ 1 q = fun i ↦ if i.val = 0 then 1 else 0 := by
  rfl

lemma reVector_succ_of_lt {L k q : ℕ} {γ : ℕ → ℝ} (hk : 1 ≤ k) (hkq : k + 1 < q) :
    reVector L γ (k + 1) q =
      ((2 : ℝ) ^ γ (k + 1) - 1)⁻¹ •
        (((2 : ℝ) ^ γ (k + 1)) • (downShiftMatrix L *ᵥ reVector L γ k q) -
          reVector L γ k q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [reVector, hkq]

lemma reVector_succ_of_ge {L k q : ℕ} {γ : ℕ → ℝ} (hk : 1 ≤ k) (hkq : q ≤ k + 1) :
    reVector L γ (k + 1) q = downShiftMatrix L *ᵥ reVector L γ k q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnot : ¬ (m + 1 + 1 < q) := by omega
  simp [reVector, hnot]

/-- Applying the down-shift matrix to $v^{j, s}$ advances the level index whenever
$j \ge \max(s - 1, 1)$. -/
lemma downShiftMatrix_mulVec_reVector_eq {L j s : ℕ} {γ : ℕ → ℝ} (hj : max (s - 1) 1 ≤ j) :
    downShiftMatrix L *ᵥ reVector L γ j s = reVector L γ (j + 1) s := by
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  have hjs : s ≤ j + 1 := by
    have : s - 1 ≤ j := le_trans (le_max_left _ _) hj
    omega
  exact (reVector_succ_of_ge hj1 hjs).symm

/-- For $1 < j \le q$, the strict monotonicity of $\gamma$ on $[1, q]$ with $\gamma(1) = 0$
ensures $1 < 2^{\gamma(j)}$. -/
lemma one_lt_two_rpow_gamma {γ : ℕ → ℝ} {q j : ℕ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 q)) (hj1 : 1 < j) (hjq : j ≤ q) :
    (1 : ℝ) < (2 : ℝ) ^ γ j := by
  have hpos : 0 < γ j := by
    rw [← hγ1]
    exact hγ ⟨le_rfl, by omega⟩ ⟨by omega, hjq⟩ hj1
  exact Real.one_lt_rpow (by norm_num) hpos

/-- All entries of $v^{k, q}$ strictly below the $k$-th row vanish. -/
lemma reVector_eq_zero_of_ge {L k q : ℕ} {γ : ℕ → ℝ} (i : Fin L) (hik : k ≤ i.val) :
    reVector L γ k q i = 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hi0 : i.val ≠ 0 := by omega
      simp [hi0]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hi_pos : 0 < i.val := by omega
      have hshift : (downShiftMatrix L *ᵥ reVector L γ k q) i = 0 := by
        rw [downShiftMatrix_mulVec_succ _ _ hi_pos]
        exact ih ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      have hcur : reVector L γ k q i = 0 := ih i (by omega)
      by_cases hkq : k + 1 < q
      · rw [reVector_succ_of_lt hk1 hkq]
        simp [hshift, hcur]
      · rw [reVector_succ_of_ge hk1 (by omega)]
        exact hshift

/-- For $q \ge 2$, the entries of $v^{k, q}$ above index $k - q + 2$ (1-based) vanish. -/
lemma reVector_eq_zero_of_lt {L k q : ℕ} {γ : ℕ → ℝ}
    (hq : 2 ≤ q) (i : Fin L) (hi : i.val + q ≤ k) :
    reVector L γ k q i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkq : q ≤ k + 1 := by omega
      rw [reVector_succ_of_ge hk1 hkq, downShiftMatrix_mulVec_apply]
      split_ifs with hi_pos
      · exact ih ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      · rfl

/-- The diagonal (leading) entry of $v^{k, q}$ at index $k - 1$ is strictly positive. -/
lemma reVector_diag_pos {L k q : ℕ} {γ : ℕ → ℝ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 q))
    (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    0 < reVector L γ k q ⟨k - 1, by omega⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have ih' := ih hk1' (by omega)
      have hshift :
          (downShiftMatrix L *ᵥ reVector L γ k q) ⟨k, by omega⟩ =
            reVector L γ k q ⟨k - 1, by omega⟩ := by
        rw [downShiftMatrix_mulVec_succ _ _ (by dsimp; omega)]
      have hcur : reVector L γ k q ⟨k, by omega⟩ = 0 :=
        reVector_eq_zero_of_ge ⟨k, by omega⟩ (by dsimp; omega)
      by_cases hkq : k + 1 < q
      · rw [reVector_succ_of_lt hk1' hkq]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hshift, hcur, sub_zero,
          Nat.add_sub_cancel]
        have hgt : (1 : ℝ) < (2 : ℝ) ^ γ (k + 1) :=
          one_lt_two_rpow_gamma hγ1 hγ (by omega) (by omega)
        have hden : 0 < (2 : ℝ) ^ γ (k + 1) - 1 := sub_pos.mpr hgt
        have hnum : 0 < (2 : ℝ) ^ γ (k + 1) := Real.rpow_pos_of_pos (by norm_num) _
        positivity
      · rw [reVector_succ_of_ge hk1' (by omega)]
        simpa using hshift ▸ ih'

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ∑ i : Fin n, f i = ∑ j ∈ Finset.range n, if hj : j < n then f ⟨j, hj⟩ else 0 := by
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.isLt
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rw [dite_eq_left i.isLt]

/-- The entries of $v^{k, q}$ sum to $1$ whenever $1 \le k \le L$. -/
lemma sum_reVector_eq_one {L k q : ℕ} {γ : ℕ → ℝ}
    (hγ1 : γ 1 = 0) (hγ : StrictMonoOn γ (Set.Icc 1 q))
    (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    ∑ i : Fin L, reVector L γ k q i = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : (0 : ℕ) < L := by omega
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hih : ∑ i : Fin L, reVector L γ k q i = 1 := ih hk1' (by omega)
      have hsum_shift :
          ∑ i : Fin L, (downShiftMatrix L *ᵥ reVector L γ k q) i =
            ∑ i : Fin L, reVector L γ k q i := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
        have hlast : reVector (m + 1) γ k q ⟨m, Nat.lt_add_one m⟩ = 0 :=
          reVector_eq_zero_of_ge ⟨m, Nat.lt_add_one m⟩ (by dsimp; omega)
        rw [sum_fin_eq_sum_range, sum_fin_eq_sum_range]
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.lt_add_one]
        rw [downShiftMatrix_mulVec_zero _ _ rfl, hlast, add_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        rw [downShiftMatrix_mulVec_succ _ _ (by dsimp; omega)]
        simp
      by_cases hkq : k + 1 < q
      · rw [reVector_succ_of_lt hk1' hkq]
        have hne : (2 : ℝ) ^ γ (k + 1) - 1 ≠ 0 :=
          ne_of_gt (sub_pos.mpr (one_lt_two_rpow_gamma hγ1 hγ (by omega) (by omega)))
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_shift, hih]
        field_simp [hne]
      · rw [reVector_succ_of_ge hk1' (by omega), hsum_shift, hih]

/-- Increasing the ambient dimension $L$ preserves all coordinates of $v^{k, q}$ on the
original indices. -/
lemma reVector_level_consistent {L₁ L₂ k q : ℕ} {γ : ℕ → ℝ}
    (hL : L₁ ≤ L₂) (i : Fin L₁) :
    reVector L₂ γ k q ⟨i.val, by omega⟩ = reVector L₁ γ k q i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hshift :
          (downShiftMatrix L₂ *ᵥ reVector L₂ γ k q) ⟨i.val, by omega⟩ =
            (downShiftMatrix L₁ *ᵥ reVector L₁ γ k q) i := by
        rw [downShiftMatrix_mulVec_apply, downShiftMatrix_mulVec_apply]
        split_ifs with h
        · exact ih ⟨i.val - 1, by omega⟩
        · rfl
      by_cases hkq : k + 1 < q
      · rw [reVector_succ_of_lt hk1 hkq, reVector_succ_of_lt hk1 hkq]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [hshift, ih i]
      · rw [reVector_succ_of_ge hk1 (by omega), reVector_succ_of_ge hk1 (by omega)]
        exact hshift

/-- When $s \le t$ and $k \le \max(s - 1, 1)$, the vectors $v^{k, s}$ and $v^{k, t}$ agree
identically. -/
lemma reVector_eq_of_le {L k s t : ℕ} {γ : ℕ → ℝ} (hst : s ≤ t) (hks : k ≤ max (s - 1) 1) :
    reVector L γ k s = reVector L γ k t := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_lt_s : k + 1 < s := by omega
      have hk_lt_t : k + 1 < t := by omega
      rw [reVector_succ_of_lt hk1 hk_lt_s, reVector_succ_of_lt hk1 hk_lt_t, ih (by omega)]

/-- Exact coincidence with MLMC: for $q = 2$ and $1 \le k \le L$, $v^{k, 2}$ is the $k$-th
standard basis vector $e_k$. -/
lemma reVector_two_eq_single {L k : ℕ} {γ : ℕ → ℝ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    reVector L γ k 2 = Pi.single ⟨k - 1, by omega⟩ (1 : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      ext i
      simp [Pi.single_apply, Fin.ext_iff]
    · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [reVector_succ_of_ge hk1' (by omega), ih hk1' (by omega)]
      ext i
      rw [downShiftMatrix_mulVec_apply]
      simp only [Pi.single_apply, Fin.ext_iff]
      split_ifs <;> simp_all
      omega

/-! ### Richardson extrapolation model groups -/

/-- The model group $S^k \subseteq \{0, \dots, L - 1\}$ (0-based indices for 1-based levels
$\max(k - q + 1, 1), \dots, k$) coupled at level $k$ of the $\mathrm{RE}, q$ estimator. -/
def reModelGroup (L q k : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ k ≤ i.val + q ∧ i.val < k

lemma reModelGroup_def (L q k : ℕ) :
    reModelGroup L q k = Finset.univ.filter fun i ↦ k ≤ i.val + q ∧ i.val < k := by
  rfl

@[simp, grind =]
lemma mem_reModelGroup_iff (L q k : ℕ) (i : Fin L) :
    i ∈ reModelGroup L q k ↔ k ≤ i.val + q ∧ i.val < k := by
  rw [reModelGroup_def]
  simp

/-- For $q \ge 1$ and $1 \le k \le L$, the model group $S^k$ is nonempty. -/
lemma reModelGroup_nonempty {L q k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    (reModelGroup L q k).Nonempty :=
  ⟨⟨k - 1, by omega⟩, by simp; omega⟩

/-- Each RE model group $S^k$ couples at most $q$ models. -/
lemma card_reModelGroup_le (L q k : ℕ) : (reModelGroup L q k).card ≤ q := by
  have hsub : (reModelGroup L q k).image Fin.val ⊆ Finset.Ico (k - q) k := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    rw [mem_reModelGroup_iff] at hi
    rw [Finset.mem_Ico]
    omega
  calc (reModelGroup L q k).card
      = ((reModelGroup L q k).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico (k - q) k).card := Finset.card_le_card hsub
    _ = k - (k - q) := Nat.card_Ico _ _
    _ ≤ q := by omega

/-- The difference vector $v^{k, q} - v^{k - 1, q}$ is supported in the model group $S^k$. -/
lemma reVector_sub_eq_zero_of_notMem_reModelGroup {L q k : ℕ} {γ : ℕ → ℝ}
    (hq : 2 ≤ q) (hk1 : 1 ≤ k) (i : Fin L) (hi : i ∉ reModelGroup L q k) :
    reVector L γ k q i - reVector L γ (k - 1) q i = 0 := by
  rw [mem_reModelGroup_iff, not_and_or] at hi
  rcases hi with hlow | hhigh
  · have h1 : reVector L γ k q i = 0 := reVector_eq_zero_of_lt hq i (by omega)
    have h2 : reVector L γ (k - 1) q i = 0 := reVector_eq_zero_of_lt hq i (by omega)
    rw [h1, h2, sub_self]
  · have h1 : reVector L γ k q i = 0 := reVector_eq_zero_of_ge i (by omega)
    have h2 : reVector L γ (k - 1) q i = 0 := reVector_eq_zero_of_ge i (by omega)
    rw [h1, h2, sub_self]

/-- Exact MLMC model group coincidence at $q = 2$: $S^1 = \{0\}$ and for $2 \le k \le L$,
$S^k = \{k - 2, k - 1\}$ (0-based indices for levels $\{k - 1, k\}$). -/
lemma reModelGroup_two_eq {L k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    (k = 1 → reModelGroup L 2 k = {⟨0, by omega⟩}) ∧
    (2 ≤ k → reModelGroup L 2 k = {⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩}) := by
  constructor
  · rintro rfl
    ext i
    simp only [mem_reModelGroup_iff, Finset.mem_singleton, Fin.ext_iff]
    omega
  · intro hk2
    ext i
    simp only [mem_reModelGroup_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

/-- Distinct levels $1 \le k_1, k_2 \le L$ have distinct RE model groups whenever $q \ge 1$. -/
lemma reModelGroup_injective {L q k₁ k₂ : ℕ} (hq : 1 ≤ q)
    (hk₁ : 1 ≤ k₁) (hk₁L : k₁ ≤ L) (hk₂ : 1 ≤ k₂) (hk₂L : k₂ ≤ L)
    (heq : reModelGroup L q k₁ = reModelGroup L q k₂) : k₁ = k₂ := by
  have h1 : (⟨k₁ - 1, by omega⟩ : Fin L) ∈ reModelGroup L q k₂ := by
    rw [← heq, mem_reModelGroup_iff]
    dsimp
    omega
  have h2 : (⟨k₂ - 1, by omega⟩ : Fin L) ∈ reModelGroup L q k₁ := by
    rw [heq, mem_reModelGroup_iff]
    dsimp
    omega
  rw [mem_reModelGroup_iff] at h1 h2
  dsimp at h1 h2
  omega

/-! ### Pathwise $L^2$ asymptotic expansion -/

/-- Pathwise $L^2$ asymptotic expansion and geometric model-cost assumption: there exist
strictly increasing rates
$0 = \gamma(1) < \gamma(2) < \dots < \gamma(q)$, square-integrable expansion coefficients
$c_2, \dots, c_{q - 1}$, a remainder bound $C_{\mathrm{rem}} 2^{-2 \ell \gamma(q)}$ for all
sufficiently large $\ell$, and a geometric cost bound
$\mathrm{cost}(\ell) \le C_{\mathrm{cost}} 2^{\ell \gamma_{\mathrm{cost}}}$. -/
structure HasPathwiseExpansion {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → ℝ) (ZSeq : ℕ → Ω → ℝ) (cost : ℕ → ℝ) (μ : Measure Ω)
    (q : ℕ) (γ : ℕ → ℝ) (γCost : ℝ) : Prop where
  /-- The expansion order satisfies $q \ge 1$. -/
  one_le_q : 1 ≤ q
  /-- The base rate vanishes: $\gamma(1) = 0$. -/
  gamma_one : γ 1 = 0
  /-- The rates $\gamma(1) < \dots < \gamma(q)$ are strictly increasing on $[1, q]$. -/
  gamma_strictMono : StrictMonoOn γ (Set.Icc 1 q)
  /-- The cost growth exponent is positive. -/
  gammaCost_pos : 0 < γCost
  /-- The exact quantity of interest $Z$ is square-integrable. -/
  memLp_Z : MemLp Z 2 μ
  /-- Every model $Z_\ell$ ($\ell \ge 1$) is square-integrable. -/
  memLp_ZSeq : ∀ ℓ ≥ 1, MemLp (ZSeq ℓ) 2 μ
  /-- Existence of square-integrable expansion coefficients and $L^2$ remainder bound. -/
  exists_expansion :
    ∃ (cCoeff : ℕ → Ω → ℝ) (Crem : ℝ) (ℓ₀ : ℕ),
      0 < Crem ∧
      (∀ j, 2 ≤ j → j < q → MemLp (cCoeff j) 2 μ) ∧
      ∀ ℓ, max 1 ℓ₀ ≤ ℓ →
        ∫ ω, (ZSeq ℓ ω - Z ω -
          ∑ j ∈ Finset.Ico 2 q, cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)) ^ 2 ∂μ ≤
            Crem * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ q)
  /-- Positive model costs with geometric upper bound. -/
  exists_cost_bound :
    ∃ Ccost > 0, ∀ ℓ ≥ 1, 0 < cost ℓ ∧ cost ℓ ≤ Ccost * (2 : ℝ) ^ ((ℓ : ℝ) * γCost)

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact ha_mem.add hs_mem

private lemma integral_sq_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ := hg.integrable_sq
  have hfg2 : Integrable (fun ω ↦ (f ω + g ω) ^ 2) μ := (hf.add hg).integrable_sq
  have hpoint : ∀ ω, (f ω + g ω) ^ 2 ≤ 2 * f ω ^ 2 + 2 * g ω ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (f ω - g ω)]
  calc ∫ ω, (f ω + g ω) ^ 2 ∂μ
      ≤ ∫ ω, (2 * f ω ^ 2 + 2 * g ω ^ 2) ∂μ :=
        integral_mono hfg2 ((hf2.const_mul 2).add (hg2.const_mul 2)) hpoint
    _ = 2 * ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, g ω ^ 2 ∂μ := by
        rw [integral_add (hf2.const_mul 2) (hg2.const_mul 2),
          integral_const_mul, integral_const_mul]

/-- Truncation of a pathwise $L^2$ asymptotic expansion of order $q$ to any lower order
$1 \le s \le q$. -/
lemma HasPathwiseExpansion.of_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ} {ZSeq : ℕ → Ω → ℝ} {cost : ℕ → ℝ} {μ : Measure Ω}
    {q s : ℕ} {γ : ℕ → ℝ} {γCost : ℝ}
    (hexp : HasPathwiseExpansion Z ZSeq cost μ q γ γCost)
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    HasPathwiseExpansion Z ZSeq cost μ s γ γCost := by
  refine
    { one_le_q := hs1
      gamma_one := hexp.gamma_one
      gamma_strictMono := hexp.gamma_strictMono.mono (Set.Icc_subset_Icc_right hsq)
      gammaCost_pos := hexp.gammaCost_pos
      memLp_Z := hexp.memLp_Z
      memLp_ZSeq := hexp.memLp_ZSeq
      exists_cost_bound := hexp.exists_cost_bound
      exists_expansion := ?_ }
  rcases hexp.exists_expansion with ⟨cCoeff, Crem, ℓ₀, hCrem, hcMem, hbound⟩
  let Btail : ℝ :=
    ((q - s : ℕ) : ℝ) * ∑ j ∈ Finset.Ico s q, ∫ ω, cCoeff j ω ^ 2 ∂μ
  let Cnew : ℝ := 2 * Crem + 2 * Btail
  have hBtail_nn : 0 ≤ Btail := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hCnew_pos : 0 < Cnew := by linarith
  refine ⟨cCoeff, Cnew, ℓ₀, hCnew_pos,
    fun j hj1 hjs ↦ hcMem j hj1 (lt_of_lt_of_le hjs hsq), ?_⟩
  intro ℓ hℓ
  let Rq : Ω → ℝ := fun ω ↦
    ZSeq ℓ ω - Z ω - ∑ j ∈ Finset.Ico 2 q, cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)
  let T : Ω → ℝ := fun ω ↦
    ∑ j ∈ Finset.Ico (max 2 s) q, cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)
  have hsplit : ∀ ω,
      ZSeq ℓ ω - Z ω - ∑ j ∈ Finset.Ico 2 s, cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j) =
        Rq ω + T ω := by
    intro ω
    dsimp only [Rq, T]
    by_cases hs2 : 2 ≤ s
    · have hmax : max 2 s = s := max_eq_right hs2
      rw [hmax, ← Finset.sum_Ico_consecutive _ hs2 hsq]
      ring
    · have hs1' : s = 1 := by omega
      subst hs1'
      have hmax : max 2 1 = 2 := by omega
      rw [hmax]
      simp
  simp_rw [hsplit]
  have hRq_mem : MemLp Rq 2 μ :=
    ((hexp.memLp_ZSeq ℓ (le_trans (le_max_left _ _) hℓ)).sub hexp.memLp_Z).sub
      (memLp_finset_sum fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact (hcMem j hj.1 hj.2).mul_const _)
  have hT_mem : MemLp T 2 μ :=
    memLp_finset_sum fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hj2 : 2 ≤ j := le_trans (le_max_left _ _) hj.1
      exact (hcMem j hj2 hj.2).mul_const _
  have hγ_le : ∀ j ∈ Finset.Ico (max 2 s) q, γ s ≤ γ j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjs : s ≤ j := le_trans (le_max_right _ _) hj.1
    exact hexp.gamma_strictMono.monotoneOn ⟨hs1, hsq⟩ ⟨by omega, by omega⟩ hjs
  have hγsq : γ s ≤ γ q :=
    hexp.gamma_strictMono.monotoneOn ⟨hs1, hsq⟩ ⟨hexp.one_le_q, le_rfl⟩ hsq
  have hRq_bound : ∫ ω, Rq ω ^ 2 ∂μ ≤ Crem * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s) := by
    have h1 := hbound ℓ hℓ
    have hpow : (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ q) ≤ (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (le_of_lt hCrem))
  have hT_bound : ∫ ω, T ω ^ 2 ∂μ ≤ Btail * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s) := by
    have hsub : Finset.Ico (max 2 s) q ⊆ Finset.Ico s q :=
      Finset.Ico_subset_Ico_left (le_max_right 2 s)
    have hcard : ((Finset.Ico (max 2 s) q).card : ℝ) ≤ ((q - s : ℕ) : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_le_card hsub) (by simp))
    have hpoint : ∀ ω,
        T ω ^ 2 ≤ ((q - s : ℕ) : ℝ) *
          ∑ j ∈ Finset.Ico (max 2 s) q,
            (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) := by
      intro ω
      have hcs :
          (∑ j ∈ Finset.Ico (max 2 s) q, cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)) ^ 2 ≤
            ((Finset.Ico (max 2 s) q).card : ℝ) *
              ∑ j ∈ Finset.Ico (max 2 s) q,
                (cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hterm :
          ∑ j ∈ Finset.Ico (max 2 s) q, (cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)) ^ 2 ≤
            ∑ j ∈ Finset.Ico (max 2 s) q,
              (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mul_pow]
        have hpow_sq :
            ((2 : ℝ) ^ (-(ℓ : ℝ) * γ j)) ^ 2 = (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
        rw [hpow_sq]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        have hgj := hγ_le j hj
        nlinarith
      have hsum_nn :
          0 ≤ ∑ j ∈ Finset.Ico (max 2 s) q,
            (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (by positivity)
      calc T ω ^ 2
          ≤ ((Finset.Ico (max 2 s) q).card : ℝ) *
              ∑ j ∈ Finset.Ico (max 2 s) q,
                (cCoeff j ω * (2 : ℝ) ^ (-(ℓ : ℝ) * γ j)) ^ 2 := hcs
        _ ≤ ((Finset.Ico (max 2 s) q).card : ℝ) *
              ∑ j ∈ Finset.Ico (max 2 s) q,
                (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) :=
            mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
        _ ≤ ((q - s : ℕ) : ℝ) *
              ∑ j ∈ Finset.Ico (max 2 s) q,
                (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) :=
            mul_le_mul_of_nonneg_right hcard hsum_nn
    have hint_terms :
        ∀ j ∈ Finset.Ico (max 2 s) q,
          Integrable (fun ω ↦ cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) μ := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact (hcMem j (le_trans (le_max_left _ _) hj.1) hj.2).integrable_sq.mul_const _
    have hint_rhs :
        Integrable (fun ω ↦ ((q - s : ℕ) : ℝ) *
          ∑ j ∈ Finset.Ico (max 2 s) q,
            (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s))) μ :=
      (integrable_finsetSum _ hint_terms).const_mul _
    calc ∫ ω, T ω ^ 2 ∂μ
        ≤ ∫ ω, ((q - s : ℕ) : ℝ) *
            ∑ j ∈ Finset.Ico (max 2 s) q,
              (cCoeff j ω ^ 2 * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) ∂μ :=
          integral_mono hT_mem.integrable_sq hint_rhs hpoint
      _ = ((q - s : ℕ) : ℝ) *
            ∑ j ∈ Finset.Ico (max 2 s) q,
              ((∫ ω, cCoeff j ω ^ 2 ∂μ) * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) := by
          rw [integral_const_mul, integral_finsetSum _ hint_terms]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
      _ = ((q - s : ℕ) : ℝ) *
            (∑ j ∈ Finset.Ico (max 2 s) q, ∫ ω, cCoeff j ω ^ 2 ∂μ) *
              (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s) := by
          rw [← Finset.sum_mul, ← mul_assoc]
      _ ≤ Btail * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ ω, (Rq ω + T ω) ^ 2 ∂μ
      ≤ 2 * ∫ ω, Rq ω ^ 2 ∂μ + 2 * ∫ ω, T ω ^ 2 ∂μ := integral_sq_add_le hRq_mem hT_mem
    _ ≤ 2 * (Crem * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) +
          2 * (Btail * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s)) := by gcongr
    _ = Cnew * (2 : ℝ) ^ (-2 * (ℓ : ℝ) * γ s) := by
        dsimp only [Cnew]
        ring

end Papers.arxiv_2012_03658

end
