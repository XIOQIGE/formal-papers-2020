module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302,
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07302.CyclicExamples
public import Papers.arxiv_2012_07302.ProductTorsion
public import Papers.arxiv_2012_07302.JoinTorsion

import Mathlib.Data.Nat.Choose.Basic

/-!
# Cyclic Product, Prism, and Cyclic Join Digraph Torsion Examples

Computes `∂`-invariant chain dimensions, path homology dimensions, Euler characteristics, and
normalized and standard analytic and Reidemeister torsions for iterated Cartesian box powers
`G^{□ n}` of cyclic digraphs (`Example 4.13`), the triangular prism digraph `I □ Y`
(`Example 4.16`), and iterated joins `G^{* n}` of cyclic digraphs (`Example 5.12`), under standard
Lean axioms.

## Main declarations

* Cyclic box power `G^{□ n}` (Section 4.4): `hasBoundedInvariant_cyclicBoxPow`,
  `eulerChar_cyclicBoxPow`, `logPathNormAnalyticTorsion_cyclicBoxPow`,
  `pathNormAnalyticTorsion_cyclicBoxPow`, `pathNormReidemeisterTorsion_cyclicBoxPow`,
  `finrank_invariantSubmodule_cyclicBoxPow`, `finrank_homology_cyclicBoxPow`,
  `pathStdAnalyticTorsion_cyclicBoxPow`, `pathStdReidemeisterTorsion_cyclicBoxPow`,
  `pathStdAnalyticTorsion_cyclicBoxPow_two`, `pathStdReidemeisterTorsion_cyclicBoxPow_two`.
* Triangular prism `I □ Y` (Section 4.4, Fig. `pic8`):
  `hasBoundedInvariant_prismDigraph`, `pathNormAnalyticTorsion_prismDigraph`,
  `pathNormReidemeisterTorsion_prismDigraph`, `logPathStdAnalyticTorsion_prismDigraph`,
  `pathStdAnalyticTorsion_prismDigraph`, `pathStdReidemeisterTorsion_prismDigraph`.
* Cyclic join power `G^{* n}` (Section 5.4, Example 5.12): `hasBoundedInvariant_cyclicJoinPow`,
  `logPathStdAnalyticTorsion_cyclicJoinPow`, `pathStdAnalyticTorsion_cyclicJoinPow`,
  `pathStdReidemeisterTorsion_cyclicJoinPow`.

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 4.4: `\label{Excyclen}` (eq. `\label{Omcyclic}`,
  L2121–L2165) and `\label{ExPrism}` (Fig. `pic8`, L2295–L2333).
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 5.4: Example 5.12 (L2875–L2886).
-/

public section

namespace Papers.arxiv_2012_07302

open PathHomology

section Helpers

private theorem pathComplex_congr {V : Type*} [Nonempty V] {G₁ G₂ : Digraph V} (h : G₁ = G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    G₁.pathComplex hG₁ = G₂.pathComplex hG₂ := by
  subst h
  rfl

private theorem boxPow_one_finrank_invariant {X : Type*} (P : PathComplex X) (p : ℕ) :
    Module.finrank ℝ ((boxPow P 1).invariantSubmodule ℝ p) =
      Module.finrank ℝ (P.invariantSubmodule ℝ p) :=
  congrArg (fun Q : PathComplex X ↦ Module.finrank ℝ (Q.invariantSubmodule ℝ p)) (boxPow_one P)

private theorem boxPow_succ_succ_finrank_invariant {X : Type*} (P : PathComplex X)
    (k r : ℕ) :
    Module.finrank ℝ ((boxPow P (k + 2)).invariantSubmodule ℝ r) =
      Module.finrank ℝ (((boxPow P (k + 1)).boxProd P).invariantSubmodule ℝ r) :=
  congrArg (fun Q : PathComplex (iterProdVertex X (k + 1) × X) ↦
    Module.finrank ℝ (Q.invariantSubmodule ℝ r)) (boxPow_succ_succ P k)

private theorem boxPow_one_finrank_homology {X : Type*} (P : PathComplex X) (p : ℕ) :
    Module.finrank ℝ ((boxPow P 1).pathHomology ℝ p) =
      Module.finrank ℝ (P.pathHomology ℝ p) :=
  congrArg (fun Q : PathComplex X ↦ Module.finrank ℝ (Q.pathHomology ℝ p)) (boxPow_one P)

private theorem boxPow_succ_succ_finrank_homology {X : Type*} (P : PathComplex X)
    (k r : ℕ) :
    Module.finrank ℝ ((boxPow P (k + 2)).pathHomology ℝ r) =
      Module.finrank ℝ (((boxPow P (k + 1)).boxProd P).pathHomology ℝ r) :=
  congrArg (fun Q : PathComplex (iterProdVertex X (k + 1) × X) ↦
    Module.finrank ℝ (Q.pathHomology ℝ r)) (boxPow_succ_succ P k)

end Helpers

section CyclicBoxPow

/-- The `n`-fold Cartesian box power `G^{□ n}` of a non-triangle, non-square cyclic digraph
`G = cyclicDigraph m dir` has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) (n : ℕ) :
    ((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)).HasBoundedInvariant
        ℝ := by
  cases n with
  | zero =>
    rw [pathComplex_congr (digraphBoxPow_zero (cyclicDigraph m dir))
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) 0) Digraph.isLoopless_bot]
    exact hasBoundedInvariant_edgelessDigraph (iterProdVertex (Fin m) 0)
  | succ k =>
    rw [digraphBoxPow_pathComplex (isLoopless_cyclicDigraph (by omega) dir) (Nat.succ_pos k)]
    exact hasBoundedInvariant_boxPow (hasBoundedInvariant_cyclicDigraph hm dir hnt hns) (k + 1)

/-- Euler characteristic of `G^{□ n}` equals `0` for `n ≥ 1`. -/
theorem eulerChar_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 1 ≤ n) :
    (((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)).chainComplex
        ℝ).eulerChar = 0 := by
  rw [digraphBoxPow_pathComplex (isLoopless_cyclicDigraph (by omega) dir) hn,
    eulerChar_boxPow _ (hasBoundedInvariant_cyclicDigraph hm dir hnt hns) n,
    eulerChar_cyclicDigraph hm dir hnt hns, zero_pow (by omega)]

/-- Logarithmic normalized analytic torsion of `G^{□ n}` equals `0` for `n ≥ 2`. -/
theorem logPathNormAnalyticTorsion_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 2 ≤ n) :
    logPathNormAnalyticTorsion ((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) = 0 := by
  rw [logPathNormAnalyticTorsion_digraphBoxPow (cyclicDigraph m dir)
      (isLoopless_cyclicDigraph (by omega) dir)
      (hasBoundedInvariant_cyclicDigraph hm dir hnt hns) (by omega : 1 ≤ n),
    eulerChar_cyclicDigraph hm dir hnt hns, Int.cast_zero, zero_pow (by omega : n - 1 ≠ 0),
    mul_zero, zero_mul]

/-- Normalized analytic torsion of `G^{□ n}` equals `1` for `n ≥ 2`
(`Torsione.tex`). -/
theorem pathNormAnalyticTorsion_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 2 ≤ n) :
    pathNormAnalyticTorsion ((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) = 1 := by
  rw [pathNormAnalyticTorsion_def, analyticTorsion_def, ← logPathNormAnalyticTorsion_def,
    logPathNormAnalyticTorsion_cyclicBoxPow hm dir hnt hns hn, Real.exp_zero]

/-- Normalized Reidemeister torsion of `G^{□ n}` equals `1` for `n ≥ 2`. -/
theorem pathNormReidemeisterTorsion_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 2 ≤ n) :
    pathNormReidemeisterTorsion ((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) = 1 := by
  rw [pathNormReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cyclicBoxPow hm dir hnt hns n),
    pathNormAnalyticTorsion_cyclicBoxPow hm dir hnt hns hn]

private theorem finrank_invariantSubmodule_boxPow_cyclic {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) (n : ℕ) (hn : 1 ≤ n) :
    ∀ p : ℕ, Module.finrank ℝ
      ((boxPow ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir))
        n).invariantSubmodule ℝ p) = if p ≤ n then n.choose p * m ^ n else 0 := by
  let P := (cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one =>
    intro p
    rw [boxPow_one_finrank_invariant]
    match p with
    | 0 =>
      simpa using finrank_invariantSubmodule_cyclicDigraph_zero (by omega) dir
    | 1 =>
      simpa using finrank_invariantSubmodule_cyclicDigraph_one hm dir
    | k + 2 =>
      rw [ite_eq_right_iff.mpr (by omega)]
      exact finrank_invariantSubmodule_cyclicDigraph_of_two_le hm dir hnt hns (by omega)
  | more k _ ih =>
    intro r
    rw [boxPow_succ_succ_finrank_invariant, finrank_invariantSubmodule_boxProd]
    have ih' := ih (by omega : 1 ≤ k + 1)
    cases r with
    | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero, ih' 0,
        finrank_invariantSubmodule_cyclicDigraph_zero (by omega) dir]
      simp [pow_succ, mul_comm]
    | succ d =>
      have hsub : Finset.range (d + 2) =
          insert (d + 1) (insert d (Finset.range d)) := by
        rw [Finset.range_add_one, Finset.range_add_one]
      have hd1 : d + 1 ∉ insert d (Finset.range d) := by simp
      have hd0 : d ∉ Finset.range d := by simp
      have hrest : ∑ p ∈ Finset.range d,
          Module.finrank ℝ ((boxPow P (k + 1)).invariantSubmodule ℝ p) *
          Module.finrank ℝ (P.invariantSubmodule ℝ (d + 1 - p)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hp_lt : p < d := Finset.mem_range.mp hp
          rw [finrank_invariantSubmodule_cyclicDigraph_of_two_le hm dir hnt hns (by omega),
            mul_zero]
      rw [hsub, Finset.sum_insert hd1, Finset.sum_insert hd0, hrest, add_zero,
        Nat.sub_self, show d + 1 - d = 1 by omega,
        finrank_invariantSubmodule_cyclicDigraph_zero (by omega) dir,
        finrank_invariantSubmodule_cyclicDigraph_one hm dir, ih' (d + 1), ih' d]
      by_cases hle1 : d + 1 ≤ k + 1
      · have hle0 : d ≤ k + 1 := by omega
        have hle2 : d + 1 ≤ k + 2 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h)]
        rw [← add_mul, ← add_mul, Nat.choose_succ_succ (k + 1) d, pow_succ]
        ring
      · by_cases hle0 : d ≤ k + 1
        · have hd_eq : d = k + 1 := by omega
          subst hd_eq
          simp [Nat.choose_self, pow_succ, mul_comm]
        · have hgt2 : ¬ (d + 1 ≤ k + 2) := by omega
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hle1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hle0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hgt2), zero_mul, add_zero]

/-- Dimension of `Ω_p(G^{□ n})` for a non-triangle, non-square `m`-vertex cyclic digraph:
`dim Ω_p(G^{□ n}) = C(n, p) m^n` for `p ≤ n` and `0` for `p > n`
(`Torsione.tex`, eq. `\label{Omcyclic}`). -/
theorem finrank_invariantSubmodule_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    Module.finrank ℝ (((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)).invariantSubmodule
        ℝ p) = if p ≤ n then n.choose p * m ^ n else 0 := by
  rw [digraphBoxPow_pathComplex (isLoopless_cyclicDigraph (by omega) dir) hn]
  exact finrank_invariantSubmodule_boxPow_cyclic hm dir hnt hns n hn p

private theorem finrank_homology_boxPow_cyclic {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) (n : ℕ) (hn : 1 ≤ n) :
    ∀ p : ℕ, Module.finrank ℝ
      ((boxPow ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir))
        n).pathHomology ℝ p) = if p ≤ n then n.choose p else 0 := by
  let P := (cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one =>
    intro p
    rw [boxPow_one_finrank_homology]
    match p with
    | 0 => simpa using finrank_homology_cyclicDigraph_zero hm dir
    | 1 => simpa using finrank_homology_cyclicDigraph_one hm dir hnt hns
    | k + 2 =>
      rw [ite_eq_right_iff.mpr (by omega)]
      exact finrank_homology_cyclicDigraph_of_two_le hm dir hnt hns (by omega)
  | more k _ ih =>
    intro r
    rw [boxPow_succ_succ_finrank_homology, finrank_pathHomology_boxProd]
    have ih' := ih (by omega : 1 ≤ k + 1)
    cases r with
    | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero, ih' 0,
        finrank_homology_cyclicDigraph_zero hm dir]
      simp
    | succ d =>
      have hsub : Finset.range (d + 2) =
          insert (d + 1) (insert d (Finset.range d)) := by
        rw [Finset.range_add_one, Finset.range_add_one]
      have hd1 : d + 1 ∉ insert d (Finset.range d) := by simp
      have hd0 : d ∉ Finset.range d := by simp
      have hrest : ∑ p ∈ Finset.range d,
          Module.finrank ℝ ((boxPow P (k + 1)).pathHomology ℝ p) *
          Module.finrank ℝ (P.pathHomology ℝ (d + 1 - p)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hp_lt : p < d := Finset.mem_range.mp hp
          rw [finrank_homology_cyclicDigraph_of_two_le hm dir hnt hns (by omega), mul_zero]
      rw [hsub, Finset.sum_insert hd1, Finset.sum_insert hd0, hrest, add_zero,
        Nat.sub_self, show d + 1 - d = 1 by omega,
        finrank_homology_cyclicDigraph_zero hm dir,
        finrank_homology_cyclicDigraph_one hm dir hnt hns, mul_one, mul_one, ih' (d + 1), ih' d]
      by_cases hle1 : d + 1 ≤ k + 1
      · have hle0 : d ≤ k + 1 := by omega
        have hle2 : d + 1 ≤ k + 2 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h),
          Nat.choose_succ_succ (k + 1) d, Nat.add_comm]
      · by_cases hle0 : d ≤ k + 1
        · have hd_eq : d = k + 1 := by omega
          subst hd_eq
          simp [Nat.choose_self]
        · have hgt2 : ¬ (d + 1 ≤ k + 2) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hle0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hgt2), zero_add]

/-- Path homology dimension of `G^{□ n}` for a non-triangle, non-square cyclic digraph:
`dim H_p(G^{□ n}) = C(n, p)` for `p ≤ n` and `0` for `p > n`. -/
theorem finrank_homology_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    Module.finrank ℝ (((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)).pathHomology ℝ p) =
      if p ≤ n then n.choose p else 0 := by
  rw [digraphBoxPow_pathComplex (isLoopless_cyclicDigraph (by omega) dir) hn]
  exact finrank_homology_boxPow_cyclic hm dir hnt hns n hn p

/-- Standard analytic torsion of `G^{□ n}` for `n ≥ 2` (`Torsione.tex`):
`T(G^{□ n}) = ∏_{p=2}^n (p!)^{(1/2)(-1)^p C(n, p)(m^n - 1)}`. -/
theorem pathStdAnalyticTorsion_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 2 ≤ n) :
    pathStdAnalyticTorsion ((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) =
      ∏ p ∈ Finset.Icc 2 n,
        (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ p * (n.choose p : ℝ) * ((m : ℝ) ^ n - 1)) := by
  let P := (digraphBoxPow (cyclicDigraph m dir) n).pathComplex
    (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)
  have hN : ∀ p > n, Subsingleton (P.invariantSubmodule ℝ p) := fun p hp ↦
    Module.finrank_zero_iff.mp <| by
      rw [finrank_invariantSubmodule_cyclicBoxPow hm dir hnt hns (by omega) p,
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
  change pathStdAnalyticTorsion P = _
  rw [pathStdAnalyticTorsion_eq_norm_mul_prod P n hN,
    pathNormAnalyticTorsion_cyclicBoxPow hm dir hnt hns hn, one_mul]
  have hsub : Finset.Icc 2 n ⊆ Finset.range (n + 1) := fun p hp ↦ by
    rw [Finset.mem_Icc] at hp
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
    rw [show Module.finrank ℝ (P.invariantSubmodule ℝ p) = n.choose p * m ^ n by
          rw [finrank_invariantSubmodule_cyclicBoxPow hm dir hnt hns (by omega) p,
            ite_eq_left_iff.mpr (fun h ↦ absurd hpn h)],
      show Module.finrank ℝ (P.pathHomology ℝ p) = n.choose p by
          rw [finrank_homology_cyclicBoxPow hm dir hnt hns (by omega) p,
            ite_eq_left_iff.mpr (fun h ↦ absurd hpn h)]]
    push_cast
    ring_nf
  · intro p hp hpnot
    rw [Finset.mem_range] at hp
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hpnot
    have hp_lt : p < 2 := hpnot.resolve_right (by omega)
    interval_cases p <;> simp

/-- Standard Reidemeister torsion of `G^{□ n}` for `n ≥ 2`. -/
theorem pathStdReidemeisterTorsion_cyclicBoxPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 2 ≤ n) :
    pathStdReidemeisterTorsion ((digraphBoxPow (cyclicDigraph m dir) n).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) =
      ∏ p ∈ Finset.Icc 2 n,
        (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ p * (n.choose p : ℝ) * ((m : ℝ) ^ n - 1)) := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cyclicBoxPow hm dir hnt hns n),
    pathStdAnalyticTorsion_cyclicBoxPow hm dir hnt hns hn]

/-- Standard analytic torsion of `G^{□ 2}` equals `2 ^ ((1 / 2) * (m^2 - 1))`. -/
theorem pathStdAnalyticTorsion_cyclicBoxPow_two {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    pathStdAnalyticTorsion ((digraphBoxPow (cyclicDigraph m dir) 2).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) 2)) =
      (2 : ℝ) ^ ((1 / 2 : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
  rw [pathStdAnalyticTorsion_cyclicBoxPow hm dir hnt hns le_rfl,
    Finset.Icc_self, Finset.prod_singleton]
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hch : (Nat.choose 2 2 : ℝ) = 1 := by norm_num [Nat.choose]
  rw [hfac, hch]
  congr 1
  norm_num

/-- Standard Reidemeister torsion of `G^{□ 2}` equals `2 ^ ((1 / 2) * (m^2 - 1))`. -/
theorem pathStdReidemeisterTorsion_cyclicBoxPow_two {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    pathStdReidemeisterTorsion ((digraphBoxPow (cyclicDigraph m dir) 2).pathComplex
      (digraphBoxPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) 2)) =
      (2 : ℝ) ^ ((1 / 2 : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cyclicBoxPow hm dir hnt hns 2),
    pathStdAnalyticTorsion_cyclicBoxPow_two hm dir hnt hns]

end CyclicBoxPow

section PrismDigraph

private theorem hasBoundedInvariant_intervalDigraph :
    (intervalDigraph.pathComplex isLoopless_intervalDigraph).HasBoundedInvariant ℝ := by
  rw [pathComplex_congr intervalDigraph_def isLoopless_intervalDigraph
    (isLoopless_lineDigraph 2 (fun _ ↦ true))]
  exact hasBoundedInvariant_lineDigraph (m := 2) (fun _ ↦ true)

/-- The prism digraph `Z = I □ Y` (`intervalDigraph.boxProd triangleDigraph`) has bounded
`∂`-invariant chains over `ℝ` (`Torsione.tex`). -/
theorem hasBoundedInvariant_prismDigraph :
    ((intervalDigraph.boxProd triangleDigraph).pathComplex
      (isLoopless_intervalDigraph.boxProd isLoopless_triangleDigraph)).HasBoundedInvariant ℝ := by
  rw [Digraph.pathComplex_boxProd intervalDigraph triangleDigraph
    isLoopless_intervalDigraph isLoopless_triangleDigraph]
  exact hasBoundedInvariant_intervalDigraph.boxProd hasBoundedInvariant_triangleDigraph

/-- Normalized analytic torsion of the prism digraph `I □ Y` equals `√3`
(`Torsione.tex`). -/
theorem pathNormAnalyticTorsion_prismDigraph :
    pathNormAnalyticTorsion ((intervalDigraph.boxProd triangleDigraph).pathComplex
      (isLoopless_intervalDigraph.boxProd isLoopless_triangleDigraph)) = Real.sqrt 3 := by
  rw [pathNormAnalyticTorsion_digraph_boxProd intervalDigraph triangleDigraph
      isLoopless_intervalDigraph isLoopless_triangleDigraph
      hasBoundedInvariant_intervalDigraph hasBoundedInvariant_triangleDigraph,
    pathNormAnalyticTorsion_intervalDigraph, pathNormAnalyticTorsion_triangleDigraph,
    eulerChar_intervalDigraph, eulerChar_triangleDigraph, zpow_one, zpow_one,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Normalized Reidemeister torsion of the prism digraph `I □ Y` equals `√3`. -/
theorem pathNormReidemeisterTorsion_prismDigraph :
    pathNormReidemeisterTorsion ((intervalDigraph.boxProd triangleDigraph).pathComplex
      (isLoopless_intervalDigraph.boxProd isLoopless_triangleDigraph)) = Real.sqrt 3 := by
  rw [pathNormReidemeisterTorsion_eq_analytic hasBoundedInvariant_prismDigraph,
    pathNormAnalyticTorsion_prismDigraph]

/-- Logarithmic standard analytic torsion of the prism digraph `I □ Y` equals `log 4`
(`Torsione.tex`). -/
theorem logPathStdAnalyticTorsion_prismDigraph :
    logPathStdAnalyticTorsion ((intervalDigraph.boxProd triangleDigraph).pathComplex
      (isLoopless_intervalDigraph.boxProd isLoopless_triangleDigraph)) = Real.log 4 := by
  let PX := intervalDigraph.pathComplex isLoopless_intervalDigraph
  let PY := triangleDigraph.pathComplex isLoopless_triangleDigraph
  have hNX : ∀ p > 1, Subsingleton (PX.invariantSubmodule ℝ p) := fun p hp ↦
    Module.finrank_zero_iff.mp (finrank_invariantSubmodule_intervalDigraph_of_two_le (by omega))
  have hNY : ∀ q > 2, Subsingleton (PY.invariantSubmodule ℝ q) := fun q hq ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_triangleDigraph_eq_bot_of_three_le (by omega))
  rw [Digraph.pathComplex_boxProd intervalDigraph triangleDigraph
      isLoopless_intervalDigraph isLoopless_triangleDigraph,
    logPathStdAnalyticTorsion_boxProd PX PY 1 2 hNX hNY]
  have hIcc1 : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc1, hIcc2, Finset.sum_singleton,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hχX : ((PX.chainComplex ℝ).eulerChar : ℝ) = 1 := by
    exact_mod_cast eulerChar_intervalDigraph
  have hχY : ((PY.chainComplex ℝ).eulerChar : ℝ) = 1 := by
    exact_mod_cast eulerChar_triangleDigraph
  have hlogX : logPathStdAnalyticTorsion PX = (1 / 2 : ℝ) * Real.log 2 := by
    rw [← log_pathStdAnalyticTorsion, pathStdAnalyticTorsion_intervalDigraph,
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlogY : logPathStdAnalyticTorsion PY = (1 / 2 : ℝ) * Real.log 3 := by
    rw [← log_pathStdAnalyticTorsion, pathStdAnalyticTorsion_triangleDigraph,
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  have hHX1 : Module.finrank ℝ ((PX.chainComplex ℝ).homology ((1 : ℕ) : ℤ)) = 0 := by
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_intervalDigraph_of_one_le le_rfl
  have hHY1 : Module.finrank ℝ ((PY.chainComplex ℝ).homology ((1 : ℕ) : ℤ)) = 0 := by
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_triangleDigraph_of_one_le le_rfl
  have hHY2 : Module.finrank ℝ ((PY.chainComplex ℝ).homology ((2 : ℕ) : ℤ)) = 0 := by
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_triangleDigraph_of_one_le (by decide)
  rw [hχX, hχY, hlogX, hlogY, hHX1, hHY1, hHY2,
    finrank_invariantSubmodule_intervalDigraph_one,
    finrank_invariantSubmodule_triangleDigraph_one,
    finrank_invariantSubmodule_triangleDigraph_two]
  have hc2 : (Nat.choose (1 + 1) 1 : ℝ) = 2 := by norm_num [Nat.choose]
  have hc3 : (Nat.choose (1 + 2) 1 : ℝ) = 3 := by norm_num [Nat.choose]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hc2, hc3, h4]
  norm_num
  ring

/-- Standard analytic torsion of the prism digraph `I □ Y` equals `4`
(`Torsione.tex`). -/
theorem pathStdAnalyticTorsion_prismDigraph :
    pathStdAnalyticTorsion ((intervalDigraph.boxProd triangleDigraph).pathComplex
      (isLoopless_intervalDigraph.boxProd isLoopless_triangleDigraph)) = 4 := by
  rw [pathStdAnalyticTorsion_def, analyticTorsion_def, ← logPathStdAnalyticTorsion_def,
    logPathStdAnalyticTorsion_prismDigraph, Real.exp_log (by norm_num)]

/-- Standard Reidemeister torsion of the prism digraph `I □ Y` equals `4`. -/
theorem pathStdReidemeisterTorsion_prismDigraph :
    pathStdReidemeisterTorsion ((intervalDigraph.boxProd triangleDigraph).pathComplex
      (isLoopless_intervalDigraph.boxProd isLoopless_triangleDigraph)) = 4 := by
  rw [pathStdReidemeisterTorsion_eq_analytic hasBoundedInvariant_prismDigraph,
    pathStdAnalyticTorsion_prismDigraph]

end PrismDigraph

section CyclicJoinPow

/-- The `n`-fold join power `G^{* n}` of a non-triangle, non-square cyclic digraph
`G = cyclicDigraph m dir` has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_cyclicJoinPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) (n : ℕ) :
    ((digraphJoinPow (cyclicDigraph m dir) n).pathComplex
      (digraphJoinPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)).HasBoundedInvariant
        ℝ := by
  cases n with
  | zero =>
    rw [pathComplex_congr (digraphJoinPow_zero (cyclicDigraph m dir))
      (digraphJoinPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) 0)
      Digraph.isLoopless_bot]
    exact hasBoundedInvariant_edgelessDigraph (iterJoinVertex (Fin m) 0)
  | succ k =>
    rw [digraphJoinPow_pathComplex (isLoopless_cyclicDigraph (by omega) dir) (Nat.succ_pos k)]
    exact hasBoundedInvariant_joinPow (hasBoundedInvariant_cyclicDigraph hm dir hnt hns) (k + 1)

/-- Logarithmic standard analytic torsion of `G^{* n}` for `n ≥ 1` (`Torsione.tex`, Example 5.12):
`log T(G^{* n}) = n log m - ((n - 1) / 2) log m + (1 / 2) log n`. -/
theorem logPathStdAnalyticTorsion_cyclicJoinPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion ((digraphJoinPow (cyclicDigraph m dir) n).pathComplex
      (digraphJoinPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) =
      (n : ℝ) * Real.log m - (((n : ℝ) - 1) / 2) * Real.log m + (1 / 2 : ℝ) * Real.log n := by
  rw [logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_zero (cyclicDigraph m dir)
      (isLoopless_cyclicDigraph (by omega) dir)
      (hasBoundedInvariant_cyclicDigraph hm dir hnt hns)
      (eulerChar_cyclicDigraph hm dir hnt hns) hn,
    ← log_pathStdAnalyticTorsion, pathStdAnalyticTorsion_cyclicDigraph hm dir hnt hns,
    Fintype.card_fin]

/-- Standard analytic torsion of `G^{* n}` for `n ≥ 1` (`Torsione.tex`, Example 5.12):
`T(G^{* n}) = √n * m^((n + 1) / 2)`. -/
theorem pathStdAnalyticTorsion_cyclicJoinPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 1 ≤ n) :
    pathStdAnalyticTorsion ((digraphJoinPow (cyclicDigraph m dir) n).pathComplex
      (digraphJoinPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) =
      Real.sqrt n * (m : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [pathStdAnalyticTorsion_def, analyticTorsion_def, ← logPathStdAnalyticTorsion_def,
    logPathStdAnalyticTorsion_cyclicJoinPow hm dir hnt hns hn]
  have hlog_eq : (n : ℝ) * Real.log m - (((n : ℝ) - 1) / 2) * Real.log m +
      (1 / 2 : ℝ) * Real.log n =
      (1 / 2 : ℝ) * Real.log n + (((n : ℝ) + 1) / 2) * Real.log m := by ring
  rw [hlog_eq, Real.exp_add]
  congr 1
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
  · rw [Real.rpow_def_of_pos hm_pos, mul_comm]

/-- Standard Reidemeister torsion of `G^{* n}` for `n ≥ 1`:
`τ(G^{* n}) = √n * m^((n + 1) / 2)`. -/
theorem pathStdReidemeisterTorsion_cyclicJoinPow {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {n : ℕ} (hn : 1 ≤ n) :
    pathStdReidemeisterTorsion ((digraphJoinPow (cyclicDigraph m dir) n).pathComplex
      (digraphJoinPow_isLoopless (isLoopless_cyclicDigraph (by omega) dir) n)) =
      Real.sqrt n * (m : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cyclicJoinPow hm dir hnt hns n),
    pathStdAnalyticTorsion_cyclicJoinPow hm dir hnt hns hn]

end CyclicJoinPow

end Papers.arxiv_2012_07302

end
