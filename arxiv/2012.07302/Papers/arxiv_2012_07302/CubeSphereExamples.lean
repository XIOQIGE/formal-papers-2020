module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302 (v1),
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07302.BasicExamples
public import Papers.arxiv_2012_07302.ProductTorsion
public import Papers.arxiv_2012_07302.JoinTorsion

import Mathlib.Data.Nat.Choose.Basic

/-!
# Cube, Simplex, and Sphere Digraph Torsion Examples

Computes `∂`-invariant chain dimensions, path homology dimensions, Euler characteristics, and
normalized and standard analytic and Reidemeister torsions for the `n`-dimensional digraph cube
`I^{□ n}`, the `(n - 1)`-dimensional digraph simplex `O^{* n}`, and the `(n - 1)`-dimensional
digraph sphere `D^{* n}`, under standard Lean axioms.

## Main declarations

* Cube `I^{□ n}` (Example 4.6): `hasBoundedInvariant_cubeDigraph`, `eulerChar_cubeDigraph`,
  `logPathNormAnalyticTorsion_cubeDigraph`, `pathNormAnalyticTorsion_cubeDigraph`,
  `pathNormReidemeisterTorsion_cubeDigraph`, `finrank_invariantSubmodule_cubeDigraph`,
  `finrank_homology_cubeDigraph`, `pathStdAnalyticTorsion_cubeDigraph`,
  `pathStdReidemeisterTorsion_cubeDigraph`, and concrete values for `n = 2, 3, 4`.
* Simplex `O^{* n}` (Example 5.10): `hasBoundedInvariant_simplexDigraph`,
  `pathStdAnalyticTorsion_simplexDigraph`, `pathStdAnalyticTorsion_simplexDigraph_three`,
  `pathStdReidemeisterTorsion_simplexDigraph`, `pathStdReidemeisterTorsion_simplexDigraph_three`.
* Sphere `D^{* n}` (Example 5.11): `hasBoundedInvariant_sphereDigraph`,
  `logPathStdAnalyticTorsion_sphereDigraph`, `pathStdAnalyticTorsion_sphereDigraph`,
  `pathStdReidemeisterTorsion_sphereDigraph`, and concrete values for `n = 2, 3`.

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 4.4: Example 4.6 (`\label{ExIn}`, Fig. `pic9`).
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 5.4: Example 5.10 (`\label{ExSim}`, Fig. `pic11`)
  and Example 5.11 (`\label{Exsphere}`, Fig. `pic13`).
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

section CubeDigraph

private theorem hasBoundedInvariant_intervalDigraph :
    (intervalDigraph.pathComplex isLoopless_intervalDigraph).HasBoundedInvariant ℝ := by
  rw [pathComplex_congr intervalDigraph_def isLoopless_intervalDigraph
    (isLoopless_lineDigraph 2 (fun _ ↦ true))]
  exact hasBoundedInvariant_lineDigraph (m := 2) (fun _ ↦ true)

/-- The `n`-dimensional digraph cube `I^{□ n}` has bounded `∂`-invariant chains over `ℝ`. -/
theorem hasBoundedInvariant_cubeDigraph (n : ℕ) :
    ((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)).HasBoundedInvariant ℝ := by
  cases n with
  | zero =>
    rw [pathComplex_congr (digraphBoxPow_zero intervalDigraph)
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 0) Digraph.isLoopless_bot]
    exact hasBoundedInvariant_edgelessDigraph (iterProdVertex (Fin 2) 0)
  | succ k =>
    rw [digraphBoxPow_pathComplex isLoopless_intervalDigraph (Nat.succ_pos k)]
    exact hasBoundedInvariant_boxPow hasBoundedInvariant_intervalDigraph (k + 1)

/-- The Euler characteristic of the `n`-dimensional digraph cube `I^{□ n}` equals `1`. -/
theorem eulerChar_cubeDigraph (n : ℕ) :
    (((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)).chainComplex ℝ).eulerChar = 1 := by
  cases n with
  | zero =>
    rw [pathComplex_congr (digraphBoxPow_zero intervalDigraph)
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 0) Digraph.isLoopless_bot,
      eulerChar_edgelessDigraph (iterProdVertex (Fin 2) 0)]
    simp
  | succ k =>
    rw [digraphBoxPow_pathComplex isLoopless_intervalDigraph (Nat.succ_pos k),
      eulerChar_boxPow _ hasBoundedInvariant_intervalDigraph (k + 1),
      eulerChar_intervalDigraph, one_pow]

/-- Logarithmic normalized analytic torsion of the `n`-dimensional digraph cube `I^{□ n}` equals
`n * log √2`. -/
theorem logPathNormAnalyticTorsion_cubeDigraph (n : ℕ) (hn : 1 ≤ n) :
    logPathNormAnalyticTorsion ((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)) =
      (n : ℝ) * Real.log (Real.sqrt 2) := by
  rw [logPathNormAnalyticTorsion_digraphBoxPow intervalDigraph isLoopless_intervalDigraph
      hasBoundedInvariant_intervalDigraph hn,
    eulerChar_intervalDigraph, Int.cast_one, one_pow, mul_one, ← log_pathNormAnalyticTorsion,
    pathNormAnalyticTorsion_intervalDigraph]

/-- Normalized analytic torsion of the `n`-dimensional digraph cube `I^{□ n}` equals `2^(n/2)`. -/
theorem pathNormAnalyticTorsion_cubeDigraph (n : ℕ) (hn : 1 ≤ n) :
    pathNormAnalyticTorsion ((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [pathNormAnalyticTorsion_digraphBoxPow intervalDigraph isLoopless_intervalDigraph
      hasBoundedInvariant_intervalDigraph hn,
    pathNormAnalyticTorsion_intervalDigraph, eulerChar_intervalDigraph, one_pow, mul_one,
    zpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- Normalized Reidemeister torsion of the `n`-dimensional digraph cube `I^{□ n}` equals
`2^(n/2)`. -/
theorem pathNormReidemeisterTorsion_cubeDigraph (n : ℕ) (hn : 1 ≤ n) :
    pathNormReidemeisterTorsion ((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [pathNormReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cubeDigraph n),
    pathNormAnalyticTorsion_cubeDigraph n hn]

private theorem finrank_invariantSubmodule_boxPow_interval (n : ℕ) (hn : 1 ≤ n) :
    ∀ p : ℕ, Module.finrank ℝ
      ((boxPow (intervalDigraph.pathComplex isLoopless_intervalDigraph) n).invariantSubmodule ℝ p) =
      if p ≤ n then 2 ^ (n - p) * n.choose p else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one =>
    intro p
    rw [boxPow_one_finrank_invariant]
    match p with
    | 0 => simpa using finrank_invariantSubmodule_intervalDigraph_zero
    | 1 => simpa using finrank_invariantSubmodule_intervalDigraph_one
    | k + 2 =>
      rw [ite_eq_right_iff.mpr (by omega)]
      exact finrank_invariantSubmodule_intervalDigraph_of_two_le (by omega)
  | more k _ ih =>
    intro r
    rw [boxPow_succ_succ_finrank_invariant, finrank_invariantSubmodule_boxProd]
    have ih' := ih (by omega : 1 ≤ k + 1)
    cases r with
    | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero, ih' 0,
        finrank_invariantSubmodule_intervalDigraph_zero]
      simp [pow_succ]
    | succ m =>
      have hsub : Finset.range (m + 2) =
          insert (m + 1) (insert m (Finset.range m)) := by
        rw [Finset.range_add_one, Finset.range_add_one]
      have hm1 : m + 1 ∉ insert m (Finset.range m) := by simp
      have hm0 : m ∉ Finset.range m := by simp
      have hrest : ∑ p ∈ Finset.range m,
          Module.finrank ℝ
            ((boxPow (intervalDigraph.pathComplex isLoopless_intervalDigraph)
                (k + 1)).invariantSubmodule ℝ p) *
          Module.finrank ℝ
            ((intervalDigraph.pathComplex isLoopless_intervalDigraph).invariantSubmodule
              ℝ (m + 1 - p)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hp_lt : p < m := Finset.mem_range.mp hp
          rw [finrank_invariantSubmodule_intervalDigraph_of_two_le (by omega), mul_zero]
      rw [hsub, Finset.sum_insert hm1, Finset.sum_insert hm0, hrest, add_zero,
        Nat.sub_self, show m + 1 - m = 1 by omega,
        finrank_invariantSubmodule_intervalDigraph_zero,
        finrank_invariantSubmodule_intervalDigraph_one, mul_one, ih' (m + 1), ih' m]
      by_cases hle1 : m + 1 ≤ k + 1
      · have hle0 : m ≤ k + 1 := by omega
        have hle2 : m + 1 ≤ k + 2 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h)]
        have hexp : k + 1 - (m + 1) + 1 = k + 2 - (m + 1) := by omega
        have hexp0 : k + 1 - m = k + 2 - (m + 1) := by omega
        rw [hexp0, mul_right_comm, ← pow_succ, hexp, ← mul_add]
        conv_rhs => rw [Nat.choose_succ_succ (k + 1) m]
        ring
      · by_cases hle0 : m ≤ k + 1
        · have hm_eq : m = k + 1 := by omega
          subst hm_eq
          simp [Nat.choose_self]
        · have hgt2 : ¬ (m + 1 ≤ k + 2) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hle0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hgt2), zero_mul, zero_add]

/-- Dimension of the `∂`-invariant chain space `Ω_p(I^{□ n})` of the `n`-dimensional cube:
`dim Ω_p(I^{□ n}) = 2^(n - p) * C(n, p)` for `p ≤ n` and `0` for `p > n`. -/
theorem finrank_invariantSubmodule_cubeDigraph (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    Module.finrank ℝ (((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)).invariantSubmodule ℝ p) =
      if p ≤ n then 2 ^ (n - p) * n.choose p else 0 := by
  rw [digraphBoxPow_pathComplex isLoopless_intervalDigraph hn]
  exact finrank_invariantSubmodule_boxPow_interval n hn p

private theorem finrank_homology_boxPow_interval (n : ℕ) (hn : 1 ≤ n) :
    ∀ p : ℕ, Module.finrank ℝ
      ((boxPow (intervalDigraph.pathComplex isLoopless_intervalDigraph) n).pathHomology ℝ p) =
      if p = 0 then 1 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one =>
    intro p
    rw [boxPow_one_finrank_homology]
    cases p with
    | zero => simpa using finrank_homology_intervalDigraph_zero
    | succ k =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
      exact finrank_homology_intervalDigraph_of_one_le (Nat.succ_pos k)
  | more k _ ih =>
    intro r
    rw [boxPow_succ_succ_finrank_homology, finrank_pathHomology_boxProd]
    have ih' := ih (by omega : 1 ≤ k + 1)
    rw [Finset.sum_eq_single 0]
    · rw [ih' 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, Nat.sub_zero]
      cases r with
      | zero => simpa using finrank_homology_intervalDigraph_zero
      | succ m =>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
        exact finrank_homology_intervalDigraph_of_one_le (Nat.succ_pos m)
    · intro p _ hp0
      rw [ih' p, ite_eq_right_iff.mpr (fun h ↦ absurd h hp0), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h

/-- Path homology dimension of the `n`-dimensional digraph cube `I^{□ n}`:
`dim H_0(I^{□ n}) = 1` and `dim H_p(I^{□ n}) = 0` for `p ≥ 1`. -/
theorem finrank_homology_cubeDigraph (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    Module.finrank ℝ (((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)).pathHomology ℝ p) =
      if p = 0 then 1 else 0 := by
  rw [digraphBoxPow_pathComplex isLoopless_intervalDigraph hn]
  exact finrank_homology_boxPow_interval n hn p

/-- Standard analytic torsion of the `n`-dimensional digraph cube `I^{□ n}` for `n ≥ 1`. -/
theorem pathStdAnalyticTorsion_cubeDigraph (n : ℕ) (hn : 1 ≤ n) :
    pathStdAnalyticTorsion ((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * ∏ p ∈ Finset.Icc 2 n,
        (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) * (n.choose p : ℝ)) := by
  let P := (digraphBoxPow intervalDigraph n).pathComplex
    (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)
  have hN : ∀ p > n, Subsingleton (P.invariantSubmodule ℝ p) := fun p hp ↦
    Module.finrank_zero_iff.mp <| by
      rw [finrank_invariantSubmodule_cubeDigraph n hn p,
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
  change pathStdAnalyticTorsion P = _
  rw [pathStdAnalyticTorsion_eq_norm_mul_prod P n hN, pathNormAnalyticTorsion_cubeDigraph n hn]
  congr 1
  have hsub : Finset.Icc 2 n ⊆ Finset.range (n + 1) := fun p hp ↦ by
    rw [Finset.mem_Icc] at hp
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
    rw [show Module.finrank ℝ (P.invariantSubmodule ℝ p) = 2 ^ (n - p) * n.choose p by
          rw [finrank_invariantSubmodule_cubeDigraph n hn p,
            ite_eq_left_iff.mpr (fun h ↦ absurd hpn h)],
      show Module.finrank ℝ (P.pathHomology ℝ p) = 0 by
          rw [finrank_homology_cubeDigraph n hn p,
            ite_eq_right_iff.mpr (fun h ↦ by omega)]]
    push_cast
    ring_nf
  · intro p hp hpnot
    rw [Finset.mem_range] at hp
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hpnot
    have hp_lt : p < 2 := hpnot.resolve_right (by omega)
    interval_cases p <;> simp

/-- Standard Reidemeister torsion of the `n`-dimensional digraph cube `I^{□ n}` for `n ≥ 1`. -/
theorem pathStdReidemeisterTorsion_cubeDigraph (n : ℕ) (hn : 1 ≤ n) :
    pathStdReidemeisterTorsion ((digraphBoxPow intervalDigraph n).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph n)) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * ∏ p ∈ Finset.Icc 2 n,
        (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ p * (2 : ℝ) ^ (n - p) * (n.choose p : ℝ)) := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cubeDigraph n),
    pathStdAnalyticTorsion_cubeDigraph n hn]

/-- Standard analytic torsion of the square `I^{□ 2}` equals `2 √2`. -/
theorem pathStdAnalyticTorsion_cubeDigraph_two :
    pathStdAnalyticTorsion ((digraphBoxPow intervalDigraph 2).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 2)) = 2 * Real.sqrt 2 := by
  rw [pathStdAnalyticTorsion_cubeDigraph 2 (by decide), Finset.Icc_self, Finset.prod_singleton,
    Real.sqrt_eq_rpow]
  norm_num

/-- Standard Reidemeister torsion of the square `I^{□ 2}` equals `2 √2`. -/
theorem pathStdReidemeisterTorsion_cubeDigraph_two :
    pathStdReidemeisterTorsion ((digraphBoxPow intervalDigraph 2).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 2)) = 2 * Real.sqrt 2 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cubeDigraph 2),
    pathStdAnalyticTorsion_cubeDigraph_two]

/-- Standard analytic torsion of the `3`-cube `I^{□ 3}` equals `(16 / 3) √3`. -/
theorem pathStdAnalyticTorsion_cubeDigraph_three :
    pathStdAnalyticTorsion ((digraphBoxPow intervalDigraph 3).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 3)) = (16 / 3 : ℝ) * Real.sqrt 3 := by
  rw [pathStdAnalyticTorsion_cubeDigraph 3 (by decide),
    show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have h6 : (6 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2 * Real.sqrt 3)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6), ← Real.sqrt_eq_rpow,
      show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ 2 * (2 : ℝ) ^ (3 - 2) * (Nat.choose 3 2 : ℝ)) =
      8 := by
    norm_num [Nat.choose]
  have hpow6 : (Nat.factorial 3 : ℝ) ^
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ 3 * (2 : ℝ) ^ (3 - 3) * (Nat.choose 3 3 : ℝ)) =
      (Real.sqrt 2 * Real.sqrt 3)⁻¹ := by
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    have hexp : (1 / 2 : ℝ) * (-1 : ℝ) ^ 3 * (2 : ℝ) ^ (3 - 3) * (Nat.choose 3 3 : ℝ) =
        -(1 / 2 : ℝ) := by norm_num [Nat.choose]
    rw [hfac, hexp, h6]
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac2, hpow2, hpow6, show ((3 : ℕ) : ℝ) / 2 = (3 : ℝ) / 2 by norm_num, h2_32]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hs3]
  linarith

/-- Standard Reidemeister torsion of the `3`-cube `I^{□ 3}` equals `(16 / 3) √3`. -/
theorem pathStdReidemeisterTorsion_cubeDigraph_three :
    pathStdReidemeisterTorsion ((digraphBoxPow intervalDigraph 3).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 3)) = (16 / 3 : ℝ) * Real.sqrt 3 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cubeDigraph 3),
    pathStdAnalyticTorsion_cubeDigraph_three]

/-- Standard analytic torsion of the `4`-cube `I^{□ 4}` equals `(2048 / 81) √6`. -/
theorem pathStdAnalyticTorsion_cubeDigraph_four :
    pathStdAnalyticTorsion ((digraphBoxPow intervalDigraph 4).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 4)) =
      (2048 / 81 : ℝ) * Real.sqrt 6 := by
  rw [pathStdAnalyticTorsion_cubeDigraph 4 (by decide),
    show Finset.Icc 2 4 = {2, 3, 4} by decide,
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.prod_pair (by decide : (3 : ℕ) ≠ 4)]
  have h24 : (Nat.factorial 4 : ℝ) ^
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 - 4) * (Nat.choose 4 4 : ℝ)) =
      2 * Real.sqrt 6 := by
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have hexp : (1 / 2 : ℝ) * (-1 : ℝ) ^ 4 * (2 : ℝ) ^ (4 - 4) * (Nat.choose 4 4 : ℝ) =
        (1 / 2 : ℝ) := by norm_num [Nat.choose]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfac, hexp, ← Real.sqrt_eq_rpow, show (24 : ℝ) = 4 * 6 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hpow2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ 2 * (2 : ℝ) ^ (4 - 2) * (Nat.choose 4 2 : ℝ)) =
      4096 := by
    have hexp : (1 / 2 : ℝ) * (-1 : ℝ) ^ 2 * (2 : ℝ) ^ (4 - 2) * (Nat.choose 4 2 : ℝ) =
        (12 : ℕ) := by norm_num [Nat.choose]
    rw [hexp, Real.rpow_natCast]; norm_num
  have hpow3 : (6 : ℝ) ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ 3 * (2 : ℝ) ^ (4 - 3) * (Nat.choose 4 3 : ℝ)) =
      (1 / 1296 : ℝ) := by
    have hexp : (1 / 2 : ℝ) * (-1 : ℝ) ^ 3 * (2 : ℝ) ^ (4 - 3) * (Nat.choose 4 3 : ℝ) =
        (-4 : ℤ) := by norm_num [Nat.choose]
    rw [hexp, Real.rpow_intCast]; norm_num
  rw [h24, hfac2, hfac3, hpow2, hpow3]
  have h4 : (2 : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = 4 := by
    rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h4]
  ring

/-- Standard Reidemeister torsion of the `4`-cube `I^{□ 4}` equals `(2048 / 81) √6`. -/
theorem pathStdReidemeisterTorsion_cubeDigraph_four :
    pathStdReidemeisterTorsion ((digraphBoxPow intervalDigraph 4).pathComplex
      (digraphBoxPow_isLoopless isLoopless_intervalDigraph 4)) =
      (2048 / 81 : ℝ) * Real.sqrt 6 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_cubeDigraph 4),
    pathStdAnalyticTorsion_cubeDigraph_four]

end CubeDigraph

section SimplexDigraph

private theorem hasBoundedInvariant_pointDigraph :
    (pointDigraph.pathComplex isLoopless_pointDigraph).HasBoundedInvariant ℝ := by
  rw [pathComplex_congr pointDigraph_def isLoopless_pointDigraph Digraph.isLoopless_bot]
  exact hasBoundedInvariant_edgelessDigraph (Fin 1)

/-- The `(n - 1)`-dimensional digraph simplex `O^{* n}` has bounded `∂`-invariant chains over
`ℝ`. -/
theorem hasBoundedInvariant_simplexDigraph (n : ℕ) :
    ((digraphJoinPow pointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_pointDigraph n)).HasBoundedInvariant ℝ := by
  cases n with
  | zero =>
    rw [pathComplex_congr (digraphJoinPow_zero pointDigraph)
      (digraphJoinPow_isLoopless isLoopless_pointDigraph 0) Digraph.isLoopless_bot]
    exact hasBoundedInvariant_edgelessDigraph (iterJoinVertex (Fin 1) 0)
  | succ k =>
    rw [digraphJoinPow_pathComplex isLoopless_pointDigraph (Nat.succ_pos k)]
    exact hasBoundedInvariant_joinPow hasBoundedInvariant_pointDigraph (k + 1)

/-- Standard analytic torsion of the `(n - 1)`-dimensional digraph simplex `O^{* n}` equals `√n`
for every `n ≥ 1`. -/
theorem pathStdAnalyticTorsion_simplexDigraph {n : ℕ} (hn : 1 ≤ n) :
    pathStdAnalyticTorsion ((digraphJoinPow pointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_pointDigraph n)) = Real.sqrt n := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : pathStdAnalyticTorsion ((digraphJoinPow pointDigraph 1).pathComplex
        (digraphJoinPow_isLoopless isLoopless_pointDigraph 1)) =
        pathStdAnalyticTorsion (pointDigraph.pathComplex isLoopless_pointDigraph) := by
      have h := digraphJoinPow_pathComplex isLoopless_pointDigraph (n := 1) le_rfl
      rw [joinPow_one] at h
      exact congrArg (fun Q : PathComplex (Fin 1) ↦ pathStdAnalyticTorsion Q) h
    rw [h1, pathStdAnalyticTorsion_pointDigraph]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    rw [pathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_one pointDigraph
      isLoopless_pointDigraph hasBoundedInvariant_pointDigraph eulerChar_pointDigraph hn2]
    simp

/-- Standard analytic torsion of the triangle simplex `O^{* 3}` equals `√3`. -/
theorem pathStdAnalyticTorsion_simplexDigraph_three :
    pathStdAnalyticTorsion ((digraphJoinPow pointDigraph 3).pathComplex
      (digraphJoinPow_isLoopless isLoopless_pointDigraph 3)) = Real.sqrt 3 := by
  simpa using pathStdAnalyticTorsion_simplexDigraph (n := 3) (by decide)

/-- Standard Reidemeister torsion of the `(n - 1)`-dimensional digraph simplex `O^{* n}` equals
`√n` for every `n ≥ 1`. -/
theorem pathStdReidemeisterTorsion_simplexDigraph {n : ℕ} (hn : 1 ≤ n) :
    pathStdReidemeisterTorsion ((digraphJoinPow pointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_pointDigraph n)) = Real.sqrt n := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_simplexDigraph n),
    pathStdAnalyticTorsion_simplexDigraph hn]

/-- Standard Reidemeister torsion of the triangle simplex `O^{* 3}` equals `√3`. -/
theorem pathStdReidemeisterTorsion_simplexDigraph_three :
    pathStdReidemeisterTorsion ((digraphJoinPow pointDigraph 3).pathComplex
      (digraphJoinPow_isLoopless isLoopless_pointDigraph 3)) = Real.sqrt 3 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_simplexDigraph 3),
    pathStdAnalyticTorsion_simplexDigraph_three]

end SimplexDigraph

section SphereDigraph

private theorem hasBoundedInvariant_twoPointDigraph :
    (twoPointDigraph.pathComplex isLoopless_twoPointDigraph).HasBoundedInvariant ℝ := by
  rw [pathComplex_congr twoPointDigraph_def isLoopless_twoPointDigraph Digraph.isLoopless_bot]
  exact hasBoundedInvariant_edgelessDigraph (Fin 2)

/-- The `(n - 1)`-dimensional digraph sphere `D^{* n}` has bounded `∂`-invariant chains over
`ℝ`. -/
theorem hasBoundedInvariant_sphereDigraph (n : ℕ) :
    ((digraphJoinPow twoPointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph n)).HasBoundedInvariant ℝ := by
  cases n with
  | zero =>
    rw [pathComplex_congr (digraphJoinPow_zero twoPointDigraph)
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph 0) Digraph.isLoopless_bot]
    exact hasBoundedInvariant_edgelessDigraph (iterJoinVertex (Fin 2) 0)
  | succ k =>
    rw [digraphJoinPow_pathComplex isLoopless_twoPointDigraph (Nat.succ_pos k)]
    exact hasBoundedInvariant_joinPow hasBoundedInvariant_twoPointDigraph (k + 1)

/-- Logarithmic standard analytic torsion of the `(n - 1)`-dimensional digraph sphere `D^{* n}`
for `n ≥ 1`. -/
theorem logPathStdAnalyticTorsion_sphereDigraph {n : ℕ} (hn : 1 ≤ n) :
    logPathStdAnalyticTorsion ((digraphJoinPow twoPointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph n)) =
      ((1 + (n : ℝ) * (-1 : ℝ) ^ n) / 2) * Real.log 2 + (1 / 2 : ℝ) * Real.log n := by
  rw [logPathStdAnalyticTorsion_digraphJoinPow_of_eulerChar_eq_two twoPointDigraph
    isLoopless_twoPointDigraph hasBoundedInvariant_twoPointDigraph eulerChar_twoPointDigraph hn]
  have hlogD : logPathStdAnalyticTorsion
      (twoPointDigraph.pathComplex isLoopless_twoPointDigraph) = 0 := by
    rw [← log_pathStdAnalyticTorsion, pathStdAnalyticTorsion_twoPointDigraph, Real.log_one]
  rw [hlogD]
  simp

/-- Standard analytic torsion of the `(n - 1)`-dimensional digraph sphere `D^{* n}` for `n ≥ 1`.
-/
theorem pathStdAnalyticTorsion_sphereDigraph {n : ℕ} (hn : 1 ≤ n) :
    pathStdAnalyticTorsion ((digraphJoinPow twoPointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph n)) =
      Real.sqrt n * (2 : ℝ) ^ ((1 + (n : ℝ) * (-1 : ℝ) ^ n) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [pathStdAnalyticTorsion_def, analyticTorsion_def, ← logPathStdAnalyticTorsion_def,
    logPathStdAnalyticTorsion_sphereDigraph hn, Real.exp_add, mul_comm (Real.exp _)]
  congr 1
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- Standard analytic torsion of the quadrilateral `D^{* 2}` equals `4`. -/
theorem pathStdAnalyticTorsion_sphereDigraph_two :
    pathStdAnalyticTorsion ((digraphJoinPow twoPointDigraph 2).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph 2)) = 4 := by
  rw [pathStdAnalyticTorsion_sphereDigraph (n := 2) (by decide), Real.sqrt_eq_rpow,
    show ((1 + ((2 : ℕ) : ℝ) * (-1 : ℝ) ^ 2) / 2) = (3 / 2 : ℝ) by norm_num,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (1 / 2 : ℝ) + (3 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Standard analytic torsion of the octahedron `D^{* 3}` equals `√3 / 2`. -/
theorem pathStdAnalyticTorsion_sphereDigraph_three :
    pathStdAnalyticTorsion ((digraphJoinPow twoPointDigraph 3).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph 3)) = Real.sqrt 3 / 2 := by
  rw [pathStdAnalyticTorsion_sphereDigraph (n := 3) (by decide),
    show ((1 + ((3 : ℕ) : ℝ) * (-1 : ℝ) ^ 3) / 2) = (-1 : ℤ) by norm_num,
    Real.rpow_intCast]
  norm_num
  ring

/-- Standard Reidemeister torsion of the `(n - 1)`-dimensional digraph sphere `D^{* n}` for
`n ≥ 1`. -/
theorem pathStdReidemeisterTorsion_sphereDigraph {n : ℕ} (hn : 1 ≤ n) :
    pathStdReidemeisterTorsion ((digraphJoinPow twoPointDigraph n).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph n)) =
      Real.sqrt n * (2 : ℝ) ^ ((1 + (n : ℝ) * (-1 : ℝ) ^ n) / 2) := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_sphereDigraph n),
    pathStdAnalyticTorsion_sphereDigraph hn]

/-- Standard Reidemeister torsion of the quadrilateral `D^{* 2}` equals `4`. -/
theorem pathStdReidemeisterTorsion_sphereDigraph_two :
    pathStdReidemeisterTorsion ((digraphJoinPow twoPointDigraph 2).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph 2)) = 4 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_sphereDigraph 2),
    pathStdAnalyticTorsion_sphereDigraph_two]

/-- Standard Reidemeister torsion of the octahedron `D^{* 3}` equals `√3 / 2`. -/
theorem pathStdReidemeisterTorsion_sphereDigraph_three :
    pathStdReidemeisterTorsion ((digraphJoinPow twoPointDigraph 3).pathComplex
      (digraphJoinPow_isLoopless isLoopless_twoPointDigraph 3)) = Real.sqrt 3 / 2 := by
  rw [pathStdReidemeisterTorsion_eq_analytic (hasBoundedInvariant_sphereDigraph 3),
    pathStdAnalyticTorsion_sphereDigraph_three]

end SphereDigraph

end Papers.arxiv_2012_07302

end
