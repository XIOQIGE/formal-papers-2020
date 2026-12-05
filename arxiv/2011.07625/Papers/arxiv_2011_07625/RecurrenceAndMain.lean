module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Two Quick Proofs of a Catalan Lemma Needed by Lisa
Sauermann and Yuval Wigderson", arXiv:2011.07625v1 (2020-11-15), https://arxiv.org/abs/2011.07625.
Original paper copyright (c) 2020 Shalosh B. Ekhad and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2011_07625.AlgebraicAndGosper
public import Papers.arxiv_2011_07625.LeafBinaryTree
public import Papers.arxiv_2011_07625.LeafTreeInvolution
public import Papers.arxiv_2011_07625.ZeilbergerIdentity3

import Mathlib.Algebra.BigOperators.Fin

/-!
# Alternating Composition Recurrence and Main Catalan Identities

This module formalizes the composition sum `A(l, m)` and the proofs of identities `(2')` and
`(2)` via recurrence reduction to `(3)`, together with the `s = 0` counterexample and sharp iff
characterization for `(1)` and concrete intended-domain witnesses, from Shalosh B. Ekhad and Doron
Zeilberger, *Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson*
(`arXiv:2011.07625v1`, 2020-11-15).

## Main declarations

- **Alternating composition sums `A(l, m)`**:
  `Papers.«arxiv-2011.07625».altCompositionTerm`,
  `Papers.«arxiv-2011.07625».altCompositionSum`,
  `Papers.«arxiv-2011.07625».altCompositionNatTerm`,
  `Papers.«arxiv-2011.07625».altCompositionSumNat`,
  `Papers.«arxiv-2011.07625».altCompositionSum_eq_sum_composition`,
  `Papers.«arxiv-2011.07625».altCompositionSumNat_eq_altCompositionSum`,
  `Papers.«arxiv-2011.07625».altCompositionNatTerm_composition_eq_prod_fin`.
- **Tail recurrence and equivalence with `(3)`**:
  `Papers.«arxiv-2011.07625».altCompositionSum_rec`,
  `Papers.«arxiv-2011.07625».altCompositionSumNat_rec`,
  `Papers.«arxiv-2011.07625».catalan_recurrence_iff_identity3`,
  `Papers.«arxiv-2011.07625».catalan_recurrence_iff_identity3_nat`,
  `Papers.«arxiv-2011.07625».neg_one_pow_succ_mul_catalan_rec`,
  `Papers.«arxiv-2011.07625».neg_one_pow_succ_mul_catalan_rec_nat`.
- **Main identities `(2')` and `(2)`**:
  `Papers.«arxiv-2011.07625».catalan_composition_identity2'_int`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2'_nat`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2'_of_involution`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2_int`.
- **Erratum verification and intended-domain witnesses**:
  `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_zero_iff`,
  `Papers.«arxiv-2011.07625».identity1_counterexample_zero`,
  `Papers.«arxiv-2011.07625».dzToggle_fixed_point_zero`,
  `Papers.«arxiv-2011.07625».ekhadZeilberger_witnesses`.

## Source correspondence

- `main.tex`, lines 40–44 (`(1)`):
  `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_zero_iff`,
  `Papers.«arxiv-2011.07625».identity1_counterexample_zero`,
  `Papers.«arxiv-2011.07625».dzToggle_fixed_point_zero`.
- `main.tex`, lines 65–76 (`(2)`):
  `Papers.«arxiv-2011.07625».catalan_composition_identity2`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2_int`,
  `Papers.«arxiv-2011.07625».altCompositionNatTerm_composition_eq_prod_fin`.
- `main.tex`, lines 78–103 (`(2')`, recurrence for `A(l, m)`, and reduction to `(3)`):
  `Papers.«arxiv-2011.07625».altCompositionSum`,
  `Papers.«arxiv-2011.07625».altCompositionSumNat`,
  `Papers.«arxiv-2011.07625».altCompositionSum_rec`,
  `Papers.«arxiv-2011.07625».altCompositionSumNat_rec`,
  `Papers.«arxiv-2011.07625».catalan_recurrence_iff_identity3`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2'_int`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2'_nat`,
  `Papers.«arxiv-2011.07625».catalan_composition_identity2'_of_involution`.

## Formalization notes

- `main.tex`, lines 40–43 omits `s ≥ 1` in `(1)`:
  `Papers.«arxiv-2011.07625».identity1_counterexample_zero` exhibits the value `1 ≠ 0` at `s = 0`
  (`Papers.«arxiv-2011.07625».dzToggle_fixed_point_zero` exhibits the fixed point
  `LeafBinaryTree.leaf 1`), and `Papers.«arxiv-2011.07625».catalan_choose_alt_sum_eq_zero_iff`
  establishes vanishing if and only if `1 ≤ s`.
-/

@[expose] public section

namespace Papers.arxiv_2011_07625

open Combinatorics Finset

/-! ### 1. Alternating composition summands and `A(l, m)` -/

/-- The signed generalized binomial product attached to a composition list `K : List ℕ` at upper
parameter `l : ℤ`: `(-1)^t * Ring.choose (l - m₁) (m₁ - 1) * ∏_{j≥2} Ring.choose (l - m_j) m_j`.
Defaults to `1` on the empty list `[]`. -/
def altCompositionTerm (l : ℤ) : List ℕ → ℤ
  | [] => 1
  | m₁ :: rest =>
    (-1 : ℤ) ^ (rest.length + 1) * Ring.choose (l - (m₁ : ℤ)) (m₁ - 1) *
      (rest.map fun (k : ℕ) ↦ Ring.choose (l - (k : ℤ)) k).prod

@[simp]
theorem altCompositionTerm_nil (l : ℤ) : altCompositionTerm l [] = 1 := rfl

@[simp]
theorem altCompositionTerm_cons (l : ℤ) (m₁ : ℕ) (rest : List ℕ) :
    altCompositionTerm l (m₁ :: rest) =
      (-1 : ℤ) ^ (rest.length + 1) * Ring.choose (l - (m₁ : ℤ)) (m₁ - 1) *
        (rest.map fun (k : ℕ) ↦ Ring.choose (l - (k : ℤ)) k).prod :=
  rfl

/-- Evaluation of `altCompositionTerm` on a one-part composition `[m]`. -/
theorem altCompositionTerm_singleton (l : ℤ) (m : ℕ) :
    altCompositionTerm l [m] = -Ring.choose (l - (m : ℤ)) (m - 1) := by
  simp [altCompositionTerm]

/-- Appending a part `k` to a nonempty composition `L` multiplies `altCompositionTerm l L` by
`-Ring.choose (l - k) k`. -/
theorem altCompositionTerm_concat (l : ℤ) {L : List ℕ} (hL : L ≠ []) (k : ℕ) :
    altCompositionTerm l (L.concat k) = -Ring.choose (l - (k : ℤ)) k * altCompositionTerm l L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons m₁ rest =>
    simp only [List.concat_eq_append, List.cons_append, altCompositionTerm_cons,
      List.length_append, List.length_singleton, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, pow_succ]
    ring

/-- The alternating generalized-binomial composition sum `A(l, m)` over all positive integer
compositions of `m` (`posCompositions m`), with parameter `l : ℤ`. -/
def altCompositionSum (l : ℤ) (m : ℕ) : ℤ :=
  ∑ K ∈ posCompositions m, altCompositionTerm l K

/-- Unfolding lemma for `altCompositionSum`. -/
theorem altCompositionSum_def (l : ℤ) (m : ℕ) :
    altCompositionSum l m = ∑ K ∈ posCompositions m, altCompositionTerm l K :=
  rfl

@[simp]
theorem altCompositionSum_zero (l : ℤ) : altCompositionSum l 0 = 1 := by
  simp [altCompositionSum]

@[simp]
theorem altCompositionSum_one (l : ℤ) : altCompositionSum l 1 = -1 := by
  simp [altCompositionSum, posCompositions_one]

/-- Natural-number `Nat.choose` form of the composition summand attached to `K : List ℕ` for
natural parameter `l : ℕ`. -/
def altCompositionNatTerm (l : ℕ) : List ℕ → ℤ
  | [] => 1
  | m₁ :: rest =>
    (-1 : ℤ) ^ (rest.length + 1) * ((l - m₁).choose (m₁ - 1) : ℤ) *
      (rest.map fun k ↦ ((l - k).choose k : ℤ)).prod

@[simp]
theorem altCompositionNatTerm_nil (l : ℕ) : altCompositionNatTerm l [] = 1 := rfl

@[simp]
theorem altCompositionNatTerm_cons (l m₁ : ℕ) (rest : List ℕ) :
    altCompositionNatTerm l (m₁ :: rest) =
      (-1 : ℤ) ^ (rest.length + 1) * ((l - m₁).choose (m₁ - 1) : ℤ) *
        (rest.map fun k ↦ ((l - k).choose k : ℤ)).prod :=
  rfl

/-- Evaluation of `altCompositionNatTerm` on a one-part composition `[m]`. -/
theorem altCompositionNatTerm_singleton (l m : ℕ) :
    altCompositionNatTerm l [m] = -((l - m).choose (m - 1) : ℤ) := by
  simp [altCompositionNatTerm]

/-- On any list `K` whose entries are all at most `l`, `altCompositionNatTerm l K` agrees with
`altCompositionTerm (l : ℤ) K`. -/
theorem altCompositionNatTerm_eq_altCompositionTerm {l : ℕ} {K : List ℕ}
    (hK : ∀ k ∈ K, k ≤ l) :
    altCompositionNatTerm l K = altCompositionTerm (l : ℤ) K := by
  cases K with
  | nil => rfl
  | cons m₁ rest =>
    have hm₁ : m₁ ≤ l := hK m₁ List.mem_cons_self
    have hsub₁ : ((l : ℤ) - m₁) = ((l - m₁ : ℕ) : ℤ) := by omega
    have hchoose₁ : Ring.choose ((l : ℤ) - m₁) (m₁ - 1) = ((l - m₁).choose (m₁ - 1) : ℤ) := by
      rw [hsub₁, Ring.choose_natCast]
    have hmap : rest.map (fun (k : ℕ) ↦ Ring.choose ((l : ℤ) - (k : ℤ)) k) =
        rest.map (fun k ↦ ((l - k).choose k : ℤ)) := by
      refine List.map_congr_left fun k hk ↦ ?_
      have hk_le : k ≤ l := hK k (List.mem_cons_of_mem m₁ hk)
      have hsubk : ((l : ℤ) - k) = ((l - k : ℕ) : ℤ) := by omega
      rw [hsubk, Ring.choose_natCast]
    simp only [altCompositionNatTerm_cons, altCompositionTerm_cons, hchoose₁, hmap]

/-- The alternating `Nat.choose` composition sum `A(l, m)` directly indexed over Mathlib's
canonical type `Composition m`. -/
def altCompositionSumNat (l m : ℕ) : ℤ :=
  ∑ c : Composition m, altCompositionNatTerm l c.blocks

/-- Unfolding lemma for `altCompositionSumNat`. -/
theorem altCompositionSumNat_def (l m : ℕ) :
    altCompositionSumNat l m = ∑ c : Composition m, altCompositionNatTerm l c.blocks :=
  rfl

/-- `altCompositionSum l m` agrees with summing `altCompositionTerm l c.blocks` over Mathlib's
`Composition m` via `Combinatorics.compositionEquivPosCompositions`. -/
theorem altCompositionSum_eq_sum_composition (l : ℤ) (m : ℕ) :
    altCompositionSum l m = ∑ c : Composition m, altCompositionTerm l c.blocks := by
  rw [altCompositionSum_def]
  symm
  refine Fintype.sum_equiv (compositionEquivPosCompositions m) _
    (fun K ↦ altCompositionTerm l K.1) (fun c ↦ rfl) |>.trans ?_
  exact Finset.sum_coe_sort (posCompositions m) (altCompositionTerm l)

/-- For `m ≤ l`, `altCompositionSumNat l m` coincides with `altCompositionSum (l : ℤ) m`. -/
theorem altCompositionSumNat_eq_altCompositionSum {l m : ℕ} (hml : m ≤ l) :
    altCompositionSumNat l m = altCompositionSum (l : ℤ) m := by
  rw [altCompositionSumNat_def, altCompositionSum_eq_sum_composition]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact altCompositionNatTerm_eq_altCompositionTerm fun k hk ↦ (c.blocks_le hk).trans hml

/-- Explicit `Fin c.length` product expression for `altCompositionNatTerm l c.blocks` on any
composition `c : Composition m` with `1 ≤ m`, matching `(-1)^t * binom(l-m₁, m₁-1) * ∏_{j≥2}`
verbatim. -/
theorem altCompositionNatTerm_composition_eq_prod_fin {l m : ℕ} (hm : 1 ≤ m)
    (c : Composition m) :
    altCompositionNatTerm l c.blocks =
      (-1 : ℤ) ^ c.length *
        ((l - c.blocksFun ⟨0, c.length_pos_of_pos hm⟩).choose
          (c.blocksFun ⟨0, c.length_pos_of_pos hm⟩ - 1) : ℤ) *
        ∏ j : Fin (c.length - 1),
          ((l - c.blocksFun ⟨(j : ℕ) + 1, by omega⟩).choose
            (c.blocksFun ⟨(j : ℕ) + 1, by omega⟩) : ℤ) := by
  have hlen : 0 < c.length := c.length_pos_of_pos hm
  have hblocks : c.blocks =
      c.blocksFun ⟨0, hlen⟩ ::
        List.ofFn (fun j : Fin (c.length - 1) ↦ c.blocksFun ⟨(j : ℕ) + 1, by omega⟩) := by
    have hof : c.blocks = List.ofFn c.blocksFun := c.ofFn_blocksFun.symm
    conv_lhs => rw [hof]
    have hsucc : c.length = (c.length - 1) + 1 := (Nat.sub_add_cancel hlen).symm
    refine List.ext_getElem ?_ ?_
    · rw [List.length_ofFn, List.length_cons, List.length_ofFn]
      omega
    · intro i hi₁ hi₂
      cases i with
      | zero => simp [Composition.blocksFun]
      | succ i =>
        have hi' : i < c.length - 1 := by
          simp only [List.length_cons, List.length_ofFn] at hi₂
          omega
        simp [Composition.blocksFun]
  conv_lhs => rw [hblocks]
  rw [altCompositionNatTerm_cons, List.length_ofFn, Nat.sub_add_cancel hlen, List.map_ofFn,
    List.prod_ofFn]
  rfl

/-! ### 2. Tail recurrence for `A(l, m)` and equivalence with `(3)` -/

/-- Recurrence relation for `altCompositionSum l m` (`1 ≤ m`):
`A(l, m) = -Ring.choose (l - m) (m - 1) -`
`∑ k ∈ Icc 1 (m - 1), Ring.choose (l - k) k * A(l, m - k)`. -/
theorem altCompositionSum_rec (l : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    altCompositionSum l m =
      -Ring.choose (l - m) (m - 1) -
        ∑ k ∈ Finset.Icc 1 (m - 1),
          Ring.choose (l - k) k * altCompositionSum l (m - k) := by
  rw [altCompositionSum_def, sum_posCompositions_concat hm]
  have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hm_not]
  have hlast : ∑ L ∈ posCompositions (m - m), altCompositionTerm l (L.concat m) =
      -Ring.choose (l - m) (m - 1) := by
    rw [Nat.sub_self, posCompositions_zero, Finset.sum_singleton, List.concat_nil,
      altCompositionTerm_singleton]
  have hrest :
      ∑ k ∈ Finset.Icc 1 (m - 1),
          ∑ L ∈ posCompositions (m - k), altCompositionTerm l (L.concat k) =
        -∑ k ∈ Finset.Icc 1 (m - 1),
          Ring.choose (l - k) k * altCompositionSum l (m - k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := by
      have := Finset.mem_Icc.mp hk
      omega
    have hne : ∀ L ∈ posCompositions (m - k), L ≠ [] := by
      intro L hL hnil
      subst hnil
      have hsum := (mem_posCompositions_iff.mp hL).2
      simp only [List.sum_nil] at hsum
      omega
    calc
      ∑ L ∈ posCompositions (m - k), altCompositionTerm l (L.concat k)
          = ∑ L ∈ posCompositions (m - k),
              (-Ring.choose (l - k) k * altCompositionTerm l L) := by
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            exact altCompositionTerm_concat l (hne L hL) k
      _ = -(Ring.choose (l - k) k * altCompositionSum l (m - k)) := by
            rw [altCompositionSum_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun L _ ↦ ?_
            ring
  rw [hlast, hrest]
  ring

/-- Natural-number `Nat.choose` recurrence for `altCompositionSumNat l m` when `1 ≤ m ≤ l`. -/
theorem altCompositionSumNat_rec {l m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) :
    altCompositionSumNat l m =
      -((l - m).choose (m - 1) : ℤ) -
        ∑ k ∈ Finset.Icc 1 (m - 1),
          ((l - k).choose k : ℤ) * altCompositionSumNat l (m - k) := by
  rw [altCompositionSumNat_eq_altCompositionSum hml, altCompositionSum_rec (l : ℤ) hm]
  have hsubm : ((l : ℤ) - m) = ((l - m : ℕ) : ℤ) := by omega
  have hchoosem : Ring.choose ((l : ℤ) - m) (m - 1) = ((l - m).choose (m - 1) : ℤ) := by
    rw [hsubm, Ring.choose_natCast]
  rw [hchoosem]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
  have hkl : k ≤ l := by omega
  have hsubk : ((l : ℤ) - k) = ((l - k : ℕ) : ℤ) := by omega
  rw [hsubk, Ring.choose_natCast, altCompositionSumNat_eq_altCompositionSum (by omega)]

/-- Exact equivalence between `(-1)^n * C_{n - 1}` satisfying the `A(l, ·)` recurrence at
`n = m + 1` and Identity `(3)` at `(l, m)` (using `Ring.choose` over `ℤ`). -/
theorem catalan_recurrence_iff_identity3 (l : ℤ) (m : ℕ) :
    (-1 : ℤ) ^ (m + 1) * (catalan m : ℤ) =
        -Ring.choose (l - ((m + 1 : ℕ) : ℤ)) m -
          ∑ k ∈ Finset.Icc 1 m,
            Ring.choose (l - k) k * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) ↔
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ j * Ring.choose (l - m + j) (m - j) * (catalan j : ℤ) =
          Ring.choose (l - m - 1) m := by
  have hreidx :
      ∑ k ∈ Finset.Icc 1 m,
          Ring.choose (l - k) k * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) =
        -∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ j * Ring.choose (l - m + j) (m - j) * (catalan j : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, by omega⟩,
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun k hk ↦ ?_)
    have hk' := Finset.mem_Icc.mp hk
    have hsub1 : (m : ℤ) - (m - k : ℕ) = k := by omega
    have hsub2 : m - (m - k) = k := by omega
    have hsub3 : l - m + ((m - k : ℕ) : ℤ) = l - k := by omega
    have hexp : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub2, hsub3, hexp, pow_succ]
    ring
  have hrhs_split :
      ∑ j ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ j * Ring.choose (l - m + j) (m - j) * (catalan j : ℤ) =
        (∑ j ∈ Finset.range m,
          (-1 : ℤ) ^ j * Ring.choose (l - m + j) (m - j) * (catalan j : ℤ)) +
          (-1 : ℤ) ^ m * (catalan m : ℤ) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one]
  have hcast : l - ((m + 1 : ℕ) : ℤ) = l - m - 1 := by
    push_cast
    ring
  rw [hreidx, hcast, hrhs_split, sub_neg_eq_add, pow_succ]
  constructor <;> intro h <;> linear_combination -h

/-- Natural-number `Nat.choose` equivalence between the Catalan recurrence at `m + 1` and
Identity `(3)` for `m + 1 ≤ l`. -/
theorem catalan_recurrence_iff_identity3_nat {l m : ℕ} (hlm : m + 1 ≤ l) :
    (-1 : ℤ) ^ (m + 1) * (catalan m : ℤ) =
        -((l - (m + 1)).choose m : ℤ) -
          ∑ k ∈ Finset.Icc 1 m,
            ((l - k).choose k : ℤ) * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) ↔
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ j * ((l - m + j).choose (m - j) : ℤ) * (catalan j : ℤ) =
          ((l - m - 1).choose m : ℤ) := by
  have h := catalan_recurrence_iff_identity3 (l : ℤ) m
  have hl1 : ((l : ℤ) - ((m + 1 : ℕ) : ℤ)) = ((l - (m + 1) : ℕ) : ℤ) := by omega
  have hl2 : ((l : ℤ) - m - 1) = ((l - m - 1 : ℕ) : ℤ) := by omega
  rw [hl1, Ring.choose_natCast, hl2, Ring.choose_natCast] at h
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 m,
          Ring.choose ((l : ℤ) - k) k * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) =
        ∑ k ∈ Finset.Icc 1 m,
          ((l - k).choose k : ℤ) * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := (Finset.mem_Icc.mp hk).2
    have hsubk : ((l : ℤ) - k) = ((l - k : ℕ) : ℤ) := by omega
    rw [hsubk, Ring.choose_natCast]
  have hsum2 :
      ∑ j ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ j * Ring.choose ((l : ℤ) - m + j) (m - j) * (catalan j : ℤ) =
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ j * ((l - m + j).choose (m - j) : ℤ) * (catalan j : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsubj : ((l : ℤ) - m + j) = ((l - m + j : ℕ) : ℤ) := by omega
    rw [hsubj, Ring.choose_natCast]
  rwa [hsum1, hsum2] at h

/-- `(-1)^(m + 1) * C_m` satisfies the `A(l, m + 1)` recurrence for every `l : ℤ` and `m : ℕ`,
deduced from Ekhad's Proof 1 of `(3)` (`catalan_choose_identity3_int_of_rec`). -/
theorem neg_one_pow_succ_mul_catalan_rec (l : ℤ) (m : ℕ) :
    (-1 : ℤ) ^ (m + 1) * (catalan m : ℤ) =
      -Ring.choose (l - ((m + 1 : ℕ) : ℤ)) m -
        ∑ k ∈ Finset.Icc 1 m,
          Ring.choose (l - k) k * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) :=
  (catalan_recurrence_iff_identity3 l m).mpr (catalan_choose_identity3_int_of_rec l m)

/-- Natural-number `Nat.choose` form of `neg_one_pow_succ_mul_catalan_rec` for `m + 1 ≤ l`,
proved via Zeilberger's involution (`catalan_choose_identity3_of_involution`). -/
theorem neg_one_pow_succ_mul_catalan_rec_nat {l m : ℕ} (hlm : m + 1 ≤ l) :
    (-1 : ℤ) ^ (m + 1) * (catalan m : ℤ) =
      -((l - (m + 1)).choose m : ℤ) -
        ∑ k ∈ Finset.Icc 1 m,
          ((l - k).choose k : ℤ) * ((-1 : ℤ) ^ (m + 1 - k) * (catalan (m - k) : ℤ)) :=
  (catalan_recurrence_iff_identity3_nat hlm).mpr (catalan_choose_identity3_of_involution hlm)

/-! ### 3. Main Identities `(2')` and `(2)` -/

/-- Identity `(2')` over `ℤ` (`Ring.choose`): for all `l : ℤ` and `1 ≤ m`,
`∑_{K ∈ posCompositions m} (-1)^|K| binom(l-m₁, m₁-1) ∏_{j≥2} binom(l-m_j, m_j)` equals
`(-1)^m C_{m-1}`. -/
theorem catalan_composition_identity2'_int (l : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    altCompositionSum l m = (-1 : ℤ) ^ m * (catalan (m - 1) : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m'
    · exact absurd hm (by decide)
    · rw [Nat.succ_sub_one, altCompositionSum_rec l hm,
        neg_one_pow_succ_mul_catalan_rec l m']
      have hsub1 : (m' + 1) - 1 = m' := by omega
      rw [hsub1]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have hmk_pos : 1 ≤ m' + 1 - k := by omega
      have hmk_lt : m' + 1 - k < m' + 1 := by omega
      rw [ih (m' + 1 - k) hmk_lt hmk_pos, show (m' + 1 - k) - 1 = m' - k by omega]

/-- Identity `(2')` with natural-number binomial coefficients for `1 ≤ m` and `m ≤ l`. -/
theorem catalan_composition_identity2'_nat {l m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) :
    altCompositionSumNat l m = (-1 : ℤ) ^ m * (catalan (m - 1) : ℤ) := by
  rw [altCompositionSumNat_eq_altCompositionSum hml]
  exact catalan_composition_identity2'_int (l : ℤ) hm

/-- Combinatorial involution proof of Identity `(2')` for `1 ≤ m ≤ l`, using
`neg_one_pow_succ_mul_catalan_rec_nat` (derived from `catalan_choose_identity3_of_involution`). -/
theorem catalan_composition_identity2'_of_involution {l m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) :
    altCompositionSumNat l m = (-1 : ℤ) ^ m * (catalan (m - 1) : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m'
    · exact absurd hm (by decide)
    · rw [Nat.succ_sub_one, altCompositionSumNat_rec hm hml,
        neg_one_pow_succ_mul_catalan_rec_nat hml]
      have hsub1 : (m' + 1) - 1 = m' := by omega
      rw [hsub1]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have hmk_pos : 1 ≤ m' + 1 - k := by omega
      have hmk_lt : m' + 1 - k < m' + 1 := by omega
      have hmk_le : m' + 1 - k ≤ l := by omega
      rw [ih (m' + 1 - k) hmk_lt hmk_pos hmk_le, show (m' + 1 - k) - 1 = m' - k by omega]

/-- Identity `(2)` (the specialization `m = l` of `(2')`) for `1 ≤ l`:
`∑_{c : Composition l} (-1)^{c.length} binom(l-m₁, m₁-1) ∏_{j≥2} binom(l-m_j, m_j)` equals
`(-1)^l C_{l-1}`. -/
theorem catalan_composition_identity2 {l : ℕ} (hl : 1 ≤ l) :
    altCompositionSumNat l l = (-1 : ℤ) ^ l * (catalan (l - 1) : ℤ) :=
  catalan_composition_identity2'_nat hl le_rfl

/-- Generalized-binomial integer form of Identity `(2)` for `1 ≤ l`. -/
theorem catalan_composition_identity2_int {l : ℕ} (hl : 1 ≤ l) :
    altCompositionSum (l : ℤ) l = (-1 : ℤ) ^ l * (catalan (l - 1) : ℤ) :=
  catalan_composition_identity2'_int (l : ℤ) hl

/-! ### 4. Erratum verification for `(1)` and intended-domain witnesses -/

/-- Exact iff characterization of Identity `(1)`: the alternating sum vanishes if and only if
`1 ≤ s`. -/
theorem catalan_choose_alt_sum_eq_zero_iff (s : ℕ) :
    (∑ i ∈ Finset.range (s + 1),
      (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (s - i) : ℤ)) = 0 ↔ 1 ≤ s := by
  rw [catalan_choose_alt_sum_eq_ite_of_involution s]
  cases s <;> simp

/-- Explicit counterexample at `s = 0` to the unguarded statement of `(1)` (`main.tex` L40–43):
the sum evaluates to `1 ≠ 0`. -/
theorem identity1_counterexample_zero :
    (∑ i ∈ Finset.range (0 + 1),
      (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (0 - i) : ℤ)) = 1 ∧ (1 : ℤ) ≠ 0 := by
  simp

/-- Combinatorial explanation of the `s = 0` discrepancy: `allOneTwoTreesOfSum 0` is the
singleton `{LeafBinaryTree.leaf 1}`, which is fixed by `dzToggle`. -/
theorem dzToggle_fixed_point_zero :
    allOneTwoTreesOfSum 0 = {.leaf 1} ∧ dzToggle (.leaf 1) = .leaf 1 :=
  ⟨allOneTwoTreesOfSum_zero, dzToggle_leaf_one⟩

/-- Intended-domain sanity and non-vacuity witnesses across `(1)`, `(2')`, `(2)`, `(3)`,
`sbeRatio`, and `dzToggle` on nontrivial parameters (`s = 3`, `l = 5, m = 2`, `l = 4`). -/
theorem ekhadZeilberger_witnesses :
    (∑ i ∈ Finset.range (3 + 1),
        (-1 : ℤ) ^ i * (catalan i : ℤ) * ((i + 1).choose (3 - i) : ℤ) = 0) ∧
      (∑ k ∈ Finset.range (2 + 1),
        (-1 : ℤ) ^ k * ((5 - 2 + k).choose (2 - k) : ℤ) * (catalan k : ℤ) =
          ((5 - 2 - 1).choose 2 : ℤ) ∧
        ((5 - 2 - 1).choose 2 : ℤ) = 1) ∧
      altCompositionSumNat 5 2 = 1 ∧
      altCompositionSumNat 4 4 = 5 ∧
      sbeRatio 7 2 = 1 ∧
      (dzToggle (.node (.leaf 2) (.leaf 1)) = .node (.node (.leaf 1) (.leaf 1)) (.leaf 1) ∧
        (.node (.leaf 2) (.leaf 1) : LeafBinaryTree ℕ).numLeaves = 2 ∧
        (dzToggle (.node (.leaf 2) (.leaf 1))).numLeaves = 3) := by
  refine ⟨catalan_choose_alt_sum_eq_zero_of_gosper (by decide),
    ⟨catalan_choose_identity3_of_involution (by decide), by decide⟩, ?_, ?_, ?_, ?_⟩
  · rw [catalan_composition_identity2'_nat (by decide) (by decide)]
    simp [catalan_one]
  · rw [catalan_composition_identity2 (by decide)]
    simp [catalan_three]
  · exact sbeRatio_eq_one_of_two_mul_add_one_le (by decide)
  · simp [dzToggle_node_of_ne_leaf_one]

end Papers.arxiv_2011_07625
