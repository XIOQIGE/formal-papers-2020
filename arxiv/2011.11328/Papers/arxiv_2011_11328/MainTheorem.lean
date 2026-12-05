module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adarsh Srinivasan, N S Narayanaswamy, "The
   Connected Domination Number of Grids", arXiv:2011.11328 (v1),
   https://arxiv.org/abs/2011.11328v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11328.UpperBounds

import Papers.arxiv_2011_11328.ExcessBounds
import Papers.arxiv_2011_11328.LossLowerBound
import Papers.arxiv_2011_11328.SpanningSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parametrized Bounds 2–3, Bound 2, and the Main Connected Domination Lower Bound

Formalization of Parametrized Bound 2, Parametrized Bound 3,
Theorem Bound 2, and Theorem Main Theorem from `arXiv:2011.11328v1`
(`paper.tex:270-309`, `395-406`), together with concrete joint non-vacuity verification on
Fujie's $7 \times 11$ grid construction, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11328.parametrized_bound_two_tree`,
  `Papers.arxiv_2011_11328.parametrized_bound_two_induced`:
  `2|S| + ⌈min(m, n) / 3⌉₊ + l ≤ ℓ(S) + e(S)`.
- `Papers.arxiv_2011_11328.parametrized_bound_three_tree`,
  `Papers.arxiv_2011_11328.parametrized_bound_three_tree_sub`,
  `Papers.arxiv_2011_11328.intCast_parametrized_bound_three_tree`,
  `Papers.arxiv_2011_11328.parametrized_bound_three_induced`,
  `Papers.arxiv_2011_11328.parametrized_bound_three_induced_sub`,
  `Papers.arxiv_2011_11328.intCast_parametrized_bound_three_induced`:
  `2|S| + 2⌈min(m, n) / 3⌉₊ + 2 ≤ ℓ(S) + e(S) + l`.
- `Papers.arxiv_2011_11328.card_ge_bound_two`,
  `Papers.arxiv_2011_11328.toNat_connectedDominationNumber_ge_bound_two`,
  `Papers.arxiv_2011_11328.connectedDominationNumber_ge_bound_two`: intermediate lower bound
  `⌈(mn + ⌈(3 / 2) * ⌈min(m, n) / 3⌉₊⌉₊ + 1) / 3⌉₊ ≤ γ_c(G_{n,m})` (`Bound 2`).
- `Papers.arxiv_2011_11328.loss_add_excess_ge_main`,
  `Papers.arxiv_2011_11328.card_ge_main_bound`,
  `Papers.arxiv_2011_11328.toNat_connectedDominationNumber_ge_main_bound`,
  `Papers.arxiv_2011_11328.connectedDominationNumber_ge_main_bound`: main lower bound
  `⌈(mn + 2⌈min(m, n) / 3⌉₊) / 3⌉₊ ≤ γ_c(G_{n,m})`.
- `Papers.arxiv_2011_11328.nonvacuity_grid_7_11`: joint non-vacuity check on `fujieD1 7 11`.

## Source correspondence

- `paper.tex:270-280`: `parametrized_bound_two_tree`,
  `parametrized_bound_two_induced`.
- `paper.tex:281-294`: `parametrized_bound_three_tree`,
  `parametrized_bound_three_induced`.
- `paper.tex:296-309` (Theorem Bound 2): `card_ge_bound_two`,
  `toNat_connectedDominationNumber_ge_bound_two`, `connectedDominationNumber_ge_bound_two`.
- `paper.tex:395-406` (Theorem Main Theorem ): `loss_add_excess_ge_main`,
  `card_ge_main_bound`, `toNat_connectedDominationNumber_ge_main_bound`,
  `connectedDominationNumber_ge_main_bound`.

## Formalization Notes

None in this module; the cyclic-`G[S]` issues in  and the Bends Lemma are bypassed
cleanly by applying the repaired spanning-tree bounds to a spanning tree `T ≤ inducedGraph S`.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Parametrized Bounds 2 and 3 -/

section ParametrizedBounds

private lemma two_le_card_of_isDominatingSet {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m))) :
    2 ≤ S.card := by
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS
  rw [excess_def] at h4ex
  have hle : (S ∩ gridBoundary n m).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  omega

private lemma two_card_add_two_ceil_le_loss_add_four {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) ≤ loss n m S + 4 := by
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have hloss := loss_ge_of_isTree hcard hTle hT
  have hbends := bends_ge_of_isTree hn hm hS.2 hTle hT
  have hhand := handshake_tree hcard hTle hT
  omega

private lemma loss_add_excess_ge_of_cornerFree_band {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    (B : Finset (Fin n × Fin m)) (hBS : B ⊆ S) (hdisj : Disjoint B (gridCorners n m)) :
    2 * S.card + 3 * B.card ≤ n * m + loss n m S + excess n m S := by
  have hc_sub : S ∩ gridCorners n m ⊆ S \ B := fun v hv ↦ by
    rw [Finset.mem_inter] at hv
    exact Finset.mem_sdiff.mpr ⟨hv.1, Finset.disjoint_right.mp hdisj hv.2⟩
  have hc_le : cornerCount n m S ≤ (S \ B).card := by
    rw [cornerCount_def]
    exact Finset.card_le_card hc_sub
  have hS_split := Finset.card_sdiff_add_card_eq_card hBS
  have hid := bnd_exact_identity hn hm hS
  omega

private lemma nat_ceil_four_div_three :
    Nat.ceil ((4 : ℚ) / 3) = 2 :=
  le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))

/-- **Parametrized bound 2 for a spanning tree**:
for `4 ≤ n` and `4 ≤ m`, any connected dominating set `S` and any spanning tree
`T ≤ inducedGraph S` satisfy
`2 * S.card + ⌈min(m, n) / 3⌉₊ + leafCount T ≤ loss n m S + excess n m S`. -/
theorem parametrized_bound_two_tree {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + Nat.ceil ((min m n : ℚ) / 3) + leafCount T ≤ loss n m S + excess n m S := by
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS.2
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have hloss := loss_ge_of_isTree hcard hTle hT
  have hjoins := joins_ge_min_div_three hn hm hS.2 hTle hT.connected
  have hhand := handshake_tree hcard hTle hT
  omega

/-- **Parametrized bound 2 for `inducedGraph S`**:
`2 * S.card + ⌈min(m, n) / 3⌉₊ + inducedLeafCount S ≤ loss n m S + excess n m S`
for `4 ≤ n` and `4 ≤ m`. -/
theorem parametrized_bound_two_induced {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    2 * S.card + Nat.ceil ((min m n : ℚ) / 3) + inducedLeafCount S ≤
      loss n m S + excess n m S := by
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have hconn : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hleaf := inducedLeafCount_le_leafCount_of_le hTle hT.connected hcard
  have hpb2 := parametrized_bound_two_tree hn hm hS hTle hT
  omega

/-- **Parametrized bound 3 for a spanning tree**:
for `4 ≤ n` and `4 ≤ m`, any connected dominating set `S` and any spanning tree
`T ≤ inducedGraph S` satisfy
`2 * S.card + 2 * ⌈min(m, n) / 3⌉₊ + 2 ≤ loss n m S + excess n m S + leafCount T`. -/
theorem parametrized_bound_three_tree {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 ≤
      loss n m S + excess n m S + leafCount T := by
  have hcard := two_le_card_of_isDominatingSet hn hm hS.2
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS.2
  have hcore := two_card_add_two_ceil_le_loss_add_four hn hm hS hTle hT
  have hleaf : 2 ≤ leafCount T := by have := handshake_tree hcard hTle hT; omega
  omega

/-- Natural-subtraction form of `parametrized_bound_three_tree`. -/
theorem parametrized_bound_three_tree_sub {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 - leafCount T ≤
      loss n m S + excess n m S :=
  Nat.sub_le_of_le_add (parametrized_bound_three_tree hn hm hS hTle hT)

/-- Integer-subtraction form of `parametrized_bound_three_tree`:
`2 * |S| + 2 * ⌈min(m, n) / 3⌉ + 2 - l ≤ ℓ(S) + e(S)`. -/
theorem intCast_parametrized_bound_three_tree {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    (2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 : ℤ) - (leafCount T : ℤ) ≤
      (loss n m S : ℤ) + (excess n m S : ℤ) := by
  have h : (2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 : ℤ) ≤
      ((loss n m S + excess n m S + leafCount T : ℕ) : ℤ) := by
    exact_mod_cast parametrized_bound_three_tree hn hm hS hTle hT
  push_cast at h
  linarith

/-- **Parametrized bound 3 for `inducedGraph S`**:
`2 * S.card + 2 * ⌈min(m, n) / 3⌉₊ + 2 ≤ loss n m S + excess n m S + inducedLeafCount S`
for `4 ≤ n` and `4 ≤ m`. -/
theorem parametrized_bound_three_induced {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 ≤
      loss n m S + excess n m S + inducedLeafCount S := by
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS.2
  have hconn : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hcore := two_card_add_two_ceil_le_loss_add_four hn hm hS hTle hT
  by_cases hleaf2 : 2 ≤ inducedLeafCount S
  · omega
  · have hleaf1 : inducedLeafCount S ≤ 1 := by omega
    rcases excess_add_leafCount_ge_six_or_fullBand hn hm hS hleaf1 with
        hsix | ⟨rfl, hrows⟩ | ⟨rfl, hcols⟩
    · omega
    · let B : Finset (Fin 4 × Fin m) :=
        Finset.univ.filter fun u : Fin 4 × Fin m ↦ u.1.1 = 1 ∨ u.1.1 = 2
      have hBS : B ⊆ S := fun u hu ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with h1 | h2
        · exact (Prod.ext (Fin.ext h1) rfl : u = (⟨1, by omega⟩, u.2)) ▸ (hrows u.2).1
        · exact (Prod.ext (Fin.ext h2) rfl : u = (⟨2, by omega⟩, u.2)) ▸ (hrows u.2).2
      have hdisj : Disjoint B (gridCorners 4 m) := Finset.disjoint_left.mpr fun u huB huC ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at huB
        rw [mem_gridCorners] at huC
        omega
      have hB_card : B.card = 2 * m := by
        let f : Fin 2 × Fin m → Fin 4 × Fin m :=
          fun p ↦ (if p.1 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, p.2)
        have hf_inj : Function.Injective f := fun a b h ↦ by
          have h1 := congrArg (fun p : Fin 4 × Fin m ↦ p.1.1) h
          have h2 := congrArg (fun p : Fin 4 × Fin m ↦ p.2) h
          dsimp only [f] at h1 h2
          have ha : a.1 = 0 ∨ a.1 = 1 := by omega
          have hb : b.1 = 0 ∨ b.1 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp_all [Prod.ext_iff]
        have hcard_prod : (Finset.univ : Finset (Fin 2 × Fin m)).card = 2 * m := by simp
        rw [← hcard_prod]
        refine (Finset.card_bij (fun p _ ↦ f p) ?_ (fun a _ b _ h ↦ hf_inj h) ?_).symm
        · intro p _
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs <;> simp
        · intro u hu
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with h1 | h2
          · refine ⟨(0, u.2), Finset.mem_univ _, ?_⟩
            exact Prod.ext (Fin.ext (by simp [f, h1])) rfl
          · refine ⟨(1, u.2), Finset.mem_univ _, ?_⟩
            exact Prod.ext (Fin.ext (by simp [f, h2])) rfl
      have hband := loss_add_excess_ge_of_cornerFree_band (by omega) (by omega) hS.2 B hBS hdisj
      have hmin : min (m : ℚ) ((4 : ℕ) : ℚ) = 4 := by
        norm_cast; exact min_eq_right hm
      have hceil : Nat.ceil (min (m : ℚ) ((4 : ℕ) : ℚ) / 3) = 2 := by
        rw [hmin]; exact nat_ceil_four_div_three
      rw [hB_card] at hband
      rw [hceil]
      omega
    · let B : Finset (Fin n × Fin 4) :=
        Finset.univ.filter fun u : Fin n × Fin 4 ↦ u.2.1 = 1 ∨ u.2.1 = 2
      have hBS : B ⊆ S := fun u hu ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with h1 | h2
        · exact (Prod.ext rfl (Fin.ext h1) : u = (u.1, ⟨1, by omega⟩)) ▸ (hcols u.1).1
        · exact (Prod.ext rfl (Fin.ext h2) : u = (u.1, ⟨2, by omega⟩)) ▸ (hcols u.1).2
      have hdisj : Disjoint B (gridCorners n 4) := Finset.disjoint_left.mpr fun u huB huC ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at huB
        rw [mem_gridCorners] at huC
        omega
      have hB_card : B.card = 2 * n := by
        let f : Fin n × Fin 2 → Fin n × Fin 4 :=
          fun p ↦ (p.1, if p.2 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
        have hf_inj : Function.Injective f := fun a b h ↦ by
          have h1 := congrArg (fun p : Fin n × Fin 4 ↦ p.1) h
          have h2 := congrArg (fun p : Fin n × Fin 4 ↦ p.2.1) h
          dsimp only [f] at h1 h2
          have ha : a.2 = 0 ∨ a.2 = 1 := by omega
          have hb : b.2 = 0 ∨ b.2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp_all [Prod.ext_iff]
        have hcard_prod : (Finset.univ : Finset (Fin n × Fin 2)).card = 2 * n := by
          simp [Nat.mul_comm]
        rw [← hcard_prod]
        refine (Finset.card_bij (fun p _ ↦ f p) ?_ (fun a _ b _ h ↦ hf_inj h) ?_).symm
        · intro p _
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs <;> simp
        · intro u hu
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with h1 | h2
          · refine ⟨(u.1, 0), Finset.mem_univ _, ?_⟩
            exact Prod.ext rfl (Fin.ext (by simp [f, h1]))
          · refine ⟨(u.1, 1), Finset.mem_univ _, ?_⟩
            exact Prod.ext rfl (Fin.ext (by simp [f, h2]))
      have hband := loss_add_excess_ge_of_cornerFree_band (by omega) (by omega) hS.2 B hBS hdisj
      have hmin : min ((4 : ℕ) : ℚ) (n : ℚ) = 4 := by
        norm_cast; exact min_eq_left hn
      have hceil : Nat.ceil (min ((4 : ℕ) : ℚ) (n : ℚ) / 3) = 2 := by
        rw [hmin]; exact nat_ceil_four_div_three
      rw [hB_card] at hband
      rw [hceil]
      omega

/-- Natural-subtraction form of `parametrized_bound_three_induced`. -/
theorem parametrized_bound_three_induced_sub {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 - inducedLeafCount S ≤
      loss n m S + excess n m S :=
  Nat.sub_le_of_le_add (parametrized_bound_three_induced hn hm hS)

/-- Integer-subtraction form of `parametrized_bound_three_induced`:
`2 * |S| + 2 * ⌈min(m, n) / 3⌉ + 2 - inducedLeafCount S ≤ ℓ(S) + e(S)`. -/
theorem intCast_parametrized_bound_three_induced {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    (2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 : ℤ) - (inducedLeafCount S : ℤ) ≤
      (loss n m S : ℤ) + (excess n m S : ℤ) := by
  have h : (2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) + 2 : ℤ) ≤
      ((loss n m S + excess n m S + inducedLeafCount S : ℕ) : ℤ) := by
    exact_mod_cast parametrized_bound_three_induced hn hm hS
  push_cast at h
  linarith

end ParametrizedBounds

/-! ### 2. Theorem Bound 2 -/

section BoundTwo

/-- **Bound 2** (`paper.tex:296-309`): for `4 ≤ n` and `4 ≤ m`, every connected dominating set `S`
of `rectGridGraph n m` satisfies
`⌈(mn + ⌈(3 / 2) * ⌈min(m, n) / 3⌉₊⌉₊ + 1) / 3⌉₊ ≤ S.card`. -/
theorem card_ge_bound_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    Nat.ceil
        (((m * n : ℚ) + (Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) : ℚ) + 1) /
          3) ≤
      S.card := by
  have hconn : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have h2 := parametrized_bound_two_tree hn hm hS hTle hT
  have h3 := parametrized_bound_three_tree hn hm hS hTle hT
  have hcomb : 4 * S.card + 3 * Nat.ceil ((min m n : ℚ) / 3) + 2 ≤
      2 * (loss n m S + excess n m S) := by omega
  have hhalf : 2 * S.card + 1 ≤ loss n m S + excess n m S := by omega
  let d : ℕ := loss n m S + excess n m S - (2 * S.card + 1)
  have hd_nat : 3 * Nat.ceil ((min m n : ℚ) / 3) ≤ 2 * d := by omega
  have hd_rat : (3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ) ≤ (d : ℚ) := by
    have hq : (3 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ) ≤ 2 * (d : ℚ) := by
      exact_mod_cast hd_nat
    linarith
  have hceil_d : Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) ≤ d :=
    Nat.ceil_le.mpr hd_rat
  have hle_sum : 2 * S.card + Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) + 1 ≤
      loss n m S + excess n m S := by omega
  have hbnd := bnd_le (by omega) (by omega) hS.2
  have h3S : m * n + Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) + 1 ≤
      3 * S.card := by
    rw [Nat.mul_comm m n]; omega
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have h3S_rat : (m : ℚ) * (n : ℚ) +
      (Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) : ℚ) + 1 ≤
      3 * (S.card : ℚ) := by
    exact_mod_cast h3S
  linarith

/-- Bound 2 in `.toNat` form on `(rectGridGraph n m).connectedDominationNumber.toNat`
for `4 ≤ n` and `4 ≤ m`. -/
theorem toNat_connectedDominationNumber_ge_bound_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    Nat.ceil
        (((m * n : ℚ) + (Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) : ℚ) + 1) /
          3) ≤
      (rectGridGraph n m).connectedDominationNumber.toNat := by
  obtain ⟨S, hS, hcard, _⟩ := (connected_rectGridGraph_of_pos (m := n) (n := m)
    (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  rw [← hcard]
  exact card_ge_bound_two hn hm hS

/-- Bound 2 in `ℕ∞` form on `(rectGridGraph n m).connectedDominationNumber`
for `4 ≤ n` and `4 ≤ m`. -/
theorem connectedDominationNumber_ge_bound_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (Nat.ceil
        (((m * n : ℚ) + (Nat.ceil ((3 / 2 : ℚ) * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) : ℚ) + 1) /
          3) : ℕ∞) ≤
      (rectGridGraph n m).connectedDominationNumber := by
  obtain ⟨S, hS, _, hcard⟩ := (connected_rectGridGraph_of_pos (m := n) (n := m)
    (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  rw [← hcard, Nat.cast_le]
  exact card_ge_bound_two hn hm hS

end BoundTwo

/-! ### 3. Main Theorem -/

section MainTheorem

/-- Combined loss-plus-excess lower bound for Theorem `mainthm` (`paper.tex:405`):
`2 * S.card + 2 * ⌈min(m, n) / 3⌉₊ ≤ loss n m S + excess n m S` for `4 ≤ n, 4 ≤ m`. -/
theorem loss_add_excess_ge_main {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    2 * S.card + 2 * Nat.ceil ((min m n : ℚ) / 3) ≤ loss n m S + excess n m S := by
  have h4ex := four_le_excess_of_isDominatingSet hn hm hS.2
  have hconn : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hcore := two_card_add_two_ceil_le_loss_add_four hn hm hS hTle hT
  omega

/-- **Main Theorem (, `paper.tex:395-406`)**: for `4 ≤ n` and `4 ≤ m`, every
connected dominating set `S` of `rectGridGraph n m` satisfies
`⌈(mn + 2⌈min(m, n) / 3⌉₊) / 3⌉₊ ≤ S.card`. -/
theorem card_ge_main_bound {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    Nat.ceil (((m * n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) / 3) ≤ S.card := by
  have hle := loss_add_excess_ge_main hn hm hS
  have hbnd := bnd_le (by omega) (by omega) hS.2
  have h3S : m * n + 2 * Nat.ceil ((min m n : ℚ) / 3) ≤ 3 * S.card := by
    rw [Nat.mul_comm m n]; omega
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have h3S_rat : (m : ℚ) * (n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ) ≤
      3 * (S.card : ℚ) := by
    exact_mod_cast h3S
  linarith

/-- Main Theorem in `.toNat` form for `4 ≤ n` and `4 ≤ m`. -/
theorem toNat_connectedDominationNumber_ge_main_bound {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    Nat.ceil (((m * n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) / 3) ≤
      (rectGridGraph n m).connectedDominationNumber.toNat := by
  obtain ⟨S, hS, hcard, _⟩ := (connected_rectGridGraph_of_pos (m := n) (n := m)
    (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  rw [← hcard]
  exact card_ge_main_bound hn hm hS

/-- Main Theorem in `ℕ∞` form for `4 ≤ n` and `4 ≤ m`. -/
theorem connectedDominationNumber_ge_main_bound {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (Nat.ceil (((m * n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) / 3) : ℕ∞) ≤
      (rectGridGraph n m).connectedDominationNumber := by
  obtain ⟨S, hS, _, hcard⟩ := (connected_rectGridGraph_of_pos (m := n) (n := m)
    (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  rw [← hcard, Nat.cast_le]
  exact card_ge_main_bound hn hm hS

end MainTheorem

/-! ### 4. Joint Non-Vacuity Witness on $G_{7,11}$ -/

section NonVacuity

/-- Joint non-vacuity witness on `rectGridGraph 7 11` via Fujie's construction `fujieD1 7 11`:
`fujieD1 7 11` is a corner-free connected dominating set of cardinality `31`, satisfying the
exact corner-free identity `5 * 31 - ℓ - e = 77` and the main lower bound `28 ≤ 31`. -/
theorem nonvacuity_grid_7_11 :
    let S := fujieD1 7 11
    (rectGridGraph 7 11).IsConnectedDominatingSet (S : Set (Fin 7 × Fin 11)) ∧
    cornerCount 7 11 S = 0 ∧
    S.card = 31 ∧
    Nat.ceil (((11 * 7 : ℚ) + 2 * (Nat.ceil ((min 11 7 : ℚ) / 3) : ℚ)) / 3) = 28 ∧
    Nat.ceil (((11 * 7 : ℚ) + 2 * (Nat.ceil ((min 11 7 : ℚ) / 3) : ℚ)) / 3) ≤ S.card ∧
    5 * S.card - loss 7 11 S - excess 7 11 S = 7 * 11 := by
  intro S
  have hS : (rectGridGraph 7 11).IsConnectedDominatingSet (S : Set (Fin 7 × Fin 11)) :=
    fujieD1_isConnectedDominatingSet (by omega) (by omega)
  have hc0 : cornerCount 7 11 S = 0 := by
    rw [cornerCount_eq_zero_iff_disjoint, Finset.disjoint_left]
    intro u huS huC
    rw [mem_fujieD1] at huS
    rw [mem_gridCorners] at huC
    omega
  have hcard : S.card = 31 := card_fujieD1 (by omega) (by omega)
  have hmin_ceil : Nat.ceil ((min 11 7 : ℚ) / 3) = 3 := by
    have hmin : (min 11 7 : ℚ) = 7 := by norm_num
    rw [hmin]
    exact le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  have hbound_eq :
      Nat.ceil (((11 * 7 : ℚ) + 2 * (Nat.ceil ((min 11 7 : ℚ) / 3) : ℚ)) / 3) = 28 := by
    rw [hmin_ceil]
    exact le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  have hge := card_ge_main_bound (by omega) (by omega) hS
  have hbnd := bnd_of_cornerFree (by omega) (by omega) hS.2 hc0
  exact ⟨hS, hc0, hcard, hbound_eq, hge, hbnd⟩

end NonVacuity

end Papers.arxiv_2011_11328
