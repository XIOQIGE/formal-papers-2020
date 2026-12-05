module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.PartialGeometry
public import Papers.arxiv_2012_08390.CospectralSRG
public import Papers.arxiv_2012_08390.Switching

import Mathlib.GroupTheory.Perm.Fin

/-!
# SRG Parameter Preservation, Munemasa's Isomorphism Lemma, and Pruning Bounds

This module formalizes four results from Ferdinand Ihringer, *Switching for Small Strongly Regular
Graphs* (`arXiv:2012.08390`), proved under standard Lean axioms:

1. **SRG parameter preservation under GM and WQH switching** (Section 1):
   - `Papers.«arxiv-2012.08390».gm_switching_isSRGWith` and
     `Papers.«arxiv-2012.08390».wqh_switching_isSRGWith`: applying valid Godsil–McKay or
     Wang–Qiu–Hu switching to a primitive strongly regular graph `(n, k, ℓ, μ)` (`0 < μ` and
     `k + 1 < n`) yields a strongly regular graph with the exact same parameters `(n, k, ℓ, μ)`.
2. **Munemasa's isomorphism lemma for `(2, 2, n - 4)` partitions** (Section 1, Lemma 3):
   - `Papers.«arxiv-2012.08390».munemasa_Q2_mul_Q3`,
     `Papers.«arxiv-2012.08390».munemasa_Q1_mul_Q2_mul_Q3`, and
     `Papers.«arxiv-2012.08390».munemasa_P_conj_eq_perm_R_conj`: the Klein four-group matrix
     identities `Q₂ Q₃ = P₂ P₃ = P₁`, `Q₁ Q₂ Q₃ = (1 / 2) J - I`, and the block conjugation
     relation `P A P = Π (R A R) Πᵀ`.
   - `Papers.«arxiv-2012.08390».gm_wqh_isomorphic_of_card_four`: for disjoint `2`-element subsets
     `C₁, C₂` satisfying `IsWQHValid G C₁ C₂`, the union `C₁ ∪ C₂` satisfies `IsGMValid` and
     `gmSwitch G (C₁ ∪ C₂)` is isomorphic to `wqhSwitch G C₁ C₂`.
3. **Incremental degree-spread pruning bounds** (Section 2.2):
   - `Papers.«arxiv-2012.08390».induced_deg_spread_le_sub`,
     `Papers.«arxiv-2012.08390».bipartite_deg_right_eq_of_regular`, and
     `Papers.«arxiv-2012.08390».bipartite_deg_left_spread_le`: extremal degree-spread bounds
     justifying the incremental branch-and-bound pruning inequalities for `K₁(m) - k₁(m)`,
     `K₂(m) - k₂(m)`, `K_{21}(m) = k_{21}(m)`, and `K_{12}(m) - k_{12}(m)`.
4. **Non-vacuity witness on the triangular graph `T(6)` (`SRG(15, 8, 4, 4)`)**:
   - `Papers.«arxiv-2012.08390».exists_nonTrivial_gm_and_wqh_switch_triangularSix`: explicit
     `(2, 2, 11)` WQH and `(4, 11)` GM switching partitions on the collinearity graph of the
     partial geometry `pg(4, 1, 2)` producing non-identical switched `SRG(15, 8, 4, 4)` graphs.
-/

@[expose] public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. SRG Parameter Preservation under GM and WQH Switching -/

section SRGPreservation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Godsil–McKay switching on a valid vertex subset `C` of a primitive strongly regular graph
(`0 < μ` and `k + 1 < n`) yields a strongly regular graph with parameters `(n, k, ℓ, μ)`. -/
theorem gm_switching_isSRGWith {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) {C : Finset V}
    (hvalid : IsGMValid G C) :
    (gmSwitch G C).IsSRGWith n k ℓ μ :=
  isSRGWith_of_areCospectral hG hμ hkn (gm_switching_areCospectral G C hvalid)

/-- Wang–Qiu–Hu switching on a valid vertex pair `(C₁, C₂)` of a primitive strongly regular graph
(`0 < μ` and `k + 1 < n`) yields a strongly regular graph with parameters `(n, k, ℓ, μ)`. -/
theorem wqh_switching_isSRGWith {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) {C₁ C₂ : Finset V}
    (hvalid : IsWQHValid G C₁ C₂) :
    (wqhSwitch G C₁ C₂).IsSRGWith n k ℓ μ :=
  isSRGWith_of_areCospectral hG hμ hkn (wqh_switching_areCospectral G C₁ C₂ hvalid)

end SRGPreservation

/-! ### 2. Munemasa's Matrix Identities and Isomorphism for `|C| = 4` -/

section MunemasaMatrices

/-- First fixed-point-free involution `(0, 1)(2, 3)` in the Klein four-subgroup
of `Equiv.Perm (Fin 4)`. -/
def munemasaSigma1 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- Definitional expansion of `munemasaSigma1`. -/
theorem munemasaSigma1_def :
    munemasaSigma1 = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := rfl

/-- Second fixed-point-free involution `(0, 2)(1, 3)` in the Klein four-subgroup
of `Equiv.Perm (Fin 4)`. -/
def munemasaSigma2 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- Definitional expansion of `munemasaSigma2`. -/
theorem munemasaSigma2_def :
    munemasaSigma2 = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := rfl

/-- Third fixed-point-free involution `(0, 3)(1, 2)` in the Klein four-subgroup
of `Equiv.Perm (Fin 4)`. -/
def munemasaSigma3 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 3 * Equiv.swap 1 2

/-- Definitional expansion of `munemasaSigma3`. -/
theorem munemasaSigma3_def :
    munemasaSigma3 = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 := rfl

/-- Permutation matrix `P₁` associated with `munemasaSigma1`. -/
def munemasaP1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if munemasaSigma1 i = j then 1 else 0

/-- Definitional expansion of `munemasaP1`. -/
theorem munemasaP1_def :
    munemasaP1 = Matrix.of fun i j : Fin 4 ↦ if munemasaSigma1 i = j then (1 : ℝ) else 0 := rfl

/-- Permutation matrix `P₂` associated with `munemasaSigma2`. -/
def munemasaP2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if munemasaSigma2 i = j then 1 else 0

/-- Definitional expansion of `munemasaP2`. -/
theorem munemasaP2_def :
    munemasaP2 = Matrix.of fun i j : Fin 4 ↦ if munemasaSigma2 i = j then (1 : ℝ) else 0 := rfl

/-- Permutation matrix `P₃` associated with `munemasaSigma3`. -/
def munemasaP3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if munemasaSigma3 i = j then 1 else 0

/-- Definitional expansion of `munemasaP3`. -/
theorem munemasaP3_def :
    munemasaP3 = Matrix.of fun i j : Fin 4 ↦ if munemasaSigma3 i = j then (1 : ℝ) else 0 := rfl

/-- Munemasa's orthogonal reflection `Q(P) = (1 / 2) • (J - 2 • P)` on `4 × 4` real matrices. -/
noncomputable def munemasaQ (P : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - (2 : ℝ) • P)

/-- Definitional expansion of `munemasaQ`. -/
theorem munemasaQ_def (P : Matrix (Fin 4) (Fin 4) ℝ) :
    munemasaQ P = (1 / 2 : ℝ) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - (2 : ℝ) • P) := rfl

/-- Klein four-group product identity `P₂ * P₃ = P₁`. -/
theorem munemasa_P2_mul_P3 : munemasaP2 * munemasaP3 = munemasaP1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [munemasaP1, munemasaP2, munemasaP3, munemasaSigma1, munemasaSigma2, munemasaSigma3,
      Matrix.mul_apply, Fin.sum_univ_four, Equiv.swap_apply_def]

/-- First Munemasa matrix identity: `Q₂ * Q₃ = P₂ * P₃`. -/
theorem munemasa_Q2_mul_Q3 :
    munemasaQ munemasaP2 * munemasaQ munemasaP3 = munemasaP2 * munemasaP3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [munemasaQ, munemasaP2, munemasaP3, munemasaSigma2, munemasaSigma3,
      Matrix.mul_apply, Fin.sum_univ_four, Equiv.swap_apply_def] <;> norm_num

/-- Combined product identity: `Q₂ * Q₃ = P₁`. -/
theorem munemasa_Q2_mul_Q3_eq_P1 :
    munemasaQ munemasaP2 * munemasaQ munemasaP3 = munemasaP1 :=
  munemasa_Q2_mul_Q3.trans munemasa_P2_mul_P3

/-- Second Munemasa matrix identity: `Q₁ * Q₂ * Q₃ = (1 / 2) • J - 1`. -/
theorem munemasa_Q1_mul_Q2_mul_Q3 :
    munemasaQ munemasaP1 * munemasaQ munemasaP2 * munemasaQ munemasaP3 =
      (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1 := by
  rw [Matrix.mul_assoc, munemasa_Q2_mul_Q3_eq_P1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [munemasaQ, munemasaP1, munemasaSigma1, Matrix.mul_apply, Fin.sum_univ_four,
      Equiv.swap_apply_def] <;> norm_num

/-- Block conjugation identity in Munemasa's proof: for any block matrix `A` on `Fin 4 ⊕ D`,
conjugating `A` by `P = diag((1 / 2) J - I, I)` equals permuting `R * A * R` by
`Pi = diag(P₂ * P₃, I)`, where `R = diag(Q₁, I)`. -/
theorem munemasa_P_conj_eq_perm_R_conj {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix (Fin 4 ⊕ D) (Fin 4 ⊕ D) ℝ) :
    let P : Matrix (Fin 4 ⊕ D) (Fin 4 ⊕ D) ℝ :=
      Matrix.fromBlocks ((1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) 0 0 1
    let R : Matrix (Fin 4 ⊕ D) (Fin 4 ⊕ D) ℝ :=
      Matrix.fromBlocks (munemasaQ munemasaP1) 0 0 1
    let Pi : Matrix (Fin 4 ⊕ D) (Fin 4 ⊕ D) ℝ :=
      Matrix.fromBlocks (munemasaP2 * munemasaP3) 0 0 1
    P * A * P = Pi * (R * A * R) * Piᵀ := by
  intro P R Pi
  have hPiR : (munemasaP2 * munemasaP3) * munemasaQ munemasaP1 =
      (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1 := by
    rw [munemasa_P2_mul_P3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [munemasaQ, munemasaP1, munemasaSigma1, Matrix.mul_apply,
        Equiv.swap_apply_def] <;> norm_num
  have hRPi : munemasaQ munemasaP1 * (munemasaP2 * munemasaP3)ᵀ =
      (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1 := by
    rw [munemasa_P2_mul_P3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [munemasaQ, munemasaP1, munemasaSigma1, Matrix.mul_apply,
        Function.swap, Equiv.swap_apply_def] <;> norm_num
  have hblock1 : Pi * R = P := by
    dsimp [Pi, R, P]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add, hPiR]
    rfl
  have hblock2 : R * Piᵀ = P := by
    dsimp [Pi, R, P]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add, hRPi]
    rfl
  calc P * A * P = (Pi * R) * A * (R * Piᵀ) := by rw [hblock1, hblock2]
    _ = Pi * (R * A * R) * Piᵀ := by simp only [Matrix.mul_assoc]

end MunemasaMatrices

section PairSwap

variable {V : Type*} [DecidableEq V]

private def pairSwap (a₁ a₂ b₁ b₂ : V) : Equiv.Perm V :=
  Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂

private lemma pairSwap_apply_fst_left {a₁ a₂ b₁ b₂ : V}
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂}) :
    pairSwap a₁ a₂ b₁ b₂ a₁ = a₂ := by
  have ha₁ : a₁ ∈ ({a₁, a₂} : Finset V) := by simp
  have hb₁ : a₁ ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hdisj ha₁ (by simp [h])
  have hb₂ : a₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hdisj ha₁ (by simp [h])
  simp [pairSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb₁ hb₂]

private lemma pairSwap_apply_fst_right {a₁ a₂ b₁ b₂ : V}
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂}) :
    pairSwap a₁ a₂ b₁ b₂ a₂ = a₁ := by
  have ha₂ : a₂ ∈ ({a₁, a₂} : Finset V) := by simp
  have hb₁ : a₂ ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hdisj ha₂ (by simp [h])
  have hb₂ : a₂ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hdisj ha₂ (by simp [h])
  simp [pairSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb₁ hb₂]

private lemma pairSwap_apply_snd_left {a₁ a₂ b₁ b₂ : V}
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂}) :
    pairSwap a₁ a₂ b₁ b₂ b₁ = b₂ := by
  have hb₂ : b₂ ∈ ({b₁, b₂} : Finset V) := by simp
  have ha₁ : b₂ ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb₂ (by simp [h])
  have ha₂ : b₂ ≠ a₂ := fun h ↦ Finset.disjoint_right.mp hdisj hb₂ (by simp [h])
  simp [pairSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha₁ ha₂]

private lemma pairSwap_apply_snd_right {a₁ a₂ b₁ b₂ : V}
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂}) :
    pairSwap a₁ a₂ b₁ b₂ b₂ = b₁ := by
  have hb₁ : b₁ ∈ ({b₁, b₂} : Finset V) := by simp
  have ha₁ : b₁ ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb₁ (by simp [h])
  have ha₂ : b₁ ≠ a₂ := fun h ↦ Finset.disjoint_right.mp hdisj hb₁ (by simp [h])
  simp [pairSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha₁ ha₂]

private lemma pairSwap_apply_of_notMem {a₁ a₂ b₁ b₂ x : V}
    (hx : x ∉ ({a₁, a₂} : Finset V) ∪ {b₁, b₂}) :
    pairSwap a₁ a₂ b₁ b₂ x = x := by
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hx
  simp [pairSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.1.1 hx.1.2,
    Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2]

end PairSwap

section MunemasaIso

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_neighborFinset_inter_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (v x y : V) (hxy : x ≠ y) :
    (G.neighborFinset v ∩ {x, y}).card =
      (if G.Adj v x then 1 else 0) + (if G.Adj v y then 1 else 0) := by
  have heq : G.neighborFinset v ∩ {x, y} =
      (if G.Adj v x then {x} else ∅) ∪ (if G.Adj v y then {y} else ∅) := by
    ext z
    simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton, mem_union]
    by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y <;>
      by_cases hzx : z = x <;> by_cases hzy : z = y <;>
      simp [h1, h2, hzx, hzy, hxy, Ne.symm hxy]
  have hdisj : Disjoint (if G.Adj v x then ({x} : Finset V) else ∅)
      (if G.Adj v y then ({y} : Finset V) else ∅) := by
    split_ifs <;> simp [hxy]
  rw [heq, card_union_of_disjoint hdisj]
  split_ifs <;> simp

private lemma gmSwitch_adj_of_mem_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) {u v : V} (hu : u ∈ C) (hv : v ∉ C) :
    (gmSwitch G C).Adj u v ↔
      if 2 * (G.neighborFinset v ∩ C).card = C.card then ¬G.Adj u v else G.Adj u v := by
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hiff : ¬(u ∈ C ↔ v ∈ C) := fun h ↦ hv (h.mp hu)
  rw [gmSwitch_adj, ite_eq_right_iff.mpr (fun hp ↦ False.elim (hiff hp)),
    ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hu))]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

private lemma wqhSwitch_adj_of_mem_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) {u v : V} (hu : u ∈ C₁ ∪ C₂) (hv : v ∉ C₁ ∪ C₂) :
    (wqhSwitch G C₁ C₂).Adj u v ↔
      if G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂ then
        ¬G.Adj u v
      else G.Adj u v := by
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  rw [wqhSwitch_adj]
  by_cases hcond : G.neighborFinset v ∩ (C₁ ∪ C₂) = C₁ ∨ G.neighborFinset v ∩ (C₁ ∪ C₂) = C₂
  · simp only [hu, hv, hcond, true_and, ↓reduceIte]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
  · simp only [hu, hv, hcond, false_and, and_false, or_self, ↓reduceIte]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

private lemma pair_swap_adj_inside {G : SimpleGraph V} [DecidableRel G.Adj]
    {a₁ a₂ b₁ b₂ : V} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂})
    {b : ℕ} (hb_left : ∀ u ∈ ({a₁, a₂} : Finset V), (G.neighborFinset u ∩ {b₁, b₂}).card = b)
    (hb_right : ∀ v ∈ ({b₁, b₂} : Finset V), (G.neighborFinset v ∩ {a₁, a₂}).card = b)
    {u v : V} (hu : u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂})
    (hv : v ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂}) :
    G.Adj (pairSwap a₁ a₂ b₁ b₂ u) (pairSwap a₁ a₂ b₁ b₂ v) ↔ G.Adj u v := by
  have ha₁_deg := hb_left a₁ (mem_insert_self a₁ ({a₂} : Finset V))
  have ha₂_deg := hb_left a₂ (by simp)
  have hb₁_deg := hb_right b₁ (mem_insert_self b₁ ({b₂} : Finset V))
  rw [card_neighborFinset_inter_pair G a₁ b₁ b₂ hb] at ha₁_deg
  rw [card_neighborFinset_inter_pair G a₂ b₁ b₂ hb] at ha₂_deg
  rw [card_neighborFinset_inter_pair G b₁ a₁ a₂ ha] at hb₁_deg
  simp only [G.adj_comm b₁ a₁, G.adj_comm b₁ a₂] at hb₁_deg
  have hdiag₁ : G.Adj a₁ b₁ ↔ G.Adj a₂ b₂ := by
    by_cases h1 : G.Adj a₁ b₁ <;> by_cases h2 : G.Adj a₂ b₂ <;>
      simp only [h1, h2, ↓reduceIte, iff_true, iff_false] at ha₁_deg ha₂_deg hb₁_deg ⊢ <;> omega
  have hdiag₂ : G.Adj a₁ b₂ ↔ G.Adj a₂ b₁ := by
    by_cases h1 : G.Adj a₁ b₂ <;> by_cases h2 : G.Adj a₂ b₁ <;>
      simp only [h1, h2, ↓reduceIte, iff_true, iff_false] at ha₁_deg ha₂_deg hb₁_deg ⊢ <;> omega
  simp only [mem_union, mem_insert, mem_singleton] at hu hv
  rcases hu with (hu | hu) | (hu | hu) <;>
    rcases hv with (hv | hv) | (hv | hv) <;>
    rw [hu, hv] <;>
    simp only [pairSwap_apply_fst_left hdisj, pairSwap_apply_fst_right hdisj,
      pairSwap_apply_snd_left hdisj, pairSwap_apply_snd_right hdisj] <;>
    simp only [G.adj_comm b₁ a₁, G.adj_comm b₁ a₂, G.adj_comm b₂ a₁, G.adj_comm b₂ a₂,
      G.adj_comm a₁ a₂, G.adj_comm b₁ b₂, hdiag₁, hdiag₂, SimpleGraph.irrefl]

private lemma pair_swap_adj_cross {G : SimpleGraph V} [DecidableRel G.Adj]
    {a₁ a₂ b₁ b₂ : V} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂})
    {u v : V} (hu : u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂})
    (hv : v ∉ ({a₁, a₂} : Finset V) ∪ {b₁, b₂})
    (hout : (G.neighborFinset v ∩ {a₁, a₂}).card = (G.neighborFinset v ∩ {b₁, b₂}).card ∨
      G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
      G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂}) :
    (wqhSwitch G {a₁, a₂} {b₁, b₂}).Adj (pairSwap a₁ a₂ b₁ b₂ u) (pairSwap a₁ a₂ b₁ b₂ v) ↔
      (gmSwitch G ({a₁, a₂} ∪ {b₁, b₂})).Adj u v := by
  have hσu_mem : pairSwap a₁ a₂ b₁ b₂ u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} := by
    simp only [mem_union, mem_insert, mem_singleton] at hu ⊢
    rcases hu with (rfl | rfl) | (rfl | rfl) <;>
      simp [pairSwap_apply_fst_left hdisj, pairSwap_apply_fst_right hdisj,
        pairSwap_apply_snd_left hdisj, pairSwap_apply_snd_right hdisj]
  have hCcard : (({a₁, a₂} : Finset V) ∪ {b₁, b₂}).card = 4 := by
    rw [card_union_of_disjoint hdisj, card_pair ha, card_pair hb]
  have hsplit : (G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂})).card =
      (G.neighborFinset v ∩ {a₁, a₂}).card + (G.neighborFinset v ∩ {b₁, b₂}).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact hdisj.mono inter_subset_right inter_subset_right
  rw [pairSwap_apply_of_notMem hv, wqhSwitch_adj_of_mem_notMem G {a₁, a₂} {b₁, b₂} hσu_mem hv,
    gmSwitch_adj_of_mem_notMem G ({a₁, a₂} ∪ {b₁, b₂}) hu hv, hCcard, hsplit]
  rcases hout with heq | hC₁ | hC₂
  · have hnotC₁ : G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) ≠ {a₁, a₂} := fun h1 ↦ by
      have hc1 : (G.neighborFinset v ∩ {a₁, a₂}).card = 2 := by
        have hsub1 : G.neighborFinset v ∩ {a₁, a₂} = {a₁, a₂} := by
          calc G.neighborFinset v ∩ {a₁, a₂}
              = (G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂})) ∩ {a₁, a₂} := by
                  rw [inter_assoc, inter_eq_right.mpr subset_union_left]
            _ = {a₁, a₂} := by rw [h1, inter_self]
        rw [hsub1, card_pair ha]
      have hc2 : (G.neighborFinset v ∩ {b₁, b₂}).card = 0 := by
        have hsub2 : G.neighborFinset v ∩ {b₁, b₂} = ∅ := by
          calc G.neighborFinset v ∩ {b₁, b₂}
              = (G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂})) ∩ {b₁, b₂} := by
                  rw [inter_assoc, inter_eq_right.mpr subset_union_right]
            _ = ∅ := by rw [h1, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
        rw [hsub2, card_empty]
      omega
    have hnotC₂ : G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) ≠ {b₁, b₂} := fun h2 ↦ by
      have hc1 : (G.neighborFinset v ∩ {a₁, a₂}).card = 0 := by
        have hsub1 : G.neighborFinset v ∩ {a₁, a₂} = ∅ := by
          calc G.neighborFinset v ∩ {a₁, a₂}
              = (G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂})) ∩ {a₁, a₂} := by
                  rw [inter_assoc, inter_eq_right.mpr subset_union_left]
            _ = ∅ := by rw [h2, Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm]
        rw [hsub1, card_empty]
      have hc2 : (G.neighborFinset v ∩ {b₁, b₂}).card = 2 := by
        have hsub2 : G.neighborFinset v ∩ {b₁, b₂} = {b₁, b₂} := by
          calc G.neighborFinset v ∩ {b₁, b₂}
              = (G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂})) ∩ {b₁, b₂} := by
                  rw [inter_assoc, inter_eq_right.mpr subset_union_right]
            _ = {b₁, b₂} := by rw [h2, inter_self]
        rw [hsub2, card_pair hb]
      omega
    rw [ite_eq_right_iff.mpr (by rintro (h1 | h2) <;> contradiction)]
    rw [card_neighborFinset_inter_pair G v a₁ a₂ ha,
      card_neighborFinset_inter_pair G v b₁ b₂ hb] at heq hsplit ⊢
    by_cases h1 : G.Adj v a₁ <;> by_cases h2 : G.Adj v a₂ <;>
      by_cases h3 : G.Adj v b₁ <;> by_cases h4 : G.Adj v b₂ <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at heq ⊢
    all_goals try omega
    all_goals
      simp only [mem_union, mem_insert, mem_singleton] at hu
      rcases hu with (rfl | rfl) | (rfl | rfl) <;>
        simp [pairSwap_apply_fst_left hdisj, pairSwap_apply_fst_right hdisj,
          pairSwap_apply_snd_left hdisj, pairSwap_apply_snd_right hdisj,
          G.adj_comm _ v, h1, h2, h3, h4]
  · have hcond : G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
        G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂} := Or.inl hC₁
    have hcard2 : 2 * ((G.neighborFinset v ∩ {a₁, a₂}).card +
        (G.neighborFinset v ∩ {b₁, b₂}).card) = 4 := by
      rw [← hsplit, hC₁, card_pair ha]
    simp only [hcond, hcard2, ↓reduceIte, not_iff_not]
    have hm_a₂ : a₂ ∈ ({a₁, a₂} : Finset V) := by simp
    have hadj_a₁ : G.Adj v a₁ :=
      (mem_neighborFinset G v a₁).mp
        (mem_of_mem_inter_left (hC₁.symm ▸ mem_insert_self a₁ ({a₂} : Finset V)))
    have hadj_a₂ : G.Adj v a₂ :=
      (mem_neighborFinset G v a₂).mp (mem_of_mem_inter_left (hC₁.symm ▸ hm_a₂))
    have hnot_b₁ : ¬G.Adj v b₁ := fun h ↦
      Finset.disjoint_right.mp hdisj (mem_insert_self b₁ ({b₂} : Finset V))
        (hC₁ ▸ mem_inter.mpr ⟨(mem_neighborFinset G v b₁).mpr h, by simp⟩)
    have hnot_b₂ : ¬G.Adj v b₂ := fun h ↦
      Finset.disjoint_right.mp hdisj (by simp)
        (hC₁ ▸ mem_inter.mpr ⟨(mem_neighborFinset G v b₂).mpr h, by simp⟩)
    simp only [mem_union, mem_insert, mem_singleton] at hu
    rcases hu with (rfl | rfl) | (rfl | rfl) <;>
      simp [pairSwap_apply_fst_left hdisj, pairSwap_apply_fst_right hdisj,
        pairSwap_apply_snd_left hdisj, pairSwap_apply_snd_right hdisj,
        G.adj_comm _ v, hadj_a₁, hadj_a₂, hnot_b₁, hnot_b₂]
  · have hcond : G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
        G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂} := Or.inr hC₂
    have hcard2 : 2 * ((G.neighborFinset v ∩ {a₁, a₂}).card +
        (G.neighborFinset v ∩ {b₁, b₂}).card) = 4 := by
      rw [← hsplit, hC₂, card_pair hb]
    simp only [hcond, hcard2, ↓reduceIte, not_iff_not]
    have hm_b₂ : b₂ ∈ ({b₁, b₂} : Finset V) := by simp
    have hadj_b₁ : G.Adj v b₁ :=
      (mem_neighborFinset G v b₁).mp
        (mem_of_mem_inter_left (hC₂.symm ▸ mem_insert_self b₁ ({b₂} : Finset V)))
    have hadj_b₂ : G.Adj v b₂ :=
      (mem_neighborFinset G v b₂).mp (mem_of_mem_inter_left (hC₂.symm ▸ hm_b₂))
    have hnot_a₁ : ¬G.Adj v a₁ := fun h ↦
      Finset.disjoint_left.mp hdisj (mem_insert_self a₁ ({a₂} : Finset V))
        (hC₂ ▸ mem_inter.mpr ⟨(mem_neighborFinset G v a₁).mpr h, by simp⟩)
    have hnot_a₂ : ¬G.Adj v a₂ := fun h ↦
      Finset.disjoint_left.mp hdisj (by simp)
        (hC₂ ▸ mem_inter.mpr ⟨(mem_neighborFinset G v a₂).mpr h, by simp⟩)
    simp only [mem_union, mem_insert, mem_singleton] at hu
    rcases hu with (rfl | rfl) | (rfl | rfl) <;>
      simp [pairSwap_apply_fst_left hdisj, pairSwap_apply_fst_right hdisj,
        pairSwap_apply_snd_left hdisj, pairSwap_apply_snd_right hdisj,
        G.adj_comm _ v, hadj_b₁, hadj_b₂, hnot_a₁, hnot_a₂]

/-- **Munemasa's Isomorphism Lemma (Lemma 3)**: for disjoint vertex subsets `C₁, C₂`
of size `2` satisfying `IsWQHValid G C₁ C₂`, the union `C₁ ∪ C₂` (of size `4`) satisfies
`IsGMValid G (C₁ ∪ C₂)` and `gmSwitch G (C₁ ∪ C₂)` is isomorphic to `wqhSwitch G C₁ C₂`. -/
theorem gm_wqh_isomorphic_of_card_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) (hcard₁ : C₁.card = 2) (hcard₂ : C₂.card = 2)
    (hvalid : IsWQHValid G C₁ C₂) :
    IsGMValid G (C₁ ∪ C₂) ∧ Nonempty (gmSwitch G (C₁ ∪ C₂) ≃g wqhSwitch G C₁ C₂) := by
  obtain ⟨_, ⟨b, hb_left, hb_right⟩, _⟩ :=
    (isWQHValid_iff_bipartiteRegular G C₁ C₂ hdisj (hcard₁.trans hcard₂.symm)).mp hvalid
  obtain ⟨_, _, _, ⟨k₁₂, hreg12⟩, hout⟩ := hvalid
  have hCcard : (C₁ ∪ C₂).card = 4 := by
    rw [card_union_of_disjoint hdisj, hcard₁, hcard₂]
  have hGM : IsGMValid G (C₁ ∪ C₂) := by
    rw [isGMValid_def]
    refine ⟨⟨k₁₂, hreg12⟩, fun x hx ↦ ?_⟩
    rw [hCcard]
    have hsplit : (G.neighborFinset x ∩ (C₁ ∪ C₂)).card =
        (G.neighborFinset x ∩ C₁).card + (G.neighborFinset x ∩ C₂).card := by
      rw [inter_union_distrib_left, card_union_of_disjoint]
      exact hdisj.mono inter_subset_right inter_subset_right
    have hle₁ : (G.neighborFinset x ∩ C₁).card ≤ 2 :=
      hcard₁ ▸ card_le_card inter_subset_right
    rcases hout x hx with heq | hC₁ | hC₂
    · omega
    · rw [hC₁, hcard₁]; omega
    · rw [hC₂, hcard₂]; omega
  refine ⟨hGM, ?_⟩
  obtain ⟨a₁, a₂, ha, rfl⟩ := card_eq_two.mp hcard₁
  obtain ⟨b₁, b₂, hb, rfl⟩ := card_eq_two.mp hcard₂
  let σ : Equiv.Perm V := pairSwap a₁ a₂ b₁ b₂
  have hσ_memC : ∀ {u}, u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ↔
      σ u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} := fun {u} ↦ by
    by_cases hu : u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂}
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hu⟩
      simp only [mem_union, mem_insert, mem_singleton] at hu ⊢
      rcases hu with (rfl | rfl) | (rfl | rfl) <;>
        simp [σ, pairSwap_apply_fst_left hdisj, pairSwap_apply_fst_right hdisj,
          pairSwap_apply_snd_left hdisj, pairSwap_apply_snd_right hdisj]
    · rw [pairSwap_apply_of_notMem hu]
  refine ⟨{ toEquiv := σ, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  by_cases hu : u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} <;>
    by_cases hv : v ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂}
  · have hσu := hσ_memC.mp hu
    have hσv := hσ_memC.mp hv
    have hntog : ¬((σ u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          σ v ∉ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          (G.neighborFinset (σ v) ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
           G.neighborFinset (σ v) ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂})) ∨
        (σ v ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          σ u ∉ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          (G.neighborFinset (σ u) ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
           G.neighborFinset (σ u) ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂}))) := by
      rintro (⟨_, h, _⟩ | ⟨_, h, _⟩)
      · exact absurd hσv h
      · exact absurd hσu h
    rw [wqhSwitch_adj, gmSwitch_adj,
      ite_eq_right_iff.mpr (fun hp ↦ False.elim (hntog hp)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨fun _ ↦ hv, fun _ ↦ hu⟩))]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact and_congr_right fun _ ↦ pair_swap_adj_inside ha hb hdisj hb_left hb_right hu hv
  · exact pair_swap_adj_cross ha hb hdisj hu hv (hout v hv)
  · rw [(wqhSwitch G {a₁, a₂} {b₁, b₂}).adj_comm,
      (gmSwitch G ({a₁, a₂} ∪ {b₁, b₂})).adj_comm]
    exact pair_swap_adj_cross ha hb hdisj hv hu (hout u hu)
  · have hntog : ¬((u ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          v ∉ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          (G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
           G.neighborFinset v ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂})) ∨
        (v ∈ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          u ∉ ({a₁, a₂} : Finset V) ∪ {b₁, b₂} ∧
          (G.neighborFinset u ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {a₁, a₂} ∨
           G.neighborFinset u ∩ ({a₁, a₂} ∪ {b₁, b₂}) = {b₁, b₂}))) := by
      rintro (⟨h, _, _⟩ | ⟨h, _, _⟩)
      · exact absurd h hu
      · exact absurd h hv
    rw [pairSwap_apply_of_notMem hu, pairSwap_apply_of_notMem hv,
      wqhSwitch_adj, gmSwitch_adj,
      ite_eq_right_iff.mpr (fun hp ↦ False.elim (hntog hp)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨fun h ↦ False.elim (hu h),
        fun h ↦ False.elim (hv h)⟩))]

end MunemasaIso

/-! ### 3. Incremental Degree-Spread Pruning Bounds (Section 2.2) -/

section PruningBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of neighbors of `v` in `G` that lie in `S`. -/
def inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ S).card

/-- Definitional expansion of `inducedDeg`. -/
theorem inducedDeg_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDeg G S v = (G.neighborFinset v ∩ S).card := rfl

/-- Minimum induced degree of a vertex in `S` within `G[S]`. -/
def minInducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : S.Nonempty) : ℕ :=
  S.inf' hS (inducedDeg G S)

/-- Definitional expansion of `minInducedDeg`. -/
theorem minInducedDeg_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : S.Nonempty) :
    minInducedDeg G S hS = S.inf' hS (inducedDeg G S) := rfl

/-- Maximum induced degree of a vertex in `S` within `G[S]`. -/
def maxInducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : S.Nonempty) : ℕ :=
  S.sup' hS (inducedDeg G S)

/-- Definitional expansion of `maxInducedDeg`. -/
theorem maxInducedDeg_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : S.Nonempty) :
    maxInducedDeg G S hS = S.sup' hS (inducedDeg G S) := rfl

/-- Minimum number of neighbors in `A` over vertices in `B`. -/
def minInducedDegTo (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hB : B.Nonempty) : ℕ :=
  B.inf' hB (inducedDeg G A)

/-- Definitional expansion of `minInducedDegTo`. -/
theorem minInducedDegTo_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hB : B.Nonempty) :
    minInducedDegTo G A B hB = B.inf' hB (inducedDeg G A) := rfl

/-- Maximum number of neighbors in `A` over vertices in `B`. -/
def maxInducedDegTo (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hB : B.Nonempty) : ℕ :=
  B.sup' hB (inducedDeg G A)

/-- Definitional expansion of `maxInducedDegTo`. -/
theorem maxInducedDegTo_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hB : B.Nonempty) :
    maxInducedDegTo G A B hB = B.sup' hB (inducedDeg G A) := rfl

private lemma inducedDegTo_spread_le_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {A C B : Finset V} (hAC : A ⊆ C) (hB : B.Nonempty) {k : ℕ}
    (hreg : ∀ u ∈ B, inducedDeg G C u = k) :
    maxInducedDegTo G A B hB - minInducedDegTo G A B hB ≤ C.card - A.card := by
  have hle_k : maxInducedDegTo G A B hB ≤ k := by
    rw [maxInducedDegTo_def, sup'_le_iff]
    intro u hu
    calc inducedDeg G A u ≤ inducedDeg G C u :=
          card_le_card (inter_subset_inter_left hAC)
      _ = k := hreg u hu
  have hk_le : k ≤ minInducedDegTo G A B hB + (C.card - A.card) := by
    obtain ⟨w, hwB, hw_eq⟩ := exists_mem_eq_inf' hB (inducedDeg G A)
    have hdecomp : C = A ∪ (C \ A) := (union_sdiff_of_subset hAC).symm
    have hsub : G.neighborFinset w ∩ C ⊆ (G.neighborFinset w ∩ A) ∪ (C \ A) := by
      intro z hz
      rw [mem_inter, hdecomp, mem_union] at hz
      rcases hz.2 with hzA | hzCA
      · exact mem_union_left _ (mem_inter.mpr ⟨hz.1, hzA⟩)
      · exact mem_union_right _ hzCA
    have hcard_le : (G.neighborFinset w ∩ C).card ≤
        (G.neighborFinset w ∩ A).card + (C \ A).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hsdiff : (C \ A).card + A.card = C.card := card_sdiff_add_card_eq_card hAC
    have hregw := hreg w hwB
    rw [minInducedDegTo_def, hw_eq]
    rw [inducedDeg_def] at hregw ⊢
    omega
  omega

/-- Incremental degree-spread bound inside a regular part `C`: for any nonempty subset `S ⊆ C`,
the spread `maxInducedDeg G S hS - minInducedDeg G S hS` is at most `C.card - S.card`. Applied to
`C₁` (`|C₁| = ℓ`, `|S| = m ≤ ℓ`) this gives `K₁(m) - k₁(m) ≤ ℓ - m`, and applied to `C₂`
(`|C₂| = ℓ`, `|S| = m - ℓ`) this gives `K₂(m) - k₂(m) ≤ 2ℓ - m`. -/
theorem induced_deg_spread_le_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} (hSC : S ⊆ C) (hS : S.Nonempty) {k : ℕ}
    (hreg : (G.induce (C : Set V)).IsRegularOfDegree k) :
    maxInducedDeg G S hS - minInducedDeg G S hS ≤ C.card - S.card := by
  have hregC : ∀ u ∈ S, inducedDeg G C u = k := by
    intro u hu
    have huC : u ∈ C := hSC hu
    rw [inducedDeg_def]
    have hdeg := hreg ⟨u, huC⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    refine Eq.trans ?_ hdeg
    refine Finset.card_bij (fun y hy ↦ ⟨y, (mem_inter.mp hy).2⟩)
      (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.mk.inj h) (fun y hy ↦ ?_)
    · rw [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype]
      exact (mem_neighborFinset G u y).mp (mem_inter.mp hy).1
    · rw [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype] at hy
      exact ⟨y.1, mem_inter.mpr ⟨(mem_neighborFinset G u y.1).mpr hy, y.2⟩, rfl⟩
  exact inducedDegTo_spread_le_sub hSC hS hregC

/-- Incremental bipartite right-degree equality: if `T ⊆ C₂` is nonempty and every vertex in `C₂`
has `b` neighbors in `C₁`, then `maxInducedDegTo G C₁ T hT = minInducedDegTo G C₁ T hT`
(`K_{21}(m) = k_{21}(m)`). -/
theorem bipartite_deg_right_eq_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ T : Finset V} (hTC₂ : T ⊆ C₂) (hT : T.Nonempty)
    {b : ℕ} (hb : ∀ v ∈ C₂, (G.neighborFinset v ∩ C₁).card = b) :
    maxInducedDegTo G C₁ T hT = minInducedDegTo G C₁ T hT := by
  have hspread := inducedDegTo_spread_le_sub (Subset.refl C₁) hT (fun v hv ↦ hb v (hTC₂ hv))
  have hle : minInducedDegTo G C₁ T hT ≤ maxInducedDegTo G C₁ T hT := by
    obtain ⟨v₀, hv₀⟩ := hT
    exact le_trans (inf'_le (inducedDeg G C₁) hv₀) (le_sup' (inducedDeg G C₁) hv₀)
  omega

/-- Incremental bipartite left-degree spread bound: if `C₁` is nonempty, `T ⊆ C₂`, and every
vertex in `C₁` has `b` neighbors in `C₂`, then
`maxInducedDegTo G T C₁ hC₁ - minInducedDegTo G T C₁ hC₁ ≤ C₂.card - T.card`
(`K_{12}(m) - k_{12}(m) ≤ 2ℓ - m`). -/
theorem bipartite_deg_left_spread_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ T : Finset V} (hC₁ : C₁.Nonempty) (hTC₂ : T ⊆ C₂)
    {b : ℕ} (hb : ∀ u ∈ C₁, (G.neighborFinset u ∩ C₂).card = b) :
    maxInducedDegTo G T C₁ hC₁ - minInducedDegTo G T C₁ hC₁ ≤ C₂.card - T.card :=
  inducedDegTo_spread_le_sub hTC₂ hC₁ hb

end PruningBounds

/-! ### 4. Non-Vacuity Witness on the Triangular Graph `T(6)` (`SRG(15, 8, 4, 4)`) -/

section TriangularSixWitness

/-- First `2`-vertex part `{{0, 1}, {0, 2}}` of a `(2, 2, 11)` WQH partition on the triangular
graph `T(6)`. -/
def triangularSixWQHPart1 : Finset {e : Finset (Fin 6) // e.card = 2} :=
  {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩}

/-- Definitional expansion of `triangularSixWQHPart1`. -/
theorem triangularSixWQHPart1_def :
    triangularSixWQHPart1 = {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩} := rfl

/-- Second `2`-vertex part `{{2, 3}, {1, 3}}` of a `(2, 2, 11)` WQH partition on the triangular
graph `T(6)`. -/
def triangularSixWQHPart2 : Finset {e : Finset (Fin 6) // e.card = 2} :=
  {⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩}

/-- Definitional expansion of `triangularSixWQHPart2`. -/
theorem triangularSixWQHPart2_def :
    triangularSixWQHPart2 = {⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩} := rfl

/-- `(triangularSixWQHPart1, triangularSixWQHPart2)` is a valid `(2, 2, 11)` WQH switching
partition on `T(6)`. -/
theorem isWQHValid_triangularSix :
    IsWQHValid (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines)
      triangularSixWQHPart1 triangularSixWQHPart2 := by
  rw [isWQHValid_def]
  exact ⟨by decide, by decide,
    ⟨1, fun ⟨v, hv⟩ ↦ by revert v hv; decide, fun ⟨v, hv⟩ ↦ by revert v hv; decide⟩,
    ⟨2, fun ⟨v, hv⟩ ↦ by revert v hv; decide⟩,
    by decide⟩

/-- WQH switching on `(triangularSixWQHPart1, triangularSixWQHPart2)` produces a graph distinct
from `T(6)` (witnessed by `{0, 4}`). -/
theorem wqhSwitch_triangularSix_ne_self :
    wqhSwitch (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines)
      triangularSixWQHPart1 triangularSixWQHPart2 ≠
      BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines := by
  rw [wqhSwitch_ne_self_iff _ _ _ (by decide)]
  exact ⟨⟨{0, 4}, by decide⟩, by decide⟩

/-- The `4`-vertex union `triangularSixWQHPart1 ∪ triangularSixWQHPart2` is a valid Godsil–McKay
switching partition on `T(6)`. -/
theorem isGMValid_triangularSix :
    IsGMValid (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines)
      (triangularSixWQHPart1 ∪ triangularSixWQHPart2) :=
  (gm_wqh_isomorphic_of_card_four
    (by decide : Disjoint triangularSixWQHPart1 triangularSixWQHPart2)
    (by decide : triangularSixWQHPart1.card = 2)
    (by decide : triangularSixWQHPart2.card = 2)
    isWQHValid_triangularSix).1

/-- Godsil–McKay switching on `triangularSixWQHPart1 ∪ triangularSixWQHPart2` produces a graph
distinct from `T(6)` (witnessed by `{0, 4}`). -/
theorem gmSwitch_triangularSix_ne_self :
    gmSwitch (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines)
      (triangularSixWQHPart1 ∪ triangularSixWQHPart2) ≠
      BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines := by
  rw [gmSwitch_ne_self_iff _ _ (by decide)]
  exact ⟨⟨{0, 4}, by decide⟩, by decide⟩

/-- Non-vacuity witness on `T(6)` (`SRG(15, 8, 4, 4)`): there exist disjoint `2`-element vertex
sets `C₁, C₂` such that `(C₁, C₂)` is WQH-valid with `wqhSwitch G C₁ C₂ ≠ G`, `C = C₁ ∪ C₂`
(`|C| = 4`) is GM-valid with `gmSwitch G C ≠ G`, and both switched graphs are `SRG(15, 8, 4, 4)`. -/
theorem exists_nonTrivial_gm_and_wqh_switch_triangularSix :
    ∃ C₁ C₂ : Finset {e : Finset (Fin 6) // e.card = 2},
      Disjoint C₁ C₂ ∧ C₁.card = 2 ∧ C₂.card = 2 ∧
      IsWQHValid (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines) C₁ C₂ ∧
      wqhSwitch (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines) C₁ C₂ ≠
        BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines ∧
      (wqhSwitch (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines)
        C₁ C₂).IsSRGWith 15 8 4 4 ∧
      IsGMValid (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines) (C₁ ∪ C₂) ∧
      gmSwitch (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines) (C₁ ∪ C₂) ≠
        BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines ∧
      (gmSwitch (BlockIncidence.collinearityGraph BlockIncidence.triangularSixPGLines)
        (C₁ ∪ C₂)).IsSRGWith 15 8 4 4 := by
  refine ⟨triangularSixWQHPart1, triangularSixWQHPart2, by decide, by decide, by decide,
    isWQHValid_triangularSix, wqhSwitch_triangularSix_ne_self,
    wqh_switching_isSRGWith BlockIncidence.isSRGWith_collinearityGraph_triangularSixPGLines
      (by omega) (by omega) isWQHValid_triangularSix,
    isGMValid_triangularSix, gmSwitch_triangularSix_ne_self,
    gm_switching_isSRGWith BlockIncidence.isSRGWith_collinearityGraph_triangularSixPGLines
      (by omega) (by omega) isGMValid_triangularSix⟩

end TriangularSixWitness

end Papers.arxiv_2012_08390
