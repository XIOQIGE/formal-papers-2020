module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.lipics_mfcs_2020_62.Zaslavsky
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Hypercubes, Eigenspace Vectors, and Huang's Theorem via Linear Dependencies

This module formalizes Sections 2.1, 4, 4.1, 4.2, 4.3, and 6.3 of Sophie Laplante, Reza Naserasr,
and Anupa Sunny, *Sensitivity Lower Bounds from Linear Dependencies* (LIPIcs MFCS 2020,
`lipics-mfcs-2020-62`, DOI: `10.4230/LIPIcs.MFCS.2020.62`).

## Main definitions

- `Papers.lipics_mfcs_2020_62.evenVertices`, `oddVertices`: the bipartition `U_n^{even}`,
  `U_n^{odd}` of the `n`-dimensional Boolean hypercube `H_n`.
- `Papers.lipics_mfcs_2020_62.HypercubeSignature`: a `±1` edge signature on `H_n` in which every
  4-cycle has product `-1`.
- `Papers.lipics_mfcs_2020_62.canonicalSignature`: the inductive negative-4-cycle signature of
  Section 4.1.
- `Papers.lipics_mfcs_2020_62.vecPlus`, `vecMinus`, `subspacePlus`, `subspaceMinus`: the vectors
  `x⁺`, `x⁻` and subspaces `V⁺`, `V⁻` of Definition 9.
- `Papers.lipics_mfcs_2020_62.inducedNeighbors`, `inducedDegree`: neighborhoods `N^S(x)` and
  degrees `d_S(x)` in the subgraph of `H_n` induced on `S`.
- `Papers.lipics_mfcs_2020_62.signedAdjMatrix`: the signed adjacency matrix `A` of `(H_n, σ)`.

## Main results

- `Papers.lipics_mfcs_2020_62.card_hypercubeSignature`: there are exactly `2 ^ (2 ^ n - 1)`
  negative-4-cycle signatures on `H_n` (Section 4.1).
- `Papers.lipics_mfcs_2020_62.observation10_degree_ge_sqrt_of_linear_dep`: Observation 10.
- `Papers.lipics_mfcs_2020_62.proposition13_vecPlus_linearIndependent`,
  `proposition13_vecMinus_linearIndependent`: Proposition 13.
- `Papers.lipics_mfcs_2020_62.corollary14_finrank_ge`: Corollary 14.
- `Papers.lipics_mfcs_2020_62.proposition15_orthogonal`: Proposition 15.
- `Papers.lipics_mfcs_2020_62.proposition11_finrank_eq`: Proposition 11.
- `Papers.lipics_mfcs_2020_62.signedAdjMatrix_sq`, `signedAdjMatrix_factor_zero`: Section 4.3.
- `Papers.lipics_mfcs_2020_62.theorem1_huang`: Theorem 1 (Huang's induced subgraph theorem).
- `Papers.lipics_mfcs_2020_62.minimal_linear_dependency`,
  `orthogonal_vecPlus_of_same_parity`, `linearIndependent_halfCube`: Section 6.3.
-/

public section

namespace Papers.lipics_mfcs_2020_62

open Cslib Cslib.BitString Finset Function SimpleGraph

/-! ### Section 2.1: The Boolean hypercube and its bipartition -/

/-- Flipping coordinate `i` of a bit string `x`. -/
def flipBit {n : ℕ} (x : BitString n) (i : Fin n) : BitString n :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` twice returns `x`. -/
@[simp]
theorem flipBit_flipBit {n : ℕ} (x : BitString n) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  simp [flipBit]

/-- Flipping distinct coordinates commutes. -/
theorem flipBit_comm {n : ℕ} (x : BitString n) {i j : Fin n} (hij : i ≠ j) :
    flipBit (flipBit x i) j = flipBit (flipBit x j) i := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [flipBit, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [flipBit, hki]
    · simp [flipBit, hki, hkj]

/-- Flipping a coordinate produces an adjacent vertex in `hypercubeGraph n`. -/
theorem adj_flipBit {n : ℕ} (x : BitString n) (i : Fin n) :
    (hypercubeGraph n).Adj x (flipBit x i) :=
  hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩

/-- `flipBit x` is injective in the flipped coordinate. -/
theorem flipBit_injective {n : ℕ} (x : BitString n) : Function.Injective (flipBit x) :=
  update_not_injective x

/-- Flipping a coordinate always changes the vertex. -/
theorem flipBit_ne {n : ℕ} (x : BitString n) (i : Fin n) : flipBit x i ≠ x :=
  (adj_flipBit x i).ne.symm

/-- Value of `flipBit x i` at coordinate `i`. -/
@[simp]
theorem flipBit_apply_self {n : ℕ} (x : BitString n) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- Value of `flipBit x i` at coordinates `j ≠ i`. -/
theorem flipBit_apply_of_ne {n : ℕ} (x : BitString n) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- `fun x => flipBit x i` is injective. -/
theorem flipBit_injective_left {n : ℕ} (i : Fin n) :
    Function.Injective (fun x : BitString n => flipBit x i) := by
  intro x y h
  have := congrArg (fun z => flipBit z i) h
  simpa using this

/-- Adjacency in `hypercubeGraph n` via `flipBit`. -/
theorem adj_iff_exists_flipBit {n : ℕ} {x y : BitString n} :
    (hypercubeGraph n).Adj x y ↔ ∃ i : Fin n, flipBit x i = y := by
  simp only [flipBit, hypercubeGraph_adj_iff_exists_update_not, eq_comm]

/-- The set `U_n^{even}` of even-parity vertices of `H_n`. -/
def evenVertices (n : ℕ) : Finset (BitString n) :=
  univ.filter fun x => parity n x = false

/-- The set `U_n^{odd}` of odd-parity vertices of `H_n`. -/
def oddVertices (n : ℕ) : Finset (BitString n) :=
  univ.filter fun x => parity n x = true

/-- Membership in `evenVertices n` is equivalent to `parity n x = false`. -/
@[simp]
theorem mem_evenVertices {n : ℕ} {x : BitString n} :
    x ∈ evenVertices n ↔ parity n x = false := by
  simp [evenVertices]

/-- Membership in `oddVertices n` is equivalent to `parity n x = true`. -/
@[simp]
theorem mem_oddVertices {n : ℕ} {x : BitString n} :
    x ∈ oddVertices n ↔ parity n x = true := by
  simp [oddVertices]

/-- A vertex belongs to `evenVertices n` iff its Hamming weight is even. -/
theorem mem_evenVertices_iff_even_hammingNorm {n : ℕ} {x : BitString n} :
    x ∈ evenVertices n ↔ Even (hammingNorm x) := by
  rw [mem_evenVertices, parity, parityOn, decide_eq_false_iff_not, hammingNorm,
    Nat.even_iff]
  have h : #{i ∈ (univ : Finset (Fin n)) | x i = true} = #{i : Fin n | x i ≠ false} := by
    congr 1; ext i; cases x i <;> simp
  change ¬ (#{i ∈ (univ : Finset (Fin n)) | x i = true} % 2 = 1) ↔
    (#{i : Fin n | x i ≠ false} % 2 = 0)
  rw [h]
  omega

/-- A vertex belongs to `oddVertices n` iff its Hamming weight is odd. -/
theorem mem_oddVertices_iff_odd_hammingNorm {n : ℕ} {x : BitString n} :
    x ∈ oddVertices n ↔ Odd (hammingNorm x) := by
  rw [mem_oddVertices, parity, parityOn, decide_eq_true_eq, hammingNorm, Nat.odd_iff]
  have h : #{i ∈ (univ : Finset (Fin n)) | x i = true} = #{i : Fin n | x i ≠ false} := by
    congr 1; ext i; cases x i <;> simp
  change #{i ∈ (univ : Finset (Fin n)) | x i = true} % 2 = 1 ↔
    #{i : Fin n | x i ≠ false} % 2 = 1
  rw [h]

/-- For `1 ≤ n`, `U_n^{even}` has size `2 ^ (n - 1)`. -/
theorem card_evenVertices {n : ℕ} (hn : 1 ≤ n) : #(evenVertices n) = 2 ^ (n - 1) :=
  card_filter_parity_eq_false hn

/-- For `1 ≤ n`, `U_n^{odd}` has size `2 ^ (n - 1)`. -/
theorem card_oddVertices {n : ℕ} (hn : 1 ≤ n) : #(oddVertices n) = 2 ^ (n - 1) :=
  card_filter_parity_eq_true hn

/-- `U_n^{even}` and `U_n^{odd}` are disjoint. -/
theorem disjoint_evenVertices_oddVertices (n : ℕ) :
    Disjoint (evenVertices n) (oddVertices n) := by
  rw [Finset.disjoint_left]
  intro x he ho
  rw [mem_evenVertices] at he
  rw [mem_oddVertices] at ho
  rw [he] at ho
  exact Bool.false_ne_true ho

/-- `U_n^{even} ∪ U_n^{odd}` is the whole vertex set of `H_n`. -/
theorem evenVertices_union_oddVertices (n : ℕ) :
    evenVertices n ∪ oddVertices n = univ := by
  ext x
  cases hx : parity n x <;> simp [hx]

/-- Adjacent vertices in `H_n` have opposite parities. -/
theorem parity_ne_of_adj {n : ℕ} {x y : BitString n} (h : (hypercubeGraph n).Adj x y) :
    parity n x ≠ parity n y := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h
  rw [parity_update_not]
  cases parity n x <;> decide

/-- `U_n^{even}` is an independent set of `H_n`. -/
theorem evenVertices_isIndepSet (n : ℕ) :
    (hypercubeGraph n).IsIndepSet (evenVertices n : Set (BitString n)) := by
  intro x hx y hy _ hadj
  have hp := parity_ne_of_adj hadj
  rw [Finset.mem_coe, mem_evenVertices] at hx hy
  exact hp (hx.trans hy.symm)

/-- `U_n^{odd}` is an independent set of `H_n`. -/
theorem oddVertices_isIndepSet (n : ℕ) :
    (hypercubeGraph n).IsIndepSet (oddVertices n : Set (BitString n)) := by
  intro x hx y hy _ hadj
  have hp := parity_ne_of_adj hadj
  rw [Finset.mem_coe, mem_oddVertices] at hx hy
  exact hp (hx.trans hy.symm)

/-- The neighborhood `N^S(x)` of `x` in the subgraph of `H_n` induced by `S`. -/
def inducedNeighbors {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    Finset (BitString n) :=
  S.filter fun y => (hypercubeGraph n).Adj x y

/-- The degree `d_S(x) = |N^S(x)|` of `x` in the subgraph of `H_n` induced by `S`. -/
def inducedDegree {n : ℕ} (S : Finset (BitString n)) (x : BitString n) : ℕ :=
  #(inducedNeighbors S x)

/-- Definition lemma for `inducedDegree` across modules. -/
theorem inducedDegree_eq_card {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    inducedDegree S x = #(inducedNeighbors S x) := by
  rw [inducedDegree]

/-- Membership in `inducedNeighbors S x`. -/
@[simp]
theorem mem_inducedNeighbors {n : ℕ} {S : Finset (BitString n)} {x y : BitString n} :
    y ∈ inducedNeighbors S x ↔ y ∈ S ∧ (hypercubeGraph n).Adj x y := by
  simp [inducedNeighbors]

/-- `inducedNeighbors S x` is the image of `{i | flipBit x i ∈ S}` under `flipBit x`. -/
theorem inducedNeighbors_eq_image_flipBit {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    inducedNeighbors S x = (univ.filter fun i : Fin n => flipBit x i ∈ S).image (flipBit x) := by
  ext y
  simp only [mem_inducedNeighbors, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hyS, hadj⟩
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    exact ⟨i, hyS, rfl⟩
  · rintro ⟨i, hiS, rfl⟩
    exact ⟨hiS, adj_flipBit x i⟩

/-- `inducedDegree S x` equals the number of coordinates `i` such that `flipBit x i ∈ S`. -/
theorem inducedDegree_eq_card_flipBit {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    inducedDegree S x = #(univ.filter fun i : Fin n => flipBit x i ∈ S) := by
  rw [inducedDegree, inducedNeighbors_eq_image_flipBit,
    card_image_of_injective _ (flipBit_injective x)]

/-- Every vertex has degree at most `n` in any induced subgraph of `H_n`. -/
theorem inducedDegree_le_dim {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    inducedDegree S x ≤ n := by
  rw [inducedDegree_eq_card_flipBit]
  exact (card_filter_le _ _).trans_eq (by simp)

/-- Monotonicity of `inducedNeighbors` in the vertex set. -/
theorem inducedNeighbors_mono {n : ℕ} {S T : Finset (BitString n)} (h : S ⊆ T) (x : BitString n) :
    inducedNeighbors S x ⊆ inducedNeighbors T x :=
  filter_subset_filter _ h

/-- Monotonicity of `inducedDegree` in the vertex set. -/
theorem inducedDegree_mono {n : ℕ} {S T : Finset (BitString n)} (h : S ⊆ T) (x : BitString n) :
    inducedDegree S x ≤ inducedDegree T x :=
  card_le_card (inducedNeighbors_mono h x)

/-! ### Section 4.1: Negative-4-cycle signatures on `H_n` -/

/-- A `±1` edge signature on `H_n` (vanishing on non-edges) such that every 4-cycle has product
`-1`. -/
@[ext]
structure HypercubeSignature (n : ℕ) extends GraphSignature (hypercubeGraph n) where
  /-- Every 4-cycle `(x, x⊕e_i, x⊕e_i⊕e_j, x⊕e_j)` has sign product `-1`. -/
  neg_four_cycle : ∀ (x : BitString n) {i j : Fin n}, i ≠ j →
    sign x (flipBit x i) * sign (flipBit x i) (flipBit (flipBit x i) j) *
      sign (flipBit (flipBit x i) j) (flipBit x j) * sign (flipBit x j) x = -1

namespace HypercubeSignature

/-- On any 4-cycle, the two length-2 paths between opposite corners have opposite sign products. -/
theorem neg_four_cycle_eq {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) {i j : Fin n}
    (hij : i ≠ j) :
    σ.sign x (flipBit x i) * σ.sign (flipBit x i) (flipBit (flipBit x i) j) =
      -(σ.sign x (flipBit x j) * σ.sign (flipBit x j) (flipBit (flipBit x i) j)) := by
  have h4 := σ.neg_four_cycle x hij
  have hsq1 : σ.sign (flipBit (flipBit x i) j) (flipBit x j) *
      σ.sign (flipBit (flipBit x i) j) (flipBit x j) = 1 := by
    apply σ.sq_eq_one
    rw [flipBit_comm x hij]
    exact (adj_flipBit (flipBit x j) i).symm
  have hsq2 : σ.sign (flipBit x j) x * σ.sign (flipBit x j) x = 1 :=
    σ.sq_eq_one (adj_flipBit x j).symm
  rw [σ.symm x (flipBit x j), σ.symm (flipBit x j) (flipBit (flipBit x i) j)]
  calc σ.sign x (flipBit x i) * σ.sign (flipBit x i) (flipBit (flipBit x i) j)
      = (σ.sign x (flipBit x i) * σ.sign (flipBit x i) (flipBit (flipBit x i) j)) *
          (σ.sign (flipBit (flipBit x i) j) (flipBit x j) *
            σ.sign (flipBit (flipBit x i) j) (flipBit x j)) *
          (σ.sign (flipBit x j) x * σ.sign (flipBit x j) x) := by rw [hsq1, hsq2]; ring
    _ = (σ.sign x (flipBit x i) * σ.sign (flipBit x i) (flipBit (flipBit x i) j) *
          σ.sign (flipBit (flipBit x i) j) (flipBit x j) * σ.sign (flipBit x j) x) *
          (σ.sign (flipBit x j) x * σ.sign (flipBit (flipBit x i) j) (flipBit x j)) := by ring
    _ = (-1) * (σ.sign (flipBit x j) x * σ.sign (flipBit (flipBit x i) j) (flipBit x j)) := by
          rw [h4]
    _ = -(σ.sign (flipBit x j) x * σ.sign (flipBit (flipBit x i) j) (flipBit x j)) := by ring

/-- Inductive construction of the edge sign function on `H_n` from Section 4.1:
in the first copy (`last = false`) inherit `σ_{n-1}`, in the second copy (`last = true`) negate
`σ_{n-1}`, and assign `+1` to all matching edges. -/
def canonicalSignFun : ∀ (n : ℕ), BitString n → BitString n → ℝ
  | 0, _, _ => 0
  | n + 1, x, y =>
    if x (Fin.last n) = y (Fin.last n) then
      signVal (x (Fin.last n)) * canonicalSignFun n (fun i => x i.castSucc) (fun i => y i.castSucc)
    else if (fun i : Fin n => x i.castSucc) = (fun i : Fin n => y i.castSucc) then
      1
    else
      0

private theorem canonicalSignFun_symm : ∀ (n : ℕ) (x y : BitString n),
    canonicalSignFun n x y = canonicalSignFun n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [canonicalSignFun, canonicalSignFun]
    by_cases h1 : x (Fin.last n) = y (Fin.last n)
    · have h2 : y (Fin.last n) = x (Fin.last n) := h1.symm
      conv_lhs => simp only [h1, ↓reduceIte]
      conv_rhs => simp only [h2, ↓reduceIte]
      rw [h1, canonicalSignFun_symm n]
    · have h2 : ¬ (y (Fin.last n) = x (Fin.last n)) := fun h => h1 h.symm
      conv_lhs => simp only [h1, ↓reduceIte]
      conv_rhs => simp only [h2, ↓reduceIte]
      by_cases h3 : (fun i : Fin n => x i.castSucc) = (fun i : Fin n => y i.castSucc)
      · have h4 : (fun i : Fin n => y i.castSucc) = (fun i : Fin n => x i.castSucc) := h3.symm
        conv_lhs => simp only [h3, ↓reduceIte]
        conv_rhs => simp only [h4, ↓reduceIte]
      · have h4 : ¬ ((fun i : Fin n => y i.castSucc) = (fun i : Fin n => x i.castSucc)) :=
          fun h => h3 h.symm
        conv_lhs => simp only [h3, ↓reduceIte]
        conv_rhs => simp only [h4, ↓reduceIte]

private theorem canonicalSignFun_flipBit : ∀ (n : ℕ) (x : BitString n) (i : Fin n),
    canonicalSignFun n x (flipBit x i) =
      ∏ j ∈ univ.filter (fun j : Fin n => i < j), signVal (x j)
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
    refine Fin.lastCases ?_ ?_ i
    · have hne : x (Fin.last n) ≠ flipBit x (Fin.last n) (Fin.last n) := by simp [flipBit]
      have hcast : (fun j : Fin n => x j.castSucc) =
          (fun j : Fin n => flipBit x (Fin.last n) j.castSucc) := by
        funext j; simp [flipBit, Fin.castSucc_ne_last]
      simp only [canonicalSignFun, hne, ↓reduceIte, hcast]
      have hemp : (univ.filter fun j : Fin (n + 1) => Fin.last n < j) = ∅ := by
        ext j; simp [not_lt.mpr (Fin.le_last j)]
      rw [hemp, prod_empty]
    · intro k
      have heq : x (Fin.last n) = flipBit x k.castSucc (Fin.last n) := by
        simp [flipBit, (Fin.castSucc_ne_last k).symm]
      have hsub : (fun j : Fin n => flipBit x k.castSucc j.castSucc) =
          flipBit (fun j : Fin n => x j.castSucc) k := by
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [flipBit]
        · simp [flipBit, hjk, Fin.castSucc_inj]
      simp only [canonicalSignFun, heq, ↓reduceIte, hsub, canonicalSignFun_flipBit n]
      have hsplit : (univ.filter fun j : Fin (n + 1) => k.castSucc < j) =
          insert (Fin.last n)
            ((univ.filter fun j : Fin n => k < j).map Fin.castSuccEmb) := by
        ext j
        refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun m => ?_) j
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map,
          Fin.castSuccEmb_apply, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]
        exact ⟨fun h => Or.inr ⟨m, h, rfl⟩,
          by rintro (h | ⟨a, ha, rfl⟩); exacts [(Fin.castSucc_ne_last m h).elim, ha]⟩
      rw [hsplit, prod_insert (by simp), prod_map, ← heq]
      rfl

private theorem canonicalSignFun_eq_zero_of_not_adj : ∀ (n : ℕ) {x y : BitString n},
    ¬ (hypercubeGraph n).Adj x y → canonicalSignFun n x y = 0
  | 0, _, _, _ => rfl
  | n + 1, x, y, hnot => by
    simp only [canonicalSignFun]
    by_cases hlast : x (Fin.last n) = y (Fin.last n)
    · simp only [hlast, ↓reduceIte]
      have hnot' : ¬ (hypercubeGraph n).Adj (fun i => x i.castSucc) (fun i => y i.castSucc) := by
        intro hadj
        apply hnot
        rw [hypercubeGraph_adj_iff_exists_update_not] at hadj ⊢
        obtain ⟨i, hi⟩ := hadj
        refine ⟨i.castSucc, funext fun j => ?_⟩
        refine Fin.lastCases (by simp [hlast, (Fin.castSucc_ne_last i).symm]) (fun m => ?_) j
        have hm := congrFun hi m
        by_cases hmi : m = i
        · subst hmi; simpa using hm
        · simp only [Function.update_of_ne hmi] at hm
          rw [Function.update_of_ne (by simpa [Fin.castSucc_inj] using hmi), hm]
      rw [canonicalSignFun_eq_zero_of_not_adj n hnot', mul_zero]
    · simp only [hlast, ↓reduceIte]
      by_cases hcast : (fun i : Fin n => x i.castSucc) = (fun i : Fin n => y i.castSucc)
      · exfalso; apply hnot
        rw [hypercubeGraph_adj_iff_exists_update_not]
        refine ⟨Fin.last n, funext fun j => Fin.lastCases ?_ ?_ j⟩
        · simp only [Function.update_self]
          cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n) <;> simp_all
        · intro m; rw [Function.update_of_ne (Fin.castSucc_ne_last m), congrFun hcast m]
      · simp [hcast]

/-- The inductive negative-4-cycle signature of Section 4.1 on `H_n`. -/
def canonicalSignature (n : ℕ) : HypercubeSignature n where
  sign := canonicalSignFun n
  symm := canonicalSignFun_symm n
  sq_eq_one {x y} hadj := by
    obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    change canonicalSignFun n x (flipBit x i) * canonicalSignFun n x (flipBit x i) = 1
    rw [canonicalSignFun_flipBit, ← prod_mul_distrib]
    exact prod_eq_one fun j _ => signVal_mul_self (x j)
  eq_zero_of_not_adj {x y} hnot := canonicalSignFun_eq_zero_of_not_adj n hnot
  neg_four_cycle x {i j} hij := by
    have hprod_aux (a b : Fin n) (hab : a < b) :
        canonicalSignFun n x (flipBit x a) *
          canonicalSignFun n (flipBit x a) (flipBit (flipBit x a) b) *
          canonicalSignFun n (flipBit (flipBit x a) b) (flipBit x b) *
          canonicalSignFun n (flipBit x b) x = -1 := by
      have hsym1 : canonicalSignFun n (flipBit (flipBit x a) b) (flipBit x b) =
          canonicalSignFun n (flipBit x b) (flipBit (flipBit x b) a) := by
        rw [flipBit_comm x hab.ne, canonicalSignFun_symm]
      have hsym2 : canonicalSignFun n (flipBit x b) x = canonicalSignFun n x (flipBit x b) :=
        canonicalSignFun_symm n _ _
      rw [hsym1, hsym2, canonicalSignFun_flipBit, canonicalSignFun_flipBit,
        canonicalSignFun_flipBit, canonicalSignFun_flipBit]
      have hba : (∏ k ∈ univ.filter (fun k : Fin n => b < k), signVal (flipBit x a k)) =
          ∏ k ∈ univ.filter (fun k : Fin n => b < k), signVal (x k) := by
        refine prod_congr rfl fun k hk => ?_
        have hka : k ≠ a := by
          have : b < k := (mem_filter.mp hk).2
          exact ne_of_gt (hab.trans this)
        simp [flipBit, hka]
      have hab_mem : b ∈ univ.filter (fun k : Fin n => a < k) := by simp [hab]
      have hab_flip : (∏ k ∈ univ.filter (fun k : Fin n => a < k), signVal (flipBit x b k)) =
          -(∏ k ∈ univ.filter (fun k : Fin n => a < k), signVal (x k)) := by
        rw [← mul_prod_erase _ _ hab_mem, ← mul_prod_erase _ _ hab_mem]
        have hrest : (∏ k ∈ (univ.filter (fun k : Fin n => a < k)).erase b,
            signVal (flipBit x b k)) =
            ∏ k ∈ (univ.filter (fun k : Fin n => a < k)).erase b, signVal (x k) := by
          refine prod_congr rfl fun k hk => ?_
          simp [flipBit, (mem_erase.mp hk).1]
        rw [hrest]
        simp [flipBit]
      rw [hba, hab_flip]
      set Pa := ∏ k ∈ univ.filter (fun k : Fin n => a < k), signVal (x k)
      set Pb := ∏ k ∈ univ.filter (fun k : Fin n => b < k), signVal (x k)
      have hPa : Pa * Pa = 1 := by
        rw [← prod_mul_distrib]; exact prod_eq_one fun k _ => signVal_mul_self (x k)
      have hPb : Pb * Pb = 1 := by
        rw [← prod_mul_distrib]; exact prod_eq_one fun k _ => signVal_mul_self (x k)
      calc Pa * Pb * (-Pa) * Pb = -(Pa * Pa) * (Pb * Pb) := by ring
        _ = -(1) * 1 := by rw [hPa, hPb]
        _ = -1 := by ring
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hprod_aux i j hlt
    · have h := hprod_aux j i hgt
      rw [flipBit_comm x hij.symm] at h
      rw [canonicalSignFun_symm n x (flipBit x i),
        canonicalSignFun_symm n (flipBit x i) (flipBit (flipBit x i) j),
        canonicalSignFun_symm n (flipBit (flipBit x i) j) (flipBit x j),
        canonicalSignFun_symm n (flipBit x j) x]
      calc canonicalSignFun n (flipBit x i) x *
            canonicalSignFun n (flipBit (flipBit x i) j) (flipBit x i) *
            canonicalSignFun n (flipBit x j) (flipBit (flipBit x i) j) *
            canonicalSignFun n x (flipBit x j)
          = canonicalSignFun n x (flipBit x j) *
            canonicalSignFun n (flipBit x j) (flipBit (flipBit x i) j) *
            canonicalSignFun n (flipBit (flipBit x i) j) (flipBit x i) *
            canonicalSignFun n (flipBit x i) x := by ring
        _ = -1 := h

/-- Switching a hypercube signature `σ` by a vertex subset (encoded as `s : BitString n → Bool`). -/
def switchSignature {n : ℕ} (σ : HypercubeSignature n) (s : BitString n → Bool) :
    HypercubeSignature n where
  sign x y := signVal (s x) * signVal (s y) * σ.sign x y
  symm x y := by rw [σ.symm]; ring
  sq_eq_one {x y} hadj := by
    have hsx := signVal_mul_self (s x)
    have hsy := signVal_mul_self (s y)
    have hσ := σ.sq_eq_one hadj
    calc (signVal (s x) * signVal (s y) * σ.sign x y) *
          (signVal (s x) * signVal (s y) * σ.sign x y)
        = (signVal (s x) * signVal (s x)) * (signVal (s y) * signVal (s y)) *
          (σ.sign x y * σ.sign x y) := by ring
      _ = 1 * 1 * 1 := by rw [hsx, hsy, hσ]
      _ = 1 := by ring
  eq_zero_of_not_adj {x y} hnot := by rw [σ.eq_zero_of_not_adj hnot, mul_zero]
  neg_four_cycle x {i j} hij := by
    have h4 := σ.neg_four_cycle x hij
    have h1 := signVal_mul_self (s x)
    have h2 := signVal_mul_self (s (flipBit x i))
    have h3 := signVal_mul_self (s (flipBit (flipBit x i) j))
    have h4s := signVal_mul_self (s (flipBit x j))
    calc (signVal (s x) * signVal (s (flipBit x i)) * σ.sign x (flipBit x i)) *
          (signVal (s (flipBit x i)) * signVal (s (flipBit (flipBit x i) j)) *
            σ.sign (flipBit x i) (flipBit (flipBit x i) j)) *
          (signVal (s (flipBit (flipBit x i) j)) * signVal (s (flipBit x j)) *
            σ.sign (flipBit (flipBit x i) j) (flipBit x j)) *
          (signVal (s (flipBit x j)) * signVal (s x) * σ.sign (flipBit x j) x)
        = (signVal (s x) * signVal (s x)) *
          (signVal (s (flipBit x i)) * signVal (s (flipBit x i))) *
          (signVal (s (flipBit (flipBit x i) j)) * signVal (s (flipBit (flipBit x i) j))) *
          (signVal (s (flipBit x j)) * signVal (s (flipBit x j))) *
          (σ.sign x (flipBit x i) * σ.sign (flipBit x i) (flipBit (flipBit x i) j) *
            σ.sign (flipBit (flipBit x i) j) (flipBit x j) * σ.sign (flipBit x j) x) := by ring
      _ = 1 * 1 * 1 * 1 * (-1) := by rw [h1, h2, h3, h4s, h4]
      _ = -1 := by ring

/-- Every two negative-4-cycle signatures on `H_n` are switchings of each other (Section 4.1). -/
theorem exists_switchSignature_eq : ∀ {n : ℕ} (σ₁ σ₂ : HypercubeSignature n),
    ∃ s : BitString n → Bool, switchSignature σ₂ s = σ₁
  | 0, σ₁, σ₂ => by
    refine ⟨fun _ => false, ?_⟩
    ext x y
    have hnot : ¬ (hypercubeGraph 0).Adj x y := by
      rw [hypercubeGraph_adj_iff_exists_update_not]
      rintro ⟨i, _⟩
      exact Fin.elim0 i
    simp [switchSignature, σ₁.eq_zero_of_not_adj hnot, σ₂.eq_zero_of_not_adj hnot]
  | n + 1, σ₁, σ₂ => by
    -- Restrict both signatures to the `last = false` face `H_n`.
    let emb : BitString n → BitString (n + 1) := fun x => Fin.snoc x false
    have hadj_emb {x y : BitString n} (h : (hypercubeGraph n).Adj x y) :
        (hypercubeGraph (n + 1)).Adj (emb x) (emb y) := by
      rw [hypercubeGraph_adj_iff_exists_update_not] at h ⊢
      obtain ⟨i, rfl⟩ := h
      refine ⟨i.castSucc, funext fun j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · simp [emb, (Fin.castSucc_ne_last i).symm]
      · intro m
        by_cases hmi : m = i
        · subst hmi; simp [emb]
        · simp [emb, hmi, Fin.castSucc_inj]
    have hflip_emb (x : BitString n) (i : Fin n) :
        emb (flipBit x i) = flipBit (emb x) i.castSucc := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [emb, flipBit, (Fin.castSucc_ne_last i).symm]
      · intro m
        by_cases hmi : m = i
        · subst hmi; simp [emb, flipBit]
        · simp [emb, flipBit, hmi, Fin.castSucc_inj]
    let restrict (σ : HypercubeSignature (n + 1)) : HypercubeSignature n :=
      { sign := fun x y => σ.sign (emb x) (emb y)
        symm := fun x y => σ.symm (emb x) (emb y)
        sq_eq_one := fun h => σ.sq_eq_one (hadj_emb h)
        eq_zero_of_not_adj := fun {x y} hnot => by
          apply σ.eq_zero_of_not_adj
          intro hadj
          apply hnot
          rw [hypercubeGraph_adj_iff_exists_update_not] at hadj ⊢
          obtain ⟨i, hi⟩ := hadj
          refine Fin.lastCases ?_ ?_ i hi
          · intro h0
            have := congrFun h0 (Fin.last n)
            simp [emb] at this
          · intro k hk
            refine ⟨k, funext fun m => ?_⟩
            have := congrFun hk m.castSucc
            by_cases hmk : m = k
            · subst hmk; simpa [emb] using this
            · simpa [emb, hmk, Fin.castSucc_inj] using this
        neg_four_cycle := fun x {i j} hij => by
          have hij' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          have h4 := σ.neg_four_cycle (emb x) hij'
          simpa only [← hflip_emb] using h4 }
    obtain ⟨s₀, hs₀⟩ := exists_switchSignature_eq (restrict σ₁) (restrict σ₂)
    -- Extend `s₀` to the `last = true` face using the matching edges.
    let proj : BitString (n + 1) → BitString n := fun x i => x i.castSucc
    let matchSign : BitString n → Bool := fun x =>
      decide (σ₁.sign (Fin.snoc x false) (Fin.snoc x true) *
        σ₂.sign (Fin.snoc x false) (Fin.snoc x true) = -1)
    let s : BitString (n + 1) → Bool := fun x =>
      if x (Fin.last n) = false then s₀ (proj x) else (s₀ (proj x) ^^ matchSign (proj x))
    have hmatch_adj (x : BitString n) :
        (hypercubeGraph (n + 1)).Adj (Fin.snoc x false) (Fin.snoc x true) := by
      rw [hypercubeGraph_adj_iff_exists_update_not]
      refine ⟨Fin.last n, funext fun j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro m; simp [Fin.castSucc_ne_last]
    have hmatch_val (x : BitString n) :
        signVal (matchSign x) =
          σ₁.sign (Fin.snoc x false) (Fin.snoc x true) *
            σ₂.sign (Fin.snoc x false) (Fin.snoc x true) := by
      have h1 := σ₁.sign_eq_one_or_neg_one (hmatch_adj x)
      have h2 := σ₂.sign_eq_one_or_neg_one (hmatch_adj x)
      have h1ne : (1 : ℝ) ≠ -1 := by norm_num
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp [matchSign, h1, h2, h1ne]
      · simp [matchSign, h1, h2]
      · simp [matchSign, h1, h2]
      · simp [matchSign, h1, h2, h1ne]
    have hsnoc_eq (x : BitString (n + 1)) : Fin.snoc (proj x) (x (Fin.last n)) = x := by
      funext j; exact Fin.lastCases (by simp) (fun m => by simp [proj]) j
    have hs₀_edge {u v : BitString n} :
        signVal (s₀ u) * signVal (s₀ v) * σ₂.sign (emb u) (emb v) = σ₁.sign (emb u) (emb v) := by
      have := congrFun (congrFun (congrArg (fun τ => τ.sign) hs₀) u) v
      simpa [switchSignature, restrict] using this
    refine ⟨s, ?_⟩
    ext x y
    change signVal (s x) * signVal (s y) * σ₂.sign x y = σ₁.sign x y
    by_cases hadj : (hypercubeGraph (n + 1)).Adj x y
    · obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
      refine Fin.lastCases ?_ ?_ i
      · have hproj : proj (Function.update x (Fin.last n) (!x (Fin.last n))) = proj x := by
          funext m; simp [proj, Fin.castSucc_ne_last]
        cases hx : x (Fin.last n)
        · have hx0 : x = (Fin.snoc (proj x) false : BitString (n + 1)) := by
            rw [← hx, hsnoc_eq]
          have hx1 : Function.update x (Fin.last n) (!false) =
              (Fin.snoc (proj x) true : BitString (n + 1)) := by
            funext j
            exact Fin.lastCases (by simp) (fun m => by simp [proj, Fin.castSucc_ne_last]) j
          have hlast : Function.update x (Fin.last n) (!false) (Fin.last n) = true := by simp
          have hproj' : proj (Function.update x (Fin.last n) (!false)) = proj x := by
            simpa [hx] using hproj
          have hsy : s (Function.update x (Fin.last n) (!false)) =
              (s₀ (proj x) ^^ matchSign (proj x)) := by
            simp only [s, hlast, Bool.true_eq_false, ↓reduceIte, hproj']
          have hsx : s x = s₀ (proj x) := by simp [s, hx]
          rw [hsx, hsy, signVal_xor, hmatch_val]
          have h_edge (τ : HypercubeSignature (n + 1)) :
              τ.sign x (Function.update x (Fin.last n) (!false)) =
                τ.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) :=
            congrArg₂ τ.sign hx0 hx1
          rw [h_edge σ₂, h_edge σ₁]
          have hs0 := signVal_mul_self (s₀ (proj x))
          have hσ2 := σ₂.sq_eq_one (hmatch_adj (proj x))
          have : signVal (s₀ (proj x)) * (signVal (s₀ (proj x)) *
              (σ₁.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) *
                σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true))) *
              σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) =
              (signVal (s₀ (proj x)) * signVal (s₀ (proj x))) *
                σ₁.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) *
                (σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) *
                  σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true)) := by ring
          rw [this, hs0, hσ2]; ring
        · have hx1 : x = (Fin.snoc (proj x) true : BitString (n + 1)) := by
            rw [← hx, hsnoc_eq]
          have hx0 : Function.update x (Fin.last n) (!true) =
              (Fin.snoc (proj x) false : BitString (n + 1)) := by
            funext j
            exact Fin.lastCases (by simp) (fun m => by simp [proj, Fin.castSucc_ne_last]) j
          have hsx : s x = (s₀ (proj x) ^^ matchSign (proj x)) := by simp [s, hx]
          have hlast : Function.update x (Fin.last n) (!true) (Fin.last n) = false := by simp
          have hproj' : proj (Function.update x (Fin.last n) (!true)) = proj x := by
            simpa [hx] using hproj
          have hsy : s (Function.update x (Fin.last n) (!true)) = s₀ (proj x) := by
            simp only [s, hlast, ↓reduceIte, hproj']
          rw [hsx, hsy, signVal_xor, hmatch_val]
          have h_edge (τ : HypercubeSignature (n + 1)) :
              τ.sign x (Function.update x (Fin.last n) (!true)) =
                τ.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) :=
            (congrArg₂ τ.sign hx1 hx0).trans (τ.symm _ _)
          rw [h_edge σ₂, h_edge σ₁]
          have hs0 := signVal_mul_self (s₀ (proj x))
          have hσ2 := σ₂.sq_eq_one (hmatch_adj (proj x))
          have : signVal (s₀ (proj x)) *
              (σ₁.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) *
                σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true)) *
              signVal (s₀ (proj x)) *
              σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) =
              (signVal (s₀ (proj x)) * signVal (s₀ (proj x))) *
                σ₁.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) *
                (σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true) *
                  σ₂.sign (Fin.snoc (proj x) false) (Fin.snoc (proj x) true)) := by ring
          rw [this, hs0, hσ2]; ring
      · -- Edge inside `last = false` or `last = true` face along `k.castSucc`.
        intro k
        set u := proj x
        set v := flipBit u k
        have hprojy : proj (Function.update x k.castSucc (!x k.castSucc)) = v := by
          funext m
          by_cases hmk : m = k
          · subst hmk; simp [proj, v, u, flipBit]
          · simp [proj, v, u, flipBit, hmk, Fin.castSucc_inj]
        have hlasty : Function.update x k.castSucc (!x k.castSucc) (Fin.last n) = x (Fin.last n) :=
          Function.update_of_ne (Fin.castSucc_ne_last k).symm _ _
        cases hx : x (Fin.last n)
        · have hx0 : x = emb u := by
            change x = Fin.snoc (proj x) false
            rw [← hx, hsnoc_eq]
          have hy0 : Function.update x k.castSucc (!x k.castSucc) = emb v := by
            change Function.update x k.castSucc (!x k.castSucc) = Fin.snoc v false
            rw [← hprojy, ← hx, ← hlasty, hsnoc_eq]
          have hsx : s x = s₀ u := by simp [s, hx, u]
          have hsy : s (Function.update x k.castSucc (!x k.castSucc)) = s₀ v := by
            simp [s, hlasty, hx, hprojy]
          rw [hsx, hsy]
          have hy0' : Function.update (emb u) k.castSucc (!(emb u) k.castSucc) = emb v := by
            rw [← hx0]; exact hy0
          rw [hx0, hy0']
          exact hs₀_edge
        · have hx1 : x = (Fin.snoc u true : BitString (n + 1)) := by rw [← hx, hsnoc_eq]
          have hy1 : Function.update x k.castSucc (!x k.castSucc) =
              (Fin.snoc v true : BitString (n + 1)) := by
            rw [← hprojy, ← hx, ← hlasty, hsnoc_eq]
          have hsx : s x = (s₀ u ^^ matchSign u) := by simp [s, hx, u]
          have hsy : s (Function.update x k.castSucc (!x k.castSucc)) = (s₀ v ^^ matchSign v) := by
            simp [s, hlasty, hx, hprojy]
          rw [hsx, hsy, signVal_xor, signVal_xor, hmatch_val u, hmatch_val v]
          have hy1' : Function.update (Fin.snoc u true : BitString (n + 1)) k.castSucc
              (!(Fin.snoc u true : BitString (n + 1)) k.castSucc) =
              (Fin.snoc v true : BitString (n + 1)) := by
            rw [← hx1]; exact hy1
          rw [hx1, hy1']
          -- Use the 4-cycle `(emb u, emb v, snoc v true, snoc u true)` in both `σ₁` and `σ₂`!
          have hne_kl : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
          have hf1 : flipBit (emb u) k.castSucc = emb v := (hflip_emb u k).symm
          have hf2 : flipBit (emb v) (Fin.last n) = Fin.snoc v true := by
            funext j; refine Fin.lastCases (by simp [emb, flipBit]) (fun m => by
              simp [emb, flipBit, Fin.castSucc_ne_last]) j
          have hf3 : flipBit (emb u) (Fin.last n) = Fin.snoc u true := by
            funext j; refine Fin.lastCases (by simp [emb, flipBit]) (fun m => by
              simp [emb, flipBit, Fin.castSucc_ne_last]) j
          have h4₁ := σ₁.neg_four_cycle (emb u) hne_kl
          have h4₂ := σ₂.neg_four_cycle (emb u) hne_kl
          rw [hf1, hf2, hf3] at h4₁ h4₂
          have hsq_u1 : σ₁.sign (emb u) (Fin.snoc u true) *
              σ₁.sign (emb u) (Fin.snoc u true) = 1 := σ₁.sq_eq_one (hmatch_adj u)
          have hsq_v1 : σ₁.sign (emb v) (Fin.snoc v true) *
              σ₁.sign (emb v) (Fin.snoc v true) = 1 := σ₁.sq_eq_one (hmatch_adj v)
          have hsq_e1 : σ₁.sign (emb u) (emb v) * σ₁.sign (emb u) (emb v) = 1 :=
            σ₁.sq_eq_one (hadj_emb (adj_flipBit u k))
          have htop1 : σ₁.sign (Fin.snoc u true) (Fin.snoc v true) =
              -(σ₁.sign (emb u) (emb v) * σ₁.sign (emb v) (Fin.snoc v true) *
                σ₁.sign (emb u) (Fin.snoc u true)) := by
            rw [σ₁.symm (Fin.snoc u true) (Fin.snoc v true)]
            rw [σ₁.symm (Fin.snoc u true) (emb u)] at h4₁
            calc σ₁.sign (Fin.snoc v true) (Fin.snoc u true)
                = (σ₁.sign (emb u) (emb v) * σ₁.sign (emb u) (emb v)) *
                  (σ₁.sign (emb v) (Fin.snoc v true) * σ₁.sign (emb v) (Fin.snoc v true)) *
                  (σ₁.sign (emb u) (Fin.snoc u true) * σ₁.sign (emb u) (Fin.snoc u true)) *
                  σ₁.sign (Fin.snoc v true) (Fin.snoc u true) := by
                    rw [hsq_e1, hsq_v1, hsq_u1]; ring
              _ = (σ₁.sign (emb u) (emb v) * σ₁.sign (emb v) (Fin.snoc v true) *
                    σ₁.sign (Fin.snoc v true) (Fin.snoc u true) *
                    σ₁.sign (emb u) (Fin.snoc u true)) *
                  (σ₁.sign (emb u) (emb v) * σ₁.sign (emb v) (Fin.snoc v true) *
                    σ₁.sign (emb u) (Fin.snoc u true)) := by ring
              _ = (-1) * (σ₁.sign (emb u) (emb v) * σ₁.sign (emb v) (Fin.snoc v true) *
                    σ₁.sign (emb u) (Fin.snoc u true)) := by rw [h4₁]
              _ = -(σ₁.sign (emb u) (emb v) * σ₁.sign (emb v) (Fin.snoc v true) *
                    σ₁.sign (emb u) (Fin.snoc u true)) := by ring
          have htop2 : σ₂.sign (Fin.snoc u true) (Fin.snoc v true) *
              σ₂.sign (emb u) (Fin.snoc u true) * σ₂.sign (emb v) (Fin.snoc v true) =
              -(σ₂.sign (emb u) (emb v)) := by
            rw [σ₂.symm (Fin.snoc u true) (emb u),
              σ₂.symm (Fin.snoc v true) (Fin.snoc u true)] at h4₂
            have hsq_e2 : σ₂.sign (emb u) (emb v) * σ₂.sign (emb u) (emb v) = 1 :=
              σ₂.sq_eq_one (hadj_emb (adj_flipBit u k))
            calc σ₂.sign (Fin.snoc u true) (Fin.snoc v true) *
                  σ₂.sign (emb u) (Fin.snoc u true) * σ₂.sign (emb v) (Fin.snoc v true)
                = (σ₂.sign (emb u) (emb v) * σ₂.sign (emb u) (emb v)) *
                  (σ₂.sign (Fin.snoc u true) (Fin.snoc v true) *
                    σ₂.sign (emb u) (Fin.snoc u true) * σ₂.sign (emb v) (Fin.snoc v true)) := by
                    rw [hsq_e2]; ring
              _ = (σ₂.sign (emb u) (emb v) * σ₂.sign (emb v) (Fin.snoc v true) *
                    σ₂.sign (Fin.snoc u true) (Fin.snoc v true) *
                    σ₂.sign (emb u) (Fin.snoc u true)) * σ₂.sign (emb u) (emb v) := by ring
              _ = (-1) * σ₂.sign (emb u) (emb v) := by rw [h4₂]
              _ = -(σ₂.sign (emb u) (emb v)) := by ring
          calc signVal (s₀ u) *
                (σ₁.sign (emb u) (Fin.snoc u true) * σ₂.sign (emb u) (Fin.snoc u true)) *
                (signVal (s₀ v) *
                  (σ₁.sign (emb v) (Fin.snoc v true) * σ₂.sign (emb v) (Fin.snoc v true))) *
                σ₂.sign (Fin.snoc u true) (Fin.snoc v true)
              = (signVal (s₀ u) * signVal (s₀ v)) *
                (σ₁.sign (emb u) (Fin.snoc u true) * σ₁.sign (emb v) (Fin.snoc v true)) *
                (σ₂.sign (Fin.snoc u true) (Fin.snoc v true) *
                  σ₂.sign (emb u) (Fin.snoc u true) * σ₂.sign (emb v) (Fin.snoc v true)) := by ring
            _ = (signVal (s₀ u) * signVal (s₀ v)) *
                (σ₁.sign (emb u) (Fin.snoc u true) * σ₁.sign (emb v) (Fin.snoc v true)) *
                (-(σ₂.sign (emb u) (emb v))) := by rw [htop2]
            _ = -((signVal (s₀ u) * signVal (s₀ v) * σ₂.sign (emb u) (emb v)) *
                  σ₁.sign (emb v) (Fin.snoc v true) * σ₁.sign (emb u) (Fin.snoc u true)) := by ring
            _ = -(σ₁.sign (emb u) (emb v) *
                  σ₁.sign (emb v) (Fin.snoc v true) * σ₁.sign (emb u) (Fin.snoc u true)) := by
                  rw [hs₀_edge]
            _ = σ₁.sign (Fin.snoc u true) (Fin.snoc v true) := htop1.symm
    · rw [σ₁.eq_zero_of_not_adj hadj, σ₂.eq_zero_of_not_adj hadj, mul_zero]

/-- **Section 4.1 Signature Count**: there are exactly `2 ^ (2 ^ n - 1)` negative-4-cycle
signatures on the `n`-dimensional hypercube `H_n`. -/
theorem card_hypercubeSignature (n : ℕ) :
    Nat.card (HypercubeSignature n) = 2 ^ (2 ^ n - 1) := by
  let x₀ : BitString n := fun _ => false
  let φ : {s : BitString n → Bool // s x₀ = false} → HypercubeSignature n :=
    fun s => switchSignature (canonicalSignature n) s.1
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
      apply Subtype.ext
      funext x
      have hconn : (hypercubeGraph n).Reachable x₀ x :=
        (connected_hypercubeGraph n).preconnected x₀ x
      obtain ⟨p⟩ := hconn
      have hwalk : ∀ {u v : BitString n} (q : (hypercubeGraph n).Walk u v),
          s₁ u = s₂ u → s₁ v = s₂ v := by
        intro u v q
        induction q with
        | nil => exact id
        | cons hadj r ih =>
          intro hu
          apply ih
          rename_i a b c
          have hsign := congrFun (congrFun (congrArg (fun τ => τ.sign) heq) a) b
          change signVal (s₁ a) * signVal (s₁ b) * (canonicalSignature n).sign a b =
            signVal (s₂ a) * signVal (s₂ b) * (canonicalSignature n).sign a b at hsign
          have hσne : (canonicalSignature n).sign a b ≠ 0 := by
            intro h0
            have h1 := (canonicalSignature n).sq_eq_one hadj
            rw [h0, mul_zero] at h1
            exact zero_ne_one h1
          have hmul : signVal (s₁ a) * signVal (s₁ b) = signVal (s₂ a) * signVal (s₂ b) :=
            mul_right_cancel₀ hσne hsign
          rw [hu] at hmul
          have hsne : signVal (s₂ a) ≠ 0 := by cases s₂ a <;> norm_num
          have hsb : signVal (s₁ b) = signVal (s₂ b) := mul_left_cancel₀ hsne hmul
          cases h1 : s₁ b <;> cases h2 : s₂ b
          · rfl
          · exfalso; simp [h1, h2] at hsb; norm_num at hsb
          · exfalso; simp [h1, h2] at hsb; norm_num at hsb
          · rfl
      exact hwalk p (hs₁.trans hs₂.symm)
    · intro σ
      obtain ⟨s, hs⟩ := exists_switchSignature_eq σ (canonicalSignature n)
      cases hs0 : s x₀
      · exact ⟨⟨s, hs0⟩, hs⟩
      · refine ⟨⟨fun x => !s x, by simp [hs0]⟩, ?_⟩
        rw [← hs]
        ext x y
        change signVal (!s x) * signVal (!s y) * (canonicalSignature n).sign x y =
          signVal (s x) * signVal (s y) * (canonicalSignature n).sign x y
        simp only [signVal_not]
        ring
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
  let e : {s : BitString n → Bool // s x₀ = false} ≃ ({x : BitString n // x ≠ x₀} → Bool) :=
    { toFun := fun s x => s.1 x.1
      invFun := fun f => ⟨fun x => if h : x = x₀ then false else f ⟨x, h⟩, by simp⟩
      left_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext; funext x
        by_cases hx : x = x₀
        · subst hx; simp [hs]
        · simp [hx]
      right_inv := fun f => by
        funext ⟨x, hx⟩; simp [hx] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsingle : Fintype.card {x : BitString n // x = x₀} = 1 :=
    Fintype.card_unique
  rw [hsingle]

end HypercubeSignature

/-! ### Definition 9: Vectors `x⁺`, `x⁻` and subspaces `V⁺`, `V⁻` -/

/-- The vector `x⁺ ∈ ℝ^{V(H_n)}` of Definition 9: `x⁺_(x) = √n` and `x⁺_(y) = σ(x, y)` for
`y ≠ x`. -/
noncomputable def vecPlus {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) :
    BitString n → ℝ :=
  fun y => if x = y then √(n : ℝ) else σ.sign x y

/-- The vector `x⁻ ∈ ℝ^{V(H_n)}` of Definition 9: `x⁻_(x) = -√n` and `x⁻_(y) = σ(x, y)` for
`y ≠ x`. -/
noncomputable def vecMinus {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) :
    BitString n → ℝ :=
  fun y => if x = y then -√(n : ℝ) else σ.sign x y

/-- Coordinate evaluation of `vecPlus` at `x`. -/
@[simp]
theorem vecPlus_self {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) :
    vecPlus σ x x = √(n : ℝ) := by
  simp [vecPlus]

/-- Coordinate evaluation of `vecPlus` at `y ≠ x`. -/
theorem vecPlus_ne {n : ℕ} (σ : HypercubeSignature n) {x y : BitString n} (h : x ≠ y) :
    vecPlus σ x y = σ.sign x y := by
  simp [vecPlus, h]

/-- Coordinate evaluation of `vecMinus` at `x`. -/
@[simp]
theorem vecMinus_self {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) :
    vecMinus σ x x = -√(n : ℝ) := by
  simp [vecMinus]

/-- Coordinate evaluation of `vecMinus` at `y ≠ x`. -/
theorem vecMinus_ne {n : ℕ} (σ : HypercubeSignature n) {x y : BitString n} (h : x ≠ y) :
    vecMinus σ x y = σ.sign x y := by
  simp [vecMinus, h]

/-- `vecPlus σ x y = 0` whenever `y ≠ x` and `¬ Adj x y`. -/
theorem vecPlus_eq_zero_of_ne_of_not_adj {n : ℕ} (σ : HypercubeSignature n) {x y : BitString n}
    (hne : x ≠ y) (hnot : ¬ (hypercubeGraph n).Adj x y) : vecPlus σ x y = 0 := by
  rw [vecPlus_ne σ hne, σ.eq_zero_of_not_adj hnot]

/-- `vecMinus σ x y = 0` whenever `y ≠ x` and `¬ Adj x y`. -/
theorem vecMinus_eq_zero_of_ne_of_not_adj {n : ℕ} (σ : HypercubeSignature n) {x y : BitString n}
    (hne : x ≠ y) (hnot : ¬ (hypercubeGraph n).Adj x y) : vecMinus σ x y = 0 := by
  rw [vecMinus_ne σ hne, σ.eq_zero_of_not_adj hnot]

/-- The subspace `V⁺ = span {x⁺ | x ∈ V(H_n)}` of Definition 9. -/
noncomputable def subspacePlus {n : ℕ} (σ : HypercubeSignature n) :
    Submodule ℝ (BitString n → ℝ) :=
  Submodule.span ℝ (Set.range (vecPlus σ))

/-- The subspace `V⁻ = span {x⁻ | x ∈ V(H_n)}` of Definition 9. -/
noncomputable def subspaceMinus {n : ℕ} (σ : HypercubeSignature n) :
    Submodule ℝ (BitString n → ℝ) :=
  Submodule.span ℝ (Set.range (vecMinus σ))

/-- Every `x⁺` lies in `V⁺`. -/
theorem vecPlus_mem_subspacePlus {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) :
    vecPlus σ x ∈ subspacePlus σ :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Every `x⁻` lies in `V⁻`. -/
theorem vecMinus_mem_subspaceMinus {n : ℕ} (σ : HypercubeSignature n) (x : BitString n) :
    vecMinus σ x ∈ subspaceMinus σ :=
  Submodule.subset_span ⟨x, rfl⟩

/-! ### Observation 10 -/

/-- **Observation 10**: If the vectors `{x⁺ | x ∈ S}` have a nontrivial linear dependency, then
the subgraph of `H_n` induced on `S` has a vertex of degree at least `√n`. -/
theorem observation10_degree_ge_sqrt_of_linear_dep {n : ℕ} (σ : HypercubeSignature n)
    {S : Finset (BitString n)} {c : BitString n → ℝ}
    (hne : ∃ x ∈ S, c x ≠ 0) (hdep : ∑ x ∈ S, c x • vecPlus σ x = 0) :
    ∃ x ∈ S, √(n : ℝ) ≤ (inducedDegree S x : ℝ) := by
  have hS : S.Nonempty := let ⟨x, hx, _⟩ := hne; ⟨x, hx⟩
  obtain ⟨j, hjS, hjmax⟩ := exists_max_image S (fun x => |c x|) hS
  have hjpos : 0 < |c j| := by
    obtain ⟨x, hxS, hcx⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hcx) (hjmax x hxS)
  have hrow := congrFun hdep j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
  rw [← add_sum_erase _ _ hjS, vecPlus_self] at hrow
  have hsum_eq : -(c j * √(n : ℝ)) = ∑ x ∈ S.erase j, c x * vecPlus σ x j := by linarith
  have hsum_nbr : ∑ x ∈ S.erase j, c x * vecPlus σ x j =
      ∑ x ∈ inducedNeighbors S j, c x * σ.sign x j := by
    rw [← sum_filter_of_ne (p := fun x => (hypercubeGraph n).Adj j x)]
    · refine sum_congr ?_ fun x hx => ?_
      · ext x
        simp only [mem_filter, mem_erase, mem_inducedNeighbors]
        exact ⟨fun ⟨⟨_, hxS⟩, hadj⟩ => ⟨hxS, hadj⟩,
          fun ⟨hxS, hadj⟩ => ⟨⟨hadj.ne.symm, hxS⟩, hadj⟩⟩
      · have hadj : (hypercubeGraph n).Adj j x := (mem_inducedNeighbors.mp hx).2
        rw [vecPlus_ne σ hadj.ne.symm]
    · intro x hx hnz
      have hxne : x ≠ j := (mem_erase.mp hx).1
      by_contra hnot
      apply hnz
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hxne (fun h => hnot h.symm), mul_zero]
  have hineq : √(n : ℝ) * |c j| ≤ (inducedDegree S j : ℝ) * |c j| := by
    calc √(n : ℝ) * |c j|
        = |-(c j * √(n : ℝ))| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      _ = |∑ x ∈ inducedNeighbors S j, c x * σ.sign x j| := by rw [hsum_eq, hsum_nbr]
      _ ≤ ∑ x ∈ inducedNeighbors S j, |c x * σ.sign x j| := abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ inducedNeighbors S j, |c x| := by
          refine sum_congr rfl fun x hx => ?_
          rw [abs_mul, σ.abs_sign_eq_one (mem_inducedNeighbors.mp hx).2.symm, mul_one]
      _ ≤ ∑ _x ∈ inducedNeighbors S j, |c j| :=
          sum_le_sum fun x hx => hjmax x (mem_inducedNeighbors.mp hx).1
      _ = (inducedDegree S j : ℝ) * |c j| := by
          rw [sum_const, nsmul_eq_mul, inducedDegree]
  exact ⟨j, hjS, le_of_mul_le_mul_right hineq hjpos⟩

/-! ### Section 4.2: Dimensions of `V⁺` and `V⁻` -/

/-- **Proposition 13 (`V⁺` part)**: For `1 ≤ n` and any independent set `I` of `H_n`, the family
`{x⁺ | x ∈ I}` is linearly independent. -/
theorem proposition13_vecPlus_linearIndependent {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n)
    {I : Finset (BitString n)} (hI : (hypercubeGraph n).IsIndepSet (I : Set (BitString n))) :
    LinearIndependent ℝ (fun x : I => vecPlus σ x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨x, hxI⟩
  have hrow := congrFun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
  have hsingle : (∑ y : I, g y * vecPlus σ y.1 x) = g ⟨x, hxI⟩ * √(n : ℝ) := by
    rw [Fintype.sum_eq_single (⟨x, hxI⟩ : I)]
    · rw [vecPlus_self]
    · intro ⟨y, hyI⟩ hne
      have hyx : y ≠ x := fun h => hne (Subtype.ext h)
      have hnot : ¬ (hypercubeGraph n).Adj y x := hI hyI hxI hyx
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hyx hnot, mul_zero]
  rw [hsingle] at hrow
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
  exact (mul_eq_zero.mp hrow).resolve_right hsq

/-- **Proposition 13 (`V⁻` part)**: For `1 ≤ n` and any independent set `I` of `H_n`, the family
`{x⁻ | x ∈ I}` is linearly independent. -/
theorem proposition13_vecMinus_linearIndependent {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n)
    {I : Finset (BitString n)} (hI : (hypercubeGraph n).IsIndepSet (I : Set (BitString n))) :
    LinearIndependent ℝ (fun x : I => vecMinus σ x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨x, hxI⟩
  have hrow := congrFun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
  have hsingle : (∑ y : I, g y * vecMinus σ y.1 x) = g ⟨x, hxI⟩ * (-√(n : ℝ)) := by
    rw [Fintype.sum_eq_single (⟨x, hxI⟩ : I)]
    · rw [vecMinus_self]
    · intro ⟨y, hyI⟩ hne
      have hyx : y ≠ x := fun h => hne (Subtype.ext h)
      have hnot : ¬ (hypercubeGraph n).Adj y x := hI hyI hxI hyx
      rw [vecMinus_eq_zero_of_ne_of_not_adj σ hyx hnot, mul_zero]
  rw [hsingle] at hrow
  have hsq : -√(n : ℝ) ≠ 0 := neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn))
  exact (mul_eq_zero.mp hrow).resolve_right hsq

/-- **Corollary 14**: For `1 ≤ n`, both `V⁺` and `V⁻` have dimension at least `2 ^ (n - 1)`. -/
theorem corollary14_finrank_ge {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n) :
    2 ^ (n - 1) ≤ Module.finrank ℝ (subspacePlus σ) ∧
      2 ^ (n - 1) ≤ Module.finrank ℝ (subspaceMinus σ) := by
  constructor
  · have hli := proposition13_vecPlus_linearIndependent hn σ (oddVertices_isIndepSet n)
    have hli_sub : LinearIndependent ℝ (fun x : oddVertices n =>
        (⟨vecPlus σ x.1, Submodule.subset_span ⟨x.1, rfl⟩⟩ : subspacePlus σ)) :=
      hli.of_comp (subspacePlus σ).subtype
    have hcard := hli_sub.fintype_card_le_finrank
    rw [Fintype.card_coe, card_oddVertices hn] at hcard
    exact hcard
  · have hli := proposition13_vecMinus_linearIndependent hn σ (oddVertices_isIndepSet n)
    have hli_sub : LinearIndependent ℝ (fun x : oddVertices n =>
        (⟨vecMinus σ x.1, Submodule.subset_span ⟨x.1, rfl⟩⟩ : subspaceMinus σ)) :=
      hli.of_comp (subspaceMinus σ).subtype
    have hcard := hli_sub.fintype_card_le_finrank
    rw [Fintype.card_coe, card_oddVertices hn] at hcard
    exact hcard

/-- Two vertices `x, y` of `H_n` at Hamming distance `2` have exactly two common neighbors
`flipBit x i` and `flipBit x j`, where `i ≠ j` are the two coordinates on which `x` and `y`
differ. -/
theorem common_neighbors_of_hammingDist_two {n : ℕ} {x y : BitString n}
    (hdist : hammingDist x y = 2) :
    ∃ i j : Fin n, i ≠ j ∧ y = flipBit (flipBit x i) j ∧
      ∀ z : BitString n,
        ((hypercubeGraph n).Adj x z ∧ (hypercubeGraph n).Adj z y) ↔
          z = flipBit x i ∨ z = flipBit x j := by
  have hcard : #(univ.filter fun k : Fin n => x k ≠ y k) = 2 := by
    simpa [hammingDist] using hdist
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hcard
  have hy : y = flipBit (flipBit x i) j := by
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ univ.filter fun m : Fin n => x m ≠ y m := by rw [hs]; simp
      have hne : x k ≠ y k := (mem_filter.mp hmem).2
      simp only [flipBit, Function.update_of_ne hij, Function.update_self]
      cases hx : x k <;> cases hyk : y k <;> simp_all
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ univ.filter fun m : Fin n => x m ≠ y m := by rw [hs]; simp
        have hne : x k ≠ y k := (mem_filter.mp hmem).2
        simp only [flipBit, Function.update_self, Function.update_of_ne hki]
        cases hx : x k <;> cases hyk : y k <;> simp_all
      · have hnmem : k ∉ univ.filter fun m : Fin n => x m ≠ y m := by
          rw [hs]; simp [hki, hkj]
        have heq : x k = y k := by simpa using hnmem
        simp [flipBit, hki, hkj, heq]
  refine ⟨i, j, hij, hy, fun z => ?_⟩
  constructor
  · rintro ⟨hxz, hzy⟩
    obtain ⟨a, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxz
    obtain ⟨b, hb⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hzy
    have hab : a ≠ b := by
      rintro rfl
      have : y = x := by rw [hb]; simp
      rw [this, hammingDist_self] at hdist
      omega
    have ha_in : a ∈ ({i, j} : Finset (Fin n)) := by
      rw [← hs, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [hb, Function.update_of_ne hab, Function.update_self]
      exact (Bool.not_ne_self _).symm
    rcases Finset.mem_insert.mp ha_in with rfl | hj
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hj]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨adj_flipBit x i, hy ▸ adj_flipBit (flipBit x i) j⟩
    · refine ⟨adj_flipBit x j, ?_⟩
      rw [hy, flipBit_comm x hij]
      exact adj_flipBit (flipBit x j) i

/-- **Proposition 15 (generator orthogonality)**: Every vector `x⁺` is orthogonal to every vector
`y⁻`, proved by the four Hamming-distance cases of Section 4.2. -/
theorem dotProduct_vecPlus_vecMinus {n : ℕ} (σ : HypercubeSignature n) (x y : BitString n) :
    dotProduct (vecPlus σ x) (vecMinus σ y) = 0 := by
  -- Case split on `hammingDist x y`.
  rcases lt_or_ge (hammingDist x y) 3 with hlt | hge
  · interval_cases hdist : hammingDist x y
    · -- Case 1: `x = y`.
      have hxy : x = y := hammingDist_eq_zero.mp hdist
      subst hxy
      rw [dotProduct, ← add_sum_erase _ _ (mem_univ x), vecPlus_self, vecMinus_self]
      have hsum : (∑ z ∈ univ.erase x, vecPlus σ x z * vecMinus σ x z) = (n : ℝ) := by
        rw [← sum_filter_of_ne (p := fun z => (hypercubeGraph n).Adj x z)]
        · have hset : (univ.erase x).filter (fun z => (hypercubeGraph n).Adj x z) =
              univ.image (flipBit x) := by
            ext z
            simp only [mem_filter, mem_erase, mem_univ, and_true, mem_image, true_and]
            constructor
            · rintro ⟨_, hadj⟩
              obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
              exact ⟨i, rfl⟩
            · rintro ⟨i, rfl⟩
              exact ⟨flipBit_ne x i, adj_flipBit x i⟩
          rw [hset, sum_image (fun _ _ _ _ h => flipBit_injective x h)]
          calc ∑ i : Fin n, vecPlus σ x (flipBit x i) * vecMinus σ x (flipBit x i)
              = ∑ i : Fin n, (1 : ℝ) := by
                refine sum_congr rfl fun i _ => ?_
                have hne := (flipBit_ne x i).symm
                rw [vecPlus_ne σ hne, vecMinus_ne σ hne]
                exact σ.sq_eq_one (adj_flipBit x i)
            _ = (n : ℝ) := by simp
        · intro z hz hnz
          have hxz : x ≠ z := (mem_erase.mp hz).1.symm
          by_contra hnot
          apply hnz
          rw [vecPlus_eq_zero_of_ne_of_not_adj σ hxz hnot, zero_mul]
      rw [hsum, mul_neg, Real.mul_self_sqrt (Nat.cast_nonneg n), neg_add_cancel]
    · -- Case 2: `x ~ y`.
      have hadj : (hypercubeGraph n).Adj x y :=
        hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hdist
      have hxy : x ≠ y := hadj.ne
      rw [dotProduct]
      have hzero : ∀ z ∈ (univ : Finset (BitString n)), z ∉ ({x, y} : Finset (BitString n)) →
          vecPlus σ x z * vecMinus σ y z = 0 := by
        intro z _ hz
        have hzx : z ≠ x := fun h => hz (by simp [h])
        have hzy : z ≠ y := fun h => hz (by simp [h])
        by_cases hxz : (hypercubeGraph n).Adj x z
        · have hnotyz : ¬ (hypercubeGraph n).Adj y z := by
            intro hyz
            have h1 := parity_ne_of_adj hadj
            have h2 := parity_ne_of_adj hxz
            have h3 := parity_ne_of_adj hyz
            cases px : parity n x <;> cases py : parity n y <;> cases pz : parity n z
            all_goals simp_all
          rw [vecMinus_eq_zero_of_ne_of_not_adj σ hzy.symm hnotyz, mul_zero]
        · rw [vecPlus_eq_zero_of_ne_of_not_adj σ hzx.symm hxz, zero_mul]
      rw [← sum_subset (subset_univ ({x, y} : Finset (BitString n))) hzero,
        sum_pair hxy, vecPlus_self, vecMinus_ne σ hxy.symm, vecPlus_ne σ hxy, vecMinus_self,
        σ.symm y x]
      ring
    · -- Case 3: `hammingDist x y = 2`.
      obtain ⟨i, j, hij, rfl, hcommon⟩ := common_neighbors_of_hammingDist_two hdist
      set v := flipBit x i
      set v' := flipBit x j
      set y := flipBit v j
      have hvv' : v ≠ v' := fun h => hij (flipBit_injective x h)
      have hxy : x ≠ y := by
        intro h; rw [h, hammingDist_self] at hdist; omega
      have hzero : ∀ z ∈ (univ : Finset (BitString n)), z ∉ ({v, v'} : Finset (BitString n)) →
          vecPlus σ x z * vecMinus σ y z = 0 := by
        intro z _ hz
        by_cases hzx : z = x
        · subst z
          have hnot : ¬ (hypercubeGraph n).Adj y x := by
            rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_comm, hdist]; omega
          rw [vecMinus_eq_zero_of_ne_of_not_adj σ hxy.symm hnot, mul_zero]
        · by_cases hzy : z = y
          · subst z
            have hnot : ¬ (hypercubeGraph n).Adj x y := by
              rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hdist]; omega
            rw [vecPlus_eq_zero_of_ne_of_not_adj σ hxy hnot, zero_mul]
          · by_cases hxz : (hypercubeGraph n).Adj x z
            · have hnotyz : ¬ (hypercubeGraph n).Adj y z := by
                intro hyz
                have hmem := (hcommon z).mp ⟨hxz, hyz.symm⟩
                exact hz (by rcases hmem with rfl | rfl <;> simp)
              rw [vecMinus_eq_zero_of_ne_of_not_adj σ (Ne.symm hzy) hnotyz, mul_zero]
            · rw [vecPlus_eq_zero_of_ne_of_not_adj σ (Ne.symm hzx) hxz, zero_mul]
      rw [dotProduct, ← sum_subset (subset_univ ({v, v'} : Finset (BitString n))) hzero,
        sum_pair hvv']
      have hxv : x ≠ v := (flipBit_ne x i).symm
      have hxv' : x ≠ v' := (flipBit_ne x j).symm
      have hyv : y ≠ v := flipBit_ne v j
      have hyv' : y ≠ v' := by
        change flipBit (flipBit x i) j ≠ flipBit x j
        rw [flipBit_comm x hij]
        exact flipBit_ne (flipBit x j) i
      rw [vecPlus_ne σ hxv, vecMinus_ne σ hyv, vecPlus_ne σ hxv', vecMinus_ne σ hyv',
        σ.symm y v, σ.symm y v']
      have hneg := σ.neg_four_cycle_eq x hij
      linarith
  · -- Case 4: `hammingDist x y ≥ 3`.
    rw [dotProduct]
    refine sum_eq_zero fun z _ => ?_
    by_cases hxz : hammingDist x z ≤ 1
    · have hzy : 2 ≤ hammingDist y z := by
        have htri := hammingDist_triangle x z y
        rw [hammingDist_comm y z]
        omega
      have hne : y ≠ z := fun h => by rw [h, hammingDist_self] at hzy; omega
      have hnot : ¬ (hypercubeGraph n).Adj y z := by
        rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; omega
      rw [vecMinus_eq_zero_of_ne_of_not_adj σ hne hnot, mul_zero]
    · have hne : x ≠ z := fun h => by rw [h, hammingDist_self] at hxz; omega
      have hnot : ¬ (hypercubeGraph n).Adj x z := by
        rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; omega
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hne hnot, zero_mul]

/-- **Proposition 15**: The subspaces `V⁺` and `V⁻` are mutually orthogonal under the standard
dot product on `ℝ^{V(H_n)}`. -/
theorem proposition15_orthogonal {n : ℕ} (σ : HypercubeSignature n)
    {u v : BitString n → ℝ} (hu : u ∈ subspacePlus σ) (hv : v ∈ subspaceMinus σ) :
    dotProduct u v = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact dotProduct_vecPlus_vecMinus σ a b
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [dotProduct_add, ih₁, ih₂, add_zero]
    | smul r y _ ih => rw [dotProduct_smul, ih, smul_zero]
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_dotProduct, ih₁, ih₂, add_zero]
  | smul r x _ ih => rw [smul_dotProduct, ih, smul_zero]

/-- **Proposition 11**: For `1 ≤ n`, the subspaces `V⁺` and `V⁻` each have dimension `2 ^ (n - 1)`.
-/
theorem proposition11_finrank_eq {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n) :
    Module.finrank ℝ (subspacePlus σ) = 2 ^ (n - 1) ∧
      Module.finrank ℝ (subspaceMinus σ) = 2 ^ (n - 1) := by
  have hdisj : Disjoint (subspacePlus σ) (subspaceMinus σ) := by
    rw [Submodule.disjoint_def]
    intro v hvP hvM
    have hdot : dotProduct v v = 0 := proposition15_orthogonal σ hvP hvM
    funext x
    have hsq : ∑ y : BitString n, v y * v y = 0 := hdot
    have hnonneg : ∀ y ∈ (univ : Finset (BitString n)), 0 ≤ v y * v y :=
      fun y _ => mul_self_nonneg _
    have hx := (sum_eq_zero_iff_of_nonneg hnonneg).mp hsq x (mem_univ x)
    exact mul_self_eq_zero.mp hx
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (subspacePlus σ) (subspaceMinus σ)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℝ ↥(subspacePlus σ ⊔ subspaceMinus σ) ≤ 2 ^ n := by
    calc Module.finrank ℝ ↥(subspacePlus σ ⊔ subspaceMinus σ)
        ≤ Module.finrank ℝ (BitString n → ℝ) :=
          Submodule.finrank_le (subspacePlus σ ⊔ subspaceMinus σ)
      _ = 2 ^ n := by rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    rw [← two_mul, mul_comm, Nat.two_pow_pred_mul_two hn]
  obtain ⟨hgeP, hgeM⟩ := corollary14_finrank_ge hn σ
  omega

/-! ### Section 4.3: Signed adjacency matrix and Huang's theorem -/

/-- The signed adjacency matrix `A` of `(H_n, σ)`. -/
def signedAdjMatrix {n : ℕ} (σ : HypercubeSignature n) :
    Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of σ.sign

/-- **Section 4.3 Matrix Identity (`A² = n I`)**: the signed adjacency matrix satisfies
`A * A = n • 1`. -/
theorem signedAdjMatrix_sq {n : ℕ} (σ : HypercubeSignature n) :
    signedAdjMatrix σ * signedAdjMatrix σ =
      (n : ℝ) • (1 : Matrix (BitString n) (BitString n) ℝ) := by
  ext x y
  simp only [Matrix.mul_apply, signedAdjMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hdot := dotProduct_vecPlus_vecMinus σ x y
  rw [dotProduct] at hdot
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    rw [← add_sum_erase _ _ (mem_univ x), vecPlus_self, vecMinus_self] at hdot
    have hsum : (∑ z ∈ univ.erase x, vecPlus σ x z * vecMinus σ x z) =
        ∑ z : BitString n, σ.sign x z * σ.sign z x := by
      have hirr : ¬ (hypercubeGraph n).Adj x x := (hypercubeGraph n).loopless.irrefl x
      rw [← add_sum_erase _ _ (mem_univ x), σ.eq_zero_of_not_adj hirr, zero_mul, zero_add]
      refine sum_congr rfl fun z hz => ?_
      have hne : x ≠ z := (mem_erase.mp hz).1.symm
      rw [vecPlus_ne σ hne, vecMinus_ne σ hne, σ.symm x z]
    rw [hsum, mul_neg, Real.mul_self_sqrt (Nat.cast_nonneg n)] at hdot
    linarith
  · simp only [hxy, ↓reduceIte, mul_zero]
    have hsum : (∑ z : BitString n, σ.sign x z * σ.sign z y) =
        ∑ z : BitString n, vecPlus σ x z * vecMinus σ y z := by
      have hirrx : ¬ (hypercubeGraph n).Adj x x := (hypercubeGraph n).loopless.irrefl x
      have hirry : ¬ (hypercubeGraph n).Adj y y := (hypercubeGraph n).loopless.irrefl y
      rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x)]
      have hy_mem : y ∈ univ.erase x := mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩
      rw [← add_sum_erase _ _ hy_mem, ← add_sum_erase _ _ hy_mem]
      have hrest : (∑ z ∈ (univ.erase x).erase y, σ.sign x z * σ.sign z y) =
          ∑ z ∈ (univ.erase x).erase y, vecPlus σ x z * vecMinus σ y z := by
        refine sum_congr rfl fun z hz => ?_
        have hzy : z ≠ y := (mem_erase.mp hz).1
        have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz).2).1
        rw [vecPlus_ne σ hzx.symm, vecMinus_ne σ hzy.symm, σ.symm z y]
      rw [hrest, vecPlus_self, vecMinus_ne σ (Ne.symm hxy), vecPlus_ne σ hxy, vecMinus_self,
        σ.symm y x, σ.eq_zero_of_not_adj hirrx, σ.eq_zero_of_not_adj hirry]
      ring
    rw [hsum, hdot]

/-- **Section 4.3 Factored Identity**: `(A + √n I)(A - √n I) = 0`. -/
theorem signedAdjMatrix_factor_zero {n : ℕ} (σ : HypercubeSignature n) :
    (signedAdjMatrix σ + √(n : ℝ) • (1 : Matrix (BitString n) (BitString n) ℝ)) *
      (signedAdjMatrix σ - √(n : ℝ) • 1) = 0 := by
  have h1 : (√(n : ℝ) • (1 : Matrix (BitString n) (BitString n) ℝ)) *
      (√(n : ℝ) • 1) = (n : ℝ) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [add_mul, mul_sub, mul_sub, signedAdjMatrix_sq, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, h1]
  abel

/-- Any set `S` of more than `2 ^ (n - 1)` vertices (`2 ^ (n - 1) < #S`, `1 ≤ n`) supports a
nontrivial linear dependency among `{x⁺ | x ∈ S}`. -/
theorem exists_linear_dep_of_card_gt {n : ℕ} (hn : 1 ≤ n) (σ : HypercubeSignature n)
    {S : Finset (BitString n)} (hS : 2 ^ (n - 1) < #S) :
    ∃ c : BitString n → ℝ, (∀ x ∉ S, c x = 0) ∧ (∃ x ∈ S, c x ≠ 0) ∧
      ∑ x ∈ S, c x • vecPlus σ x = 0 := by
  have hdim : Module.finrank ℝ (subspacePlus σ) < Fintype.card S := by
    rw [(proposition11_finrank_eq hn σ).1, Fintype.card_coe]
    exact hS
  have hnotli : ¬ LinearIndependent ℝ (fun x : S =>
      (⟨vecPlus σ x.1, Submodule.subset_span ⟨x.1, rfl⟩⟩ : subspacePlus σ)) := by
    intro hli
    exact not_lt_of_ge hli.fintype_card_le_finrank hdim
  rw [Fintype.linearIndependent_iff] at hnotli
  push Not at hnotli
  obtain ⟨g, hgs, ⟨x₀, hx₀S⟩, hgx₀⟩ := hnotli
  let c : BitString n → ℝ := fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0
  refine ⟨c, fun x hx => by simp [c, hx],
    ⟨x₀, hx₀S, by simpa [c, hx₀S] using hgx₀⟩, ?_⟩
  have hsub : (∑ x : S, g x • vecPlus σ x.1) = 0 := by
    have := congrArg Subtype.val hgs
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using this
  rw [← hsub, ← Finset.sum_attach S]
  refine sum_congr rfl fun x _ => ?_
  simp [c, x.2]

/-- **Theorem 1 (Huang)**: Any induced subgraph of the `n`-dimensional hypercube `H_n` with more
than half of the vertices (`2 ^ n < 2 * #S`) has a vertex of degree at least `√n`. -/
theorem theorem1_huang {n : ℕ} {S : Finset (BitString n)} (hS : 2 ^ n < 2 * #S) :
    ∃ x ∈ S, √(n : ℝ) ≤ (inducedDegree S x : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, hx, by simp⟩
  · have hgt : 2 ^ (n - 1) < #S := by
      have hpow := Nat.two_pow_pred_mul_two hpos
      omega
    obtain ⟨c, _, hne, hdep⟩ :=
      exists_linear_dep_of_card_gt hpos (HypercubeSignature.canonicalSignature n) hgt
    exact observation10_degree_ge_sqrt_of_linear_dep
      (HypercubeSignature.canonicalSignature n) hne hdep

/-- **Theorem 1 (Huang, `2 ^ (n - 1) + 1` form)**: Any induced subgraph of `H_n` on at least
`2 ^ (n - 1) + 1` vertices has a vertex of degree at least `√n`. -/
theorem theorem1_huang_ge_add_one {n : ℕ} {S : Finset (BitString n)}
    (hS : 2 ^ (n - 1) + 1 ≤ #S) :
    ∃ x ∈ S, √(n : ℝ) ≤ (inducedDegree S x : ℝ) := by
  have hn : 1 ≤ n := by
    by_contra h0
    push Not at h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hle : #S ≤ 1 := by
      simpa [Fintype.card_fun, Fintype.card_bool] using card_le_univ S
    omega
  apply theorem1_huang
  have hpow := Nat.two_pow_pred_mul_two hn
  omega

end Papers.lipics_mfcs_2020_62

end
