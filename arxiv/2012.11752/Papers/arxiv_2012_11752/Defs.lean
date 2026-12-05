module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic

/-!
# Products of Short Cycles: Coordinate Levels, Path Distance, and Cayley Graph

This module defines the foundational vertex-level invariants, level sets, vertex-function
support subspaces, and Cayley graph structure $\mathcal{C}_m^N$ on $(\mathbb{Z}_m)^N$ with
symmetric standard generating set $\{\pm e_k\}_{k=1}^N$, together with its isomorphism to the
$N$-fold Cartesian box power of the $m$-cycle graph and the exact identification of graph
distance from the origin with the coordinatewise path distance.

## Main declarations

- **Coordinate levels, level vectors, and path distance**:
  - `Papers.arxiv_2012_11752.coordLevel`, `Papers.arxiv_2012_11752.coordLevel_def`,
  - `Papers.arxiv_2012_11752.levelVec`, `Papers.arxiv_2012_11752.levelVec_def`,
    `Papers.arxiv_2012_11752.levelVec_apply`,
  - `Papers.arxiv_2012_11752.pathDist`, `Papers.arxiv_2012_11752.pathDist_def`,
    `Papers.arxiv_2012_11752.pathDist_zero`, `Papers.arxiv_2012_11752.pathDist_eq_zero_iff`,
    `Papers.arxiv_2012_11752.pathDist_add_single_eq`, `Papers.arxiv_2012_11752.pathDist_split`,
    `Papers.arxiv_2012_11752.pathDist_add_single_le`,
    `Papers.arxiv_2012_11752.pathDist_sub_single_le`.
- **Distance level sets, general level strata, and supported vertex functions**:
  - `Papers.arxiv_2012_11752.distLevelSet`, `Papers.arxiv_2012_11752.distLevelSet_def`,
    `Papers.arxiv_2012_11752.mem_distLevelSet_iff`,
  - `Papers.arxiv_2012_11752.IsEquiLevel`, `Papers.arxiv_2012_11752.isEquiLevel_iff`,
  - `Papers.arxiv_2012_11752.multiLevelSet`, `Papers.arxiv_2012_11752.mem_multiLevelSet_iff`,
  - `Papers.arxiv_2012_11752.twoLevelSet`, `Papers.arxiv_2012_11752.twoLevelSet_def`,
    `Papers.arxiv_2012_11752.mem_twoLevelSet_iff`,
    `Papers.arxiv_2012_11752.instDecidablePredMemTwoLevelSet`,
  - `Papers.arxiv_2012_11752.supportedOn`, `Papers.arxiv_2012_11752.mem_supportedOn_iff`.
- **Cayley graph $\mathcal{C}_m^N$, coordinate steps, box power, and graph metric**:
  - `Papers.arxiv_2012_11752.cycleProductGraph`,
    `Papers.arxiv_2012_11752.cycleProductGraph_def`,
    `Papers.arxiv_2012_11752.instDecidableRelCycleProductGraphAdj`,
    `Papers.arxiv_2012_11752.cycleProductGraph_adj_iff`,
    `Papers.arxiv_2012_11752.cycleProductGraph_eq_addCayley`,
  - `Papers.arxiv_2012_11752.stepNeighbor`, `Papers.arxiv_2012_11752.stepNeighbor_def`,
    `Papers.arxiv_2012_11752.stepNeighbor_true`, `Papers.arxiv_2012_11752.stepNeighbor_false`,
    `Papers.arxiv_2012_11752.stepNeighbor_injective`,
    `Papers.arxiv_2012_11752.neighborFinset_cycleProductGraph`,
    `Papers.arxiv_2012_11752.cycleProductGraph_degree`,
  - `Papers.arxiv_2012_11752.signStep`, `Papers.arxiv_2012_11752.signStep_def`,
    `Papers.arxiv_2012_11752.signStep_true`, `Papers.arxiv_2012_11752.signStep_false`,
    `Papers.arxiv_2012_11752.stepNeighbor_eq_add_signStep`,
  - `Papers.arxiv_2012_11752.cycleProductGraph_iso_boxPower_cycleGraph`,
    `Papers.arxiv_2012_11752.cycleProductGraph_connected`,
    `Papers.arxiv_2012_11752.cycleProductGraph_dist_zero`.

## Source correspondence

All references are to `hl_jfaa_2020.tex` (`arXiv:2012.11752`),
Section 2 (lines 116–183):
- Coordinate levels $d_k(v)$, level vectors, and path distance $d(v) = \sum_{k=1}^N d_k(v)$:
  `coordLevel`, `levelVec`, `pathDist`.
- Equi-level relation, general level sets $\Sigma_{q_1,\dots,q_M}$ ($M = \lfloor m/2 \rfloor$),
  distance level sets $\Sigma_r$, and two-level strata $\Sigma_{p,q}$:
  `IsEquiLevel`, `multiLevelSet`, `distLevelSet`, `twoLevelSet`, `supportedOn`.
- Cayley graph $\mathcal{C}_m^N = \mathrm{Cay}(\mathbb{Z}_m^N, \{\pm e_k\}_{k=1}^N)$, box product
  structure, $2N$-regularity, connectedness, and graph distance $d(0, v) = d(v)$:
  `cycleProductGraph`, `cycleProductGraph_eq_addCayley`,
  `cycleProductGraph_iso_boxPower_cycleGraph`, `cycleProductGraph_degree`,
  `cycleProductGraph_connected`, `cycleProductGraph_dist_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_11752

open Finset SimpleGraph

/-! ### 1. Coordinate Levels, Level Vectors, and Path Distance -/

section Levels

/-- The one-dimensional cyclic distance (level) of `x : ZMod m` from `0`, equal to
`min x.val (m - x.val)`. -/
@[expose] def coordLevel (m : ℕ) (x : ZMod m) : ℕ :=
  min x.val (m - x.val)

theorem coordLevel_def (m : ℕ) (x : ZMod m) :
    coordLevel m x = min x.val (m - x.val) := rfl

@[simp]
theorem coordLevel_zero (m : ℕ) : coordLevel m 0 = 0 := by
  simp [coordLevel]

theorem coordLevel_neg (m : ℕ) [NeZero m] (x : ZMod m) :
    coordLevel m (-x) = coordLevel m x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hlt : x.val < m := ZMod.val_lt x
    have hneg : (-x).val = m - x.val := by
      have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos m) hpos)]
    simp only [coordLevel, hneg, Nat.sub_sub_self (Nat.le_of_lt hlt), min_comm]

theorem coordLevel_eq_zero_iff (m : ℕ) [NeZero m] {x : ZMod m} :
    coordLevel m x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hlt : x.val < m := ZMod.val_lt x
    simp only [coordLevel, min_eq_iff] at h
    rcases h with ⟨hx, _⟩ | ⟨hsub, _⟩
    · exact (ZMod.val_eq_zero x).mp hx
    · omega
  · rintro rfl; exact coordLevel_zero m

theorem coordLevel_le_div_two (m : ℕ) [NeZero m] (x : ZMod m) :
    coordLevel m x ≤ m / 2 := by
  have hlt : x.val < m := ZMod.val_lt x
  simp only [coordLevel]
  omega

theorem coordLevel_one {m : ℕ} (hm : 2 ≤ m) :
    coordLevel m (1 : ZMod m) = 1 := by
  have : NeZero m := ⟨by omega⟩
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega : m ≠ 1)
  simp only [coordLevel, h1]
  exact min_eq_left (by omega)

theorem coordLevel_neg_one {m : ℕ} (hm : 2 ≤ m) :
    coordLevel m (-1 : ZMod m) = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [coordLevel_neg, coordLevel_one hm]

theorem coordLevel_add_one_le (m : ℕ) [NeZero m] (x : ZMod m) :
    coordLevel m (x + 1) ≤ coordLevel m x + 1 := by
  have hlt : x.val < m := ZMod.val_lt x
  by_cases hm1 : m = 1
  · subst hm1
    have hsub : Subsingleton (ZMod 1) := inferInstance
    rw [Subsingleton.elim (x + 1) 0, coordLevel_zero]
    exact Nat.zero_le _
  · by_cases hlast : x.val + 1 = m
    · have h0 : x + 1 = 0 := by
        have hm0 : (x + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one'' hm1, hlast, Nat.mod_self]
        exact (ZMod.val_eq_zero _).mp hm0
      simp [h0]
    · have hlt' : x.val + 1 < m := by omega
      have hval : (x + 1).val = x.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' hm1, Nat.mod_eq_of_lt hlt']
      simp only [coordLevel, hval]
      omega

theorem coordLevel_sub_one_le (m : ℕ) [NeZero m] (x : ZMod m) :
    coordLevel m (x - 1) ≤ coordLevel m x + 1 := by
  have h : x - 1 = -(-x + 1) := by ring
  rw [h, coordLevel_neg, ← coordLevel_neg m x]
  exact coordLevel_add_one_le m (-x)

theorem coordLevel_le_add_one_add (m : ℕ) [NeZero m] (x : ZMod m) :
    coordLevel m x ≤ coordLevel m (x + 1) + 1 := by
  simpa using coordLevel_sub_one_le m (x + 1)

theorem coordLevel_le_sub_one_add (m : ℕ) [NeZero m] (x : ZMod m) :
    coordLevel m x ≤ coordLevel m (x - 1) + 1 := by
  simpa using coordLevel_add_one_le m (x - 1)

/-- The level vector `(d_1(v), …, d_N(v))` of a vertex `v : Fin N → ZMod m`. -/
@[expose] def levelVec (m N : ℕ) (v : Fin N → ZMod m) : Fin N → ℕ :=
  fun k ↦ coordLevel m (v k)

theorem levelVec_def (m N : ℕ) (v : Fin N → ZMod m) :
    levelVec m N v = fun k ↦ coordLevel m (v k) := rfl

@[simp]
theorem levelVec_apply (m N : ℕ) (v : Fin N → ZMod m) (k : Fin N) :
    levelVec m N v k = coordLevel m (v k) := rfl

/-- The path distance `d(v) = ∑ k, d_k(v)` from the origin to `v : Fin N → ZMod m`. -/
@[expose] def pathDist (m N : ℕ) (v : Fin N → ZMod m) : ℕ :=
  ∑ k : Fin N, coordLevel m (v k)

theorem pathDist_def (m N : ℕ) (v : Fin N → ZMod m) :
    pathDist m N v = ∑ k : Fin N, coordLevel m (v k) := rfl

@[simp]
theorem pathDist_zero (m N : ℕ) : pathDist m N 0 = 0 := by
  simp [pathDist]

theorem pathDist_eq_zero_iff (m N : ℕ) [NeZero m] {v : Fin N → ZMod m} :
    pathDist m N v = 0 ↔ v = 0 := by
  simp only [pathDist, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    coordLevel_eq_zero_iff, funext_iff, Pi.zero_apply]

theorem pathDist_add_single_eq (m N : ℕ) (v : Fin N → ZMod m) (k : Fin N) (c : ZMod m) :
    pathDist m N (v + Pi.single k c) =
      coordLevel m (v k + c) + ∑ j ∈ Finset.univ.erase k, coordLevel m (v j) := by
  rw [pathDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]

theorem pathDist_split (m N : ℕ) (v : Fin N → ZMod m) (k : Fin N) :
    pathDist m N v = coordLevel m (v k) + ∑ j ∈ Finset.univ.erase k, coordLevel m (v j) := by
  rw [pathDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]

theorem pathDist_add_single_le (m N : ℕ) [NeZero m] (v : Fin N → ZMod m) (k : Fin N) :
    pathDist m N (v + Pi.single k 1) ≤ pathDist m N v + 1 := by
  rw [pathDist_add_single_eq, pathDist_split m N v k]
  have h1 := coordLevel_add_one_le m (v k)
  omega

theorem pathDist_sub_single_le (m N : ℕ) [NeZero m] (v : Fin N → ZMod m) (k : Fin N) :
    pathDist m N (v - Pi.single k 1) ≤ pathDist m N v + 1 := by
  rw [sub_eq_add_neg, ← Pi.single_neg, pathDist_add_single_eq, pathDist_split m N v k,
    ← sub_eq_add_neg]
  have h1 := coordLevel_sub_one_le m (v k)
  omega

/-- Two vertices `v, w : Fin N → ZMod m` are equi-level if they have the same number of
coordinates at every cyclic level `ℓ`. -/
def IsEquiLevel (m N : ℕ) (v w : Fin N → ZMod m) : Prop :=
  ∀ ℓ : ℕ,
    (Finset.univ.filter fun k ↦ coordLevel m (v k) = ℓ).card =
    (Finset.univ.filter fun k ↦ coordLevel m (w k) = ℓ).card

@[simp]
theorem isEquiLevel_iff (m N : ℕ) (v w : Fin N → ZMod m) :
    IsEquiLevel m N v w ↔
      ∀ ℓ : ℕ,
        (Finset.univ.filter fun k ↦ coordLevel m (v k) = ℓ).card =
        (Finset.univ.filter fun k ↦ coordLevel m (w k) = ℓ).card := by rfl

/-- For `M = m / 2`, the general level set `Σ_{q_1, …, q_M}` of vertices having `q i`
coordinates at positive level `i + 1` for each `i : Fin (m / 2)`. -/
@[expose] def multiLevelSet (m N : ℕ) (q : Fin (m / 2) → ℕ) : Set (Fin N → ZMod m) :=
  {v | ∀ i : Fin (m / 2),
    (Finset.univ.filter fun k ↦ coordLevel m (v k) = i.val + 1).card = q i}

@[simp]
theorem mem_multiLevelSet_iff (m N : ℕ) (q : Fin (m / 2) → ℕ) (v : Fin N → ZMod m) :
    v ∈ multiLevelSet m N q ↔
      ∀ i : Fin (m / 2),
        (Finset.univ.filter fun k ↦ coordLevel m (v k) = i.val + 1).card = q i := Iff.rfl

/-- The distance level set `Σ_r = {v ∈ (ZMod m)^N | d(v) = r}`. -/
@[expose] def distLevelSet (m N r : ℕ) : Set (Fin N → ZMod m) :=
  {v | pathDist m N v = r}

theorem distLevelSet_def (m N r : ℕ) :
    distLevelSet m N r = {v | pathDist m N v = r} := rfl

@[simp]
theorem mem_distLevelSet_iff (m N r : ℕ) (v : Fin N → ZMod m) :
    v ∈ distLevelSet m N r ↔ pathDist m N v = r := Iff.rfl

/-- Decidable membership in `distLevelSet m N r`. -/
instance instDecidablePredMemDistLevelSet (m N r : ℕ) :
    DecidablePred (· ∈ distLevelSet m N r) :=
  fun v ↦ decidable_of_iff _ (mem_distLevelSet_iff m N r v).symm

/-- The two-level set `Σ_{p,q}` of vertices with exactly `p` coordinates at level `1` and
`q` coordinates at level `2`. -/
@[expose] def twoLevelSet (m N p q : ℕ) : Set (Fin N → ZMod m) :=
  {v | (Finset.univ.filter fun k ↦ coordLevel m (v k) = 1).card = p ∧
    (Finset.univ.filter fun k ↦ coordLevel m (v k) = 2).card = q}

theorem twoLevelSet_def (m N p q : ℕ) :
    twoLevelSet m N p q =
      {v | (Finset.univ.filter fun k ↦ coordLevel m (v k) = 1).card = p ∧
        (Finset.univ.filter fun k ↦ coordLevel m (v k) = 2).card = q} := rfl

@[simp]
theorem mem_twoLevelSet_iff (m N p q : ℕ) (v : Fin N → ZMod m) :
    v ∈ twoLevelSet m N p q ↔
      (Finset.univ.filter fun k ↦ coordLevel m (v k) = 1).card = p ∧
      (Finset.univ.filter fun k ↦ coordLevel m (v k) = 2).card = q := Iff.rfl

/-- Decidable membership in `twoLevelSet m N p q`. -/
instance instDecidablePredMemTwoLevelSet (m N p q : ℕ) :
    DecidablePred (· ∈ twoLevelSet m N p q) :=
  fun v ↦ decidable_of_iff _ (mem_twoLevelSet_iff m N p q v).symm

/-- The `ℂ`-subspace of vertex functions supported inside a vertex set `S`. -/
def supportedOn {m N : ℕ} (S : Set (Fin N → ZMod m)) :
    Submodule ℂ ((Fin N → ZMod m) → ℂ) where
  carrier := {f | ∀ v, v ∉ S → f v = 0}
  add_mem' hf hg v hv := by simp [hf v hv, hg v hv]
  zero_mem' v _ := by rfl
  smul_mem' c f hf v hv := by simp [hf v hv]

@[simp]
theorem mem_supportedOn_iff {m N : ℕ} {S : Set (Fin N → ZMod m)}
    {f : (Fin N → ZMod m) → ℂ} :
    f ∈ supportedOn S ↔ ∀ v, v ∉ S → f v = 0 := by rfl

end Levels

/-! ### 2. The Cayley Graph `C_m^N`, Box Power Isomorphism, and Graph Distance -/

section Graph

/-- The Cayley graph `C_m^N` of `(ZMod m)^N` with symmetric standard generators `{± e_k}`. -/
def cycleProductGraph (m N : ℕ) : SimpleGraph (Fin N → ZMod m) where
  Adj v w := v ≠ w ∧ ∃ k : Fin N, w = v + Pi.single k 1 ∨ w = v - Pi.single k 1
  symm.symm v w := by
    rintro ⟨hne, k, rfl | rfl⟩
    · exact ⟨hne.symm, k, Or.inr (by abel)⟩
    · exact ⟨hne.symm, k, Or.inl (by abel)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cycleProductGraph_def (m N : ℕ) (v w : Fin N → ZMod m) :
    (cycleProductGraph m N).Adj v w ↔
      v ≠ w ∧ ∃ k : Fin N, w = v + Pi.single k 1 ∨ w = v - Pi.single k 1 := by rfl

/-- Decidable adjacency on `cycleProductGraph m N`. -/
instance instDecidableRelCycleProductGraphAdj (m N : ℕ) :
    DecidableRel (cycleProductGraph m N).Adj :=
  fun v w ↦ decidable_of_iff _ (cycleProductGraph_def m N v w).symm

theorem cycleProductGraph_adj_iff {m N : ℕ} (hm : 3 ≤ m) {v w : Fin N → ZMod m} :
    (cycleProductGraph m N).Adj v w ↔
      ∃ k : Fin N, w = v + Pi.single k 1 ∨ w = v - Pi.single k 1 := by
  have : NeZero m := ⟨by omega⟩
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : m ≠ 1)] at hv
    omega
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨k, h | h⟩
    · refine ⟨?_, k, Or.inl h⟩
      intro heq
      have hk := congrFun (heq.trans h) k
      simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hk
      exact h10 hk
    · refine ⟨?_, k, Or.inr h⟩
      intro heq
      have hk := congrFun (heq.trans h) k
      simp only [Pi.sub_apply, Pi.single_eq_same] at hk
      have hk1 : v k + (-1 : ZMod m) = v k + (0 : ZMod m) := by
        calc v k + (-1 : ZMod m) = v k - 1 := (sub_eq_add_neg _ _).symm
          _ = v k := hk.symm
          _ = v k + 0 := (add_zero _).symm
      exact h10 (neg_eq_zero.mp (add_left_cancel hk1))

/-- `cycleProductGraph m N` is the additive Cayley graph of `Fin N → ZMod m` with symmetric
standard generating set `{± e_k}_{k=1}^N`. -/
theorem cycleProductGraph_eq_addCayley (m N : ℕ) :
    cycleProductGraph m N =
      SimpleGraph.addCayley
        (Set.range (fun k : Fin N ↦ Pi.single k (1 : ZMod m)) ∪
         Set.range (fun k : Fin N ↦ -Pi.single k (1 : ZMod m))) := by
  ext v w
  rw [cycleProductGraph_def, SimpleGraph.addCayley_adj']
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨Pi.single k 1, Or.inl ⟨k, rfl⟩, Or.inl rfl⟩
    · exact ⟨-Pi.single k 1, Or.inr ⟨k, rfl⟩, Or.inl (sub_eq_add_neg v (Pi.single k 1)).symm⟩
  · rintro ⟨g, ⟨k, rfl⟩ | ⟨k, rfl⟩, h | h⟩
    · exact ⟨k, Or.inl h.symm⟩
    · exact ⟨k, Or.inr (eq_sub_of_add_eq h.symm)⟩
    · exact ⟨k, Or.inr (by rw [← h, sub_eq_add_neg])⟩
    · exact ⟨k, Or.inl (by rw [h]; exact (neg_add_cancel_right w (Pi.single k 1)).symm)⟩

private theorem zmod_one_ne_neg_one {m : ℕ} (hm : 3 ≤ m) :
    (1 : ZMod m) ≠ -1 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    calc (2 : ZMod m) = 1 + 1 := (one_add_one_eq_two).symm
      _ = -1 + 1 := by rw [← h]
      _ = 0 := neg_add_cancel 1
  have hval := congrArg ZMod.val h2
  have h2cast : ((2 : ℕ) : ZMod m) = 2 := rfl
  rw [ZMod.val_zero, ← h2cast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < m)] at hval
  omega

/-- Coordinate-step neighbor of `v` in direction `(k, b)` (`b = true` adds `e_k`,
`b = false` subtracts `e_k`). -/
def stepNeighbor {m N : ℕ} (v : Fin N → ZMod m) (kb : Fin N × Bool) : Fin N → ZMod m :=
  if kb.2 then v + Pi.single kb.1 1 else v - Pi.single kb.1 1

theorem stepNeighbor_def {m N : ℕ} (v : Fin N → ZMod m) (kb : Fin N × Bool) :
    stepNeighbor v kb = if kb.2 then v + Pi.single kb.1 1 else v - Pi.single kb.1 1 := by rfl

@[simp]
theorem stepNeighbor_true {m N : ℕ} (v : Fin N → ZMod m) (k : Fin N) :
    stepNeighbor v (k, true) = v + Pi.single k 1 := by rfl

@[simp]
theorem stepNeighbor_false {m N : ℕ} (v : Fin N → ZMod m) (k : Fin N) :
    stepNeighbor v (k, false) = v - Pi.single k 1 := by rfl

theorem stepNeighbor_injective {m N : ℕ} (hm : 3 ≤ m) (v : Fin N → ZMod m) :
    Function.Injective (stepNeighbor v) := by
  have : NeZero m := ⟨by omega⟩
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : m ≠ 1)] at hv
    omega
  have h1n : (1 : ZMod m) ≠ -1 := zmod_one_ne_neg_one hm
  rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
  by_cases hk : k₁ = k₂
  · subst hk
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have h := congrFun heq k₁
      simp only [stepNeighbor_false, stepNeighbor_true, Pi.sub_apply, Pi.add_apply,
        Pi.single_eq_same] at h
      have h' : v k₁ + (-1 : ZMod m) = v k₁ + (1 : ZMod m) := by
        simpa [sub_eq_add_neg] using h
      exact h1n (add_left_cancel h').symm
    · exfalso
      have h := congrFun heq k₁
      simp only [stepNeighbor_false, stepNeighbor_true, Pi.sub_apply, Pi.add_apply,
        Pi.single_eq_same] at h
      have h' : v k₁ + (1 : ZMod m) = v k₁ + (-1 : ZMod m) := by
        simpa [sub_eq_add_neg] using h
      exact h1n (add_left_cancel h')
    · rfl
  · exfalso
    have h := congrFun heq k₁
    cases b₁ <;> cases b₂ <;>
      simp only [stepNeighbor_false, stepNeighbor_true, Pi.sub_apply, Pi.add_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hk] at h
    · have h' : v k₁ + (-1 : ZMod m) = v k₁ + (0 : ZMod m) := by
        simpa [sub_eq_add_neg] using h
      exact h10 (neg_eq_zero.mp (add_left_cancel h'))
    · have h' : v k₁ + (-1 : ZMod m) = v k₁ + (0 : ZMod m) := by
        simpa [sub_eq_add_neg] using h
      exact h10 (neg_eq_zero.mp (add_left_cancel h'))
    · have h' : v k₁ + (1 : ZMod m) = v k₁ + (0 : ZMod m) := by simpa using h
      exact h10 (add_left_cancel h')
    · have h' : v k₁ + (1 : ZMod m) = v k₁ + (0 : ZMod m) := by simpa using h
      exact h10 (add_left_cancel h')

theorem neighborFinset_cycleProductGraph {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin N → ZMod m) :
    (cycleProductGraph m N).neighborFinset v =
      Finset.univ.image (stepNeighbor v) := by
  ext w
  simp only [mem_neighborFinset, cycleProductGraph_adj_iff hm, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool, stepNeighbor_false,
    stepNeighbor_true, eq_comm]
  exact ⟨fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩, fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩⟩

/-- For `m ≥ 3`, every vertex of `C_m^N` has degree `2 * N`. -/
theorem cycleProductGraph_degree {m N : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Fin N → ZMod m) :
    (cycleProductGraph m N).degree v = 2 * N := by
  rw [SimpleGraph.degree, neighborFinset_cycleProductGraph hm,
    Finset.card_image_of_injective _ (stepNeighbor_injective hm v),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Signed unit step `±1 : ZMod m` indexed by `Bool`. -/
@[expose] def signStep (m : ℕ) (b : Bool) : ZMod m :=
  if b then 1 else -1

theorem signStep_def (m : ℕ) (b : Bool) :
    signStep m b = if b then 1 else -1 := rfl

@[simp]
theorem signStep_true (m : ℕ) : signStep m true = 1 := rfl

@[simp]
theorem signStep_false (m : ℕ) : signStep m false = -1 := rfl

theorem stepNeighbor_eq_add_signStep {m N : ℕ} (v : Fin N → ZMod m) (k : Fin N) (b : Bool) :
    stepNeighbor v (k, b) = v + Pi.single k (signStep m b) := by
  cases b
  · simp [sub_eq_add_neg, Pi.single_neg]
  · simp

/-- For `m ≥ 3`, `cycleProductGraph m N` is isomorphic to the `N`-fold Cartesian box power of
Mathlib's `SimpleGraph.cycleGraph m`. -/
def cycleProductGraph_iso_boxPower_cycleGraph {m N : ℕ} (hm : 3 ≤ m) :
    cycleProductGraph m N ≃g SimpleGraph.boxPower N (SimpleGraph.cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩
  refine
    { toEquiv := Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv m).toEquiv.symm
      map_rel_iff' := ?_ }
  intro v w
  rw [SimpleGraph.boxPower_adj, cycleProductGraph_adj_iff hm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  constructor
  · rintro ⟨k, hadj, hother⟩
    refine ⟨k, ?_⟩
    rw [SimpleGraph.cycleGraph_adj] at hadj
    rcases hadj with h | h
    · right
      have h1 :
          (ZMod.finEquiv (n + 3)).symm (v k) - (ZMod.finEquiv (n + 3)).symm (w k) = 1 := h
      have h2 : v k - w k = 1 := by
        apply (ZMod.finEquiv (n + 3)).symm.injective
        simpa [map_sub] using h1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.sub_apply, Pi.single_eq_same]
        rw [eq_add_of_sub_eq h2]
        ring
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hjk, sub_zero]
        exact ((ZMod.finEquiv (n + 3)).symm.injective (hother j hjk)).symm
    · left
      have h1 :
          (ZMod.finEquiv (n + 3)).symm (w k) - (ZMod.finEquiv (n + 3)).symm (v k) = 1 := h
      have h2 : w k - v k = 1 := by
        apply (ZMod.finEquiv (n + 3)).symm.injective
        simpa [map_sub] using h1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.add_apply, Pi.single_eq_same]
        exact eq_add_of_sub_eq' h2
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hjk, add_zero]
        exact ((ZMod.finEquiv (n + 3)).symm.injective (hother j hjk)).symm
  · rintro ⟨k, rfl | rfl⟩
    · refine ⟨k, ?_, fun j hjk ↦ by simp [Pi.single_eq_of_ne hjk]⟩
      rw [SimpleGraph.cycleGraph_adj]
      right
      have hk :
          ((v + Pi.single k (1 : ZMod (n + 3))) : Fin N → ZMod (n + 3)) k = v k + 1 := by
        simp
      change (ZMod.finEquiv (n + 3)).symm
        (((v + Pi.single k (1 : ZMod (n + 3))) : Fin N → ZMod (n + 3)) k) -
        (ZMod.finEquiv (n + 3)).symm (v k) = 1
      rw [hk, map_add, map_one, add_sub_cancel_left]
    · refine ⟨k, ?_, fun j hjk ↦ by simp [Pi.single_eq_of_ne hjk]⟩
      rw [SimpleGraph.cycleGraph_adj]
      left
      have hk :
          ((v - Pi.single k (1 : ZMod (n + 3))) : Fin N → ZMod (n + 3)) k = v k - 1 := by
        simp
      change (ZMod.finEquiv (n + 3)).symm (v k) -
        (ZMod.finEquiv (n + 3)).symm
          (((v - Pi.single k (1 : ZMod (n + 3))) : Fin N → ZMod (n + 3)) k) = 1
      rw [hk, map_sub, map_one, sub_sub_cancel]

private theorem exists_walk_add_nsmul_single {m N : ℕ} (hm : 3 ≤ m)
    (v : Fin N → ZMod m) (k : Fin N) (s : ℕ) :
    ∃ p : (cycleProductGraph m N).Walk v (v + (s : ZMod m) • Pi.single k 1), p.length = s := by
  induction s with
  | zero => refine ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : (cycleProductGraph m N).Adj (v + (s : ZMod m) • Pi.single k 1)
        (v + ((s + 1 : ℕ) : ZMod m) • Pi.single k 1) := by
      rw [cycleProductGraph_adj_iff hm]
      exact ⟨k, Or.inl (by push_cast; rw [add_smul, one_smul, add_assoc])⟩
    exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩

private theorem exists_walk_sub_nsmul_single {m N : ℕ} (hm : 3 ≤ m)
    (v : Fin N → ZMod m) (k : Fin N) (s : ℕ) :
    ∃ p : (cycleProductGraph m N).Walk v (v - (s : ZMod m) • Pi.single k 1), p.length = s := by
  induction s with
  | zero => refine ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : (cycleProductGraph m N).Adj (v - (s : ZMod m) • Pi.single k 1)
        (v - ((s + 1 : ℕ) : ZMod m) • Pi.single k 1) := by
      rw [cycleProductGraph_adj_iff hm]
      exact ⟨k, Or.inr (by push_cast; rw [add_smul, one_smul, sub_add_eq_sub_sub])⟩
    exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩

private theorem exists_walk_update_coord {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin N → ZMod m) (k : Fin N) (x : ZMod m) (hv : v k = 0) :
    ∃ p : (cycleProductGraph m N).Walk v (Function.update v k x),
      p.length = coordLevel m x := by
  have hlt : x.val < m := ZMod.val_lt x
  by_cases hle : x.val ≤ m - x.val
  · obtain ⟨p, hp⟩ := exists_walk_add_nsmul_single hm v k x.val
    have heq : v + (x.val : ZMod m) • Pi.single k 1 = Function.update v k x := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [hv]
      · simp [Pi.single_eq_of_ne hjk, Function.update_of_ne hjk]
    exact ⟨p.copy rfl heq, by rw [Walk.length_copy, hp, coordLevel, min_eq_left hle]⟩
  · obtain ⟨p, hp⟩ := exists_walk_sub_nsmul_single hm v k (m - x.val)
    have heq : v - ((m - x.val : ℕ) : ZMod m) • Pi.single k 1 = Function.update v k x := by
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Function.update_self, hv, zero_sub]
        rw [Nat.cast_sub (Nat.le_of_lt hlt), ZMod.natCast_self, zero_sub, neg_neg,
          ZMod.natCast_zmod_val]
      · simp [Pi.single_eq_of_ne hjk, Function.update_of_ne hjk]
    exact ⟨p.copy rfl heq,
      by rw [Walk.length_copy, hp, coordLevel, min_eq_right (Nat.le_of_not_le hle)]⟩

private theorem exists_walk_from_zero_length_eq_pathDist {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin N → ZMod m) :
    ∃ p : (cycleProductGraph m N).Walk 0 v, p.length = pathDist m N v := by
  have hgen : ∀ (S : Finset (Fin N)),
      ∃ p : (cycleProductGraph m N).Walk 0 (fun k ↦ if k ∈ S then v k else 0),
        p.length = ∑ k ∈ S, coordLevel m (v k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => refine ⟨Walk.nil.copy rfl (by ext k; simp), by simp⟩
    | @insert a S ha ih =>
      obtain ⟨p, hp⟩ := ih
      have ha0 : (fun k ↦ if k ∈ S then v k else 0) a = 0 := by simp [ha]
      obtain ⟨q, hq⟩ :=
        exists_walk_update_coord hm (fun k ↦ if k ∈ S then v k else 0) a (v a) ha0
      have heq :
          Function.update (fun k ↦ if k ∈ S then v k else 0) a (v a) =
            (fun k ↦ if k ∈ insert a S then v k else 0) := by
        ext k
        by_cases hka : k = a
        · subst hka; simp
        · simp [hka]
      exact ⟨(p.append q).copy rfl heq,
        by rw [Walk.length_copy, Walk.length_append, hp, hq, Finset.sum_insert ha, add_comm]⟩
  obtain ⟨p, hp⟩ := hgen Finset.univ
  exact ⟨p.copy rfl (by ext k; simp), by simpa [pathDist] using hp⟩

/-- For `m ≥ 3`, `cycleProductGraph m N` is connected. -/
theorem cycleProductGraph_connected {m N : ℕ} (hm : 3 ≤ m) :
    (cycleProductGraph m N).Connected := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨pu, _⟩ := exists_walk_from_zero_length_eq_pathDist hm u
  obtain ⟨pv, _⟩ := exists_walk_from_zero_length_eq_pathDist hm v
  exact ⟨pu.reverse.append pv⟩

private theorem pathDist_le_walk_length {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    {u v : Fin N → ZMod m} (p : (cycleProductGraph m N).Walk u v) :
    pathDist m N v ≤ pathDist m N u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hstep : pathDist m N b ≤ pathDist m N a + 1 := by
      rw [cycleProductGraph_adj_iff hm] at hadj
      rcases hadj with ⟨k, rfl | rfl⟩
      · exact pathDist_add_single_le m N a k
      · exact pathDist_sub_single_le m N a k
    simp only [Walk.length_cons]
    omega

/-- For `m ≥ 3`, the coordinatewise path distance `pathDist m N v` equals the graph distance
from `0` to `v` in `cycleProductGraph m N`. -/
theorem cycleProductGraph_dist_zero {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin N → ZMod m) :
    (cycleProductGraph m N).dist 0 v = pathDist m N v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_from_zero_length_eq_pathDist hm v
    exact (SimpleGraph.dist_le p).trans_eq hp
  · have hreach : (cycleProductGraph m N).Reachable 0 v :=
      (cycleProductGraph_connected hm).preconnected 0 v
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hle := pathDist_le_walk_length hm p
    simp only [pathDist_zero, zero_add, hp] at hle
    exact hle

end Graph

end Papers.arxiv_2012_11752
