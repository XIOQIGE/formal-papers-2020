module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Defs
public import Papers.arxiv_2007_08123.Partition1D
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dynamic Two-Dimensional Grid Partition (Lemma 9 / `lem:2d`)

This module formalizes Section 3.2 (**Lemma 9 / `lem:2d`**, `main.tex:222-241`) of David
Eppstein's *Dynamic Products of Ranks* (`arXiv:2007.08123`).

We instantiate Lemma 8 (`lem_1d`) on both the `x`- and `y`-coordinates with the positive concave
target function `f2D x = √(x * log (x + 2))`, whose values satisfy `f2D n = Θ(√(n log n))` for
all `n ≥ 1`. Each 2D subset `S_{idX, idY}` consists of the active points belonging to `x`-block
`idX` and `y`-block `idY`.

## Main definitions

* `f2D`: the positive concave target function `fun x ↦ Real.sqrt (x * Real.log (x + 2))`.
* `DynPartition2D`: pair of dynamic 1D partitions `(partX, partY)` over a planar point set `pts`.
* `DynPartition2D.Valid`, `DynPartition2D.activeCells`, `DynPartition2D.cell`
* `DynPartition2D.insertM`, `DynPartition2D.deleteM`

## Main results

* `f2D_concave`, `f2D_zero`, `f2D_pos`: analytic concavity of `√(x * log (x + 2))` on `[0, ∞)`.
* `DynPartition2D.insertM_spec`, `DynPartition2D.deleteM_spec`
* `lem_2d`: **Lemma 9 (`lem:2d`, `main.tex:226-234`)** — all three bullets (`O(n / log n)` cells,
  `O(√(n / log n))` non-rigid cells of total size `O(√(n log n))`, and `O(√(n / log n))` replaced
  cells of total size `O(√(n log n))`).
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Concavity of `f2D x = √(x * log (x + 2))` -/

/-- Target block-size function `f(x) = √(x * log (x + 2)) = Θ(√(x log x))` for `x ≥ 1`. -/
noncomputable def f2D (x : ℝ) : ℝ := Real.sqrt (x * Real.log (x + 2))

theorem f2D_zero : f2D 0 = 0 := by simp [f2D]

theorem f2D_pos {x : ℝ} (hx : 0 < x) : 0 < f2D x := by
  unfold f2D
  apply Real.sqrt_pos.mpr
  have hlog : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  exact mul_pos hx hlog

/-- Helper: `1 / 2 < Real.log 2`. -/
private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

/-- Analytic concavity of `f2D x = √(x * log (x + 2))` on `[0, ∞)`. -/
theorem f2D_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f2D := by
  set g : ℝ → ℝ := fun x ↦ x * Real.log (x + 2)
  set g' : ℝ → ℝ := fun x ↦ Real.log (x + 2) + x / (x + 2)
  set g'' : ℝ → ℝ := fun x ↦ 1 / (x + 2) + 2 / (x + 2) ^ 2
  set f' : ℝ → ℝ := fun x ↦ g' x / (2 * Real.sqrt (g x))
  set f'' : ℝ → ℝ := fun x ↦
    (2 * g'' x * g x - g' x ^ 2) / (4 * g x * Real.sqrt (g x))
  have hg_pos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < g x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    exact mul_pos hx0 (Real.log_pos (by linarith))
  have hcont : ContinuousOn f2D (Set.Ici (0 : ℝ)) := by
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (x + 2)) (Set.Ici (0 : ℝ)) := by
      intro x hx
      refine (Real.continuousAt_log (by
        have : (0 : ℝ) ≤ x := hx; dsimp only [Pi.add_apply, id_eq]; linarith)).comp
        (continuousAt_id.add continuousAt_const) |>.continuousWithinAt
    exact (continuousOn_id.mul hlog).sqrt
  have hdg : ∀ x > (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := (hasDerivAt_id x).add_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 2)) (1 / (x + 2)) x := by
      simpa [div_eq_mul_inv] using h1.log (by linarith)
    exact ((hasDerivAt_id x).mul h2).congr_deriv (by dsimp only [g', id_eq]; ring)
  have hdg' : ∀ x > (0 : ℝ), HasDerivAt g' (g'' x) x := by
    intro x hx
    have hne : x + 2 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := (hasDerivAt_id x).add_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 2)) (1 / (x + 2)) x := by
      simpa [div_eq_mul_inv] using h1.log hne
    have h3 : HasDerivAt (fun t : ℝ ↦ t / (t + 2)) ((1 * (x + 2) - x * 1) / (x + 2) ^ 2) x :=
      (hasDerivAt_id x).div h1 hne
    exact (h2.add h3).congr_deriv (by dsimp only [g'']; field_simp [hne]; ring)
  have hdf : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt f2D (f' x) x := by
    intro x hx
    have hxpos : 0 < x := by rwa [interior_Ici] at hx
    have hgp : 0 < g x := hg_pos x hx
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (g x))) (g x) :=
      Real.hasDerivAt_sqrt hgp.ne'
    exact (hsqrt.comp x (hdg x hxpos)).congr_deriv (by dsimp only [f']; ring)
  have hdf' : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt f' (f'' x) x := by
    intro x hx
    have hxpos : 0 < x := by rwa [interior_Ici] at hx
    have hgp : 0 < g x := hg_pos x hx
    have hspos : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgp
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (g t))
        (2 * (g' x / (2 * Real.sqrt (g x)))) x := by
      have h1 := (hdf x hx).const_mul 2
      simpa [f2D, f'] using h1
    refine ((hdg' x hxpos).div hden (by positivity)).congr_deriv ?_
    dsimp only [f'']
    have hsq : Real.sqrt (g x) ^ 2 = g x := Real.sq_sqrt hgp.le
    field_simp [hspos.ne', hgp.ne']
    nlinarith [hsq]
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) hcont
    (fun x hx ↦ (hdf x hx).hasDerivWithinAt)
    (fun x hx ↦ (hdf' x hx).hasDerivWithinAt) ?_
  intro x hx
  have hxpos : 0 < x := by rwa [interior_Ici] at hx
  have hgp : 0 < g x := hg_pos x hx
  have hspos : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hgp
  simp only [f'']
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hx2 : 0 < x + 2 := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log (x + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_gt : (1 / 2 : ℝ) < Real.log (x + 2) := lt_of_lt_of_le half_lt_log_two hlog_ge
  have hnum_eq : 2 * g'' x * g x - g' x ^ 2 =
      Real.log (x + 2) * (4 * x / (x + 2) ^ 2 - Real.log (x + 2)) - x ^ 2 / (x + 2) ^ 2 := by
    simp only [g, g', g'']
    field_simp [hx2.ne']
    ring
  rw [hnum_eq]
  have hamgm : 4 * x / (x + 2) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (x - 2)]
  have hterm1 : Real.log (x + 2) * (4 * x / (x + 2) ^ 2 - Real.log (x + 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hterm2 : 0 ≤ x ^ 2 / (x + 2) ^ 2 := by positivity
  linarith

/-! ### Two-Dimensional Dynamic Partition State and Operations -/

/-- Dynamic two-dimensional grid partition built from two Lemma 8 one-dimensional partitions
(`partX` on `x`-coordinates and `partY` on `y`-coordinates) with parameter `f2D`. -/
structure DynPartition2D where
  /-- Current active point set. -/
  pts : Finset Point2D
  /-- Dynamic 1D partition of the `x`-coordinates. -/
  partX : DynPartition1D ℝ
  /-- Dynamic 1D partition of the `y`-coordinates. -/
  partY : DynPartition1D ℝ

/-- Empty 2D partition. -/
def DynPartition2D.empty : DynPartition2D where
  pts := ∅
  partX := DynPartition1D.empty ℝ
  partY := DynPartition1D.empty ℝ

/-- Full validity invariant of `DynPartition2D`. -/
@[expose] def DynPartition2D.Valid (st : DynPartition2D) : Prop :=
  HasDistinctCoords (st.pts : Set Point2D) ∧
  st.partX.Valid f2D ∧
  st.partY.Valid f2D ∧
  (∀ x, x ∈ st.partX.elems ↔ ∃ p ∈ st.pts, p.1 = x) ∧
  (∀ y, y ∈ st.partY.elems ↔ ∃ p ∈ st.pts, p.2 = y)

theorem DynPartition2D.valid_empty : DynPartition2D.empty.Valid := by
  refine ⟨⟨fun p hp ↦ by simp [DynPartition2D.empty] at hp,
    fun p hp ↦ by simp [DynPartition2D.empty] at hp⟩,
    DynPartition1D.valid_empty f2D, DynPartition1D.valid_empty f2D, ?_, ?_⟩ <;>
  · intro z; simp [DynPartition2D.empty, DynPartition1D.empty_eq, DynPartition1D.elems_eq,
    BTree.keys]

/-- The set of active grid-cell identifiers `(idX, idY)`. -/
def DynPartition2D.activeCells (st : DynPartition2D) : Finset (ℕ × ℕ) :=
  st.partX.activeIds.toFinset ×ˢ st.partY.activeIds.toFinset

/-- Membership characterization for `DynPartition2D.activeCells`. -/
theorem DynPartition2D.mem_activeCells {st : DynPartition2D} {c : ℕ × ℕ} :
    c ∈ st.activeCells ↔ c.1 ∈ st.partX.activeIds ∧ c.2 ∈ st.partY.activeIds := by
  simp [DynPartition2D.activeCells]

/-- The subset `S_{idX, idY}` of points lying in `x`-block `idX` and `y`-block `idY`. -/
noncomputable def DynPartition2D.cell (st : DynPartition2D) (idX idY : ℕ) : Finset Point2D := by
  classical
  exact st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX ∧ p.2 ∈ st.partY.blockElems idY)

/-- Membership characterization for `DynPartition2D.cell`. -/
theorem DynPartition2D.mem_cell {st : DynPartition2D} {idX idY : ℕ} {p : Point2D} :
    p ∈ st.cell idX idY ↔
      p ∈ st.pts ∧ p.1 ∈ st.partX.blockElems idX ∧ p.2 ∈ st.partY.blockElems idY := by
  simp [DynPartition2D.cell]

/-- The empty 2D partition has empty point set and no active cells. -/
theorem DynPartition2D.empty_spec :
    DynPartition2D.empty.pts = ∅ ∧ DynPartition2D.empty.activeCells = ∅ ∧
    DynPartition2D.empty.partX.activeIds = [] ∧ DynPartition2D.empty.partY.activeIds = [] := by
  simp [DynPartition2D.empty, DynPartition2D.activeCells, DynPartition1D.empty_eq,
    DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.toList_leaf]

/-- Insert a point `p` (with coordinates disjoint from existing points) into the 2D partition.
Returns `(st', touchedX, touchedY)` in `O(log n)` time. -/
noncomputable def DynPartition2D.insertM (p : Point2D) (st : DynPartition2D) :
    TimeM ℕ (DynPartition2D × List ℕ × List ℕ) := do
  let (px', tx) ← st.partX.insertM f2D p.1
  let (py', ty) ← st.partY.insertM f2D p.2
  pure ({ pts := insert p st.pts, partX := px', partY := py' }, tx, ty)

/-- Delete an existing point `p ∈ st.pts` from the 2D partition.
Returns `(st', touchedX, touchedY)` in `O(log n)` time. -/
noncomputable def DynPartition2D.deleteM (p : Point2D) (st : DynPartition2D) :
    TimeM ℕ (DynPartition2D × List ℕ × List ℕ) := do
  let (px', tx) ← st.partX.deleteM f2D p.1
  let (py', ty) ← st.partY.deleteM f2D p.2
  pure ({ pts := st.pts.erase p, partX := px', partY := py' }, tx, ty)

/-- Componentwise return value of `DynPartition2D.insertM`. -/
theorem DynPartition2D.insertM_parts (p : Point2D) (st : DynPartition2D) :
    (st.insertM p).ret =
      ({ pts := insert p st.pts,
         partX := (st.partX.insertM f2D p.1).ret.1,
         partY := (st.partY.insertM f2D p.2).ret.1 },
       (st.partX.insertM f2D p.1).ret.2,
       (st.partY.insertM f2D p.2).ret.2) := by
  simp [DynPartition2D.insertM]

/-- Componentwise return value of `DynPartition2D.deleteM`. -/
theorem DynPartition2D.deleteM_parts (p : Point2D) (st : DynPartition2D) :
    (st.deleteM p).ret =
      ({ pts := st.pts.erase p,
         partX := (st.partX.deleteM f2D p.1).ret.1,
         partY := (st.partY.deleteM f2D p.2).ret.1 },
       (st.partX.deleteM f2D p.1).ret.2,
       (st.partY.deleteM f2D p.2).ret.2) := by
  simp [DynPartition2D.deleteM]

/-! ### Helper Lemmas on Cell Cardinalities, Disjointness, and Rigidity -/

/-- For a valid `DynPartition2D`, `partX.size = pts.card` and `partY.size = pts.card`. -/
theorem DynPartition2D.sizes_eq_card {st : DynPartition2D} (h : st.Valid) :
    st.partX.size = st.pts.card ∧ st.partY.size = st.pts.card := by
  classical
  obtain ⟨hdist, hpx, hpy, hmemX, hmemY⟩ := h
  constructor
  · have hnd : st.partX.elems.Nodup := hpx.1.elem_wf.sorted.nodup_keys
    have heq : st.partX.elems.toFinset = st.pts.image Prod.fst := by
      ext x; simp [hmemX]
    have hcard_img : (st.pts.image Prod.fst).card = st.pts.card :=
      Finset.card_image_of_injOn fun a ha b hb hab ↦ hdist.1 ha hb hab
    have hlen : st.partX.elems.length = st.partX.size := by
      simp [DynPartition1D.elems_eq, DynPartition1D.size_eq, BTree.keys, BTree.length_toList]
    rw [← hlen, ← List.toFinset_card_of_nodup hnd, heq, hcard_img]
  · have hnd : st.partY.elems.Nodup := hpy.1.elem_wf.sorted.nodup_keys
    have heq : st.partY.elems.toFinset = st.pts.image Prod.snd := by
      ext y; simp [hmemY]
    have hcard_img : (st.pts.image Prod.snd).card = st.pts.card :=
      Finset.card_image_of_injOn fun a ha b hb hab ↦ hdist.2 ha hb hab
    have hlen : st.partY.elems.length = st.partY.size := by
      simp [DynPartition1D.elems_eq, DynPartition1D.size_eq, BTree.keys, BTree.length_toList]
    rw [← hlen, ← List.toFinset_card_of_nodup hnd, heq, hcard_img]

/-- Helper: distinct active block IDs in a `StructValid` 1D partition have disjoint `blockElems`. -/
private theorem blockElems_disjoint_of_ne {st : DynPartition1D ℝ} (h : st.StructValid)
    {id1 id2 : ℕ} (h1 : id1 ∈ st.activeIds) (h2 : id2 ∈ st.activeIds) (hne : id1 ≠ id2)
    {z : ℝ} (hz1 : z ∈ st.blockElems id1) (hz2 : z ∈ st.blockElems id2) : False := by
  rcases List.mem_map.mp h1 with ⟨p1, hp1, rfl⟩
  rcases List.mem_map.mp h2 with ⟨p2, hp2, rfl⟩
  obtain ⟨i1, hi1, hbi1⟩ := List.mem_iff_getElem.mp hp1
  obtain ⟨i2, hi2, hbi2⟩ := List.mem_iff_getElem.mp hp2
  have hne_idx : i1 ≠ i2 := fun heq ↦ hne (by subst heq; rw [← hbi1, ← hbi2])
  have hs1 : z ∈ blockSlice st.elems st.blocks i1 := by
    rw [← h.blockElems_eq_slice hi1, hbi1]; exact hz1
  have hs2 : z ∈ blockSlice st.elems st.blocks i2 := by
    rw [← h.blockElems_eq_slice hi2, hbi2]; exact hz2
  simp only [blockSlice_eq, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hs1 hs2
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hi1' : i1 + 1 < st.blocks.length := by omega
    rw [List.getElem?_eq_getElem hi1'] at hs1
    have hz_lt : z < st.blocks[i1 + 1].1 := of_decide_eq_true hs1.2.2
    have hle : st.blocks[i1 + 1].1 ≤ st.blocks[i2].1 := by
      by_cases heq : i1 + 1 = i2
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i1 + 1) i2 hi1' hi2
          (by omega)).le
    linarith [hs2.2.1]
  · have hi2' : i2 + 1 < st.blocks.length := by omega
    rw [List.getElem?_eq_getElem hi2'] at hs2
    have hz_lt : z < st.blocks[i2 + 1].1 := of_decide_eq_true hs2.2.2
    have hle : st.blocks[i2 + 1].1 ≤ st.blocks[i1].1 := by
      by_cases heq : i2 + 1 = i1
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i2 + 1) i1 hi2' hi1
          (by omega)).le
    linarith [hs1.2.1]

/-- Helper: every element `z ∈ st.elems` belongs to some active block `id ∈ st.activeIds`. -/
private theorem exists_activeId_mem_blockElems {st : DynPartition1D ℝ} (h : st.StructValid)
    {z : ℝ} (hz : z ∈ st.elems) : ∃ id ∈ st.activeIds, z ∈ st.blockElems id := by
  rw [← h.flatten_eq, List.mem_flatten] at hz
  obtain ⟨sl, hsl, hz_sl⟩ := hz
  rcases List.mem_map.mp hsl with ⟨i, hi_rng, rfl⟩
  have hi : i < st.blocks.length := List.mem_range.mp hi_rng
  refine ⟨st.blocks[i].2, List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩, ?_⟩
  rw [h.blockElems_eq_slice hi]
  exact hz_sl

/-- Helper: for any `z : ℝ`, `z` lies in the contiguous interval of at most one active block; for
every other active block `id' ≠ id0`, `z` is strictly below or strictly above `blockElems id'`. -/
private theorem exists_unique_block_interval {st : DynPartition1D ℝ} (h : st.StructValid)
    (z : ℝ) :
    ∃ id0 : ℕ, (st.blocks ≠ [] → id0 ∈ st.activeIds) ∧
      (∀ id ∈ st.activeIds, id ≠ id0 →
        (∀ y ∈ st.blockElems id, z < y) ∨ (∀ y ∈ st.blockElems id, y < z)) := by
  by_cases hnil : st.blocks = []
  · exact ⟨0, fun hne ↦ (hne hnil).elim, fun id hid _ ↦ by
      simp [DynPartition1D.activeIds_eq, hnil] at hid⟩
  · have hpos : 0 < st.blocks.length := List.length_pos_of_ne_nil hnil
    -- Pick the last block index i0 with st.blocks[i0].1 ≤ z, or 0 if z < st.blocks[0].1.
    let S := (List.range st.blocks.length).filter (fun j ↦
      match st.blocks[j]? with | none => false | some p => decide (p.1 ≤ z))
    by_cases hS : S = []
    · -- z < st.blocks[0].1, so z is strictly less than ALL elements in ALL blocks!
      refine ⟨st.blocks[0].2, fun _ ↦ List.mem_map.mpr ⟨_, List.getElem_mem hpos, rfl⟩, ?_⟩
      intro id hid _
      left
      intro y hy
      rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩
      obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
      have hys : y ∈ blockSlice st.elems st.blocks j := by
        rw [← h.blockElems_eq_slice hj, hpj]; exact hy
      simp only [blockSlice_eq, List.getElem?_eq_getElem hj, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hys
      have hnot : j ∉ S := by rw [hS]; simp
      simp only [S, List.mem_filter, List.mem_range, List.getElem?_eq_getElem hj,
        decide_eq_true_eq, not_and] at hnot
      have hlt : z < st.blocks[j].1 := not_le.mp (hnot hj)
      exact hlt.trans_le hys.2.1
    · -- S is nonempty; take i0 = S.getLast hS.
      set i0 := S.getLast hS
      have hi0_S : i0 ∈ S := List.getLast_mem hS
      have hi0 : i0 < st.blocks.length := (List.mem_filter.mp hi0_S).1 |> List.mem_range.mp
      have hi0_le : st.blocks[i0].1 ≤ z := by
        have h2 := (List.mem_filter.mp hi0_S).2
        rw [List.getElem?_eq_getElem hi0] at h2
        exact of_decide_eq_true h2
      have hgt_i0 : ∀ j, i0 < j → ∀ (hj : j < st.blocks.length), z < (st.blocks[j]'hj).1 := by
        intro j hlt hj
        by_contra hle
        push Not at hle
        have hj_S : j ∈ S := by
          simp only [S, List.mem_filter, List.mem_range, List.getElem?_eq_getElem hj,
            decide_eq_true_eq]
          exact ⟨hj, hle⟩
        have hpw_S : S.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
        rcases List.append_of_mem hj_S with ⟨l1, l2, hsplit⟩
        cases l2 with
        | nil =>
          have heq : i0 = j := by
            simp only [i0, hsplit]
            exact List.getLast_concat
          omega
        | cons q qs =>
          have hi0_mem : i0 ∈ q :: qs := by
            have h1 : i0 = (q :: qs).getLast (List.cons_ne_nil _ _) := by
              have hne2 : q :: qs ≠ [] := List.cons_ne_nil _ _
              have hsp2 : S = (l1 ++ [j]) ++ (q :: qs) := by simpa [List.append_assoc] using hsplit
              simp only [i0, hsp2]
              exact List.getLast_append_of_ne_nil (by simp) hne2
            rw [h1]; exact List.getLast_mem _
          rw [hsplit] at hpw_S
          have hpw_tail : (j :: (q :: qs)).Pairwise (· < ·) := by
            have := (List.pairwise_append.mp hpw_S).2.1
            simpa using this
          have := (List.pairwise_cons.mp hpw_tail).1 i0 hi0_mem
          omega
      refine ⟨st.blocks[i0].2, fun _ ↦ List.mem_map.mpr ⟨_, List.getElem_mem hi0, rfl⟩, ?_⟩
      intro id hid hne
      rcases List.mem_map.mp hid with ⟨p, hp, rfl⟩
      obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
      have hji0 : j ≠ i0 := fun h0 ↦ hne (by subst h0; rw [← hpj])
      rcases lt_or_gt_of_ne hji0 with hlt | hgt
      · right
        intro y hy
        have hys : y ∈ blockSlice st.elems st.blocks j := by
          rw [← h.blockElems_eq_slice hj, hpj]; exact hy
        have hj1 : j + 1 < st.blocks.length := by omega
        simp only [blockSlice_eq, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1,
          List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hys
        have hle_i0 : st.blocks[j + 1].1 ≤ st.blocks[i0].1 := by
          by_cases heq : j + 1 = i0
          · simp [heq]
          · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (j + 1) i0 hj1 hi0
              (by omega)).le
        exact hys.2.2.trans_le (hle_i0.trans hi0_le)
      · left
        intro y hy
        have hys : y ∈ blockSlice st.elems st.blocks j := by
          rw [← h.blockElems_eq_slice hj, hpj]; exact hy
        simp only [blockSlice_eq, List.getElem?_eq_getElem hj, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq] at hys
        exact (hgt_i0 j hgt hj).trans_le hys.2.1

/-- Total size of cells sharing an `x`-block `idX` is at most `(partX.blockElems idX).length`. -/
theorem DynPartition2D.sum_card_col_le {st : DynPartition2D} (h : st.Valid) (idX : ℕ) :
    ∑ idY ∈ st.partY.activeIds.toFinset, (st.cell idX idY).card ≤
      (st.partX.blockElems idX).length := by
  classical
  obtain ⟨hdist, _, hpy, _, _⟩ := h
  have hdisj : Set.PairwiseDisjoint (st.partY.activeIds.toFinset : Set ℕ)
      (fun idY ↦ st.cell idX idY) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [DynPartition2D.cell, Finset.mem_filter] at hpa hpb
    exact blockElems_disjoint_of_ne hpy.1 (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      hab hpa.2.2 hpb.2.2
  rw [← Finset.card_biUnion hdisj]
  have hsub : st.partY.activeIds.toFinset.biUnion (fun idY ↦ st.cell idX idY) ⊆
      st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨idY, _, hpcell⟩
    simp only [DynPartition2D.cell, Finset.mem_filter] at hpcell ⊢
    exact ⟨hpcell.1, hpcell.2.1⟩
  have h1 : (st.partY.activeIds.toFinset.biUnion (fun idY ↦ st.cell idX idY)).card ≤
      (st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX)).card :=
    Finset.card_le_card hsub
  have hinj : Set.InjOn Prod.fst
      ((st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX) : Finset Point2D) : Set Point2D) := by
    intro a ha b hb hab
    exact hdist.1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have h2 : (st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX)).card =
      ((st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX)).image Prod.fst).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h3 : (st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX)).image Prod.fst ⊆
      (st.partX.blockElems idX).toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  calc _ ≤ (st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX)).card := h1
    _ = ((st.pts.filter (fun p ↦ p.1 ∈ st.partX.blockElems idX)).image Prod.fst).card := h2
    _ ≤ (st.partX.blockElems idX).toFinset.card := Finset.card_le_card h3
    _ ≤ (st.partX.blockElems idX).length := List.toFinset_card_le _

/-- Total size of all cells sharing a `y`-block `idY` is at most `(partY.blockElems idY).length`. -/
theorem DynPartition2D.sum_card_row_le {st : DynPartition2D} (h : st.Valid) (idY : ℕ) :
    ∑ idX ∈ st.partX.activeIds.toFinset, (st.cell idX idY).card ≤
      (st.partY.blockElems idY).length := by
  classical
  obtain ⟨hdist, hpx, _, _, _⟩ := h
  have hdisj : Set.PairwiseDisjoint (st.partX.activeIds.toFinset : Set ℕ)
      (fun idX ↦ st.cell idX idY) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [DynPartition2D.cell, Finset.mem_filter] at hpa hpb
    exact blockElems_disjoint_of_ne hpx.1 (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      hab hpa.2.1 hpb.2.1
  rw [← Finset.card_biUnion hdisj]
  have hsub : st.partX.activeIds.toFinset.biUnion (fun idX ↦ st.cell idX idY) ⊆
      st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨idX, _, hpcell⟩
    simp only [DynPartition2D.cell, Finset.mem_filter] at hpcell ⊢
    exact ⟨hpcell.1, hpcell.2.2⟩
  have h1 : (st.partX.activeIds.toFinset.biUnion (fun idX ↦ st.cell idX idY)).card ≤
      (st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY)).card :=
    Finset.card_le_card hsub
  have hinj : Set.InjOn Prod.snd
      ((st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY) : Finset Point2D) : Set Point2D) := by
    intro a ha b hb hab
    exact hdist.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have h2 : (st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY)).card =
      ((st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY)).image Prod.snd).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h3 : (st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY)).image Prod.snd ⊆
      (st.partY.blockElems idY).toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  calc _ ≤ (st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY)).card := h1
    _ = ((st.pts.filter (fun p ↦ p.2 ∈ st.partY.blockElems idY)).image Prod.snd).card := h2
    _ ≤ (st.partY.blockElems idY).toFinset.card := Finset.card_le_card h3
    _ ≤ (st.partY.blockElems idY).length := List.toFinset_card_le _

/-- Active cells partition `st.pts` completely and disjointly. -/
theorem DynPartition2D.biUnion_activeCells {st : DynPartition2D} (h : st.Valid) :
    st.activeCells.biUnion (fun c ↦ st.cell c.1 c.2) = st.pts := by
  classical
  obtain ⟨_, hpx, hpy, hmemX, hmemY⟩ := h
  ext p
  simp only [Finset.mem_biUnion, DynPartition2D.activeCells, Finset.mem_product,
    List.mem_toFinset, DynPartition2D.cell, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hp, _⟩; exact hp
  · intro hp
    obtain ⟨idX, hidX, hx⟩ := exists_activeId_mem_blockElems hpx.1 ((hmemX p.1).mpr ⟨p, hp, rfl⟩)
    obtain ⟨idY, hidY, hy⟩ := exists_activeId_mem_blockElems hpy.1 ((hmemY p.2).mpr ⟨p, hp, rfl⟩)
    exact ⟨(idX, idY), ⟨hidX, hidY⟩, hp, hx, hy⟩

/-- Exact update specification for `DynPartition2D.insertM`. -/
theorem DynPartition2D.insertM_spec {st : DynPartition2D} (h : st.Valid) {p : Point2D}
    (hx : ∀ q ∈ st.pts, q.1 ≠ p.1) (hy : ∀ q ∈ st.pts, q.2 ≠ p.2) :
    let (st', tx, ty) := (st.insertM p).ret
    st'.Valid ∧
    st'.pts = insert p st.pts ∧
    tx.length ≤ 15 ∧ ty.length ≤ 15 ∧
    (∀ idX idY, idX ∉ tx → idY ∉ ty →
      ((idX, idY) ∈ st'.activeCells ↔ (idX, idY) ∈ st.activeCells) ∧
      st'.cell idX idY = st.cell idX idY) ∧
    (st.insertM p).time ≤ 14800 * (Nat.log 2 (st.pts.card + 2) + 1) := by
  classical
  obtain ⟨hdist, hpx, hpy, hmemX, hmemY⟩ := h
  have hsz := DynPartition2D.sizes_eq_card ⟨hdist, hpx, hpy, hmemX, hmemY⟩
  have hpx_not : p.1 ∉ st.partX.elems := by
    rw [hmemX]; rintro ⟨q, hq, heq⟩; exact hx q hq heq
  have hpy_not : p.2 ∉ st.partY.elems := by
    rw [hmemY]; rintro ⟨q, hq, heq⟩; exact hy q hq heq
  have hix := DynPartition1D.insertM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0) hpx
    hpx_not
  have hiy := DynPartition1D.insertM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0) hpy
    hpy_not
  dsimp only at hix hiy
  set px' := (st.partX.insertM f2D p.1).ret.1
  set tx := (st.partX.insertM f2D p.1).ret.2
  set py' := (st.partY.insertM f2D p.2).ret.1
  set ty := (st.partY.insertM f2D p.2).ret.2
  have hret : (st.insertM p).ret =
      ({ pts := insert p st.pts, partX := px', partY := py' }, tx, ty) := by
    simp [DynPartition2D.insertM, px', tx, py', ty]
  rw [hret]; dsimp only
  have hdist' : HasDistinctCoords ((insert p st.pts : Finset Point2D) : Set Point2D) := by
    constructor
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hx b hb hab.symm).elim
      · exact (hx a ha hab).elim
      · exact hdist.1 ha hb hab
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hy b hb hab.symm).elim
      · exact (hy a ha hab).elim
      · exact hdist.2 ha hb hab
  refine ⟨⟨hdist', hix.1, hiy.1, ?_, ?_⟩, rfl, hix.2.2.2.1, hiy.2.2.2.1, ?_, ?_⟩
  · intro x
    rw [hix.2.2.1 x, hmemX]
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨q, Or.inr hq, rfl⟩
    · rintro ⟨q, rfl | hq, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, hq, rfl⟩
  · intro y
    rw [hiy.2.2.1 y, hmemY]
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨q, Or.inr hq, rfl⟩
    · rintro ⟨q, rfl | hq, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, hq, rfl⟩
  · intro idX idY hnx hny
    have ux := hix.2.2.2.2.1 idX hnx
    have uy := hiy.2.2.2.2.1 idY hny
    constructor
    · simp only [DynPartition2D.activeCells, Finset.mem_product, List.mem_toFinset, ux.1, uy.1]
    · ext q
      simp only [DynPartition2D.cell, Finset.mem_filter, Finset.mem_insert, ux.2, uy.2]
      constructor
      · rintro ⟨rfl | hq, hqx, hqy⟩
        · exfalso
          have hmem_old : q.1 ∈ st.partX.elems := by
            by_cases hact : idX ∈ st.partX.activeIds
            · rcases List.mem_map.mp hact with ⟨b, hb, rfl⟩
              obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
              have hs : q.1 ∈ blockSlice st.partX.elems st.partX.blocks i := by
                rw [← hpx.1.blockElems_eq_slice hi, hbi]; exact hqx
              simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter] at hs
              exact hs.1
            · rw [blockElems_eq_nil_of_notMem hact] at hqx
              exact nomatch hqx
          exact hpx_not hmem_old
        · exact ⟨hq, hqx, hqy⟩
      · rintro ⟨hq, hqx, hqy⟩
        exact ⟨Or.inr hq, hqx, hqy⟩
  · simp only [DynPartition2D.insertM, TimeM.time_bind, TimeM.time_pure, add_zero]
    have t1 := hix.2.2.2.2.2; have t2 := hiy.2.2.2.2.2
    rw [hsz.1] at t1; rw [hsz.2] at t2; omega

/-- Exact update specification for `DynPartition2D.deleteM`. -/
theorem DynPartition2D.deleteM_spec {st : DynPartition2D} (h : st.Valid) {p : Point2D}
    (hp : p ∈ st.pts) :
    let (st', tx, ty) := (st.deleteM p).ret
    st'.Valid ∧
    st'.pts = st.pts.erase p ∧
    tx.length ≤ 15 ∧ ty.length ≤ 15 ∧
    (∀ idX idY, idX ∉ tx → idY ∉ ty →
      ((idX, idY) ∈ st'.activeCells ↔ (idX, idY) ∈ st.activeCells) ∧
      st'.cell idX idY = st.cell idX idY) ∧
    (st.deleteM p).time ≤ 14800 * (Nat.log 2 (st.pts.card + 2) + 1) := by
  classical
  obtain ⟨hdist, hpx, hpy, hmemX, hmemY⟩ := h
  have hsz := DynPartition2D.sizes_eq_card ⟨hdist, hpx, hpy, hmemX, hmemY⟩
  have hpx_mem : p.1 ∈ st.partX.elems := (hmemX p.1).mpr ⟨p, hp, rfl⟩
  have hpy_mem : p.2 ∈ st.partY.elems := (hmemY p.2).mpr ⟨p, hp, rfl⟩
  have hdx := DynPartition1D.deleteM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0) hpx
    hpx_mem
  have hdy := DynPartition1D.deleteM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0) hpy
    hpy_mem
  dsimp only at hdx hdy
  set px' := (st.partX.deleteM f2D p.1).ret.1
  set tx := (st.partX.deleteM f2D p.1).ret.2
  set py' := (st.partY.deleteM f2D p.2).ret.1
  set ty := (st.partY.deleteM f2D p.2).ret.2
  have hret : (st.deleteM p).ret =
      ({ pts := st.pts.erase p, partX := px', partY := py' }, tx, ty) := by
    simp [DynPartition2D.deleteM, px', tx, py', ty]
  rw [hret]; dsimp only
  have hdist' : HasDistinctCoords ((st.pts.erase p : Finset Point2D) : Set Point2D) := by
    constructor
    · intro a ha b hb hab
      exact hdist.1 (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hab
    · intro a ha b hb hab
      exact hdist.2 (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hab
  refine ⟨⟨hdist', hdx.1, hdy.1, ?_, ?_⟩, rfl, hdx.2.2.2.1, hdy.2.2.2.1, ?_, ?_⟩
  · intro x
    rw [hdx.2.2.1 x, hmemX]
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hne⟩
      exact ⟨q, ⟨fun hqp ↦ hne (by rw [hqp]), hq⟩, rfl⟩
    · rintro ⟨q, ⟨hne, hq⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, fun heq ↦ hne (hdist.1 hq hp heq)⟩
  · intro y
    rw [hdy.2.2.1 y, hmemY]
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hne⟩
      exact ⟨q, ⟨fun hqp ↦ hne (by rw [hqp]), hq⟩, rfl⟩
    · rintro ⟨q, ⟨hne, hq⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, fun heq ↦ hne (hdist.2 hq hp heq)⟩
  · intro idX idY hnx hny
    have ux := hdx.2.2.2.2.1 idX hnx
    have uy := hdy.2.2.2.2.1 idY hny
    constructor
    · simp only [DynPartition2D.activeCells, Finset.mem_product, List.mem_toFinset, ux.1, uy.1]
    · ext q
      simp only [DynPartition2D.cell, Finset.mem_filter, Finset.mem_erase, ux.2, uy.2]
      constructor
      · rintro ⟨⟨_, hq⟩, hqx, hqy⟩; exact ⟨hq, hqx, hqy⟩
      · rintro ⟨hq, hqx, hqy⟩
        refine ⟨⟨?_, hq⟩, hqx, hqy⟩
        rintro rfl
        have hnot_new : q.1 ∉ px'.elems := by rw [hdx.2.2.1]; simp
        have hmem_new : q.1 ∈ px'.elems := by
          by_cases hact : idX ∈ px'.activeIds
          · rcases List.mem_map.mp hact with ⟨b, hb, rfl⟩
            obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
            have hs : q.1 ∈ blockSlice px'.elems px'.blocks i := by
              rw [← hdx.1.1.blockElems_eq_slice hi, hbi, ux.2]; exact hqx
            simp only [blockSlice_eq, List.getElem?_eq_getElem hi, List.mem_filter] at hs
            exact hs.1
          · have : q.1 ∈ px'.blockElems idX := ux.2 ▸ hqx
            rw [blockElems_eq_nil_of_notMem hact] at this
            exact nomatch this
        exact hnot_new hmem_new
  · simp only [DynPartition2D.deleteM, TimeM.time_bind, TimeM.time_pure, add_zero]
    have t1 := hdx.2.2.2.2.2; have t2 := hdy.2.2.2.2.2
    rw [hsz.1] at t1; rw [hsz.2] at t2; omega

/-! ### Lemma 9 (`lem:2d`, `main.tex:226-234`) -/

/-- Helper: algebraic identity `(n : ℝ) / f2D n = √(n / log (n + 2))` for `n ≥ 1`. -/
theorem div_f2D_eq_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / f2D (n : ℝ) = Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  unfold f2D
  rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  field_simp [hsq, (Real.sqrt_pos.mpr hlog_pos).ne']
  nlinarith [hsq_mul]

/-- Helper: any cell outside both `replacedOld` and `replacedNew` keeps identical active status
and identical point contents across an update touching `x`-blocks `tx` and `y`-blocks `ty`. -/
private theorem cell_eq_of_notMem_replaced {st st' : DynPartition2D} {tx ty : List ℕ}
    (hunt : ∀ idX idY, idX ∉ tx → idY ∉ ty →
      ((idX, idY) ∈ st'.activeCells ↔ (idX, idY) ∈ st.activeCells) ∧
      st'.cell idX idY = st.cell idX idY)
    {c : ℕ × ℕ}
    (hnotOld : c ∉ (tx.toFinset ×ˢ st.partY.activeIds.toFinset) ∪
      (st.partX.activeIds.toFinset ×ˢ ty.toFinset))
    (hnotNew : c ∉ (tx.toFinset ×ˢ st'.partY.activeIds.toFinset) ∪
      (st'.partX.activeIds.toFinset ×ˢ ty.toFinset)) :
    (c ∈ st'.activeCells ↔ c ∈ st.activeCells) ∧ st'.cell c.1 c.2 = st.cell c.1 c.2 := by
  by_cases h1 : c.1 ∈ tx
  · by_cases h2o : c.2 ∈ st.partY.activeIds
    · exact (hnotOld (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2o⟩))).elim
    · by_cases h2n : c.2 ∈ st'.partY.activeIds
      · exact (hnotNew (Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2n⟩))).elim
      · constructor
        · simp only [DynPartition2D.activeCells, Finset.mem_product, List.mem_toFinset]
          tauto
        · ext q
          simp only [DynPartition2D.cell, Finset.mem_filter,
            blockElems_eq_nil_of_notMem h2n, blockElems_eq_nil_of_notMem h2o, List.not_mem_nil,
            and_false]
  · by_cases h2 : c.2 ∈ ty
    · by_cases h1o : c.1 ∈ st.partX.activeIds
      · exact (hnotOld (Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr h1o, List.mem_toFinset.mpr h2⟩))).elim
      · by_cases h1n : c.1 ∈ st'.partX.activeIds
        · exact (hnotNew (Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨List.mem_toFinset.mpr h1n, List.mem_toFinset.mpr h2⟩))).elim
        · constructor
          · simp only [DynPartition2D.activeCells, Finset.mem_product, List.mem_toFinset]
            tauto
          · ext q
            simp only [DynPartition2D.cell, Finset.mem_filter,
              blockElems_eq_nil_of_notMem h1n, blockElems_eq_nil_of_notMem h1o, List.not_mem_nil,
              false_and, and_false]
    · exact hunt c.1 c.2 h1 h2

/-- **Lemma 9 (`lem:2d`, `main.tex:226-234`)**:
The two-dimensional grid partition `DynPartition2D` built from two Lemma 8 one-dimensional
partitions with parameter `f2D n = √(n log (n + 2))` satisfies all three properties:
1. There are `O(n / log (n + 2))` active cells.
2. Any update `op` (insert with distinct coords or delete) causes at most `O(√(n / log (n + 2)))`
   active cells, with total size `O(√(n log (n + 2)))`, to be non-rigid (all remaining active
   cells satisfy `IsRigidStep (st.cell c.1 c.2) op`).
3. Any update (`insertM` or `deleteM`) replaces at most `O(√(n / log (n + 2)))` cells of total
   size `O(√(n log (n + 2)))` in both the old and new partitions (all remaining cells are
   identical in `st` and `st'`). -/
theorem lem_2d :
    ∃ C_cells C_cnt C_sz : ℝ, 0 < C_cells ∧ 0 < C_cnt ∧ 0 < C_sz ∧
    ∀ st : DynPartition2D, st.Valid → 1 ≤ st.pts.card →
      let n : ℝ := st.pts.card
      -- Bullet 1: `O(n / log n)` active cells
      (st.activeCells.card : ℝ) ≤ C_cells * (n / Real.log (n + 2) + 1) ∧
      -- Bullet 2: `O(√(n / log n))` non-rigid cells of total size `O(√(n log n))`
      (∀ op : UpdateOp,
        ∃ nonRigid : Finset (ℕ × ℕ), nonRigid ⊆ st.activeCells ∧
          (∀ c ∈ st.activeCells, c ∉ nonRigid → IsRigidStep (st.cell c.1 c.2) op) ∧
          (nonRigid.card : ℝ) ≤ C_cnt * (Real.sqrt (n / Real.log (n + 2)) + 1) ∧
          ((∑ c ∈ nonRigid, (st.cell c.1 c.2).card : ℕ) : ℝ) ≤
            C_sz * Real.sqrt (n * Real.log (n + 2))) ∧
      -- Bullet 3 (insert): `O(√(n / log n))` replaced cells of total size `O(√(n log n))`
      (∀ p : Point2D, (∀ q ∈ st.pts, q.1 ≠ p.1) → (∀ q ∈ st.pts, q.2 ≠ p.2) →
        let (st', tx, ty) := (st.insertM p).ret
        let n' : ℝ := st'.pts.card
        let replacedOld : Finset (ℕ × ℕ) :=
          (tx.toFinset ×ˢ st.partY.activeIds.toFinset) ∪
          (st.partX.activeIds.toFinset ×ˢ ty.toFinset)
        let replacedNew : Finset (ℕ × ℕ) :=
          (tx.toFinset ×ˢ st'.partY.activeIds.toFinset) ∪
          (st'.partX.activeIds.toFinset ×ˢ ty.toFinset)
        st'.Valid ∧
        (∀ c, c ∉ replacedOld → c ∉ replacedNew →
          (c ∈ st'.activeCells ↔ c ∈ st.activeCells) ∧ st'.cell c.1 c.2 = st.cell c.1 c.2) ∧
        (replacedOld.card : ℝ) ≤ C_cnt * (Real.sqrt (n / Real.log (n + 2)) + 1) ∧
        ((∑ c ∈ replacedOld, (st.cell c.1 c.2).card : ℕ) : ℝ) ≤
          C_sz * Real.sqrt (n * Real.log (n + 2)) ∧
        (replacedNew.card : ℝ) ≤ C_cnt * (Real.sqrt (n' / Real.log (n' + 2)) + 1) ∧
        ((∑ c ∈ replacedNew, (st'.cell c.1 c.2).card : ℕ) : ℝ) ≤
          C_sz * Real.sqrt (n' * Real.log (n' + 2))) ∧
      -- Bullet 3 (delete): `O(√(n / log n))` replaced cells of total size `O(√(n log n))`
      (∀ p : Point2D, p ∈ st.pts →
        let (st', tx, ty) := (st.deleteM p).ret
        let replacedOld : Finset (ℕ × ℕ) :=
          (tx.toFinset ×ˢ st.partY.activeIds.toFinset) ∪
          (st.partX.activeIds.toFinset ×ˢ ty.toFinset)
        let replacedNew : Finset (ℕ × ℕ) :=
          (tx.toFinset ×ˢ st'.partY.activeIds.toFinset) ∪
          (st'.partX.activeIds.toFinset ×ˢ ty.toFinset)
        st'.Valid ∧
        (∀ c, c ∉ replacedOld → c ∉ replacedNew →
          (c ∈ st'.activeCells ↔ c ∈ st.activeCells) ∧ st'.cell c.1 c.2 = st.cell c.1 c.2) ∧
        (replacedOld.card : ℝ) ≤ C_cnt * (Real.sqrt (n / Real.log (n + 2)) + 1) ∧
        ((∑ c ∈ replacedOld, (st.cell c.1 c.2).card : ℕ) : ℝ) ≤
          C_sz * Real.sqrt (n * Real.log (n + 2)) ∧
        (replacedNew.card : ℝ) ≤ C_cnt * (Real.sqrt (n / Real.log (n + 2)) + 1) ∧
        ((∑ c ∈ replacedNew, (st'.cell c.1 c.2).card : ℕ) : ℝ) ≤
          C_sz * Real.sqrt (n * Real.log (n + 2))) := by
  classical
  obtain ⟨C1, C2, hC1, hC2, _, hlem1d⟩ := lem_1d (α := ℝ) f2D_concave f2D_zero.ge
    (fun _ hx ↦ f2D_pos hx)
  refine ⟨2 * (C1 + 1) ^ 2, 30 * (C1 + 1), 30 * C2,
    by positivity, by positivity, by positivity, ?_⟩
  intro st h hn1
  have hsz := DynPartition2D.sizes_eq_card h
  obtain ⟨hdist, hpx, hpy, hmemX, hmemY⟩ := h
  have hx1d := (hlem1d st.partX hpx).2.1 (by omega)
  have hy1d := (hlem1d st.partY hpy).2.1 (by omega)
  rw [hsz.1, mul_div_assoc, div_f2D_eq_sqrt hn1] at hx1d
  rw [hsz.2, mul_div_assoc, div_f2D_eq_sqrt hn1] at hy1d
  have hcardX : st.partX.activeIds.toFinset.card ≤ st.partX.blocks.length := by
    have := List.toFinset_card_le st.partX.activeIds
    simpa [DynPartition1D.activeIds_eq] using this
  have hcardY : st.partY.activeIds.toFinset.card ≤ st.partY.blocks.length := by
    have := List.toFinset_card_le st.partY.activeIds
    simpa [DynPartition1D.activeIds_eq] using this
  have hcardX_r : (st.partX.activeIds.toFinset.card : ℝ) ≤
      C1 * Real.sqrt ((st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2)) + 1 :=
    le_trans (by exact_mod_cast hcardX) hx1d.1
  have hcardY_r : (st.partY.activeIds.toFinset.card : ℝ) ≤
      C1 * Real.sqrt ((st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2)) + 1 :=
    le_trans (by exact_mod_cast hcardY) hy1d.1
  set sR := Real.sqrt ((st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2))
  have hsR_nn : 0 ≤ sR := Real.sqrt_nonneg _
  have hsR_sq : sR ^ 2 = (st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2) :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      have : (1 : ℝ) ≤ (st.pts.card : ℝ) := Nat.one_le_cast.mpr hn1; linarith)))
  -- Helper: bound (tx ×ˢ activeY ∪ activeX ×ˢ ty) count and total cell size on any valid state.
  have hbound_union : ∀ (s2 : DynPartition2D) (hs2 : s2.Valid) (tx ty : List ℕ),
      tx.length ≤ 15 → ty.length ≤ 15 → 1 ≤ s2.pts.card →
      let rep := (tx.toFinset ×ˢ s2.partY.activeIds.toFinset) ∪
        (s2.partX.activeIds.toFinset ×ˢ ty.toFinset)
      (rep.card : ℝ) ≤ 30 * (C1 + 1) *
        (Real.sqrt ((s2.pts.card : ℝ) / Real.log ((s2.pts.card : ℝ) + 2)) + 1) ∧
      ((∑ c ∈ rep, (s2.cell c.1 c.2).card : ℕ) : ℝ) ≤
        30 * C2 * Real.sqrt ((s2.pts.card : ℝ) * Real.log ((s2.pts.card : ℝ) + 2)) := by
    intro s2 hs2 tx ty htx hty hs2_pos
    have hsz2 := DynPartition2D.sizes_eq_card hs2
    have hx2 := (hlem1d s2.partX hs2.2.1).2.1 (by omega)
    have hy2 := (hlem1d s2.partY hs2.2.2.1).2.1 (by omega)
    rw [hsz2.1, mul_div_assoc, div_f2D_eq_sqrt hs2_pos] at hx2
    rw [hsz2.2, mul_div_assoc, div_f2D_eq_sqrt hs2_pos] at hy2
    set r2 := Real.sqrt ((s2.pts.card : ℝ) / Real.log ((s2.pts.card : ℝ) + 2))
    have hr2_nn : 0 ≤ r2 := Real.sqrt_nonneg _
    have hcx2 : (s2.partX.activeIds.toFinset.card : ℝ) ≤ C1 * r2 + 1 :=
      le_trans (by exact_mod_cast (by
        have := List.toFinset_card_le s2.partX.activeIds
        simpa [DynPartition1D.activeIds_eq] using this)) hx2.1
    have hcy2 : (s2.partY.activeIds.toFinset.card : ℝ) ≤ C1 * r2 + 1 :=
      le_trans (by exact_mod_cast (by
        have := List.toFinset_card_le s2.partY.activeIds
        simpa [DynPartition1D.activeIds_eq] using this)) hy2.1
    have htx_c : tx.toFinset.card ≤ 15 := (List.toFinset_card_le tx).trans htx
    have hty_c : ty.toFinset.card ≤ 15 := (List.toFinset_card_le ty).trans hty
    constructor
    · have hcu : ((tx.toFinset ×ˢ s2.partY.activeIds.toFinset) ∪
          (s2.partX.activeIds.toFinset ×ˢ ty.toFinset)).card ≤
          tx.toFinset.card * s2.partY.activeIds.toFinset.card +
          s2.partX.activeIds.toFinset.card * ty.toFinset.card := by
        calc _ ≤ (tx.toFinset ×ˢ s2.partY.activeIds.toFinset).card +
              (s2.partX.activeIds.toFinset ×ˢ ty.toFinset).card := Finset.card_union_le _ _
          _ = _ := by rw [Finset.card_product, Finset.card_product]
      have hcu_r : (((tx.toFinset ×ˢ s2.partY.activeIds.toFinset) ∪
          (s2.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤
          15 * (s2.partY.activeIds.toFinset.card : ℝ) +
          15 * (s2.partX.activeIds.toFinset.card : ℝ) := by
        have h1 : (tx.toFinset.card : ℝ) ≤ 15 := by exact_mod_cast htx_c
        have h2 : (ty.toFinset.card : ℝ) ≤ 15 := by exact_mod_cast hty_c
        have h3 : (0 : ℝ) ≤ (s2.partX.activeIds.toFinset.card : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (s2.partY.activeIds.toFinset.card : ℝ) := Nat.cast_nonneg _
        have hcu' : (((tx.toFinset ×ˢ s2.partY.activeIds.toFinset) ∪
            (s2.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤
            (tx.toFinset.card : ℝ) * (s2.partY.activeIds.toFinset.card : ℝ) +
            (s2.partX.activeIds.toFinset.card : ℝ) * (ty.toFinset.card : ℝ) := by
          exact_mod_cast hcu
        nlinarith
      nlinarith
    · have hsum_u : ∑ c ∈ (tx.toFinset ×ˢ s2.partY.activeIds.toFinset) ∪
          (s2.partX.activeIds.toFinset ×ˢ ty.toFinset), (s2.cell c.1 c.2).card ≤
          (∑ idX ∈ tx.toFinset, ∑ idY ∈ s2.partY.activeIds.toFinset, (s2.cell idX idY).card) +
          (∑ idY ∈ ty.toFinset, ∑ idX ∈ s2.partX.activeIds.toFinset, (s2.cell idX idY).card) := by
        calc _ ≤ (∑ c ∈ tx.toFinset ×ˢ s2.partY.activeIds.toFinset, (s2.cell c.1 c.2).card) +
              (∑ c ∈ s2.partX.activeIds.toFinset ×ˢ ty.toFinset, (s2.cell c.1 c.2).card) := by
              rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
          _ = _ := by
            rw [Finset.sum_product, Finset.sum_product_right]
      have hcol_le : ∀ idX, ((s2.partX.blockElems idX).length : ℝ) ≤
          C2 * f2D (s2.pts.card : ℝ) := by
        intro idX
        by_cases hact : idX ∈ s2.partX.activeIds
        · exact hx2.2 idX hact
        · rw [blockElems_eq_nil_of_notMem hact]
          simp only [List.length_nil, Nat.cast_zero]
          exact mul_nonneg hC2.le (f2D_pos (Nat.cast_pos.mpr hs2_pos)).le
      have hrow_le : ∀ idY, ((s2.partY.blockElems idY).length : ℝ) ≤
          C2 * f2D (s2.pts.card : ℝ) := by
        intro idY
        by_cases hact : idY ∈ s2.partY.activeIds
        · exact hy2.2 idY hact
        · rw [blockElems_eq_nil_of_notMem hact]
          simp only [List.length_nil, Nat.cast_zero]
          exact mul_nonneg hC2.le (f2D_pos (Nat.cast_pos.mpr hs2_pos)).le
      have hsum1 : ((∑ idX ∈ tx.toFinset, ∑ idY ∈ s2.partY.activeIds.toFinset,
          (s2.cell idX idY).card : ℕ) : ℝ) ≤ 15 * (C2 * f2D (s2.pts.card : ℝ)) := by
        calc _ ≤ ((∑ idX ∈ tx.toFinset, (s2.partX.blockElems idX).length : ℕ) : ℝ) := by
              exact_mod_cast Finset.sum_le_sum fun idX _ ↦ DynPartition2D.sum_card_col_le hs2 idX
          _ = ∑ idX ∈ tx.toFinset, ((s2.partX.blockElems idX).length : ℝ) := by push_cast; rfl
          _ ≤ ∑ _idX ∈ tx.toFinset, (C2 * f2D (s2.pts.card : ℝ)) :=
              Finset.sum_le_sum fun idX _ ↦ hcol_le idX
          _ = (tx.toFinset.card : ℝ) * (C2 * f2D (s2.pts.card : ℝ)) := by simp
          _ ≤ 15 * (C2 * f2D (s2.pts.card : ℝ)) := by
              have h1 : (tx.toFinset.card : ℝ) ≤ 15 := by exact_mod_cast htx_c
              have h2 : 0 ≤ C2 * f2D (s2.pts.card : ℝ) :=
                mul_nonneg hC2.le (f2D_pos (by exact_mod_cast hs2_pos)).le
              nlinarith
      have hsum2 : ((∑ idY ∈ ty.toFinset, ∑ idX ∈ s2.partX.activeIds.toFinset,
          (s2.cell idX idY).card : ℕ) : ℝ) ≤ 15 * (C2 * f2D (s2.pts.card : ℝ)) := by
        calc _ ≤ ((∑ idY ∈ ty.toFinset, (s2.partY.blockElems idY).length : ℕ) : ℝ) := by
              exact_mod_cast Finset.sum_le_sum fun idY _ ↦ DynPartition2D.sum_card_row_le hs2 idY
          _ = ∑ idY ∈ ty.toFinset, ((s2.partY.blockElems idY).length : ℝ) := by push_cast; rfl
          _ ≤ ∑ _idY ∈ ty.toFinset, (C2 * f2D (s2.pts.card : ℝ)) :=
              Finset.sum_le_sum fun idY _ ↦ hrow_le idY
          _ = (ty.toFinset.card : ℝ) * (C2 * f2D (s2.pts.card : ℝ)) := by simp
          _ ≤ 15 * (C2 * f2D (s2.pts.card : ℝ)) := by
              have h1 : (ty.toFinset.card : ℝ) ≤ 15 := by exact_mod_cast hty_c
              have h2 : 0 ≤ C2 * f2D (s2.pts.card : ℝ) :=
                mul_nonneg hC2.le (f2D_pos (by exact_mod_cast hs2_pos)).le
              nlinarith
      have hsum_u_r : ((∑ c ∈ (tx.toFinset ×ˢ s2.partY.activeIds.toFinset) ∪
          (s2.partX.activeIds.toFinset ×ˢ ty.toFinset), (s2.cell c.1 c.2).card : ℕ) : ℝ) ≤
          ((∑ idX ∈ tx.toFinset, ∑ idY ∈ s2.partY.activeIds.toFinset,
            (s2.cell idX idY).card : ℕ) : ℝ) +
          ((∑ idY ∈ ty.toFinset, ∑ idX ∈ s2.partX.activeIds.toFinset,
            (s2.cell idX idY).card : ℕ) : ℝ) := by exact_mod_cast hsum_u
      unfold f2D at hsum1 hsum2
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bullet 1: activeCells.card ≤ 2 * (C1 + 1)^2 * (n / log (n + 2) + 1)
    have hprod : (st.activeCells.card : ℝ) =
        (st.partX.activeIds.toFinset.card : ℝ) * (st.partY.activeIds.toFinset.card : ℝ) := by
      simp only [DynPartition2D.activeCells, Finset.card_product, Nat.cast_mul]
    rw [hprod]
    have h1 : (st.partX.activeIds.toFinset.card : ℝ) * (st.partY.activeIds.toFinset.card : ℝ) ≤
        (C1 * sR + 1) * (C1 * sR + 1) :=
      mul_le_mul hcardX_r hcardY_r (Nat.cast_nonneg _) (by positivity)
    have h2 : (C1 * sR + 1) ^ 2 ≤ 2 * (C1 ^ 2 * sR ^ 2 + 1) := by
      nlinarith [sq_nonneg (C1 * sR - 1)]
    have h3 : C1 ^ 2 ≤ (C1 + 1) ^ 2 := by nlinarith
    have h4 : 1 ≤ (C1 + 1) ^ 2 := by nlinarith
    have h5 : 0 ≤ sR ^ 2 := sq_nonneg sR
    rw [← hsR_sq]
    nlinarith
  · -- Bullet 2: non-rigid cells for any UpdateOp
    intro op
    obtain ⟨idX0, hidX0, hsepX⟩ := exists_unique_block_interval hpx.1 op.point.1
    obtain ⟨idY0, hidY0, hsepY⟩ := exists_unique_block_interval hpy.1 op.point.2
    have hneX : st.partX.blocks ≠ [] := by
      intro hnil
      have hhd := hpx.1.head_eq
      rw [hnil] at hhd
      have hpos_sz : 0 < st.partX.elems.length := by
        simp only [DynPartition1D.elems_eq, BTree.keys, List.length_map, BTree.length_toList]
        change 0 < st.partX.size; omega
      cases hke : st.partX.elems with
      | nil => rw [hke] at hpos_sz; simp at hpos_sz
      | cons _ _ => rw [hke] at hhd; simp at hhd
    have hneY : st.partY.blocks ≠ [] := by
      intro hnil
      have hhd := hpy.1.head_eq
      rw [hnil] at hhd
      have hpos_sz : 0 < st.partY.elems.length := by
        simp only [DynPartition1D.elems_eq, BTree.keys, List.length_map, BTree.length_toList]
        change 0 < st.partY.size; omega
      cases hke : st.partY.elems with
      | nil => rw [hke] at hpos_sz; simp at hpos_sz
      | cons _ _ => rw [hke] at hhd; simp at hhd
    set nonRigid := ({idX0} ×ˢ st.partY.activeIds.toFinset) ∪
      (st.partX.activeIds.toFinset ×ˢ {idY0})
    have hsub : nonRigid ⊆ st.activeCells := by
      intro c hc
      simp only [nonRigid, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
        DynPartition2D.activeCells, List.mem_toFinset] at hc ⊢
      rcases hc with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
      · exact ⟨hidX0 hneX, hy⟩
      · exact ⟨hx, hidY0 hneY⟩
    have hrig : ∀ c ∈ st.activeCells, c ∉ nonRigid → IsRigidStep (st.cell c.1 c.2) op := by
      intro c hc hnot
      simp only [DynPartition2D.activeCells, Finset.mem_product, List.mem_toFinset] at hc
      have hne1 : c.1 ≠ idX0 := fun h0 ↦ hnot (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr h0, List.mem_toFinset.mpr hc.2⟩))
      have hne2 : c.2 ≠ idY0 := fun h0 ↦ hnot (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr hc.1, Finset.mem_singleton.mpr h0⟩))
      have hx_sep := hsepX c.1 hc.1 hne1
      have hy_sep := hsepY c.2 hc.2 hne2
      refine ⟨?_, ?_, ?_⟩
      · intro hmem
        simp only [DynPartition2D.cell, Finset.mem_filter] at hmem
        rcases hx_sep with hlt | hgt
        · exact lt_irrefl _ (hlt _ hmem.2.1)
        · exact lt_irrefl _ (hgt _ hmem.2.1)
      · rcases hx_sep with hlt | hgt
        · exact Or.inl fun q hq ↦ by
            simp only [DynPartition2D.cell, Finset.mem_filter] at hq; exact hlt q.1 hq.2.1
        · exact Or.inr fun q hq ↦ by
            simp only [DynPartition2D.cell, Finset.mem_filter] at hq; exact hgt q.1 hq.2.1
      · rcases hy_sep with hlt | hgt
        · exact Or.inl fun q hq ↦ by
            simp only [DynPartition2D.cell, Finset.mem_filter] at hq; exact hlt q.2 hq.2.2
        · exact Or.inr fun q hq ↦ by
            simp only [DynPartition2D.cell, Finset.mem_filter] at hq; exact hgt q.2 hq.2.2
    have hb := hbound_union st ⟨hdist, hpx, hpy, hmemX, hmemY⟩ [idX0] [idY0] (by simp) (by simp) hn1
    refine ⟨nonRigid, hsub, hrig, ?_, ?_⟩
    · simpa [nonRigid] using hb.1
    · simpa [nonRigid] using hb.2
  · -- Bullet 3 (insert)
    intro p hxp hyp
    have hins := DynPartition2D.insertM_spec ⟨hdist, hpx, hpy, hmemX, hmemY⟩ hxp hyp
    dsimp only at hins
    set st' := (st.insertM p).ret.1
    set tx := (st.insertM p).ret.2.1
    set ty := (st.insertM p).ret.2.2
    have hpos' : 1 ≤ st'.pts.card := by
      rw [hins.2.1]; exact Finset.card_pos.mpr ⟨p, Finset.mem_insert_self p _⟩
    have hb_old := hbound_union st ⟨hdist, hpx, hpy, hmemX, hmemY⟩ tx ty
      hins.2.2.1 hins.2.2.2.1 hn1
    have hb_new := hbound_union st' hins.1 tx ty hins.2.2.1 hins.2.2.2.1 hpos'
    refine ⟨hins.1, fun c hno hnn ↦ cell_eq_of_notMem_replaced hins.2.2.2.2.1 hno hnn,
      hb_old.1, hb_old.2, hb_new.1, hb_new.2⟩
  · -- Bullet 3 (delete)
    intro p hp
    have hdel := DynPartition2D.deleteM_spec ⟨hdist, hpx, hpy, hmemX, hmemY⟩ hp
    dsimp only at hdel
    set st' := (st.deleteM p).ret.1
    set tx := (st.deleteM p).ret.2.1
    set ty := (st.deleteM p).ret.2.2
    have hb_old := hbound_union st ⟨hdist, hpx, hpy, hmemX, hmemY⟩ tx ty
      hdel.2.2.1 hdel.2.2.2.1 hn1
    refine ⟨hdel.1, fun c hno hnn ↦ cell_eq_of_notMem_replaced hdel.2.2.2.2.1 hno hnn,
      hb_old.1, hb_old.2, ?_, ?_⟩
    · by_cases hpos' : 1 ≤ st'.pts.card
      · have hb_new := hbound_union st' hdel.1 tx ty hdel.2.2.1 hdel.2.2.2.1 hpos'
        have hle_card : (st'.pts.card : ℝ) ≤ (st.pts.card : ℝ) := by
          rw [hdel.2.1]; exact_mod_cast Finset.card_erase_le
        -- Note: x ↦ x / log (x + 2) is increasing for x ≥ 1!
        have hmono_div : (st'.pts.card : ℝ) / Real.log ((st'.pts.card : ℝ) + 2) ≤
            (st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2) := by
          have h1 := concave_pos_div_antitone f2D_concave f2D_zero.ge
            (Nat.cast_pos.mpr hpos' : (0 : ℝ) < st'.pts.card) hle_card
          have hsq1 := div_f2D_eq_sqrt hpos'
          have hsq2 := div_f2D_eq_sqrt hn1
          have hdiv_le : (st'.pts.card : ℝ) / f2D (st'.pts.card : ℝ) ≤
              (st.pts.card : ℝ) / f2D (st.pts.card : ℝ) := by
            rw [div_le_div_iff₀ (f2D_pos (Nat.cast_pos.mpr hpos')) (f2D_pos (Nat.cast_pos.mpr hn1))]
            exact h1
          rw [hsq1, hsq2] at hdiv_le
          have hnn1 : 0 ≤ (st'.pts.card : ℝ) / Real.log ((st'.pts.card : ℝ) + 2) :=
            div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (st'.pts.card : ℝ) := Nat.one_le_cast.mpr hpos'; linarith))
          have hnn2 : 0 ≤ (st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2) :=
            div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (st.pts.card : ℝ) := Nat.one_le_cast.mpr hn1; linarith))
          exact (Real.sqrt_le_sqrt_iff hnn2).mp hdiv_le
        have hsqrt_le : Real.sqrt ((st'.pts.card : ℝ) / Real.log ((st'.pts.card : ℝ) + 2)) ≤
            Real.sqrt ((st.pts.card : ℝ) / Real.log ((st.pts.card : ℝ) + 2)) :=
          Real.sqrt_le_sqrt hmono_div
        have := hb_new.1; nlinarith
      · have h0 : st'.pts = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsz' := DynPartition2D.sizes_eq_card hdel.1
        have hbx : st'.partX.activeIds = [] := by
          apply List.eq_nil_of_length_eq_zero
          have := hdel.1.2.1.1.blockCount_le_size
          rw [← BTree.length_toList] at this
          simp only [DynPartition1D.activeIds_eq, List.length_map, DynPartition1D.blocks_eq]
          have hc0 : st'.pts.card = 0 := by rw [h0]; simp
          simp only [DynPartition1D.size_eq] at hsz' this; omega
        have hby : st'.partY.activeIds = [] := by
          apply List.eq_nil_of_length_eq_zero
          have := hdel.1.2.2.1.1.blockCount_le_size
          rw [← BTree.length_toList] at this
          simp only [DynPartition1D.activeIds_eq, List.length_map, DynPartition1D.blocks_eq]
          have hc0 : st'.pts.card = 0 := by rw [h0]; simp
          simp only [DynPartition1D.size_eq] at hsz' this; omega
        rw [hbx, hby]
        simp only [List.toFinset_nil, Finset.product_empty, Finset.empty_product,
          Finset.union_idempotent, Finset.card_empty, Nat.cast_zero]
        positivity
    · by_cases hpos' : 1 ≤ st'.pts.card
      · have hb_new := hbound_union st' hdel.1 tx ty hdel.2.2.1 hdel.2.2.2.1 hpos'
        have hle_card : (st'.pts.card : ℝ) ≤ (st.pts.card : ℝ) := by
          rw [hdel.2.1]; exact_mod_cast Finset.card_erase_le
        have hlog_le : Real.log ((st'.pts.card : ℝ) + 2) ≤ Real.log ((st.pts.card : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hmul_le : (st'.pts.card : ℝ) * Real.log ((st'.pts.card : ℝ) + 2) ≤
            (st.pts.card : ℝ) * Real.log ((st.pts.card : ℝ) + 2) :=
          mul_le_mul hle_card hlog_le (Real.log_nonneg (by
            have : (1 : ℝ) ≤ (st'.pts.card : ℝ) := Nat.one_le_cast.mpr hpos'; linarith))
            (Nat.cast_nonneg _)
        have hsqrt_le := Real.sqrt_le_sqrt hmul_le
        have := hb_new.2; nlinarith
      · have h0 : st'.pts = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsz' := DynPartition2D.sizes_eq_card hdel.1
        have hbx : st'.partX.activeIds = [] := by
          apply List.eq_nil_of_length_eq_zero
          have := hdel.1.2.1.1.blockCount_le_size
          rw [← BTree.length_toList] at this
          simp only [DynPartition1D.activeIds_eq, List.length_map, DynPartition1D.blocks_eq]
          have hc0 : st'.pts.card = 0 := by rw [h0]; simp
          simp only [DynPartition1D.size_eq] at hsz' this; omega
        have hby : st'.partY.activeIds = [] := by
          apply List.eq_nil_of_length_eq_zero
          have := hdel.1.2.2.1.1.blockCount_le_size
          rw [← BTree.length_toList] at this
          simp only [DynPartition1D.activeIds_eq, List.length_map, DynPartition1D.blocks_eq]
          have hc0 : st'.pts.card = 0 := by rw [h0]; simp
          simp only [DynPartition1D.size_eq] at hsz' this; omega
        rw [hbx, hby]
        simp only [List.toFinset_nil, Finset.product_empty, Finset.empty_product,
          Finset.union_idempotent, Finset.sum_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

end Papers.arxiv_2007_08123
