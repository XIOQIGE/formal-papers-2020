module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinCrimson
public import Papers.arxiv_2007_08123.LinearMinMerge
public import Papers.arxiv_2007_08123.LowerHullTree
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Lifted Lower Hull & Minimum Product of Ranks (Lemma 3)

Implements the deterministic `O(m)` lower-hull construction of Aggarwal–Guibas–Saxe–Shor (1989)
(`buildLowerHullM`) via Blue/Red splitting, Crimson selection + single-DFS simultaneous cavity
insertion (`selectAndInsertCrimsonM`), and interleaved corridor merging (`mergeConvexHullsM`),
paired with `grahamLowerHullM` and the `O(k)`-build / `O(log k)`-query `MinQueryTree` to prove
Lemma 3 (`lem_linmin`, `main.tex:107-110`).

## Main definitions
* `buildLowerHullM`: deterministic `O(n)` lower-hull triangulation on any lower-left convex chain.
* `MinRigidStruct`, `buildMinRigidM`, `queryMinRigidM`: `O(m)`-build, `O(log m)`-query rigid
  subset data structure for minimizing shifted products of ranks.

## Main results
* `buildLowerHullM_spec`: `≤ 2000000 * H.size` ticks, `Valid H.size 0 (H.size - 1)`,
  `LocallyConvex H`.
* `buildMinRigidM_spec`: `O(m)` build time and `O(log m)` worst-case query time on any `x`-sorted
  point list.
* `lem_linmin`: Lemma 3 (`main.tex:107-110`) — deterministic `O(m)` preprocessing and `O(log m)`
  per-update minimum product of ranks throughout any rigid update sequence.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Recursive deterministic `O(n)` AGSS lower-hull triangulation -/

private noncomputable def buildLowerHullAuxM : ℕ → Array Point2D → TimeM ℕ ArcTri
  | 0, _ => pure (.edge 0 1)
  | fuel + 1, H => do
      if H.size < 40 then
        buildBaseHullM H
      else
        let sp ← splitBlueRedM H
        let T_B ← buildLowerHullAuxM fuel sp.H_B
        let cs ← selectAndInsertCrimsonM H sp T_B
        if cs.H_G.size = 0 then
          pure cs.T_P1
        else if cs.H_G.size = 1 then
          let g := cs.origG[0]!
          insertGapArcTriM cs.H_P1 cs.H_G[0]! (g - 1) cs.T_P1
        else
          let T_G ← buildLowerHullAuxM fuel cs.H_G
          mergeConvexHullsM H cs.origP1 cs.origG cs.T_P1 T_G

/-- Deterministic `O(n)` perturbed lower-hull triangulation (`ArcTri`) of any lower-left convex
chain `H` with `2 ≤ H.size`. -/
noncomputable def buildLowerHullM (H : Array Point2D) : TimeM ℕ ArcTri :=
  buildLowerHullAuxM H.size H

private theorem strictMono_ge_idx {a : Array ℕ}
    (hmono : ∀ i j (hi : i < a.size) (hj : j < a.size), i < j → a[i] < a[j]) :
    ∀ i (hi : i < a.size), i ≤ a[i] := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hmono i (i + 1) (by omega) hi (by omega)
    omega

private theorem strictMono_le_top {a : Array ℕ} {n : ℕ}
    (hbnd : ∀ i (hi : i < a.size), a[i] < n)
    (hmono : ∀ i j (hi : i < a.size) (hj : j < a.size), i < j → a[i] < a[j]) :
    ∀ d i (hi : i < a.size), a.size - 1 - i = d → a[i] + d < n := by
  intro d
  induction d with
  | zero => intro i hi _; have := hbnd i hi; omega
  | succ d ih =>
    intro i hi hd
    have h1 := ih (i + 1) (by omega) (by omega)
    have h2 := hmono i (i + 1) hi (by omega) (by omega)
    omega

private theorem eq_array_of_full_strictMono {H H_P1 : Array Point2D} {origP1 : Array ℕ}
    (hsz : H_P1.size = origP1.size) (hfull : origP1.size = H.size)
    (hbnd : ∀ i (hi : i < origP1.size), origP1[i] < H.size ∧ H_P1[i]! = H[origP1[i]]!)
    (hmono : ∀ a b (ha : a < origP1.size) (hb : b < origP1.size), a < b → origP1[a] < origP1[b]) :
    H_P1 = H := by
  apply Array.ext (by omega)
  intro i hi1 hi2
  have hi : i < origP1.size := by omega
  have hge := strictMono_ge_idx hmono i hi
  have hle := strictMono_le_top (fun j hj ↦ (hbnd j hj).1) hmono (origP1.size - 1 - i) i hi rfl
  have heq_i : origP1[i] = i := by omega
  have h1 := (hbnd i hi).2
  rw [heq_i, getElem!_pos H_P1 i hi1, getElem!_pos H i hi2] at h1
  exact h1

private theorem insertPointArr_eq_of_single_gap {H H_P1 H_G : Array Point2D}
    {origP1 origG : Array ℕ}
    (hszP : H_P1.size = origP1.size)
    (hG1 : origG.size = 1) (hsum : origP1.size + origG.size = H.size)
    (hbndP : ∀ i (hi : i < origP1.size), origP1[i] < H.size ∧ H_P1[i]! = H[origP1[i]]!)
    (hmonoP : ∀ a b (ha : a < origP1.size) (hb : b < origP1.size), a < b → origP1[a] < origP1[b])
    (hbndG : ∀ i (hi : i < origG.size), origG[i] < H.size ∧ H_G[i]! = H[origG[i]]!)
    (hg_pos : 0 < origG[0]!) (hg_lt : origG[0]! + 1 < H.size)
    (hcov : ∀ x < H.size,
      (∃ a < origP1.size, origP1[a]! = x) ↔ ¬(∃ b < origG.size, origG[b]! = x)) :
    insertPointArr H_P1 (origG[0]! - 1) H_G[0]! = H := by
  set g := origG[0]!
  have h0G : 0 < origG.size := by omega
  have hg_val : origG[0] = g := (getElem!_pos origG 0 h0G).symm
  have hne_g : ∀ i (hi : i < origP1.size), origP1[i] ≠ g := by
    intro i hi heq
    have hlt_g : g < H.size := by rw [← hg_val]; exact (hbndG 0 h0G).1
    exact (hcov g hlt_g).mp ⟨i, hi, by rw [getElem!_pos origP1 i hi]; exact heq⟩ ⟨0, h0G, rfl⟩
  have hbounds_i : ∀ i (hi : i < origP1.size), i ≤ origP1[i] ∧ origP1[i] ≤ i + 1 := by
    intro i hi
    have h1 := strictMono_ge_idx hmonoP i hi
    have h2 := strictMono_le_top (fun j hj ↦ (hbndP j hj).1) hmonoP (origP1.size - 1 - i) i hi rfl
    omega
  have hlt_g : ∀ i (hi : i < origP1.size), i < g → origP1[i] = i := by
    intro i hi hig
    by_contra hne
    have hstep : ∀ d j (hj : j < origP1.size), j = i + d → j < g → origP1[j] = j + 1 := by
      intro d
      induction d with
      | zero =>
        intro j hj hji _
        have hj_eq : j = i := by omega
        subst hj_eq
        have := hbounds_i j hj; omega
      | succ d ih =>
        intro j hj hji hjg
        have hprev := ih (j - 1) (by omega) (by omega) (by omega)
        have hm := hmonoP (j - 1) j (by omega) hj (by omega)
        have hb := hbounds_i j hj
        omega
    have := hstep (g - 1 - i) (g - 1) (by omega) (by omega) (by omega)
    exact hne_g (g - 1) (by omega) (by omega)
  have hge_g : ∀ i (hi : i < origP1.size), g ≤ i → origP1[i] = i + 1 := by
    intro i hi hgi
    by_contra hne
    have hstep : ∀ d j (hj : j < origP1.size), j + d = i → g ≤ j → origP1[j] = j := by
      intro d
      induction d with
      | zero =>
        intro j hj hji _
        have hjeq : j = i := by omega
        subst hjeq
        have := hbounds_i j hj; omega
      | succ d ih =>
        intro j hj hji hgj
        have hnext := ih (j + 1) (by omega) (by omega) (by omega)
        have hm := hmonoP j (j + 1) hj (by omega) (by omega)
        have hb := hbounds_i j hj
        omega
    have := hstep (i - g) g (by omega) (by omega) le_rfl
    exact hne_g g (by omega) this
  apply Array.ext (by rw [insertPointArr_size]; omega)
  intro i hi1 hi2
  simp only [insertPointArr_eq, Array.getElem_ofFn]
  by_cases h1 : i ≤ g - 1
  · simp only [h1, ↓reduceIte]
    have hiP : i < origP1.size := by omega
    have h1eq := (hbndP i hiP).2
    rw [hlt_g i hiP (by omega), getElem!_pos H i hi2] at h1eq
    exact h1eq
  · by_cases h2 : i = g - 1 + 1
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      have hGeq := (hbndG 0 h0G).2
      rw [hg_val, show g = g - 1 + 1 by omega,
        getElem!_pos H (g - 1 + 1) (by omega)] at hGeq
      exact hGeq
    · simp only [h1, h2, ↓reduceIte]
      have hiP : i - 1 < origP1.size := by omega
      have h1eq := (hbndP (i - 1) hiP).2
      rw [hge_g (i - 1) hiP (by omega), show i - 1 + 1 = i by omega, getElem!_pos H i hi2] at h1eq
      exact h1eq

private theorem buildLowerHullAuxM_spec :
    ∀ (fuel : ℕ) (H : Array Point2D),
      H.size ≤ fuel → 2 ≤ H.size → IsLowerLeftConvexChain H.toList →
      (buildLowerHullAuxM fuel H).time ≤ 2000000 * H.size ∧
      (buildLowerHullAuxM fuel H).ret.Valid H.size 0 (H.size - 1) ∧
      (buildLowerHullAuxM fuel H).ret.LocallyConvex H := by
  intro fuel
  induction fuel with
  | zero => intro H hf h2 _; omega
  | succ f ih =>
    intro H hf h2 hH
    by_cases hsmall : H.size < 40
    · simp only [buildLowerHullAuxM, hsmall, ↓reduceIte]
      have hbase := buildBaseHullM_spec hH h2
      refine ⟨?_, hbase.1, hbase.2.1⟩
      have hsq : 2 * H.size * H.size ≤ 80 * H.size := by
        have := Nat.mul_le_mul_right H.size (show 2 * H.size ≤ 80 by omega)
        simpa [Nat.mul_assoc] using this
      omega
    · have hn : 40 ≤ H.size := by omega
      simp only [buildLowerHullAuxM, hsmall, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
      have hsp_spec := splitBlueRedM_spec hH hn
      dsimp only at hsp_spec
      have hsp_v : (splitBlueRedM H).ret.Valid H := BlueRedSplit.valid_of_splitBlueRedM hH hn
      set sp := (splitBlueRedM H).ret
      have hB_le : 2 * sp.H_B.size ≤ H.size + 4 := hsp_spec.2.2.2.1
      have hB_lt : sp.H_B.size < H.size := by omega
      have hrecB := ih sp.H_B (by omega) hsp_spec.2.2.1 hsp_spec.2.2.2.2.1
      set T_B := (buildLowerHullAuxM f sp.H_B).ret
      have hcs := selectAndInsertCrimsonM_spec hH hn hrecB.2.1 hrecB.2.2
      dsimp only at hcs
      set cs := (selectAndInsertCrimsonM H sp T_B).ret
      have ht_sp : (splitBlueRedM H).time ≤ 3 * H.size := hsp_spec.1
      have ht_B : (buildLowerHullAuxM f sp.H_B).time ≤ 2000000 * sp.H_B.size := hrecB.1
      have ht_cs : (selectAndInsertCrimsonM H sp T_B).time ≤ 1600 * H.size := hcs.1
      have hP1sz : cs.H_P1.size = cs.origP1.size := hcs.2.1
      have hGsz : cs.H_G.size = cs.origG.size := hcs.2.2.1
      have hsum : cs.origP1.size + cs.origG.size = H.size := hcs.2.2.2.1
      have hP1_ge2 : 2 ≤ cs.origP1.size := hcs.2.2.2.2.1
      have hprog : 960 * (sp.H_B.size + cs.H_G.size) ≤ 959 * H.size :=
        hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      by_cases hG0 : cs.H_G.size = 0
      · simp only [hG0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
        have heq_H : cs.H_P1 = H := eq_array_of_full_strictMono hP1sz (by omega)
          hcs.2.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.2.1
        have hvt1 := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hlc1 := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [heq_H] at hvt1 hlc1
        refine ⟨?_, hvt1, hlc1⟩
        have : 960 * ((splitBlueRedM H).time + ((buildLowerHullAuxM f sp.H_B).time +
            (selectAndInsertCrimsonM H sp T_B).time)) ≤ 960 * (2000000 * H.size) := by omega
        omega
      · by_cases hG1 : cs.H_G.size = 1
        · simp only [hG0, ↓reduceIte]
          simp only [hG1, ↓reduceIte]
          set g := cs.origG[0]!
          have h0G : 0 < cs.origG.size := by omega
          have hg_iso := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 h0G
          rw [← getElem!_pos cs.origG 0 h0G] at hg_iso
          have hArr : insertPointArr cs.H_P1 (g - 1) cs.H_G[0]! = H :=
            insertPointArr_eq_of_single_gap hP1sz (by omega) hsum
              hcs.2.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.2.1
              hcs.2.2.2.2.2.2.2.2.2.2.2.1 hg_iso.1 hg_iso.2.1
              hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hvt1 := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hlc1 := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hins := insertGapArcTri_spec (H := cs.H_P1) (j := g - 1) (p := cs.H_G[0]!)
            (by omega) (by rw [hArr]; exact hH) hvt1 hlc1 cs.T_P1 0 (cs.H_P1.size - 1)
            hvt1 hlc1 (fun _ _ _ h ↦ h) (Nat.zero_le _) (by omega)
          have hm := insertGapArcTriM_eq cs.H_P1 cs.H_G[0]! (g - 1) cs.T_P1
          have hnt1 : cs.T_P1.numTris ≤ H.size := by have := cs.T_P1.numTris_eq hvt1; omega
          have hsh0 : shiftIdx (g - 1) 0 = 0 := by simp [shiftIdx_eq]
          have hshL : shiftIdx (g - 1) (cs.H_P1.size - 1) = H.size - 1 := by
            simp only [shiftIdx_eq]; split_ifs <;> omega
          refine ⟨?_, ?_, ?_⟩
          · have htm := hm.2
            have : 960 * ((splitBlueRedM H).time + ((buildLowerHullAuxM f sp.H_B).time +
                ((selectAndInsertCrimsonM H sp T_B).time +
                  (insertGapArcTriM cs.H_P1 cs.H_G[0]! (g - 1) cs.T_P1).time))) ≤
                960 * (2000000 * H.size) := by omega
            omega
          · have hv := hins.1
            rw [hsh0, hshL, show cs.H_P1.size + 1 = H.size by omega] at hv
            rw [hm.1]
            exact hv
          · rw [hm.1, ← hArr]; exact hins.2.1
        · simp only [hG0, hG1, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
          have hG_ge2 : 2 ≤ cs.H_G.size := by omega
          have hG_lt : cs.H_G.size < H.size := by omega
          have hrecG := ih cs.H_G (by omega) hG_ge2 hcs.2.2.2.2.2.2.2.2.1
          set T_G := (buildLowerHullAuxM f cs.H_G).ret
          have hmg := mergeConvexHullsM_spec hH hcs.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.1
            hP1sz hGsz hP1_ge2 (by omega) hsum hcs.2.2.2.2.2.1 hcs.2.2.2.2.2.2.1
            (fun k hk ↦ (hcs.2.2.2.2.2.2.2.2.2.1 k hk).2)
            (fun k hk ↦ (hcs.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2)
            (fun k hk ↦ (hcs.2.2.2.2.2.2.2.2.2.1 k hk).1)
            (fun k hk ↦ (hcs.2.2.2.2.2.2.2.2.2.2.2.1 k hk).1)
            hcs.2.2.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.2.2.2.1
            hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hrecG.2.1 hrecG.2.2
          dsimp only at hmg
          have ht_G : (buildLowerHullAuxM f cs.H_G).time ≤ 2000000 * cs.H_G.size := hrecG.1
          have ht_mg : (mergeConvexHullsM H cs.origP1 cs.origG cs.T_P1 T_G).time ≤ 80 * H.size :=
            hmg.1
          refine ⟨?_, hmg.2.1, hmg.2.2⟩
          have : 960 * ((splitBlueRedM H).time + ((buildLowerHullAuxM f sp.H_B).time +
              ((selectAndInsertCrimsonM H sp T_B).time + ((buildLowerHullAuxM f cs.H_G).time +
                (mergeConvexHullsM H cs.origP1 cs.origG cs.T_P1 T_G).time)))) ≤
              960 * (2000000 * H.size) := by omega
          omega

/-- **Main Specification of `buildLowerHullM`**:
Computes the unique valid, locally convex perturbed lower-hull triangulation `ArcTri` of any
lower-left convex chain `H` (`2 ≤ H.size`) in deterministic `O(H.size)` worst-case ticks. -/
theorem buildLowerHullM_spec {H : Array Point2D} (h2 : 2 ≤ H.size)
    (hH : IsLowerLeftConvexChain H.toList) :
    (buildLowerHullM H).time ≤ 2000000 * H.size ∧
    (buildLowerHullM H).ret.Valid H.size 0 (H.size - 1) ∧
    (buildLowerHullM H).ret.LocallyConvex H :=
  buildLowerHullAuxM_spec H.size H le_rfl h2 hH

/-! ### Section 2: Rigid-subset minimum-product data structure & Lemma 3 (`lem_linmin`) -/

/-- Rigid-subset data structure for deterministic `O(log m)` minimum product-of-ranks queries,
storing the lower-left convex hull `hull` (in rank coordinates), the parallel array `origPts` of
original points, and the `MinQueryTree` when `3 ≤ hull.size`. -/
structure MinRigidStruct where
  /-- Lower-left convex hull vertices in initial rank coordinates. -/
  hull : Array Point2D
  /-- Parallel array of original points (`origPts.size = hull.size`). -/
  origPts : Array Point2D
  /-- Logarithmic-depth rake-and-compress query tree (present when `3 ≤ hull.size`). -/
  tree : Option MinQueryTree

/-- Two-pointer `O(m)` alignment matching each strictly `x`-increasing hull rank point back to its
original point in the `x`-sorted input list `pairs` (`(origPoint, rankPoint)`). -/
private noncomputable def matchHullOrigAuxM :
    List Point2D → List (Point2D × Point2D) → List Point2D → TimeM ℕ (List Point2D)
  | [], _, acc => pure acc.reverse
  | _ :: _, [], acc => pure acc.reverse
  | h :: hs, (p, r) :: rest, acc => do
      TimeM.tick 1
      if r.1 < h.1 then
        matchHullOrigAuxM (h :: hs) rest acc
      else
        matchHullOrigAuxM hs rest (p :: acc)

private theorem list_exists_lower_bound (L : List Point2D) :
    ∃ ax by_ : ℝ, ∀ q ∈ L, ax ≤ q.1 ∧ by_ ≤ q.2 := by
  induction L with
  | nil => exact ⟨0, 0, fun _ h ↦ by simp at h⟩
  | cons p ps ih =>
    obtain ⟨ax, by_, hps⟩ := ih
    refine ⟨min p.1 ax, min p.2 by_, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨min_le_left .., min_le_left ..⟩
    · exact ⟨le_trans (min_le_right ..) (hps q hq').1,
        le_trans (min_le_right ..) (hps q hq').2⟩

private theorem matchHullOrigAuxM_spec :
    ∀ (pairs : List (Point2D × Point2D)) (hs acc : List Point2D),
      hs.Pairwise (fun u v ↦ u.1 < v.1) →
      pairs.Pairwise (fun a b ↦ a.2.1 < b.2.1) →
      (∀ u ∈ hs, ∃ pr ∈ pairs, pr.2 = u) →
      let res := (matchHullOrigAuxM hs pairs acc).ret
      (matchHullOrigAuxM hs pairs acc).time ≤ pairs.length ∧
      ∃ hlen : res.length = acc.length + hs.length,
        (∀ i (hi : i < acc.length), res[i]'(by omega) = acc.reverse[i]'(by simp; omega)) ∧
        (∀ j (hj : j < hs.length),
          ∃ pr ∈ pairs, pr.1 = res[acc.length + j]'(by omega) ∧ pr.2 = hs[j]) := by
  intro pairs
  induction pairs with
  | nil =>
    intro hs acc _ _ hsub
    cases hs with
    | nil =>
      simp only [matchHullOrigAuxM, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨le_rfl, by simp, fun _ _ ↦ trivial, fun _ hj ↦ by simp at hj⟩
    | cons h _ =>
      obtain ⟨_, hmem, _⟩ := hsub h (List.mem_cons_self ..)
      simp at hmem
  | cons pr rest ih =>
    intro hs acc hhs hpw hsub
    rcases pr with ⟨p, r⟩
    cases hs with
    | nil =>
      simp only [matchHullOrigAuxM, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨Nat.zero_le _, by simp, fun _ _ ↦ trivial, fun _ hj ↦ by simp at hj⟩
    | cons h hs' =>
      dsimp only [matchHullOrigAuxM]
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hpw_c := List.pairwise_cons.mp hpw
      by_cases hlt : r.1 < h.1
      · simp only [hlt, ↓reduceIte]
        have hsub' : ∀ u ∈ h :: hs', ∃ pr ∈ rest, pr.2 = u := by
          intro u hu
          obtain ⟨q, hq, hqu⟩ := hsub u hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · rcases List.mem_cons.mp hu with rfl | hu'
            · have := congrArg Prod.fst hqu; dsimp only at this; linarith
            · have := (List.pairwise_cons.mp hhs).1 u hu'; rw [← hqu] at this; linarith
          · exact ⟨q, hqr, hqu⟩
        obtain ⟨ht, hlen, hacc, hhs_m⟩ := ih (h :: hs') acc hhs hpw_c.2 hsub'
        refine ⟨by simp only [List.length_cons]; omega, hlen, hacc, fun j hj ↦ ?_⟩
        obtain ⟨q, hqr, hq1, hq2⟩ := hhs_m j hj
        exact ⟨q, List.mem_cons_of_mem _ hqr, hq1, hq2⟩
      · simp only [hlt, ↓reduceIte]
        have heq_rh : r = h := by
          obtain ⟨q, hq, hqh⟩ := hsub h (List.mem_cons_self ..)
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hqh
          · have hlt2 := hpw_c.1 q hqr; rw [hqh] at hlt2; linarith
        have hsub' : ∀ u ∈ hs', ∃ pr ∈ rest, pr.2 = u := by
          intro u hu
          obtain ⟨q, hq, hqu⟩ := hsub u (List.mem_cons_of_mem _ hu)
          rcases List.mem_cons.mp hq with rfl | hqr
          · have := (List.pairwise_cons.mp hhs).1 u hu; rw [← hqu, heq_rh] at this; linarith
          · exact ⟨q, hqr, hqu⟩
        obtain ⟨ht, hlen', hacc, hhs_m⟩ :=
          ih hs' (p :: acc) (List.pairwise_cons.mp hhs).2 hpw_c.2 hsub'
        have hlen : (matchHullOrigAuxM hs' rest (p :: acc)).ret.length =
            acc.length + (h :: hs').length := by
          simp only [List.length_cons] at hlen' ⊢; omega
        refine ⟨by simp only [List.length_cons]; omega, hlen, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · have h1 := hacc i (by simp only [List.length_cons]; omega)
          rw [h1]
          simp only [List.reverse_cons]
          rw [List.getElem_append_left (by simp; omega)]
        · cases j with
          | zero =>
            refine ⟨(p, r), List.mem_cons_self .., ?_, heq_rh⟩
            have h1 := hacc acc.length (by simp only [List.length_cons]; omega)
            have h2 : (matchHullOrigAuxM hs' rest (p :: acc)).ret[acc.length + 0]'(by omega) =
                (matchHullOrigAuxM hs' rest (p :: acc)).ret[acc.length]'(by omega) := by congr 1
            rw [h2, h1]
            simp only [List.reverse_cons]
            rw [List.getElem_append_right (by simp)]
            have hz : acc.length - acc.reverse.length = 0 := by simp
            simp only [hz, List.getElem_cons_zero]
          | succ j' =>
            obtain ⟨q, hqr, hq1, hq2⟩ :=
              hhs_m j' (by simp only [List.length_cons] at hj; omega)
            refine ⟨q, List.mem_cons_of_mem _ hqr, ?_, hq2⟩
            have hidx : (p :: acc).length + j' = acc.length + (j' + 1) := by
              simp only [List.length_cons]; omega
            rw [hq1]; congr 1

/-- Deterministic `O(m)` construction of `MinRigidStruct` from an `x`-sorted list of `(origPt,
rankPt)` pairs. -/
noncomputable def buildMinRigidM (pairs : List (Point2D × Point2D)) : TimeM ℕ MinRigidStruct := do
  let rankPts := pairs.map Prod.snd
  let Hlist ← grahamLowerHullM rankPts
  let origList ← matchHullOrigAuxM Hlist pairs []
  let H := Hlist.toArray
  let origPts := origList.toArray
  if H.size < 3 then
    pure { hull := H, origPts, tree := none }
  else
    let T ← buildLowerHullM H
    let q ← buildMinQueryM T
    pure { hull := H, origPts, tree := q }

/-- Deterministic `O(log m)` worst-case query on `MinRigidStruct`, returning the original element
minimizing the shifted product of ranks `(x - a)(y - b)`. -/
noncomputable def queryMinRigidM (ds : MinRigidStruct) (a b : ℝ) : TimeM ℕ Point2D := do
  TimeM.tick 1
  match ds.tree with
  | some q =>
      let idx ← q.queryMinM ds.hull a b
      pure ds.origPts[idx]!
  | none =>
      if 2 ≤ ds.hull.size then
        if shiftedProduct a b ds.hull[0]! ≤ shiftedProduct a b ds.hull[1]! then
          pure ds.origPts[0]!
        else
          pure ds.origPts[1]!
      else
        pure ds.origPts[0]!

/-- **Specification of `buildMinRigidM` and `queryMinRigidM`**:
For any nonempty list `pairs` of `(origPt, rankPt)` pairs whose `rankPt` `x`-coordinates are
strictly increasing, `buildMinRigidM pairs` runs in `≤ 2000020 * pairs.length + 5` ticks and
`queryMinRigidM ds a b` finds an original point `(p*, r*) ∈ pairs` minimizing `shiftedProduct a b`
over all `(p, r) ∈ pairs` in `≤ 12 * Nat.log 2 pairs.length + 12` ticks whenever `a ≤ r.1` and
`b ≤ r.2` for all `(p, r) ∈ pairs`. -/
theorem buildMinRigidM_spec (pairs : List (Point2D × Point2D)) (hne : pairs ≠ [])
    (hpw : pairs.Pairwise (fun u v ↦ u.2.1 < v.2.1)) :
    let ds := (buildMinRigidM pairs).ret
    (buildMinRigidM pairs).time ≤ 2000020 * pairs.length + 5 ∧
    ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
      let pStar := (queryMinRigidM ds a b).ret
      (queryMinRigidM ds a b).time ≤ 12 * Nat.log 2 pairs.length + 12 ∧
      ∃ rStar : Point2D, (pStar, rStar) ∈ pairs ∧
        ∀ pr ∈ pairs, shiftedProduct a b rStar ≤ shiftedProduct a b pr.2 := by
  dsimp only
  set rankPts := pairs.map Prod.snd with hrank_eq
  have hpw_r : rankPts.Pairwise (fun u v ↦ u.1 < v.1) := by
    rw [List.pairwise_map]; exact hpw
  have hgr := grahamLowerHullM_spec rankPts hpw_r
  dsimp only at hgr
  set Hlist := (grahamLowerHullM rankPts).ret with hHlist_eq
  have hlen_r : rankPts.length = pairs.length := List.length_map _
  have hH_sub : ∀ u ∈ Hlist, ∃ pr ∈ pairs, pr.2 = u := by
    intro u hu
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp (hgr.2.1 u hu)
    exact ⟨pr, hpr, rfl⟩
  obtain ⟨hmt, hmlen, _, hm_get⟩ := matchHullOrigAuxM_spec pairs Hlist [] hgr.2.2.2.1.1 hpw hH_sub
  set origList := (matchHullOrigAuxM Hlist pairs []).ret with horig_eq
  have hH_ne : 0 < Hlist.length := by
    cases h : pairs with
    | nil => exact (hne h).elim
    | cons pr _ =>
      have hne_r : rankPts ≠ [] := by simp [rankPts, h]
      obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil rankPts hne_r
      obtain ⟨ax, by_, hlb⟩ := list_exists_lower_bound rankPts
      obtain ⟨v, hv, _⟩ := hgr.2.2.2.2 ax by_ hlb p0 hp0
      exact List.length_pos_of_mem hv
  have hpair_at : ∀ idx (hidx : idx < Hlist.toArray.size),
      (origList.toArray[idx]!, Hlist.toArray[idx]!) ∈ pairs := by
    intro idx hidx
    have hj : idx < Hlist.length := by simpa using hidx
    obtain ⟨⟨p, r⟩, hmem, hp, hr⟩ := hm_get idx hj
    have hidx_o : idx < origList.toArray.size := by
      rw [List.size_toArray, hmlen, List.length_nil, zero_add]; exact hj
    rw [getElem!_pos origList.toArray idx hidx_o, getElem!_pos Hlist.toArray idx hidx]
    have hp' : origList.toArray[idx]'hidx_o = p := by
      change origList[idx]'(by simpa using hidx_o) = p
      dsimp only at hp
      rw [hp]; congr 1; simp
    have hr' : Hlist.toArray[idx]'hidx = r := by
      change Hlist[idx]'hj = r; exact hr.symm
    rw [hp', hr']; exact hmem
  have hH_len_le : Hlist.length ≤ pairs.length := by rw [← hlen_r]; exact hgr.2.2.1
  simp only [buildMinRigidM, TimeM.ret_bind, TimeM.time_bind, ← hrank_eq, ← hHlist_eq, ← horig_eq]
  by_cases hlt3 : Hlist.toArray.size < 3
  · simp only [hlt3, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨by have := hgr.1; omega, fun a b hbd ↦ ?_⟩
    simp only [queryMinRigidM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hbd_r : ∀ q ∈ rankPts, a ≤ q.1 ∧ b ≤ q.2 := by
      intro q hq; obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq; exact hbd pr hpr
    by_cases hge2 : 2 ≤ Hlist.toArray.size
    · simp only [hge2, ↓reduceIte]
      have hsz2 : Hlist.toArray.size = 2 := by omega
      split_ifs with hle
      · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
        refine ⟨by omega, Hlist.toArray[0]!, hpair_at 0 (by omega), fun pr hpr ↦ ?_⟩
        obtain ⟨v, hv, hvle⟩ := hgr.2.2.2.2 a b hbd_r pr.2 (List.mem_map_of_mem hpr)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hi2 : i < 2 := by rw [List.size_toArray] at hsz2; omega
        have hvi : Hlist[i] = Hlist.toArray[i]! := by
          rw [getElem!_pos Hlist.toArray i (by simpa using hi)]; rfl
        rw [hvi] at hvle
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hvle
        · exact le_trans hle hvle
      · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
        refine ⟨by omega, Hlist.toArray[1]!, hpair_at 1 (by omega), fun pr hpr ↦ ?_⟩
        obtain ⟨v, hv, hvle⟩ := hgr.2.2.2.2 a b hbd_r pr.2 (List.mem_map_of_mem hpr)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hi2 : i < 2 := by rw [List.size_toArray] at hsz2; omega
        have hvi : Hlist[i] = Hlist.toArray[i]! := by
          rw [getElem!_pos Hlist.toArray i (by simpa using hi)]; rfl
        rw [hvi] at hvle
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact le_trans (le_of_not_ge hle) hvle
        · exact hvle
    · simp only [hge2, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hsz1 : Hlist.toArray.size = 1 := by rw [List.size_toArray] at hge2 ⊢; omega
      refine ⟨by omega, Hlist.toArray[0]!, hpair_at 0 (by omega), fun pr hpr ↦ ?_⟩
      obtain ⟨v, hv, hvle⟩ := hgr.2.2.2.2 a b hbd_r pr.2 (List.mem_map_of_mem hpr)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hi0 : i = 0 := by rw [List.size_toArray] at hsz1; omega
      subst hi0
      have hvi : Hlist[0] = Hlist.toArray[0]! := by
        rw [getElem!_pos Hlist.toArray 0 (by omega)]; rfl
      rwa [hvi] at hvle
  · simp only [hlt3, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      add_zero]
    have hH3 : 3 ≤ Hlist.toArray.size := by omega
    have hchain : IsLowerLeftConvexChain Hlist.toArray.toList := by simpa using hgr.2.2.2.1
    have htri := buildLowerHullM_spec (by omega) hchain
    have hqt := buildMinQueryM_spec hchain hH3 htri.2.1 htri.2.2
    obtain ⟨q, hq_eq, _, hq_spec⟩ := hqt.2
    have hsz_H : Hlist.toArray.size ≤ pairs.length := by simpa using hH_len_le
    refine ⟨?_, fun a b hbd ↦ ?_⟩
    · have ht1 := hgr.1; have ht3 := htri.1; have ht4 := hqt.1
      omega
    · have hbd_r : ∀ q ∈ rankPts, a ≤ q.1 ∧ b ≤ q.2 := by
        intro q hq; obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq; exact hbd pr hpr
      have hqa := hq_spec a b
      dsimp only at hqa
      have hlog : Nat.log 2 Hlist.toArray.size ≤ Nat.log 2 pairs.length := Nat.log_mono_right hsz_H
      simp only [queryMinRigidM, hq_eq, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        TimeM.ret_pure, TimeM.time_pure, add_zero]
      refine ⟨by omega, Hlist.toArray[(q.queryMinM Hlist.toArray a b).ret]!,
        hpair_at _ hqa.1, fun pr hpr ↦ ?_⟩
      obtain ⟨v, hv, hvle⟩ := hgr.2.2.2.2 a b hbd_r pr.2 (List.mem_map_of_mem hpr)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hiA : i < Hlist.toArray.size := by simpa using hi
      have hvi : Hlist[i] = Hlist.toArray[i]! := by rw [getElem!_pos Hlist.toArray i hiA]; rfl
      rw [hvi] at hvle
      exact le_trans (hqa.2.1 i hiA) hvle

/-- **Lemma 3 (`lem:linmin`, `main.tex:107-110`)**:
Let `S ⊆ P` be a nonempty subset of size `m = S.card` given in strictly `x`-sorted order `xs`.
Then in deterministic `O(m)` time (`≤ 2000020 * m + 5` ticks) we build `MinRigidStruct` `ds` such
that, throughout any update sequence `ops` for which `S` is rigid, querying `ds` with the rank
offsets `(a, b)` takes `O(log m)` worst-case time (`≤ 12 * Nat.log 2 m + 12` ticks) and returns an
element `pStar ∈ S` minimizing the updated product of ranks `rankProduct (applyUpdates P ops)` over
all `p ∈ S`. -/
theorem lem_linmin {P S : Finset Point2D} (hSP : S ⊆ P) (hSne : S.Nonempty)
    (xs : List Point2D) (hxs_set : ∀ p, p ∈ xs ↔ p ∈ S)
    (hxs_sort : xs.Pairwise (fun u v ↦ u.1 < v.1)) :
    let pairs := xs.map (fun p ↦ (p, rankPair P p))
    let ds := (buildMinRigidM pairs).ret
    (buildMinRigidM pairs).time ≤ 2000020 * S.card + 5 ∧
    ∀ (ops : List UpdateOp), IsRigidSeq S ops →
      let P' := applyUpdates P ops
      S ⊆ P' ∧
      ∃ a b : ℝ,
        (queryMinRigidM ds a b).time ≤ 12 * Nat.log 2 S.card + 12 ∧
        (queryMinRigidM ds a b).ret ∈ S ∧
        ∀ q ∈ S, rankProduct P' (queryMinRigidM ds a b).ret ≤ rankProduct P' q := by
  dsimp only
  have hnd : xs.Nodup := hxs_sort.imp (fun {u v} h heq ↦ by rw [heq] at h; exact lt_irrefl _ h)
  have hlen : xs.length = S.card := by
    classical
    have hto : xs.toFinset = S := by ext p; simp [hxs_set]
    rw [← hto, List.toFinset_card_of_nodup hnd]
  have hne : xs.map (fun p ↦ (p, rankPair P p)) ≠ [] := by
    obtain ⟨p, hp⟩ := hSne
    intro hnil
    have hxs_nil : xs = [] := List.map_eq_nil_iff.mp hnil
    have := (hxs_set p).mpr hp
    simp [hxs_nil] at this
  have hpw : (xs.map (fun p ↦ (p, rankPair P p))).Pairwise (fun u v ↦ u.2.1 < v.2.1) := by
    rw [List.pairwise_map]
    refine hxs_sort.imp_of_mem fun {u v} _ hv huv ↦ ?_
    exact rankPair_fst_lt_of_fst_lt (hSP ((hxs_set v).mp hv)) huv
  have hspec := buildMinRigidM_spec (xs.map (fun p ↦ (p, rankPair P p))) hne hpw
  dsimp only at hspec
  simp only [List.length_map, hlen] at hspec
  refine ⟨hspec.1, fun ops hrig ↦ ?_⟩
  obtain ⟨hsubP', a, b, hlt_ab, hprod_eq⟩ := rigidSeq_rank_shift hSP hrig
  refine ⟨hsubP', a, b, ?_⟩
  have hq := hspec.2 a b (fun pr hpr ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
    have hpS := (hxs_set p).mp hp
    exact ⟨(hlt_ab p hpS).1.le, (hlt_ab p hpS).2.le⟩)
  obtain ⟨rStar, hr_mem, hr_min⟩ := hq.2
  obtain ⟨p0, hp0, hpair_eq⟩ := List.mem_map.mp hr_mem
  simp only [Prod.mk.injEq] at hpair_eq
  rcases hpair_eq with ⟨hp0_eq, hr0_eq⟩
  have hpStar_mem : (queryMinRigidM (buildMinRigidM (xs.map (fun p ↦ (p, rankPair P p)))).ret a
      b).ret ∈ S := hp0_eq ▸ (hxs_set p0).mp hp0
  refine ⟨hq.1, hpStar_mem, fun q hqS ↦ ?_⟩
  have hle_real : (rankProduct (applyUpdates P ops)
      (queryMinRigidM (buildMinRigidM (xs.map (fun p ↦ (p, rankPair P p)))).ret a b).ret : ℝ) ≤
      (rankProduct (applyUpdates P ops) q : ℝ) := by
    rw [hprod_eq _ hpStar_mem, hprod_eq q hqS, ← hp0_eq, hr0_eq]
    exact hr_min (q, rankPair P q) (List.mem_map.mpr ⟨q, (hxs_set q).mpr hqS, rfl⟩)
  exact_mod_cast hle_real

end

end Papers.arxiv_2007_08123
