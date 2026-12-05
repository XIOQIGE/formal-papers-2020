module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Higgins, "Structural Equivalence
   in Graphs and Complete Skeletons", arXiv:2011.11839, https://arxiv.org/abs/2011.11839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11839.CompleteSkeleton
public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.BrittleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Rank-Five Complete Skeletons, Theorem 5.5, and the Omitted House Graph

This module formalizes Section 5 (part 2: Theorem 5.5 and Figure 7,
) of Jonathan Higgins, *"Structural Equivalence in Graphs and
Complete Skeletons"* (`arXiv:2011.11839`), together with the complete classification of all `16`
isomorphism classes of `5`-vertex complete skeleton structures:

1. **The `15` skeletons of Figure 7 (`fig7Skeleton`)**: defined explicitly from the TikZ edge sets
   of  (`0` through `14`, with `fig7Skeleton 5 ≃g pathGraph 5`
   realizing the second graph in the second row). Each has no adjacent structurally equivalent
   vertices (`fig7Skeleton_not_structurallyEquiv_of_adj`), and all `15` are pairwise
   non-isomorphic (`fig7Skeleton_iso_eq`, `fig7Skeleton_pairwise_not_iso`).
2. **Matrix rank and Theorem 5.5 on Figure 7**: `(1 + (pathGraph 5).adjMatrix ℝ).rank = 4`, so
   `(1 + (fig7Skeleton 5).adjMatrix ℝ).rank = 4`, while for `i ≠ 5`,
   `(1 + (fig7Skeleton i).adjMatrix ℝ).rank = 5` (witnessed by explicit integer adjugate
   identities). Consequently, any finite graph whose complete skeleton is `fig7Skeleton i` has
   `rank(I + A(Γ)) = 4` and `Λ = 1` when `SΩ(Γ) ≃g P₅`, and `rank(I + A(Γ)) = 5` and `Λ = 0`
   otherwise.
3. **The omitted `16`th `5`-vertex complete skeleton (`SimpleGraph.houseGraph`)**:
   `SimpleGraph.houseGraph` (`= (pathGraph 5)ᶜ`, imported from
   `PaperLib.Combinatorics.PerfectDivisibility.BrittleGraph`) has no adjacent structurally
   equivalent vertices, satisfies `houseGraph ≃g skeletonStructure houseGraph` and
   `(1 + houseGraph.adjMatrix ℝ).rank = 5`, and is non-isomorphic to every graph in Figure 7
   (`houseGraph_not_iso_fig7Skeleton`).
4. **Complete `5`-vertex classification and repaired Theorem 5.5**: every `5`-vertex graph with no
   adjacent structurally equivalent vertices is isomorphic to either one of the `15` graphs in
   Figure 7 or `SimpleGraph.houseGraph` (`exists_fig7Skeleton_or_houseGraph_iso`), yielding the full
   repaired Theorem 5.5 for every finite graph `G` with `|V(SΩ(Γ))| = 5`
   (`rank_one_add_adjMatrix_of_card_skeletonStructure_eq_five`).
-/

@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. General Rank Invariance and Integer Inverse Witnesses -/

section RankHelpers

private theorem rank_one_add_adjMatrix_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (1 + G.adjMatrix ℝ).rank = (1 + H.adjMatrix ℝ).rank := by
  have hmat : 1 + G.adjMatrix ℝ = (1 + H.adjMatrix ℝ).submatrix e.toEquiv e.toEquiv := by
    ext u v
    simp [Matrix.add_apply, Matrix.one_apply, adjMatrix_apply, Matrix.submatrix_apply,
      e.map_rel_iff]
  rw [hmat, Matrix.rank_submatrix]

private theorem rank_one_add_adjMatrix_eq_card_of_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Q : Matrix V V ℤ) (d : ℤ) (hd : d ≠ 0)
    (hQ : Q * (1 + H.adjMatrix ℤ) = d • (1 : Matrix V V ℤ)) :
    (1 + H.adjMatrix ℝ).rank = Fintype.card V := by
  have hmap : (Q.map (Int.cast : ℤ → ℝ)) * (1 + H.adjMatrix ℝ) =
      (d : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    have h := congrArg (fun M : Matrix V V ℤ ↦ (M i j : ℝ)) hQ
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero] at h ⊢
    refine h.symm ▸ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, adjMatrix_apply,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hker : LinearMap.ker (1 + H.adjMatrix ℝ).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hmul := congrArg (Q.map (Int.cast : ℤ → ℝ)).mulVec hv
    rw [Matrix.mulVec_mulVec, hmap, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hd)
  have hfin := LinearMap.finrank_range_add_finrank_ker (1 + H.adjMatrix ℝ).mulVecLin
  rw [← Matrix.rank, hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hfin
  exact hfin

end RankHelpers

/-! ### 2. The 15 Figure 7 Skeletons -/

section Figure7Skeletons

/-- Directed edge representatives for the `15` graphs in Figure 7, with `0 = K_a, 1 = K_b, 2 =
K_c, 3 = K_d, 4 = K_e`.
Index `5` (`n26..n30`, second graph in the second row) is `P₅`. -/
def fig7Edges : Fin 15 → List (Fin 5 × Fin 5)
  | 0 => []
  | 1 => [(0, 1), (1, 2)]
  | 2 => [(0, 1), (1, 2), (1, 4)]
  | 3 => [(0, 1), (1, 2), (0, 4)]
  | 4 => [(0, 1), (1, 2), (0, 4), (4, 2)]
  | 5 => [(0, 1), (1, 2), (0, 4), (4, 3)]
  | 6 => [(0, 1), (1, 4), (1, 3), (1, 2)]
  | 7 => [(0, 1), (1, 2), (1, 4), (4, 3)]
  | 8 => [(0, 1), (1, 2), (0, 4), (4, 2), (4, 3)]
  | 9 => [(0, 1), (1, 2), (0, 2), (0, 4), (2, 3)]
  | 10 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
  | 11 => [(0, 1), (1, 2), (2, 4), (0, 4), (4, 3), (4, 1)]
  | 12 => [(0, 1), (1, 2), (2, 3), (3, 4), (1, 4), (1, 3), (4, 0)]
  | 13 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 1), (0, 3)]
  | 14 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (1, 4), (1, 3)]

/-- The `15` complete skeleton graphs on `Fin 5` displayed in Figure 7. -/
def fig7Skeleton (i : Fin 15) : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ fig7Edges i ∨ (v, u) ∈ fig7Edges i)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `fig7Skeleton`. -/
theorem fig7Skeleton_def (i : Fin 15) :
    fig7Skeleton i =
      { Adj := fun u v ↦ u ≠ v ∧ ((u, v) ∈ fig7Edges i ∨ (v, u) ∈ fig7Edges i)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization for `fig7Skeleton i`. -/
@[simp, grind =]
theorem fig7Skeleton_adj (i : Fin 15) (u v : Fin 5) :
    (fig7Skeleton i).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ fig7Edges i ∨ (v, u) ∈ fig7Edges i) :=
  Iff.rfl

/-- Decidability of adjacency in `fig7Skeleton i`. -/
instance instDecidableRelFig7SkeletonAdj (i : Fin 15) : DecidableRel (fig7Skeleton i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ fig7Edges i ∨ (v, u) ∈ fig7Edges i)))

private lemma fig7Skeleton_adj_equiv_check :
    ∀ (i : Fin 15) (u v : Fin 5), (fig7Skeleton i).Adj u v →
      ¬ ∀ w : Fin 5, w ≠ u → w ≠ v → ((fig7Skeleton i).Adj u w ↔ (fig7Skeleton i).Adj v w) := by
  decide

/-- None of the `15` graphs in Figure 7 contains two adjacent structurally equivalent vertices. -/
theorem fig7Skeleton_not_structurallyEquiv_of_adj (i : Fin 15) {u v : Fin 5}
    (hadj : (fig7Skeleton i).Adj u v) : ¬ StructurallyEquiv (fig7Skeleton i) u v := by
  rw [structurallyEquiv_iff_forall_ne]
  exact fig7Skeleton_adj_equiv_check i u v hadj

/-- Every `fig7Skeleton i` is isomorphic to its own complete skeleton structure. -/
def isoSkeletonStructureFig7Skeleton (i : Fin 15) :
    fig7Skeleton i ≃g skeletonStructure (fig7Skeleton i) :=
  isoSkeletonStructureSelf (fig7Skeleton i)
    (fun _ _ hadj ↦ fig7Skeleton_not_structurallyEquiv_of_adj i hadj)

/-- Every `fig7Skeleton i` is a complete skeleton structure (realized by itself). -/
theorem exists_skeletonStructure_iso_fig7Skeleton (i : Fin 15) :
    ∃ (W : Type) (Γ : SimpleGraph W), Nonempty (fig7Skeleton i ≃g skeletonStructure Γ) :=
  ⟨Fin 5, fig7Skeleton i, ⟨isoSkeletonStructureFig7Skeleton i⟩⟩

/-- Explicit isomorphism identifying `fig7Skeleton 5` (the second graph in the second row of
Figure 7) with `pathGraph 5` (`P₅`). -/
def fig7SkeletonFiveIsoPathGraphFive : fig7Skeleton 5 ≃g pathGraph 5 where
  toFun x := x + 2
  invFun y := y - 2
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' {a b} := by revert a b; decide

/-- Action of `fig7SkeletonFiveIsoPathGraphFive` on vertices (`x ↦ x + 2`). -/
@[simp]
theorem fig7SkeletonFiveIsoPathGraphFive_apply (x : Fin 5) :
    fig7SkeletonFiveIsoPathGraphFive x = x + 2 := rfl

/-- Action of `fig7SkeletonFiveIsoPathGraphFive.symm` on vertices (`y ↦ y - 2`). -/
@[simp]
theorem fig7SkeletonFiveIsoPathGraphFive_symm_apply (y : Fin 5) :
    fig7SkeletonFiveIsoPathGraphFive.symm y = y - 2 := rfl

/-- `fig7Skeleton 5` is isomorphic to `pathGraph 5`. -/
theorem nonempty_fig7Skeleton_five_iso_pathGraph_five :
    Nonempty (fig7Skeleton 5 ≃g pathGraph 5) :=
  ⟨fig7SkeletonFiveIsoPathGraphFive⟩

private def degCode {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, 10 ^ G.degree v

private theorem degCode_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : degCode G = degCode H :=
  Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq v]

private def fastDegCode (adj : Fin 5 → Fin 5 → Bool) : ℕ :=
  let deg (u : Fin 5) : ℕ :=
    (if adj u 0 then 1 else 0) + (if adj u 1 then 1 else 0) + (if adj u 2 then 1 else 0) +
      (if adj u 3 then 1 else 0) + (if adj u 4 then 1 else 0)
  10 ^ deg 0 + 10 ^ deg 1 + 10 ^ deg 2 + 10 ^ deg 3 + 10 ^ deg 4

private theorem degCode_eq_fastDegCode (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] :
    degCode G = fastDegCode (fun u v ↦ decide (G.Adj u v)) := by
  have hdeg (u : Fin 5) : G.degree u =
      (if decide (G.Adj u 0) then 1 else 0) + (if decide (G.Adj u 1) then 1 else 0) +
        (if decide (G.Adj u 2) then 1 else 0) + (if decide (G.Adj u 3) then 1 else 0) +
        (if decide (G.Adj u 4) then 1 else 0) := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset u = Finset.univ.filter (fun v ↦ G.Adj u v) := by
      ext v; simp [mem_neighborFinset]
    rw [hnf, Finset.card_filter, Fin.sum_univ_five]
    simp only [decide_eq_true_eq]
  simp only [degCode, fastDegCode, Fin.sum_univ_five, hdeg]

private lemma fig7Skeleton_fastDegCode_inj :
    ∀ i j : Fin 15,
      fastDegCode (fun u v ↦ decide ((fig7Skeleton i).Adj u v)) =
        fastDegCode (fun u v ↦ decide ((fig7Skeleton j).Adj u v)) → i = j := by
  decide

/-- Any isomorphism between two Figure 7 skeletons forces equality of indices. -/
theorem fig7Skeleton_iso_eq {i j : Fin 15} (e : fig7Skeleton i ≃g fig7Skeleton j) : i = j := by
  have h := degCode_eq_of_iso e
  rw [degCode_eq_fastDegCode, degCode_eq_fastDegCode] at h
  exact fig7Skeleton_fastDegCode_inj i j h

/-- All `15` graphs in Figure 7 are pairwise non-isomorphic. -/
theorem fig7Skeleton_pairwise_not_iso {i j : Fin 15} (hne : i ≠ j) :
    IsEmpty (fig7Skeleton i ≃g fig7Skeleton j) :=
  ⟨fun e ↦ hne (fig7Skeleton_iso_eq e)⟩

end Figure7Skeletons

/-! ### 3. Matrix Ranks and Theorem 5.5 for Figure 7 -/

section Figure7RanksAndTheorem55

private def p4InvWitness : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![-1, 0, 1, -1], ![0, 0, -1, 1], ![1, -1, 0, 0], ![-1, 1, 0, -1]]

private lemma p4InvWitness_mul :
    p4InvWitness * (1 + (pathGraph 4).adjMatrix ℤ) =
      (-1 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

private theorem rank_one_add_adjMatrix_pathGraph_four :
    (1 + (pathGraph 4).adjMatrix ℝ).rank = 4 := by
  simpa using rank_one_add_adjMatrix_eq_card_of_mul_eq (pathGraph 4) p4InvWitness (-1) (by omega)
    p4InvWitness_mul

/-- The matrix `I + A(P₅)` has rank `4` (and hence `P₅` has skeleton rank deficit `Λ = 1`). -/
theorem rank_one_add_adjMatrix_pathGraph_five :
    (1 + (pathGraph 5).adjMatrix ℝ).rank = 4 := by
  have hle : (1 + (pathGraph 5).adjMatrix ℝ).rank ≤ 4 := by
    let v : Fin 5 → ℝ := ![1, -1, 0, 1, -1]
    have hv0 : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [v] at h0
    have hvker : v ∈ LinearMap.ker (1 + (pathGraph 5).adjMatrix ℝ).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext a
      fin_cases a <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, v, adjMatrix_apply, pathGraph_adj]
    have hnt : Nontrivial (LinearMap.ker (1 + (pathGraph 5).adjMatrix ℝ).mulVecLin) :=
      ⟨⟨⟨v, hvker⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (1 + (pathGraph 5).adjMatrix ℝ).mulVecLin) :=
      Module.finrank_pos
    have hfin := LinearMap.finrank_range_add_finrank_ker (1 + (pathGraph 5).adjMatrix ℝ).mulVecLin
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
    omega
  have hge : 4 ≤ (1 + (pathGraph 5).adjMatrix ℝ).rank := by
    have hsub : 1 + (pathGraph 4).adjMatrix ℝ =
        (1 + (pathGraph 5).adjMatrix ℝ).submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp [Matrix.add_apply, Matrix.one_apply, adjMatrix_apply, Matrix.submatrix_apply,
        pathGraph_adj, Fin.ext_iff]
    rw [← rank_one_add_adjMatrix_pathGraph_four, hsub]
    exact Matrix.rank_submatrix_le _ _ _
  omega

/-- `I + A(fig7Skeleton 5)` has rank `4`. -/
theorem rank_one_add_adjMatrix_fig7Skeleton_five :
    (1 + (fig7Skeleton 5).adjMatrix ℝ).rank = 4 := by
  rw [rank_one_add_adjMatrix_eq_of_iso fig7SkeletonFiveIsoPathGraphFive,
    rank_one_add_adjMatrix_pathGraph_five]

private def fig7InvWitness : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ
  | 0 => (1 : Matrix (Fin 5) (Fin 5) ℤ)
  | 1 => Matrix.of
      ![![0, -1, 1, 0, 0], ![-1, 1, -1, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, 0, -1, 0],
        ![0, 0, 0, 0, -1]]
  | 2 => Matrix.of
      ![![-1, -1, 1, 0, 1], ![-1, 1, -1, 0, -1], ![1, -1, -1, 0, 1], ![0, 0, 0, -2, 0],
        ![1, -1, 1, 0, -1]]
  | 3 => Matrix.of
      ![![0, -1, 1, 0, 0], ![-1, 0, 0, 0, 1], ![1, 0, -1, 0, -1], ![0, 0, 0, -1, 0],
        ![0, 1, -1, 0, -1]]
  | 4 => Matrix.of
      ![![-1, -1, 2, 0, -1], ![-1, -1, -1, 0, 2], ![2, -1, -1, 0, -1], ![0, 0, 0, -3, 0],
        ![-1, 2, -1, 0, -1]]
  | 5 => 0
  | 6 => Matrix.of
      ![![-2, -1, 1, 1, 1], ![-1, 1, -1, -1, -1], ![1, -1, -2, 1, 1], ![1, -1, 1, -2, 1],
        ![1, -1, 1, 1, -2]]
  | 7 => Matrix.of
      ![![-1, 0, 0, -1, 1], ![0, 0, 0, 1, -1], ![0, 0, -1, -1, 1], ![-1, 1, -1, -2, 1],
        ![1, -1, 1, 1, -1]]
  | 8 => Matrix.of
      ![![-1, 0, 1, 1, -1], ![0, -2, 0, -2, 2], ![1, 0, -1, 1, -1], ![1, -2, 1, -3, 1],
        ![-1, 2, -1, 1, -1]]
  | 9 => Matrix.of
      ![![-1, 1, 0, 0, 1], ![1, -1, 1, -1, -1], ![0, 1, -1, 1, 0], ![0, -1, 1, 0, 0],
        ![1, -1, 0, 0, 0]]
  | 10 => Matrix.of
      ![![-1, 2, -1, -1, 2], ![2, -1, 2, -1, -1], ![-1, 2, -1, 2, -1], ![-1, -1, 2, -1, 2],
        ![2, -1, -1, 2, -1]]
  | 11 => Matrix.of
      ![![0, 1, -1, 0, 0], ![1, -2, 1, -1, 1], ![-1, 1, 0, 0, 0], ![0, -1, 0, 0, 1],
        ![0, 1, 0, 1, -1]]
  | 12 => Matrix.of
      ![![0, 1, 0, -1, 0], ![1, -1, 1, 0, 0], ![0, 1, 0, 0, -1], ![-1, 0, 0, 0, 1],
        ![0, 0, -1, 1, 0]]
  | 13 => Matrix.of
      ![![-3, -1, 2, -1, 2], ![-1, -2, -1, 3, -1], ![2, -1, -3, -1, 2], ![-1, 3, -1, -2, -1],
        ![2, -1, 2, -1, -3]]
  | 14 => Matrix.of
      ![![0, 1, 0, -1, 0], ![1, -3, 1, 1, 1], ![0, 1, 0, 0, -1], ![-1, 1, 0, 0, 0],
        ![0, 1, -1, 0, 0]]

private def fig7Det : Fin 15 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -2
  | 3 => -1
  | 4 => -3
  | 5 => 0
  | 6 => -3
  | 7 => -1
  | 8 => -2
  | 9 => 1
  | 10 => 3
  | 11 => 1
  | 12 => 1
  | 13 => -5
  | 14 => 1

private lemma fig7InvWitness_mul_check :
    ∀ i : Fin 15, i ≠ 5 →
      fig7Det i ≠ 0 ∧
        fig7InvWitness i * (1 + (fig7Skeleton i).adjMatrix ℤ) =
          fig7Det i • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide

/-- Every Figure 7 skeleton other than `fig7Skeleton 5` (`P₅`) has full rank `5`. -/
theorem rank_one_add_adjMatrix_fig7Skeleton_of_ne_five {i : Fin 15} (hi : i ≠ 5) :
    (1 + (fig7Skeleton i).adjMatrix ℝ).rank = 5 := by
  obtain ⟨hd, hQ⟩ := fig7InvWitness_mul_check i hi
  simpa using rank_one_add_adjMatrix_eq_card_of_mul_eq (fig7Skeleton i) (fig7InvWitness i)
    (fig7Det i) hd hQ

/-- Exact rank of `I + A(fig7Skeleton i)` for every `i : Fin 15`. -/
theorem rank_one_add_adjMatrix_fig7Skeleton (i : Fin 15) :
    (1 + (fig7Skeleton i).adjMatrix ℝ).rank = if i = 5 then 4 else 5 := by
  by_cases hi : i = 5
  · subst hi; simp [rank_one_add_adjMatrix_fig7Skeleton_five]
  · simp [hi, rank_one_add_adjMatrix_fig7Skeleton_of_ne_five hi]

/-- If `skeletonStructure G ≃g fig7Skeleton i`, then `skeletonStructure G ≃g pathGraph 5` iff
`i = 5`. -/
theorem nonempty_skeletonStructure_iso_pathGraph_five_iff {V : Type*} (G : SimpleGraph V)
    {i : Fin 15} (h : Nonempty (skeletonStructure G ≃g fig7Skeleton i)) :
    Nonempty (skeletonStructure G ≃g pathGraph 5) ↔ i = 5 := by
  obtain ⟨e⟩ := h
  constructor
  · rintro ⟨ep⟩
    exact (fig7Skeleton_iso_eq (fig7SkeletonFiveIsoPathGraphFive.trans (ep.symm.trans e))).symm
  · rintro rfl
    exact ⟨e.trans fig7SkeletonFiveIsoPathGraphFive⟩

section Theorem55Fig7

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 5.5 (Figure 7, `P₅` exception)**: if `SΩ(Γ) ≃g P₅`, then `rank(I + A(Γ)) = 4`
and `Λ = 1`. -/
theorem rank_one_add_adjMatrix_eq_four_of_skeletonStructure_iso_pathGraph_five
    (hp : Nonempty (skeletonStructure G ≃g pathGraph 5)) :
    (1 + G.adjMatrix ℝ).rank = 4 ∧ skeletonDeficit G = 1 := by
  obtain ⟨e⟩ := hp
  have hcard : Fintype.card (Quotient (trueTwinSetoid G)) = 5 :=
    (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 5)
  have hr : (1 + G.adjMatrix ℝ).rank = 4 := by
    rw [rank_one_add_adjMatrix_eq_skeletonStructure G, rank_one_add_adjMatrix_eq_of_iso e,
      rank_one_add_adjMatrix_pathGraph_five]
  refine ⟨hr, ?_⟩
  rw [skeletonDeficit_eq_card_sub_rank G, hcard, hr]

/-- **Theorem 5.5 (Figure 7, generic case)**: if `SΩ(Γ) ≃g fig7Skeleton i` and
`¬ Nonempty (SΩ(Γ) ≃g P₅)`, then `rank(I + A(Γ)) = 5` and `Λ = 0`. -/
theorem rank_one_add_adjMatrix_eq_five_of_skeletonStructure_iso_fig7_not_pathGraph
    {i : Fin 15} (h : Nonempty (skeletonStructure G ≃g fig7Skeleton i))
    (hnp : ¬ Nonempty (skeletonStructure G ≃g pathGraph 5)) :
    (1 + G.adjMatrix ℝ).rank = 5 ∧ skeletonDeficit G = 0 := by
  obtain ⟨e⟩ := h
  have hi : i ≠ 5 :=
    fun heq ↦ hnp ((nonempty_skeletonStructure_iso_pathGraph_five_iff G ⟨e⟩).mpr heq)
  have hcard : Fintype.card (Quotient (trueTwinSetoid G)) = 5 :=
    (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 5)
  have hr : (1 + G.adjMatrix ℝ).rank = 5 := by
    rw [rank_one_add_adjMatrix_eq_skeletonStructure G, rank_one_add_adjMatrix_eq_of_iso e,
      rank_one_add_adjMatrix_fig7Skeleton_of_ne_five hi]
  refine ⟨hr, ?_⟩
  rw [skeletonDeficit_eq_card_sub_rank G, hcard, hr]

/-- **Theorem 5.5 (combined Figure 7 rank statement)**: if `SΩ(Γ)` is one of the `15` graphs in
Figure 7, then `rank(I + A(Γ)) = 4` (and `Λ = 1`) when `SΩ(Γ) ≃g P₅`, and `rank(I + A(Γ)) = 5`
(and `Λ = 0`) otherwise. -/
theorem rank_one_add_adjMatrix_of_skeletonStructure_iso_fig7Skeleton {i : Fin 15}
    (h : Nonempty (skeletonStructure G ≃g fig7Skeleton i)) :
    (Nonempty (skeletonStructure G ≃g pathGraph 5) →
      (1 + G.adjMatrix ℝ).rank = 4 ∧ skeletonDeficit G = 1) ∧
    (¬ Nonempty (skeletonStructure G ≃g pathGraph 5) →
      (1 + G.adjMatrix ℝ).rank = 5 ∧ skeletonDeficit G = 0) :=
  ⟨fun hp ↦ rank_one_add_adjMatrix_eq_four_of_skeletonStructure_iso_pathGraph_five G hp,
    fun hnp ↦ rank_one_add_adjMatrix_eq_five_of_skeletonStructure_iso_fig7_not_pathGraph
      G h hnp⟩

end Theorem55Fig7

end Figure7RanksAndTheorem55

/-! ### 4. The Omitted 16th 5-Vertex Skeleton (`SimpleGraph.houseGraph`) and Classification -/

section HouseGraphAndClassification

private lemma houseGraph_adj_equiv_check :
    ∀ u v : Fin 5, houseGraph.Adj u v →
      ¬ ∀ w : Fin 5, w ≠ u → w ≠ v → (houseGraph.Adj u w ↔ houseGraph.Adj v w) := by
  decide

/-- `houseGraph` has no two adjacent structurally equivalent vertices. -/
theorem houseGraph_not_structurallyEquiv_of_adj {u v : Fin 5} (hadj : houseGraph.Adj u v) :
    ¬ StructurallyEquiv houseGraph u v := by
  rw [structurallyEquiv_iff_forall_ne]
  exact houseGraph_adj_equiv_check u v hadj

/-- `houseGraph` is isomorphic to its own complete skeleton structure `skeletonStructure
houseGraph`. -/
def isoSkeletonStructureHouseGraph : houseGraph ≃g skeletonStructure houseGraph :=
  isoSkeletonStructureSelf houseGraph
    (fun _ _ hadj ↦ houseGraph_not_structurallyEquiv_of_adj hadj)

/-- `houseGraph` realizes the complete skeleton structure of a `5`-vertex graph. -/
theorem exists_skeletonStructure_iso_houseGraph :
    ∃ (W : Type) (Γ : SimpleGraph W), Nonempty (houseGraph ≃g skeletonStructure Γ) :=
  ⟨Fin 5, houseGraph, ⟨isoSkeletonStructureHouseGraph⟩⟩

private def houseInvWitness : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of
    ![![-1, 0, 2, 1, -1], ![0, 0, -1, 0, 1], ![2, -1, -3, -1, 2], ![1, 0, -1, 0, 0],
      ![-1, 1, 2, 0, -1]]

private lemma houseInvWitness_mul :
    houseInvWitness * (1 + houseGraph.adjMatrix ℤ) = (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide

/-- `I + A(houseGraph)` has full rank `5`. -/
theorem rank_one_add_adjMatrix_houseGraph :
    (1 + houseGraph.adjMatrix ℝ).rank = 5 := by
  simpa using rank_one_add_adjMatrix_eq_card_of_mul_eq houseGraph houseInvWitness 1 (by omega)
    (by simpa using houseInvWitness_mul)

/-- `houseGraph` has skeleton rank deficit `Λ = 0`. -/
theorem skeletonDeficit_houseGraph : skeletonDeficit houseGraph = 0 := by
  have hcard : Fintype.card (Quotient (trueTwinSetoid houseGraph)) = 5 :=
    (Fintype.card_congr isoSkeletonStructureHouseGraph.toEquiv.symm).trans (Fintype.card_fin 5)
  rw [skeletonDeficit_eq_card_sub_rank houseGraph, hcard, rank_one_add_adjMatrix_houseGraph]

private lemma houseGraph_fastDegCode_ne :
    ∀ i : Fin 15, i ≠ 13 →
      fastDegCode (fun u v ↦ decide (houseGraph.Adj u v)) ≠
        fastDegCode (fun u v ↦ decide ((fig7Skeleton i).Adj u v)) := by
  decide

private def fastDeg (adj : Fin 5 → Fin 5 → Bool) (u : Fin 5) : ℕ :=
  (if adj u 0 then 1 else 0) + (if adj u 1 then 1 else 0) + (if adj u 2 then 1 else 0) +
    (if adj u 3 then 1 else 0) + (if adj u 4 then 1 else 0)

private lemma degree_eq_fastDeg (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (u : Fin 5) :
    G.degree u = fastDeg (fun a b ↦ decide (G.Adj a b)) u := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnf : G.neighborFinset u = Finset.univ.filter (fun v ↦ G.Adj u v) := by
    ext v; simp [mem_neighborFinset]
  rw [hnf, Finset.card_filter, Fin.sum_univ_five]
  simp only [fastDeg, decide_eq_true_eq]

private lemma fig7Skeleton_thirteen_no_adj_deg_three :
    ∀ u v : Fin 5, (fig7Skeleton 13).Adj u v →
      fastDeg (fun a b ↦ decide ((fig7Skeleton 13).Adj a b)) u = 3 →
      fastDeg (fun a b ↦ decide ((fig7Skeleton 13).Adj a b)) v = 3 → False := by
  decide

private lemma houseGraph_adj_deg_three :
    houseGraph.Adj 0 4 ∧
      fastDeg (fun a b ↦ decide (houseGraph.Adj a b)) 0 = 3 ∧
      fastDeg (fun a b ↦ decide (houseGraph.Adj a b)) 4 = 3 := by
  decide

/-- `houseGraph` is not isomorphic to any of the `15` graphs in Figure 7 (even though it shares
the degree sequence `(2, 2, 2, 3, 3)` with `fig7Skeleton 13 = K_{2,3}`). -/
theorem houseGraph_not_iso_fig7Skeleton (i : Fin 15) :
    IsEmpty (houseGraph ≃g fig7Skeleton i) := by
  refine ⟨fun e ↦ ?_⟩
  by_cases hi : i = 13
  · subst hi
    obtain ⟨hadj, hd0, hd4⟩ := houseGraph_adj_deg_three
    have hadj' : (fig7Skeleton 13).Adj (e 0) (e 4) := e.map_rel_iff.mpr hadj
    have hd0' : fastDeg (fun a b ↦ decide ((fig7Skeleton 13).Adj a b)) (e 0) = 3 := by
      rw [← degree_eq_fastDeg, e.degree_eq 0, degree_eq_fastDeg]; exact hd0
    have hd4' : fastDeg (fun a b ↦ decide ((fig7Skeleton 13).Adj a b)) (e 4) = 3 := by
      rw [← degree_eq_fastDeg, e.degree_eq 4, degree_eq_fastDeg]; exact hd4
    exact fig7Skeleton_thirteen_no_adj_deg_three (e 0) (e 4) hadj' hd0' hd4'
  · have h := degCode_eq_of_iso e
    rw [degCode_eq_fastDegCode, degCode_eq_fastDegCode] at h
    exact houseGraph_fastDegCode_ne i hi h

/-- Concrete counterexample showing Figure 7 omits a `5`-vertex complete skeleton:
`skeletonStructure houseGraph` has `5` vertices yet is isomorphic to none of `fig7Skeleton i`. -/
theorem houseGraph_counterexample_fig7 :
    Fintype.card (Quotient (trueTwinSetoid houseGraph)) = 5 ∧
      ∀ i : Fin 15, IsEmpty (skeletonStructure houseGraph ≃g fig7Skeleton i) := by
  refine ⟨(Fintype.card_congr isoSkeletonStructureHouseGraph.toEquiv.symm).trans
      (Fintype.card_fin 5),
    fun i ↦ ⟨fun e ↦ (houseGraph_not_iso_fig7Skeleton i).false
      (isoSkeletonStructureHouseGraph.trans e)⟩⟩

/-! #### Computable Enumeration of All 1024 Simple Graphs on `Fin 5` -/

private def adjOfBools (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (u v : Fin 5) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 1, 0 => b0
  | 0, 2 | 2, 0 => b1
  | 0, 3 | 3, 0 => b2
  | 0, 4 | 4, 0 => b3
  | 1, 2 | 2, 1 => b4
  | 1, 3 | 3, 1 => b5
  | 1, 4 | 4, 1 => b6
  | 2, 3 | 3, 2 => b7
  | 2, 4 | 4, 2 => b8
  | 3, 4 | 4, 3 => b9
  | _, _ => false

private def hasAdjEquivBools (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  (b0 && (b1 == b4) && (b2 == b5) && (b3 == b6)) ||
  (b1 && (b0 == b4) && (b2 == b7) && (b3 == b8)) ||
  (b2 && (b0 == b5) && (b1 == b7) && (b3 == b9)) ||
  (b3 && (b0 == b6) && (b1 == b8) && (b2 == b9)) ||
  (b4 && (b0 == b1) && (b5 == b7) && (b6 == b8)) ||
  (b5 && (b0 == b2) && (b4 == b7) && (b6 == b9)) ||
  (b6 && (b0 == b3) && (b4 == b8) && (b5 == b9)) ||
  (b7 && (b1 == b2) && (b4 == b5) && (b8 == b9)) ||
  (b8 && (b1 == b3) && (b4 == b6) && (b7 == b9)) ||
  (b9 && (b2 == b3) && (b5 == b6) && (b7 == b8))

private def targetAdjNat (idx u v : ℕ) : Bool :=
  if h : idx < 15 then
    if hu : u < 5 then
      if hv : v < 5 then
        decide ((fig7Skeleton ⟨idx, h⟩).Adj ⟨u, hu⟩ ⟨v, hv⟩)
      else false
    else false
  else if idx == 15 then
    if hu : u < 5 then
      if hv : v < 5 then
        decide (houseGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩)
      else false
    else false
  else false

private def targetDegNat (idx u : ℕ) : ℕ :=
  (if targetAdjNat idx u 0 then 1 else 0) + (if targetAdjNat idx u 1 then 1 else 0) +
    (if targetAdjNat idx u 2 then 1 else 0) + (if targetAdjNat idx u 3 then 1 else 0) +
    (if targetAdjNat idx u 4 then 1 else 0)

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def findPerm5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let d0 := b2n b0 + b2n b1 + b2n b2 + b2n b3
  let d1 := b2n b0 + b2n b4 + b2n b5 + b2n b6
  let d2 := b2n b1 + b2n b4 + b2n b7 + b2n b8
  let d3 := b2n b2 + b2n b5 + b2n b7 + b2n b9
  let d4 := b2n b3 + b2n b6 + b2n b8 + b2n b9
  let sig := 10 ^ d0 + 10 ^ d1 + 10 ^ d2 + 10 ^ d3 + 10 ^ d4
  let has33 :=
    (b0 && d0 == 3 && d1 == 3) || (b1 && d0 == 3 && d2 == 3) ||
    (b2 && d0 == 3 && d3 == 3) || (b3 && d0 == 3 && d4 == 3) ||
    (b4 && d1 == 3 && d2 == 3) || (b5 && d1 == 3 && d3 == 3) ||
    (b6 && d1 == 3 && d4 == 3) || (b7 && d2 == 3 && d3 == 3) ||
    (b8 && d2 == 3 && d4 == 3) || (b9 && d3 == 3 && d4 == 3)
  let idxOpt : Option ℕ :=
    match sig with
    | 5 => some 0
    | 122 => some 1
    | 1031 => some 2
    | 221 => some 3
    | 401 => some 4
    | 320 => some 5
    | 10040 => some 6
    | 1130 => some 7
    | 1310 => some 8
    | 2120 => some 9
    | 500 => some 10
    | 11210 => some 11
    | 12200 => some 12
    | 2300 => some (if has33 then 15 else 13)
    | 14000 => some 14
    | _ => none
  match idxOpt with
  | none => none
  | some idx =>
    let xs : List ℕ := [0, 1, 2, 3, 4]
    xs.findSome? fun y0 ↦
      if d0 != targetDegNat idx y0 then none
      else xs.findSome? fun y1 ↦
        if y1 == y0 || d1 != targetDegNat idx y1 || b0 != targetAdjNat idx y0 y1 then none
        else xs.findSome? fun y2 ↦
          if y2 == y0 || y2 == y1 || d2 != targetDegNat idx y2 ||
              b1 != targetAdjNat idx y0 y2 || b4 != targetAdjNat idx y1 y2 then none
          else xs.findSome? fun y3 ↦
            if y3 == y0 || y3 == y1 || y3 == y2 || d3 != targetDegNat idx y3 ||
                b2 != targetAdjNat idx y0 y3 || b5 != targetAdjNat idx y1 y3 ||
                b7 != targetAdjNat idx y2 y3 then none
            else
              let y4 := 10 - y0 - y1 - y2 - y3
              if d4 == targetDegNat idx y4 &&
                  b3 == targetAdjNat idx y0 y4 && b6 == targetAdjNat idx y1 y4 &&
                  b8 == targetAdjNat idx y2 y4 && b9 == targetAdjNat idx y3 y4 then
                some (idx, y0, y1, y2, y3, y4)
              else none

private def isValidIsoWitness (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool)
    (idx y0 y1 y2 y3 y4 : ℕ) : Bool :=
  idx < 16 && y0 < 5 && y1 < 5 && y2 < 5 && y3 < 5 && y4 < 5 &&
  y0 != y1 && y0 != y2 && y0 != y3 && y0 != y4 &&
  y1 != y2 && y1 != y3 && y1 != y4 &&
  y2 != y3 && y2 != y4 &&
  y3 != y4 &&
  (b0 == targetAdjNat idx y0 y1) && (b1 == targetAdjNat idx y0 y2) &&
  (b2 == targetAdjNat idx y0 y3) && (b3 == targetAdjNat idx y0 y4) &&
  (b4 == targetAdjNat idx y1 y2) && (b5 == targetAdjNat idx y1 y3) &&
  (b6 == targetAdjNat idx y1 y4) && (b7 == targetAdjNat idx y2 y3) &&
  (b8 == targetAdjNat idx y2 y4) && (b9 == targetAdjNat idx y3 y4)

private def checkSkeletonMask (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  hasAdjEquivBools b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ||
    match findPerm5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 with
    | none => false
    | some (idx, y0, y1, y2, y3, y4) =>
        isValidIsoWitness b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 idx y0 y1 y2 y3 y4

private lemma all_five_vertex_skeletons_classified :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      checkSkeletonMask b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true := by
  decide

private lemma adjOfBools_eq_decide (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj] (u v : Fin 5) :
    adjOfBools (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3))
      (decide (H.Adj 0 4)) (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 1 4))
      (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 3 4)) u v =
      decide (H.Adj u v) := by
  fin_cases u <;> fin_cases v
  all_goals
    simp only [adjOfBools]
    first
    | exact (decide_eq_false (H.loopless.irrefl _)).symm
    | rfl
    | exact decide_eq_decide.mpr (H.adj_comm _ _)

private lemma hasAdjEquivBools_eq_false (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (h : ∀ u v : Fin 5, H.Adj u v → ¬ StructurallyEquiv H u v) :
    hasAdjEquivBools (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3))
      (decide (H.Adj 0 4)) (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 1 4))
      (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 3 4)) = false := by
  have noeq : ∀ u v : Fin 5, H.Adj u v →
      ¬ ∀ w : Fin 5, w ≠ u → w ≠ v → (H.Adj u w ↔ H.Adj v w) := fun u v hadj ↦
    structurallyEquiv_iff_forall_ne.not.mp (h u v hadj)
  by_contra htrue
  simp only [Bool.not_eq_false, hasAdjEquivBools, Bool.or_eq_true, Bool.and_eq_true, and_assoc,
    or_assoc, beq_iff_eq, decide_eq_decide, decide_eq_true_eq] at htrue
  rcases htrue with ⟨h01, h14, h25, h36⟩ | ⟨h02, h04, h27, h38⟩ | ⟨h03, h05, h17, h39⟩ |
      ⟨h04, h06, h18, h29⟩ | ⟨h12, h01, h57, h68⟩ | ⟨h13, h02, h47, h69⟩ |
      ⟨h14, h03, h48, h59⟩ | ⟨h23, h12, h45, h89⟩ | ⟨h24, h13, h46, h79⟩ |
      ⟨h34, h23, h56, h78⟩
  · refine noeq 0 1 h01 fun w h0 h1 ↦ ?_
    fin_cases w <;> dsimp at * <;>
      first | (exfalso; simp at *; done) | exact h14 | exact h25 | exact h36
  · refine noeq 0 2 h02 fun w h0 h2 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 2 1]; exact h04) | exact h27 | exact h38
  · refine noeq 0 3 h03 fun w h0 h3 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 3 1]; exact h05)
      | (rw [H.adj_comm 3 2]; exact h17) | exact h39
  · refine noeq 0 4 h04 fun w h0 h4 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 4 1]; exact h06)
      | (rw [H.adj_comm 4 2]; exact h18) | (rw [H.adj_comm 4 3]; exact h29)
  · refine noeq 1 2 h12 fun w h1 h2 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 1 0, H.adj_comm 2 0]; exact h01)
      | exact h57 | exact h68
  · refine noeq 1 3 h13 fun w h1 h3 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 1 0, H.adj_comm 3 0]; exact h02)
      | (rw [H.adj_comm 3 2]; exact h47) | exact h69
  · refine noeq 1 4 h14 fun w h1 h4 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 1 0, H.adj_comm 4 0]; exact h03)
      | (rw [H.adj_comm 4 2]; exact h48) | (rw [H.adj_comm 4 3]; exact h59)
  · refine noeq 2 3 h23 fun w h2 h3 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 2 0, H.adj_comm 3 0]; exact h12)
      | (rw [H.adj_comm 2 1, H.adj_comm 3 1]; exact h45) | exact h89
  · refine noeq 2 4 h24 fun w h2 h4 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 2 0, H.adj_comm 4 0]; exact h13)
      | (rw [H.adj_comm 2 1, H.adj_comm 4 1]; exact h46) | (rw [H.adj_comm 4 3]; exact h79)
  · refine noeq 3 4 h34 fun w h3 h4 ↦ ?_
    fin_cases w <;> dsimp at * <;> first
      | (exfalso; simp at *; done) | (rw [H.adj_comm 3 0, H.adj_comm 4 0]; exact h23)
      | (rw [H.adj_comm 3 1, H.adj_comm 4 1]; exact h56)
      | (rw [H.adj_comm 3 2, H.adj_comm 4 2]; exact h78)

private lemma targetAdjNat_symm (idx a b : ℕ) :
    targetAdjNat idx a b = targetAdjNat idx b a := by
  rcases lt_or_ge idx 15 with h15 | h15
  · by_cases ha : a < 5 <;> by_cases hb : b < 5 <;> simp [targetAdjNat, h15, ha, hb, adj_comm]
  · by_cases heq : idx = 15
    · subst heq
      by_cases ha : a < 5 <;> by_cases hb : b < 5 <;> simp [targetAdjNat, ha, hb, adj_comm]
    · simp [targetAdjNat, Nat.not_lt.mpr h15, heq]

private lemma targetAdjNat_self (idx a : ℕ) : targetAdjNat idx a a = false := by
  rcases lt_or_ge idx 15 with h15 | h15
  · by_cases ha : a < 5 <;> simp [targetAdjNat, h15, ha]
  · by_cases heq : idx = 15
    · subst heq; by_cases ha : a < 5 <;> simp [targetAdjNat, ha]
    · simp [targetAdjNat, Nat.not_lt.mpr h15, heq]

private lemma exists_iso_of_bools (H : SimpleGraph (Fin 5))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool)
    (hadj : ∀ u v : Fin 5,
      H.Adj u v ↔ adjOfBools b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 u v = true)
    (hno : hasAdjEquivBools b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = false) :
    (∃ i : Fin 15, Nonempty (H ≃g fig7Skeleton i)) ∨ Nonempty (H ≃g houseGraph) := by
  have hchk := all_five_vertex_skeletons_classified b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  simp only [checkSkeletonMask, hno, Bool.false_or] at hchk
  cases hfind : findPerm5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 with
  | none => simp [hfind] at hchk
  | some w =>
    rcases w with ⟨idx, y0, y1, y2, y3, y4⟩
    rw [hfind] at hchk
    simp only [isValidIsoWitness, Bool.and_eq_true, and_assoc, decide_eq_true_eq, bne_iff_ne,
      ne_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hidx, hy0, hy1, hy2, hy3, hy4,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      e01, e02, e03, e04, e12, e13, e14, e23, e24, e34⟩
    let f : Fin 5 → Fin 5
      | 0 => ⟨y0, hy0⟩
      | 1 => ⟨y1, hy1⟩
      | 2 => ⟨y2, hy2⟩
      | 3 => ⟨y3, hy3⟩
      | 4 => ⟨y4, hy4⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, Fin.ext_iff]
    let eqv : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hmatch : ∀ u v : Fin 5, H.Adj u v ↔ targetAdjNat idx (eqv u).1 (eqv v).1 = true := by
      intro u v
      rw [hadj u v]
      fin_cases u <;> fin_cases v
      all_goals
        simp only [eqv, Equiv.ofBijective_apply, f, adjOfBools, targetAdjNat_self,
          Bool.false_eq_true]
      · rw [e01]
      · rw [e02]
      · rw [e03]
      · rw [e04]
      · rw [e01, targetAdjNat_symm]
      · rw [e12]
      · rw [e13]
      · rw [e14]
      · rw [e02, targetAdjNat_symm]
      · rw [e12, targetAdjNat_symm]
      · rw [e23]
      · rw [e24]
      · rw [e03, targetAdjNat_symm]
      · rw [e13, targetAdjNat_symm]
      · rw [e23, targetAdjNat_symm]
      · rw [e34]
      · rw [e04, targetAdjNat_symm]
      · rw [e14, targetAdjNat_symm]
      · rw [e24, targetAdjNat_symm]
      · rw [e34, targetAdjNat_symm]
    rcases lt_or_ge idx 15 with h15 | h15
    · refine Or.inl ⟨⟨idx, h15⟩, ⟨⟨eqv, fun {u v} ↦ ?_⟩⟩⟩
      simpa [targetAdjNat, h15, (eqv u).isLt, (eqv v).isLt] using (hmatch u v).symm
    · have h15eq : idx = 15 := by omega
      subst h15eq
      refine Or.inr ⟨⟨eqv, fun {u v} ↦ ?_⟩⟩
      simpa [targetAdjNat, (eqv u).isLt, (eqv v).isLt] using (hmatch u v).symm

/-- **Complete classification of `5`-vertex complete skeletons**: every `5`-vertex simple graph
with no adjacent structurally equivalent vertices is isomorphic either to one of the `15` Figure 7
graphs (`fig7Skeleton i`) or to the omitted `16`th graph `houseGraph`. -/
theorem exists_fig7Skeleton_or_houseGraph_iso (H : SimpleGraph (Fin 5))
    (h : ∀ u v : Fin 5, H.Adj u v → ¬ StructurallyEquiv H u v) :
    (∃ i : Fin 15, Nonempty (H ≃g fig7Skeleton i)) ∨ Nonempty (H ≃g houseGraph) := by
  classical
  refine exists_iso_of_bools H (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3))
    (decide (H.Adj 0 4)) (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 1 4))
    (decide (H.Adj 2 3)) (decide (H.Adj 2 4)) (decide (H.Adj 3 4)) ?_
    (hasAdjEquivBools_eq_false H h)
  intro u v
  rw [adjOfBools_eq_decide, decide_eq_true_eq]

/-- Every complete skeleton structure on `5` vertices is isomorphic to either one of the `15`
Figure 7 graphs or `houseGraph`. -/
theorem exists_skeletonStructure_iso_fig7Skeleton_or_houseGraph {V : Type*} (G : SimpleGraph V)
    [Fintype (Quotient (trueTwinSetoid G))]
    (hcard : Fintype.card (Quotient (trueTwinSetoid G)) = 5) :
    (∃ i : Fin 15, Nonempty (skeletonStructure G ≃g fig7Skeleton i)) ∨
      Nonempty (skeletonStructure G ≃g houseGraph) := by
  let e₀ : Fin 5 ≃ Quotient (trueTwinSetoid G) := (Fintype.equivFinOfCardEq hcard).symm
  let H : SimpleGraph (Fin 5) := (skeletonStructure G).comap e₀
  let eIso : H ≃g skeletonStructure G := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  have hno : ∀ u v : Fin 5, H.Adj u v → ¬ StructurallyEquiv H u v := fun u v hadj heq ↦
    not_structurallyEquiv_of_skeletonStructure_adj (eIso.map_rel_iff.mpr hadj)
      ((iso_structurallyEquiv_iff eIso).mp heq)
  exact (exists_fig7Skeleton_or_houseGraph_iso H hno).elim
    (fun ⟨i, ⟨eH⟩⟩ ↦ Or.inl ⟨i, ⟨eIso.symm.trans eH⟩⟩)
    (fun ⟨eH⟩ ↦ Or.inr ⟨eIso.symm.trans eH⟩)

/-- **Theorem 5.5 (repaired full `5`-vertex characterization)**: for every finite simple graph `G`
whose complete skeleton has `5` vertices (`|V(SΩ(Γ))| = 5`, including `SΩ(Γ) ≃g houseGraph`),
`rank(I + A(Γ)) = 4` (`Λ = 1`, `-1`-multiplicity `|V(Γ)| - 4`) when `SΩ(Γ) ≃g P₅`, and
`rank(I + A(Γ)) = 5` (`Λ = 0`, `-1`-multiplicity `|V(Γ)| - 5`) otherwise. -/
theorem rank_one_add_adjMatrix_of_card_skeletonStructure_eq_five {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card (Quotient (trueTwinSetoid G)) = 5) :
    (Nonempty (skeletonStructure G ≃g pathGraph 5) →
      (1 + G.adjMatrix ℝ).rank = 4 ∧ skeletonDeficit G = 1 ∧
        G.eigenvalueMultiplicity (-1) = Fintype.card V - 4) ∧
    (¬ Nonempty (skeletonStructure G ≃g pathGraph 5) →
      (1 + G.adjMatrix ℝ).rank = 5 ∧ skeletonDeficit G = 0 ∧
        G.eigenvalueMultiplicity (-1) = Fintype.card V - 5) := by
  refine ⟨fun hp ↦ ?_, fun hnp ↦ ?_⟩
  · obtain ⟨hr, hd⟩ := rank_one_add_adjMatrix_eq_four_of_skeletonStructure_iso_pathGraph_five G hp
    refine ⟨hr, hd, ?_⟩
    rw [eigenvalueMultiplicity_neg_one_eq_card_sub_rank G, hr]
  · have hr : (1 + G.adjMatrix ℝ).rank = 5 := by
      rcases exists_skeletonStructure_iso_fig7Skeleton_or_houseGraph G hcard with ⟨i, h⟩ | ⟨eh⟩
      · exact (rank_one_add_adjMatrix_eq_five_of_skeletonStructure_iso_fig7_not_pathGraph
          G h hnp).1
      · obtain ⟨e⟩ := eh
        rw [rank_one_add_adjMatrix_eq_skeletonStructure G, rank_one_add_adjMatrix_eq_of_iso e,
          rank_one_add_adjMatrix_houseGraph]
    refine ⟨hr, ?_, ?_⟩
    · rw [skeletonDeficit_eq_card_sub_rank G, hcard, hr]
    · rw [eigenvalueMultiplicity_neg_one_eq_card_sub_rank G, hr]

/-- **Theorem 5.5 (equivalence form)**: when `|V(SΩ(Γ))| = 5`, `rank(I + A(Γ)) = 4` iff
`SΩ(Γ) ≃g P₅` (and otherwise `rank(I + A(Γ)) = 5`). -/
theorem rank_one_add_adjMatrix_eq_four_iff_of_card_skeletonStructure_eq_five {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card (Quotient (trueTwinSetoid G)) = 5) :
    (1 + G.adjMatrix ℝ).rank = 4 ↔ Nonempty (skeletonStructure G ≃g pathGraph 5) := by
  have h5 := rank_one_add_adjMatrix_of_card_skeletonStructure_eq_five G hcard
  refine ⟨fun hr ↦ by_contra fun hnp ↦ by have h5' := (h5.2 hnp).1; omega, fun hp ↦ (h5.1 hp).1⟩

end HouseGraphAndClassification

end Papers.arxiv_2011_11839
