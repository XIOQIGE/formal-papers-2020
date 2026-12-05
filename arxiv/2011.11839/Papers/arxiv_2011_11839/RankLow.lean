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
public import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Low-Rank Spectral Classifications (`rank(I + A) ≤ 4`) and Complete Skeletons

This module formalizes Section 5 (part 1: Theorems 5.1–5.4, Theorems 5.1'–5.3', and Figures 4–6)
of Jonathan Higgins, *"Structural Equivalence in Graphs and Complete Skeletons"*
(`arXiv:2011.11839`), under standard Lean axioms:

1. **Graph constructors & Figure 4 skeletons**: `completeMinusCompleteBipartite` (`K_n \ K_{l,m}`),
   `SimpleGraph.starGraph (0 : Fin 4)` (`K_{1,3}`), `isolatedPlusPathThreeGraph` (`K_1 + P_3`), and
   `cycleGraphFourIsoCompleteBipartite : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)`.
2. **Rank 1–3 classifications (Theorems 5.1–5.3 and 5.1'–5.3')**: classifying every finite simple
   graph `G` with `(1 + G.adjMatrix ℝ).rank = r` (`r = 1, 2, 3`), both in vertex-level clique /
   complete-minus-bipartite form and in complete-skeleton form `skeletonStructure G`.
3. **Rank 4 complete skeletons (Figure 4 & Theorem 5.4)**: classification `IsFig4Skeleton` of all
   4-vertex complete skeleton structures (`isCompleteSkeletonStructure_fin4_iff`), together with
   Theorem 5.4 (`rank(I + A(Γ)) = 4` and `eigenvalueMultiplicity (-1) = |V(Γ)| - 4`).
4. **Disconnected & connected rank-4 witnesses (Figures 5–6)**: `fig5Disconn1`, `fig5Disconn2`,
   and `fig6Conn1` through `fig6Conn6`, proving their exact complete skeleton structures,
   `rank(I + A) = 4`, connectedness (for Figure 6), and `-1` eigenvalue multiplicities.
-/

@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph Matrix

/-! ### 1. Complete-Minus-Bipartite and Figure 4 Base Graphs -/

section BaseGraphs

/-- The graph `K_{l+c+m} \ K_{l,m}` on `Fin l ⊕ Fin c ⊕ Fin m`: all pairs of distinct vertices
are adjacent except pairs with one vertex in `Fin l` and the other in `Fin m`. -/
def completeMinusCompleteBipartite (l c m : ℕ) : SimpleGraph (Fin l ⊕ Fin c ⊕ Fin m) where
  Adj u v := u ≠ v ∧ match u, v with
    | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => False
    | _, _ => True
  symm.symm u v h := by
    refine ⟨h.1.symm, ?_⟩
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> exact h.2
  loopless.irrefl _ h := h.1 rfl

theorem completeMinusCompleteBipartite_def (l c m : ℕ) :
    (completeMinusCompleteBipartite l c m).Adj = fun u v ↦ u ≠ v ∧ match u, v with
      | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => False
      | _, _ => True := rfl

instance instDecidableRelCompleteMinusCompleteBipartiteAdj (l c m : ℕ) :
    DecidableRel (completeMinusCompleteBipartite l c m).Adj := fun u v ↦ by
  dsimp only [completeMinusCompleteBipartite]
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> exact inferInstance

@[simp] theorem completeMinusCompleteBipartite_adj_inl_inl {l c m : ℕ} {a b : Fin l} :
    (completeMinusCompleteBipartite l c m).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  simp [completeMinusCompleteBipartite]
@[simp] theorem completeMinusCompleteBipartite_adj_inl_inr_inl {l c m : ℕ} (a : Fin l)
    (b : Fin c) : (completeMinusCompleteBipartite l c m).Adj (.inl a) (.inr (.inl b)) :=
  ⟨Sum.inl_ne_inr, trivial⟩
@[simp] theorem completeMinusCompleteBipartite_adj_inl_inr_inr {l c m : ℕ} (a : Fin l)
    (b : Fin m) : ¬ (completeMinusCompleteBipartite l c m).Adj (.inl a) (.inr (.inr b)) :=
  fun h ↦ h.2
@[simp] theorem completeMinusCompleteBipartite_adj_inr_inl_inl {l c m : ℕ} (b : Fin c)
    (a : Fin l) : (completeMinusCompleteBipartite l c m).Adj (.inr (.inl b)) (.inl a) :=
  ⟨Sum.inr_ne_inl, trivial⟩
@[simp] theorem completeMinusCompleteBipartite_adj_inr_inl_inr_inl {l c m : ℕ} {a b : Fin c} :
    (completeMinusCompleteBipartite l c m).Adj (.inr (.inl a)) (.inr (.inl b)) ↔ a ≠ b := by
  simp [completeMinusCompleteBipartite]
@[simp] theorem completeMinusCompleteBipartite_adj_inr_inl_inr_inr {l c m : ℕ} (a : Fin c)
    (b : Fin m) : (completeMinusCompleteBipartite l c m).Adj (.inr (.inl a)) (.inr (.inr b)) :=
  ⟨fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h), trivial⟩
@[simp] theorem completeMinusCompleteBipartite_adj_inr_inr_inl {l c m : ℕ} (b : Fin m)
    (a : Fin l) : ¬ (completeMinusCompleteBipartite l c m).Adj (.inr (.inr b)) (.inl a) :=
  fun h ↦ h.2
@[simp] theorem completeMinusCompleteBipartite_adj_inr_inr_inr_inl {l c m : ℕ} (b : Fin m)
    (a : Fin c) : (completeMinusCompleteBipartite l c m).Adj (.inr (.inr b)) (.inr (.inl a)) :=
  ⟨fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h), trivial⟩
@[simp] theorem completeMinusCompleteBipartite_adj_inr_inr_inr_inr {l c m : ℕ} {a b : Fin m} :
    (completeMinusCompleteBipartite l c m).Adj (.inr (.inr a)) (.inr (.inr b)) ↔ a ≠ b := by
  simp [completeMinusCompleteBipartite]

private lemma mkSkeletonIsoOfCliqueBlock {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (block : V → W) (hsurj : Function.Surjective block)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ≠ v ∧ block u = block v) ∨ K.Adj (block u) (block v))
    (hK : ∀ i j : W, K.Adj i j → ¬ StructurallyEquiv K i j) :
    Nonempty (skeletonStructure G ≃g K) := by
  let P : W → Set V := fun i ↦ {v : V | block v = i}
  have hP : IsCliqueModularPartition G P := by
    refine ⟨⟨fun i ↦ hsurj i, fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦
        hij (hvi.symm.trans hvj), ?_, fun i x hx u v hu hv ↦ ?_⟩, fun i u hu v hv huv ↦ ?_⟩
    · ext v; simp [P]
    · have hbxi : block x ≠ i := hx; have hbu : block u = i := hu; have hbv : block v = i := hv
      rw [hadj x u, hadj x v]; simp [hbxi, hbu, hbv]
    · exact (hadj u v).mpr (Or.inl ⟨huv, hu.trans hv.symm⟩)
  let eQ : G.modularQuotient P ≃g K :=
    { toEquiv := Equiv.refl W
      map_rel_iff' {i j} := by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · obtain ⟨u, hu⟩ := hP.1.nonempty i; obtain ⟨v, hv⟩ := hP.1.nonempty j
          change K.Adj i j ↔ (G.modularQuotient P).Adj i j
          rw [hP.1.modularQuotient_adj_iff_forall hij]
          refine ⟨fun h a ha b hb ↦ ?_, fun h ↦ ?_⟩
          · have hba : block a = i := ha; have hbb : block b = j := hb
            exact (hadj a b).mpr (Or.inr (hba ▸ hbb ▸ h))
          · have hk := ((hadj u v).mp (h u hu v hv)).resolve_left
              fun ⟨_, hbuv⟩ ↦ hij (hu.symm.trans (hbuv.trans hv))
            have hbu : block u = i := hu; have hbv : block v = j := hv
            exact hbu ▸ hbv ▸ hk }
  have hnc : ∀ i j : W, ¬ CanConflate (G.modularQuotient P) i j := by
    rintro i j ⟨_, hadjq, heq⟩
    exact hK i j (eQ.map_rel_iff.mpr hadjq) ((iso_structurallyEquiv_iff eQ).mp heq)
  obtain ⟨e, _⟩ := hP.not_canConflate_iff.mp hnc
  exact ⟨e.symm.trans eQ⟩

private lemma connected_of_cliqueBlock {V W : Type*} [Nonempty V] {G : SimpleGraph V}
    {K : SimpleGraph W} (block : V → W) (hsurj : Function.Surjective block)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ≠ v ∧ block u = block v) ∨ K.Adj (block u) (block v))
    (hK : K.Connected) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hwalk : ∀ {i j : W} (p : K.Walk i j) (x y : V),
      block x = i → block y = j → G.Reachable x y := by
    intro i j p
    induction p with
    | nil =>
      intro x y hx hy
      rcases eq_or_ne x y with rfl | hne
      · rfl
      · exact Adj.reachable ((hadj x y).mpr (Or.inl ⟨hne, hx.trans hy.symm⟩))
    | @cons i k j hik _ ih =>
      intro x y hx hy; obtain ⟨w, hw⟩ := hsurj k
      exact (Adj.reachable ((hadj x w).mpr (Or.inr (hx ▸ hw ▸ hik)))).trans (ih w y hw hy)
  obtain ⟨p⟩ := hK (block u) (block v)
  exact hwalk p u v rfl rfl

/-- For `1 ≤ l, c, m`, the complete skeleton structure of `K_{l+c+m} \ K_{l,m}` is `P_3`. -/
theorem skeletonStructure_completeMinusCompleteBipartite (l c m : ℕ)
    (hl : 1 ≤ l) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    Nonempty (skeletonStructure (completeMinusCompleteBipartite l c m) ≃g pathGraph 3) := by
  let block : Fin l ⊕ Fin c ⊕ Fin m → Fin 3
    | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
  have hsurj : Function.Surjective block := fun i ↦ by
    fin_cases i
    · exact ⟨.inl ⟨0, hl⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨0, hc⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨0, hm⟩), rfl⟩
  have hadj : ∀ u v, (completeMinusCompleteBipartite l c m).Adj u v ↔
      (u ≠ v ∧ block u = block v) ∨ (pathGraph 3).Adj (block u) (block v) := fun u v ↦ by
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp [block, pathGraph_adj]
  exact mkSkeletonIsoOfCliqueBlock block hsurj hadj (by decide)

/-- The disjoint union `K_1 + P_3` on `Fin 4`: vertex `0` is isolated and `1 - 2 - 3` is a
3-vertex path. -/
def isolatedPlusPathThreeGraph : SimpleGraph (Fin 4) where
  Adj u v := (u ≠ 0 ∧ v ≠ 0) ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm.symm _ _ h := ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  loopless.irrefl _ h := by omega

theorem isolatedPlusPathThreeGraph_def :
    isolatedPlusPathThreeGraph.Adj = fun u v : Fin 4 ↦
      (u ≠ 0 ∧ v ≠ 0) ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := rfl

@[simp, grind =] theorem isolatedPlusPathThreeGraph_adj {u v : Fin 4} :
    isolatedPlusPathThreeGraph.Adj u v ↔
      (u ≠ 0 ∧ v ≠ 0) ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := Iff.rfl

instance instDecidableRelIsolatedPlusPathThreeGraphAdj :
    DecidableRel isolatedPlusPathThreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u ≠ 0 ∧ v ≠ 0) ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)))

/-- Isomorphism `isolatedPlusPathThreeGraph ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g pathGraph 3`. -/
def isolatedPlusPathThreeGraphIsoSum :
    isolatedPlusPathThreeGraph ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g pathGraph 3 where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1 | 3 => .inr 2
  invFun | .inl _ => 0 | .inr 0 => 1 | .inr 1 => 2 | .inr 2 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with a | a <;> fin_cases a <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- Explicit isomorphism `cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)`
(`C_4 ≃g K_{2,2}`). -/
def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
  invFun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1 | .inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with a | a <;> fin_cases a <;> rfl
  map_rel_iff' {u v} := by
    rw [completeBipartiteGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

theorem nonempty_cycleGraph_four_iso_completeBipartite :
    Nonempty (cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)) :=
  ⟨cycleGraphFourIsoCompleteBipartite⟩

end BaseGraphs

/-! ### 2. Low-Rank Spectral Classifications (`rank(I + A) = 1, 2, 3`) -/

section LowRankClassification

/-- Graph isomorphisms preserve `rank(1 + G.adjMatrix ℝ)`. -/
theorem rank_one_add_adjMatrix_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (1 + G.adjMatrix ℝ).rank = (1 + H.adjMatrix ℝ).rank := by
  have h1 : 1 + G.adjMatrix ℝ = (1 + H.adjMatrix ℝ).submatrix e e := by
    ext u v; simp [Matrix.one_apply, e.injective.eq_iff, e.map_adj_iff]
  have h2 : 1 + H.adjMatrix ℝ = (1 + G.adjMatrix ℝ).submatrix e.symm e.symm := by
    ext u v; simp [Matrix.one_apply, e.symm.injective.eq_iff, e.symm.map_adj_iff]
  exact le_antisymm (h1 ▸ Matrix.rank_submatrix_le _ _ _) (h2 ▸ Matrix.rank_submatrix_le _ _ _)

/-- If `1 + H.adjMatrix ℤ` has nonzero integer determinant on `Fin r`, then
`(1 + H.adjMatrix ℝ).rank = r`. -/
theorem rank_one_add_adjMatrix_eq_card_of_int_det_ne_zero {r : ℕ} (H : SimpleGraph (Fin r))
    [DecidableRel H.Adj] (hdet : (1 + H.adjMatrix ℤ).det ≠ 0) :
    (1 + H.adjMatrix ℝ).rank = r := by
  let M : Matrix (Fin r) (Fin r) ℝ := 1 + H.adjMatrix ℝ
  have hmap : M = (1 + H.adjMatrix ℤ).map (Int.castRingHom ℝ) := by
    ext i j; simp [M, Matrix.one_apply, adjMatrix_apply]
  have hdetR : IsUnit M.det := by
    rw [hmap, show ((1 + H.adjMatrix ℤ).map (Int.castRingHom ℝ)).det =
        ((1 + H.adjMatrix ℤ).det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) _).symm]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hdet)
  refine le_antisymm (by simpa using M.rank_le_card_width) ?_
  calc r = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by simp
    _ = (M * M⁻¹).rank := by rw [Matrix.mul_nonsing_inv _ hdetR]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _

private lemma one_add_adjMatrix_apply_eq_one_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (1 + G.adjMatrix ℝ) x y = 1 ↔ x = y ∨ G.Adj x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : G.Adj x y <;> simp [hxy, hadj]

private lemma rank_basis_factorization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : (1 + G.adjMatrix ℝ).rank = r) :
    ∃ S : Fin r ↪ V,
      let H := G.comap S; let Bℤ := 1 + H.adjMatrix ℤ
      Bℤ.det ≠ 0 ∧
      (1 + G.adjMatrix ℝ).submatrix id S *
        (((1 + G.adjMatrix ℝ).submatrix S S)⁻¹ * (1 + G.adjMatrix ℝ).submatrix S id) =
        1 + G.adjMatrix ℝ ∧
      ∀ x : V,
        let w : Fin r → ℤ := fun i ↦ if x = S i ∨ G.Adj x (S i) then 1 else 0
        w ⬝ᵥ (Bℤ.adjugate *ᵥ w) = Bℤ.det := by
  classical
  let M : Matrix V V ℝ := 1 + G.adjMatrix ℝ
  obtain ⟨S₀, hS₀⟩ := Matrix.exists_row_basis_submatrix M
  let e : Fin r ≃ Fin M.rank := finCongr hr.symm
  let S : Fin r ↪ V := e.toEmbedding.trans S₀
  have hS_rank : (M.submatrix S id).rank = M.rank := by
    refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
    have hsub : M.submatrix S₀ id = (M.submatrix S id).submatrix e.symm id := by
      ext i j; simp [S]
    rw [← hS₀, hsub]; exact Matrix.rank_submatrix_le _ _ _
  have hMsym : Mᵀ = M := by
    simp [M, Matrix.transpose_add, Matrix.transpose_one, G.transpose_adjMatrix]
  have hT_rank : (M.submatrix id S).rank = M.rank := by
    rw [← Matrix.rank_transpose, Matrix.transpose_submatrix, hMsym, hS_rank]
  have hr_card : Fintype.card (Fin r) = M.rank := (Fintype.card_fin r).trans hr.symm
  have hdet : IsUnit (M.submatrix S S).det :=
    Matrix.isUnit_det_submatrix_of_rank_eq hr_card hS_rank hT_rank
  have hfac := Matrix.submatrix_col_mul_inv_mul_submatrix_eq hr_card hdet
  let H : SimpleGraph (Fin r) := G.comap S
  let Bℤ : Matrix (Fin r) (Fin r) ℤ := 1 + H.adjMatrix ℤ
  have hBmap : M.submatrix S S = Bℤ.map (Int.castRingHom ℝ) := by
    ext i j; simp [M, Bℤ, H, Matrix.one_apply, S.injective.eq_iff, adjMatrix_apply]
  have hdetCast : (M.submatrix S S).det = (Bℤ.det : ℝ) := by
    rw [hBmap]; exact (RingHom.map_det (Int.castRingHom ℝ) Bℤ).symm
  have hBdet : Bℤ.det ≠ 0 := fun h0 ↦ hdet.ne_zero (by rw [hdetCast, h0]; simp)
  refine ⟨S, hBdet, hfac, fun x ↦ ?_⟩
  let w : Fin r → ℤ := fun i ↦ if x = S i ∨ G.Adj x (S i) then 1 else 0
  let u : Fin r → ℝ := fun i ↦ (w i : ℝ)
  have hu_eq_row : ∀ i : Fin r, M x (S i) = u i := fun i ↦ by
    by_cases h1 : x = S i
    · subst h1; simp [M, u, w]
    · by_cases h2 : G.Adj x (S i) <;> simp [M, u, w, h1, h2]
  have hu_eq_col : ∀ i : Fin r, M (S i) x = u i := fun i ↦ by
    rw [← hu_eq_row i]; change Mᵀ x (S i) = M x (S i); rw [hMsym]
  have hxx : (M.submatrix id S * ((M.submatrix S S)⁻¹ * M.submatrix S id)) x x = 1 := by
    rw [hfac]; simp [M]
  have hquad : u ⬝ᵥ ((M.submatrix S S)⁻¹ *ᵥ u) = 1 := by
    calc u ⬝ᵥ ((M.submatrix S S)⁻¹ *ᵥ u)
        = ∑ i, M x (S i) * ∑ j, (M.submatrix S S)⁻¹ i j * M (S j) x := by
            simp [dotProduct, Matrix.mulVec, hu_eq_row, hu_eq_col]
      _ = (M.submatrix id S * ((M.submatrix S S)⁻¹ * M.submatrix S id)) x x := by
            simp [Matrix.mul_apply, Finset.mul_sum]
      _ = 1 := hxx
  have hdet_inv : (M.submatrix S S).det • (M.submatrix S S)⁻¹ = (M.submatrix S S).adjugate := by
    rw [Matrix.nonsing_inv_apply _ hdet, smul_smul, IsUnit.mul_val_inv, one_smul]
  have hquad_det : u ⬝ᵥ ((M.submatrix S S).adjugate *ᵥ u) = (M.submatrix S S).det := by
    calc u ⬝ᵥ ((M.submatrix S S).adjugate *ᵥ u)
        = u ⬝ᵥ (((M.submatrix S S).det • (M.submatrix S S)⁻¹) *ᵥ u) := by rw [hdet_inv]
      _ = (M.submatrix S S).det * (u ⬝ᵥ ((M.submatrix S S)⁻¹ *ᵥ u)) := by
            simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = (M.submatrix S S).det := by rw [hquad, mul_one]
  have hAdjMap : (M.submatrix S S).adjugate = Bℤ.adjugate.map (Int.castRingHom ℝ) := by
    rw [hBmap]; exact (RingHom.map_adjugate (Int.castRingHom ℝ) Bℤ).symm
  exact Int.cast_injective <| by
    rw [← hdetCast, ← hquad_det, hAdjMap]
    simp [dotProduct, Matrix.mulVec, u, w, Bℤ, H, Finset.mul_sum, ite_mul, mul_ite]

private lemma skeletonStructure_iso_of_row_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (S : Fin r ↪ V)
    (hBdet : (1 + (G.comap S).adjMatrix ℤ).det ≠ 0)
    (hfac : (1 + G.adjMatrix ℝ).submatrix id S *
      (((1 + G.adjMatrix ℝ).submatrix S S)⁻¹ * (1 + G.adjMatrix ℝ).submatrix S id) =
      1 + G.adjMatrix ℝ)
    (hrow : ∀ x : V, ∃ i : Fin r,
      (fun k : Fin r ↦ if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0) =
        (1 + (G.comap S).adjMatrix ℤ) i) :
    Nonempty (skeletonStructure G ≃g G.comap S) := by
  classical
  let M : Matrix V V ℝ := 1 + G.adjMatrix ℝ
  let H : SimpleGraph (Fin r) := G.comap S
  let Bℤ : Matrix (Fin r) (Fin r) ℤ := 1 + H.adjMatrix ℤ
  have htw : ∀ x : V, ∃ i : Fin r, TrueTwin G x (S i) := by
    intro x; obtain ⟨i, hi⟩ := hrow x
    have hM_row : ∀ k : Fin r, M x (S k) = M (S i) (S k) := fun k ↦ by
      have hkR : ((if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0 : ℤ) : ℝ) =
          ((Bℤ i k : ℤ) : ℝ) := congrArg Int.cast (congrFun hi k)
      have hL : M x (S k) = ((if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        by_cases h1 : x = S k
        · subst h1; simp [M]
        · by_cases h2 : G.Adj x (S k) <;> simp [M, h1, h2]
      have hR : M (S i) (S k) = ((Bℤ i k : ℤ) : ℝ) := by
        simp [M, Bℤ, H, Matrix.one_apply, S.injective.eq_iff, adjMatrix_apply]
      rw [hL, hR, hkR]
    have hM_all : ∀ y : V, M x y = M (S i) y := fun y ↦ by
      calc M x y = (M.submatrix id S * ((M.submatrix S S)⁻¹ * M.submatrix S id)) x y := by
            rw [hfac]
        _ = ∑ k, M x (S k) * ((M.submatrix S S)⁻¹ * M.submatrix S id) k y := by
            simp [Matrix.mul_apply]
        _ = ∑ k, M (S i) (S k) * ((M.submatrix S S)⁻¹ * M.submatrix S id) k y := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hM_row k]
        _ = (M.submatrix id S * ((M.submatrix S S)⁻¹ * M.submatrix S id)) (S i) y := by
            simp [Matrix.mul_apply]
        _ = M (S i) y := by rw [hfac]
    refine ⟨i, trueTwin_iff_closedNeighbor.mpr fun y ↦ ?_⟩
    have h1 := one_add_adjMatrix_apply_eq_one_iff G x y
    have h2 := one_add_adjMatrix_apply_eq_one_iff G (S i) y
    change M x y = 1 ↔ x = y ∨ G.Adj x y at h1
    rw [hM_all y] at h1
    simpa only [eq_comm] using h1.symm.trans h2
  let f : Fin r → Quotient (trueTwinSetoid G) := fun i ↦ Quotient.mk (trueTwinSetoid G) (S i)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have htwij : TrueTwin G (S i) (S j) := Quotient.exact hij
    have hrow_eq : Bℤ i = Bℤ j := funext fun k ↦ by
      have hcn := trueTwin_iff_closedNeighbor.mp htwij (S k)
      have hik : (S k = S i ∨ G.Adj (S i) (S k)) ↔ (i = k ∨ H.Adj i k) := by
        simp [S.injective.eq_iff, eq_comm, H]
      have hjk : (S k = S j ∨ G.Adj (S j) (S k)) ↔ (j = k ∨ H.Adj j k) := by
        simp [S.injective.eq_iff, eq_comm, H]
      have h1 : (i = k ∨ H.Adj i k) ↔ (j = k ∨ H.Adj j k) := hik.symm.trans (hcn.trans hjk)
      by_cases hki : i = k <;> by_cases hkj : j = k
      · subst hki; exact (hne hkj.symm).elim
      · simp [Bℤ, hki, hkj, (h1.mp (Or.inl hki)).resolve_left hkj]
      · simp [Bℤ, hki, hkj, (h1.mpr (Or.inl hkj)).resolve_left hki]
      · by_cases hai : H.Adj i k
        · simp [Bℤ, hki, hkj, hai, (h1.mp (Or.inr hai)).resolve_left hkj]
        · have hnaj : ¬ H.Adj j k := fun haj ↦ hai ((h1.mpr (Or.inr haj)).resolve_left hki)
          simp [Bℤ, hki, hkj, hai, hnaj]
    exact hBdet (Matrix.det_zero_of_row_eq hne hrow_eq)
  have hf_surj : Function.Surjective f := fun q ↦ Quotient.inductionOn q fun x ↦ by
    obtain ⟨i, hi⟩ := htw x; exact ⟨i, Quotient.sound (trueTwin_symm hi)⟩
  let e : H ≃g skeletonStructure G :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' {i j} := by
        change (skeletonStructure G).Adj (f i) (f j) ↔ H.Adj i j
        rw [skeletonStructure_adj_mk]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · have hntw : ¬ TrueTwin G (S i) (S j) := fun h ↦ hij (hf_inj (Quotient.sound h))
          exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hntw, hadj⟩⟩ }
  exact ⟨e.symm⟩

private lemma exists_clique_sizes_of_skeletonStructure_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} {Q : SimpleGraph (Fin r)} (e : skeletonStructure G ≃g Q) :
    ∃ k : Fin r → ℕ, (∀ i, 1 ≤ k i) ∧ (∑ i, k i = Fintype.card V) ∧
      Nonempty (G ≃g Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (k i))))) := by
  classical
  let k : Fin r → ℕ := fun i ↦ Fintype.card (trueTwinPartition G (e.symm i))
  have hk_pos : ∀ i, 1 ≤ k i := fun i ↦ by
    obtain ⟨v, hv⟩ := (isModularPartition_trueTwinPartition G).nonempty (e.symm i)
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  let eFib (i : Fin r) :
      (⊤ : SimpleGraph (trueTwinPartition G (e.symm i))) ≃g (⊤ : SimpleGraph (Fin (k i))) :=
    let eqi := Fintype.equivFin (trueTwinPartition G (e.symm i))
    ⟨eqi, fun {x y} ↦ by simp [eqi.injective.ne_iff]⟩
  have hsub_heq : ∀ {a b : Quotient (trueTwinSetoid G)} (hab : a = b) (x : V)
      (ha : x ∈ trueTwinPartition G a) (hb : x ∈ trueTwinPartition G b),
      (⟨x, ha⟩ : trueTwinPartition G a) ≍ (⟨x, hb⟩ : trueTwinPartition G b) := by
    rintro a _ rfl x ha hb; rfl
  have hfin_heq : ∀ {i j : Fin r} (hij : i = j)
      (x : trueTwinPartition G (e.symm i)) (y : trueTwinPartition G (e.symm j)),
      x.1 = y.1 → eFib i x ≍ eFib j y := by
    rintro i _ rfl ⟨x, hx⟩ ⟨y, hy⟩ hxy; cases hxy; rfl
  let isoSubst :
      (skeletonStructure G).subst (fun c ↦ (⊤ : SimpleGraph (trueTwinPartition G c))) ≃g
        Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) :=
    { toFun := fun ⟨c, u⟩ ↦
        ⟨e c, eFib (e c) ⟨u.1, mem_trueTwinPartition_iff.mpr
          ((mem_trueTwinPartition_iff.mp u.2).trans (e.symm_apply_apply c).symm)⟩⟩
      invFun := fun ⟨i, w⟩ ↦ ⟨e.symm i, (eFib i).symm w⟩
      left_inv := fun ⟨c, u⟩ ↦ by
        refine Sigma.ext (e.symm_apply_apply c) ?_
        dsimp only
        rw [(eFib (e c)).symm_apply_apply]
        exact hsub_heq (e.symm_apply_apply c) u.1 _ u.2
      right_inv := fun ⟨i, w⟩ ↦ by
        refine Sigma.ext (e.apply_symm_apply i) ?_
        dsimp only
        exact (hfin_heq (e.apply_symm_apply i) _ ((eFib i).symm w) rfl).trans
          (heq_of_eq ((eFib i).apply_symm_apply w))
      map_rel_iff' := by
        rintro ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
        rcases eq_or_ne c₁ c₂ with rfl | hne
        · simp [(eFib (e c₁)).injective.ne_iff, Subtype.ext_iff]
        · simp [subst_adj_mk_of_ne hne, subst_adj_mk_of_ne (e.injective.ne hne), e.map_rel_iff] }
  let gIso := (skeletonStructure_substIso G).symm.trans isoSubst
  have hsum : ∑ i : Fin r, k i = Fintype.card V := by
    calc ∑ i : Fin r, k i = ∑ i : Fin r, Fintype.card (Fin (k i)) := by simp
      _ = Fintype.card (Σ i : Fin r, Fin (k i)) := (Fintype.card_sigma).symm
      _ = Fintype.card V := (Fintype.card_congr gIso.toEquiv).symm
  exact ⟨k, hk_pos, hsum, ⟨gIso⟩⟩

private def oneAddMat2 (a01 : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, if a01 then 1 else 0; if a01 then 1 else 0, 1]

private lemma oneAddMat2_det_check (a01 : Bool) (h : (oneAddMat2 a01).det ≠ 0) : a01 = false := by
  rw [Matrix.det_fin_two] at h; revert a01 h; decide

private lemma oneAddMat2_quad_check (w0 w1 : Bool) :
    let B := oneAddMat2 false
    let w : Fin 2 → ℤ := ![if w0 then 1 else 0, if w1 then 1 else 0]
    w ⬝ᵥ (B.adjugate *ᵥ w) = B.det → ∃ i : Fin 2, w = B i := by
  dsimp; rw [Matrix.det_fin_two, Matrix.adjugate_fin_two]; intro h
  suffices ∃ i : Fin 2, ∀ k : Fin 2,
      (![if w0 then 1 else 0, if w1 then 1 else 0] : Fin 2 → ℤ) k = oneAddMat2 false i k from
    let ⟨i, hi⟩ := this; ⟨i, funext hi⟩
  simp only [Fin.exists_fin_two, Fin.forall_fin_two]
  revert w0 w1 h; decide

private def oneAddMat3 (a01 a02 a12 : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, if a01 then 1 else 0, if a02 then 1 else 0;
     if a01 then 1 else 0, 1, if a12 then 1 else 0;
     if a02 then 1 else 0, if a12 then 1 else 0, 1]

private lemma oneAddMat3_det_check (a01 a02 a12 : Bool) (h : (oneAddMat3 a01 a02 a12).det ≠ 0) :
    (a01 = false ∧ a02 = false ∧ a12 = false) ∨ (a01 = true ∧ a02 = false ∧ a12 = true) ∨
    (a01 = true ∧ a02 = true ∧ a12 = false) ∨ (a01 = false ∧ a02 = true ∧ a12 = true) := by
  rw [Matrix.det_fin_three] at h; revert a01 a02 a12 h; decide

private lemma oneAddMat3_quad_check (a01 a02 a12 w0 w1 w2 : Bool)
    (hdet : (oneAddMat3 a01 a02 a12).det ≠ 0) :
    let B := oneAddMat3 a01 a02 a12
    let w : Fin 3 → ℤ := ![if w0 then 1 else 0, if w1 then 1 else 0, if w2 then 1 else 0]
    w ⬝ᵥ (B.adjugate *ᵥ w) = B.det → ∃ i : Fin 3, w = B i := by
  dsimp; rw [Matrix.det_fin_three] at hdet ⊢; rw [Matrix.adjugate_fin_three]; intro h
  suffices
      ((if w0 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 0 0 ∧
       (if w1 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 0 1 ∧
       (if w2 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 0 2) ∨
      ((if w0 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 1 0 ∧
       (if w1 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 1 1 ∧
       (if w2 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 1 2) ∨
      ((if w0 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 2 0 ∧
       (if w1 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 2 1 ∧
       (if w2 then (1 : ℤ) else 0) = oneAddMat3 a01 a02 a12 2 2) by
    rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨0, funext fun k ↦ by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨1, funext fun k ↦ by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
    · exact ⟨2, funext fun k ↦ by fin_cases k <;> [exact h0; exact h1; exact h2]⟩
  revert a01 a02 a12 w0 w1 w2 hdet h; decide

/-- **Theorem 5.1'** ( skeleton form): if `rank(I + A(Γ)) = 1`, then the complete
skeleton structure `SΩ(Γ)` is a single vertex (`⊤ : SimpleGraph (Fin 1)`). -/
theorem skeletonStructure_iso_top_one_of_rank_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : (1 + G.adjMatrix ℝ).rank = 1) :
    Nonempty (skeletonStructure G ≃g (⊤ : SimpleGraph (Fin 1))) := by
  obtain ⟨S, hBdet, hfac, hquad⟩ := rank_basis_factorization G hr
  have hrow : ∀ x : V, ∃ i : Fin 1,
      (fun k : Fin 1 ↦ if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0) =
        (1 + (G.comap S).adjMatrix ℤ) i := by
    intro x; have hx := hquad x
    have hB1 : (1 + (G.comap S).adjMatrix ℤ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hB1, Matrix.adjugate_one, Matrix.det_one] at hx
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one] at hx
    by_cases h : x = S 0 ∨ G.Adj x (S 0)
    · refine ⟨0, funext fun k ↦ ?_⟩; fin_cases k; simp [h]
    · simp [h] at hx
  obtain ⟨e⟩ := skeletonStructure_iso_of_row_eq G S hBdet hfac hrow
  exact ⟨e.trans ⟨Equiv.refl _, fun {i j} ↦ by fin_cases i; fin_cases j; simp⟩⟩

/-- **Theorem 5.1**: if `rank(I + A(Γ)) = 1`, then `Γ` is complete. -/
theorem eq_top_of_rank_one_add_adjMatrix_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : (1 + G.adjMatrix ℝ).rank = 1) : G = ⊤ := by
  obtain ⟨e⟩ := skeletonStructure_iso_top_one_of_rank_eq_one hr
  ext u v; simp only [top_adj, ne_eq]
  refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
  have hq : Quotient.mk (trueTwinSetoid G) u = Quotient.mk (trueTwinSetoid G) v :=
    e.injective (Subsingleton.elim _ _)
  exact (Quotient.exact hq).elim (fun h ↦ (huv h).elim) fun ⟨hadj, _⟩ ↦ hadj

/-- Every finite graph with `rank(I + A(Γ)) = 1` has at least one vertex. -/
theorem nonempty_of_rank_one_add_adjMatrix_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : (1 + G.adjMatrix ℝ).rank = 1) : Nonempty V := by
  obtain ⟨e⟩ := skeletonStructure_iso_top_one_of_rank_eq_one hr
  exact ⟨Quotient.out (e.symm 0)⟩

/-- If `rank(I + A(Γ)) = 1`, then `SΩ(Γ)` has exactly `1` vertex. -/
theorem card_quotient_trueTwinSetoid_eq_one_of_rank_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hr : (1 + G.adjMatrix ℝ).rank = 1) :
    Fintype.card (Quotient (trueTwinSetoid G)) = 1 := by
  obtain ⟨e⟩ := skeletonStructure_iso_top_one_of_rank_eq_one hr
  exact (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 1)

/-- **Theorem 5.2'** ( skeleton form): if `rank(I + A(Γ)) = 2`, then the complete
skeleton structure `SΩ(Γ)` is two disconnected vertices (`⊥ : SimpleGraph (Fin 2)`). -/
theorem skeletonStructure_iso_bot_two_of_rank_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : (1 + G.adjMatrix ℝ).rank = 2) :
    Nonempty (skeletonStructure G ≃g (⊥ : SimpleGraph (Fin 2))) := by
  classical
  obtain ⟨S, hBdet, hfac, hquad⟩ := rank_basis_factorization G hr
  let H := G.comap S; let a01 : Bool := decide (H.Adj 0 1)
  have hB_eq : 1 + H.adjMatrix ℤ = oneAddMat2 a01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [oneAddMat2, a01, H.adj_comm]
  rw [hB_eq] at hBdet
  have ha01 : a01 = false := oneAddMat2_det_check a01 hBdet
  have hH_bot : H = ⊥ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [bot_adj, iff_false]
    · exact H.loopless.irrefl 0
    · exact fun h ↦ by simp only [a01, decide_eq_false_iff_not] at ha01; exact ha01 h
    · exact fun h ↦ by simp only [a01, decide_eq_false_iff_not] at ha01; exact ha01 h.symm
    · exact H.loopless.irrefl 1
  have hrow : ∀ x : V, ∃ i : Fin 2,
      (fun k : Fin 2 ↦ if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0) =
        (1 + H.adjMatrix ℤ) i := fun x ↦ by
    have hx := hquad x; rw [hB_eq, ha01] at hx ⊢
    let w0 := decide (x = S 0 ∨ G.Adj x (S 0)); let w1 := decide (x = S 1 ∨ G.Adj x (S 1))
    have hw_eq : (fun k : Fin 2 ↦ if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0) =
        ![if w0 then 1 else 0, if w1 then 1 else 0] := by
      ext k; fin_cases k <;> simp [w0, w1]
    rw [hw_eq] at hx ⊢; exact oneAddMat2_quad_check w0 w1 hx
  rw [← hB_eq] at hBdet
  obtain ⟨e⟩ := skeletonStructure_iso_of_row_eq G S hBdet hfac hrow
  exact ⟨e.trans ⟨Equiv.refl _, fun {i j} ↦ by
    change (⊥ : SimpleGraph (Fin 2)).Adj i j ↔ H.Adj i j; rw [hH_bot]⟩⟩

/-- **Theorem 5.2**: if `rank(I + A(Γ)) = 2`, then `Γ` is the disjoint union of
two nonempty complete graphs `K_a + K_b`. -/
theorem exists_iso_top_sum_top_of_rank_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : (1 + G.adjMatrix ℝ).rank = 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = Fintype.card V ∧
      Nonempty (G ≃g ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))) := by
  obtain ⟨e⟩ := skeletonStructure_iso_bot_two_of_rank_eq_two hr
  obtain ⟨k, hk_pos, hsum, ⟨gIso⟩⟩ := exists_clique_sizes_of_skeletonStructure_iso e
  let eSum : (⊥ : SimpleGraph (Fin 2)).subst (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) ≃g
      ((⊤ : SimpleGraph (Fin (k 0))) ⊕g (⊤ : SimpleGraph (Fin (k 1)))) :=
    { toFun | ⟨0, u⟩ => .inl u | ⟨1, u⟩ => .inr u
      invFun | .inl u => ⟨0, u⟩ | .inr u => ⟨1, u⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩; fin_cases i <;> fin_cases j <;> simp [subst_adj] }
  exact ⟨k 0, k 1, hk_pos 0, hk_pos 1, by simpa [Fin.sum_univ_two] using hsum,
    ⟨gIso.trans eSum⟩⟩

private lemma fin3_path_iso (H : SimpleGraph (Fin 3)) (a01 a02 a12 : Bool)
    (h01 : H.Adj 0 1 ↔ a01 = true) (h02 : H.Adj 0 2 ↔ a02 = true)
    (h12 : H.Adj 1 2 ↔ a12 = true)
    (hcases : (a01 = true ∧ a02 = false ∧ a12 = true) ∨
      (a01 = true ∧ a02 = true ∧ a12 = false) ∨
      (a01 = false ∧ a02 = true ∧ a12 = true)) : Nonempty (H ≃g pathGraph 3) := by
  have h10 : H.Adj 1 0 ↔ a01 = true := (H.adj_comm 1 0).trans h01
  have h20 : H.Adj 2 0 ↔ a02 = true := (H.adj_comm 2 0).trans h02
  have h21 : H.Adj 2 1 ↔ a12 = true := (H.adj_comm 2 1).trans h12
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨⟨Equiv.refl _, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, h01, h02, h12, h10, h20, h21]
  · refine ⟨⟨Equiv.swap 0 1, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj, Equiv.swap_apply_def, h01, h02, h12, h10, h20, h21]
  · refine ⟨⟨Equiv.swap 1 2, fun {i j} ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj, Equiv.swap_apply_def, h01, h02, h12, h10, h20, h21]

/-- **Theorem 5.3'** ( skeleton form): if `rank(I + A(Γ)) = 3`, then the complete
skeleton structure `SΩ(Γ)` is either three disconnected vertices (`3K_1`) or a 3-path (`P_3`). -/
theorem skeletonStructure_iso_bot_three_or_path_three_of_rank_eq_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hr : (1 + G.adjMatrix ℝ).rank = 3) :
    Nonempty (skeletonStructure G ≃g (⊥ : SimpleGraph (Fin 3))) ∨
      Nonempty (skeletonStructure G ≃g pathGraph 3) := by
  classical
  obtain ⟨S, hBdet, hfac, hquad⟩ := rank_basis_factorization G hr
  let H := G.comap S
  let a01 : Bool := decide (H.Adj 0 1)
  let a02 : Bool := decide (H.Adj 0 2)
  let a12 : Bool := decide (H.Adj 1 2)
  have hB_eq : 1 + H.adjMatrix ℤ = oneAddMat3 a01 a02 a12 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [oneAddMat3, a01, a02, a12, H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 2 1]
  have hBdet' : (oneAddMat3 a01 a02 a12).det ≠ 0 := by rwa [← hB_eq]
  have hrow : ∀ x : V, ∃ i : Fin 3,
      (fun k : Fin 3 ↦ if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0) =
        (1 + H.adjMatrix ℤ) i := fun x ↦ by
    have hx := hquad x; rw [hB_eq] at hx ⊢
    let w0 := decide (x = S 0 ∨ G.Adj x (S 0))
    let w1 := decide (x = S 1 ∨ G.Adj x (S 1))
    let w2 := decide (x = S 2 ∨ G.Adj x (S 2))
    have hw_eq : (fun k : Fin 3 ↦ if x = S k ∨ G.Adj x (S k) then (1 : ℤ) else 0) =
        ![if w0 then 1 else 0, if w1 then 1 else 0, if w2 then 1 else 0] := by
      ext k; fin_cases k <;> simp [w0, w1, w2]
    rw [hw_eq] at hx ⊢
    exact oneAddMat3_quad_check a01 a02 a12 w0 w1 w2 hBdet' hx
  obtain ⟨eSk⟩ := skeletonStructure_iso_of_row_eq G S hBdet hfac hrow
  have hadj01 : H.Adj 0 1 ↔ a01 = true := by simp [a01]
  have hadj02 : H.Adj 0 2 ↔ a02 = true := by simp [a02]
  have hadj12 : H.Adj 1 2 ↔ a12 = true := by simp [a12]
  rcases oneAddMat3_det_check a01 a02 a12 hBdet' with ⟨h01, h02, h12⟩ | hpath
  · left
    have hH_bot : H = ⊥ := by
      have h10 : H.Adj 1 0 ↔ a01 = true := (H.adj_comm 1 0).trans hadj01
      have h20 : H.Adj 2 0 ↔ a02 = true := (H.adj_comm 2 0).trans hadj02
      have h21 : H.Adj 2 1 ↔ a12 = true := (H.adj_comm 2 1).trans hadj12
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadj01, hadj02, hadj12, h10, h20, h21, h01, h02, h12]
    exact ⟨eSk.trans ⟨Equiv.refl _, fun {i j} ↦ by
      change (⊥ : SimpleGraph (Fin 3)).Adj i j ↔ H.Adj i j; rw [hH_bot]⟩⟩
  · right
    obtain ⟨eP⟩ := fin3_path_iso H a01 a02 a12 hadj01 hadj02 hadj12 hpath
    exact ⟨eSk.trans eP⟩

/-- **Theorem 5.3**: if `rank(I + A(Γ)) = 3` on `n` vertices, then either `Γ`
is the disjoint union `K_a + K_b + K_c` (`a, b, c ≥ 1`, `a + b + c = n`) or `Γ` is isomorphic to
`K_n \ K_{l,m}` (`l, m ≥ 1`, `l + m ≤ n - 1`). -/
theorem exists_iso_rank_three_of_rank_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : (1 + G.adjMatrix ℝ).rank = 3) :
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = Fintype.card V ∧
      Nonempty (G ≃g ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)) ⊕g
        (⊤ : SimpleGraph (Fin c))))) ∨
    (∃ l m : ℕ, 1 ≤ l ∧ 1 ≤ m ∧ l + m + 1 ≤ Fintype.card V ∧
      Nonempty (G ≃g completeMinusCompleteBipartite l (Fintype.card V - l - m) m)) := by
  rcases skeletonStructure_iso_bot_three_or_path_three_of_rank_eq_three hr with h | h
  · obtain ⟨e⟩ := h
    left
    obtain ⟨k, hk_pos, hsum, ⟨gIso⟩⟩ := exists_clique_sizes_of_skeletonStructure_iso e
    let eSum : (⊥ : SimpleGraph (Fin 3)).subst (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) ≃g
        ((⊤ : SimpleGraph (Fin (k 0))) ⊕g (⊤ : SimpleGraph (Fin (k 1))) ⊕g
          (⊤ : SimpleGraph (Fin (k 2)))) :=
      { toFun | ⟨0, u⟩ => .inl (.inl u) | ⟨1, u⟩ => .inl (.inr u) | ⟨2, u⟩ => .inr u
        invFun | .inl (.inl u) => ⟨0, u⟩ | .inl (.inr u) => ⟨1, u⟩ | .inr u => ⟨2, u⟩
        left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
        right_inv := by rintro ((_ | _) | _) <;> rfl
        map_rel_iff' := by
          rintro ⟨i, u⟩ ⟨j, v⟩; fin_cases i <;> fin_cases j <;> simp [subst_adj] }
    exact ⟨k 0, k 1, k 2, hk_pos 0, hk_pos 1, hk_pos 2,
      by simpa [Fin.sum_univ_three] using hsum, ⟨gIso.trans eSum⟩⟩
  · obtain ⟨e⟩ := h
    right
    obtain ⟨k, hk_pos, hsum, ⟨gIso⟩⟩ := exists_clique_sizes_of_skeletonStructure_iso e
    have hsum' : k 0 + k 1 + k 2 = Fintype.card V := by simpa [Fin.sum_univ_three] using hsum
    have hk1 : k 1 = Fintype.card V - k 0 - k 2 := by omega
    have hle : k 0 + k 2 + 1 ≤ Fintype.card V := by have := hk_pos 1; omega
    let eCmcb : (pathGraph 3).subst (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) ≃g
        completeMinusCompleteBipartite (k 0) (Fintype.card V - k 0 - k 2) (k 2) :=
      { toFun
          | ⟨0, u⟩ => .inl u
          | ⟨1, u⟩ => .inr (.inl (Fin.cast hk1 u))
          | ⟨2, u⟩ => .inr (.inr u)
        invFun
          | .inl u => ⟨0, u⟩
          | .inr (.inl u) => ⟨1, Fin.cast hk1.symm u⟩
          | .inr (.inr u) => ⟨2, u⟩
        left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
        right_inv := by rintro (_ | (_ | _)) <;> rfl
        map_rel_iff' := by
          rintro ⟨i, u⟩ ⟨j, v⟩; fin_cases i <;> fin_cases j <;> simp [subst_adj, pathGraph_adj] }
    exact ⟨k 0, k 2, hk_pos 0, hk_pos 2, hle, ⟨gIso.trans eCmcb⟩⟩

end LowRankClassification

/-! ### 3. Figure 4 Complete Skeletons and Theorem 5.4 -/

section Figure4AndTheorem54

/-- Predicate stating that `H` is isomorphic to one of the 4-vertex complete skeleton structures
in Figure 4: `4K_1`, `K_1 + P_3`, `P_4`, `C_4` (`≃g K_{2,2}`), or `K_{1,3}`. -/
def IsFig4Skeleton {W : Type*} (H : SimpleGraph W) : Prop :=
  Nonempty (H ≃g (⊥ : SimpleGraph (Fin 4))) ∨ Nonempty (H ≃g isolatedPlusPathThreeGraph) ∨
    Nonempty (H ≃g pathGraph 4) ∨ Nonempty (H ≃g cycleGraph 4) ∨
      Nonempty (H ≃g starGraph (0 : Fin 4))

theorem isFig4Skeleton_def {W : Type*} (H : SimpleGraph W) :
    IsFig4Skeleton H = (Nonempty (H ≃g (⊥ : SimpleGraph (Fin 4))) ∨
      Nonempty (H ≃g isolatedPlusPathThreeGraph) ∨ Nonempty (H ≃g pathGraph 4) ∨
      Nonempty (H ≃g cycleGraph 4) ∨ Nonempty (H ≃g starGraph (0 : Fin 4))) := rfl

theorem isFig4Skeleton_completeBipartiteTwoTwo :
    IsFig4Skeleton (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨cycleGraphFourIsoCompleteBipartite.symm⟩

theorem IsFig4Skeleton.of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (h : IsFig4Skeleton H₁) : IsFig4Skeleton H₂ := by
  rcases h with h' | h' | h' | h' | h' <;> obtain ⟨h'⟩ := h'
  · exact Or.inl ⟨e.symm.trans h'⟩
  · exact Or.inr <| Or.inl ⟨e.symm.trans h'⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨e.symm.trans h'⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨e.symm.trans h'⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨e.symm.trans h'⟩

private def boolAdjOf6 (a01 a02 a03 a12 a13 a23 : Bool) (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => a01 | 0, 2 | 2, 0 => a02 | 0, 3 | 3, 0 => a03
  | 1, 2 | 2, 1 => a12 | 1, 3 | 3, 1 => a13 | 2, 3 | 3, 2 => a23
  | _, _ => false

private def graphOf6 (a01 a02 a03 a12 a13 a23 : Bool) : SimpleGraph (Fin 4) where
  Adj u v := boolAdjOf6 a01 a02 a03 a12 a13 a23 u v = true
  symm.symm u v := by fin_cases u <;> fin_cases v <;> simp [boolAdjOf6]
  loopless.irrefl u := by fin_cases u <;> simp [boolAdjOf6]

private def adjTabK1P3 (u v : Fin 4) : Bool :=
  (u != 0 && v != 0) && (u.val + 1 == v.val || v.val + 1 == u.val)
private def adjTabP4 (u v : Fin 4) : Bool := u.val + 1 == v.val || v.val + 1 == u.val
private def adjTabC4 (u v : Fin 4) : Bool := (u - v).val == 1 || (v - u).val == 1
private def adjTabStar3 (u v : Fin 4) : Bool := (u == 0 && v != 0) || (v == 0 && u != 0)

private lemma adjTab_bot4 (u v : Fin 4) :
    (⊥ : SimpleGraph (Fin 4)).Adj u v ↔ (fun _ _ : Fin 4 ↦ false) u v = true := by simp
private lemma adjTab_k1p3 (u v : Fin 4) :
    isolatedPlusPathThreeGraph.Adj u v ↔ adjTabK1P3 u v = true := by
  fin_cases u <;> fin_cases v <;> decide
private lemma adjTab_p4 (u v : Fin 4) :
    (pathGraph 4).Adj u v ↔ adjTabP4 u v = true := by fin_cases u <;> fin_cases v <;> decide
private lemma adjTab_c4 (u v : Fin 4) :
    (cycleGraph 4).Adj u v ↔ adjTabC4 u v = true := by fin_cases u <;> fin_cases v <;> decide
private lemma adjTab_star3 (u v : Fin 4) :
    (starGraph (0 : Fin 4)).Adj u v ↔ adjTabStar3 u v = true := by
  fin_cases u <;> fin_cases v <;> decide

private def fin4Maps : List (Fin 4 → Fin 4) :=
  let s : List (Fin 4) := [0, 1, 2, 3]
  s.flatMap fun a ↦ (s.filter (· != a)).flatMap fun b ↦
    (s.filter fun x ↦ x != a && x != b).flatMap fun c ↦
      (s.filter fun x ↦ x != a && x != b && x != c).map fun d ↦ ![a, b, c, d]

private def isIsoTab (g k : Fin 4 → Fin 4 → Bool) : Bool :=
  fin4Maps.any fun f ↦
    (List.finRange 4).all (fun y ↦ (List.finRange 4).any fun x ↦ f x == y) &&
    (List.finRange 4).all (fun u ↦ (List.finRange 4).all fun v ↦ g u v == k (f u) (f v))

private def noAdjSETab (g : Fin 4 → Fin 4 → Bool) : Bool :=
  (List.finRange 4).all fun u ↦ (List.finRange 4).all fun v ↦
    !(g u v) || !((List.finRange 4).all fun w ↦ w == u || w == v || (g u w == g v w))

private lemma boolAdjOf6_complete_check :
    ∀ a01 a02 a03 a12 a13 a23 : Bool,
      let g := boolAdjOf6 a01 a02 a03 a12 a13 a23
      noAdjSETab g = true →
      isIsoTab g (fun _ _ : Fin 4 ↦ false) || isIsoTab g adjTabK1P3 || isIsoTab g adjTabP4 ||
        isIsoTab g adjTabC4 || isIsoTab g adjTabStar3 = true := by decide

private lemma iso_of_isIsoTab {G K : SimpleGraph (Fin 4)} {g k : Fin 4 → Fin 4 → Bool}
    (hG : ∀ u v, G.Adj u v ↔ g u v = true) (hK : ∀ u v, K.Adj u v ↔ k u v = true)
    (h : isIsoTab g k = true) : Nonempty (G ≃g K) := by
  simp only [isIsoTab, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.mem_finRange, true_implies] at h
  obtain ⟨f, _, hsurj, hrel⟩ := h
  have hf_surj : Function.Surjective f := fun y ↦ let ⟨x, _, hx⟩ := hsurj y; ⟨x, hx⟩
  refine ⟨⟨Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr hf_surj, hf_surj⟩,
    fun {u v} ↦ ?_⟩⟩
  change K.Adj (f u) (f v) ↔ G.Adj u v; rw [hG u v, hK (f u) (f v), hrel u v]

private lemma bot_four_no_adj_se :
    ∀ i j : Fin 4, (⊥ : SimpleGraph (Fin 4)).Adj i j →
      ¬ StructurallyEquiv (⊥ : SimpleGraph (Fin 4)) i j := by decide
private lemma k1p3_no_adj_se :
    ∀ i j : Fin 4, isolatedPlusPathThreeGraph.Adj i j →
      ¬ StructurallyEquiv isolatedPlusPathThreeGraph i j := by decide
private lemma p4_no_adj_se :
    ∀ i j : Fin 4, (pathGraph 4).Adj i j → ¬ StructurallyEquiv (pathGraph 4) i j := by decide
private lemma c4_no_adj_se :
    ∀ i j : Fin 4, (cycleGraph 4).Adj i j → ¬ StructurallyEquiv (cycleGraph 4) i j := by decide
private lemma star3_no_adj_se :
    ∀ i j : Fin 4, (starGraph (0 : Fin 4)).Adj i j →
      ¬ StructurallyEquiv (starGraph (0 : Fin 4)) i j := by decide

/-- **Figure 4 classification**: a simple graph on `Fin 4` has no adjacent
structurally equivalent vertices (i.e., is a complete skeleton structure) if and only if it is
isomorphic to one of the Figure 4 graphs (`4K_1`, `K_1 + P_3`, `P_4`, `C_4 ≃g K_{2,2}`, or
`K_{1,3}`). -/
theorem isCompleteSkeletonStructure_fin4_iff (H : SimpleGraph (Fin 4)) :
    (∀ u v : Fin 4, H.Adj u v → ¬ StructurallyEquiv H u v) ↔ IsFig4Skeleton H := by
  classical
  constructor
  · intro hno
    let a01 := decide (H.Adj 0 1); let a02 := decide (H.Adj 0 2); let a03 := decide (H.Adj 0 3)
    let a12 := decide (H.Adj 1 2); let a13 := decide (H.Adj 1 3); let a23 := decide (H.Adj 2 3)
    have hH_eq : H = graphOf6 a01 a02 a03 a12 a13 a23 := by
      ext u v; fin_cases u <;> fin_cases v <;>
        simp [graphOf6, boolAdjOf6, a01, a02, a03, a12, a13, a23,
          H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 2 1,
          H.adj_comm 3 0, H.adj_comm 3 1, H.adj_comm 3 2]
    have hg : ∀ u v : Fin 4, H.Adj u v ↔ boolAdjOf6 a01 a02 a03 a12 a13 a23 u v = true :=
      fun u v ↦ by rw [hH_eq]; rfl
    have hno' : noAdjSETab (boolAdjOf6 a01 a02 a03 a12 a13 a23) = true := by
      simp only [noAdjSETab, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true, Bool.not_eq_true']
      intro u v
      by_cases hadj : boolAdjOf6 a01 a02 a03 a12 a13 a23 u v = true
      · right; by_contra hfalse
        simp only [Bool.not_eq_false, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true, beq_iff_eq] at hfalse
        refine hno u v ((hg u v).mpr hadj) ?_
        refine structurallyEquiv_iff_forall_ne.mpr fun w hwu hwv ↦ ?_
        rcases hfalse w with (rfl | rfl) | hEq
        · exact (hwu rfl).elim
        · exact (hwv rfl).elim
        · simp [hg, hEq]
      · left; exact Bool.eq_false_iff.mpr hadj
    have hcheck := boolAdjOf6_complete_check a01 a02 a03 a12 a13 a23 hno'
    simp only [Bool.or_eq_true] at hcheck
    rcases hcheck with (((h | h) | h) | h) | h
    · exact Or.inl (iso_of_isIsoTab hg adjTab_bot4 h)
    · exact Or.inr <| Or.inl (iso_of_isIsoTab hg adjTab_k1p3 h)
    · exact Or.inr <| Or.inr <| Or.inl (iso_of_isIsoTab hg adjTab_p4 h)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (iso_of_isIsoTab hg adjTab_c4 h)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr (iso_of_isIsoTab hg adjTab_star3 h)
  · intro hfig u v hadj heq
    have hbase : ∀ (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj],
        (∀ x y : Fin 4, K.Adj x y → ¬ StructurallyEquiv K x y) → (H ≃g K) → False :=
      fun K _ hK e ↦ hK (e u) (e v) (e.map_rel_iff.mpr hadj) ((iso_structurallyEquiv_iff e).mp heq)
    rcases hfig with h | h | h | h | h <;> obtain ⟨e⟩ := h
    · exact hbase _ bot_four_no_adj_se e
    · exact hbase _ k1p3_no_adj_se e
    · exact hbase _ p4_no_adj_se e
    · exact hbase _ c4_no_adj_se e
    · exact hbase _ star3_no_adj_se e

/-- **Theorem 5.4**: if the complete skeleton `SΩ(Γ)` is one of the
Figure 4 graphs, then `rank(I + A(Γ)) = 4`. -/
theorem rank_one_add_adjMatrix_eq_four_of_isFig4Skeleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsFig4Skeleton (skeletonStructure G)) :
    (1 + G.adjMatrix ℝ).rank = 4 := by
  classical
  rw [rank_one_add_adjMatrix_eq_skeletonStructure G]
  rcases h with h | h | h | h | h <;> obtain ⟨e⟩ := h <;>
    exact (rank_one_add_adjMatrix_eq_of_iso e).trans
      (rank_one_add_adjMatrix_eq_card_of_int_det_ne_zero _ (by rw [Matrix.det_fin_four]; decide))

/-- **Theorem 5.4** (eigenvalue `-1` multiplicity form): if `SΩ(Γ)` is one of the Figure 4
graphs, then `-1` is an eigenvalue of `Γ` with multiplicity `|V(Γ)| - 4`. -/
theorem eigenvalueMultiplicity_neg_one_of_isFig4Skeleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsFig4Skeleton (skeletonStructure G)) :
    G.eigenvalueMultiplicity (-1) = Fintype.card V - 4 := by
  rw [eigenvalueMultiplicity_neg_one_eq_card_sub_rank G,
    rank_one_add_adjMatrix_eq_four_of_isFig4Skeleton h]

/-- **Theorem 5.4** (combined statement): if `SΩ(Γ)` is one of the Figure 4 graphs, then
`rank(I + A(Γ)) = 4` and `G.eigenvalueMultiplicity (-1) = Fintype.card V - 4`. -/
theorem rank_and_eigenvalueMultiplicity_of_isFig4Skeleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsFig4Skeleton (skeletonStructure G)) :
    (1 + G.adjMatrix ℝ).rank = 4 ∧ G.eigenvalueMultiplicity (-1) = Fintype.card V - 4 :=
  ⟨rank_one_add_adjMatrix_eq_four_of_isFig4Skeleton h,
    eigenvalueMultiplicity_neg_one_of_isFig4Skeleton h⟩

end Figure4AndTheorem54

/-! ### 4. Figures 5 and 6 Rank-4 Examples -/

section Figures5And6

/-- Block map for Figure 5(i): `K_1 + K_2 + K_3 + K_4` on `Fin 10`. -/
def fig5Disconn1Block (v : Fin 10) : Fin 4 :=
  if v = 0 then 0 else if v.val ≤ 2 then 1 else if v.val ≤ 5 then 2 else 3

/-- **Figure 5(i)**: `K_1 + K_2 + K_3 + K_4` on `Fin 10`. -/
def fig5Disconn1 : SimpleGraph (Fin 10) where
  Adj u v := u ≠ v ∧ fig5Disconn1Block u = fig5Disconn1Block v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

instance instDecidableRelFig5Disconn1Adj : DecidableRel fig5Disconn1.Adj := fun u v ↦ by
  dsimp only [fig5Disconn1]; exact inferInstance

theorem fig5Disconn1_skeleton :
    Nonempty (skeletonStructure fig5Disconn1 ≃g (⊥ : SimpleGraph (Fin 4))) :=
  mkSkeletonIsoOfCliqueBlock fig5Disconn1Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨3, rfl⟩; exact ⟨6, rfl⟩])
    (fun u v ↦ by simp [fig5Disconn1]) bot_four_no_adj_se

theorem fig5Disconn1_rank_and_mult :
    (1 + fig5Disconn1.adjMatrix ℝ).rank = 4 ∧ fig5Disconn1.eigenvalueMultiplicity (-1) = 6 := by
  simpa using rank_and_eigenvalueMultiplicity_of_isFig4Skeleton (Or.inl fig5Disconn1_skeleton)

/-- **Figure 5(ii)**: `K_3 + (K_4 \ K_{2,1})` on `Fin 7`, where
`{0, 1, 2}` is `K_3` and `{3, 4, 5, 6}` has edges `3-5, 3-6, 4-5, 5-6`. -/
def fig5Disconn2 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u ≠ v ∧ u.val ≤ 2 ∧ v.val ≤ 2) ∨ ((u = 3 ∨ u = 6) ∧ v = 5) ∨
    (u = 5 ∧ (v = 3 ∨ v = 6)) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm.symm _ _ h := by rcases h with h | h | h | h | h | h | h <;> tauto
  loopless.irrefl u h := by fin_cases u <;> simp at h

instance instDecidableRelFig5Disconn2Adj : DecidableRel fig5Disconn2.Adj := fun u v ↦ by
  dsimp only [fig5Disconn2]; exact inferInstance

private def fig5Disconn2Block : Fin 7 → Fin 4
  | 0 | 1 | 2 => 0 | 3 | 6 => 1 | 5 => 2 | 4 => 3

theorem fig5Disconn2_skeleton :
    Nonempty (skeletonStructure fig5Disconn2 ≃g isolatedPlusPathThreeGraph) :=
  mkSkeletonIsoOfCliqueBlock fig5Disconn2Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨5, rfl⟩; exact ⟨4, rfl⟩])
    (by decide) k1p3_no_adj_se

theorem fig5Disconn2_rank_and_mult :
    (1 + fig5Disconn2.adjMatrix ℝ).rank = 4 ∧ fig5Disconn2.eigenvalueMultiplicity (-1) = 3 := by
  simpa using rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inl fig5Disconn2_skeleton)

/-- **Figure 6(i)**: 5-vertex graph with clique `{1, 2}` joined completely
to `{3, 4}` and vertex `0` joined to `{3, 4}`. -/
def fig6Conn1 : SimpleGraph (Fin 5) where
  Adj u v :=
    ((u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4)) ∨
    ((v = 0 ∨ v = 1 ∨ v = 2) ∧ (u = 3 ∨ u = 4)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm.symm _ _ h := by rcases h with h | h | h | h <;> tauto
  loopless.irrefl u h := by fin_cases u <;> simp at h

instance instDecidableRelFig6Conn1Adj : DecidableRel fig6Conn1.Adj := fun u v ↦ by
  dsimp only [fig6Conn1]; exact inferInstance

private def fig6Conn1Block : Fin 5 → Fin 4
  | 1 | 2 => 0 | 3 => 1 | 0 => 2 | 4 => 3

theorem fig6Conn1_skeleton : Nonempty (skeletonStructure fig6Conn1 ≃g cycleGraph 4) :=
  mkSkeletonIsoOfCliqueBlock fig6Conn1Block
    (fun i ↦ by fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨3, rfl⟩; exact ⟨0, rfl⟩; exact ⟨4, rfl⟩])
    (by decide) c4_no_adj_se

theorem fig6Conn1_skeleton_k22 :
    Nonempty (skeletonStructure fig6Conn1 ≃g completeBipartiteGraph (Fin 2) (Fin 2)) :=
  let ⟨e⟩ := fig6Conn1_skeleton; ⟨e.trans cycleGraphFourIsoCompleteBipartite⟩

theorem fig6Conn1_connected_rank_mult :
    fig6Conn1.Connected ∧ (1 + fig6Conn1.adjMatrix ℝ).rank = 4 ∧
      fig6Conn1.eigenvalueMultiplicity (-1) = 1 := by
  have h4 := rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inr <| Or.inr <| Or.inl fig6Conn1_skeleton)
  refine ⟨connected_of_cliqueBlock fig6Conn1Block
    (fun i ↦ by fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨3, rfl⟩; exact ⟨0, rfl⟩; exact ⟨4, rfl⟩])
    (by decide) ⟨preconnected_cycleGraph⟩, h4.1, by simpa using h4.2⟩

/-- **Figure 6(ii)**: 6-vertex graph with triangle `{0, 1, 2}` joined
completely to independent vertices `{3, 4, 5}`. -/
def fig6Conn2 : SimpleGraph (Fin 6) where
  Adj u v := (u ≠ v ∧ u.val ≤ 2 ∧ v.val ≤ 2) ∨ (u.val ≤ 2 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val ≤ 2)
  symm.symm _ _ h := by rcases h with h | h | h <;> tauto
  loopless.irrefl u h := by fin_cases u <;> simp at h

instance instDecidableRelFig6Conn2Adj : DecidableRel fig6Conn2.Adj := fun u v ↦ by
  dsimp only [fig6Conn2]; exact inferInstance

private def fig6Conn2Block : Fin 6 → Fin 4
  | 0 | 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3

theorem fig6Conn2_skeleton :
    Nonempty (skeletonStructure fig6Conn2 ≃g starGraph (0 : Fin 4)) :=
  mkSkeletonIsoOfCliqueBlock fig6Conn2Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩])
    (by decide) star3_no_adj_se

theorem fig6Conn2_connected_rank_mult :
    fig6Conn2.Connected ∧ (1 + fig6Conn2.adjMatrix ℝ).rank = 4 ∧
      fig6Conn2.eigenvalueMultiplicity (-1) = 2 := by
  have h4 := rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inr <| Or.inr <| Or.inr fig6Conn2_skeleton)
  refine ⟨connected_of_cliqueBlock fig6Conn2Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩])
    (by decide) (connected_starGraph 0), h4.1, by simpa using h4.2⟩

/-- Block projection for Figure 6(iii) on `Fin 9`. -/
def fig6Conn3Block (v : Fin 9) : Fin 4 :=
  if v.val ≤ 2 then 0 else if v.val ≤ 4 then 1 else if 6 ≤ v.val then 2 else 3

/-- **Figure 6(iii)**: 9-vertex graph with left `K_3` (`{0, 1, 2}`),
right `K_3` (`{6, 7, 8}`), middle `K_2` (`{3, 4}`), and middle `K_1` (`{5}`). -/
def fig6Conn3 : SimpleGraph (Fin 9) where
  Adj u v :=
    (u ≠ v ∧ fig6Conn3Block u = fig6Conn3Block v ∧ fig6Conn3Block u ≠ 3) ∨
    (cycleGraph 4).Adj (fig6Conn3Block u) (fig6Conn3Block v)
  symm.symm _ _ h := by
    rcases h with ⟨hne, hb, h3⟩ | hadj
    · exact Or.inl ⟨hne.symm, hb.symm, hb ▸ h3⟩
    · exact Or.inr hadj.symm
  loopless.irrefl _ h :=
    h.elim (fun ⟨hne, _⟩ ↦ hne rfl) fun hadj ↦ (cycleGraph 4).loopless.irrefl _ hadj

instance instDecidableRelFig6Conn3Adj : DecidableRel fig6Conn3.Adj := fun u v ↦ by
  dsimp only [fig6Conn3]; exact inferInstance

private lemma fig6Conn3_adj_block (u v : Fin 9) :
    fig6Conn3.Adj u v ↔
      (u ≠ v ∧ fig6Conn3Block u = fig6Conn3Block v) ∨
        (cycleGraph 4).Adj (fig6Conn3Block u) (fig6Conn3Block v) := by
  constructor
  · rintro (⟨hne, hb, _⟩ | hadj); exacts [Or.inl ⟨hne, hb⟩, Or.inr hadj]
  · rintro (⟨hne, hb⟩ | hadj)
    · refine Or.inl ⟨hne, hb, fun h3 ↦ hne ?_⟩
      fin_cases u <;> fin_cases v <;> simp_all [fig6Conn3Block]
    · exact Or.inr hadj

theorem fig6Conn3_skeleton : Nonempty (skeletonStructure fig6Conn3 ≃g cycleGraph 4) :=
  mkSkeletonIsoOfCliqueBlock fig6Conn3Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨6, rfl⟩; exact ⟨5, rfl⟩])
    fig6Conn3_adj_block c4_no_adj_se

theorem fig6Conn3_connected_rank_mult :
    fig6Conn3.Connected ∧ (1 + fig6Conn3.adjMatrix ℝ).rank = 4 ∧
      fig6Conn3.eigenvalueMultiplicity (-1) = 5 := by
  have h4 := rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inr <| Or.inr <| Or.inl fig6Conn3_skeleton)
  refine ⟨connected_of_cliqueBlock fig6Conn3Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨6, rfl⟩; exact ⟨5, rfl⟩])
    fig6Conn3_adj_block ⟨preconnected_cycleGraph⟩, h4.1, by simpa using h4.2⟩

/-- **Figure 6(iv)**: 6-vertex graph with `K_4` on `{0, 1, 2, 3}` and
vertices `4, 5` each joined to `{2, 3}`. -/
def fig6Conn4 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u ≠ v ∧ u.val ≤ 3 ∧ v.val ≤ 3) ∨
    ((u = 4 ∨ u = 5) ∧ (v = 2 ∨ v = 3)) ∨ ((v = 4 ∨ v = 5) ∧ (u = 2 ∨ u = 3))
  symm.symm _ _ h := by rcases h with h | h | h <;> tauto
  loopless.irrefl u h := by fin_cases u <;> simp at h

instance instDecidableRelFig6Conn4Adj : DecidableRel fig6Conn4.Adj := fun u v ↦ by
  dsimp only [fig6Conn4]; exact inferInstance

private def fig6Conn4Block : Fin 6 → Fin 4
  | 2 | 3 => 0 | 0 | 1 => 1 | 4 => 2 | 5 => 3

theorem fig6Conn4_skeleton :
    Nonempty (skeletonStructure fig6Conn4 ≃g starGraph (0 : Fin 4)) :=
  mkSkeletonIsoOfCliqueBlock fig6Conn4Block
    (fun i ↦ by fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩])
    (by decide) star3_no_adj_se

theorem fig6Conn4_connected_rank_mult :
    fig6Conn4.Connected ∧ (1 + fig6Conn4.adjMatrix ℝ).rank = 4 ∧
      fig6Conn4.eigenvalueMultiplicity (-1) = 2 := by
  have h4 := rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inr <| Or.inr <| Or.inr fig6Conn4_skeleton)
  refine ⟨connected_of_cliqueBlock fig6Conn4Block
    (fun i ↦ by fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩])
    (by decide) (connected_starGraph 0), h4.1, by simpa using h4.2⟩

/-- Block projection for Figures 6(v)–(vi) on `Fin 8`, pairing `{2i, 2i + 1}`. -/
def fig6Conn5Block (v : Fin 8) : Fin 4 := ⟨v.val / 2, by omega⟩

/-- **Figure 6(v)**: 8-vertex graph formed by substituting `K_2` into each
vertex of `cycleGraph 4`. -/
def fig6Conn5 : SimpleGraph (Fin 8) where
  Adj u v :=
    (u ≠ v ∧ fig6Conn5Block u = fig6Conn5Block v) ∨
    (cycleGraph 4).Adj (fig6Conn5Block u) (fig6Conn5Block v)
  symm.symm _ _ h := h.elim (fun ⟨hne, hb⟩ ↦ Or.inl ⟨hne.symm, hb.symm⟩) fun hadj ↦ Or.inr hadj.symm
  loopless.irrefl _ h :=
    h.elim (fun ⟨hne, _⟩ ↦ hne rfl) fun hadj ↦ (cycleGraph 4).loopless.irrefl _ hadj

instance instDecidableRelFig6Conn5Adj : DecidableRel fig6Conn5.Adj := fun u v ↦ by
  dsimp only [fig6Conn5]; exact inferInstance

theorem fig6Conn5_skeleton : Nonempty (skeletonStructure fig6Conn5 ≃g cycleGraph 4) :=
  mkSkeletonIsoOfCliqueBlock fig6Conn5Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨6, rfl⟩])
    (fun _ _ ↦ Iff.rfl) c4_no_adj_se

theorem fig6Conn5_connected_rank_mult :
    fig6Conn5.Connected ∧ (1 + fig6Conn5.adjMatrix ℝ).rank = 4 ∧
      fig6Conn5.eigenvalueMultiplicity (-1) = 4 := by
  have h4 := rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inr <| Or.inr <| Or.inl fig6Conn5_skeleton)
  refine ⟨connected_of_cliqueBlock fig6Conn5Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨6, rfl⟩])
    (fun _ _ ↦ Iff.rfl) ⟨preconnected_cycleGraph⟩, h4.1, by simpa using h4.2⟩

/-- **Figure 6(vi)**: 8-vertex graph formed by substituting `K_2` into
each vertex of `pathGraph 4`. -/
def fig6Conn6 : SimpleGraph (Fin 8) where
  Adj u v :=
    (u ≠ v ∧ fig6Conn5Block u = fig6Conn5Block v) ∨
    (pathGraph 4).Adj (fig6Conn5Block u) (fig6Conn5Block v)
  symm.symm _ _ h := h.elim (fun ⟨hne, hb⟩ ↦ Or.inl ⟨hne.symm, hb.symm⟩) fun hadj ↦ Or.inr hadj.symm
  loopless.irrefl _ h :=
    h.elim (fun ⟨hne, _⟩ ↦ hne rfl) fun hadj ↦ (pathGraph 4).loopless.irrefl _ hadj

instance instDecidableRelFig6Conn6Adj : DecidableRel fig6Conn6.Adj := fun u v ↦ by
  dsimp only [fig6Conn6]; exact inferInstance

theorem fig6Conn6_skeleton : Nonempty (skeletonStructure fig6Conn6 ≃g pathGraph 4) :=
  mkSkeletonIsoOfCliqueBlock fig6Conn5Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨6, rfl⟩])
    (fun _ _ ↦ Iff.rfl) p4_no_adj_se

theorem fig6Conn6_connected_rank_mult :
    fig6Conn6.Connected ∧ (1 + fig6Conn6.adjMatrix ℝ).rank = 4 ∧
      fig6Conn6.eigenvalueMultiplicity (-1) = 4 := by
  have h4 := rank_and_eigenvalueMultiplicity_of_isFig4Skeleton
    (Or.inr <| Or.inr <| Or.inl fig6Conn6_skeleton)
  refine ⟨connected_of_cliqueBlock fig6Conn5Block
    (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨6, rfl⟩])
    (fun _ _ ↦ Iff.rfl) (connected_pathGraph_add_one 3), h4.1, by simpa using h4.2⟩

end Figures5And6

end Papers.arxiv_2011_11839
