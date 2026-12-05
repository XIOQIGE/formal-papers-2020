/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xandru Mifsud, "λ–Core distance
   partitions", arXiv:2012.04020, https://arxiv.org/abs/2012.04020, DOI:
   https://doi.org/10.1016/j.laa.2020.12.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04020.EntropyBounds

/-!
# Applications: Singular Graphs, Minimal Configurations, and Slim Graphs

Formalization of Section 4.1 (`Singular Graphs`) of `arXiv:2012.04020`: graph nullity $\eta(G)$,
singular graphs, Sciriha minimal configurations (including connectedness and slimness), slim
graphs, minimum-entropy characterization (`isSlimGraph_iff_cdpEntropy_eq_lowerBound`), and
bipartite minimal configurations.

## Main declarations

- **Nullity & singularity**: `nullity`, `IsSingular`, `isSingular_iff_nullity_pos`,
  `isSingular_iff_det_eq_zero`, `isSingular_iff_isRoot_univAdjMatrix`, `IsSingular.nonempty`.
- **Minimal configurations & slim graphs**: `IsMinimalConfig` (`connected`, `isSlimGraph`,
  `cdpEntropy_eq_lowerBound`, `cdpEntropyBase_eq_lowerBound`,
  `isIndepSet_coreVertices_of_colorable`), `IsSlimGraph` (`isSlimGraph_iff_maxCoreDist_le_one`,
  `IsSlimGraph.coreForbiddenVertices_eq_neighbors`, `isSlimGraph_iff_cdpEntropy_eq_lowerBound`,
  `isSlimGraph_iff_cdpEntropy_add_eq_lowerShiftBound`), `isMinimalConfig_pathGraph_three`,
  `isSlimGraph_cycleGraph_four`.

## Source correspondence

`main.tex` §1.1 (l. 93) & §4.1 (ll. 316–351): `nullity`,
`IsSingular`, `IsMinimalConfig` (`.connected`), `IsSlimGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix Finpartition InformationTheory

open scoped BigOperators Matrix Polynomial

section NullityAndSingular

variable {V : Type*}

/-- The nullity `η(G)` of a finite simple graph `G`: dimension of `G.eigenspace 0`. -/
noncomputable def nullity (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ℕ := Module.finrank ℝ (G.eigenspace 0)

/-- Definitional expansion of `nullity`. -/
theorem nullity_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (nullity G) = Module.finrank ℝ (G.eigenspace 0) := rfl

private lemma nullity_inst_congr (G : SimpleGraph V)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableEq V) (a₁ a₂ : DecidableRel G.Adj) :
    @nullity V G f₁ d₁ a₁ = @nullity V G f₂ d₂ a₂ := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; cases Subsingleton.elim a₁ a₂; rfl

/-- `G.nullity` equals the multiplicity of `0` as a root of `(G.adjMatrix ℝ).charpoly`. -/
theorem nullity_eq_count_roots (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (nullity G) = ((G.adjMatrix ℝ).charpoly).roots.count 0 := by
  rw [nullity_def, G.finrank_eigenspace_eq_eigenvalueMultiplicity 0, eigenvalueMultiplicity_def,
    spectrumMultiset_def]

/-- Rank-nullity identity for the real adjacency matrix: `G.nullity + (G.adjMatrix ℝ).rank = |V|`.
-/
theorem nullity_add_rank_adjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (nullity G) + (G.adjMatrix ℝ).rank = Fintype.card V := by
  have hrn := (G.adjMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [show LinearMap.ker (G.adjMatrix ℝ).mulVecLin = G.eigenspace 0 by
      ext x; simp [mem_eigenspace_iff, LinearMap.mem_ker],
    ← nullity_def, Module.finrank_pi, ← Matrix.rank] at hrn; omega

/-- A graph on an empty vertex type has nullity `0`. -/
theorem nullity_eq_zero_of_isEmpty [Fintype V] [DecidableEq V] [IsEmpty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (nullity G) = 0 := by
  rw [nullity_eq_count_roots, G.charpoly_adjMatrix_of_isEmpty ℝ, Polynomial.roots_one]; simp

/-- Any simple graph on a single-vertex (`Unique`) type has nullity `1`. -/
theorem nullity_of_unique [Fintype V] [DecidableEq V] [Unique V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (nullity G) = 1 := by
  rw [nullity_eq_count_roots, G.charpoly_adjMatrix_of_unique ℝ, Polynomial.roots_X,
    Multiset.count_singleton_self]

/-- Graph isomorphisms preserve nullity. -/
theorem Iso.nullity_eq {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (nullity G) = (nullity H) := by
  rw [nullity_def, nullity_def, (e.eigenspaceLinearEquiv 0).finrank_eq]

/-- Nullity is additive over disjoint graph sums: `(G ⊕g H).nullity = G.nullity + H.nullity`. -/
theorem nullity_sum {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (nullity (G ⊕g H)) = (nullity G) + (nullity H) := by
  rw [nullity_eq_count_roots, nullity_eq_count_roots, nullity_eq_count_roots,
    charpoly_adjMatrix_sum, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero), Multiset.count_add]

/-- A finite simple graph `G` is **singular** if `0` is a root of `(G.adjMatrix ℝ).charpoly`. -/
def IsSingular (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  (G.adjMatrix ℝ).charpoly.IsRoot 0

/-- Definitional expansion of `IsSingular`. -/
theorem isSingular_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (IsSingular G) ↔ (G.adjMatrix ℝ).charpoly.IsRoot 0 := Iff.rfl

/-- Characterization of `IsSingular`. -/
@[simp, grind =] theorem isSingular_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (IsSingular G) ↔ (G.adjMatrix ℝ).charpoly.IsRoot 0 := Iff.rfl

/-- A finite simple graph is singular if and only if its nullity is positive. -/
theorem isSingular_iff_nullity_pos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (IsSingular G) ↔ 0 < (nullity G) := by
  rw [isSingular_def, nullity_eq_count_roots, Multiset.count_pos,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]

/-- A finite simple graph is singular if and only if `(G.adjMatrix ℝ).det = 0`. -/
theorem isSingular_iff_det_eq_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (IsSingular G) ↔ (G.adjMatrix ℝ).det = 0 := by
  have he := congrArg (Polynomial.eval (0 : ℝ)) (G.signedAdjCharpoly_eq_neg_one_pow_mul_charpoly ℝ)
  rw [eval_zero_signedAdjCharpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one] at he
  rw [isSingular_def, Polynomial.IsRoot.def, he, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num))]

/-- `G.IsSingular` holds iff `0` is a root of `(G.univAdjMatrix 1 0 0 0).charpoly`. -/
theorem isSingular_iff_isRoot_univAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (IsSingular G) ↔ ((univAdjMatrix G) 1 0 0 0).charpoly.IsRoot 0 := by
  rw [isSingular_def, (univAdjMatrix_adj G)]

/-- Every singular finite simple graph has a nonempty vertex set. -/
theorem IsSingular.nonempty {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hsing : (IsSingular G)) : Nonempty V := by
  by_contra hne; have : IsEmpty V := not_nonempty_iff.mp hne
  exact Nat.lt_irrefl 0 (by simpa [(nullity_eq_zero_of_isEmpty G)] using
    (isSingular_iff_nullity_pos G).mp hsing)

end NullityAndSingular

section MinimalConfigAndSlim

variable {V : Type*}

/-- A finite simple graph `G` is a **minimal configuration (MC)** (Sciriha 1998) if it is
singular and either `|V| = 1` ($K_1$) or `3 ≤ |V|` with `G.nullity = 1`, edgeless periphery
`G.induce (G.coreForbiddenVertices 1 0 0 0 0) = ⊥`, and `|CFV_0| + 1 = η(G[CV_0])`. -/
def IsMinimalConfig (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  let _ : Fintype ↑((coreVertices G) 1 0 0 0 0) := Fintype.ofFinite _
  (IsSingular G) ∧ (Fintype.card V = 1 ∨ (3 ≤ Fintype.card V ∧ (nullity G) = 1 ∧
    G.induce ((coreForbiddenVertices G) 1 0 0 0 0) = ⊥ ∧
    ((coreForbiddenVertices G) 1 0 0 0 0).ncard + 1 =
      nullity (G.induce ((coreVertices G) 1 0 0 0 0))))

/-- Definitional expansion of `IsMinimalConfig`. -/
theorem isMinimalConfig_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (IsMinimalConfig G) ↔ let _ : Fintype ↑((coreVertices G) 1 0 0 0 0) := Fintype.ofFinite _
      (IsSingular G) ∧ (Fintype.card V = 1 ∨ (3 ≤ Fintype.card V ∧ (nullity G) = 1 ∧
        G.induce ((coreForbiddenVertices G) 1 0 0 0 0) = ⊥ ∧
          ((coreForbiddenVertices G) 1 0 0 0 0).ncard
          + 1 = (nullity (G.induce ((coreVertices G) 1 0 0 0 0))))) := Iff.rfl

/-- Characterization of `IsMinimalConfig` using an ambient `Fintype` instance on
`G.coreVertices 1 0 0 0 0`. -/
theorem isMinimalConfig_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype ↑((coreVertices G) 1 0 0 0 0)] :
    (IsMinimalConfig G) ↔ (IsSingular G) ∧ (Fintype.card V = 1 ∨
      (3 ≤ Fintype.card V ∧ (nullity G) = 1 ∧ G.induce ((coreForbiddenVertices G) 1 0 0 0 0) = ⊥ ∧
        ((coreForbiddenVertices G) 1 0 0 0 0).ncard + 1 =
          (nullity (G.induce ((coreVertices G) 1 0 0 0 0))))) := by
  rw [isMinimalConfig_def]; dsimp only
  rw [nullity_inst_congr (G.induce ((coreVertices G) 1 0 0 0 0)) (Fintype.ofFinite _)]

private lemma sum_neighborFinset_induce_of_closed (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {S : Set V} [Fintype ↑S]
    (hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) (f : V → ℝ) (z : ↑S) :
    ∑ y ∈ (G.induce S).neighborFinset z, f y.1 = ∑ w ∈ G.neighborFinset z.1, f w :=
  Finset.sum_bij (fun y _ ↦ y.1) (fun _ hy ↦ by simpa [mem_neighborFinset] using hy)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, hclosed z.1 z.2 w
      ((mem_neighborFinset G z.1 w).mp hw)⟩, by simpa [mem_neighborFinset] using hw, rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def extendComponentZero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype ↑C.supp] :
    (G.induce C.supp).eigenspace 0 →ₗ[ℝ] G.eigenspace 0 where
  toFun f := ⟨fun w ↦ if hw : w ∈ C.supp then f.1 ⟨w, hw⟩ else 0, by
    rw [mem_eigenspace_iff_sum_neighborFinset]; intro w; rw [zero_mul]
    by_cases hw : w ∈ C.supp
    · have hC := ((G.induce C.supp).mem_eigenspace_iff_sum_neighborFinset 0 f.1).mp f.2 ⟨w, hw⟩
      rw [zero_mul] at hC
      rw [show (∑ b ∈ G.neighborFinset w, if hb : b ∈ C.supp then f.1 ⟨b, hb⟩ else 0) =
          ∑ y ∈ (G.induce C.supp).neighborFinset ⟨w, hw⟩, f.1 y from Finset.sum_bij
          (fun b hb ↦ ⟨b, (C.mem_supp_congr_adj ((mem_neighborFinset G w b).mp hb)).mp hw⟩)
          (fun _ hb ↦ by simpa [mem_neighborFinset] using hb)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y hy ↦ ⟨y.1, by simpa [mem_neighborFinset] using hy, Subtype.ext rfl⟩)
          (fun b hb ↦ by
            simp [(C.mem_supp_congr_adj ((mem_neighborFinset G w b).mp hb)).mp hw]), hC]
    · exact Finset.sum_eq_zero fun b hb ↦ by
        simp [show b ∉ C.supp from fun hm ↦
          hw ((C.mem_supp_congr_adj ((mem_neighborFinset G w b).mp hb)).mpr hm)]⟩
  map_add' _ _ := by ext w; by_cases hw : w ∈ C.supp <;> simp [hw]
  map_smul' _ _ := by ext w; by_cases hw : w ∈ C.supp <;> simp [hw]

/-- Every minimal configuration is connected (Sciriha, 1998). -/
theorem IsMinimalConfig.connected {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hmc : (IsMinimalConfig G)) : G.Connected := by
  classical
  rw [isMinimalConfig_iff] at hmc
  rcases hmc.2 with hcard1 | ⟨hcard3, hnull1, hbot, -⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact ⟨fun u v ↦ by
      rw [@Subsingleton.elim V (Fintype.card_le_one_iff_subsingleton.mp (by omega)) u v]⟩
  · by_contra hnotconn; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hnp : ¬ G.Preconnected := fun h ↦ hnotconn ⟨h⟩
    simp only [Preconnected, not_forall] at hnp; obtain ⟨u, v, huv⟩ := hnp
    let C₁ := G.connectedComponentMk u; let C₂ := G.connectedComponentMk v
    have hdisj : ∀ w : V, ¬ (w ∈ C₁.supp ∧ w ∈ C₂.supp) := fun w ⟨hw₁, hw₂⟩ ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hw₁ hw₂
      exact huv (ConnectedComponent.eq.mp (hw₁.symm.trans hw₂))
    let Φ := (extendComponentZero G C₁).comp (LinearMap.fst ℝ _ _) +
      (extendComponentZero G C₂).comp (LinearMap.snd ℝ _ _)
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨f₁, f₂⟩ hf
      have hf' : ∀ w : V, (if hw : w ∈ C₁.supp then f₁.1 ⟨w, hw⟩ else 0) +
          (if hw : w ∈ C₂.supp then f₂.1 ⟨w, hw⟩ else 0) = 0 := fun w ↦ by
        simpa [Φ, extendComponentZero] using congrFun (congrArg Subtype.val hf) w
      ext x
      · simpa [x.2, show x.1 ∉ C₂.supp from fun h2 ↦ hdisj x.1 ⟨x.2, h2⟩] using hf' x.1
      · simpa [show x.1 ∉ C₁.supp from fun h1 ↦ hdisj x.1 ⟨h1, x.2⟩, x.2] using hf' x.1
    have hle_null : (nullity (G.induce C₁.supp)) + (nullity (G.induce C₂.supp)) ≤ (nullity G) :=
      by have hfin := Φ.finrank_le_finrank_of_injective hΦ_inj
         rwa [Module.finrank_prod, ← nullity_def, ← nullity_def, ← nullity_def] at hfin
    suffices hc : ∀ (C : G.ConnectedComponent) [Fintype ↑C.supp],
        (nullity (G.induce C.supp)) = 0 → False by
      rcases (by omega : (nullity (G.induce C₁.supp)) = 0 ∨
          (nullity (G.induce C₂.supp)) = 0) with h1 | h2
      · exact hc C₁ h1
      · exact hc C₂ h2
    intro C _ hCnull
    have hsub_cfv : C.supp ⊆ (coreForbiddenVertices G) 1 0 0 0 0 := fun w hwC hwCV ↦ by
      rw [isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at hwCV
      obtain ⟨x, hx0, hxw⟩ := hwCV
      have hxC : (fun z : ↑C.supp ↦ x z.1) ∈ (G.induce C.supp).eigenspace 0 := by
        rw [mem_eigenspace_iff_sum_neighborFinset]; intro z
        rw [zero_mul, sum_neighborFinset_induce_of_closed G
          (fun _ ha _ hab ↦ (C.mem_supp_congr_adj hab).mp ha) x z]
        simpa using (G.mem_eigenspace_iff_sum_neighborFinset 0 x).mp hx0 z.1
      have hbotE : (G.induce C.supp).eigenspace 0 = ⊥ :=
        Submodule.finrank_eq_zero.mp (by simpa [nullity_def] using hCnull)
      have hxC' : (fun z : ↑C.supp ↦ x z.1) ∈ (⊥ : Submodule ℝ (↑C.supp → ℝ)) := hbotE ▸ hxC
      simp only [Submodule.mem_bot] at hxC'; exact hxw (congrFun hxC' ⟨w, hwC⟩)
    have : Subsingleton ↑C.supp := ⟨fun a b ↦ by
      obtain ⟨p⟩ := C.connected_toSimpleGraph.preconnected a b; cases p with
      | nil => rfl
      | @cons _ w _ hadj _ => exact False.elim (by
          change (G.induce ((coreForbiddenVertices G) 1 0 0 0 0)).Adj
            ⟨a.1, hsub_cfv a.2⟩ ⟨w.1, hsub_cfv w.2⟩ at hadj
          rw [hbot] at hadj; exact hadj)⟩
    have : Unique ↑C.supp := ⟨⟨⟨C.out, C.out_eq⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have := (nullity_of_unique (G.induce C.supp)); omega

/-- A connected singular graph `G` is a **slim graph** if `CFV_0` for `U = A` coincides with the
unit-distance core layer `V_{0, 1}`. -/
def IsSlimGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ (IsSingular G) ∧ (coreForbiddenVertices G) 1 0 0 0 0 = (coreDistLayer G) 1 0 0 0 0 1

/-- Definitional expansion of `IsSlimGraph`. -/
theorem isSlimGraph_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (IsSlimGraph G) ↔ G.Connected ∧ (IsSingular G) ∧
      (coreForbiddenVertices G) 1 0 0 0 0 = (coreDistLayer G) 1 0 0 0 0 1 := Iff.rfl

/-- Characterization of `IsSlimGraph`. -/
@[simp, grind =] theorem isSlimGraph_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (IsSlimGraph G) ↔ G.Connected ∧ (IsSingular G) ∧
      (coreForbiddenVertices G) 1 0 0 0 0 = (coreDistLayer G) 1 0 0 0 0 1 := Iff.rfl

/-- A connected singular graph `G` is slim iff `G.maxCoreDist 1 0 0 0 0 ≤ 1`. -/
theorem isSlimGraph_iff_maxCoreDist_le_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hsing : (IsSingular G)) :
    (IsSlimGraph G) ↔ (maxCoreDist G) 1 0 0 0 0 ≤ 1 := by
  have hlam := (isSingular_iff_isRoot_univAdjMatrix G).mp hsing
  rw [isSlimGraph_def, and_iff_right hconn, and_iff_right hsing]; constructor
  · intro heq; rw [maxCoreDist_def]; refine Finset.sup_le fun v _ ↦ ?_
    by_cases hv : v ∈ (coreVertices G) 1 0 0 0 0
    · rw [((coreDist_eq_zero_iff G) 1 0 0 0 0 hconn hlam v).mpr hv]; exact zero_le_one
    · have hvcfv : v ∈ (coreForbiddenVertices G) 1 0 0 0 0 := hv
      rw [heq, mem_coreDistLayer_iff] at hvcfv; exact hvcfv.le
  · intro hmax; ext v; rw [mem_coreForbiddenVertices_iff, mem_coreDistLayer_iff,
      ← mem_coreVertices_iff, ← (coreDist_eq_zero_iff G) 1 0 0 0 0 hconn hlam v]
    have := ((coreDist_le_maxCoreDist G) 1 0 0 0 0 v).trans hmax; omega

/-- On a slim graph with an independent `0`-core vertex set `CV_0`, the
`0`-core-forbidden set `CFV_0` equals `{v | ∃ u ∈ CV_0, G.Adj u v}`. -/
theorem IsSlimGraph.coreForbiddenVertices_eq_neighbors {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hslim : (IsSlimGraph G)) (hind : G.IsIndepSet ((coreVertices G) 1 0 0 0 0)) :
    (coreForbiddenVertices G) 1 0 0 0 0 =
      {v : V | ∃ u ∈ (coreVertices G) 1 0 0 0 0, G.Adj u v} := by
  have hlam := (isSingular_iff_isRoot_univAdjMatrix G).mp hslim.2.1
  ext v; simp only [Set.mem_ofPred_eq]; constructor
  · intro hv; rw [hslim.2.2, mem_coreDistLayer_iff] at hv
    obtain ⟨u, hadj, hu⟩ :=
      (exists_adj_coreDist_pred_of_pos G) 1 0 0 0 0 hslim.1 hlam (v := v) (by omega)
    exact ⟨u, ((coreDist_eq_zero_iff G) 1 0 0 0 0 hslim.1 hlam u).mp (by omega), hadj.symm⟩
  · rintro ⟨u, hu, hadj⟩ hvCV; exact hind hu hvCV hadj.ne hadj

/-- Unshifted minimum-entropy characterization of slim graphs: a connected singular
graph `G` is slim iff `I_0 = cdpEntropyLowerBound |V| |CV_0|`. -/
theorem isSlimGraph_iff_cdpEntropy_eq_lowerBound (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hsing : (IsSingular G)) :
    (IsSlimGraph G) ↔ (cdpEntropy G) 1 0 0 0 0 =
      cdpEntropyLowerBound (Fintype.card V) ((coreVertices G) 1 0 0 0 0).ncard := by
  have hlam := (isSingular_iff_isRoot_univAdjMatrix G).mp hsing; have : Nonempty V := hconn.nonempty
  have hle_sum := (maxCoreDist_add_ncard_coreVertices_le G) 1 0 0 0 0 hconn hlam
  rw [(isSlimGraph_iff_maxCoreDist_le_one G) hconn hsing]
  rcases eq_or_lt_of_le (by omega : ((coreVertices G) 1 0 0 0 0).ncard ≤ Fintype.card V) with
    hkn | hk_lt
  · have hD0 : (maxCoreDist G) 1 0 0 0 0 = 0 := by omega
    rw [hD0, ((cdpEntropy_eq_zero_of_ncard_coreVertices_eq_card G) 1 0 0 0 0 hconn hlam hkn).1, hkn,
      cdpEntropyLowerBound_self Fintype.card_pos]; simp
  · have hD_pos : 0 < (maxCoreDist G) 1 0 0 0 0 := by
      by_contra h0; have hD0 : (maxCoreDist G) 1 0 0 0 0 = 0 := by omega
      rw [show ((coreVertices G) 1 0 0 0 0).ncard = Fintype.card V by
        rw [show (coreVertices G) 1 0 0 0 0 = Set.univ from Set.eq_univ_of_forall fun v ↦
            ((coreDist_eq_zero_iff G) 1 0 0 0 0 hconn hlam v).mp
              (Nat.eq_zero_of_le_zero (((coreDist_le_maxCoreDist G) 1 0 0 0 0 v).trans_eq hD0)),
          Set.ncard_univ, Nat.card_eq_fintype_card]] at hk_lt; omega
    rw [(cdpEntropy_eq_lowerBound_iff_maxCoreDist_eq_one G) 1 0 0 0 0 hconn hlam hk_lt]; omega

/-- Shifted minimum-entropy characterization of slim graphs: a connected
singular graph `G` is slim iff `I_0 + (k / n) * log (k / n) = cdpEntropyLowerShiftBound n k`. -/
theorem isSlimGraph_iff_cdpEntropy_add_eq_lowerShiftBound (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hsing : (IsSingular G)) :
    let n := Fintype.card V; let k := ((coreVertices G) 1 0 0 0 0).ncard
    (IsSlimGraph G) ↔ (cdpEntropy G) 1 0 0 0 0 + ((k : ℝ) / n) * Real.log ((k : ℝ) / n) =
      cdpEntropyLowerShiftBound n k := by
  intro n k; have : Nonempty V := hconn.nonempty
  have hk_le : k ≤ n :=
    ((minmaxBdds G) 1 0 0 0 0 hconn ((isSingular_iff_isRoot_univAdjMatrix G).mp hsing)).2.1
  rw [(isSlimGraph_iff_cdpEntropy_eq_lowerBound G) hconn hsing,
    cdpEntropyLowerBound_eq_negMulLog_add_shift Fintype.card_pos hk_le, Real.negMulLog]
  exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linarith⟩

/-- Base-`b` (`1 < b`) minimum-entropy characterization of slim graphs: a connected singular
graph `G` is slim iff `I_0 / log b = cdpEntropyLowerBound |V| |CV_0| / log b`. -/
theorem isSlimGraph_iff_cdpEntropyBase_eq_lowerBound (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hsing : (IsSingular G))
    {b : ℝ} (hb : 1 < b) : (IsSlimGraph G) ↔ (cdpEntropyBase G) 1 0 0 0 0 b =
      cdpEntropyLowerBound (Fintype.card V) ((coreVertices G) 1 0 0 0 0).ncard / Real.log b := by
  rw [cdpEntropyBase_def, div_left_inj₀ (Real.log_pos hb).ne']
  exact (isSlimGraph_iff_cdpEntropy_eq_lowerBound G) hconn hsing

/-- Every minimal configuration is a slim graph. -/
theorem IsMinimalConfig.isSlimGraph {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hmc : (IsMinimalConfig G)) : (IsSlimGraph G) := by
  have hconn := hmc.connected
  classical
  rw [isMinimalConfig_iff] at hmc
  have hsing := hmc.1; have hlam := (isSingular_iff_isRoot_univAdjMatrix G).mp hsing
  rw [(isSlimGraph_iff_maxCoreDist_le_one G) hconn hsing]
  rcases hmc.2 with hcard1 | ⟨-, -, hbot, -⟩
  · exact ((maxCoreDist_le_diam G) 1 0 0 0 0 hconn hlam).trans
      (by rw [diam_eq_zero.mpr (Or.inr (Fintype.card_le_one_iff_subsingleton.mp (by omega)))]
          exact zero_le_one)
  · rw [maxCoreDist_def]; refine Finset.sup_le fun v _ ↦ ?_; by_contra hgt
    obtain ⟨w, hadj, hw⟩ := (exists_adj_coreDist_pred_of_pos G) 1 0 0 0 0 hconn hlam
      (by omega : 0 < (coreDist G) 1 0 0 0 0 v)
    have hm : ∀ z, (coreDist G) 1 0 0 0 0 z ≠ 0 →
        z ∈ (coreForbiddenVertices G) 1 0 0 0 0 := fun z hz ↦
      by rwa [mem_coreForbiddenVertices_iff, ← mem_coreVertices_iff,
        ← (coreDist_eq_zero_iff G) 1 0 0 0 0 hconn hlam z]
    have h' : (G.induce ((coreForbiddenVertices G) 1 0 0 0 0)).Adj
        ⟨v, hm v (by omega)⟩ ⟨w, hm w (by omega)⟩ := hadj
    rw [hbot] at h'; exact h'

/-- Every minimal configuration attains `cdpEntropyLowerBound |V| |CV_0|`. -/
theorem IsMinimalConfig.cdpEntropy_eq_lowerBound {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hmc : (IsMinimalConfig G)) : (cdpEntropy G) 1 0 0 0 0 =
      cdpEntropyLowerBound (Fintype.card V) ((coreVertices G) 1 0 0 0 0).ncard :=
  ((isSlimGraph_iff_cdpEntropy_eq_lowerBound G) hmc.connected hmc.isSlimGraph.2.1).mp
    hmc.isSlimGraph

/-- Base-`b` (`1 < b`) version of `IsMinimalConfig.cdpEntropy_eq_lowerBound`. -/
theorem IsMinimalConfig.cdpEntropyBase_eq_lowerBound {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hmc : (IsMinimalConfig G)) {b : ℝ} (hb : 1 < b) :
    (cdpEntropyBase G) 1 0 0 0 0 b =
      cdpEntropyLowerBound (Fintype.card V) ((coreVertices G) 1 0 0 0 0).ncard / Real.log b :=
  ((isSlimGraph_iff_cdpEntropyBase_eq_lowerBound G) hmc.connected hmc.isSlimGraph.2.1 hb).mp
    hmc.isSlimGraph

/-- On a bipartite minimal configuration, the `0`-core vertex set `CV_0` is an independent set. -/
theorem IsMinimalConfig.isIndepSet_coreVertices_of_colorable {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hmc : (IsMinimalConfig G)) (hbip : G.Colorable 2) :
    G.IsIndepSet ((coreVertices G) 1 0 0 0 0) := by
  classical
  rw [isMinimalConfig_iff] at hmc
  rcases hmc.2 with hcard1 | ⟨-, hnull1, -⟩
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    intro u _ v _ huv; exact absurd (Subsingleton.elim u v) huv
  · obtain ⟨c⟩ := hbip
    have hsplit : ∀ x ∈ G.eigenspace 0,
        (fun v ↦ if c v = 0 then x v else 0) ∈ G.eigenspace 0 := fun x hx ↦ by
      rw [mem_eigenspace_iff_sum_neighborFinset] at hx ⊢; intro v; rw [zero_mul]
      by_cases hcv : c v = 0
      · exact Finset.sum_eq_zero fun w hw ↦ by
          simp [show c w ≠ 0 from hcv ▸ (c.valid ((mem_neighborFinset G v w).mp hw)).symm]
      · have hsum : ∑ w ∈ G.neighborFinset v, (if c w = 0 then x w else 0) =
            ∑ w ∈ G.neighborFinset v, x w := Finset.sum_congr rfl fun w hw ↦ by
          have hcne := c.valid ((mem_neighborFinset G v w).mp hw)
          have hcw : c w = 0 := Fin.ext (by
            have := (c v).isLt; have := (c w).isLt
            have : (c v).val ≠ 0 := fun h ↦ hcv (Fin.ext h)
            have : (c v).val ≠ (c w).val := fun h ↦ hcne (Fin.ext h); omega)
          simp [hcw]
        rw [hsum]; simpa using hx v
    have hnt : Nontrivial (G.eigenspace 0) := Submodule.nontrivial_iff_ne_bot.mpr fun hb ↦ by
      have : (nullity G) = 0 := by rw [nullity_def, hb, finrank_bot]
      omega
    obtain ⟨⟨x₀, hx₀E⟩, hx₀ne⟩ := exists_ne (0 : G.eigenspace 0)
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp (fun h ↦ hx₀ne (Subtype.ext h))
    let x₀0 : V → ℝ := fun v ↦ if c v = 0 then x₀ v else 0
    have hspan : ∀ x ∈ G.eigenspace 0, ∃ r : ℝ, x = r • x₀ := fun x hx ↦ by
      obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x₀, hx₀E⟩ hx₀ne).mp
        (show Module.finrank ℝ (G.eigenspace 0) = 1 by rwa [← nullity_def]) ⟨x, hx⟩
      exact ⟨r, (congrArg Subtype.val hr).symm⟩
    obtain ⟨r, hr⟩ := hspan x₀0 (hsplit x₀ hx₀E)
    have hcol_const : ∃ b : Fin 2, ∀ w : V, x₀ w ≠ 0 → c w = b := by
      by_cases hcv₀ : c v₀ = 0
      · refine ⟨0, fun w hw ↦ by_contra fun hcw ↦ ?_⟩
        have hr1 : r = 1 := mul_left_cancel₀ hv₀ (by
          have h0 := congrFun hr v₀
          simp only [x₀0, hcv₀, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h0; linarith)
        have h1 := congrFun hr w
        simp only [x₀0, hcw, ↓reduceIte, hr1, one_smul] at h1; exact hw h1.symm
      · refine ⟨1, fun w hw ↦ by_contra fun hcw ↦ ?_⟩
        have hr0 : r = 0 := (mul_eq_zero.mp (by
          have h0 := congrFun hr v₀
          simp only [x₀0, hcv₀, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h0
          exact h0.symm)).resolve_right hv₀
        have hcw0 : c w = 0 := Fin.ext
          (by have := (c w).isLt; have : (c w).val ≠ 1 := fun h ↦ hcw (Fin.ext h); omega)
        have h1 := congrFun hr w
        simp only [x₀0, hcw0, ↓reduceIte, hr0, zero_smul, Pi.zero_apply] at h1; exact hw h1
    obtain ⟨b, hb⟩ := hcol_const; intro u hu v hv _ hadj
    rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at hu hv
    obtain ⟨xu, hxuE, hxu⟩ := hu; obtain ⟨xv, hxvE, hxv⟩ := hv
    obtain ⟨ru, rfl⟩ := hspan xu hxuE; obtain ⟨rv, rfl⟩ := hspan xv hxvE
    exact c.valid hadj ((hb u fun hz ↦ hxu (by simp [hz])).trans
      (hb v fun hz ↦ hxv (by simp [hz])).symm)

/-- `pathGraph 3` is `2`-colorable (bipartite). -/
theorem colorable_two_pathGraph_three : (pathGraph 3).Colorable 2 := by
  refine ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]

/-- `pathGraph 3` is a minimal configuration. -/
theorem isMinimalConfig_pathGraph_three : (IsMinimalConfig (pathGraph 3)) := by
  classical
  rw [isMinimalConfig_iff]
  have hsing := (isSingular_iff_isRoot_univAdjMatrix (pathGraph 3)).mpr
    isRoot_zero_univAdjMatrix_pathGraph_three
  have hnull : (nullity (pathGraph 3)) = 1 := by
    rw [nullity_eq_count_roots, ← (univAdjMatrix_adj (pathGraph 3)),
      charpoly_univAdjMatrix_pathGraph_three]
    have hne0 : (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [show Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) = Polynomial.X *
        ((Polynomial.X - Polynomial.C (Real.sqrt 2)) *
          (Polynomial.X - Polynomial.C (-Real.sqrt 2))) by
      rw [show Polynomial.C (2 : ℝ) = Polynomial.C (Real.sqrt 2) ^ 2 by
          rw [← map_pow, Real.sq_sqrt (by norm_num)]]; simp only [map_neg]; ring,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hne0), Polynomial.roots_X,
      Polynomial.roots_mul hne0, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; simp [hs, hs.symm]
  have hbotP : (pathGraph 3).induce ((coreForbiddenVertices (pathGraph 3)) 1 0 0 0 0) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; rw [coreForbiddenVertices_pathGraph_three] at hu hv; subst hu hv; simp
  have hbotF : (pathGraph 3).induce ((coreVertices (pathGraph 3)) 1 0 0 0 0) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; rw [coreVertices_pathGraph_three] at hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [pathGraph_adj]
  have hnullF : (nullity ((pathGraph 3).induce ((coreVertices (pathGraph 3)) 1 0 0 0 0))) = 2 := by
    have hbotE : ((pathGraph 3).induce ((coreVertices (pathGraph 3)) 1 0 0 0 0)).eigenspace 0 = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ (mem_eigenspace_iff_sum_neighborFinset _ 0 x).mpr fun v ↦ by
        rw [zero_mul]; exact Finset.sum_eq_zero fun w hw ↦
          False.elim (by have h := (mem_neighborFinset _ v w).mp hw; rw [hbotF] at h; exact h)
    rw [nullity_def, hbotE, finrank_top, Module.finrank_pi, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, coreVertices_pathGraph_three]; exact Set.ncard_pair (by decide)
  have hcardP : ((coreForbiddenVertices (pathGraph 3)) 1 0 0 0 0).ncard = 1 := by
    rw [coreForbiddenVertices_pathGraph_three, Set.ncard_singleton]
  exact ⟨hsing, Or.inr ⟨by decide, hnull, hbotP, by omega⟩⟩

/-- `pathGraph 3` is a slim graph. -/
theorem isSlimGraph_pathGraph_three : (IsSlimGraph (pathGraph 3)) :=
  isMinimalConfig_pathGraph_three.isSlimGraph

private lemma cycleGraph_four_neighborFinset (i : Fin 4) : (cycleGraph 4).neighborFinset i =
    match i with | 0 => {1, 3} | 1 => {0, 2} | 2 => {1, 3} | 3 => {0, 2} := by
  fin_cases i <;> decide

private lemma cycleGraph_four_eigenvector_zero :
    (cycleGraph 4).adjMatrix ℝ *ᵥ (![1, 0, -1, 0] : Fin 4 → ℝ) = 0 := by
  ext i; rw [adjMatrix_mulVec_apply, cycleGraph_four_neighborFinset i]; fin_cases i <;> norm_num

private lemma cycleGraph_four_eigenvector_zero' :
    (cycleGraph 4).adjMatrix ℝ *ᵥ (![0, 1, 0, -1] : Fin 4 → ℝ) = 0 := by
  ext i; rw [adjMatrix_mulVec_apply, cycleGraph_four_neighborFinset i]; fin_cases i <;> norm_num

/-- `cycleGraph 4` is a slim graph with `|CV_0| = 4 = |V|` and `I_0 = 0 = cdpEntropyLowerBound 4 4`.
-/
theorem isSlimGraph_cycleGraph_four :
    (IsSlimGraph (cycleGraph 4)) ∧ ((coreVertices (cycleGraph 4)) 1 0 0 0 0).ncard = 4 ∧
      (cdpEntropy (cycleGraph 4)) 1 0 0 0 0 = cdpEntropyLowerBound 4 4 := by
  have hconn : (cycleGraph 4).Connected := ⟨fun u v ↦ by
    have hadj : ∀ i : Fin 3, (cycleGraph 4).Adj i.castSucc i.succ := by decide
    have hfrom0 : ∀ x : Fin 4, (cycleGraph 4).Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact .refl 0
      · exact (hadj 0).reachable
      · exact (hadj 0).reachable.trans (hadj 1).reachable
      · exact ((hadj 0).reachable.trans (hadj 1).reachable).trans (hadj 2).reachable
    exact (hfrom0 u).symm.trans (hfrom0 v)⟩
  have hsing : (IsSingular (cycleGraph 4)) := by
    rw [isSingular_iff_isRoot_univAdjMatrix, charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq]
    exact ⟨![1, 0, -1, 0], fun h ↦ by have := congrFun h 0; norm_num at this,
      by rw [univAdjMatrix_adj, zero_smul]; exact cycleGraph_four_eigenvector_zero⟩
  have hncard : ((coreVertices (cycleGraph 4)) 1 0 0 0 0).ncard = 4 := by
    rw [show (coreVertices (cycleGraph 4)) 1 0 0 0 0 = Set.univ from
      Set.eq_univ_of_forall fun v ↦ by
        rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq]
        simp_rw [mem_eigenspace_iff, zero_smul]; fin_cases v
        · exact ⟨![1, 0, -1, 0], cycleGraph_four_eigenvector_zero, by norm_num⟩
        · exact ⟨![0, 1, 0, -1], cycleGraph_four_eigenvector_zero', by norm_num⟩
        · exact ⟨![1, 0, -1, 0], cycleGraph_four_eigenvector_zero, by norm_num⟩
        · exact ⟨![0, 1, 0, -1], cycleGraph_four_eigenvector_zero', by norm_num⟩,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hlam := (isSingular_iff_isRoot_univAdjMatrix (cycleGraph 4)).mp hsing
  have hle := (maxCoreDist_add_ncard_coreVertices_le (cycleGraph 4)) 1 0 0 0 0 hconn hlam
  rw [hncard, Fintype.card_fin] at hle
  have hslim := ((isSlimGraph_iff_maxCoreDist_le_one (cycleGraph 4)) hconn hsing).mpr (by omega)
  have hent := ((isSlimGraph_iff_cdpEntropy_eq_lowerBound (cycleGraph 4)) hconn hsing).mp hslim
  rw [Fintype.card_fin, hncard] at hent; exact ⟨hslim, hncard, hent⟩

end MinimalConfigAndSlim

end Papers.arxiv_2012_04020
