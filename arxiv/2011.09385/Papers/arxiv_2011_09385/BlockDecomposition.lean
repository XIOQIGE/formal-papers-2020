module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2011_09385.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Block Decomposition, Almost-Similarity, and Properties of `K`

Formalization of Section 4 (Lubetzky–Peres subspace dimensions, Theorem 4.2, Remark 4) and
Proposition 5.2 (including the isolated-vertex counterexamples and sharp invertibility repair) for
Cory Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph*
(`arXiv:2011.09385v1`), strictly inside `namespace Papers.arxiv_2011_09385`, proved under standard
Lean axioms.

## Main declarations
- **Subspaces and dimensions**: `Papers.arxiv_2011_09385.tauNegEigenspace`,
  `Papers.arxiv_2011_09385.tauPosEigenspace`, `Papers.arxiv_2011_09385.headTailNull`,
  `Papers.arxiv_2011_09385.headTailNull_eq_ker_dartTailMatrix`,
  `Papers.arxiv_2011_09385.tauNegEigenspace_inf_tauPosEigenspace`,
  `Papers.arxiv_2011_09385.finrank_tauNegEigenspace_inf_headTailNull`,
  `Papers.arxiv_2011_09385.finrank_tauPosEigenspace_inf_headTailNull`.
- **Theorem 4.2 and Remark 4**: `Papers.arxiv_2011_09385.blockDiag₃`,
  `Papers.arxiv_2011_09385.blockDiag₃_def`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_mul_fromCols_almostSimilarity`,
  `Papers.arxiv_2011_09385.exists_almostSimilarity_matrix`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_mulVec_fromCols_dartHead_transpose_dartTail`,
  `Papers.arxiv_2011_09385.fromCols_dartHead_transpose_dartTail_mulVec_ne_zero`, plus
  `Papers.arxiv_2011_09385.tauNegEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_sub_one`
  and
  `Papers.arxiv_2011_09385.tauPosEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_add_one`
  for the `±1` Remark 4 inclusions.
- **Proposition 5.2**:
  `Papers.arxiv_2011_09385.eq_sumElim_of_iharaMatrix_mulVec_eq_smul`,
  `Papers.arxiv_2011_09385.one_mem_spectrum_iharaMatrix`,
  `Papers.arxiv_2011_09385.finrank_ker_iharaMatrix_sub_one`,
  `Papers.arxiv_2011_09385.finrank_ker_iharaMatrix`,
  `Papers.arxiv_2011_09385.isUnit_iharaMatrix_iff`,
  `Papers.arxiv_2011_09385.iharaMatrix_mul_inv_of_forall_degree_ne_one`,
  `Papers.arxiv_2011_09385.not_isUnit_iharaMatrix_iff_two_le_minDegree_bot_fin_one`,
  `Papers.arxiv_2011_09385.not_isUnit_iharaMatrix_iff_two_le_minDegree_triangle_sum_bot`.

## Source correspondence

`arXiv:2011.09385v1` — Section 4 Lubetzky–Peres subspace dimensions (`draft.tex:515-517`):
`tauNegEigenspace`, `tauPosEigenspace`, `headTailNull`, `headTailNull_eq_ker_dartTailMatrix`,
`tauNegEigenspace_inf_tauPosEigenspace`, `finrank_tauNegEigenspace_inf_headTailNull`,
`finrank_tauPosEigenspace_inf_headTailNull`; Theorem 4.2 (`draft.tex:523-544`):
`blockDiag₃`, `nonBacktrackingMatrix_mul_fromCols_almostSimilarity`,
`exists_almostSimilarity_matrix`; Remark 4 (`draft.tex:546-557`):
`nonBacktrackingMatrix_mulVec_fromCols_dartHead_transpose_dartTail`,
`fromCols_dartHead_transpose_dartTail_mulVec_ne_zero`,
`tauNegEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_sub_one`,
`tauPosEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_add_one`;
Proposition 5.2 (`draft.tex:572-580`):
(i) `eq_sumElim_of_iharaMatrix_mulVec_eq_smul`,
(ii) `one_mem_spectrum_iharaMatrix`, `finrank_ker_iharaMatrix_sub_one`,
(iii) `finrank_ker_iharaMatrix`,
(iv) `isUnit_iharaMatrix_iff`, `iharaMatrix_mul_inv_of_forall_degree_ne_one`,
`not_isUnit_iharaMatrix_iff_two_le_minDegree_bot_fin_one`,
`not_isUnit_iharaMatrix_iff_two_le_minDegree_triangle_sum_bot`.

## Formalization notes

Proposition 5.2(iv) (`draft.tex:578`, `arXiv:2011.09385v1`) states that `K` is invertible if and
only if `d_min ≥ 2`. This fails whenever `G` has isolated vertices (degree `0`), for which
`(D - I)` has diagonal entry `-1 ≠ 0` and `K` remains invertible despite `d_min = 0 < 2`. Both
`(⊥ : SimpleGraph (Fin 1))` and `completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))` are refuted
here, alongside the sharp repair `IsUnit (iharaMatrix G 𝔽) ↔ ∀ v : V, G.degree v ≠ 1` and its
explicit block inverse.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph

/-! ### 1. Lubetzky–Peres Subspaces and Dimension Formulas -/

section Subspaces

section Defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `(-1)`-eigenspace `ℰ_{-1} = ker (τ + I)` of the dart-reversal matrix `τ`. -/
def tauNegEigenspace (R : Type*) [CommRing R] : Submodule R (G.Dart → R) :=
  LinearMap.ker (dartRevMatrix G R + 1).toLin'

theorem tauNegEigenspace_def (R : Type*) [CommRing R] :
    tauNegEigenspace G R = LinearMap.ker (dartRevMatrix G R + 1).toLin' := by rfl

theorem mem_tauNegEigenspace_iff_mulVec {R : Type*} [CommRing R] (w : G.Dart → R) :
    w ∈ tauNegEigenspace G R ↔ dartRevMatrix G R *ᵥ w = -w := by
  rw [tauNegEigenspace_def, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec,
    Matrix.one_mulVec, add_eq_zero_iff_eq_neg]

@[simp, grind =]
theorem mem_tauNegEigenspace {R : Type*} [CommRing R] (w : G.Dart → R) :
    w ∈ tauNegEigenspace G R ↔ ∀ d : G.Dart, w d.symm = -w d := by
  rw [mem_tauNegEigenspace_iff_mulVec, funext_iff]
  simp only [dartRevMatrix_mulVec_apply, Pi.neg_apply]

/-- The `1`-eigenspace `ℰ_1 = ker (τ - I)` of the dart-reversal matrix `τ`. -/
def tauPosEigenspace (R : Type*) [CommRing R] : Submodule R (G.Dart → R) :=
  LinearMap.ker (dartRevMatrix G R - 1).toLin'

theorem tauPosEigenspace_def (R : Type*) [CommRing R] :
    tauPosEigenspace G R = LinearMap.ker (dartRevMatrix G R - 1).toLin' := by rfl

theorem mem_tauPosEigenspace_iff_mulVec {R : Type*} [CommRing R] (w : G.Dart → R) :
    w ∈ tauPosEigenspace G R ↔ dartRevMatrix G R *ᵥ w = w := by
  rw [tauPosEigenspace_def, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero]

@[simp, grind =]
theorem mem_tauPosEigenspace {R : Type*} [CommRing R] (w : G.Dart → R) :
    w ∈ tauPosEigenspace G R ↔ ∀ d : G.Dart, w d.symm = w d := by
  rw [mem_tauPosEigenspace_iff_mulVec, funext_iff]
  simp only [dartRevMatrix_mulVec_apply]

/-- The nullspace `Null(S * T)` of `dartHeadMatrix G R * dartTailMatrix G R`. -/
def headTailNull (R : Type*) [CommRing R] : Submodule R (G.Dart → R) :=
  LinearMap.ker (dartHeadMatrix G R * dartTailMatrix G R).toLin'

theorem headTailNull_def (R : Type*) [CommRing R] :
    headTailNull G R = LinearMap.ker (dartHeadMatrix G R * dartTailMatrix G R).toLin' := by rfl

/-- `Null(S * T) = Null(T)`: `S *ᵥ (T *ᵥ w) = 0 ↔ T *ᵥ w = 0` for all graphs and rings. -/
theorem headTailNull_eq_ker_dartTailMatrix (R : Type*) [CommRing R] :
    headTailNull G R = LinearMap.ker (dartTailMatrix G R).toLin' := by
  ext w
  rw [headTailNull_def, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply,
    Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    ext x
    by_cases hex : ∃ d : G.Dart, x = d.fst
    · obtain ⟨d, rfl⟩ := hex
      have hd := congrFun h d.symm
      rw [dartHeadMatrix_mulVec_apply] at hd
      simpa using hd
    · rw [dartTailMatrix_mulVec_apply, Finset.sum_eq_zero]
      · rfl
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact False.elim (hex ⟨d, hd⟩)
  · intro h
    rw [h, Matrix.mulVec_zero]

@[simp, grind =]
theorem mem_headTailNull_iff_dartTailMatrix {R : Type*} [CommRing R] (w : G.Dart → R) :
    w ∈ headTailNull G R ↔ dartTailMatrix G R *ᵥ w = 0 := by
  rw [headTailNull_eq_ker_dartTailMatrix, LinearMap.mem_ker, Matrix.toLin'_apply]

theorem mem_headTailNull {R : Type*} [CommRing R] (w : G.Dart → R) :
    w ∈ headTailNull G R ↔ ∀ x : V, ∑ d : G.Dart with x = d.fst, w d = 0 := by
  rw [mem_headTailNull_iff_dartTailMatrix, funext_iff]
  simp only [dartTailMatrix_mulVec_apply, Pi.zero_apply]

/-- When `2 ≠ 0`, `ℰ_{-1} ⊓ ℰ_1 = ⊥`. -/
theorem tauNegEigenspace_inf_tauPosEigenspace (𝔽 : Type*) [Field 𝔽] [NeZero (2 : 𝔽)] :
    tauNegEigenspace G 𝔽 ⊓ tauPosEigenspace G 𝔽 = ⊥ := by
  rw [eq_bot_iff]
  intro w ⟨hneg, hpos⟩
  rw [Submodule.mem_bot]
  ext d
  have h1 := (mem_tauNegEigenspace G w).mp hneg d
  have h2 := (mem_tauPosEigenspace G w).mp hpos d
  have hsum : (2 : 𝔽) * w d = 0 := by
    calc (2 : 𝔽) * w d = w d + w d := two_mul (w d)
      _ = -w d + w d := by rw [← h1, h2]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hsum).resolve_left (NeZero.ne (2 : 𝔽))
end Defs

/-! #### Orientation bijection and rank-nullity computation -/

section Orientations
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def canonDartOfEdge (e : G.edgeFinset) : G.Dart :=
  ⟨Quot.out e.val, by have h := G.mem_edgeFinset.mp e.prop; rwa [← Quot.out_eq e.val] at h⟩

private def edgeOfDart (d : G.Dart) : G.edgeFinset :=
  ⟨d.edge, G.mem_edgeFinset.mpr d.edge_mem⟩

private lemma edgeOfDart_canonDartOfEdge (e : G.edgeFinset) :
    edgeOfDart G (canonDartOfEdge G e) = e :=
  Subtype.ext (Quot.out_eq e.val)

private lemma edgeOfDart_symm (d : G.Dart) : edgeOfDart G d.symm = edgeOfDart G d :=
  Subtype.ext (Dart.edge_symm d)

private lemma dart_eq_or_eq_symm_canon (d : G.Dart) :
    d = canonDartOfEdge G (edgeOfDart G d) ∨
      d = (canonDartOfEdge G (edgeOfDart G d)).symm := by
  have he : d.edge = (canonDartOfEdge G (edgeOfDart G d)).edge :=
    (Quot.out_eq (edgeOfDart G d).val).symm
  exact (G.dart_edge_eq_iff d (canonDartOfEdge G (edgeOfDart G d))).mp he

private lemma edgeOfDart_eq_iff (d : G.Dart) (e : G.edgeFinset) :
    edgeOfDart G d = e ↔ d = canonDartOfEdge G e ∨ d = (canonDartOfEdge G e).symm := by
  constructor
  · intro h
    subst h
    exact dart_eq_or_eq_symm_canon G d
  · rintro (rfl | rfl)
    · exact edgeOfDart_canonDartOfEdge G e
    · rw [edgeOfDart_symm, edgeOfDart_canonDartOfEdge]
end Orientations

section DimProofs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def negEdgeEquiv (R : Type*) [CommRing R] :
    (G.edgeFinset → R) ≃ₗ[R] tauNegEigenspace G R := by
  classical
  refine
    { toFun := fun α ↦ ⟨fun d ↦
        if d = canonDartOfEdge G (edgeOfDart G d) then α (edgeOfDart G d)
        else -α (edgeOfDart G d), ?_⟩
      invFun := fun w e ↦ w.1 (canonDartOfEdge G e)
      map_add' := fun α β ↦ by
        ext d
        simp only [Submodule.coe_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c α ↦ by
        ext d
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      left_inv := fun α ↦ by
        ext e
        simp [edgeOfDart_canonDartOfEdge]
      right_inv := fun w ↦ by
        ext d
        dsimp only
        split_ifs with h
        · rw [← h]
        · have hds := (dart_eq_or_eq_symm_canon G d).resolve_left h
          have hmem := (mem_tauNegEigenspace G w.1).mp w.2 (canonDartOfEdge G (edgeOfDart G d))
          rw [hds, edgeOfDart_symm, edgeOfDart_canonDartOfEdge, hmem] }
  · rw [mem_tauNegEigenspace]
    intro d
    set e := edgeOfDart G d
    set d₀ := canonDartOfEdge G e
    have hcanon : canonDartOfEdge G (edgeOfDart G d.symm) = d₀ := by
      rw [edgeOfDart_symm]
    have hed : edgeOfDart G d.symm = e := edgeOfDart_symm G d
    change (if d.symm = canonDartOfEdge G (edgeOfDart G d.symm) then α (edgeOfDart G d.symm)
      else -α (edgeOfDart G d.symm)) = -(if d = d₀ then α e else -α e)
    rw [hcanon, hed]
    rcases dart_eq_or_eq_symm_canon G d with h | h
    · have hds : d.symm = d₀.symm := congrArg Dart.symm h
      rw [ite_eq_right (by rw [hds]; exact d₀.symm_ne), ite_eq_left h]
    · have hds : d.symm = d₀ := by rw [h, Dart.symm_symm]
      rw [ite_eq_left hds, ite_eq_right (by rw [h]; exact d₀.symm_ne), neg_neg]

private noncomputable def posEdgeEquiv (R : Type*) [CommRing R] :
    (G.edgeFinset → R) ≃ₗ[R] tauPosEigenspace G R where
  toFun α := ⟨fun d ↦ α (edgeOfDart G d), by
    rw [mem_tauPosEigenspace]
    intro d
    rw [edgeOfDart_symm]⟩
  invFun w e := w.1 (canonDartOfEdge G e)
  map_add' α β := by ext d; rfl
  map_smul' c α := by ext d; rfl
  left_inv α := by ext e; simp [edgeOfDart_canonDartOfEdge]
  right_inv w := by
    ext d
    dsimp only
    rcases dart_eq_or_eq_symm_canon G d with hd | hd
    · nth_rw 2 [hd]
    · nth_rw 2 [hd]
      exact ((mem_tauPosEigenspace G w.1).mp w.2 _).symm

private noncomputable def negEdgeTailMap (R : Type*) [CommRing R] :
    (G.edgeFinset → R) →ₗ[R] (V → R) :=
  (dartTailMatrix G R).toLin'.comp
    ((tauNegEigenspace G R).subtype.comp (negEdgeEquiv G R).toLinearMap)

private noncomputable def posEdgeTailMap (R : Type*) [CommRing R] :
    (G.edgeFinset → R) →ₗ[R] (V → R) :=
  (dartTailMatrix G R).toLin'.comp
    ((tauPosEigenspace G R).subtype.comp (posEdgeEquiv G R).toLinearMap)

private noncomputable def negCoboundaryMap (R : Type*) [CommRing R] :
    (V → R) →ₗ[R] (G.edgeFinset → R) where
  toFun y e := y (canonDartOfEdge G e).fst - y (canonDartOfEdge G e).snd
  map_add' y₁ y₂ := by ext e; simp; ring
  map_smul' c y := by ext e; simp; ring

private noncomputable def posCoboundaryMap (R : Type*) [CommRing R] :
    (V → R) →ₗ[R] (G.edgeFinset → R) where
  toFun y e := y (canonDartOfEdge G e).fst + y (canonDartOfEdge G e).snd
  map_add' y₁ y₂ := by ext e; simp; ring
  map_smul' c y := by ext e; simp; ring

private lemma negEdgeEquiv_single_apply (R : Type*) [CommRing R] (e : G.edgeFinset) (d : G.Dart) :
    (negEdgeEquiv G R (Pi.single (M := fun _ ↦ R) e 1)).1 d =
      (if d = canonDartOfEdge G e then (1 : R) else 0) -
        if d = (canonDartOfEdge G e).symm then 1 else 0 := by
  classical
  set d₀ := canonDartOfEdge G e
  change (if d = canonDartOfEdge G (edgeOfDart G d) then
      Pi.single (M := fun _ ↦ R) e 1 (edgeOfDart G d)
    else -Pi.single (M := fun _ ↦ R) e 1 (edgeOfDart G d)) = _
  by_cases h1 : d = d₀
  · subst h1
    have hne : d₀ ≠ d₀.symm := d₀.symm_ne.symm
    rw [edgeOfDart_canonDartOfEdge, ite_eq_left rfl, Pi.single_eq_same, ite_eq_left rfl,
      ite_eq_right hne, sub_zero]
  · by_cases h2 : d = d₀.symm
    · subst h2
      have hne : d₀.symm ≠ d₀ := d₀.symm_ne
      rw [edgeOfDart_symm, edgeOfDart_canonDartOfEdge, ite_eq_right hne, Pi.single_eq_same,
        ite_eq_right hne, ite_eq_left rfl, zero_sub]
    · have hne : edgeOfDart G d ≠ e := by
        rw [ne_eq, edgeOfDart_eq_iff]
        exact not_or.mpr ⟨h1, h2⟩
      rw [Pi.single_eq_of_ne hne, neg_zero, ite_self, ite_eq_right h1, ite_eq_right h2,
        sub_zero]

private lemma posEdgeEquiv_single_apply (R : Type*) [CommRing R] (e : G.edgeFinset) (d : G.Dart) :
    (posEdgeEquiv G R (Pi.single (M := fun _ ↦ R) e 1)).1 d =
      (if d = canonDartOfEdge G e then (1 : R) else 0) +
        if d = (canonDartOfEdge G e).symm then 1 else 0 := by
  classical
  set d₀ := canonDartOfEdge G e
  change Pi.single (M := fun _ ↦ R) e 1 (edgeOfDart G d) = _
  by_cases h1 : d = d₀
  · subst h1
    rw [edgeOfDart_canonDartOfEdge, Pi.single_eq_same, ite_eq_left rfl,
      ite_eq_right d₀.symm_ne.symm, add_zero]
  · by_cases h2 : d = d₀.symm
    · subst h2
      rw [edgeOfDart_symm, edgeOfDart_canonDartOfEdge, Pi.single_eq_same,
        ite_eq_right d₀.symm_ne, ite_eq_left rfl, zero_add]
    · have hne : edgeOfDart G d ≠ e := by
        rw [ne_eq, edgeOfDart_eq_iff]
        exact not_or.mpr ⟨h1, h2⟩
      rw [Pi.single_eq_of_ne hne, ite_eq_right h1, ite_eq_right h2, add_zero]

private lemma toMatrix'_negEdgeTailMap_transpose (R : Type*) [CommRing R] :
    (LinearMap.toMatrix' (negEdgeTailMap G R))ᵀ = LinearMap.toMatrix' (negCoboundaryMap G R) := by
  classical
  ext e x
  rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  change (dartTailMatrix G R *ᵥ (negEdgeEquiv G R (Pi.single (M := fun _ ↦ R) e 1)).1) x =
    Pi.single (M := fun _ ↦ R) x 1 (canonDartOfEdge G e).fst -
      Pi.single (M := fun _ ↦ R) x 1 (canonDartOfEdge G e).snd
  rw [dartTailMatrix_mulVec_apply, Finset.sum_filter]
  set d₀ := canonDartOfEdge G e
  have hterm : ∀ d : G.Dart,
      (if x = d.fst then (negEdgeEquiv G R (Pi.single (M := fun _ ↦ R) e 1)).1 d else 0) =
        (if d = d₀ then (if x = d₀.fst then (1 : R) else 0) else 0) -
          (if d = d₀.symm then (if x = d₀.snd then (1 : R) else 0) else 0) := by
    intro d
    rw [negEdgeEquiv_single_apply]
    change (if x = d.fst then (if d = d₀ then (1 : R) else 0) -
      if d = d₀.symm then 1 else 0 else 0) = _
    by_cases h1 : d = d₀
    · subst h1; simp [d₀.symm_ne.symm]
    · by_cases h2 : d = d₀.symm
      · subst h2; simp [d₀.symm_ne]; split_ifs <;> simp
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Pi.single_apply, eq_comm]

private lemma toMatrix'_posEdgeTailMap_transpose (R : Type*) [CommRing R] :
    (LinearMap.toMatrix' (posEdgeTailMap G R))ᵀ = LinearMap.toMatrix' (posCoboundaryMap G R) := by
  classical
  ext e x
  rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  change (dartTailMatrix G R *ᵥ (posEdgeEquiv G R (Pi.single (M := fun _ ↦ R) e 1)).1) x =
    Pi.single (M := fun _ ↦ R) x 1 (canonDartOfEdge G e).fst +
      Pi.single (M := fun _ ↦ R) x 1 (canonDartOfEdge G e).snd
  rw [dartTailMatrix_mulVec_apply, Finset.sum_filter]
  set d₀ := canonDartOfEdge G e
  have hterm : ∀ d : G.Dart,
      (if x = d.fst then (posEdgeEquiv G R (Pi.single (M := fun _ ↦ R) e 1)).1 d else 0) =
        (if d = d₀ then (if x = d₀.fst then (1 : R) else 0) else 0) +
          (if d = d₀.symm then (if x = d₀.snd then (1 : R) else 0) else 0) := by
    intro d
    rw [posEdgeEquiv_single_apply]
    change (if x = d.fst then (if d = d₀ then (1 : R) else 0) +
      if d = d₀.symm then 1 else 0 else 0) = _
    by_cases h1 : d = d₀
    · subst h1; simp [d₀.symm_ne.symm]
    · by_cases h2 : d = d₀.symm
      · subst h2; simp [d₀.symm_ne]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Pi.single_apply, eq_comm]

private lemma finrank_range_eq_rank_toMatrix' {α β 𝔽 : Type*}
    [Fintype α] [DecidableEq α] [Field 𝔽]
    (h : (α → 𝔽) →ₗ[𝔽] (β → 𝔽)) :
    Module.finrank 𝔽 (LinearMap.range h) = (LinearMap.toMatrix' h).rank := by
  conv_lhs => rw [← Matrix.toLin'_toMatrix' h, Matrix.range_toLin']
  exact (Matrix.rank_eq_finrank_span_cols _).symm

private lemma finrank_range_eq_finrank_range_of_toMatrix'_transpose {α β 𝔽 : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Field 𝔽]
    {f : (α → 𝔽) →ₗ[𝔽] (β → 𝔽)} {g : (β → 𝔽) →ₗ[𝔽] (α → 𝔽)}
    (ht : (LinearMap.toMatrix' f)ᵀ = LinearMap.toMatrix' g) :
    Module.finrank 𝔽 (LinearMap.range f) = Module.finrank 𝔽 (LinearMap.range g) := by
  rw [finrank_range_eq_rank_toMatrix' f, finrank_range_eq_rank_toMatrix' g, ← ht,
    Matrix.rank_transpose]

omit [DecidableEq V] in
private lemma ker_negCoboundaryMap_eq_span_one (𝔽 : Type*) [Field 𝔽] (hconn : G.Connected) :
    LinearMap.ker (negCoboundaryMap G 𝔽) = Submodule.span 𝔽 {(1 : V → 𝔽)} := by
  apply le_antisymm
  · intro y hy
    rw [LinearMap.mem_ker, funext_iff] at hy
    have hadj : ∀ u v : V, G.Adj u v → y u = y v := by
      intro u v huv
      let d : G.Dart := ⟨(u, v), huv⟩
      have hd := hy (edgeOfDart G d)
      simp only [negCoboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        sub_eq_zero] at hd
      rcases dart_eq_or_eq_symm_canon G d with h | h
      · have hu : u = (canonDartOfEdge G (edgeOfDart G d)).fst := congrArg (·.fst) h
        have hv : v = (canonDartOfEdge G (edgeOfDart G d)).snd := congrArg (·.snd) h
        rw [hu, hv]; exact hd
      · have hu : u = (canonDartOfEdge G (edgeOfDart G d)).snd := congrArg (·.fst) h
        have hv : v = (canonDartOfEdge G (edgeOfDart G d)).fst := congrArg (·.snd) h
        rw [hu, hv]; exact hd.symm
    have hwalk : ∀ {u v : V} (p : G.Walk u v), y u = y v := by
      intro u v p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    have hy_eq : y = y v₀ • (1 : V → 𝔽) := by
      ext u
      obtain ⟨p⟩ := hconn u v₀
      simp [hwalk p]
    rw [hy_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext e
    simp [negCoboundaryMap]

private lemma finrank_tauNegEigenspace_inf_headTailNull_aux (𝔽 : Type*) [Field 𝔽]
    (hconn : G.Connected) :
    Module.finrank 𝔽 (LinearMap.range (negEdgeTailMap G 𝔽)) = Fintype.card V - 1 ∧
      Module.finrank 𝔽 ↥(tauNegEigenspace G 𝔽 ⊓ headTailNull G 𝔽) =
        #G.edgeFinset + 1 - Fintype.card V := by
  have heq := finrank_range_eq_finrank_range_of_toMatrix'_transpose
    (toMatrix'_negEdgeTailMap_transpose G 𝔽)
  have hker_psi : Module.finrank 𝔽 (LinearMap.ker (negCoboundaryMap G 𝔽)) = 1 := by
    rw [ker_negCoboundaryMap_eq_span_one G 𝔽 hconn]
    obtain ⟨v₀⟩ := hconn.nonempty
    have h1 : (1 : V → 𝔽) ≠ 0 := fun h ↦
      (one_ne_zero : (1 : 𝔽) ≠ 0) (by simpa using congrFun h v₀)
    exact finrank_span_singleton h1
  have hrn_psi := LinearMap.finrank_range_add_finrank_ker (negCoboundaryMap G 𝔽)
  rw [Module.finrank_fintype_fun_eq_card, hker_psi] at hrn_psi
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hrange : Module.finrank 𝔽 (LinearMap.range (negEdgeTailMap G 𝔽)) = Fintype.card V - 1 := by
    omega
  have hequiv : LinearMap.ker (negEdgeTailMap G 𝔽) ≃ₗ[𝔽]
      ↥(tauNegEigenspace G 𝔽 ⊓ headTailNull G 𝔽) :=
    { toFun := fun α ↦ ⟨(negEdgeEquiv G 𝔽 α.1).1, (negEdgeEquiv G 𝔽 α.1).2, by
        rw [headTailNull_eq_ker_dartTailMatrix]
        exact α.2⟩
      invFun := fun w ↦ ⟨(negEdgeEquiv G 𝔽).symm ⟨w.1, w.2.1⟩, by
        rw [LinearMap.mem_ker, negEdgeTailMap]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          Submodule.coe_subtype, LinearEquiv.apply_symm_apply, ← LinearMap.mem_ker]
        exact (mem_headTailNull_iff_dartTailMatrix G w.1).mp w.2.2⟩
      map_add' := fun α₁ α₂ ↦ by ext d; simp
      map_smul' := fun c α ↦ by ext d; simp
      left_inv := fun α ↦ by ext e; simp
      right_inv := fun w ↦ by ext d; simp }
  have hrn_phi := LinearMap.finrank_range_add_finrank_ker (negEdgeTailMap G 𝔽)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hrange, hequiv.finrank_eq] at hrn_phi
  exact ⟨hrange, by omega⟩

omit [DecidableEq V] in
/-- For a connected finite graph, `#G.edgeFinset + 1 ≥ Fintype.card V`. -/
theorem card_le_card_edgeFinset_add_one_of_connected (hconn : G.Connected) :
    Fintype.card V ≤ #G.edgeFinset + 1 := by
  classical
  have haux := (finrank_tauNegEigenspace_inf_headTailNull_aux G ℚ hconn).1
  have hrn := LinearMap.finrank_range_add_finrank_ker (negEdgeTailMap G ℚ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, haux] at hrn
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  omega

/-- Lubetzky–Peres dimension formula: for finite connected `G`,
`dim (ℰ_{-1} ∩ Null(ST)) = #G.edgeFinset + 1 - Fintype.card V`. -/
theorem finrank_tauNegEigenspace_inf_headTailNull (𝔽 : Type*) [Field 𝔽] (hconn : G.Connected) :
    Module.finrank 𝔽 ↥(tauNegEigenspace G 𝔽 ⊓ headTailNull G 𝔽) =
      #G.edgeFinset + 1 - Fintype.card V :=
  (finrank_tauNegEigenspace_inf_headTailNull_aux G 𝔽 hconn).2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma walk_neg_sign_of_adj {𝔽 : Type*} [Field 𝔽] {y : V → 𝔽}
    (hadj : ∀ u v : V, G.Adj u v → y u = -y v) {u v : V} (p : G.Walk u v) :
    y v = (-1 : 𝔽) ^ p.length * y u := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    simp only [Walk.length_cons, pow_succ, mul_assoc]
    rw [ih, hadj _ _ h]
    ring

omit [DecidableEq V] in
private lemma ker_posCoboundaryMap_adj {𝔽 : Type*} [Field 𝔽] {y : V → 𝔽}
    (hy : y ∈ LinearMap.ker (posCoboundaryMap G 𝔽)) {u v : V} (huv : G.Adj u v) :
    y u = -y v := by
  rw [LinearMap.mem_ker, funext_iff] at hy
  let d : G.Dart := ⟨(u, v), huv⟩
  have hd := hy (edgeOfDart G d)
  simp only [posCoboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    add_eq_zero_iff_eq_neg] at hd
  rcases dart_eq_or_eq_symm_canon G d with h | h
  · have hu : u = (canonDartOfEdge G (edgeOfDart G d)).fst := congrArg (·.fst) h
    have hv : v = (canonDartOfEdge G (edgeOfDart G d)).snd := congrArg (·.snd) h
    rw [hu, hv]; exact hd
  · have hu : u = (canonDartOfEdge G (edgeOfDart G d)).snd := congrArg (·.fst) h
    have hv : v = (canonDartOfEdge G (edgeOfDart G d)).fst := congrArg (·.snd) h
    rw [hu, hv, hd, neg_neg]

omit [DecidableEq V] in
private lemma finrank_ker_posCoboundaryMap (𝔽 : Type*) [Field 𝔽] [NeZero (2 : 𝔽)]
    (hconn : G.Connected) [Decidable G.IsBipartite] :
    Module.finrank 𝔽 (LinearMap.ker (posCoboundaryMap G 𝔽)) =
      if G.IsBipartite then 1 else 0 := by
  by_cases hbip : G.IsBipartite
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbip))]
    obtain ⟨s, t, hbst⟩ := hbip.exists_isBipartiteWith
    classical
    let y₀ : V → 𝔽 := fun u ↦ if u ∈ s then 1 else -1
    have hy₀_mem : y₀ ∈ LinearMap.ker (posCoboundaryMap G 𝔽) := by
      rw [LinearMap.mem_ker]
      ext e
      simp only [posCoboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hadj := (canonDartOfEdge G e).adj
      rcases hbst.mem_of_adj hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : (canonDartOfEdge G e).snd ∉ s := hbst.disjoint.notMem_of_mem_right h2
        simp [y₀, h1, h2']
      · have h1' : (canonDartOfEdge G e).fst ∉ s := hbst.disjoint.notMem_of_mem_right h1
        simp [y₀, h1', h2]
    have hspan : LinearMap.ker (posCoboundaryMap G 𝔽) = Submodule.span 𝔽 {y₀} := by
      apply le_antisymm
      · intro y hy
        obtain ⟨v₀⟩ := hconn.nonempty
        have hy_eq : y = (y v₀ / y₀ v₀) • y₀ := by
          ext u
          obtain ⟨p⟩ := hconn v₀ u
          have hp1 := walk_neg_sign_of_adj G (fun _ _ ↦ ker_posCoboundaryMap_adj G hy) p
          have hp2 := walk_neg_sign_of_adj G (fun _ _ ↦ ker_posCoboundaryMap_adj G hy₀_mem) p
          have hy₀_ne : y₀ v₀ ≠ 0 := by
            dsimp only [y₀]
            split_ifs <;> norm_num
          simp only [Pi.smul_apply, smul_eq_mul, hp1, hp2]
          field_simp
        rw [hy_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rwa [Submodule.span_singleton_le_iff_mem]
    rw [hspan]
    obtain ⟨v₀⟩ := hconn.nonempty
    have hy₀_ne : y₀ ≠ 0 := fun h ↦ by
      have hv := congrFun h v₀
      dsimp only [y₀] at hv
      split_ifs at hv <;> simp at hv
    exact finrank_span_singleton hy₀_ne
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbip h))]
    have hker : LinearMap.ker (posCoboundaryMap G 𝔽) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      by_contra hy0
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy0
      have hadj : ∀ u v : V, G.Adj u v → y u = -y v :=
        fun _ _ huv ↦ ker_posCoboundaryMap_adj G hy huv
      let s : Set V := {u : V | y u = y v₀}
      let t : Set V := {u : V | y u = -y v₀}
      have hdisj : Disjoint s t := by
        rw [Set.disjoint_left]
        intro u hus hut
        change y u = y v₀ at hus
        change y u = -y v₀ at hut
        have hsum : (2 : 𝔽) * y v₀ = 0 := by
          have h : y v₀ = -y v₀ := hus.symm.trans hut
          calc (2 : 𝔽) * y v₀ = y v₀ + y v₀ := two_mul (y v₀)
            _ = y v₀ + (-y v₀) := by nth_rw 2 [h]
            _ = 0 := add_neg_cancel _
        exact hv₀ ((mul_eq_zero.mp hsum).resolve_left (NeZero.ne (2 : 𝔽)))
      have hbst : G.IsBipartiteWith s t :=
        { disjoint := hdisj
          mem_of_adj := by
            intro u w huw
            obtain ⟨p⟩ := hconn v₀ u
            have hpu := walk_neg_sign_of_adj G hadj p
            have hwu : y w = -y u := by rw [hadj u w huw, neg_neg]
            rcases Nat.even_or_odd p.length with ⟨k, hk⟩ | ⟨k, hk⟩
            · left
              have hpow : (-1 : 𝔽) ^ p.length = 1 := by
                rw [hk, ← two_mul, pow_mul]
                norm_num
              have h1 : y u = y v₀ := by rw [hpu, hpow, one_mul]
              have h2 : y w = -y v₀ := by rw [hwu, h1]
              exact ⟨h1, h2⟩
            · right
              have hpow : (-1 : 𝔽) ^ p.length = -1 := by
                rw [hk, pow_add, pow_mul, pow_one]
                norm_num
              have h1 : y u = -y v₀ := by rw [hpu, hpow, neg_one_mul]
              have h2 : y w = y v₀ := by rw [hwu, h1, neg_neg]
              exact ⟨h1, h2⟩ }
      exact hbip hbst.isBipartite
    rw [hker, finrank_bot]

/-- Lubetzky–Peres dimension formula: for finite connected `G` and `2 ≠ 0`,
`dim (ℰ_1 ∩ Null(ST)) = if G.IsBipartite then #G.edgeFinset + 1 - Fintype.card V
else #G.edgeFinset - Fintype.card V`. -/
theorem finrank_tauPosEigenspace_inf_headTailNull (𝔽 : Type*) [Field 𝔽] [NeZero (2 : 𝔽)]
    (hconn : G.Connected) [Decidable G.IsBipartite] :
    Module.finrank 𝔽 ↥(tauPosEigenspace G 𝔽 ⊓ headTailNull G 𝔽) =
      if G.IsBipartite then #G.edgeFinset + 1 - Fintype.card V
      else #G.edgeFinset - Fintype.card V := by
  have heq := finrank_range_eq_finrank_range_of_toMatrix'_transpose
    (toMatrix'_posEdgeTailMap_transpose G 𝔽)
  have hker_psi := finrank_ker_posCoboundaryMap G 𝔽 hconn
  have hrn_psi := LinearMap.finrank_range_add_finrank_ker (posCoboundaryMap G 𝔽)
  rw [Module.finrank_fintype_fun_eq_card, hker_psi] at hrn_psi
  have hequiv : LinearMap.ker (posEdgeTailMap G 𝔽) ≃ₗ[𝔽]
      ↥(tauPosEigenspace G 𝔽 ⊓ headTailNull G 𝔽) :=
    { toFun := fun α ↦ ⟨(posEdgeEquiv G 𝔽 α.1).1, (posEdgeEquiv G 𝔽 α.1).2, by
        rw [headTailNull_eq_ker_dartTailMatrix]
        exact α.2⟩
      invFun := fun w ↦ ⟨(posEdgeEquiv G 𝔽).symm ⟨w.1, w.2.1⟩, by
        rw [LinearMap.mem_ker, posEdgeTailMap]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          Submodule.coe_subtype, LinearEquiv.apply_symm_apply, ← LinearMap.mem_ker]
        exact (mem_headTailNull_iff_dartTailMatrix G w.1).mp w.2.2⟩
      map_add' := fun α₁ α₂ ↦ by ext d; simp
      map_smul' := fun c α ↦ by ext d; simp
      left_inv := fun α ↦ by ext e; simp
      right_inv := fun w ↦ by ext d; simp }
  have hrn_phi := LinearMap.finrank_range_add_finrank_ker (posEdgeTailMap G 𝔽)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, heq, hequiv.finrank_eq] at hrn_phi
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  split_ifs with hbip
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbip))] at hrn_psi
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbip h))] at hrn_psi
    omega
end DimProofs

end Subspaces

/-! ### 2. Block Diagonal Matrix, Theorem 4.2, and Remark 4 -/

section AlmostSimilarity

/-- Three-block diagonal matrix `diag(M₁, M₂, M₃)` indexed by `α ⊕ (β ⊕ γ)`. -/
def blockDiag₃ {α β γ R : Type*} [Zero R] (M₁ : Matrix α α R) (M₂ : Matrix β β R)
    (M₃ : Matrix γ γ R) : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ (β ⊕ γ)) R :=
  Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃)

theorem blockDiag₃_def {α β γ R : Type*} [Zero R] (M₁ : Matrix α α R) (M₂ : Matrix β β R)
    (M₃ : Matrix γ γ R) :
    blockDiag₃ M₁ M₂ M₃ = Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃) := by rfl

@[simp, grind =]
theorem blockDiag₃_apply_inl_inl {α β γ R : Type*} [Zero R] (M₁ : Matrix α α R)
    (M₂ : Matrix β β R) (M₃ : Matrix γ γ R) (a₁ a₂ : α) :
    blockDiag₃ M₁ M₂ M₃ (Sum.inl a₁) (Sum.inl a₂) = M₁ a₁ a₂ := by rfl

@[simp, grind =]
theorem blockDiag₃_apply_inl_inr {α β γ R : Type*} [Zero R] (M₁ : Matrix α α R)
    (M₂ : Matrix β β R) (M₃ : Matrix γ γ R) (a : α) (bc : β ⊕ γ) :
    blockDiag₃ M₁ M₂ M₃ (Sum.inl a) (Sum.inr bc) = 0 := by rfl

@[simp, grind =]
theorem blockDiag₃_apply_inr_inl {α β γ R : Type*} [Zero R] (M₁ : Matrix α α R)
    (M₂ : Matrix β β R) (M₃ : Matrix γ γ R) (bc : β ⊕ γ) (a : α) :
    blockDiag₃ M₁ M₂ M₃ (Sum.inr bc) (Sum.inl a) = 0 := by rfl

@[simp, grind =]
theorem blockDiag₃_apply_inr_inr {α β γ R : Type*} [Zero R] (M₁ : Matrix α α R)
    (M₂ : Matrix β β R) (M₃ : Matrix γ γ R) (bc₁ bc₂ : β ⊕ γ) :
    blockDiag₃ M₁ M₂ M₃ (Sum.inr bc₁) (Sum.inr bc₂) =
      Matrix.fromBlocks M₂ 0 0 M₃ bc₁ bc₂ := by rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 4.2 (`thm:almost-similarity`)**: if the left columns of `R` lie in
`ℰ_{-1} ∩ Null(ST)` and the right columns lie in `ℰ_1 ∩ Null(ST)`, then
`B * [S Tᵀ R] = [S Tᵀ R] * blockDiag₃ K 1 (-1)`. -/
theorem nonBacktrackingMatrix_mul_fromCols_almostSimilarity
    {ι₁ ι₂ 𝔽 : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [CommRing 𝔽]
    (R : Matrix G.Dart (ι₁ ⊕ ι₂) 𝔽)
    (hleft : ∀ i : ι₁, R.col (Sum.inl i) ∈ tauNegEigenspace G 𝔽 ⊓ headTailNull G 𝔽)
    (hright : ∀ j : ι₂, R.col (Sum.inr j) ∈ tauPosEigenspace G 𝔽 ⊓ headTailNull G 𝔽) :
    nonBacktrackingMatrix G 𝔽 *
        Matrix.fromCols (Matrix.fromCols (dartHeadMatrix G 𝔽) (dartTailMatrix G 𝔽)ᵀ) R =
      Matrix.fromCols (Matrix.fromCols (dartHeadMatrix G 𝔽) (dartTailMatrix G 𝔽)ᵀ) R *
        blockDiag₃ (iharaMatrix G 𝔽) (1 : Matrix ι₁ ι₁ 𝔽) (-1 : Matrix ι₂ ι₂ 𝔽) := by
  rw [blockDiag₃_def, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks,
    nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, zero_add]
  congr 1
  ext d (i | j)
  · have hmem := hleft i
    have hneg := (mem_tauNegEigenspace_iff_mulVec G (R.col (Sum.inl i))).mp hmem.1
    have hnull : (dartHeadMatrix G 𝔽 * dartTailMatrix G 𝔽) *ᵥ R.col (Sum.inl i) = 0 := by
      have h0 : R.col (Sum.inl i) ∈ headTailNull G 𝔽 := hmem.2
      rwa [headTailNull_def, LinearMap.mem_ker, Matrix.toLin'_apply] at h0
    have hB : (nonBacktrackingMatrix G 𝔽 * R) d (Sum.inl i) =
        (nonBacktrackingMatrix G 𝔽 *ᵥ R.col (Sum.inl i)) d := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hB, ← dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix, Matrix.sub_mulVec, hnull,
      hneg, zero_sub, neg_neg]
    have hR : (R * Matrix.fromBlocks (1 : Matrix ι₁ ι₁ 𝔽) 0 0 (-1 : Matrix ι₂ ι₂ 𝔽)) d
        (Sum.inl i) = R d (Sum.inl i) := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    rw [hR]
    rfl
  · have hmem := hright j
    have hpos := (mem_tauPosEigenspace_iff_mulVec G (R.col (Sum.inr j))).mp hmem.1
    have hnull : (dartHeadMatrix G 𝔽 * dartTailMatrix G 𝔽) *ᵥ R.col (Sum.inr j) = 0 := by
      have h0 : R.col (Sum.inr j) ∈ headTailNull G 𝔽 := hmem.2
      rwa [headTailNull_def, LinearMap.mem_ker, Matrix.toLin'_apply] at h0
    have hB : (nonBacktrackingMatrix G 𝔽 * R) d (Sum.inr j) =
        (nonBacktrackingMatrix G 𝔽 *ᵥ R.col (Sum.inr j)) d := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hB, ← dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix, Matrix.sub_mulVec, hnull,
      hpos, zero_sub]
    have hR : (R * Matrix.fromBlocks (1 : Matrix ι₁ ι₁ 𝔽) 0 0 (-1 : Matrix ι₂ ι₂ 𝔽)) d
        (Sum.inr j) = -R d (Sum.inr j) := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    rw [hR]
    rfl

/-- Existence of a `2m × 2(m - n)` matrix `R` with linearly independent columns satisfying the
hypotheses (and conclusion) of Theorem 4.2 when `G` is connected and
`Fintype.card V ≤ #G.edgeFinset`. -/
theorem exists_almostSimilarity_matrix (𝔽 : Type*) [Field 𝔽] [NeZero (2 : 𝔽)]
    (hconn : G.Connected) (hle : Fintype.card V ≤ #G.edgeFinset) :
    ∃ R : Matrix G.Dart
        (Fin (#G.edgeFinset - Fintype.card V) ⊕ Fin (#G.edgeFinset - Fintype.card V)) 𝔽,
      LinearIndependent 𝔽 R.col ∧
        (∀ i, R.col (Sum.inl i) ∈ tauNegEigenspace G 𝔽 ⊓ headTailNull G 𝔽) ∧
        (∀ j, R.col (Sum.inr j) ∈ tauPosEigenspace G 𝔽 ⊓ headTailNull G 𝔽) ∧
        nonBacktrackingMatrix G 𝔽 *
            Matrix.fromCols (Matrix.fromCols (dartHeadMatrix G 𝔽) (dartTailMatrix G 𝔽)ᵀ) R =
          Matrix.fromCols (Matrix.fromCols (dartHeadMatrix G 𝔽) (dartTailMatrix G 𝔽)ᵀ) R *
            blockDiag₃ (iharaMatrix G 𝔽) 1 (-1) := by
  classical
  let k := #G.edgeFinset - Fintype.card V
  let Wneg := tauNegEigenspace G 𝔽 ⊓ headTailNull G 𝔽
  let Wpos := tauPosEigenspace G 𝔽 ⊓ headTailNull G 𝔽
  have hk_neg : k ≤ Module.finrank 𝔽 Wneg := by
    rw [finrank_tauNegEigenspace_inf_headTailNull G 𝔽 hconn]
    omega
  have hk_pos : k ≤ Module.finrank 𝔽 Wpos := by
    rw [finrank_tauPosEigenspace_inf_headTailNull G 𝔽 hconn]
    split_ifs <;> omega
  let bNeg := Module.finBasis 𝔽 Wneg
  let bPos := Module.finBasis 𝔽 Wpos
  let vNeg : Fin k → (G.Dart → 𝔽) := fun i ↦ (bNeg (Fin.castLE hk_neg i)).1
  let vPos : Fin k → (G.Dart → 𝔽) := fun j ↦ (bPos (Fin.castLE hk_pos j)).1
  let R : Matrix G.Dart (Fin k ⊕ Fin k) 𝔽 := Matrix.of fun d x ↦ Sum.elim vNeg vPos x d
  have hcol_inl : ∀ i : Fin k, R.col (Sum.inl i) = vNeg i := fun i ↦ by ext d; rfl
  have hcol_inr : ∀ j : Fin k, R.col (Sum.inr j) = vPos j := fun j ↦ by ext d; rfl
  have hleft : ∀ i, R.col (Sum.inl i) ∈ Wneg := fun i ↦ by
    rw [hcol_inl]; exact (bNeg (Fin.castLE hk_neg i)).2
  have hright : ∀ j, R.col (Sum.inr j) ∈ Wpos := fun j ↦ by
    rw [hcol_inr]; exact (bPos (Fin.castLE hk_pos j)).2
  have hli_neg : LinearIndependent 𝔽 vNeg :=
    (bNeg.linearIndependent.comp (Fin.castLE hk_neg) (Fin.castLE_injective hk_neg)).map'
      Wneg.subtype Wneg.ker_subtype
  have hli_pos : LinearIndependent 𝔽 vPos :=
    (bPos.linearIndependent.comp (Fin.castLE hk_pos) (Fin.castLE_injective hk_pos)).map'
      Wpos.subtype Wpos.ker_subtype
  have hli : LinearIndependent 𝔽 R.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ i : Fin k, c (Sum.inl i) • vNeg i) +
        (∑ j : Fin k, c (Sum.inr j) • vPos j) = 0 := by
      simpa [Fintype.sum_sum_type, hcol_inl, hcol_inr] using hc
    have hs1 : (∑ i : Fin k, c (Sum.inl i) • vNeg i) ∈ tauNegEigenspace G 𝔽 :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bNeg (Fin.castLE hk_neg i)).2.1
    have hs2 : (∑ j : Fin k, c (Sum.inr j) • vPos j) ∈ tauPosEigenspace G 𝔽 :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bPos (Fin.castLE hk_pos j)).2.1
    have hs1_neg : (∑ i : Fin k, c (Sum.inl i) • vNeg i) ∈ tauPosEigenspace G 𝔽 := by
      have heq : (∑ i : Fin k, c (Sum.inl i) • vNeg i) =
          -(∑ j : Fin k, c (Sum.inr j) • vPos j) := eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact Submodule.neg_mem _ hs2
    have hz1 : (∑ i : Fin k, c (Sum.inl i) • vNeg i) = 0 := by
      have hmem : (∑ i : Fin k, c (Sum.inl i) • vNeg i) ∈
          tauNegEigenspace G 𝔽 ⊓ tauPosEigenspace G 𝔽 := ⟨hs1, hs1_neg⟩
      rwa [tauNegEigenspace_inf_tauPosEigenspace, Submodule.mem_bot] at hmem
    have hz2 : (∑ j : Fin k, c (Sum.inr j) • vPos j) = 0 := by
      simpa [hz1] using hsum
    have hc1 := (Fintype.linearIndependent_iff.mp hli_neg) (fun i ↦ c (Sum.inl i)) hz1
    have hc2 := (Fintype.linearIndependent_iff.mp hli_pos) (fun j ↦ c (Sum.inr j)) hz2
    rintro (i | j)
    · exact hc1 i
    · exact hc2 j
  exact ⟨R, hli, hleft, hright,
    nonBacktrackingMatrix_mul_fromCols_almostSimilarity G R hleft hright⟩

/-! #### Remark 4: Eigenvector lifting and `±1` subspaces -/

/-- **Remark 4 (eigenvector lifting)**: if `K *ᵥ v = μ • v`, then `fromCols S Tᵀ *ᵥ v` is a
`μ`-eigenvector of `B`. -/
theorem nonBacktrackingMatrix_mulVec_fromCols_dartHead_transpose_dartTail
    {R : Type*} [Ring R] {μ : R} {v : V ⊕ V → R} (hv : iharaMatrix G R *ᵥ v = μ • v) :
    nonBacktrackingMatrix G R *ᵥ
        (Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ *ᵥ v) =
      μ • (Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ *ᵥ v) := by
  have hsmul : Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ *ᵥ (μ • v) =
      μ • (Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ *ᵥ v) := by
    ext d
    simp only [fromCols_dartHead_transpose_dartTail_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      mul_add]
  rw [Matrix.mulVec_mulVec, nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail,
    ← Matrix.mulVec_mulVec, hv, hsmul]

/-- **Proposition 5.2(i) (`thm:props-of-k`)**: every `μ`-eigenvector of `K` has the form
`Sum.elim (-μ • y) y`. -/
theorem eq_sumElim_of_iharaMatrix_mulVec_eq_smul {R : Type*} [Ring R] {μ : R}
    {v : V ⊕ V → R} (hv : iharaMatrix G R *ᵥ v = μ • v) :
    v = Sum.elim (-μ • (v ∘ Sum.inr)) (v ∘ Sum.inr) := by
  ext (u | u)
  · have hr := congrFun hv (Sum.inr u)
    rw [iharaMatrix_mulVec_apply_inr, Pi.smul_apply, smul_eq_mul] at hr
    have hu : v (Sum.inl u) = -(μ * v (Sum.inr u)) := neg_eq_iff_eq_neg.mp hr
    rw [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, neg_mul]
    exact hu
  · rfl

/-- Characterization of `K *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y` as the quadratic
pencil equation `μ ^ 2 • y - μ • (A *ᵥ y) + (D - 1) *ᵥ y = 0`. -/
theorem iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff {R : Type*} [CommRing R]
    (μ : R) (y : V → R) :
    iharaMatrix G R *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y ↔
      μ ^ 2 • y - μ • (G.adjMatrix R *ᵥ y) + (G.degMatrix R - 1) *ᵥ y = 0 := by
  rw [iharaMatrix_mulVec_sumElim, show -(-μ • y) = μ • y from by rw [neg_smul, neg_neg]]
  have hrhs : μ • Sum.elim (-μ • y) y = Sum.elim (-(μ ^ 2 • y)) (μ • y) := by
    ext (u | u) <;> simp [pow_two, mul_assoc]
  rw [hrhs]
  constructor
  · intro h
    have hl : G.adjMatrix R *ᵥ (-μ • y) + (G.degMatrix R - 1) *ᵥ y = -(μ ^ 2 • y) := by
      ext u
      exact congrFun h (Sum.inl u)
    rw [Matrix.mulVec_smul, neg_smul] at hl
    have hsum : μ ^ 2 • y + (-(μ • (G.adjMatrix R *ᵥ y)) + (G.degMatrix R - 1) *ᵥ y) = 0 := by
      rw [hl, add_neg_cancel]
    rwa [← add_assoc, ← sub_eq_add_neg] at hsum
  · intro h
    ext (u | u)
    · have hl := congrFun h u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination hl
    · simp

/-- **Remark 4 (non-vanishing of lifted eigenvectors for `μ ≠ ±1`)**: if `K *ᵥ v = μ • v` with
`v ≠ 0` and `μ ≠ 1`, `μ ≠ -1`, then `fromCols S Tᵀ *ᵥ v ≠ 0`. -/
theorem fromCols_dartHead_transpose_dartTail_mulVec_ne_zero {𝔽 : Type*} [Field 𝔽] {μ : 𝔽}
    {v : V ⊕ V → 𝔽} (hv : iharaMatrix G 𝔽 *ᵥ v = μ • v) (hv0 : v ≠ 0)
    (h1 : μ ≠ 1) (hn1 : μ ≠ -1) :
    Matrix.fromCols (dartHeadMatrix G 𝔽) (dartTailMatrix G 𝔽)ᵀ *ᵥ v ≠ 0 := by
  let y := v ∘ Sum.inr
  have hveq : v = Sum.elim (-μ • y) y := eq_sumElim_of_iharaMatrix_mulVec_eq_smul G hv
  have hy0 : y ≠ 0 := by
    intro hy
    apply hv0
    rw [hveq, hy, smul_zero]
    ext (u | u) <;> rfl
  have hquad : μ ^ 2 • y - μ • (G.adjMatrix 𝔽 *ᵥ y) + (G.degMatrix 𝔽 - 1) *ᵥ y = 0 := by
    rw [← iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff G μ y, ← hveq]
    exact hv
  have hTy : dartTailMatrix G 𝔽 *ᵥ
      (Matrix.fromCols (dartHeadMatrix G 𝔽) (dartTailMatrix G 𝔽)ᵀ *ᵥ v) =
      (1 - μ ^ 2) • y := by
    nth_rw 1 [hveq]
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_smul, dartTailMatrix_mul_dartHeadMatrix,
      dartTailMatrix_mul_transpose_dartTailMatrix]
    ext u
    have hqu := congrFun hquad u
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hqu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply] at hqu ⊢
    linear_combination hqu
  intro hzero
  rw [hzero, Matrix.mulVec_zero] at hTy
  have hsq : 1 - μ ^ 2 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, eq_comm, sq_eq_one_iff]
    exact not_or.mpr ⟨h1, hn1⟩
  exact hy0 ((smul_eq_zero.mp hTy.symm).resolve_left hsq)

/-- **Remark 4 (`1`-eigenspace inclusion)**: `ℰ_{-1} ∩ Null(ST) ≤ ker (B - 1)`. -/
theorem tauNegEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_sub_one
    (R : Type*) [CommRing R] :
    tauNegEigenspace G R ⊓ headTailNull G R ≤
      LinearMap.ker (nonBacktrackingMatrix G R - 1).toLin' := by
  intro w ⟨hneg, hnull⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix, Matrix.sub_mulVec]
  have h0 : (dartHeadMatrix G R * dartTailMatrix G R) *ᵥ w = 0 := by
    simpa [headTailNull_def, LinearMap.mem_ker, Matrix.toLin'_apply] using hnull
  have hneg' := (mem_tauNegEigenspace_iff_mulVec G w).mp hneg
  rw [h0, hneg', zero_sub, neg_neg, sub_self]

/-- **Remark 4 (`(-1)`-eigenspace inclusion)**: `ℰ_1 ∩ Null(ST) ≤ ker (B + 1)`. -/
theorem tauPosEigenspace_inf_headTailNull_le_ker_nonBacktrackingMatrix_add_one
    (R : Type*) [CommRing R] :
    tauPosEigenspace G R ⊓ headTailNull G R ≤
      LinearMap.ker (nonBacktrackingMatrix G R + 1).toLin' := by
  intro w ⟨hpos, hnull⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    ← dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix, Matrix.sub_mulVec]
  have h0 : (dartHeadMatrix G R * dartTailMatrix G R) *ᵥ w = 0 := by
    simpa [headTailNull_def, LinearMap.mem_ker, Matrix.toLin'_apply] using hnull
  have hpos' := (mem_tauPosEigenspace_iff_mulVec G w).mp hpos
  rw [h0, hpos', zero_sub, neg_add_cancel]

end AlmostSimilarity

/-! ### 3. Proposition 5.2 and Erratum 3 -/

section PropsOfK

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Relation between `1`-eigenvectors of `K` and nullvectors of the Laplacian `L = D - A`. -/
theorem iharaMatrix_mulVec_sumElim_neg_self_iff_lapMatrix {R : Type*} [Ring R] (y : V → R) :
    iharaMatrix G R *ᵥ Sum.elim (-y) y = Sum.elim (-y) y ↔ G.lapMatrix R *ᵥ y = 0 := by
  rw [iharaMatrix_mulVec_sumElim, neg_neg]
  have hadj : ∀ u : V, (G.adjMatrix R *ᵥ y) u = ∑ w ∈ G.neighborFinset u, y w := by
    intro u
    rw [Matrix.mulVec, dotProduct]
    simp only [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext w
    simp [G.mem_neighborFinset]
  constructor
  · intro h
    ext u
    have hu := congrFun h (Sum.inl u)
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec_neg, Pi.neg_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, hadj, G.degMatrix_mulVec_apply] at hu
    rw [lapMatrix_mulVec_apply, Pi.zero_apply]
    have h1 : (G.degree u : R) * y u - y u - ∑ w ∈ G.neighborFinset u, y w = -y u := by
      rw [← hu]; abel
    have h2 : (G.degree u : R) * y u - ∑ w ∈ G.neighborFinset u, y w - y u = -y u := by
      rw [← h1]; abel
    exact sub_left_inj.mp (h2.trans (zero_sub (y u)).symm)
  · intro h
    ext (u | u)
    · have hu := congrFun h u
      rw [lapMatrix_mulVec_apply, Pi.zero_apply] at hu
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec_neg, Pi.neg_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, hadj, G.degMatrix_mulVec_apply]
      calc -(∑ w ∈ G.neighborFinset u, y w) + ((G.degree u : R) * y u - y u)
          = ((G.degree u : R) * y u - ∑ w ∈ G.neighborFinset u, y w) - y u := by abel
        _ = 0 - y u := by rw [hu]
        _ = -y u := zero_sub _
    · rfl

/-- **Proposition 5.2(ii)**: `1 ∈ spectrum 𝔽 (iharaMatrix G 𝔽)` for any nonempty graph `G`. -/
theorem one_mem_spectrum_iharaMatrix [Nonempty V] (𝔽 : Type*) [Field 𝔽] :
    (1 : 𝔽) ∈ spectrum 𝔽 (iharaMatrix G 𝔽) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨Sum.elim (-1 : V → 𝔽) 1, ?_, ?_⟩
  · intro h
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv := congrFun h (Sum.inr v₀)
    simp at hv
  · rw [one_smul, iharaMatrix_mulVec_sumElim_neg_self_iff_lapMatrix]
    exact G.lapMatrix_mulVec_one_eq_zero 𝔽

/-- Linear isomorphism `ker (G.lapMatrix R) ≃ₗ[R] ker (iharaMatrix G R - 1)`. -/
def lapKerEquivIharaOneEigenspace (R : Type*) [CommRing R] :
    LinearMap.ker (G.lapMatrix R).toLin' ≃ₗ[R]
      LinearMap.ker (iharaMatrix G R - 1).toLin' where
  toFun y := ⟨Sum.elim (-y.1) y.1, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero, iharaMatrix_mulVec_sumElim_neg_self_iff_lapMatrix]
    exact y.2⟩
  invFun v := ⟨v.1 ∘ Sum.inr, by
    have hv : iharaMatrix G R *ᵥ v.1 = (1 : R) • v.1 := by
      have hv0 := v.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hv0
      simpa using hv0
    have hveq := eq_sumElim_of_iharaMatrix_mulVec_eq_smul G hv
    simp only [neg_one_smul] at hveq
    rw [LinearMap.mem_ker, Matrix.toLin'_apply,
      ← iharaMatrix_mulVec_sumElim_neg_self_iff_lapMatrix, ← hveq]
    simpa using hv⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    ext (u | u)
    · simp only [Submodule.coe_add, Pi.add_apply, Sum.elim_inl, Pi.neg_apply]
      ring
    · rfl
  map_smul' c y := by
    apply Subtype.ext
    ext (u | u)
    · simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Sum.elim_inl, Pi.neg_apply,
        smul_eq_mul]
      ring
    · rfl
  left_inv y := by ext u; rfl
  right_inv v := by
    apply Subtype.ext
    have hv : iharaMatrix G R *ᵥ v.1 = (1 : R) • v.1 := by
      have hv0 := v.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hv0
      simpa using hv0
    have hveq := eq_sumElim_of_iharaMatrix_mulVec_eq_smul G hv
    simp only [neg_one_smul] at hveq
    exact hveq.symm

/-- **Proposition 5.2(ii) (geometric multiplicity of `1`)**:
`dim ker (iharaMatrix G ℝ - 1) = Fintype.card G.ConnectedComponent`. -/
theorem finrank_ker_iharaMatrix_sub_one :
    Module.finrank ℝ (LinearMap.ker (iharaMatrix G ℝ - 1).toLin') =
      Fintype.card G.ConnectedComponent := by
  rw [← (lapKerEquivIharaOneEigenspace G ℝ).finrank_eq]
  exact G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm

/-- Linear isomorphism between `ker (iharaMatrix G 𝔽)` and functions on degree-`1` vertices. -/
def iharaKerEquivDegOne (𝔽 : Type*) [Field 𝔽] [CharZero 𝔽] :
    LinearMap.ker (iharaMatrix G 𝔽).toLin' ≃ₗ[𝔽] ({v : V // G.degree v = 1} → 𝔽) where
  toFun w v := w.1 (Sum.inr v.1)
  invFun f := ⟨Sum.elim 0 (fun v ↦ if hv : G.degree v = 1 then f ⟨v, hv⟩ else 0), by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, iharaMatrix_mulVec_sumElim, Matrix.mulVec_zero,
      zero_add, neg_zero]
    ext (u | u)
    · simp only [Sum.elim_inl, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        degMatrix_mulVec_apply, Pi.zero_apply]
      split_ifs with h
      · simp [h]
      · simp
    · rfl⟩
  map_add' w₁ w₂ := by ext v; rfl
  map_smul' c w := by ext v; rfl
  left_inv w := by
    apply Subtype.ext
    have hw := w.2
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw
    ext (u | u)
    · have hu := congrFun hw (Sum.inr u)
      rw [iharaMatrix_mulVec_apply_inr, Pi.zero_apply, neg_eq_zero] at hu
      exact hu.symm
    · have hu1 := congrFun hw (Sum.inl u)
      have hu2 : ∀ x, w.1 (Sum.inl x) = 0 := fun x ↦ by
        have hx := congrFun hw (Sum.inr x)
        rwa [iharaMatrix_mulVec_apply_inr, Pi.zero_apply, neg_eq_zero] at hx
      have hAx : (G.adjMatrix 𝔽 *ᵥ (w.1 ∘ Sum.inl)) u = 0 := by
        have hzero : (w.1 ∘ Sum.inl) = 0 := funext hu2
        rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
      rw [iharaMatrix_mulVec_apply_inl, hAx, zero_add, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, G.degMatrix_mulVec_apply, Pi.zero_apply, ← sub_one_mul] at hu1
      simp only [Sum.elim_inr]
      split_ifs with hdeg
      · rfl
      · have hne : (G.degree u : 𝔽) - 1 ≠ 0 := by
          rw [sub_ne_zero]
          intro hc
          exact hdeg (Nat.cast_eq_one.mp hc)
        exact ((mul_eq_zero.mp hu1).resolve_left hne).symm
  right_inv f := by
    ext ⟨v, hv⟩
    simp [hv]

/-- **Proposition 5.2(iii)**: over a characteristic-zero field `𝔽`, the nullity of `K` equals
the number of degree-`1` vertices `#{v : V | G.degree v = 1}`. -/
theorem finrank_ker_iharaMatrix (𝔽 : Type*) [Field 𝔽] [CharZero 𝔽] :
    Module.finrank 𝔽 (LinearMap.ker (iharaMatrix G 𝔽).toLin') = #{v : V | G.degree v = 1} := by
  rw [(iharaKerEquivDegOne G 𝔽).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]

/-- **Proposition 5.2(iv) (sharp repair)**: over a characteristic-zero field `𝔽`,
`iharaMatrix G 𝔽` is invertible if and only if `G` has no vertices of degree `1`. -/
theorem isUnit_iharaMatrix_iff (𝔽 : Type*) [Field 𝔽] [CharZero 𝔽] :
    IsUnit (iharaMatrix G 𝔽) ↔ ∀ v : V, G.degree v ≠ 1 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (iharaMatrix G 𝔽).toLin' ↔ ∀ v : V, G.degree v ≠ 1
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, finrank_ker_iharaMatrix,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- **Proposition 5.2(iv) (explicit inverse)**: when `∀ v : V, G.degree v ≠ 1`,
`inv := fromBlocks 0 (-1) (D - 1)⁻¹ ((D - 1)⁻¹ * A)` is the two-sided inverse of `K`. -/
theorem iharaMatrix_mul_inv_of_forall_degree_ne_one (𝔽 : Type*) [Field 𝔽] [CharZero 𝔽]
    (hdeg : ∀ v : V, G.degree v ≠ 1) :
    iharaMatrix G 𝔽 *
        Matrix.fromBlocks (0 : Matrix V V 𝔽) (-1) (G.degMatrix 𝔽 - 1)⁻¹
          ((G.degMatrix 𝔽 - 1)⁻¹ * G.adjMatrix 𝔽) = 1 ∧
      Matrix.fromBlocks (0 : Matrix V V 𝔽) (-1) (G.degMatrix 𝔽 - 1)⁻¹
          ((G.degMatrix 𝔽 - 1)⁻¹ * G.adjMatrix 𝔽) * iharaMatrix G 𝔽 = 1 := by
  have hdet : IsUnit (G.degMatrix 𝔽 - 1).det := by
    have hdiag : G.degMatrix 𝔽 - 1 = Matrix.diagonal (fun v ↦ (G.degree v : 𝔽) - 1) := by
      ext i j
      by_cases hij : i = j <;> simp [degMatrix, hij]
    rw [hdiag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro v _
    rw [sub_ne_zero]
    intro h1
    exact hdeg v (Nat.cast_eq_one.mp h1)
  have hmul : (G.degMatrix 𝔽 - 1) * (G.degMatrix 𝔽 - 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hinv : (G.degMatrix 𝔽 - 1)⁻¹ * (G.degMatrix 𝔽 - 1) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  rw [iharaMatrix_def]
  constructor
  · rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, zero_add, hmul, ← Matrix.mul_assoc, Matrix.mul_neg,
      Matrix.mul_one, Matrix.one_mul, neg_add_cancel, Matrix.zero_mul, neg_mul_neg, add_zero]
    exact Matrix.fromBlocks_one
  · rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, zero_add, neg_mul_neg, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      Matrix.mul_one, add_neg_cancel, hinv]
    exact Matrix.fromBlocks_one

omit [DecidableEq V] in
/-- For nontrivial connected graphs, `2 ≤ G.minDegree` coincides with
`∀ v : V, G.degree v ≠ 1`. -/
theorem two_le_minDegree_iff_forall_degree_ne_one_of_connected [Nontrivial V]
    (hconn : G.Connected) :
    2 ≤ G.minDegree ↔ ∀ v : V, G.degree v ≠ 1 := by
  constructor
  · intro hmin v _
    have hle := G.minDegree_le_degree v
    omega
  · intro hdeg
    have hpos : 0 < G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
    have : Nonempty V := hconn.nonempty
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hne : G.degree v ≠ 1 := hdeg v
    omega

/-- **Erratum 3 (`draft.tex:578`, isolated vertex)**: `(⊥ : SimpleGraph (Fin 1))` has
`minDegree = 0 < 2` yet `iharaMatrix (⊥ : SimpleGraph (Fin 1)) ℝ` is invertible. -/
theorem not_isUnit_iharaMatrix_iff_two_le_minDegree_bot_fin_one :
    ¬ (IsUnit (iharaMatrix (⊥ : SimpleGraph (Fin 1)) ℝ) ↔
        2 ≤ (⊥ : SimpleGraph (Fin 1)).minDegree) := by
  intro hiff
  have hunit : IsUnit (iharaMatrix (⊥ : SimpleGraph (Fin 1)) ℝ) := by
    rw [isUnit_iharaMatrix_iff]
    intro v
    simp
  have hmin : 2 ≤ (⊥ : SimpleGraph (Fin 1)).minDegree := hiff.mp hunit
  rw [SimpleGraph.minDegree_bot_eq_zero] at hmin
  omega

private lemma ncard_neighborSet_sum_inl {U W : Type*} (G₁ : SimpleGraph U) (G₂ : SimpleGraph W)
    (u : U) : ((G₁ ⊕g G₂).neighborSet (.inl u)).ncard = (G₁.neighborSet u).ncard := by
  rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_sum_inr {U W : Type*} (G₁ : SimpleGraph U) (G₂ : SimpleGraph W)
    (w : W) : ((G₁ ⊕g G₂).neighborSet (.inr w)).ncard = (G₂.neighborSet w).ncard := by
  rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Decidable adjacency relation for a disjoint sum `G₁ ⊕g G₂` of simple graphs. -/
scoped instance instDecidableRelSumAdj {U W : Type*} (G₁ : SimpleGraph U) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : DecidableRel (G₁ ⊕g G₂).Adj :=
  fun v w ↦ match v, w with
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (G₁.Adj u₁ u₂))
  | .inr w₁, .inr w₂ => inferInstanceAs (Decidable (G₂.Adj w₁ w₂))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

/-- **Erratum 3 (`draft.tex:578`, non-trivial graph with edges)**: the disjoint union of a
triangle and an isolated vertex (`completeGraph (Fin 3) ⊕g ⊥`) has edges and
`minDegree = 0 < 2`, yet `iharaMatrix` is invertible. -/
theorem not_isUnit_iharaMatrix_iff_two_le_minDegree_triangle_sum_bot :
    ¬ (IsUnit (iharaMatrix ((completeGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))) ℝ) ↔
        2 ≤ ((completeGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).minDegree) := by
  intro hiff
  have hunit :
      IsUnit (iharaMatrix ((completeGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))) ℝ) := by
    rw [isUnit_iharaMatrix_iff]
    rintro (i | j)
    · rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_sum_inl,
        SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
      simp
    · rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_sum_inr,
        SimpleGraph.neighborSet_bot, Set.ncard_empty]
      norm_num
  have hmin : 2 ≤ ((completeGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).minDegree :=
    hiff.mp hunit
  have hle := ((completeGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).minDegree_le_degree
    (Sum.inr 0)
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_sum_inr,
    SimpleGraph.neighborSet_bot, Set.ncard_empty] at hle
  omega

end PropsOfK

end Papers.arxiv_2011_09385
