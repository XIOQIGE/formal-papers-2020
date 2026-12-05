module

/- Source paper attribution (adapted work):
   Title: Local-to-Global Contraction in Simplicial Complexes
   Authors: Heng Guo and Giorgos Mousa
   Source: https://arxiv.org/abs/2012.14317 (arXiv:2012.14317v1, 28 Dec 2020)
   Copyright © 2020 Heng Guo and Giorgos Mousa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint,
   provided as-is without warranties (see Section 5 of CC BY 4.0) and without endorsement. -/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Preliminaries for Local-to-Global Contraction in Simplicial Complexes

Foundational definitions and preliminary theorems for pure weighted simplicial complexes, their
links, going-up and going-down operators, global exchange walks `P_k^∧` and `P_k^∨`, non-lazy local
walks `G_S`, variance Dirichlet energy identities, and spectral cospectrality.

## Main declarations

* `Papers.arxiv_2012_14317.WeightedSimplicialComplex`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.IsFace`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.Face`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.weight`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.dist`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.link`: pure weighted simplicial
  complexes, recursive face weights `w`, level distributions `π_k`, and link complexes.
* `Papers.arxiv_2012_14317.WeightedSimplicialComplex.upOp`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.downOp`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.upDownWalk`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.downUpWalk`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.localWalk`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.levelDown`: going-up and
  going-down operators, global exchange walks `P_k^∧` and `P_k^∨`, non-lazy local walks `G_S`,
  variance Dirichlet energy identities, and cospectrality.

## Source correspondence

* `local_contraction_simplicial.tex` (Section 2.1 & Section 2.2):
  - Section 2.1: `WeightedSimplicialComplex`, `weight`, `dist`, `link`.
  - Section 2.2: `upOp`, `downOp`, `upDownWalk`, `downUpWalk`, `localWalk`,
    `dirichletEnergy_downUpWalk` (`eqn:var-equiv`), `dirichletEnergy_upDownWalk`
    (`eqn:var-equiv-up`), `secondEigenvalue_downUpWalk_eq_upDownWalk`.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2012_14317

noncomputable instance instDecidablePredMemComplex {V : Type*}
    (K : PreAbstractSimplicialComplex V) : DecidablePred (· ∈ K) :=
  Classical.decPred _

/-! ### 1. Pure weighted simplicial complexes, weights, distributions, and links -/

/-- A finite pure simplicial complex whose maximal faces have cardinality `dim` (`≥ 1`), equipped
with a strictly positive top-level probability distribution `topWeight` (`π_d`). -/
@[ext]
structure WeightedSimplicialComplex (V : Type*) [Fintype V] where
  /-- Underlying non-void pure pre-abstract simplicial complex. -/
  complex : PreAbstractSimplicialComplex V
  /-- Cardinality `d` of every maximal face. -/
  dim : ℕ
  /-- Positivity of the maximal face cardinality `d`. -/
  dim_pos : 0 < dim
  /-- The complex contains at least one nonempty face. -/
  nonvoid : complex ≠ ⊥
  /-- Every nonempty face extends to a face of cardinality `d`. -/
  pure : complex.IsPure (dim - 1)
  /-- Top-level probability weight `π_d` on faces of cardinality `d`. -/
  topWeight : Finset V → ℝ
  /-- Every top-dimensional face has strictly positive weight. -/
  topWeight_pos : ∀ T : Finset V, T ∈ complex → T.card = dim → 0 < topWeight T
  /-- Top-level weights sum to `1`. -/
  topWeight_sum :
    (Finset.univ.filter fun T : Finset V ↦ T ∈ complex ∧ T.card = dim).sum topWeight = 1

namespace WeightedSimplicialComplex

section ComplexAPI

variable {V : Type*} [Fintype V] (C : WeightedSimplicialComplex V)

/-- Membership of a finite vertex set `S` as a face (including `∅`) of `C`. -/
def IsFace (S : Finset V) : Prop := S = ∅ ∨ S ∈ C.complex

noncomputable instance instDecidablePredIsFace : DecidablePred C.IsFace :=
  Classical.decPred _

theorem isFace_def (S : Finset V) : C.IsFace S = (S = ∅ ∨ S ∈ C.complex) := rfl

@[simp, grind =]
theorem isFace_iff {S : Finset V} : C.IsFace S ↔ S = ∅ ∨ S ∈ C.complex := Iff.rfl

theorem isFace_empty : C.IsFace ∅ := Or.inl rfl

theorem isFace_of_mem {S : Finset V} (hS : S ∈ C.complex) : C.IsFace S := Or.inr hS

theorem mem_complex_of_isFace_of_pos {S : Finset V} (hS : C.IsFace S) (hpos : 0 < S.card) :
    S ∈ C.complex := by
  rcases hS with rfl | hS
  · simp at hpos
  · exact hS

theorem isFace_subset {S T : Finset V} (hT : C.IsFace T) (hST : S ⊆ T) : C.IsFace S := by
  rcases eq_or_ne S ∅ with rfl | hSne
  · exact Or.inl rfl
  · have hSpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    have hTpos : 0 < T.card := hSpos.trans_le (Finset.card_le_card hST)
    exact Or.inr ((C.complex.isRelLowerSet_faces (C.mem_complex_of_isFace_of_pos hT hTpos)).2 hST
      (Finset.nonempty_iff_ne_empty.mpr hSne))

theorem isFace_card_le {S : Finset V} (hS : C.IsFace S) : S.card ≤ C.dim := by
  rcases hS with rfl | hS
  · simp
  · have hle := C.pure.card_le hS
    have hdim := C.dim_pos
    omega

theorem exists_top_coface_of_isFace {S : Finset V} (hS : C.IsFace S) :
    ∃ T : Finset V, T ∈ C.complex ∧ S ⊆ T ∧ T.card = C.dim := by
  have hdim := C.dim_pos
  rcases hS with rfl | hS
  · obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr C.nonvoid)
    obtain ⟨T, hT, _, hcard⟩ := C.pure.exists_coface hσ
    exact ⟨T, hT, Finset.empty_subset T, by omega⟩
  · obtain ⟨T, hT, hST, hcard⟩ := C.pure.exists_coface hS
    exact ⟨T, hT, hST, by omega⟩

/-- The collection `C(k)` of faces of `C` of cardinality `k`. -/
abbrev Face (k : ℕ) : Type _ := {S : Finset V // C.IsFace S ∧ S.card = k}

noncomputable instance instFintypeFace (k : ℕ) : Fintype (C.Face k) :=
  Subtype.fintype fun S : Finset V ↦ C.IsFace S ∧ S.card = k

instance instDecidableEqFace [DecidableEq V] (k : ℕ) : DecidableEq (C.Face k) :=
  Subtype.instDecidableEq

/-- `C(0)` consists solely of the empty face `∅`. -/
@[instance_reducible]
def uniqueFaceZero : Unique (C.Face 0) where
  default := ⟨∅, C.isFace_empty, Finset.card_empty⟩
  uniq S := Subtype.ext (Finset.card_eq_zero.mp S.2.2)

theorem nonempty_face_of_le {k : ℕ} (hk : k ≤ C.dim) : Nonempty (C.Face k) := by
  obtain ⟨T, hT, _, hTcard⟩ := C.exists_top_coface_of_isFace C.isFace_empty
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (hk.trans_eq hTcard.symm)
  exact ⟨⟨S, C.isFace_subset (C.isFace_of_mem hT) hST, hScard⟩⟩

theorem nontrivial_face_of_pos_of_lt {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < C.dim) :
    Nontrivial (C.Face k) := by
  classical
  obtain ⟨T, hT, _, hTcard⟩ := C.exists_top_coface_of_isFace C.isFace_empty
  obtain ⟨S₀, hS₀T, hS₀card⟩ := Finset.exists_subset_card_eq (show k - 1 ≤ T.card by omega)
  have hdiff : 1 < (T \ S₀).card := by
    rw [Finset.card_sdiff_of_subset hS₀T, hTcard, hS₀card]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hdiff
  obtain ⟨hxT, hxS₀⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyT, hyS₀⟩ := Finset.mem_sdiff.mp hy
  refine ⟨⟨⟨insert x S₀, C.isFace_subset (C.isFace_of_mem hT) (Finset.insert_subset hxT hS₀T), ?_⟩,
    ⟨insert y S₀, C.isFace_subset (C.isFace_of_mem hT) (Finset.insert_subset hyT hS₀T), ?_⟩, ?_⟩⟩
  · rw [Finset.card_insert_of_notMem hxS₀, hS₀card]; omega
  · rw [Finset.card_insert_of_notMem hyS₀, hS₀card]; omega
  · intro heq
    have hmem : x ∈ insert y S₀ := by rw [← Subtype.mk.inj heq]; exact Finset.mem_insert_self x S₀
    rcases Finset.mem_insert.mp hmem with rfl | hx'
    · exact hxy rfl
    · exact hxS₀ hx'

theorem nontrivial_face_of_nontrivial_top (htop : Nontrivial (C.Face C.dim))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ C.dim) : Nontrivial (C.Face k) := by
  rcases lt_or_eq_of_le hk2 with hlt | rfl
  · exact C.nontrivial_face_of_pos_of_lt hk1 hlt
  · exact htop

/-- Auxiliary recursive face weight over codimension `m = dim - |S|`. -/
noncomputable def weightAux [DecidableEq V] : ℕ → Finset V → ℝ
  | 0, S => C.topWeight S
  | m + 1, S =>
    (Finset.univ.filter fun T : Finset V ↦ C.IsFace T ∧ S ⊆ T ∧ T.card = S.card + 1).sum
      (weightAux m)

/-- Recursive face weight function `w(S)`: equals `topWeight S` on `C(d)` and sums `w(T)` over
immediate supersets `T ⊃ S` of size `|S| + 1` for `|S| < d`. -/
noncomputable def weight [DecidableEq V] (S : Finset V) : ℝ :=
  weightAux C (C.dim - S.card) S

theorem weight_def [DecidableEq V] (S : Finset V) :
    C.weight S = weightAux C (C.dim - S.card) S := rfl

@[simp]
theorem weight_of_card_eq [DecidableEq V] {S : Finset V} (hcard : S.card = C.dim) :
    C.weight S = C.topWeight S := by
  rw [weight_def, Nat.sub_eq_zero_of_le hcard.ge, weightAux]

theorem weight_of_card_lt [DecidableEq V] {S : Finset V} (hcard : S.card < C.dim) :
    C.weight S =
      (Finset.univ.filter fun T : Finset V ↦ C.IsFace T ∧ S ⊆ T ∧ T.card = S.card + 1).sum
        C.weight := by
  rw [weight_def, show C.dim - S.card = (C.dim - (S.card + 1)) + 1 by omega, weightAux]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTcard : T.card = S.card + 1 := (Finset.mem_filter.mp hT).2.2.2
  rw [weight_def, hTcard]

private lemma weightAux_eq_factorial_mul_sum [DecidableEq V] :
    ∀ (m : ℕ) (S : Finset V), C.IsFace S → C.dim - S.card = m →
      weightAux C m S = (m.factorial : ℝ) *
        (Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ S ⊆ U ∧ U.card = C.dim).sum
          C.topWeight
  | 0, S, hS, hm => by
      have hScard : S.card = C.dim := by have := C.isFace_card_le hS; omega
      have hSmem : S ∈ C.complex := C.mem_complex_of_isFace_of_pos hS (hScard ▸ C.dim_pos)
      have hfilt : (Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ S ⊆ U ∧ U.card = C.dim) =
          {S} := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hSU, hUc⟩ ↦ (Finset.eq_of_subset_of_card_le hSU (by omega)).symm, ?_⟩
        rintro rfl
        exact ⟨hSmem, Finset.Subset.rfl, hScard⟩
      rw [weightAux, hfilt, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, one_mul]
  | m + 1, S, hS, hm => by
      have hScard : S.card < C.dim := by omega
      rw [weightAux]
      let F := Finset.univ.filter fun T : Finset V ↦ C.IsFace T ∧ S ⊆ T ∧ T.card = S.card + 1
      let G := Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ S ⊆ U ∧ U.card = C.dim
      have hstep : F.sum (weightAux C m) =
          F.sum fun T ↦ (m.factorial : ℝ) *
            (G.filter fun U ↦ T ⊆ U).sum C.topWeight := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        obtain ⟨hTF, hST, hTc⟩ := (Finset.mem_filter.mp hT).2
        rw [weightAux_eq_factorial_mul_sum m T hTF (by omega)]
        congr 2
        ext U
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hU, hTU, hUc⟩ ↦ ⟨⟨hU, hST.trans hTU, hUc⟩, hTU⟩,
          fun ⟨⟨hU, _, hUc⟩, hTU⟩ ↦ ⟨hU, hTU, hUc⟩⟩
      rw [hstep, ← Finset.mul_sum]
      have hcomm : (F.sum fun T ↦ (G.filter fun U ↦ T ⊆ U).sum C.topWeight) =
          G.sum fun U ↦ ((F.filter fun T ↦ T ⊆ U).card : ℝ) * C.topWeight U := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> simp
      rw [hcomm]
      have hcnt : ∀ U ∈ G, (F.filter fun T ↦ T ⊆ U).card = m + 1 := fun U hU ↦ by
        obtain ⟨hUmem, hSU, hUc⟩ := (Finset.mem_filter.mp hU).2
        have hVne : Nonempty V := by
          obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [hUc]; omega)
          exact ⟨x⟩
        obtain ⟨x₀⟩ := hVne
        let pick : Finset V → V := fun T ↦
          if h1 : (T \ S).card = 1 then Classical.choose (Finset.card_eq_one.mp h1) else x₀
        have hpick : ∀ (T : Finset V) (h1 : (T \ S).card = 1), T \ S = {pick T} := fun T h1 ↦ by
          simp only [pick, h1, ↓reduceDIte]
          exact Classical.choose_spec (Finset.card_eq_one.mp h1)
        have hbij : (F.filter fun T ↦ T ⊆ U).card = (U \ S).card := by
          refine Finset.card_bij (fun T _ ↦ pick T)
            (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun x hx ↦ ?_)
          · obtain ⟨hTF, hTU⟩ := Finset.mem_filter.mp hT
            obtain ⟨_, hST, hTc⟩ := (Finset.mem_filter.mp hTF).2
            have h1 : (T \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hST, hTc]; omega
            have hxTS : pick T ∈ T \ S := (hpick T h1) ▸ Finset.mem_singleton_self (pick T)
            exact Finset.sdiff_subset_sdiff hTU Finset.Subset.rfl hxTS
          · obtain ⟨hTF₁, _⟩ := Finset.mem_filter.mp hT₁
            obtain ⟨_, hST₁, hTc₁⟩ := (Finset.mem_filter.mp hTF₁).2
            have h1₁ : (T₁ \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hST₁, hTc₁]; omega
            obtain ⟨hTF₂, _⟩ := Finset.mem_filter.mp hT₂
            obtain ⟨_, hST₂, hTc₂⟩ := (Finset.mem_filter.mp hTF₂).2
            have h1₂ : (T₂ \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hST₂, hTc₂]; omega
            have hs₁ := hpick T₁ h1₁
            have hs₂ := hpick T₂ h1₂
            rw [← Finset.sdiff_union_of_subset hST₁, hs₁, hEq, ← hs₂,
              Finset.sdiff_union_of_subset hST₂]
          · obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hx
            have hsub : insert x S ⊆ U := Finset.insert_subset hxU hSU
            have hcard' : (insert x S).card = S.card + 1 :=
              Finset.card_insert_of_notMem hxS
            have hmemF : insert x S ∈ F.filter fun T ↦ T ⊆ U := by
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, C.isFace_subset (C.isFace_of_mem hUmem) hsub,
                Finset.subset_insert x S, hcard'⟩, hsub⟩
            refine ⟨insert x S, hmemF, ?_⟩
            have h1 : (insert x S \ S).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_insert x S), hcard']; omega
            have hx1 : pick (insert x S) ∈ insert x S \ S :=
              (hpick (insert x S) h1) ▸ Finset.mem_singleton_self (pick (insert x S))
            obtain ⟨hxins, hxnot⟩ := Finset.mem_sdiff.mp hx1
            exact (Finset.mem_insert.mp hxins).resolve_right hxnot
        rw [hbij, Finset.card_sdiff_of_subset hSU, hUc]
        omega
      rw [Finset.sum_congr rfl fun U hU ↦ by rw [hcnt U hU], ← Finset.mul_sum, ← mul_assoc,
        ← Nat.cast_mul, mul_comm (m.factorial), Nat.factorial_succ]

theorem weight_eq_factorial_mul_sum [DecidableEq V] {S : Finset V} (hS : C.IsFace S) :
    C.weight S = ((C.dim - S.card).factorial : ℝ) *
      (Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ S ⊆ U ∧ U.card = C.dim).sum
        C.topWeight :=
  weightAux_eq_factorial_mul_sum C (C.dim - S.card) S hS rfl

theorem weight_pos [DecidableEq V] {S : Finset V} (hS : C.IsFace S) : 0 < C.weight S := by
  rw [C.weight_eq_factorial_mul_sum hS]
  obtain ⟨U, hUmem, hSU, hUc⟩ := C.exists_top_coface_of_isFace hS
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
  exact Finset.sum_pos' (fun T hT ↦ (C.topWeight_pos T (Finset.mem_filter.mp hT).2.1
      (Finset.mem_filter.mp hT).2.2.2).le)
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hUmem, hSU, hUc⟩,
      C.topWeight_pos U hUmem hUc⟩

theorem weight_empty [DecidableEq V] : C.weight ∅ = (C.dim.factorial : ℝ) := by
  rw [C.weight_eq_factorial_mul_sum C.isFace_empty, Finset.card_empty, Nat.sub_zero]
  have hfilt : (Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ ∅ ⊆ U ∧ U.card = C.dim) =
      Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ U.card = C.dim := by
    ext U; simp
  rw [hfilt, C.topWeight_sum, mul_one]

/-- Level-`k` stationary probability distribution `π_k(S) = (k! / d!) * w(S)` on `C(k)`. -/
noncomputable def dist [DecidableEq V] (k : ℕ) (S : C.Face k) : ℝ :=
  (k.factorial : ℝ) / (C.dim.factorial : ℝ) * C.weight S.1

theorem dist_def [DecidableEq V] (k : ℕ) (S : C.Face k) :
    C.dist k S = (k.factorial : ℝ) / (C.dim.factorial : ℝ) * C.weight S.1 := rfl

@[simp, grind =]
theorem dist_apply [DecidableEq V] (k : ℕ) (S : C.Face k) :
    C.dist k S = (k.factorial : ℝ) / (C.dim.factorial : ℝ) * C.weight S.1 := rfl

theorem dist_pos [DecidableEq V] (k : ℕ) (S : C.Face k) : 0 < C.dist k S :=
  mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (Nat.cast_pos.mpr (Nat.factorial_pos C.dim))) (C.weight_pos S.2.1)

theorem dist_nonneg [DecidableEq V] (k : ℕ) (S : C.Face k) : 0 ≤ C.dist k S :=
  (C.dist_pos k S).le

theorem sum_weight_face [DecidableEq V] (k : ℕ) (_hk : k ≤ C.dim) :
    (∑ S : C.Face k, C.weight S.1) = ((C.dim - k).factorial : ℝ) * (C.dim.choose k : ℝ) := by
  let G := Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ U.card = C.dim
  have hstep : (∑ S : C.Face k, C.weight S.1) =
      ∑ S : C.Face k, ((C.dim - k).factorial : ℝ) *
        (G.filter fun U ↦ S.1 ⊆ U).sum C.topWeight := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [C.weight_eq_factorial_mul_sum S.2.1, S.2.2]
    congr 2
    ext U
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hU, hSU, hUc⟩ ↦ ⟨⟨hU, hUc⟩, hSU⟩, fun ⟨⟨hU, hUc⟩, hSU⟩ ↦ ⟨hU, hSU, hUc⟩⟩
  rw [hstep, ← Finset.mul_sum]
  have hcomm : (∑ S : C.Face k, (G.filter fun U ↦ S.1 ⊆ U).sum C.topWeight) =
      G.sum fun U ↦
        (((Finset.univ : Finset (C.Face k)).filter fun S ↦ S.1 ⊆ U).card : ℝ) *
          C.topWeight U := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  rw [hcomm]
  have hcnt : ∀ U ∈ G,
      ((Finset.univ : Finset (C.Face k)).filter fun S ↦ S.1 ⊆ U).card = C.dim.choose k :=
    fun U hU ↦ by
      obtain ⟨hUmem, hUc⟩ := (Finset.mem_filter.mp hU).2
      rw [← hUc, ← Finset.card_powersetCard k U]
      refine Finset.card_bij (fun S _ ↦ S.1) (fun S hS ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun T hT ↦ ?_)
      · exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hS).2, S.2.2⟩
      · obtain ⟨hTU, hTc⟩ := Finset.mem_powersetCard.mp hT
        exact ⟨⟨T, C.isFace_subset (C.isFace_of_mem hUmem) hTU, hTc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU⟩, rfl⟩
  rw [Finset.sum_congr rfl fun U hU ↦ by rw [hcnt U hU], ← Finset.mul_sum, C.topWeight_sum,
    mul_one, mul_comm]

theorem isProbDist_dist [DecidableEq V] (k : ℕ) (hk : k ≤ C.dim) :
    IsProbDist (C.dist k) := by
  refine ⟨C.dist_nonneg k, ?_⟩
  simp only [dist_apply, ← Finset.mul_sum, C.sum_weight_face k hk]
  have hfact : ((C.dim.choose k : ℝ) * (k.factorial : ℝ) * ((C.dim - k).factorial : ℝ)) =
      (C.dim.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hd : (C.dim.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hd]
  linarith

/-- The link weighted simplicial complex `C_S` of a face `S` with `|S| < d`. -/
noncomputable def link [DecidableEq V] {S : Finset V} (hS : C.IsFace S)
    (hcard : S.card < C.dim) : WeightedSimplicialComplex V where
  complex := PreAbstractSimplicialComplex.link C.complex S
  dim := C.dim - S.card
  dim_pos := by omega
  nonvoid := by
    obtain ⟨U, hUmem, hSU, hUc⟩ := C.exists_top_coface_of_isFace hS
    have hne : (U \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hSU, hUc]; omega)
    intro hbot
    have hmem : U \ S ∈ PreAbstractSimplicialComplex.link C.complex S :=
      PreAbstractSimplicialComplex.mem_link_nonempty.mpr
        ⟨hne, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_self_eq_union,
          Finset.union_eq_left.mpr hSU]⟩
    rw [hbot] at hmem
    exact hmem.elim
  pure := by
    rcases hS with rfl | hSmem
    · rw [PreAbstractSimplicialComplex.link_empty, Finset.card_empty, Nat.sub_zero]
      exact C.pure
    · have hpure := C.pure.link (σ := S)
      rwa [show C.dim - 1 - S.card = C.dim - S.card - 1 by omega] at hpure
  topWeight T := ((C.dim - S.card).factorial : ℝ) / C.weight S * C.weight (S ∪ T)
  topWeight_pos T hT hTc := by
    obtain ⟨_, hdis, hTSmem⟩ := PreAbstractSimplicialComplex.mem_link.mp hT
    refine mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (C.weight_pos hS)) ?_
    rw [Finset.union_comm]
    exact C.weight_pos (C.isFace_of_mem hTSmem)
  topWeight_sum := by
    let F := Finset.univ.filter fun T : Finset V ↦
      T ∈ PreAbstractSimplicialComplex.link C.complex S ∧ T.card = C.dim - S.card
    let G := Finset.univ.filter fun U : Finset V ↦ U ∈ C.complex ∧ S ⊆ U ∧ U.card = C.dim
    have hbij : F.sum (fun T ↦ C.weight (S ∪ T)) = G.sum C.topWeight := by
      refine Finset.sum_bij (fun T _ ↦ S ∪ T) (fun T hT ↦ ?_)
        (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun U hU ↦ ?_) (fun T hT ↦ ?_)
      · obtain ⟨hTmem, hTc⟩ := (Finset.mem_filter.mp hT).2
        obtain ⟨_, hdis, hTS⟩ := PreAbstractSimplicialComplex.mem_link.mp hTmem
        rw [Finset.union_comm S T]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTS, Finset.subset_union_right, ?_⟩
        rw [Finset.card_union_of_disjoint hdis, hTc]; omega
      · obtain ⟨hT₁mem, _⟩ := (Finset.mem_filter.mp hT₁).2
        obtain ⟨_, hdis₁, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hT₁mem
        obtain ⟨hT₂mem, _⟩ := (Finset.mem_filter.mp hT₂).2
        obtain ⟨_, hdis₂, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hT₂mem
        have h1 : (S ∪ T₁) \ S = T₁ := Finset.union_sdiff_cancel_left hdis₁.symm
        have h2 : (S ∪ T₂) \ S = T₂ := Finset.union_sdiff_cancel_left hdis₂.symm
        rw [← h1, hEq, h2]
      · obtain ⟨hUmem, hSU, hUc⟩ := (Finset.mem_filter.mp hU).2
        have hne : (U \ S).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hSU, hUc]; omega)
        have hmem : U \ S ∈ PreAbstractSimplicialComplex.link C.complex S :=
          PreAbstractSimplicialComplex.mem_link_nonempty.mpr
            ⟨hne, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_self_eq_union,
              Finset.union_eq_left.mpr hSU]⟩
        refine ⟨U \ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem,
          by rw [Finset.card_sdiff_of_subset hSU, hUc]⟩, ?_⟩
        rw [Finset.union_sdiff_of_subset hSU]
      · obtain ⟨hTmem, hTc⟩ := (Finset.mem_filter.mp hT).2
        obtain ⟨_, hdis, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hTmem
        rw [C.weight_of_card_eq]
        rw [Finset.card_union_of_disjoint hdis.symm, hTc]; omega
    simp_rw [← Finset.mul_sum]
    change (((C.dim - S.card).factorial : ℝ) / C.weight S) *
        (F.sum fun T ↦ C.weight (S ∪ T)) = 1
    rw [hbij, C.weight_eq_factorial_mul_sum hS]
    have hw : C.weight S ≠ 0 := (C.weight_pos hS).ne'
    have hf : ((C.dim - S.card).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsumG : G.sum C.topWeight = C.weight S / ((C.dim - S.card).factorial : ℝ) := by
      rw [C.weight_eq_factorial_mul_sum hS, mul_div_cancel_left₀ _ hf]
    rw [hsumG]
    field_simp [hw, hf]

theorem link_isFace_iff [DecidableEq V] {S : Finset V} (hS : C.IsFace S)
    (hcard : S.card < C.dim) {T : Finset V} :
    (C.link hS hcard).IsFace T ↔ Disjoint T S ∧ C.IsFace (S ∪ T) := by
  rw [isFace_iff, isFace_iff]
  change (T = ∅ ∨ T ∈ PreAbstractSimplicialComplex.link C.complex S) ↔
    Disjoint T S ∧ (S ∪ T = ∅ ∨ S ∪ T ∈ C.complex)
  rw [PreAbstractSimplicialComplex.mem_link]
  constructor
  · rintro (rfl | ⟨_, hdis, hTS⟩)
    · exact ⟨Finset.disjoint_empty_left S, by simpa using hS⟩
    · exact ⟨hdis, Or.inr (Finset.union_comm S T ▸ hTS)⟩
  · rintro ⟨hdis, hST⟩
    rcases eq_or_ne T ∅ with rfl | hTne
    · exact Or.inl rfl
    · have hTpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
      have hTSmem : T ∪ S ∈ C.complex := by
        rw [Finset.union_comm]
        refine C.mem_complex_of_isFace_of_pos hST ?_
        calc 0 < T.card := hTpos
          _ ≤ (S ∪ T).card := Finset.card_le_card Finset.subset_union_right
      exact Or.inr ⟨(C.complex.isRelLowerSet_faces hTSmem).2 Finset.subset_union_left
        (Finset.nonempty_iff_ne_empty.mpr hTne), hdis, hTSmem⟩

theorem link_weight_eq [DecidableEq V] {S : Finset V} (hS : C.IsFace S)
    (hcard : S.card < C.dim) {T : Finset V} (hT : (C.link hS hcard).IsFace T) :
    (C.link hS hcard).weight T =
      ((C.dim - S.card).factorial : ℝ) / C.weight S * C.weight (S ∪ T) := by
  have hTcard : T.card ≤ C.dim - S.card := (C.link hS hcard).isFace_card_le hT
  obtain ⟨hdis, hST⟩ := (C.link_isFace_iff hS hcard).mp hT
  have hSTcard : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdis.symm
  rw [(C.link hS hcard).weight_eq_factorial_mul_sum hT, C.weight_eq_factorial_mul_sum hST]
  change (((C.dim - S.card - T.card).factorial : ℝ) * _) =
    ((C.dim - S.card).factorial : ℝ) / C.weight S *
      (((C.dim - (S ∪ T).card).factorial : ℝ) * _)
  rw [hSTcard, show C.dim - (S.card + T.card) = C.dim - S.card - T.card by omega]
  let F := Finset.univ.filter fun U : Finset V ↦
    U ∈ (C.link hS hcard).complex ∧ T ⊆ U ∧ U.card = (C.link hS hcard).dim
  let G := Finset.univ.filter fun W : Finset V ↦ W ∈ C.complex ∧ S ∪ T ⊆ W ∧ W.card = C.dim
  have hsum : F.sum (C.link hS hcard).topWeight =
      ((C.dim - S.card).factorial : ℝ) / C.weight S * G.sum C.topWeight := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun U _ ↦ S ∪ U) (fun U hU ↦ ?_)
      (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_) (fun W hW ↦ ?_) (fun U hU ↦ ?_)
    · obtain ⟨hUmem, hTU, hUc⟩ := (Finset.mem_filter.mp hU).2
      obtain ⟨_, hdisU, hSU⟩ := PreAbstractSimplicialComplex.mem_link.mp hUmem
      have hUc' : U.card = C.dim - S.card := hUc
      rw [Finset.union_comm S U]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSU,
        Finset.union_subset (Finset.subset_union_right (s₁ := U))
          (hTU.trans Finset.subset_union_left), ?_⟩
      rw [Finset.card_union_of_disjoint hdisU, hUc']; omega
    · obtain ⟨hU₁mem, _⟩ := (Finset.mem_filter.mp hU₁).2
      obtain ⟨_, hdis₁, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hU₁mem
      obtain ⟨hU₂mem, _⟩ := (Finset.mem_filter.mp hU₂).2
      obtain ⟨_, hdis₂, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hU₂mem
      have h1 : (S ∪ U₁) \ S = U₁ := Finset.union_sdiff_cancel_left hdis₁.symm
      have h2 : (S ∪ U₂) \ S = U₂ := Finset.union_sdiff_cancel_left hdis₂.symm
      rw [← h1, hEq, h2]
    · obtain ⟨hWmem, hSTW, hWc⟩ := (Finset.mem_filter.mp hW).2
      have hSW : S ⊆ W := Finset.subset_union_left.trans hSTW
      have hTW : T ⊆ W \ S := Finset.subset_sdiff.mpr ⟨Finset.subset_union_right.trans hSTW, hdis⟩
      have hne : (W \ S).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hSW, hWc]; omega)
      have hmem : W \ S ∈ (C.link hS hcard).complex :=
        PreAbstractSimplicialComplex.mem_link_nonempty.mpr
          ⟨hne, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_self_eq_union,
            Finset.union_eq_left.mpr hSW]⟩
      refine ⟨W \ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, hTW, ?_⟩,
        Finset.union_sdiff_of_subset hSW⟩
      change (W \ S).card = C.dim - S.card
      rw [Finset.card_sdiff_of_subset hSW, hWc]
    · obtain ⟨hUmem, _, hUc⟩ := (Finset.mem_filter.mp hU).2
      obtain ⟨_, hdisU, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hUmem
      have hUc' : U.card = C.dim - S.card := hUc
      change ((C.dim - S.card).factorial : ℝ) / C.weight S * C.weight (S ∪ U) =
        ((C.dim - S.card).factorial : ℝ) / C.weight S * C.topWeight (S ∪ U)
      have hunion_card : (S ∪ U).card = C.dim := by
        rw [Finset.card_union_of_disjoint hdisU.symm, hUc']; omega
      rw [C.weight_of_card_eq hunion_card]
  change (((C.dim - S.card - T.card).factorial : ℝ) * F.sum (C.link hS hcard).topWeight) =
    ((C.dim - S.card).factorial : ℝ) / C.weight S *
      (((C.dim - S.card - T.card).factorial : ℝ) * G.sum C.topWeight)
  rw [hsum]
  ring

theorem link_dist_eq [DecidableEq V] {S : Finset V} (hS : C.IsFace S)
    (hcard : S.card < C.dim) {m : ℕ} (T : (C.link hS hcard).Face m) :
    (C.link hS hcard).dist m T = (m.factorial : ℝ) * C.weight (S ∪ T.1) / C.weight S := by
  rw [dist_apply, C.link_weight_eq hS hcard T.2.1]
  have hd : ((C.dim - S.card).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw : C.weight S ≠ 0 := (C.weight_pos hS).ne'
  change (m.factorial : ℝ) / ((C.dim - S.card).factorial : ℝ) *
    (((C.dim - S.card).factorial : ℝ) / C.weight S * C.weight (S ∪ T.1)) =
    (m.factorial : ℝ) * C.weight (S ∪ T.1) / C.weight S
  field_simp [hd, hw]

theorem link_dist_two_eq [DecidableEq V] {S : Finset V} (hS : C.IsFace S)
    (hcard : S.card < C.dim) (T : (C.link hS hcard).Face 2) :
    (C.link hS hcard).dist 2 T = 2 * C.weight (S ∪ T.1) / C.weight S := by
  rw [C.link_dist_eq hS hcard T]
  norm_num

theorem link_dist_one_eq [DecidableEq V] {S : Finset V} (hS : C.IsFace S)
    (hcard : S.card < C.dim) (T : (C.link hS hcard).Face 1) :
    (C.link hS hcard).dist 1 T = C.weight (S ∪ T.1) / C.weight S := by
  rw [C.link_dist_eq hS hcard T]
  norm_num

end ComplexAPI

/-! ### 2. Up/down random walks, local walks, Dirichlet forms, and cospectrality -/

section RandomWalks

variable {V : Type*} [Fintype V] [DecidableEq V] (C : WeightedSimplicialComplex V)

/-- Going-up transition operator `P_k^↑ : C(k) × C(k + 1) → ℝ`: from `S ∈ C(k)`, transition to
`U ∈ C(k + 1)` containing `S` with probability `w(U) / w(S)`. -/
noncomputable def upOp (k : ℕ) : Matrix (C.Face k) (C.Face (k + 1)) ℝ :=
  Matrix.of fun S U ↦ if S.1 ⊆ U.1 then C.weight U.1 / C.weight S.1 else 0

theorem upOp_def (k : ℕ) :
    C.upOp k = Matrix.of fun S U ↦ if S.1 ⊆ U.1 then C.weight U.1 / C.weight S.1 else 0 := rfl

@[simp, grind =]
theorem upOp_apply (k : ℕ) (S : C.Face k) (U : C.Face (k + 1)) :
    C.upOp k S U = if S.1 ⊆ U.1 then C.weight U.1 / C.weight S.1 else 0 := rfl

theorem upOp_nonneg (k : ℕ) (S : C.Face k) (U : C.Face (k + 1)) : 0 ≤ C.upOp k S U := by
  rw [upOp_apply]
  split_ifs
  · exact div_nonneg (C.weight_pos U.2.1).le (C.weight_pos S.2.1).le
  · exact le_rfl

theorem upOp_row_sum {k : ℕ} (hk : k < C.dim) (S : C.Face k) :
    ∑ U : C.Face (k + 1), C.upOp k S U = 1 := by
  have hScard : S.1.card < C.dim := by rw [S.2.2]; exact hk
  have hnum : (∑ U : C.Face (k + 1), if S.1 ⊆ U.1 then C.weight U.1 else 0) = C.weight S.1 := by
    rw [C.weight_of_card_lt hScard, ← Finset.sum_filter]
    refine Finset.sum_bij (fun U _ ↦ U.1) (fun U hU ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun T hT ↦ ?_) (fun U _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨U.2.1, (Finset.mem_filter.mp hU).2, by rw [U.2.2, S.2.2]⟩
    · obtain ⟨hTF, hST, hTc⟩ := (Finset.mem_filter.mp hT).2
      exact ⟨⟨T, hTF, by rw [hTc, S.2.2]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hST⟩, rfl⟩
  calc (∑ U : C.Face (k + 1), C.upOp k S U)
      = ∑ U : C.Face (k + 1), (if S.1 ⊆ U.1 then C.weight U.1 else 0) / C.weight S.1 := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [upOp_apply]
        split_ifs <;> simp [zero_div]
    _ = (∑ U : C.Face (k + 1), if S.1 ⊆ U.1 then C.weight U.1 else 0) / C.weight S.1 := by
        rw [← Finset.sum_div]
    _ = C.weight S.1 / C.weight S.1 := by rw [hnum]
    _ = 1 := div_self (C.weight_pos S.2.1).ne'

/-- Going-down transition operator `P_k^↓ : C(k) × C(k - 1) → ℝ`: from `U ∈ C(k)`, remove one
element uniformly at random (`1 / k` for each `S ⊂ U` of size `k - 1`). -/
noncomputable def downOp (k : ℕ) : Matrix (C.Face k) (C.Face (k - 1)) ℝ :=
  Matrix.of fun U S ↦ if S.1 ⊆ U.1 then (1 : ℝ) / (k : ℝ) else 0

theorem downOp_def (k : ℕ) :
    C.downOp k = Matrix.of fun U S ↦ if S.1 ⊆ U.1 then (1 : ℝ) / (k : ℝ) else 0 := rfl

@[simp, grind =]
theorem downOp_apply (k : ℕ) (U : C.Face k) (S : C.Face (k - 1)) :
    C.downOp k U S = if S.1 ⊆ U.1 then (1 : ℝ) / (k : ℝ) else 0 := rfl

/-- Step going-down operator `P_{m+1}^↓ : C(m + 1) × C(m) → ℝ` with clean codomain `C(m)`. -/
noncomputable def downStep (m : ℕ) : Matrix (C.Face (m + 1)) (C.Face m) ℝ :=
  Matrix.of fun U S ↦ if S.1 ⊆ U.1 then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0

@[simp, grind =]
theorem downStep_apply (m : ℕ) (U : C.Face (m + 1)) (S : C.Face m) :
    C.downStep m U S = if S.1 ⊆ U.1 then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0 := rfl

theorem downOp_nonneg (k : ℕ) (U : C.Face k) (S : C.Face (k - 1)) : 0 ≤ C.downOp k U S := by
  rw [downOp_apply]
  split_ifs
  · positivity
  · exact le_rfl

theorem downStep_nonneg (m : ℕ) (U : C.Face (m + 1)) (S : C.Face m) : 0 ≤ C.downStep m U S := by
  rw [downStep_apply]
  split_ifs
  · positivity
  · exact le_rfl

theorem downOp_row_sum {k : ℕ} (hk : 1 ≤ k) (U : C.Face k) :
    ∑ S : C.Face (k - 1), C.downOp k U S = 1 := by
  have hfilt : (Finset.univ.filter fun S : C.Face (k - 1) ↦ S.1 ⊆ U.1).card = k := by
    have hchoose : U.1.card.choose (k - 1) = k := by
      rw [U.2.2]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp
    calc (Finset.univ.filter fun S : C.Face (k - 1) ↦ S.1 ⊆ U.1).card
        = (U.1.powersetCard (k - 1)).card := by
          refine Finset.card_bij (fun S _ ↦ S.1)
            (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hS).2, S.2.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun T hT ↦ ?_)
          obtain ⟨hTU, hTc⟩ := Finset.mem_powersetCard.mp hT
          exact ⟨⟨T, C.isFace_subset U.2.1 hTU, hTc⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU⟩, rfl⟩
      _ = U.1.card.choose (k - 1) := Finset.card_powersetCard (k - 1) U.1
      _ = k := hchoose
  simp_rw [downOp_apply]
  rw [← Finset.sum_filter]
  have hsum : (Finset.univ.filter fun S : C.Face (k - 1) ↦ S.1 ⊆ U.1).sum
      (fun _ ↦ (1 : ℝ) / (k : ℝ)) = k • ((1 : ℝ) / (k : ℝ)) := by
    rw [Finset.sum_const, hfilt]
  rw [hsum, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

theorem downStep_row_sum (m : ℕ) (U : C.Face (m + 1)) :
    ∑ S : C.Face m, C.downStep m U S = 1 := by
  have h1 := C.downOp_row_sum (Nat.succ_pos m) U
  rw [← h1]
  refine Finset.sum_bij (fun S _ ↦ ⟨S.1, S.2.1, by have := S.2.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun S _ ↦ ⟨⟨S.1, S.2.1, by have := S.2.2; omega⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

theorem downOp_succ_mulVec (m : ℕ) (g : C.Face ((m + 1) - 1) → ℝ) :
    C.downOp (m + 1) *ᵥ g = C.downStep m *ᵥ (fun S : C.Face m ↦
      g ⟨S.1, S.2.1, by have := S.2.2; omega⟩) := by
  ext U
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_bij (fun S _ ↦ ⟨S.1, S.2.1, by have := S.2.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun S _ ↦ ⟨⟨S.1, S.2.1, by have := S.2.2; omega⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Adjointness / detailed balance between `P_k^↑` and `P_{k+1}^↓`:
`π_k(S) * P_k^↑(S, U) = π_{k+1}(U) * P_{k+1}^↓(U, S)`. -/
theorem dist_mul_upOp_eq_dist_mul_downStep (k : ℕ) (S : C.Face k) (U : C.Face (k + 1)) :
    C.dist k S * C.upOp k S U = C.dist (k + 1) U * C.downStep k U S := by
  rw [dist_apply, upOp_apply, dist_apply, downStep_apply]
  split_ifs with hSU
  · have hwS : C.weight S.1 ≠ 0 := (C.weight_pos S.2.1).ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hwS, hk1]
  · ring

theorem dist_mul_upOp_eq_dist_mul_downOp (k : ℕ) (S : C.Face k) (U : C.Face (k + 1)) :
    C.dist k S * C.upOp k S U =
      C.dist (k + 1) U * C.downOp (k + 1) U ⟨S.1, S.2.1, by have := S.2.2; omega⟩ :=
  C.dist_mul_upOp_eq_dist_mul_downStep k S U

theorem l2Inner_upOp_eq_l2Inner_downStep (k : ℕ) (g : C.Face k → ℝ) (f : C.Face (k + 1) → ℝ) :
    l2Inner (C.dist k) g (C.upOp k *ᵥ f) = l2Inner (C.dist (k + 1)) (C.downStep k *ᵥ g) f := by
  simp only [l2Inner_def, mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  have hadj := C.dist_mul_upOp_eq_dist_mul_downStep k S U
  calc C.dist k S * (g S * (C.upOp k S U * f U))
      = (C.dist k S * C.upOp k S U) * g S * f U := by ring
    _ = (C.dist (k + 1) U * C.downStep k U S) * g S * f U := by rw [hadj]
    _ = C.dist (k + 1) U * (C.downStep k U S * g S * f U) := by ring

/-- Up-down random walk `P_k^∧ = P_k^↑ P_{k+1}^↓` on `C(k)` (`k < d`). -/
noncomputable def upDownWalk (k : ℕ) : Matrix (C.Face k) (C.Face k) ℝ :=
  C.upOp k * C.downStep k

theorem upDownWalk_def (k : ℕ) : C.upDownWalk k = C.upOp k * C.downStep k := rfl

@[simp, grind =]
theorem upDownWalk_apply (k : ℕ) (S S' : C.Face k) :
    C.upDownWalk k S S' = ∑ U : C.Face (k + 1), C.upOp k S U * C.downStep k U S' := rfl

/-- Down-up random walk `P_k^∨ = P_k^↓ P_{k-1}^↑` on `C(k)` (`1 ≤ k ≤ d`). -/
noncomputable def downUpWalk : (k : ℕ) → Matrix (C.Face k) (C.Face k) ℝ
  | 0 => 1
  | m + 1 => C.downStep m * C.upOp m

theorem downUpWalk_succ (m : ℕ) :
    C.downUpWalk (m + 1) = C.downStep m * C.upOp m := rfl

@[simp, grind =]
theorem downUpWalk_apply_succ (m : ℕ) (U U' : C.Face (m + 1)) :
    C.downUpWalk (m + 1) U U' = ∑ S : C.Face m, C.downStep m U S * C.upOp m S U' := rfl

theorem isStochasticMatrix_upDownWalk {k : ℕ} (hk : k < C.dim) :
    IsStochasticMatrix (C.upDownWalk k) := by
  refine ⟨fun S S' ↦ Finset.sum_nonneg fun U _ ↦
    mul_nonneg (C.upOp_nonneg k S U) (C.downStep_nonneg k U S'), fun S ↦ ?_⟩
  simp_rw [upDownWalk_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, C.downStep_row_sum k, mul_one]
  exact C.upOp_row_sum hk S

theorem isReversibleMeasure_upDownWalk (k : ℕ) :
    IsReversibleMeasure (C.upDownWalk k) (C.dist k) := fun S S' ↦ by
  simp only [upDownWalk_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have h1 := C.dist_mul_upOp_eq_dist_mul_downStep k S U
  have h2 := C.dist_mul_upOp_eq_dist_mul_downStep k S' U
  calc C.dist k S * (C.upOp k S U * C.downStep k U S')
      = (C.dist k S * C.upOp k S U) * C.downStep k U S' := by ring
    _ = (C.dist (k + 1) U * C.downStep k U S) * C.downStep k U S' := by rw [h1]
    _ = (C.dist (k + 1) U * C.downStep k U S') * C.downStep k U S := by ring
    _ = (C.dist k S' * C.upOp k S' U) * C.downStep k U S := by rw [← h2]
    _ = C.dist k S' * (C.upOp k S' U * C.downStep k U S) := by ring

theorem isStochasticMatrix_downUpWalk {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ C.dim) :
    IsStochasticMatrix (C.downUpWalk k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨fun U U' ↦ ?_, fun U ↦ ?_⟩
  · simp_rw [downUpWalk_apply_succ]
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (C.downStep_nonneg m U S) (C.upOp_nonneg m S U')
  · simp_rw [downUpWalk_apply_succ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, C.upOp_row_sum (by omega : m < C.dim), mul_one]
    exact C.downStep_row_sum m U

theorem isReversibleMeasure_downUpWalk {k : ℕ} (hk : 1 ≤ k) :
    IsReversibleMeasure (C.downUpWalk k) (C.dist k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro U U'
  simp only [downUpWalk_apply_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 := C.dist_mul_upOp_eq_dist_mul_downStep m S U
  have h2 := C.dist_mul_upOp_eq_dist_mul_downStep m S U'
  calc C.dist (m + 1) U * (C.downStep m U S * C.upOp m S U')
      = (C.dist (m + 1) U * C.downStep m U S) * C.upOp m S U' := by ring
    _ = (C.dist m S * C.upOp m S U) * C.upOp m S U' := by rw [← h1]
    _ = (C.dist m S * C.upOp m S U') * C.upOp m S U := by ring
    _ = (C.dist (m + 1) U' * C.downStep m U' S) * C.upOp m S U := by rw [h2]
    _ = C.dist (m + 1) U' * (C.downStep m U' S * C.upOp m S U) := by ring

/-- Descending chain of functions `f^{(i)} = P_i^↑ ⋯ P_{k-1}^↑ f` on `C(i)`
(`\eqref{eqn:f-level-i}`). -/
noncomputable def levelDown : ∀ (k i : ℕ), (C.Face k → ℝ) → (C.Face i → ℝ)
  | 0, 0, f => f
  | 0, _ + 1, _ => fun _ ↦ 0
  | k + 1, i, f =>
    if _ : i ≤ k then levelDown k i (C.upOp k *ᵥ f)
    else if h2 : i = k + 1 then fun S ↦ f ⟨S.1, S.2.1, S.2.2.trans h2⟩
    else fun _ ↦ 0

@[simp]
theorem levelDown_self (k : ℕ) (f : C.Face k → ℝ) : C.levelDown k k f = f := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [levelDown]
    split_ifs with h1 h2
    · omega
    · ext S; rfl
    · omega

theorem levelDown_succ {k i : ℕ} (hik : i ≤ k) (f : C.Face (k + 1) → ℝ) :
    C.levelDown (k + 1) i f = C.levelDown k i (C.upOp k *ᵥ f) := by
  rw [levelDown]
  split_ifs
  rfl

theorem levelDown_eq_upOp_step {k i : ℕ} (hik : i < k) (f : C.Face k → ℝ) :
    C.levelDown k i f = C.upOp i *ᵥ C.levelDown k (i + 1) f := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [C.levelDown_succ (by omega : i ≤ m)]
    rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | him
    · simp only [levelDown_self]
    · rw [C.levelDown_succ (by omega : i + 1 ≤ m), ih him]

theorem l2Inner_levelDown_one {k i : ℕ} (hik : i ≤ k) (f : C.Face k → ℝ) :
    l2Inner (C.dist i) (C.levelDown k i f) (fun _ ↦ 1) =
      l2Inner (C.dist k) f (fun _ ↦ 1) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp only [levelDown_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hik with rfl | him
    · simp only [levelDown_self]
    · rw [C.levelDown_succ (by omega), ih (by omega)]
      conv_lhs =>
        rw [l2Inner_comm (C.dist m), C.l2Inner_upOp_eq_l2Inner_downStep,
          l2Inner_comm (C.dist (m + 1))]
      congr 1
      ext U
      simp only [mulVec, dotProduct, mul_one, C.downStep_row_sum m]

theorem l2Var_levelDown_succ (m : ℕ) (f : C.Face (m + 1) → ℝ) :
    l2Var (C.dist (m + 1)) f - l2Var (C.dist m) (C.upOp m *ᵥ f) =
      (C.downUpWalk (m + 1)).dirichletEnergy (C.dist (m + 1)) f := by
  have hmean : l2Inner (C.dist m) (C.upOp m *ᵥ f) (fun _ ↦ 1) =
      l2Inner (C.dist (m + 1)) f (fun _ ↦ 1) := by
    rw [l2Inner_comm (C.dist m), C.l2Inner_upOp_eq_l2Inner_downStep, l2Inner_comm (C.dist (m + 1))]
    congr 1
    ext U
    simp only [mulVec, dotProduct, mul_one, C.downStep_row_sum m]
  have hinner : l2Inner (C.dist m) (C.upOp m *ᵥ f) (C.upOp m *ᵥ f) =
      l2Inner (C.dist (m + 1)) f (C.downUpWalk (m + 1) *ᵥ f) := by
    rw [C.l2Inner_upOp_eq_l2Inner_downStep, l2Inner_comm (C.dist (m + 1)), downUpWalk_succ,
      ← Matrix.mulVec_mulVec, l2Inner_comm (C.dist (m + 1))]
  rw [l2Var_def, l2Var_def, hmean, hinner, Matrix.dirichletEnergy_def, Matrix.dirichletForm_def,
    l2Inner_comm (C.dist (m + 1)) f (f - C.downUpWalk (m + 1) *ᵥ f)]
  simp only [l2Inner_def, Pi.sub_apply, sub_mul]
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun U _ ↦ by ring

/-- Variance Dirichlet form identity `\eqref{eqn:var-equiv}` for `P_k^∨`. -/
theorem dirichletEnergy_downUpWalk {k : ℕ} (hk1 : 1 ≤ k) (f : C.Face k → ℝ) :
    (C.downUpWalk k).dirichletEnergy (C.dist k) f =
      l2Var (C.dist k) f - l2Var (C.dist (k - 1)) (C.levelDown k (k - 1) f) := by
  cases k with
  | zero => omega
  | succ m =>
    change (C.downUpWalk (m + 1)).dirichletEnergy (C.dist (m + 1)) f =
      l2Var (C.dist (m + 1)) f - l2Var (C.dist m) (C.levelDown (m + 1) m f)
    rw [C.levelDown_succ le_rfl, C.levelDown_self]
    exact (C.l2Var_levelDown_succ m f).symm

/-- Variance Dirichlet form identity `\eqref{eqn:var-equiv-up}` for `P_{k-1}^∧`. -/
theorem dirichletEnergy_upDownWalk {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ C.dim)
    (g : C.Face (k - 1) → ℝ) :
    (C.upDownWalk (k - 1)).dirichletEnergy (C.dist (k - 1)) g =
      l2Var (C.dist (k - 1)) g - l2Var (C.dist k) (C.downOp k *ᵥ g) := by
  cases k with
  | zero => omega
  | succ m =>
    change (C.upDownWalk m).dirichletEnergy (C.dist m) g =
      l2Var (C.dist m) g - l2Var (C.dist (m + 1)) (C.downStep m *ᵥ g)
    have hmean : l2Inner (C.dist (m + 1)) (C.downStep m *ᵥ g) (fun _ ↦ 1) =
        l2Inner (C.dist m) g (fun _ ↦ 1) := by
      rw [← C.l2Inner_upOp_eq_l2Inner_downStep]
      congr 1
      ext S
      simp only [mulVec, dotProduct, mul_one, C.upOp_row_sum (by omega : m < C.dim) S]
    have hinner : l2Inner (C.dist (m + 1)) (C.downStep m *ᵥ g) (C.downStep m *ᵥ g) =
        l2Inner (C.dist m) g (C.upDownWalk m *ᵥ g) := by
      rw [← C.l2Inner_upOp_eq_l2Inner_downStep, upDownWalk_def, ← Matrix.mulVec_mulVec]
    rw [l2Var_def, l2Var_def, hmean, hinner, Matrix.dirichletEnergy_def, Matrix.dirichletForm_def]
    simp only [l2Inner_def, Pi.sub_apply, mul_sub]
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]

/-- Non-lazy local random walk `G_∅ = 2 P_1^∧ - I` on the 1-skeleton `C(1)` (`2 ≤ d`). -/
noncomputable def localWalk : Matrix (C.Face 1) (C.Face 1) ℝ :=
  (2 : ℝ) • C.upDownWalk 1 - 1

theorem localWalk_def : C.localWalk = (2 : ℝ) • C.upDownWalk 1 - 1 := rfl

@[simp, grind =]
theorem localWalk_apply_self (hdim : 2 ≤ C.dim) (u : C.Face 1) : C.localWalk u u = 0 := by
  simp only [localWalk_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    upDownWalk_apply, upOp_apply, downStep_apply]
  have hsum : (∑ U : C.Face 2, (if u.1 ⊆ U.1 then C.weight U.1 / C.weight u.1 else 0) *
      (if u.1 ⊆ U.1 then (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) else 0)) =
      (1 / 2 : ℝ) * ∑ U : C.Face 2, C.upOp 1 u U := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [upOp_apply]
    by_cases h : u.1 ⊆ U.1 <;> simp [h]
    ring
  rw [hsum, C.upOp_row_sum (by omega : 1 < C.dim) u]
  norm_num

theorem localWalk_apply_of_ne (u v : C.Face 1) (hne : u ≠ v) :
    C.localWalk u v =
      if C.IsFace (u.1 ∪ v.1) then C.weight (u.1 ∪ v.1) / C.weight u.1 else 0 := by
  have huv_ne : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
  have hdisj : Disjoint u.1 v.1 := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp v.2.2
    rw [ha, Finset.mem_singleton] at hxu
    rw [hb, Finset.mem_singleton] at hxv
    exact huv_ne (by rw [ha, hb, ← hxu, ← hxv])
  have hcard2 : (u.1 ∪ v.1).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj, u.2.2, v.2.2]
  have hsub_iff : ∀ U : C.Face 2, (u.1 ⊆ U.1 ∧ v.1 ⊆ U.1) ↔ U.1 = u.1 ∪ v.1 := fun U ↦
    ⟨fun ⟨huU, hvU⟩ ↦ (Finset.eq_of_subset_of_card_le (Finset.union_subset huU hvU)
      (by rw [hcard2, U.2.2])).symm,
     fun hEq ↦ ⟨hEq ▸ Finset.subset_union_left, hEq ▸ Finset.subset_union_right⟩⟩
  simp only [localWalk_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_eq_mul, sub_zero, upDownWalk_apply, upOp_apply, downStep_apply]
  split_ifs with hface
  · let U₀ : C.Face 2 := ⟨u.1 ∪ v.1, hface, hcard2⟩
    have hsingle : (∑ U : C.Face 2,
        (if u.1 ⊆ U.1 then C.weight U.1 / C.weight u.1 else 0) *
        (if v.1 ⊆ U.1 then (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) else 0)) =
        (if u.1 ⊆ U₀.1 then C.weight U₀.1 / C.weight u.1 else 0) *
        (if v.1 ⊆ U₀.1 then (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) else 0) :=
      Finset.sum_eq_single U₀ (fun U _ hUne ↦ by
        split_ifs with huU hvU
        · exact absurd (Subtype.ext ((hsub_iff U).mp ⟨huU, hvU⟩)) hUne
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _)
        (fun hmem ↦ absurd (Finset.mem_univ U₀) hmem)
    have hu0 : u.1 ⊆ U₀.1 := Finset.subset_union_left
    have hv0 : v.1 ⊆ U₀.1 := Finset.subset_union_right
    simp only [hsingle, hu0, hv0, ↓reduceIte]
    norm_num
    ring
  · have hzero : (∑ U : C.Face 2,
        (if u.1 ⊆ U.1 then C.weight U.1 / C.weight u.1 else 0) *
        (if v.1 ⊆ U.1 then (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun U _ ↦ by
        split_ifs with huU hvU
        · exact absurd (((hsub_iff U).mp ⟨huU, hvU⟩) ▸ U.2.1) hface
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
    rw [hzero, mul_zero]

theorem upDownWalk_one_eq_lazyChain (hdim : 2 ≤ C.dim) :
    C.upDownWalk 1 = C.localWalk.lazyChain := by
  ext u v
  rw [Matrix.lazyChain_apply]
  split_ifs with huv
  · subst huv
    have hself : C.localWalk u u = 0 := C.localWalk_apply_self hdim u
    have h0 : (2 : ℝ) * C.upDownWalk 1 u u - 1 = 0 := by
      simpa [localWalk_def] using hself
    linarith
  · simp only [localWalk_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
      smul_eq_mul, sub_zero]
    ring

theorem isStochasticMatrix_localWalk (hdim : 2 ≤ C.dim) :
    IsStochasticMatrix C.localWalk := by
  have hup := C.isStochasticMatrix_upDownWalk (by omega : 1 < C.dim)
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simp [C.localWalk_apply_self hdim u]
    · simp only [localWalk_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
        smul_eq_mul, sub_zero]
      exact mul_nonneg (by norm_num) (hup.nonneg u v)
  · simp only [localWalk_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hup.row_sum u, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    norm_num

theorem isReversibleMeasure_localWalk :
    IsReversibleMeasure C.localWalk (C.dist 1) := fun u v ↦ by
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [localWalk_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
      Matrix.one_apply_ne (Ne.symm huv), smul_eq_mul, sub_zero]
    rw [← mul_assoc, mul_comm (C.dist 1 u) 2, mul_assoc, C.isReversibleMeasure_upDownWalk 1 u v]
    ring

theorem secondEigenvalue_upDownWalk_one (hdim : 2 ≤ C.dim) :
    (C.upDownWalk 1).secondEigenvalue = (1 + C.localWalk.secondEigenvalue) / 2 := by
  rw [C.upDownWalk_one_eq_lazyChain hdim]
  have : Nontrivial (C.Face 1) := C.nontrivial_face_of_pos_of_lt le_rfl hdim
  exact Matrix.secondEigenvalue_lazyChain (C.isStochasticMatrix_localWalk hdim)
    C.isReversibleMeasure_localWalk (C.isProbDist_dist 1 (by omega)) (C.dist_pos 1)

private lemma charpoly_isRoot_and_mult_eq_of_mul_comm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β α ℝ) {r : ℝ} (hr : r ≠ 0) :
    ((A * B).charpoly.IsRoot r ↔ (B * A).charpoly.IsRoot r) ∧
      (A * B).charpoly.rootMultiplicity r = (B * A).charpoly.rootMultiplicity r := by
  have hcomm := Matrix.charpoly_mul_comm' A B
  have hAB : (A * B).charpoly ≠ 0 := (Matrix.charpoly_monic (A * B)).ne_zero
  have hBA : (B * A).charpoly ≠ 0 := (Matrix.charpoly_monic (B * A)).ne_zero
  have hX : ∀ n : ℕ, (Polynomial.X ^ n : Polynomial ℝ) ≠ 0 :=
    fun n ↦ pow_ne_zero n Polynomial.X_ne_zero
  have hrmX : ∀ n : ℕ, (Polynomial.X ^ n : Polynomial ℝ).rootMultiplicity r = 0 := fun n ↦
    Polynomial.rootMultiplicity_eq_zero (by simp [hr])
  have hmult : (A * B).charpoly.rootMultiplicity r = (B * A).charpoly.rootMultiplicity r := by
    have h1 : (Polynomial.X ^ Fintype.card β * (A * B).charpoly).rootMultiplicity r =
        (Polynomial.X ^ Fintype.card α * (B * A).charpoly).rootMultiplicity r :=
      congrArg _ hcomm
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (hX _) hAB),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hX _) hBA),
      hrmX, hrmX, zero_add, zero_add] at h1
    exact h1
  refine ⟨?_, hmult⟩
  rw [← Polynomial.rootMultiplicity_pos hAB, ← Polynomial.rootMultiplicity_pos hBA, hmult]

private lemma isRoot_charpoly_of_mem_secondEigSet {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : Matrix γ γ ℝ) (r : ℝ)
    (hr : (r ≠ 1 ∧ M.charpoly.IsRoot r) ∨ (r = 1 ∧ 2 ≤ M.charpoly.rootMultiplicity 1)) :
    M.charpoly.IsRoot r := by
  rcases hr with ⟨_, hrt⟩ | ⟨rfl, hm⟩
  · exact hrt
  · exact (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).mp (by omega)

private lemma sSup_nonneg_eigenvalues_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β α ℝ)
    (hnnAB : ∀ r : ℝ, (A * B).charpoly.IsRoot r → 0 ≤ r)
    (hnnBA : ∀ r : ℝ, (B * A).charpoly.IsRoot r → 0 ≤ r) :
    (A * B).secondEigenvalue = (B * A).secondEigenvalue := by
  let S₁ : Set ℝ := {r : ℝ | (r ≠ 1 ∧ (A * B).charpoly.IsRoot r) ∨
    (r = 1 ∧ 2 ≤ (A * B).charpoly.rootMultiplicity 1)}
  let S₂ : Set ℝ := {r : ℝ | (r ≠ 1 ∧ (B * A).charpoly.IsRoot r) ∨
    (r = 1 ∧ 2 ≤ (B * A).charpoly.rootMultiplicity 1)}
  have hbdd₁ : BddAbove S₁ := by
    have hsub : S₁ ⊆ ((A * B).charpoly.roots.toFinset : Set ℝ) := fun r hr ↦
      Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic (A * B)).ne_zero).mpr
          (isRoot_charpoly_of_mem_secondEigSet (A * B) r hr))
    exact (Finset.bddAbove _).mono hsub
  have hbdd₂ : BddAbove S₂ := by
    have hsub : S₂ ⊆ ((B * A).charpoly.roots.toFinset : Set ℝ) := fun r hr ↦
      Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic (B * A)).ne_zero).mpr
          (isRoot_charpoly_of_mem_secondEigSet (B * A) r hr))
    exact (Finset.bddAbove _).mono hsub
  have hsSup_nn : ∀ (S : Set ℝ), BddAbove S → (∀ r ∈ S, 0 ≤ r) → 0 ≤ sSup S := fun S hbdd hnn ↦ by
    by_cases hne : S.Nonempty
    · obtain ⟨y, hy⟩ := hne
      exact (hnn y hy).trans (le_csSup hbdd hy)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have h12 : sSup S₁ ≤ sSup S₂ := by
    refine Real.sSup_le (fun r hr ↦ ?_) (hsSup_nn S₂ hbdd₂ fun r hr ↦
      hnnBA r (isRoot_charpoly_of_mem_secondEigSet (B * A) r hr))
    rcases eq_or_ne r 0 with rfl | hr0
    · exact hsSup_nn S₂ hbdd₂ fun y hy ↦ hnnBA y (isRoot_charpoly_of_mem_secondEigSet (B * A) y hy)
    · obtain ⟨hiff, hmult⟩ := charpoly_isRoot_and_mult_eq_of_mul_comm A B hr0
      refine le_csSup hbdd₂ ?_
      rcases hr with ⟨h1, hrt⟩ | ⟨rfl, hm⟩
      · exact Or.inl ⟨h1, hiff.mp hrt⟩
      · exact Or.inr ⟨rfl, hmult ▸ hm⟩
  have h21 : sSup S₂ ≤ sSup S₁ := by
    refine Real.sSup_le (fun r hr ↦ ?_) (hsSup_nn S₁ hbdd₁ fun r hr ↦
      hnnAB r (isRoot_charpoly_of_mem_secondEigSet (A * B) r hr))
    rcases eq_or_ne r 0 with rfl | hr0
    · exact hsSup_nn S₁ hbdd₁ fun y hy ↦ hnnAB y (isRoot_charpoly_of_mem_secondEigSet (A * B) y hy)
    · obtain ⟨hiff, hmult⟩ := charpoly_isRoot_and_mult_eq_of_mul_comm A B hr0
      refine le_csSup hbdd₁ ?_
      rcases hr with ⟨h1, hrt⟩ | ⟨rfl, hm⟩
      · exact Or.inl ⟨h1, hiff.mpr hrt⟩
      · exact Or.inr ⟨rfl, hmult.symm ▸ hm⟩
  exact le_antisymm h12 h21

/-- Cospectrality of `P_k^∨ = P_k^↓ P_{k-1}^↑` and `P_{k-1}^∧ = P_{k-1}^↑ P_k^↓` (`1 ≤ k`). -/
theorem secondEigenvalue_downUpWalk_eq_upDownWalk {k : ℕ} (hk : 1 ≤ k) :
    (C.downUpWalk k).secondEigenvalue = (C.upDownWalk (k - 1)).secondEigenvalue := by
  cases k with
  | zero => omega
  | succ m =>
    change (C.downUpWalk (m + 1)).secondEigenvalue = (C.upDownWalk m).secondEigenvalue
    rw [C.downUpWalk_succ m, C.upDownWalk_def m]
    refine sSup_nonneg_eigenvalues_eq (C.downStep m) (C.upOp m) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · refine Matrix.nonneg_of_mem_spectrum_of_l2Inner_nonneg (C.dist_pos (m + 1)) (fun f ↦ ?_)
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr)
      have hinner : l2Inner (C.dist (m + 1)) f ((C.downStep m * C.upOp m) *ᵥ f) =
          l2Inner (C.dist m) (C.upOp m *ᵥ f) (C.upOp m *ᵥ f) := by
        rw [← Matrix.mulVec_mulVec, l2Inner_comm (C.dist (m + 1)),
          ← C.l2Inner_upOp_eq_l2Inner_downStep, l2Inner_comm (C.dist m)]
      rw [hinner]
      exact l2Inner_self_nonneg (C.dist_nonneg m) _
    · refine Matrix.nonneg_of_mem_spectrum_of_l2Inner_nonneg (C.dist_pos m) (fun g ↦ ?_)
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr)
      have hinner : l2Inner (C.dist m) g ((C.upOp m * C.downStep m) *ᵥ g) =
          l2Inner (C.dist (m + 1)) (C.downStep m *ᵥ g) (C.downStep m *ᵥ g) := by
        rw [← Matrix.mulVec_mulVec, C.l2Inner_upOp_eq_l2Inner_downStep]
      rw [hinner]
      exact l2Inner_self_nonneg (C.dist_nonneg (m + 1)) _

theorem secondEigenvalue_downUpWalk_two (hdim : 2 ≤ C.dim) :
    (C.downUpWalk 2).secondEigenvalue = (1 + C.localWalk.secondEigenvalue) / 2 := by
  rw [C.secondEigenvalue_downUpWalk_eq_upDownWalk (by omega)]
  exact C.secondEigenvalue_upDownWalk_one hdim

end RandomWalks

end WeightedSimplicialComplex

end Papers.arxiv_2012_14317
