module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09399.Defs
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-!
# Projective Codes, Column Multisets, and Cyclic Evaluation Generator Matrices

Projective coding theory foundations for `arXiv:2012.09399v1` (`main.tex` L159–175,
`sec-prelim`/`sec-hyperovals`/`sec-arcs`/`sec-ovoids`) under standard Lean axioms:
`pointSetMultiset`/`pointSetCode` API, Lemma `\label{main}` (`lemma_main_multiset`,
`isArc_of_isPointSetCode`), dual distance
(`isProjective_iff_three_le_hammingMinDist_euclideanDual`), and cyclic/parity evaluation bridges
(`basisEvalMatrix`, `polarEvalMatrix`, `extPolarEvalMatrix`). Errata: none.
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Point-Set Multisets and Point-Set Codes API -/

section PointSetAPI

variable {F ι κ : Type*} [Field F]

private lemma finset_card_filter_eq_ncard {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : (Finset.univ.filter p).card = {x : α | p x}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma mk_submodule_le_iff {k : ℕ} {v : Fin k → F} (hv : v ≠ 0)
    (S : Submodule F (Fin k → F)) : (Projectivization.mk F v hv).submodule ≤ S ↔ v ∈ S := by
  rw [← TauCeti.rep_mem_iff_submodule_le]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  exact ⟨fun h ↦ by rw [← hu] at h; simpa [Units.smul_def] using S.smul_mem (u⁻¹ : F) h,
    fun h ↦ hu ▸ S.smul_mem (u : F) h⟩

private lemma vecMul_ne_zero_of_linearIndependent {k : ℕ} {G : Matrix (Fin k) ι F}
    (hli : LinearIndependent F G.row) {a : Fin k → F} (ha : a ≠ 0) : a ᵥ* G ≠ 0 := fun h0 ↦
  ha (funext fun r ↦ Fintype.linearIndependent_iff.mp hli a (Matrix.vecMul_eq_sum a G ▸ h0) r)

private lemma ncard_eq_card_of_bijOn_univ [Fintype ι] {α : Type*} {f : ι → α} {P : Set α}
    (hbij : Set.BijOn f Set.univ P) : P.ncard = Fintype.card ι := by
  rw [Set.ncard_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Set.BijOn.equiv f hbij).symm.trans (Equiv.Set.univ ι))

private lemma addSubgroup_ne_bot_of_genMatrix {k : ℕ} (hk : 0 < k) {C : LinearCode F ι}
    {G : Matrix (Fin k) ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
  have hdim := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hC : C = ⊥ := Submodule.toAddSubgroup_injective hbot
  rw [hC, finrank_bot, Fintype.card_fin] at hdim; omega

private lemma pointSetMultiset_coord_mem {k : ℕ} {P : Set (ℙ F (Fin k → F))}
    (x : (pointSetMultiset P).Coord) : x.1 ∈ P :=
  by_contra fun hQ ↦ Fin.elim0 ((pointSetMultiset_of_notMem hQ) ▸ x.2)

private lemma pointSetMultiset_pos_of_mem {k : ℕ} {P : Set (ℙ F (Fin k → F))}
    {Q : ℙ F (Fin k → F)} (hQ : Q ∈ P) : 0 < pointSetMultiset P Q := by
  rw [pointSetMultiset_of_mem hQ]; exact Nat.zero_lt_one

private lemma multisetOfCols_apply_eq [Fintype ι] {k : ℕ} [DecidableEq (ℙ F (Fin k → F))]
    {G : Matrix (Fin k) ι F} (hcol : ∀ j : ι, G.col j ≠ 0) (P : ℙ F (Fin k → F)) :
    multisetOfCols G P =
      (Finset.univ.filter fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j) = P).card := by
  rw [multisetOfCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hcol j, h⟩⟩

private lemma multisetOfCols_card_eq_card [Fintype ι] {k : ℕ}
    [Fintype (ℙ F (Fin k → F))] {G : Matrix (Fin k) ι F} (hcol : ∀ j : ι, G.col j ≠ 0) :
    (multisetOfCols G).card = Fintype.card ι := by
  classical
  simp_rw [PointMultiset.card_eq_sum, multisetOfCols_apply_eq hcol,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]; simp

private lemma multisetOfCols_evalSubspace_eq [Fintype ι] {k : ℕ}
    [Fintype (ℙ F (Fin k → F))] {G : Matrix (Fin k) ι F}
    (hcol : ∀ j : ι, G.col j ≠ 0) (S : Submodule F (Fin k → F)) :
    (multisetOfCols G).evalSubspace S = {j : ι | G.col j ∈ S}.ncard := by
  classical
  rw [PointMultiset.evalSubspace_def, ← finset_card_filter_eq_ncard,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [multisetOfCols_apply_eq hcol, Finset.card_eq_sum_ones, Finset.sum_filter,
    show ∀ P : ℙ F (Fin k → F), (if P.submodule ≤ S then ∑ j : ι,
        (if Projectivization.mk F (G.col j) (hcol j) = P then 1 else 0) else 0) =
      ∑ j : ι, if Projectivization.mk F (G.col j) (hcol j) = P then
        (if P.submodule ≤ S then 1 else 0) else 0 from fun P ↦ by split_ifs <;> simp]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma hammingNorm_vecMul_add_multisetOfCols [Fintype ι] [DecidableEq F] {k : ℕ}
    [Fintype (ℙ F (Fin k → F))] {G : Matrix (Fin k) ι F}
    (hcol : ∀ j : ι, G.col j ≠ 0) (a : Fin k → F) :
    hammingNorm (a ᵥ* G) + (multisetOfCols G).evalSubspace (orthHyperplane a) =
      Fintype.card ι := by
  rw [multisetOfCols_evalSubspace_eq hcol, hammingNorm_eq_ncard_support]
  have hsupp : Function.support (a ᵥ* G) = {j : ι | G.col j ∈ orthHyperplane a}ᶜ := by
    ext j; simp [mem_orthHyperplane, vecMul_eq_sum, dotProduct]
  rw [hsupp, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

/-- The cardinality of `pointSetMultiset P` equals `P.ncard`. -/
theorem card_pointSetMultiset {k : ℕ} {_ : Fintype (ℙ F (Fin k → F))}
    (P : Set (ℙ F (Fin k → F))) : (pointSetMultiset P).card = P.ncard := by
  classical
  rw [PointMultiset.card_eq_sum, ← finset_card_filter_eq_ncard,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ pointSetMultiset_apply P x

/-- Evaluating `pointSetMultiset P` on a subspace `S` counts the points of `P` lying in `S`. -/
@[simp]
theorem evalSubspace_pointSetMultiset {k : ℕ} {_ : Fintype (ℙ F (Fin k → F))}
    (P : Set (ℙ F (Fin k → F))) (S : Submodule F (Fin k → F)) :
    (pointSetMultiset P).evalSubspace S =
      {Q : ℙ F (Fin k → F) | Q ∈ P ∧ Q.submodule ≤ S}.ncard := by
  classical
  rw [PointMultiset.evalSubspace_def, ← finset_card_filter_eq_ncard,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun Q _ ↦ by
    by_cases hS : Q.submodule ≤ S <;> by_cases hP : Q ∈ P <;> simp [hS, hP]

/-- `IsPointSetCode` is invariant under monomial equivalence of linear codes. -/
theorem isPointSetCode_of_isMonomialEquivalent {k : ℕ} {C : LinearCode F ι}
    {D : LinearCode F κ} {P : Set (ℙ F (Fin k → F))}
    (hCD : IsMonomialEquivalent C D) (hD : IsPointSetCode D P) : IsPointSetCode C P := by
  obtain ⟨u, e, hmap⟩ := isMonomialEquivalent_iff.mp hCD.symm
  obtain ⟨G, hG, hli, hcol, hbij⟩ := isPointSetCode_iff.mp hD
  let G' : Matrix (Fin k) ι F := Matrix.of fun r i ↦ (u (e.symm i) : F) * G r (e.symm i)
  have hrow : G'.row = (monomialEquiv u e : (κ → F) →ₗ[F] (ι → F)) ∘ G.row :=
    funext fun _ ↦ funext fun _ ↦ by simp [G', monomialEquiv_apply]
  have hcol' : ∀ i : ι, G'.col i ≠ 0 := fun i hi ↦
    (hcol (e.symm i)) (funext fun r ↦
      (mul_eq_zero.mp (congrFun hi r)).resolve_left (u (e.symm i)).ne_zero)
  have hmk (i : ι) : Projectivization.mk F (G'.col i) (hcol' i) =
      Projectivization.mk F (G.col (e.symm i)) (hcol (e.symm i)) := by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨u (e.symm i), funext fun _ ↦ by simp [G']⟩
  refine isPointSetCode_iff.mpr ⟨G', ?_, hrow ▸ hli.map' _ (LinearEquiv.ker _), hcol',
    (hbij.comp ⟨fun _ _ ↦ trivial, fun _ _ _ _ h ↦ e.symm.injective h,
      fun j _ ↦ ⟨e j, trivial, e.symm_apply_apply j⟩⟩).congr fun i _ ↦ (hmk i).symm⟩
  rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows, hrow, Set.range_comp,
    ← Submodule.map_span, ← Matrix.generatedBy_eq_span_rows,
    (LinearCode.isGeneratorMatrix_def D G).mp hG, hmap]

/-- Every linear code obtained from `P` is monomially equivalent to `pointSetCode P`. -/
theorem isMonomialEquivalent_pointSetCode_of_isPointSetCode {k : ℕ} [Finite F]
    {C : LinearCode F ι} {P : Set (ℙ F (Fin k → F))}
    (hC : IsPointSetCode C P) : IsMonomialEquivalent C (pointSetCode P) := by
  obtain ⟨G, hG, _, hcol, hbij⟩ := isPointSetCode_iff.mp hC
  let φ : ι → ℙ F (Fin k → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol j)
  let e : ι ≃ (pointSetMultiset P).Coord :=
    { toFun := fun j ↦ ⟨φ j, ⟨0, pointSetMultiset_pos_of_mem (hbij.mapsTo (Set.mem_univ j))⟩⟩
      invFun := fun x ↦ ((hbij.equiv φ).symm ⟨x.1, pointSetMultiset_coord_mem x⟩).1
      left_inv := fun j ↦ congrArg Subtype.val ((hbij.equiv φ).left_inv ⟨j, Set.mem_univ j⟩)
      right_inv := fun ⟨Q, idx⟩ ↦ by
        have hval : φ ((hbij.equiv φ).symm ⟨Q, pointSetMultiset_coord_mem ⟨Q, idx⟩⟩).1 = Q :=
          congrArg Subtype.val ((hbij.equiv φ).right_inv _)
        refine Sigma.ext hval ((Fin.heq_ext_iff (by dsimp only; rw [hval])).mpr ?_)
        have : idx.1 < 1 := (pointSetMultiset_of_mem (pointSetMultiset_coord_mem ⟨Q, idx⟩)) ▸ idx.2
        dsimp only; omega }
  choose u hu using fun j : ι ↦ Projectivization.exists_smul_eq_mk_rep F (G.col j) (hcol j)
  refine (isMonomialEquivalent_iff.mpr ⟨u, e, ?_⟩).trans
    (D := (pointSetMultiset P).toLinearCode) ?_
  · rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG]; ext w
    rw [Submodule.mem_map_equiv, Matrix.mem_generatedBy_iff, PointMultiset.mem_toLinearCode]
    refine exists_congr fun a ↦ ?_
    have hmap_eval : monomialEquiv u e (a ᵥ* G) = (pointSetMultiset P).evalLinearMap a := by
      ext x
      have hx1 : φ (e.symm x) = x.1 := by change (e (e.symm x)).1 = x.1; rw [e.apply_symm_apply]
      rw [monomialEquiv_apply, PointMultiset.evalLinearMap_apply, ← hx1, ← hu (e.symm x),
        dotProduct, vecMul_eq_sum, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [Units.smul_def]; ring
    rw [← hmap_eval]; exact (monomialEquiv u e).eq_symm_apply
  · rw [pointSetCode_def]; exact (isPermutationEquivalent_reindex _ _).symm.isMonomialEquivalent

/-- If `P` is not contained in any hyperplane (i.e. `pointSetMultiset P` is spanning), then
`pointSetCode P` is obtained from `P`. -/
theorem isPointSetCode_pointSetCode {k : ℕ} [Finite F]
    {P : Set (ℙ F (Fin k → F))}
    (hP : ∀ H : Submodule F (Fin k → F), Module.finrank F H + 1 = k →
      {Q : ℙ F (Fin k → F) | Q ∈ P ∧ Q.submodule ≤ H}.ncard < P.ncard) :
    IsPointSetCode (pointSetCode P) P := by
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofFinite _
  have hP_span : (pointSetMultiset P).IsSpanning := PointMultiset.isSpanning_iff.mpr fun H hH ↦ by
    rw [Module.finrank_fin_fun] at hH
    rw [evalSubspace_pointSetMultiset, card_pointSetMultiset]
    exact hP H hH
  let M := pointSetMultiset P
  let G : Matrix (Fin k) M.Coord F := Matrix.of fun r x ↦ x.1.rep r
  have hvec (a : Fin k → F) : a ᵥ* G = M.evalLinearMap a := by
    ext x; simp [G, vecMul_eq_sum, dotProduct, PointMultiset.evalLinearMap_apply]
  have hG : M.toLinearCode.IsGeneratorMatrix G := by
    rw [LinearCode.isGeneratorMatrix_def]; ext w
    rw [Matrix.mem_generatedBy_iff, PointMultiset.mem_toLinearCode]
    exact exists_congr fun a ↦ by rw [hvec a]
  have hli : LinearIndependent F G.row := Fintype.linearIndependent_iff.mpr fun a ha ↦ by
    have ha0 : M.evalLinearMap a = 0 := by
      rw [← hvec a]; ext x; simpa [vecMul_eq_sum] using congrFun ha x
    exact congrFun (M.isSpanning_iff_injective_evalLinearMap.mp hP_span
      (ha0.trans (map_zero _).symm))
  have hcol (x : M.Coord) : G.col x ≠ 0 := fun hx ↦ x.1.rep_ne_zero (funext fun r ↦ congrFun hx r)
  have hmk (x : M.Coord) : Projectivization.mk F (G.col x) (hcol x) = x.1 := by
    have : G.col x = x.1.rep := funext fun _ ↦ rfl; simp [this]
  have hbij : Set.BijOn (fun x : M.Coord ↦ Projectivization.mk F (G.col x) (hcol x))
      Set.univ P :=
    ⟨fun x _ ↦ by dsimp only; rw [hmk x]; exact pointSetMultiset_coord_mem x,
      fun ⟨Q₁, idx₁⟩ _ ⟨Q₂, idx₂⟩ _ hxy ↦ by
        dsimp only at hxy; rw [hmk, hmk] at hxy; subst hxy
        have hc := pointSetMultiset_of_mem (pointSetMultiset_coord_mem ⟨Q₁, idx₁⟩)
        have h1 : idx₁.1 < 1 := hc ▸ idx₁.2; have h2 : idx₂.1 < 1 := hc ▸ idx₂.2
        congr 1; ext; omega,
      fun Q hQ ↦ ⟨⟨Q, ⟨0, pointSetMultiset_pos_of_mem hQ⟩⟩, Set.mem_univ _, hmk _⟩⟩
  exact isPointSetCode_of_isMonomialEquivalent
    (by rw [pointSetCode_def]; exact (isPermutationEquivalent_reindex _ _).isMonomialEquivalent)
    (isPointSetCode_iff.mpr ⟨G, hG, hli, hcol, hbij⟩)

/-- Hamming weight of `a ᵥ* G` when the columns of `G` projectively biject onto `P`. -/
theorem hammingNorm_vecMul_of_bijOn [Fintype ι] [DecidableEq F] {k : ℕ}
    {G : Matrix (Fin k) ι F} (hcol : ∀ j : ι, G.col j ≠ 0) {P : Set (ℙ F (Fin k → F))}
    (hbij : Set.BijOn (fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) Set.univ P)
    (a : Fin k → F) : hammingNorm (a ᵥ* G) =
      P.ncard - {Q : ℙ F (Fin k → F) | Q ∈ P ∧ Q.submodule ≤ orthHyperplane a}.ncard := by
  let φ : ι → ℙ F (Fin k → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol j)
  have hP_card := ncard_eq_card_of_bijOn_univ hbij
  have hsub_bij : Set.BijOn φ {j : ι | a ⬝ᵥ G.col j = 0}
      {Q : ℙ F (Fin k → F) | Q ∈ P ∧ Q.submodule ≤ orthHyperplane a} :=
    ⟨fun j hj ↦ ⟨hbij.mapsTo (Set.mem_univ j), (mk_submodule_le_iff (hcol j) _).mpr hj⟩,
      fun j₁ _ j₂ _ h ↦ hbij.injOn (Set.mem_univ j₁) (Set.mem_univ j₂) h, fun Q ⟨hQP, hQS⟩ ↦ by
        obtain ⟨j, -, rfl⟩ := hbij.surjOn hQP
        exact ⟨j, (mk_submodule_le_iff (hcol j) _).mp hQS, rfl⟩⟩
  have hsub_card : {Q : ℙ F (Fin k → F) | Q ∈ P ∧ Q.submodule ≤ orthHyperplane a}.ncard =
      {j : ι | a ⬝ᵥ G.col j = 0}.ncard := by
    rw [Set.ncard_def, Set.ncard_def]; exact (Nat.card_congr (Set.BijOn.equiv φ hsub_bij)).symm
  have hcompl := Set.ncard_add_ncard_compl {j : ι | a ⬝ᵥ G.col j = 0}
  rw [Nat.card_eq_fintype_card, show {j : ι | a ⬝ᵥ G.col j = 0}ᶜ = Function.support (a ᵥ* G)
    from by ext j; simp [vecMul_eq_sum, dotProduct], ← hammingNorm_eq_ncard_support] at hcompl
  omega

/-- Nonzero codeword weights of `C` with `IsPointSetCode C P` correspond to hyperplane
complements `P.ncard - {Q ∈ P | Q.submodule ≤ H}.ncard`. -/
theorem forall_hammingNorm_of_isPointSetCode [Fintype ι] [DecidableEq F] {k : ℕ}
    {C : LinearCode F ι} {P : Set (ℙ F (Fin k → F))} (hC : IsPointSetCode C P) (w : ℕ) :
    (∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w) ↔
      ∃ H : Submodule F (Fin k → F), Module.finrank F H + 1 = k ∧
        P.ncard - {Q : ℙ F (Fin k → F) | Q ∈ P ∧ Q.submodule ≤ H}.ncard = w := by
  obtain ⟨G, hG, hli, hcol, hbij⟩ := isPointSetCode_iff.mp hC
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  constructor
  · rintro ⟨c, hcC, hc0, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hgen.symm ▸ hcC)
    exact ⟨orthHyperplane a, finrank_orthHyperplane_add_one fun h ↦ hc0 (h ▸ Matrix.zero_vecMul _),
      (hammingNorm_vecMul_of_bijOn hcol hbij a).symm⟩
  · rintro ⟨H, hH, rfl⟩; obtain ⟨a, ha0, rfl⟩ := exists_orthHyperplane_eq hH
    exact ⟨a ᵥ* G, hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
      vecMul_ne_zero_of_linearIndependent hli ha0, hammingNorm_vecMul_of_bijOn hcol hbij a⟩

/-- A point-set code from a `{n; t}`-arc `S` in `PG(2, q)` has parameters `[n, 3, n - t]`. -/
theorem hammingMinDist_pointSetCode_of_isArc [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {S : Set (ℙ F (Fin 3 → F))} {n t : ℕ}
    (hC : IsPointSetCode C S) (hArc : IsArc F n t S) :
    Fintype.card ι = n ∧ Module.finrank F C = 3 ∧
      (C : Set (ι → F)).hammingMinDist = n - t := by
  obtain ⟨G, hG, hli, _, hbij⟩ := isPointSetCode_iff.mp hC
  obtain ⟨hS_card, hS_le, L₀, _, hL₀_eq⟩ := isArc_iff.mp hArc
  have hdim : Module.finrank F C = 3 :=
    (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm.trans
      (Fintype.card_fin 3)
  obtain ⟨c₀, hc₀C, hc₀0, hc₀_wt⟩ :=
    (forall_hammingNorm_of_isPointSetCode hC (n - t)).mpr ⟨L₀, by omega, by rw [hS_card, hL₀_eq]⟩
  refine ⟨hS_card ▸ (ncard_eq_card_of_bijOn_univ hbij).symm, hdim, le_antisymm
    (hc₀_wt ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hc₀C hc₀0)
    ((Set.le_hammingMinDist_iff_hammingNorm (addSubgroup_ne_bot_of_genMatrix (by omega) hG hli)).mpr
      fun x hx hx0 ↦ by
        obtain ⟨H, _, hx_wt⟩ :=
          (forall_hammingNorm_of_isPointSetCode hC (hammingNorm x)).mp ⟨x, hx, hx0, rfl⟩
        have := hS_le H (by omega); rw [← hx_wt, hS_card]; omega)⟩

end PointSetAPI

/-! ### 2. Lemma `\label{main}` and Arc Specialization -/

section LemmaMain

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- **Lemma `\label{main}` (`main.tex` L164–169)**: for an `[n, 3, n - t]` code `C` (`t < n`)
with full-row-rank generator matrix `G` having nonzero columns, `multisetOfCols G` has size `n`
and line maximum intersection `t`. -/
theorem lemma_main_multiset [Finite F] {C : LinearCode F ι}
    {G : Matrix (Fin 3) ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hcol : ∀ j : ι, G.col j ≠ 0) {t : ℕ} (ht : t < Fintype.card ι)
    (hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - t) :
    let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
    (multisetOfCols G).card = Fintype.card ι ∧
      (∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
        (multisetOfCols G).evalSubspace L ≤ t) ∧
      (∃ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 ∧
        (multisetOfCols G).evalSubspace L = t) := by
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  have hC' := addSubgroup_ne_bot_of_genMatrix (by omega : 0 < 3) hG hli
  refine ⟨multisetOfCols_card_eq_card hcol, fun L hL ↦ ?_, ?_⟩
  · obtain ⟨a, ha0, rfl⟩ := exists_orthHyperplane_eq (k := 3) (H := L) (by omega)
    have hmin := (Set.le_hammingMinDist_iff_hammingNorm hC').mp hd.ge _
      (hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) (vecMul_ne_zero_of_linearIndependent hli ha0)
    have := hammingNorm_vecMul_add_multisetOfCols hcol a; omega
  · obtain ⟨c, hcC, hc0, hc_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hgen.symm ▸ hcC)
    have ha0 : a ≠ 0 := fun h ↦ hc0 (h ▸ Matrix.zero_vecMul _)
    have hwt := hammingNorm_vecMul_add_multisetOfCols hcol a
    change hammingNorm (a ᵥ* G) = (C : Set (ι → F)).hammingMinDist at hc_wt
    rw [hc_wt, hd] at hwt
    exact ⟨orthHyperplane a, by have := finrank_orthHyperplane_add_one ha0; omega, by omega⟩

/-- An `[n, 3, n - t]` code obtained from `S ⊆ PG(2, q)` (`t < n`) makes `S` an `{n; t}`-arc. -/
theorem isArc_of_isPointSetCode {C : LinearCode F ι} {S : Set (ℙ F (Fin 3 → F))} {t : ℕ}
    (hC : IsPointSetCode C S) (ht : t < Fintype.card ι)
    (hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - t) :
    IsArc F (Fintype.card ι) t S := by
  obtain ⟨G, hG, hli, _, hbij⟩ := isPointSetCode_iff.mp hC
  have hS_card : S.ncard = Fintype.card ι := ncard_eq_card_of_bijOn_univ hbij
  have hle (H : Submodule F (Fin 3 → F)) :
      {Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ H}.ncard ≤ Fintype.card ι :=
    hS_card ▸ Set.ncard_le_ncard (fun _ h ↦ h.1) (hbij.image_eq ▸ Set.finite_univ.image _)
  have hC' := addSubgroup_ne_bot_of_genMatrix (by omega : 0 < 3) hG hli
  refine isArc_iff.mpr ⟨hS_card, fun L hL ↦ ?_, ?_⟩
  · obtain ⟨c, hcC, hc0, hc_wt⟩ :=
      (forall_hammingNorm_of_isPointSetCode hC _).mpr ⟨L, by omega, rfl⟩
    have hmin := (Set.le_hammingMinDist_iff_hammingNorm hC').mp hd.ge c hcC hc0
    have := hle L; rw [hc_wt, hS_card] at hmin; omega
  · obtain ⟨c, hcC, hc0, hc_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'
    obtain ⟨H, _, hH_wt⟩ :=
      (forall_hammingNorm_of_isPointSetCode hC (hammingNorm c)).mp ⟨c, hcC, hc0, rfl⟩
    change hammingNorm c = (C : Set (ι → F)).hammingMinDist at hc_wt
    have := hle H; rw [hS_card, hc_wt, hd] at hH_wt; exact ⟨H, by omega, by omega⟩

end LemmaMain

/-! ### 3. Projective Codes and Dual Minimum Distance -/

section ProjectiveDual

variable {F ι ρ : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- A proper code `C ≠ ⊤` with generator matrix `G` is projective iff `(C.euclideanDual).d ≥ 3`.
-/
theorem isProjective_iff_three_le_hammingMinDist_euclideanDual [Fintype ρ]
    {C : LinearCode F ι} (hC : C ≠ ⊤) {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) :
    (∃ hcol : ∀ j : ι, G.col j ≠ 0,
      Function.Injective fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) ↔
      3 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  have hdual_ne : C.euclideanDual ≠ ⊥ := fun hbot ↦ hC <| by
    have h1 := congrArg Submodule.euclideanDual hbot
    rwa [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] at h1
  exact (LinearCode.three_le_hammingMinDist_iff_projectivization_injective hdual_ne
    (LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG)).symm

end ProjectiveDual

/-! ### 4. Shared Cyclic Check-Polynomial and Parity-Extension Matrix Bridge -/

section EvalMatrices

section DefsAndAPI

variable {F E K : Type*} [Field F] [Field E] [Algebra F E] [Field K] [Algebra F K]

/-- Matrix whose rows are the coordinates of `z ^ i` (`0 ≤ i < n`) in `b : Basis (Fin d) F E`. -/
noncomputable def basisEvalMatrix {d : ℕ} (n : ℕ) (b : Module.Basis (Fin d) F E)
    (z : E) : Matrix (Fin d) (Fin n) F :=
  Matrix.of fun r (i : Fin n) ↦ b.repr (z ^ (i : ℕ)) r

theorem basisEvalMatrix_def {d : ℕ} (n : ℕ) (b : Module.Basis (Fin d) F E) (z : E) :
    basisEvalMatrix n b z = Matrix.of fun r (i : Fin n) ↦ b.repr (z ^ (i : ℕ)) r := (rfl)

@[simp, grind =]
theorem basisEvalMatrix_apply {d : ℕ} (n : ℕ) (b : Module.Basis (Fin d) F E) (z : E)
    (r : Fin d) (i : Fin n) : basisEvalMatrix n b z r i = b.repr (z ^ (i : ℕ)) r := (rfl)

section PolarMatrices

variable {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
  (hKF : Module.finrank F K = 2) (n : ℕ) (z : K)

/-- `3 × n` polar-coordinate evaluation matrix with columns `![x_i, y_i, 1]` for `z ^ i`. -/
noncomputable def polarEvalMatrix : Matrix (Fin 3) (Fin n) F :=
  Matrix.of fun r (i : Fin n) ↦
    ![(polarBasis hξ hKF).repr (z ^ (i : ℕ)) 0,
      (polarBasis hξ hKF).repr (z ^ (i : ℕ)) 1, 1] r

theorem polarEvalMatrix_def : polarEvalMatrix hξ hKF n z = Matrix.of fun r (i : Fin n) ↦
    ![(polarBasis hξ hKF).repr (z ^ (i : ℕ)) 0,
      (polarBasis hξ hKF).repr (z ^ (i : ℕ)) 1, 1] r := (rfl)

@[simp, grind =]
theorem polarEvalMatrix_apply (r : Fin 3) (i : Fin n) : polarEvalMatrix hξ hKF n z r i =
    ![(polarBasis hξ hKF).repr (z ^ (i : ℕ)) 0,
      (polarBasis hξ hKF).repr (z ^ (i : ℕ)) 1, 1] r := (rfl)

/-- Column `i` of `polarEvalMatrix hξ hKF n z` is `![x_i, y_i, 1]`. -/
theorem polarEvalMatrix_col (i : Fin n) : (polarEvalMatrix hξ hKF n z).col i =
    ![(polarBasis hξ hKF).repr (z ^ (i : ℕ)) 0,
      (polarBasis hξ hKF).repr (z ^ (i : ℕ)) 1, 1] := by ext r; simp

/-- Parity-extended `3 × Option (Fin n)` polar-coordinate evaluation matrix (`![0, 0, 1]` at
`none`, `(polarEvalMatrix hξ hKF n z).col i` at `some i`). -/
noncomputable def extPolarEvalMatrix : Matrix (Fin 3) (Option (Fin n)) F :=
  Matrix.of fun r j ↦ j.elim (![(0 : F), 0, 1] r) (fun i ↦ polarEvalMatrix hξ hKF n z r i)

theorem extPolarEvalMatrix_def : extPolarEvalMatrix hξ hKF n z = Matrix.of fun r j ↦
    j.elim (![(0 : F), 0, 1] r) (fun i ↦ polarEvalMatrix hξ hKF n z r i) := (rfl)

@[simp, grind =]
theorem extPolarEvalMatrix_apply_none (r : Fin 3) :
    extPolarEvalMatrix hξ hKF n z r none = ![(0 : F), 0, 1] r := (rfl)

@[simp, grind =]
theorem extPolarEvalMatrix_apply_some (r : Fin 3) (i : Fin n) :
    extPolarEvalMatrix hξ hKF n z r (some i) = polarEvalMatrix hξ hKF n z r i := (rfl)

/-- Parity column `none` of `extPolarEvalMatrix` is `![0, 0, 1]`. -/
theorem extPolarEvalMatrix_col_none :
    (extPolarEvalMatrix hξ hKF n z).col none = ![0, 0, 1] := by ext r; simp

/-- Coordinate column `some i` of `extPolarEvalMatrix` equals `(polarEvalMatrix ...).col i`. -/
theorem extPolarEvalMatrix_col_some (i : Fin n) :
    (extPolarEvalMatrix hξ hKF n z).col (some i) = (polarEvalMatrix hξ hKF n z).col i := by
  ext r; simp

/-- Every column of `polarEvalMatrix` is nonzero. -/
theorem polarEvalMatrix_col_ne_zero (i : Fin n) :
    (polarEvalMatrix hξ hKF n z).col i ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)

/-- Every column of `extPolarEvalMatrix` is nonzero. -/
theorem extPolarEvalMatrix_col_ne_zero (j : Option (Fin n)) :
    (extPolarEvalMatrix hξ hKF n z).col j ≠ 0 :=
  fun h ↦ by cases j <;> exact one_ne_zero (congrFun h 2)

/-- Projective image of column `i` of `polarEvalMatrix` is `affineToProj3 hξ hKF (z ^ i)`. -/
theorem mk_polarEvalMatrix_col (i : Fin n) :
    Projectivization.mk F ((polarEvalMatrix hξ hKF n z).col i)
      (polarEvalMatrix_col_ne_zero hξ hKF n z i) = affineToProj3 hξ hKF (z ^ (i : ℕ)) := by
  rw [affineToProj3_eq_mk]; congr 1

/-- Projective image of column `some i` of `extPolarEvalMatrix`. -/
theorem mk_extPolarEvalMatrix_col_some (i : Fin n) :
    Projectivization.mk F ((extPolarEvalMatrix hξ hKF n z).col (some i))
      (extPolarEvalMatrix_col_ne_zero hξ hKF n z (some i)) =
        affineToProj3 hξ hKF (z ^ (i : ℕ)) := by rw [affineToProj3_eq_mk]; congr 1

/-- Projective image of parity column `none` of `extPolarEvalMatrix` is `affineToProj3 _ _ 0`. -/
theorem mk_extPolarEvalMatrix_col_none :
    Projectivization.mk F ((extPolarEvalMatrix hξ hKF n z).col none)
      (extPolarEvalMatrix_col_ne_zero hξ hKF n z none) = affineToProj3 hξ hKF 0 := by
  rw [affineToProj3_eq_mk]; congr 1; ext r; fin_cases r <;> simp

end PolarMatrices

end DefsAndAPI

section PolyHelpers

variable {F : Type*} [Field F]

private lemma reverse_reverse_of_dvd {n : ℕ} (hn : n ≠ 0) {f : F[X]}
    (hf : f ∣ X ^ n - 1) : f.reverse.reverse = f := by
  have : NeZero n := ⟨hn⟩
  ext k; rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_dvd_X_pow_sub_one hf, revAt_invol]

private lemma reverse_dvd_X_pow_sub_one_of_dvd {n : ℕ} {f : F[X]}
    (hf : f ∣ X ^ n - 1) (hf0 : f ≠ 0) : f.reverse ∣ X ^ n - 1 :=
  reverse_dvd_X_pow_sub_one (EuclideanDomain.mul_div_cancel' hf0 hf)

private lemma generatedBy_eq_recursiveCode_reverse_of_checkedBy {ρ : Type*} [Fintype ρ]
    {n : ℕ} [NeZero n] {M : Matrix ρ (Fin n) F} {g : F[X]} (hg_dvd : g ∣ X ^ n - 1)
    (hchk : M.checkedBy = cyclicCodeOfGenPoly n g) :
    M.generatedBy = recursiveCode n g.reverse ∧
      M.generatedBy = cyclicCodeOfGenPoly n ((X ^ n - 1) / g.reverse) := by
  have hgen : M.generatedBy = recursiveCode n g.reverse := by
    rw [← Submodule.euclideanDual_euclideanDual M.generatedBy,
      ← Matrix.checkedBy_eq_euclideanDual_generatedBy, hchk,
      ← recursiveCode_reverse_eq_euclideanDual hg_dvd]
  exact ⟨hgen, hgen.trans (recursiveCode_eq_cyclicCodeOfGenPoly_div
    (reverse_dvd_X_pow_sub_one_of_dvd hg_dvd (ne_zero_of_dvd_X_pow_sub_one hg_dvd)))⟩

private lemma linearIndependent_row_of_generatedBy_eq_recursiveCode {d n : ℕ} [NeZero n]
    {M : Matrix (Fin d) (Fin n) F} {f : F[X]} (hf_dvd : f ∣ X ^ n - 1)
    (hgen : M.generatedBy = recursiveCode n f) (hf_deg : f.natDegree = d) :
    LinearIndependent F M.row :=
  linearIndependent_iff_card_eq_finrank_span.mpr <| by
    rw [Fintype.card_fin]
    change _ = Module.finrank F (Submodule.span F (Set.range M.row))
    rw [← Matrix.generatedBy_eq_span_rows, hgen, finrank_recursiveCode hf_dvd, hf_deg]

private lemma minpoly_inv_dvd_iff_reverse {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (hn : n ≠ 0) {γ : E} (hγn : γ ^ n = 1) {h : F[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval γ h = 0) :
    ∀ f : F[X], minpoly F γ⁻¹ ∣ f ↔ h.reverse ∣ f := by
  have : NeZero n := ⟨hn⟩
  have hγ0 : γ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hn] at hγn)
  have h_eq := minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic
  have hh_dvd : h ∣ X ^ n - 1 := h_eq ▸ minpoly.dvd F γ (by simp [hγn])
  have hrev_dvd := reverse_dvd_X_pow_sub_one_of_dvd hh_dvd hh_monic.ne_zero
  let p := minpoly F γ⁻¹
  have hp_dvd_Xn : p ∣ X ^ n - 1 := minpoly.dvd F γ⁻¹ (by simp [inv_pow, hγn])
  have hp0 : p ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hp_dvd_Xn
  have hp_dvd_hrev : p ∣ h.reverse := minpoly.dvd F γ⁻¹
    (by rw [aeval_reverse_eq_pow_mul h (inv_ne_zero hγ0), inv_inv, hh_root, mul_zero])
  have hh_dvd_prev : h ∣ p.reverse := h_eq ▸ minpoly.dvd F γ
    (by rw [aeval_reverse_eq_pow_mul p hγ0, minpoly.aeval F γ⁻¹, mul_zero])
  have hp_deg : p.natDegree = h.reverse.natDegree := by
    have h1 := natDegree_le_of_dvd hp_dvd_hrev (ne_zero_of_dvd_X_pow_sub_one hrev_dvd)
    have h2 := natDegree_le_of_dvd hh_dvd_prev
      (ne_zero_of_dvd_X_pow_sub_one (reverse_dvd_X_pow_sub_one_of_dvd hp_dvd_Xn hp0))
    rw [natDegree_reverse_of_dvd_X_pow_sub_one hh_dvd] at h1 ⊢
    rw [natDegree_reverse_of_dvd_X_pow_sub_one hp_dvd_Xn] at h2; omega
  obtain ⟨u, hu⟩ := hp_dvd_hrev
  have hu0 : u ≠ 0 := fun h0 ↦ ne_zero_of_dvd_X_pow_sub_one hrev_dvd (by rw [hu, h0, mul_zero])
  let c := u.coeff 0
  have hu_eq : u = C c := Polynomial.eq_C_of_natDegree_eq_zero
    (by have := natDegree_mul hp0 hu0; rw [← hu, hp_deg] at this; omega)
  have hc0 : c ≠ 0 := fun h0 ↦ hu0 (by rw [hu_eq, h0, map_zero])
  have hinv : u * C c⁻¹ = 1 := by rw [hu_eq, ← map_mul, mul_inv_cancel₀ hc0, map_one]
  exact fun f ↦ ⟨fun ⟨r, hr⟩ ↦ ⟨C c⁻¹ * r, by rw [hu, hr, mul_assoc, ← mul_assoc u, hinv, one_mul]⟩,
    fun hf ↦ dvd_trans (hu ▸ dvd_mul_right p u) hf⟩

end PolyHelpers

section GeneralBridge

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma checkedBy_basisEvalMatrix {d : ℕ} (n : ℕ) (b : Module.Basis (Fin d) F E)
    (z : E) : (basisEvalMatrix n b z).checkedBy = cyclicCodeOfGenPoly n (minpoly F z) := by
  ext v; rw [Matrix.mem_checkedBy_iff, mem_cyclicCodeOfGenPoly, minpoly.dvd_iff,
    aeval_codewordToPoly, ← b.repr.map_eq_zero_iff, funext_iff, Finsupp.ext_iff]
  refine forall_congr' fun r ↦ ?_
  have hsum : (basisEvalMatrix n b z *ᵥ v) r =
      (b.repr (∑ i : Fin n, algebraMap F E (v i) * z ^ (i : ℕ))) r := by
    rw [Matrix.mulVec_apply, dotProduct, ← b.coord_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Algebra.smul_def, map_smul, b.coord_apply, smul_eq_mul, mul_comm]; rfl
  simp [hsum]

/-- `basisEvalMatrix n b z` generates `recursiveCode n h.reverse` when `aeval z h = 0`. -/
theorem generatedBy_basisEvalMatrix_eq_recursiveCode_reverse {d n : ℕ} (hn : n ≠ 0)
    (b : Module.Basis (Fin d) F E) {z : E} (hzn : z ^ n = 1) {h : F[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    (basisEvalMatrix n b z).generatedBy = recursiveCode n h.reverse ∧
      (basisEvalMatrix n b z).generatedBy = cyclicCodeOfGenPoly n ((X ^ n - 1) / h.reverse) := by
  have : NeZero n := ⟨hn⟩
  have h_eq := minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic
  exact generatedBy_eq_recursiveCode_reverse_of_checkedBy
    (h_eq ▸ minpoly.dvd F z (by simp [hzn])) (h_eq ▸ checkedBy_basisEvalMatrix n b z)

/-- **General-degree cyclic check-polynomial generator bridge (`deg h = d`)**:
`basisEvalMatrix n b γ⁻¹` generates `recursiveCode n h` with linearly independent rows. -/
theorem generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_irred {d n : ℕ} (hn : n ≠ 0)
    (b : Module.Basis (Fin d) F E) {γ : E} (hγn : γ ^ n = 1) {h : F[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval γ h = 0)
    (hh_deg : h.natDegree = d) :
    (basisEvalMatrix n b γ⁻¹).generatedBy = recursiveCode n h ∧
      (basisEvalMatrix n b γ⁻¹).generatedBy = cyclicCodeOfGenPoly n ((X ^ n - 1) / h) ∧
      LinearIndependent F (basisEvalMatrix n b γ⁻¹).row := by
  have : NeZero n := ⟨hn⟩
  have hh_dvd : h ∣ X ^ n - 1 :=
    minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic ▸ minpoly.dvd F γ (by simp [hγn])
  have hchk : (basisEvalMatrix n b γ⁻¹).checkedBy = cyclicCodeOfGenPoly n h.reverse := by
    rw [checkedBy_basisEvalMatrix]; ext v
    rw [mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly,
      minpoly_inv_dvd_iff_reverse hn hγn hh_monic hh_irred hh_root]
  have hbridge := generatedBy_eq_recursiveCode_reverse_of_checkedBy
    (reverse_dvd_X_pow_sub_one_of_dvd hh_dvd hh_monic.ne_zero) hchk
  rw [reverse_reverse_of_dvd hn hh_dvd] at hbridge
  exact ⟨hbridge.1, hbridge.2,
    linearIndependent_row_of_generatedBy_eq_recursiveCode hh_dvd hbridge.1 hh_deg⟩

/-- Variant of `generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_irred` using
`IntermediateField.adjoin F {γ} = ⊤`. -/
theorem generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_irred_adjoin {d n : ℕ} (hn : n ≠ 0)
    (b : Module.Basis (Fin d) F E) {γ : E} (hγn : γ ^ n = 1)
    (hadj : IntermediateField.adjoin F ({γ} : Set E) = ⊤) {h : F[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval γ h = 0) :
    (basisEvalMatrix n b γ⁻¹).generatedBy = recursiveCode n h ∧
      (basisEvalMatrix n b γ⁻¹).generatedBy = cyclicCodeOfGenPoly n ((X ^ n - 1) / h) ∧
      LinearIndependent F (basisEvalMatrix n b γ⁻¹).row :=
  generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_irred hn b hγn hh_monic hh_irred hh_root <| by
    have hint : IsIntegral F γ := ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn, by simp [hγn]⟩
    rw [minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic,
      ← IntermediateField.adjoin.finrank hint, hadj,
      (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv.finrank_eq,
      Module.finrank_eq_card_basis b, Fintype.card_fin]

end GeneralBridge

section PolarBridge

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma not_mem_range_algebraMap_ne_one {γ : K}
    (hγ_notF : γ ∉ Set.range (algebraMap F K)) : γ ≠ 1 :=
  fun h ↦ hγ_notF ⟨1, by rw [map_one, h]⟩

private lemma coprime_X_sub_one_of_irreducible_of_ne_one {p : F[X]} (hp : Irreducible p)
    {z : K} (hz : z ≠ 1) (hz_root : aeval z p = 0) : IsCoprime (X - 1 : F[X]) p := by
  refine (irreducible_X_sub_C (1 : F)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  obtain ⟨q, hq⟩ := (irreducible_X_sub_C (1 : F)).dvd_symm hp (by simpa only [C_1] using hdvd)
  have h0 : aeval z (X - C (1 : F)) = 0 := by rw [hq, map_mul, hz_root, zero_mul]
  exact hz (sub_eq_zero.mp (by simpa using h0))

private lemma one_mul_dvd_X_pow_sub_one {n : ℕ} {z : K} (hz1 : z ≠ 1) (hzn : z ^ n = 1)
    {q : F[X]} (hq_monic : q.Monic) (hq_irred : Irreducible q) (hq_root : aeval z q = 0) :
    (X - 1) * q ∣ X ^ n - 1 ∧ ((X - 1) * q).reverse ∣ X ^ n - 1 := by
  have hq_eq := minpoly.eq_of_irreducible_of_monic hq_irred hq_root hq_monic
  have h1 : (X - 1 : F[X]) ∣ X ^ n - 1 := by rw [← C_1, Polynomial.dvd_iff_isRoot]; simp
  have hh : (X - 1) * q ∣ X ^ n - 1 :=
    (coprime_X_sub_one_of_irreducible_of_ne_one hq_irred hz1 hq_root).mul_dvd
      h1 (hq_eq ▸ minpoly.dvd F z (by simp [hzn]))
  exact ⟨hh, reverse_dvd_X_pow_sub_one_of_dvd hh
    (mul_ne_zero (by rw [← C_1]; exact X_sub_C_ne_zero 1) hq_monic.ne_zero)⟩

private lemma minpoly_natDegree_eq_two (hKF : Module.finrank F K = 2) {γ : K}
    (hint : IsIntegral F γ) (hγ_notF : γ ∉ Set.range (algebraMap F K)) :
    (minpoly F γ).natDegree = 2 := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F K)
  have hle : (minpoly F γ).natDegree ≤ 2 :=
    (IntermediateField.adjoin.finrank hint).symm ▸ hKF ▸
      Submodule.finrank_le (IntermediateField.adjoin F ({γ} : Set K)).toSubmodule
  have hpos := minpoly.natDegree_pos hint
  have hne1 : (minpoly F γ).natDegree ≠ 1 := fun h1 ↦ by
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have hc1 : (minpoly F γ).coeff 1 = 1 := h1 ▸ (minpoly.monic hint).leadingCoeff
    have h0 := minpoly.aeval F γ
    rw [hlin, hc1, map_one, one_mul, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h0
    exact hγ_notF ⟨-((minpoly F γ).coeff 0), by simpa [map_neg] using h0.symm⟩
  omega

private lemma checkedBy_polarEvalMatrix {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (n : ℕ) {z : K} (hz : z ≠ 1) :
    (polarEvalMatrix hξ hKF n z).checkedBy = cyclicCodeOfGenPoly n ((X - 1) * minpoly F z) := by
  ext v; rw [Matrix.mem_checkedBy_iff, mem_cyclicCodeOfGenPoly]
  have hrow (c : Fin 2) : (polarEvalMatrix hξ hKF n z *ᵥ v) c.castSucc =
      (polarBasis hξ hKF).repr (∑ i : Fin n, v i • z ^ (i : ℕ)) c := by
    fin_cases c <;> simp [Matrix.mulVec_apply, dotProduct, map_sum, map_smul, mul_comm]
  have h2row : (polarEvalMatrix hξ hKF n z *ᵥ v) 2 = ∑ i : Fin n, v i := by
    simp [Matrix.mulVec_apply, dotProduct]
  have hrepr0 (w : K) :
      ((polarBasis hξ hKF).repr w 0 = 0 ∧ (polarBasis hξ hKF).repr w 1 = 0) ↔ w = 0 :=
    ⟨fun ⟨h0, h1⟩ ↦ by rw [eq_polarBasis_repr hξ hKF w, h0, h1]; simp, fun h ↦ by simp [h]⟩
  have h3 (w : Fin 3 → F) : w = 0 ↔ (w 0 = 0 ∧ w 1 = 0) ∧ w 2 = 0 :=
    ⟨fun h ↦ by simp [h], fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun r ↦ by fin_cases r <;> assumption⟩
  have hB : (polarEvalMatrix hξ hKF n z *ᵥ v = 0) ↔
      aeval z (codewordToPoly v) = 0 ∧ (codewordToPoly v).eval 1 = 0 := by
    rw [h3, show (polarEvalMatrix hξ hKF n z *ᵥ v) 0 = _ from hrow 0,
      show (polarEvalMatrix hξ hKF n z *ᵥ v) 1 = _ from hrow 1,
      h2row, hrepr0, aeval_codewordToPoly, eval_codewordToPoly]
    simp [Algebra.smul_def]
  rw [hB, ← minpoly.dvd_iff, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, C_1]
  by_cases hint : IsIntegral F z
  · have hcop := coprime_X_sub_one_of_irreducible_of_ne_one
      (minpoly.irreducible hint) hz (minpoly.aeval F z)
    rw [and_comm]; exact ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2,
      fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  · rw [minpoly.eq_zero hint, mul_zero, zero_dvd_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ dvd_zero _⟩⟩

/-- `polarEvalMatrix hξ hKF n z` generates `recursiveCode n h.reverse` for `h = (X - 1) * q`. -/
theorem generatedBy_polarEvalMatrix_eq_recursiveCode_reverse {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {n : ℕ} (hn : n ≠ 0)
    {z : K} (hzn : z ^ n = 1) (hz_notF : z ∉ Set.range (algebraMap F K)) {q : F[X]}
    (hq_monic : q.Monic) (hq_irred : Irreducible q) (hq_root : aeval z q = 0) :
    (polarEvalMatrix hξ hKF n z).generatedBy = recursiveCode n ((X - 1) * q).reverse ∧
      (polarEvalMatrix hξ hKF n z).generatedBy =
        cyclicCodeOfGenPoly n ((X ^ n - 1) / ((X - 1) * q).reverse) := by
  have : NeZero n := ⟨hn⟩
  have hz1 := not_mem_range_algebraMap_ne_one hz_notF
  have hq_eq := minpoly.eq_of_irreducible_of_monic hq_irred hq_root hq_monic
  obtain ⟨hh_dvd, _⟩ := one_mul_dvd_X_pow_sub_one hz1 hzn hq_monic hq_irred hq_root
  exact generatedBy_eq_recursiveCode_reverse_of_checkedBy hh_dvd
    (hq_eq ▸ checkedBy_polarEvalMatrix hξ hKF n hz1)

/-- **Degree-3 cyclic check-polynomial generator bridge (`h = (X - 1) * q`)**:
`polarEvalMatrix hξ hKF n γ⁻¹` generates `recursiveCode n h` with linearly independent rows. -/
theorem generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_one_mul_irred {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {n : ℕ} (hn : n ≠ 0)
    {γ : K} (hγn : γ ^ n = 1) (hγ_notF : γ ∉ Set.range (algebraMap F K)) {q : F[X]}
    (hq_monic : q.Monic) (hq_irred : Irreducible q) (hq_root : aeval γ q = 0) :
    (polarEvalMatrix hξ hKF n γ⁻¹).generatedBy = recursiveCode n ((X - 1) * q) ∧
      (polarEvalMatrix hξ hKF n γ⁻¹).generatedBy =
        cyclicCodeOfGenPoly n ((X ^ n - 1) / ((X - 1) * q)) ∧
      LinearIndependent F (polarEvalMatrix hξ hKF n γ⁻¹).row := by
  have : NeZero n := ⟨hn⟩
  have hγ1 := not_mem_range_algebraMap_ne_one hγ_notF; have hinv1 := inv_ne_one.mpr hγ1
  have hq_eq := minpoly.eq_of_irreducible_of_monic hq_irred hq_root hq_monic
  obtain ⟨hh_dvd, hrev_dvd⟩ := one_mul_dvd_X_pow_sub_one hγ1 hγn hq_monic hq_irred hq_root
  have hdvd_eq := minpoly_inv_dvd_iff_reverse hn hγn hq_monic hq_irred hq_root
  have hrev_mul : ((X - 1) * q).reverse = -((X - 1) * q.reverse) := by
    rw [reverse_mul_of_domain, show (X - 1 : F[X]).reverse = -(X - 1) from by
      simpa only [pow_one] using reverse_X_pow_sub_one (R := F) 1, neg_mul]
  have hcop_p := coprime_X_sub_one_of_irreducible_of_ne_one
    (minpoly.irreducible ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn, by simp [inv_pow, hγn]⟩)
    hinv1 (minpoly.aeval F γ⁻¹)
  have hcop_rev := hcop_p.of_isCoprime_of_dvd_right ((hdvd_eq (minpoly F γ⁻¹)).mp dvd_rfl)
  have hchk : (polarEvalMatrix hξ hKF n γ⁻¹).checkedBy =
      cyclicCodeOfGenPoly n ((X - 1) * q).reverse := by
    rw [checkedBy_polarEvalMatrix hξ hKF n hinv1]; ext v
    rw [mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly, hrev_mul, neg_dvd]
    exact ⟨fun h ↦ hcop_rev.mul_dvd (dvd_trans (dvd_mul_right _ _) h)
        ((hdvd_eq _).mp (dvd_trans (dvd_mul_left _ _) h)),
      fun h ↦ hcop_p.mul_dvd (dvd_trans (dvd_mul_right _ _) h)
        ((hdvd_eq _).mpr (dvd_trans (dvd_mul_left _ _) h))⟩
  have hbridge := generatedBy_eq_recursiveCode_reverse_of_checkedBy hrev_dvd hchk
  rw [reverse_reverse_of_dvd hn hh_dvd] at hbridge
  have hh_deg : ((X - 1) * q : F[X]).natDegree = 3 := by
    rw [← C_1, natDegree_mul (X_sub_C_ne_zero 1) hq_monic.ne_zero, natDegree_X_sub_C, hq_eq,
      minpoly_natDegree_eq_two hKF ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn, by simp [hγn]⟩ hγ_notF]
  exact ⟨hbridge.1, hbridge.2,
    linearIndependent_row_of_generatedBy_eq_recursiveCode hh_dvd hbridge.1 hh_deg⟩

private lemma parityExtend_polarEvalMatrix_row [CharP F 2] {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {n : ℕ} (hn : Odd n)
    {z : K} (hz1 : z ≠ 1) (hzn : z ^ n = 1) (r : Fin 3) :
    parityExtend ((polarEvalMatrix hξ hKF n z).row r) =
      (extPolarEvalMatrix hξ hKF n z).row r := by
  have hsum_z : ∑ i : Fin n, z ^ (i : ℕ) = 0 := by
    have hg := geom_sum_mul z n; rw [hzn, sub_self, mul_eq_zero] at hg
    rw [Fin.sum_univ_eq_sum_range]; exact hg.resolve_right (sub_ne_zero.mpr hz1)
  have hsum_coord (c : Fin 2) : ∑ i : Fin n, (polarBasis hξ hKF).repr (z ^ (i : ℕ)) c = 0 := by
    simpa [map_sum, map_zero] using congrArg (fun f : Fin 2 →₀ F ↦ f c)
      (congrArg (polarBasis hξ hKF).repr hsum_z)
  have hn_cast : (n : F) = 1 := by obtain ⟨m, rfl⟩ := hn; simp [CharTwo.two_eq_zero]
  ext j; cases j with
  | some i => simp [Matrix.row_apply]
  | none =>
    rw [parityExtend_none, Matrix.row_apply]
    change -∑ i : Fin n, polarEvalMatrix hξ hKF n z r i = extPolarEvalMatrix hξ hKF n z r none
    rw [extPolarEvalMatrix_apply_none]; fin_cases r
    · simpa [polarEvalMatrix_apply] using congrArg Neg.neg (hsum_coord 0)
    · simpa [polarEvalMatrix_apply] using congrArg Neg.neg (hsum_coord 1)
    · change -∑ i : Fin n, polarEvalMatrix hξ hKF n z 2 i = 1
      rw [show ∑ i : Fin n, polarEvalMatrix hξ hKF n z 2 i = 1 by simp [hn_cast]]
      exact CharTwo.neg_eq (1 : F)

/-- Parity-extension generator bridge: `parityExtension (polarEvalMatrix hξ hKF n z).generatedBy =
(extPolarEvalMatrix hξ hKF n z).generatedBy` for `z ≠ 1`, `z ^ n = 1`, `Odd n`, `[CharP F 2]`. -/
theorem parityExtension_generatedBy_polarEvalMatrix [CharP F 2] {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {n : ℕ} (hn : Odd n)
    {z : K} (hz1 : z ≠ 1) (hzn : z ^ n = 1) :
    parityExtension (polarEvalMatrix hξ hKF n z).generatedBy =
      (extPolarEvalMatrix hξ hKF n z).generatedBy := by
  rw [parityExtension_def, Matrix.generatedBy_eq_span_rows, Submodule.map_span,
    Matrix.generatedBy_eq_span_rows]
  congr 1; ext w; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact exists_congr fun r ↦ by rw [parityExtend_polarEvalMatrix_row hξ hKF hn hz1 hzn r]

/-- **Parity-extension generator matrix bridge** at `z = γ⁻¹`. -/
theorem parityExtension_generatedBy_evalMatrix [CharP F 2] {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {n : ℕ} (hn : Odd n)
    {γ : K} (hγ1 : γ ≠ 1) (hγn : γ ^ n = 1) :
    parityExtension (polarEvalMatrix hξ hKF n γ⁻¹).generatedBy =
      (extPolarEvalMatrix hξ hKF n γ⁻¹).generatedBy :=
  parityExtension_generatedBy_polarEvalMatrix hξ hKF hn (inv_ne_one.mpr hγ1)
    (by rw [inv_pow, hγn, inv_one])

/-- Parity extension preserves linear independence of the rows of `polarEvalMatrix`. -/
theorem linearIndependent_extPolarEvalMatrix_row [CharP F 2] {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) {n : ℕ} (hn : Odd n)
    {z : K} (hz1 : z ≠ 1) (hzn : z ^ n = 1)
    (hli : LinearIndependent F (polarEvalMatrix hξ hKF n z).row) :
    LinearIndependent F (extPolarEvalMatrix hξ hKF n z).row := by
  have hrow : (extPolarEvalMatrix hξ hKF n z).row =
      (parityExtend : (Fin n → F) →ₗ[F] (Option (Fin n) → F)) ∘
        (polarEvalMatrix hξ hKF n z).row :=
    funext fun r ↦ (parityExtend_polarEvalMatrix_row hξ hKF hn hz1 hzn r).symm
  exact hrow ▸ hli.map' parityExtend (LinearMap.ker_eq_bot.mpr parityExtend_injective)

end PolarBridge

end EvalMatrices

end Papers.arxiv_2012_09399

end
