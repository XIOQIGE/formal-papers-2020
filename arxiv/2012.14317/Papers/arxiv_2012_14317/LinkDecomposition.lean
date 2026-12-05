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

public import Papers.arxiv_2012_14317.EntropyAndMLSI

/-!
# Link Decompositions for Variance and Relative Entropy

Formalizes the restriction of face functions to links (`linkRestrict`), the link marginal
representations of `levelDown` and `upOp`, the variance and discrete relative entropy
decompositions across two-step links (Lemma 3, `lem:decomposition`), the one-step link entropy
decomposition, and the link commutation identity `P_{S,1}^↑ f_S^{(2)} = f_S^{(1)}`.

## Main declarations

* `WeightedSimplicialComplex.linkRestrict`, `linkRestrict_def`, `linkRestrict_apply`:
  restriction `f_S^{(j)}(T) = f(S ∪ T)` to `j`-faces of a link `C_S`.
* `WeightedSimplicialComplex.levelDown_eq_sum_linkDist_two`,
  `WeightedSimplicialComplex.sum_dist_two_mul_linkRestrict`: two-step link expectation identities.
* `WeightedSimplicialComplex.l2Var_eq_sum_link_two_add_levelDown`,
  `WeightedSimplicialComplex.discreteEntropy_eq_sum_link_two_add_levelDown`: variance and
  relative entropy decompositions at level `k - 2` (`lem:decomposition`).
* `WeightedSimplicialComplex.discreteEntropy_succ_eq_sum_link_one_add_upOp`: one-step link
  relative entropy decomposition.
* `WeightedSimplicialComplex.link_upOp_one_linkRestrict`: commutation of the one-step link
  going-up operator with restriction (`P_{S,1}^↑ f_S^{(2)} = f_S^{(1)}`).

## Source correspondence

* `local_contraction_simplicial.tex` (Section 3 & Section 4):
  - `linkRestrict`, `levelDown_eq_sum_linkDist_two`, `sum_dist_two_mul_linkRestrict`,
    `l2Var_eq_sum_link_two_add_levelDown`, `discreteEntropy_eq_sum_link_two_add_levelDown`
    (`lem:decomposition`), `link_upOp_one_linkRestrict`, and
    `discreteEntropy_succ_eq_sum_link_one_add_upOp`.
-/

public section

namespace Papers.arxiv_2012_14317

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators

namespace WeightedSimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V] (C : WeightedSimplicialComplex V)

/-- Restriction `f_S^{(j)}(T) = f(S ∪ T)` of a function `f : C(m + j) → ℝ` to the `j`-faces
`T ∈ C_S(j)` of the link of `S ∈ C(m)`. -/
@[expose] def linkRestrict {m : ℕ} (hm : m < C.dim) (S : C.Face m) (j : ℕ)
    (f : C.Face (m + j) → ℝ) :
    (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face j → ℝ :=
  fun T ↦ f ⟨S.1 ∪ T.1,
    ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).2, by
      have := S.2.2; have := T.2.2
      rw [Finset.card_union_of_disjoint
        ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).1.symm]
      omega⟩

theorem linkRestrict_def {m : ℕ} (hm : m < C.dim) (S : C.Face m) (j : ℕ)
    (f : C.Face (m + j) → ℝ) :
    C.linkRestrict hm S j f = fun T ↦ f ⟨S.1 ∪ T.1,
      ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).2, by
        have := S.2.2; have := T.2.2
        rw [Finset.card_union_of_disjoint
          ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).1.symm]
        omega⟩ :=
  rfl

@[simp, grind =]
theorem linkRestrict_apply {m : ℕ} (hm : m < C.dim) (S : C.Face m) (j : ℕ)
    (f : C.Face (m + j) → ℝ)
    (T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face j) :
    C.linkRestrict hm S j f T = f ⟨S.1 ∪ T.1,
      ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).2, by
        have := S.2.2; have := T.2.2
        rw [Finset.card_union_of_disjoint
          ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).1.symm]
        omega⟩ :=
  rfl

private lemma sum_linkFace_eq_sum_face_subset {m j : ℕ} (hm : m < C.dim) (S : C.Face m)
    (φ : C.Face (m + j) → ℝ) :
    (∑ T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face j,
        φ ⟨S.1 ∪ T.1,
          ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).2, by
            have := S.2.2; have := T.2.2
            rw [Finset.card_union_of_disjoint
              ((C.link_isFace_iff S.2.1
                (by have := S.2.2; omega : S.1.card < C.dim)).mp T.2.1).1.symm]
            omega⟩) =
      ∑ I : C.Face (m + j), if S.1 ⊆ I.1 then φ I else 0 := by
  have hS : S.1.card < C.dim := by have := S.2.2; omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ ↦ ⟨S.1 ∪ T.1,
      ((C.link_isFace_iff S.2.1 hS).mp T.2.1).2, by
        have := S.2.2; have := T.2.2
        rw [Finset.card_union_of_disjoint ((C.link_isFace_iff S.2.1 hS).mp T.2.1).1.symm]
        omega⟩)
    (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
    (fun T₁ _ T₂ _ hEq ↦ by
      have h1 := ((C.link_isFace_iff S.2.1 hS).mp T₁.2.1).1
      have h2 := ((C.link_isFace_iff S.2.1 hS).mp T₂.2.1).1
      exact Subtype.ext (by
        rw [← Finset.union_sdiff_cancel_left h1.symm,
          ← Finset.union_sdiff_cancel_left h2.symm, Subtype.mk.inj hEq]))
    (fun I hI ↦ by
      have hSI : S.1 ⊆ I.1 := (Finset.mem_filter.mp hI).2
      have hcard : (I.1 \ S.1).card = j := by
        rw [Finset.card_sdiff_of_subset hSI, I.2.2, S.2.2]; omega
      have hface : (C.link S.2.1 hS).IsFace (I.1 \ S.1) :=
        (C.link_isFace_iff S.2.1 hS).mpr
          ⟨Finset.sdiff_disjoint, (Finset.union_sdiff_of_subset hSI).symm ▸ I.2.1⟩
      exact ⟨⟨I.1 \ S.1, hface, hcard⟩, Finset.mem_univ _,
        Subtype.ext (Finset.union_sdiff_of_subset hSI)⟩)
    (fun _ _ ↦ rfl)

private lemma card_mid_faces_eq_two {m : ℕ} (S : C.Face m) (I : C.Face (m + 2))
    (hSI : S.1 ⊆ I.1) :
    (Finset.univ.filter fun R : C.Face (m + 1) ↦ S.1 ⊆ R.1 ∧ R.1 ⊆ I.1).card = 2 := by
  have hdiff : (I.1 \ S.1).card = 2 := by
    rw [Finset.card_sdiff_of_subset hSI, I.2.2, S.2.2]; omega
  calc (Finset.univ.filter fun R : C.Face (m + 1) ↦ S.1 ⊆ R.1 ∧ R.1 ⊆ I.1).card
      = (I.1 \ S.1).card := by
        symm
        refine Finset.card_bij
          (fun x hx ↦ ⟨insert x S.1,
            C.isFace_subset I.2.1 (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hSI),
            by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, S.2.2]⟩)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.subset_insert x S.1, Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hSI⟩)
          (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
            have hx₁_mem : x₁ ∈ insert x₂ S.1 := by
              rw [← Subtype.mk.inj hEq]
              exact Finset.mem_insert_self x₁ S.1
            exact (Finset.mem_insert.mp hx₁_mem).resolve_right (Finset.mem_sdiff.mp hx₁).2)
          (fun R hR ↦ by
            obtain ⟨hSR, hRI⟩ := (Finset.mem_filter.mp hR).2
            have hcard1 : (R.1 \ S.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hSR, R.2.2, S.2.2]; omega
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
            have hxRS : x ∈ R.1 \ S.1 := hx_eq ▸ Finset.mem_singleton_self x
            obtain ⟨hxR, hxS⟩ := Finset.mem_sdiff.mp hxRS
            refine ⟨x, Finset.mem_sdiff.mpr ⟨hRI hxR, hxS⟩, Subtype.ext ?_⟩
            rw [← Finset.sdiff_union_of_subset hSR, hx_eq, Finset.singleton_union])
    _ = 2 := hdiff

private lemma upOp_apply_eq_sum_linkDist_one {m : ℕ} (hm : m < C.dim) (S : C.Face m)
    (g : C.Face (m + 1) → ℝ) :
    (C.upOp m *ᵥ g) S =
      ∑ e : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 1,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1 e *
          C.linkRestrict hm S 1 g e := by
  have hS : S.1.card < C.dim := by have := S.2.2; omega
  simp only [Matrix.mulVec, dotProduct, upOp_apply, ite_mul, zero_mul]
  rw [← C.sum_linkFace_eq_sum_face_subset hm S (fun U ↦ (C.weight U.1 / C.weight S.1) * g U)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [C.link_dist_one_eq S.2.1 hS e, linkRestrict_apply]

private lemma l2Inner_upOp_one (m : ℕ) (g : C.Face (m + 1) → ℝ) :
    ∑ S : C.Face m, C.dist m S * (C.upOp m *ᵥ g) S =
      ∑ U : C.Face (m + 1), C.dist (m + 1) U * g U := by
  have h := C.l2Inner_levelDown_one (by omega : m ≤ m + 1) g
  rw [C.levelDown_succ le_rfl, C.levelDown_self] at h
  simpa only [l2Inner_def, mul_one] using h

private lemma sum_dist_one_mul_linkRestrict {m : ℕ} (hm : m < C.dim)
    (φ : C.Face (m + 1) → ℝ) :
    ∑ S : C.Face m, C.dist m S *
      ∑ e : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 1,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1 e *
          C.linkRestrict hm S 1 φ e =
      ∑ U : C.Face (m + 1), C.dist (m + 1) U * φ U := by
  simp_rw [← C.upOp_apply_eq_sum_linkDist_one hm]
  exact C.l2Inner_upOp_one m φ

/-- Two-step link expectation identity `f^{(k-2)}(S) = E_{\pi_{S,2}}[f_S^{(2)}]`. -/
theorem levelDown_eq_sum_linkDist_two {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim)
    (f : C.Face k → ℝ) (S : C.Face (k - 2)) :
    C.levelDown k (k - 2) f S =
      ∑ T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2 T *
          C.linkRestrict (by have := S.2.2; omega) S 2
            (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩) T := by
  revert f S
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  intro f S
  have hS : S.1.card < C.dim := by have := S.2.2; omega
  have hm : m < C.dim := by omega
  have hlev : C.levelDown (m + 2) m f = C.upOp m *ᵥ (C.upOp (m + 1) *ᵥ f) := by
    rw [C.levelDown_succ (by omega : m ≤ m + 1), C.levelDown_succ le_rfl, C.levelDown_self]
  change C.levelDown (m + 2) m f S = _
  rw [hlev]
  have hrew : (∑ T : (C.link S.2.1 hS).Face 2,
      (C.link S.2.1 hS).dist 2 T * C.linkRestrict hm S 2 f T) =
      ∑ I : C.Face (m + 2), if S.1 ⊆ I.1 then (2 * C.weight I.1 / C.weight S.1) * f I else 0 := by
    rw [← C.sum_linkFace_eq_sum_face_subset hm S
      (fun I ↦ (2 * C.weight I.1 / C.weight S.1) * f I)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [C.link_dist_two_eq S.2.1 hS T, linkRestrict_apply]
  change _ = ∑ T, (C.link S.2.1 hS).dist 2 T * C.linkRestrict hm S 2 f T
  rw [hrew]
  simp only [Matrix.mulVec, dotProduct, upOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hSI : S.1 ⊆ I.1
  · simp only [hSI, ↓reduceIte]
    have hterm : ∀ R : C.Face (m + 1),
        (if S.1 ⊆ R.1 then C.weight R.1 / C.weight S.1 else 0) *
          ((if R.1 ⊆ I.1 then C.weight I.1 / C.weight R.1 else 0) * f I) =
        if S.1 ⊆ R.1 ∧ R.1 ⊆ I.1 then (C.weight I.1 / C.weight S.1) * f I else 0 := fun R ↦ by
      by_cases hSR : S.1 ⊆ R.1 <;> by_cases hRI : R.1 ⊆ I.1 <;> simp only [hSR, hRI,
        and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero]
      have hwR : C.weight R.1 ≠ 0 := (C.weight_pos R.2.1).ne'
      field_simp [hwR]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show 2 * C.weight I.1 / C.weight S.1 * f I =
      (2 : ℝ) * (C.weight I.1 / C.weight S.1 * f I) by ring]
    congr 1
    exact_mod_cast C.card_mid_faces_eq_two S I hSI
  · simp only [hSI, ↓reduceIte]
    refine Finset.sum_eq_zero fun R _ ↦ ?_
    split_ifs with hSR hRI
    · exact False.elim (hSI (hSR.trans hRI))
    all_goals ring

/-- Tower law for two-step link expectations:
`∑_{S ∈ C(k-2)} π_{k-2}(S) E_{π_{S,2}}[φ_S^{(2)}] = E_{π_k}[φ]`. -/
theorem sum_dist_two_mul_linkRestrict {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim)
    (φ : C.Face k → ℝ) :
    ∑ S : C.Face (k - 2), C.dist (k - 2) S *
      ∑ T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2 T *
          C.linkRestrict (by have := S.2.2; omega) S 2
            (fun I ↦ φ ⟨I.1, I.2.1, by have := I.2.2; omega⟩) T =
      ∑ I : C.Face k, C.dist k I * φ I := by
  simp_rw [← C.levelDown_eq_sum_linkDist_two hk1 hk2 φ]
  have h := C.l2Inner_levelDown_one (by omega : k - 2 ≤ k) φ
  simpa only [l2Inner_def, mul_one] using h

/-- Lemma 3 (`lem:decomposition`) for variance:
`Var_{π_k}(f^{(k)}) = ∑_{S ∈ C(k-2)} π_{k-2}(S) Var_{π_{S,2}}(f_S^{(2)}) +
Var_{π_{k-2}}(f^{(k-2)})`. -/
theorem l2Var_eq_sum_link_two_add_levelDown {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim)
    (f : C.Face k → ℝ) :
    l2Var (C.dist k) f =
      (∑ S : C.Face (k - 2), C.dist (k - 2) S *
        l2Var ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2)
          (C.linkRestrict (by have := S.2.2; omega) S 2
            (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩))) +
        l2Var (C.dist (k - 2)) (C.levelDown k (k - 2) f) := by
  have hsq : ∑ S : C.Face (k - 2), C.dist (k - 2) S *
      ∑ T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2 T *
          (C.linkRestrict (by have := S.2.2; omega) S 2
              (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩) T *
            C.linkRestrict (by have := S.2.2; omega) S 2
              (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩) T) =
      ∑ I : C.Face k, C.dist k I * (f I * f I) := by
    simpa only [linkRestrict_apply] using
      C.sum_dist_two_mul_linkRestrict hk1 hk2 (fun I ↦ f I * f I)
  have hmean : ∑ S : C.Face (k - 2), C.dist (k - 2) S * C.levelDown k (k - 2) f S =
      ∑ I : C.Face k, C.dist k I * f I := by
    have h := C.l2Inner_levelDown_one (by omega : k - 2 ≤ k) f
    simpa only [l2Inner_def, mul_one] using h
  simp_rw [l2Var_def, l2Inner_def, mul_one, sq,
    ← C.levelDown_eq_sum_linkDist_two hk1 hk2 f, mul_sub, Finset.sum_sub_distrib, hsq, hmean]
  ring

/-- Lemma 3 (`lem:decomposition`) for discrete relative entropy:
`Ent_{π_k}(f^{(k)}) = ∑_{S ∈ C(k-2)} π_{k-2}(S) Ent_{π_{S,2}}(f_S^{(2)}) +
Ent_{π_{k-2}}(f^{(k-2)})`. -/
theorem discreteEntropy_eq_sum_link_two_add_levelDown {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim)
    {f : C.Face k → ℝ} (hf : ∀ I, 0 ≤ f I) :
    discreteEntropy (C.dist k) f =
      (∑ S : C.Face (k - 2), C.dist (k - 2) S *
        discreteEntropy ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2)
          (C.linkRestrict (by have := S.2.2; omega) S 2
            (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩))) +
        discreteEntropy (C.dist (k - 2)) (C.levelDown k (k - 2) f) := by
  have _ := hf
  have hlog : ∑ S : C.Face (k - 2), C.dist (k - 2) S *
      ∑ T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2 T *
          C.linkRestrict (by have := S.2.2; omega) S 2
            (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩) T *
          Real.log (C.linkRestrict (by have := S.2.2; omega) S 2
            (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩) T) =
      ∑ I : C.Face k, C.dist k I * f I * Real.log (f I) := by
    have h := C.sum_dist_two_mul_linkRestrict hk1 hk2 (fun I ↦ f I * Real.log (f I))
    simpa only [linkRestrict_apply, mul_assoc] using h
  have hmean : ∑ S : C.Face (k - 2), C.dist (k - 2) S * C.levelDown k (k - 2) f S =
      ∑ I : C.Face k, C.dist k I * f I := by
    have h := C.l2Inner_levelDown_one (by omega : k - 2 ≤ k) f
    simpa only [l2Inner_def, mul_one] using h
  simp_rw [discreteEntropy_apply, ← C.levelDown_eq_sum_linkDist_two hk1 hk2 f,
    mul_sub, Finset.sum_sub_distrib, hlog, hmean, mul_assoc]
  ring

/-- One-step link decomposition for discrete relative entropy:
`Ent_{π_{m+1}}(g) = ∑_{S ∈ C(m)} π_m(S) Ent_{π_{S,1}}(g_S^{(1)}) + Ent_{π_m}(P_m^↑ g)`. -/
theorem discreteEntropy_succ_eq_sum_link_one_add_upOp {m : ℕ} (hm : m < C.dim)
    {g : C.Face (m + 1) → ℝ} (hg : ∀ U, 0 ≤ g U) :
    discreteEntropy (C.dist (m + 1)) g =
      (∑ S : C.Face m, C.dist m S *
        discreteEntropy ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
          (C.linkRestrict hm S 1 g)) +
        discreteEntropy (C.dist m) (C.upOp m *ᵥ g) := by
  have _ := hg
  have hlog : ∑ S : C.Face m, C.dist m S *
      ∑ e : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 1,
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1 e *
          C.linkRestrict hm S 1 g e *
          Real.log (C.linkRestrict hm S 1 g e) =
      ∑ U : C.Face (m + 1), C.dist (m + 1) U * g U * Real.log (g U) := by
    have h := C.sum_dist_one_mul_linkRestrict hm (fun U ↦ g U * Real.log (g U))
    simpa only [linkRestrict_apply, mul_assoc] using h
  simp_rw [discreteEntropy_apply, ← C.upOp_apply_eq_sum_linkDist_one hm,
    mul_sub, Finset.sum_sub_distrib, hlog, C.l2Inner_upOp_one m g, mul_assoc]
  ring

/-- Link commutation identity `P_{S,1}^↑ f_S^{(2)} = f_S^{(1)}` for `S ∈ C(k - 2)`. -/
theorem link_upOp_one_linkRestrict {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim)
    (S : C.Face (k - 2)) (f : C.Face k → ℝ) :
    (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ
        C.linkRestrict (by have := S.2.2; omega) S 2
          (fun I ↦ f ⟨I.1, I.2.1, by have := I.2.2; omega⟩) =
      C.linkRestrict (by have := S.2.2; omega) S 1
        (fun R ↦ C.levelDown k (k - 1) f ⟨R.1, R.2.1, by have := R.2.2; omega⟩) := by
  revert S f
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  intro S f
  have hS : S.1.card < C.dim := by have := S.2.2; omega
  have hm : m < C.dim := by omega
  have hlev : C.levelDown (m + 2) (m + 1) f = C.upOp (m + 1) *ᵥ f := by
    rw [C.levelDown_succ le_rfl, C.levelDown_self]
  ext e
  change ((C.link S.2.1 hS).upOp 1 *ᵥ C.linkRestrict hm S 2 f) e =
    C.linkRestrict hm S 1 (C.levelDown (m + 2) (m + 1) f) e
  rw [hlev]
  simp only [Matrix.mulVec, dotProduct, upOp_apply, ite_mul, zero_mul, linkRestrict_apply]
  let unionI : (C.link S.2.1 hS).Face 2 → C.Face (m + 2) := fun T ↦
    ⟨S.1 ∪ T.1, ((C.link_isFace_iff S.2.1 hS).mp T.2.1).2, by
      have := S.2.2; have := T.2.2
      rw [Finset.card_union_of_disjoint ((C.link_isFace_iff S.2.1 hS).mp T.2.1).1.symm]; omega⟩
  have hdisj_e : Disjoint e.1 S.1 := ((C.link_isFace_iff S.2.1 hS).mp e.2.1).1
  have hlhs : (∑ T : (C.link S.2.1 hS).Face 2,
      if e.1 ⊆ T.1 then
        ((C.link S.2.1 hS).weight T.1 / (C.link S.2.1 hS).weight e.1) * f (unionI T)
      else 0) =
      ∑ T : (C.link S.2.1 hS).Face 2,
        if e.1 ⊆ (unionI T).1 then
          (C.weight (unionI T).1 / C.weight (S.1 ∪ e.1)) * f (unionI T)
        else 0 := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have he_iff : e.1 ⊆ T.1 ↔ e.1 ⊆ (unionI T).1 := by
      refine ⟨fun h ↦ h.trans Finset.subset_union_right, fun h x hx ↦ ?_⟩
      rcases Finset.mem_union.mp (h hx) with hxS | hxT
      · exact False.elim (Finset.disjoint_left.mp hdisj_e hx hxS)
      · exact hxT
    simp_rw [he_iff]
    split_ifs
    · rw [C.link_weight_eq S.2.1 hS T.2.1, C.link_weight_eq S.2.1 hS e.2.1]
      have hfac : (((C.dim - S.1.card).factorial : ℝ) / C.weight S.1) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (C.weight_pos S.2.1).ne'
      rw [mul_div_mul_left _ _ hfac]
    · rfl
  have hbij := C.sum_linkFace_eq_sum_face_subset (j := 2) hm S
    (fun I ↦ if e.1 ⊆ I.1 then (C.weight I.1 / C.weight (S.1 ∪ e.1)) * f I else 0)
  rw [hlhs, hbij]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hSI : S.1 ⊆ I.1 <;> by_cases heI : e.1 ⊆ I.1 <;>
    simp [hSI, heI, Finset.union_subset_iff]

end WeightedSimplicialComplex

end Papers.arxiv_2012_14317
