module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Georg Osang, "A
   Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes", arXiv:2011.03617,
   https://arxiv.org/abs/2011.03617. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_03617.RhomboidTiling

/-!
# Combinatorial Properties of Higher-Order Delaunay Mosaics

This module formalizes Section 3 (`main.tex:442-665`) of Herbert Edelsbrunner and Georg Osang,
*"A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes"* (`arXiv:2011.03617`),
including all combinatorial lemmas, the main vertex theorem, and explicit counterexamples for the
boundary cases documented in `README.md` (`## Formalization Notes`).

## Main results

* `lem_xinxon` (**Lemma 2**, `lem:xinxon`, `main.tex:488-514`): recovers `A_in(ρ)`, `A_on(ρ)`,
  and generation `k - #A_in(ρ)` from every non-trivial slice `1 ≤ g < #A_on(ρ)` (and every
  `0`-rhomboid slice), together with counterexamples `counterexample_lem_xinxon_gen_zero` and
  `counterexample_lem_xinxon_gen_top` for the `g = 0` and `g = #A_on(ρ)` vertex slices.
* `lem_identify_generation`, `isFirstGenDCell_iff_card_inter_eq` (**Lemma 3**,
  `lem:identify_generation`, `main.tex:541-558`): a `d`-simplex `τ` in a triangulation of a
  `d`-cell of `Del_k(A)` (`d ≥ 1`) is a first-generation `d`-cell iff `#(⋂ V(τ)) = k - 1`.
* `every_hyperplane_isLid_depth_one`, `lem_pbad` (**Lemma 4**, `lem:pbad`, `main.tex:617-634`):
  every tangent hyperplane is the lid of its depth-`1` bowl, and no lid of a depth-`1` bowl can
  be the lid of any other chamber.
* `exists_twoRhomboid_of_isOrderKVertex`, `Rhomboid.exists_topRhomboid_isFace`,
  `thm_orderk_vertices_rhomboid` (**Theorem 5**, rhomboid form, `thm:orderk-vertices`,
  `main.tex:642-665`): every vertex of `Del_k(A)` (`k ≥ 2`) is the bottom vertex of a `2`-rhomboid
  and belongs to a `(d+1)`-rhomboid at generation `g ≥ 2` whenever `#A ≥ d + 1`. The `d`-cell form
  and boundary counterexamples live in `Papers.arxiv_2011_03617.VertexTheorem`.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

/-! ### 1. Predicting Cells: Lemma 2 (`lem:xinxon`) and Lemma 3 (`lem:identify_generation`) -/

section PredictingCells

variable {d : ℕ}

/-- When `#A_in(ρ) ≤ k ≤ #A_in(ρ) + #A_on(ρ)`, the depth-`k` slice vertex set is nonempty. -/
theorem Rhomboid.sliceVertices_nonempty {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {k : ℕ} (hk : ρ.HasSlice k) :
    (ρ.sliceVertices k).Nonempty := by
  classical
  have hk' := Rhomboid.hasSlice_iff.mp hk
  have hle : k - ρ.aIn.card ≤ ρ.aOn.card := by omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨ρ.aIn ∪ R, Rhomboid.mem_sliceVertices_iff.mpr ?_⟩
  have hdisj : Disjoint ρ.aIn R := ρ.disjoint_in_on.mono_right hRsub
  refine ⟨Finset.subset_union_left, Finset.union_subset_union_right hRsub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hRcard]
  omega

/-- Intersection recovery for Lemma 2 (`lem:xinxon`): whenever `k < #A_in(ρ) + #A_on(ρ)` (or
`A_on(ρ) = ∅ ∧ k = #A_in(ρ)`), the common intersection of `ρ.sliceVertices k` equals `A_in(ρ)`. -/
theorem Rhomboid.inter_sliceVertices_eq {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {k : ℕ} (hk : ρ.HasSlice k)
    (hlt : k < ρ.aIn.card + ρ.aOn.card ∨ (ρ.aOn = ∅ ∧ k = ρ.aIn.card)) :
    (ρ.sliceVertices k).inf' (ρ.sliceVertices_nonempty hk) id = ρ.aIn := by
  have hk' := Rhomboid.hasSlice_iff.mp hk
  ext a
  rw [Finset.mem_inf']
  simp only [id_eq]
  constructor
  · intro hall
    rcases hlt with hlt | ⟨hEmpty, hEq⟩
    · by_contra haNotIn
      by_cases haOn : a ∈ ρ.aOn
      · have hle : k - ρ.aIn.card ≤ (ρ.aOn.erase a).card := by
          rw [Finset.card_erase_of_mem haOn]
          omega
        obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hle
        have hRsubOn : R ⊆ ρ.aOn := hRsub.trans (Finset.erase_subset a ρ.aOn)
        have hdisj : Disjoint ρ.aIn R := ρ.disjoint_in_on.mono_right hRsubOn
        have hQmem : ρ.aIn ∪ R ∈ ρ.sliceVertices k := by
          rw [Rhomboid.mem_sliceVertices_iff]
          refine ⟨Finset.subset_union_left, Finset.union_subset_union_right hRsubOn, ?_⟩
          rw [Finset.card_union_of_disjoint hdisj, hRcard]
          omega
        have haMem : a ∈ ρ.aIn ∪ R := hall (ρ.aIn ∪ R) hQmem
        have haR : a ∈ R := (Finset.mem_union.mp haMem).resolve_left haNotIn
        exact (Finset.mem_erase.mp (hRsub haR)).1 rfl
      · obtain ⟨Q, hQ⟩ := ρ.sliceVertices_nonempty hk
        have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQ
        have haU : a ∈ ρ.aIn ∪ ρ.aOn := hQ'.2.1 (hall Q hQ)
        exact haOn ((Finset.mem_union.mp haU).resolve_left haNotIn)
    · have hmem : ρ.aIn ∈ ρ.sliceVertices k := by
        rw [Rhomboid.mem_sliceVertices_iff]
        exact ⟨Finset.Subset.rfl, Finset.subset_union_left, hEq.symm⟩
      exact hall ρ.aIn hmem
  · intro haIn Q hQ
    exact (Rhomboid.mem_sliceVertices_iff.mp hQ).1 haIn

/-- Union recovery for Lemma 2 (`lem:xinxon`): whenever `#A_in(ρ) < k` (or
`A_on(ρ) = ∅ ∧ k = #A_in(ρ)`), `⋃ V_k(ρ) \ A_in(ρ) = A_on(ρ)`. -/
theorem Rhomboid.biUnion_sliceVertices_sdiff_eq {A : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : Rhomboid A} {k : ℕ} (hk : ρ.HasSlice k)
    (hgt : ρ.aIn.card < k ∨ (ρ.aOn = ∅ ∧ k = ρ.aIn.card)) :
    (ρ.sliceVertices k).biUnion id \ ρ.aIn = ρ.aOn := by
  have hk' := Rhomboid.hasSlice_iff.mp hk
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨Q, hQ, haQ⟩, haNotIn⟩
    have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQ
    exact (Finset.mem_union.mp (hQ'.2.1 haQ)).resolve_left haNotIn
  · intro haOn
    have haNotIn : a ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on haOn
    rcases hgt with hgt | ⟨hEmpty, _⟩
    · refine ⟨?_, haNotIn⟩
      have hle : k - ρ.aIn.card - 1 ≤ (ρ.aOn.erase a).card := by
        rw [Finset.card_erase_of_mem haOn]
        omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hle
      have haNotR : a ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
      have hRsubOn : insert a R ⊆ ρ.aOn :=
        Finset.insert_subset haOn (hRsub.trans (Finset.erase_subset a ρ.aOn))
      have hdisj : Disjoint ρ.aIn (insert a R) := ρ.disjoint_in_on.mono_right hRsubOn
      refine ⟨ρ.aIn ∪ insert a R, ?_, Finset.mem_union_right _ (Finset.mem_insert_self a R)⟩
      rw [Rhomboid.mem_sliceVertices_iff]
      refine ⟨Finset.subset_union_left, Finset.union_subset_union_right hRsubOn, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem haNotR, hRcard]
      omega
    · exact absurd (hEmpty ▸ haOn) (Finset.notMem_empty a)

/-- **Lemma 2 (`lem:xinxon`, `main.tex:488-514`)**: For every non-trivial slice
(`#A_in(ρ) < k < #A_in(ρ) + #A_on(ρ)`, i.e. `1 ≤ g < #A_on(ρ)`) or `0`-rhomboid slice
(`A_on(ρ) = ∅ ∧ k = #A_in(ρ)`), the combinatorial vertices `V_k(ρ)` uniquely determine `A_in(ρ)`,
`A_on(ρ)`, and the generation `k - #A_in(ρ)`. -/
theorem lem_xinxon {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A} {k : ℕ}
    (hk : (ρ.aIn.card < k ∧ k < ρ.aIn.card + ρ.aOn.card) ∨ (ρ.aOn = ∅ ∧ k = ρ.aIn.card)) :
    ∃ hne : (ρ.sliceVertices k).Nonempty,
      (ρ.sliceVertices k).inf' hne id = ρ.aIn ∧
      (ρ.sliceVertices k).biUnion id \ ρ.aIn = ρ.aOn ∧
      ρ.generation k = k - ρ.aIn.card := by
  have hhas : ρ.HasSlice k := by
    rw [Rhomboid.hasSlice_iff]
    rcases hk with ⟨h1, h2⟩ | ⟨hE, hEq⟩
    · omega
    · rw [hE, Finset.card_empty, add_zero]
      omega
  refine ⟨ρ.sliceVertices_nonempty hhas, ?_, ?_, ρ.generation_eq k⟩
  · exact ρ.inter_sliceVertices_eq hhas (hk.imp And.right id)
  · exact ρ.biUnion_sliceVertices_sdiff_eq hhas (hk.imp And.left id)

/-- **Lemma 3 (`lem:identify_generation`, `main.tex:541-558`)**, rhomboid form:
for `d ≥ 1` and a `d`-simplex `Vτ` (`#Vτ = d + 1`) contained in a generation-`g` `d`-cell
`ρ.sliceVertices k` (`ρ.dim = d + 1`, `1 ≤ g ≤ d`), `Vτ` is the first-generation `d`-cell
(`g = 1 ∧ Vτ = ρ.sliceVertices k`) iff `#(⋂ Vτ) = k - 1`. -/
theorem lem_identify_generation {A : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    {ρ : Rhomboid A} (hdim : ρ.dim = d + 1) {k g : ℕ} (hg1 : 1 ≤ g) (hgd : g ≤ d)
    (hk : ρ.aIn.card + g = k) {Vτ : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hsub : Vτ ⊆ ρ.sliceVertices k) (hcard : Vτ.card = d + 1) :
    have hne : Vτ.Nonempty := Finset.card_pos.mp (by omega)
    (g = 1 ∧ Vτ = ρ.sliceVertices k) ↔ (Vτ.inf' hne id).card = k - 1 := by
  have hne : Vτ.Nonempty := Finset.card_pos.mp (by omega)
  have hdim' : ρ.aOn.card = d + 1 := by rwa [Rhomboid.dim_eq] at hdim
  constructor
  · rintro ⟨rfl, rfl⟩
    have hlt : ρ.aIn.card < k ∧ k < ρ.aIn.card + ρ.aOn.card := by omega
    obtain ⟨hne', hinter, _, _⟩ := lem_xinxon (Or.inl hlt)
    rw [hinter]
    omega
  · intro hinter_card
    let I : Finset (EuclideanSpace ℝ (Fin d)) := Vτ.inf' hne id
    have hIcard : I.card = k - 1 := hinter_card
    have hIn_sub_I : ρ.aIn ⊆ I := by
      intro a haIn
      rw [Finset.mem_inf']
      intro Q hQ
      exact (Rhomboid.mem_sliceVertices_iff.mp (hsub hQ)).1 haIn
    have hI_sub_U : I ⊆ ρ.aIn ∪ ρ.aOn := by
      obtain ⟨Q₀, hQ₀⟩ := hne
      exact (Finset.inf'_le (f := id) hQ₀).trans (Rhomboid.mem_sliceVertices_iff.mp (hsub hQ₀)).2.1
    let J : Finset (EuclideanSpace ℝ (Fin d)) := I \ ρ.aIn
    have hJ_sub_On : J ⊆ ρ.aOn := by
      intro a ha
      have ha' := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp (hI_sub_U ha'.1)).resolve_left ha'.2
    have hJ_card : J.card = g - 1 := by
      rw [Finset.card_sdiff_of_subset hIn_sub_I]
      have hle : ρ.aIn.card ≤ I.card := Finset.card_le_card hIn_sub_I
      omega
    -- Every `Q ∈ Vτ` has `I ⊆ Q`, `#I = k - 1`, `#Q = k`, so `Q \ I` is a singleton in `aOn \ J`
    have hdiff_one : ∀ Q ∈ Vτ, (Q \ I).card = 1 ∧ Q \ I ⊆ ρ.aOn \ J := by
      intro Q hQ
      have hQ' := Rhomboid.mem_sliceVertices_iff.mp (hsub hQ)
      have hIQ : I ⊆ Q := Finset.inf'_le (f := id) hQ
      refine ⟨?_, fun a ha ↦ ?_⟩
      · rw [Finset.card_sdiff_of_subset hIQ, hQ'.2.2]
        omega
      · have ha' := Finset.mem_sdiff.mp ha
        have haNotIn : a ∉ ρ.aIn := fun h ↦ ha'.2 (hIn_sub_I h)
        have haOn : a ∈ ρ.aOn := (Finset.mem_union.mp (hQ'.2.1 ha'.1)).resolve_left haNotIn
        have haNotJ : a ∉ J := fun h ↦ ha'.2 (Finset.mem_sdiff.mp h).1
        exact Finset.mem_sdiff.mpr ⟨haOn, haNotJ⟩
    have hinj : Set.InjOn (fun Q ↦ Q \ I) (Vτ : Set _) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      dsimp only at heq
      have h1 : I ⊆ Q₁ := Finset.inf'_le (f := id) hQ₁
      have h2 : I ⊆ Q₂ := Finset.inf'_le (f := id) hQ₂
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    have hmap_sub : Vτ.image (fun Q ↦ Q \ I) ⊆ (ρ.aOn \ J).powersetCard 1 := by
      intro S hS
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_powersetCard.mpr ⟨(hdiff_one Q hQ).2, (hdiff_one Q hQ).1⟩
    have hcard_le : d + 1 ≤ (ρ.aOn \ J).card := by
      calc d + 1 = Vτ.card := hcard.symm
        _ = (Vτ.image (fun Q ↦ Q \ I)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((ρ.aOn \ J).powersetCard 1).card := Finset.card_le_card hmap_sub
        _ = Nat.choose (ρ.aOn \ J).card 1 := Finset.card_powersetCard 1 _
        _ = (ρ.aOn \ J).card := Nat.choose_one_right _
    rw [Finset.card_sdiff_of_subset hJ_sub_On, hdim', hJ_card] at hcard_le
    have hg_eq : g = 1 := by omega
    subst hg_eq
    refine ⟨rfl, Finset.eq_of_subset_of_card_le hsub ?_⟩
    have hhas : ρ.HasSlice k := Rhomboid.hasSlice_iff.mpr (by omega)
    rw [ρ.card_sliceVertices hhas, hdim, Rhomboid.generation_eq,
      show k - ρ.aIn.card = 1 by omega, Nat.choose_one_right, hcard]

/-- **Lemma 3 (`lem:identify_generation`, `main.tex:541-558`)**, cell-level form:
for a `d`-simplex `Vτ` (`#Vτ = d + 1`, `d ≥ 1`) in a triangulation of some `d`-cell `Vσ` of
`Del_k(A)`, `Vτ` is a first-generation `d`-cell of `Del_k(A)` iff `#(⋂ Vτ) = k - 1`. -/
theorem isFirstGenDCell_iff_card_inter_eq {A : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    {k : ℕ} {Vσ Vτ : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hσ : IsOrderKDCell A k Vσ) (hsub : Vτ ⊆ Vσ) (hcard : Vτ.card = d + 1) :
    have hne : Vτ.Nonempty := Finset.card_pos.mp (by omega)
    IsFirstGenDCell A k Vτ ↔ (Vτ.inf' hne id).card = k - 1 := by
  have hne : Vτ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g, hCell⟩ := isOrderKDCell_iff.mp hσ
  obtain ⟨ρ, hdim, hg1, hgd, hk, rfl⟩ := isOrderKDCellOfGen_iff.mp hCell
  constructor
  · intro hfg
    obtain ⟨ρ', hdim', _, _, hk', rfl⟩ := isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
    have hdim'' : ρ'.aOn.card = d + 1 := by rwa [Rhomboid.dim_eq] at hdim'
    have hlt : ρ'.aIn.card < k ∧ k < ρ'.aIn.card + ρ'.aOn.card := by omega
    obtain ⟨hne', hinter, _, _⟩ := lem_xinxon (Or.inl hlt)
    rw [hinter]
    omega
  · intro hinter_card
    have ⟨hg, hEq⟩ :=
      (lem_identify_generation hd hdim hg1 hgd hk hsub hcard).mpr hinter_card
    subst hg
    rw [hEq, isFirstGenDCell_iff, isOrderKDCellOfGen_iff]
    exact ⟨ρ, hdim, le_refl 1, hd, hk, rfl⟩

/-- Counterexample to the unrestricted literal wording of Lemma 2 (`lem:xinxon`, `main.tex:488-495`)
at generation `g = 0`: on `A = {0, 2} ⊂ ℝ¹`, the `1`-rhomboid `(∅, {0, 2})` has depth-`0` slice
`{∅}`, so `⋃ V(σ) \ A_in(ρ) = ∅ ≠ {0, 2} = A_on(ρ)`. -/
theorem counterexample_lem_xinxon_gen_zero :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (ρ : Rhomboid A) (k : ℕ),
      IsLocallyFinite A ∧ InGeneralPosition A ∧ ρ.HasSlice k ∧
      (ρ.sliceVertices k).biUnion id \ ρ.aIn ≠ ρ.aOn := by
  classical
  let a0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 0
  let a2 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hne : a0 ≠ a2 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [a0, a2] at h0
  let Af : Finset (EuclideanSpace ℝ (Fin 1)) := {a0, a2}
  let A : Set (EuclideanSpace ℝ (Fin 1)) := Af
  have hS : IsRealizedBySphere A ∅ Af := by
    rw [isRealizedBySphere_iff]
    refine ⟨⟨EuclideanSpace.single 0 1, 1⟩, isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x = a0 ∨ x = a2 := by simpa [A, Af] using hx
    have hd0 : dist a0 (EuclideanSpace.single 0 1) = 1 := by
      rw [EuclideanSpace.dist_eq]
      simp [a0]
    have hd2 : dist a2 (EuclideanSpace.single 0 1) = 1 := by
      rw [EuclideanSpace.dist_eq]
      simp [a2, Real.dist_eq]
      norm_num
    rcases hx' with rfl | rfl
    · simp [hd0, Af]
    · simp [hd2, Af]
  let ρ : Rhomboid A := ⟨∅, Af, by simp, Set.Subset.rfl, Finset.disjoint_empty_left Af, hS⟩
  have hgp : InGeneralPosition A := by
    rw [inGeneralPosition_iff]
    refine ⟨fun B hBA hBcard ↦ ?_,
      EuclideanSpace.inSphericalGeneralPosition_iff.mpr fun T hTA _ ↦ ?_⟩
    · have hsub : B ⊆ Af := fun x hx ↦ Finset.mem_coe.mp (hBA hx)
      by_cases hB2 : B.card ≤ 1
      · have : Subsingleton B :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe]; exact hB2)
        exact affineIndependent_of_subsingleton ℝ _
      · have hB_eq : B = Af := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hne]; omega)
        subst hB_eq
        rw [affineIndependent_iff_of_fintype]
        intro w hwsum hwvsub
        have huniv : (Finset.univ : Finset Af) =
            {⟨a0, by simp [Af]⟩, ⟨a2, by simp [Af]⟩} := by
          ext ⟨x, hx⟩
          simp [Af] at hx ⊢
          tauto
        have h0 : w ⟨a0, by simp [Af]⟩ + w ⟨a2, by simp [Af]⟩ = 0 := by
          rw [huniv, Finset.sum_pair (by intro h; exact hne (congrArg Subtype.val h))] at hwsum
          exact hwsum
        have h1 : w ⟨a0, by simp [Af]⟩ • a0 + w ⟨a2, by simp [Af]⟩ • a2 = 0 := by
          rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum 0] at hwvsub
          simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hwvsub
          rw [huniv, Finset.sum_pair (by intro h; exact hne (congrArg Subtype.val h))] at hwvsub
          exact hwvsub
        have ha0_0 : a0 0 = 0 := by simp [a0]
        have ha2_0 : a2 0 = 2 := by simp [a2]
        have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          ha0_0, ha2_0] at hcoord
        intro ⟨x, hx⟩
        have hx' : x = a0 ∨ x = a2 := by simpa [Af] using hx
        rcases hx' with rfl | rfl <;> linarith
    · have hsub : T ⊆ Af := fun x hx ↦ Finset.mem_coe.mp (hTA hx)
      calc T.card ≤ Af.card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair hne
  refine ⟨A, ρ, 0, isLocallyFinite_finset Af, hgp,
    Rhomboid.hasSlice_iff.mpr ⟨by simp [ρ], by simp [ρ]⟩, ?_⟩
  intro heq
  have hmem : a0 ∈ (ρ.sliceVertices 0).biUnion id \ ρ.aIn := by
    rw [heq]
    simp [ρ, Af]
  obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hmem).1
  have hQcard : Q.card = 0 := (Rhomboid.mem_sliceVertices_iff.mp hQ).2.2
  rw [Finset.card_eq_zero.mp hQcard] at haQ
  exact Finset.notMem_empty a0 haQ

/-- Counterexample to the unrestricted literal wording of Lemma 2 (`lem:xinxon`, `main.tex:488-495`)
at top generation `g = #A_on(ρ)`: on `A = {0, 2} ⊂ ℝ¹`, the `1`-rhomboid `(∅, {0, 2})` has
depth-`2` slice `{{0, 2}}`, so `⋂ V(σ) = {0, 2} ≠ ∅ = A_in(ρ)`. -/
theorem counterexample_lem_xinxon_gen_top :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (ρ : Rhomboid A) (k : ℕ) (hk : ρ.HasSlice k),
      IsLocallyFinite A ∧ InGeneralPosition A ∧
      (ρ.sliceVertices k).inf' (ρ.sliceVertices_nonempty hk) id ≠ ρ.aIn := by
  classical
  obtain ⟨A, ρ, _, hlf, hgp, _, hne⟩ := counterexample_lem_xinxon_gen_zero
  have hOn_ne : ρ.aOn.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq, h, Finset.notMem_empty, iff_false,
      not_and, not_not]
    rintro ⟨Q, hQ, haQ⟩
    have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQ
    have := hQ'.2.1 haQ
    simpa [h] using this
  let k : ℕ := ρ.aIn.card + ρ.aOn.card
  have hk : ρ.HasSlice k := Rhomboid.hasSlice_iff.mpr ⟨Nat.le_add_right _ _, le_refl _⟩
  refine ⟨A, ρ, k, hk, hlf, hgp, ?_⟩
  intro heq
  obtain ⟨a, haOn⟩ := hOn_ne
  have haIn : a ∈ ρ.aIn := by
    rw [← heq, Finset.mem_inf']
    intro Q hQ
    have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQ
    have hEqQ : Q = ρ.aIn ∪ ρ.aOn := by
      refine Finset.eq_of_subset_of_card_le hQ'.2.1 ?_
      rw [Finset.card_union_of_disjoint ρ.disjoint_in_on, hQ'.2.2]
    rw [hEqQ]
    exact Finset.mem_union_right _ haOn
  exact Finset.disjoint_right.mp ρ.disjoint_in_on haOn haIn

end PredictingCells

/-! ### 2. Bowls, Lids, and Lemma 4 (`lem:pbad`) -/

section BowlsAndLids

variable {d : ℕ}

/-- Quadratic perturbation lemma (general-position-free): if `p = (x, z)` lies strictly above all
hyperplanes of `A \ Q` and on or below all hyperplanes of `Q`, then every `q* ∈ Q` attaining
`z = f_{q*}(x)` defines an upper facet of chamber `Q`. -/
theorem exists_upperFacet_of_boundary_hit {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) {Q : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hAbove : ∀ b ∈ A, b ∉ Q → tangentAffine b p.1 < p.2)
    (hBelow : ∀ q ∈ Q, p.2 ≤ tangentAffine q p.1)
    {qStar : EuclideanSpace ℝ (Fin d)} (hqStar : qStar ∈ Q)
    (hHit : p.2 = tangentAffine qStar p.1) :
    IsUpperFacet A Q qStar := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Q.filter fun q ↦ p.2 = tangentAffine q p.1
  have hSsub : S ⊆ Q := Finset.filter_subset _ _
  have hpOpen : p ∈ arrOpenCell A (Q \ S) S := by
    rw [mem_arrOpenCell_iff]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ (Finset.mem_filter.mp hq).2, fun b hbA hb1 hb2 ↦ ?_⟩
    · have hq' := Finset.mem_sdiff.mp hq
      have hne : p.2 ≠ tangentAffine q p.1 := fun h ↦ hq'.2 (Finset.mem_filter.mpr ⟨hq'.1, h⟩)
      exact lt_of_le_of_ne (hBelow q hq'.1) hne
    · have hbNotQ : b ∉ Q := fun hbQ ↦ by
        by_cases hbS : b ∈ S
        · exact hb2 hbS
        · exact hb1 (Finset.mem_sdiff.mpr ⟨hbQ, hbS⟩)
      exact hAbove b hbA hbNotQ
  let v : EuclideanSpace ℝ (Fin d) × ℝ := (p.1 - qStar, 2 * ⟪p.1 - qStar, qStar⟫)
  obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hpOpen (v := v)
  have hpr := hpres ε₀ hε₀ (le_refl ε₀)
  rw [isUpperFacet_iff]
  refine ⟨hqStar, p + ε₀ • v, ?_⟩
  rw [mem_arrOpenCell_iff]
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun b hbA hb1 hb2 ↦ ?_⟩
  · have hq' := Finset.mem_erase.mp hq
    by_cases hqS : q ∈ S
    · have hqHit : p.2 = tangentAffine q p.1 := (Finset.mem_filter.mp hqS).2
      have hdist_eq : dist p.1 q ^ 2 = dist p.1 qStar ^ 2 := by
        rw [tangentAffine_eq_norm_sq_sub_dist_sq] at hHit hqHit
        linarith
      have hinner : 2 * ⟪p.1 - qStar, q - qStar⟫ = dist q qStar ^ 2 := by
        have h1 : dist p.1 q ^ 2 = ‖(p.1 - qStar) - (q - qStar)‖ ^ 2 := by
          rw [dist_eq_norm, sub_sub_sub_cancel_right]
        rw [norm_sub_sq_real, ← dist_eq_norm p.1 qStar, ← dist_eq_norm q qStar] at h1
        linarith
      have hpos : 0 < dist q qStar ^ 2 := sq_pos_of_pos (dist_pos.mpr hq'.1)
      have hval : 2 * ⟪v.1, q⟫ - v.2 = dist q qStar ^ 2 := by
        dsimp only [v]
        rw [← hinner, inner_sub_right]
        ring
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
        tangentAffine_add_smul]
      nlinarith
    · exact hpr.1 q (Finset.mem_sdiff.mpr ⟨hq'.2, hqS⟩)
  · rw [Finset.mem_singleton] at hq
    subst hq
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      tangentAffine_add_smul, v]
    linarith
  · have hbNotQ : b ∉ Q := fun hbQ ↦ by
      by_cases hbq : b = qStar
      · exact hb2 (Finset.mem_singleton.mpr hbq)
      · exact hb1 (Finset.mem_erase.mpr ⟨hbq, hbQ⟩)
    exact hpr.2 b hbA (fun h ↦ hbNotQ (Finset.mem_sdiff.mp h).1) (fun h ↦ hbNotQ (hSsub h))

/-- Every tangent hyperplane `H_a` (`a ∈ A`) is the lid of the depth-`1` bowl `{a}`
(`main.tex:648-650`). -/
theorem every_hyperplane_isLid_depth_one {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ A) :
    IsLid A {a} a := by
  classical
  rw [isLid_iff]
  have hv : IsOrderKVertex A 1 {a} := (isOrderKVertex_one_iff hA).mpr ⟨a, ha, rfl⟩
  have hch : IsChamber A {a} := ((isOrderKVertex_iff_isChamber (le_refl 1)).mp hv).2
  have huf : IsUpperFacet A {a} a := by
    rw [isUpperFacet_iff]
    refine ⟨Finset.mem_singleton_self a, (a, ‖a‖ ^ 2), ?_⟩
    rw [mem_arrOpenCell_iff]
    refine ⟨fun x hx ↦ by simp at hx, fun x hx ↦ ?_, fun b hbA _ hb2 ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hx, tangentAffine_eq_norm_sq_sub_dist_sq, dist_self]
      ring
    · have hba : b ≠ a := fun h ↦ hb2 (Finset.mem_singleton.mpr h)
      rw [tangentAffine_eq_norm_sq_sub_dist_sq]
      have hpos : 0 < dist a b ^ 2 := sq_pos_of_pos (dist_pos.mpr hba.symm)
      linarith
  refine ⟨hch, huf, fun q hq ↦ Finset.mem_singleton.mp (isUpperFacet_iff.mp hq).1⟩

/-- **Lemma 4 (`lem:pbad`, `main.tex:617-634`)**: A hyperplane `H_a` that is the lid of a bowl at
depth `1` is not the lid of any other chamber (in fact, for locally finite `A ⊆ ℝ^d`, `{a}` is
the unique chamber with lid `H_a`). -/
theorem lem_pbad {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinite A)
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (hQ₁card : Q₁.card = 1) (hLid₁ : IsLid A Q₁ a) (hLid₂ : IsLid A Q₂ a) :
    Q₂ = Q₁ := by
  classical
  have h1 := isLid_iff.mp hLid₁
  have h2 := isLid_iff.mp hLid₂
  have haQ₁ : a ∈ Q₁ := (isUpperFacet_iff.mp h1.2.1).1
  have hQ₁_eq : Q₁ = {a} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hQ₁card
    rw [hb] at haQ₁ ⊢
    rw [Finset.mem_singleton.mp haQ₁]
  subst hQ₁_eq
  have haQ₂ : a ∈ Q₂ := (isUpperFacet_iff.mp h2.2.1).1
  by_contra hne
  -- Pick `q₀ ∈ Q₂ \ {a}`
  have hrest_ne : (Q₂.erase a).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxa
      have : x ∈ Q₂.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [h] at this
      exact Finset.notMem_empty x this
    · intro hx; exact hx ▸ haQ₂
  obtain ⟨p₀, hp₀⟩ := (isChamber_iff.mp h2.1).2
  obtain ⟨p₁, hp₁⟩ := (isChamber_iff.mp h1.1).2
  rw [mem_arrOpenCell_iff] at hp₀ hp₁
  -- Along `p(t) = (1 - t) • p₀ + t • p₁`, find the first crossing of `Q₂.erase a`
  let cross : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Q₂.erase a).filter fun q ↦ tangentAffine q p₁.1 < p₁.2
  have hcross_ne : cross.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hrest_ne
    have hq₀' := Finset.mem_erase.mp hq₀
    have hq₀A : q₀ ∈ A := (isChamber_iff.mp h2.1).1 hq₀'.2
    have hq₀_not1 : q₀ ∉ ({a} : Finset _) := by simp [hq₀'.1]
    exact ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, hp₁.2.2 q₀ hq₀A hq₀_not1 (Finset.notMem_empty _)⟩⟩
  let tVal : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (tangentAffine q p₀.1 - p₀.2) /
      ((tangentAffine q p₀.1 - p₀.2) - (tangentAffine q p₁.1 - p₁.2))
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := Finset.exists_min_image cross tVal hcross_ne
  let tStar : ℝ := tVal qStar
  have ht_pos : ∀ q ∈ cross, 0 < tVal q ∧ tVal q < 1 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqQ₂ : q ∈ Q₂ := (Finset.mem_erase.mp hq'.1).2
    have hnum : 0 < tangentAffine q p₀.1 - p₀.2 := sub_pos.mpr (hp₀.1 q hqQ₂)
    have hneg : tangentAffine q p₁.1 - p₁.2 < 0 := sub_neg.mpr hq'.2
    have hden : 0 < (tangentAffine q p₀.1 - p₀.2) - (tangentAffine q p₁.1 - p₁.2) := by linarith
    refine ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩
  have htStar0 : 0 < tStar := (ht_pos qStar hqStar_mem).1
  have htStar1 : tStar < 1 := (ht_pos qStar hqStar_mem).2
  let pStar : EuclideanSpace ℝ (Fin d) × ℝ := (1 - tStar) • p₀ + tStar • p₁
  have hlin_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      tangentAffine x pStar.1 - pStar.2 =
        (1 - tStar) * (tangentAffine x p₀.1 - p₀.2) +
          tStar * (tangentAffine x p₁.1 - p₁.2) := fun x ↦ by
    simp only [pStar, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      tangentAffine_apply, inner_add_left, real_inner_smul_left]
    ring
  have hAbove : ∀ b ∈ A, b ∉ Q₂ → tangentAffine b pStar.1 < pStar.2 := by
    intro b hbA hbNotQ₂
    have hbNot1 : b ∉ ({a} : Finset _) := fun h ↦ hbNotQ₂ (Finset.mem_singleton.mp h ▸ haQ₂)
    have h0 : tangentAffine b p₀.1 - p₀.2 < 0 :=
      sub_neg.mpr (hp₀.2.2 b hbA hbNotQ₂ (Finset.notMem_empty _))
    have h1' : tangentAffine b p₁.1 - p₁.2 < 0 :=
      sub_neg.mpr (hp₁.2.2 b hbA hbNot1 (Finset.notMem_empty _))
    have hev := hlin_eval b
    nlinarith
  have hBelow : ∀ q ∈ Q₂, pStar.2 ≤ tangentAffine q pStar.1 := by
    intro q hqQ₂
    have h0 : 0 < tangentAffine q p₀.1 - p₀.2 := sub_pos.mpr (hp₀.1 q hqQ₂)
    by_cases hqa : q = a
    · subst hqa
      have h1' : 0 < tangentAffine q p₁.1 - p₁.2 :=
        sub_pos.mpr (hp₁.1 q (Finset.mem_singleton_self q))
      have hev := hlin_eval q
      nlinarith
    · by_cases hneg : tangentAffine q p₁.1 < p₁.2
      · have hqcross : q ∈ cross :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqa, hqQ₂⟩, hneg⟩
        have hle : tStar ≤ tVal q := hqStar_min q hqcross
        have hden : 0 < (tangentAffine q p₀.1 - p₀.2) - (tangentAffine q p₁.1 - p₁.2) := by linarith
        have hmul : tStar * ((tangentAffine q p₀.1 - p₀.2) - (tangentAffine q p₁.1 - p₁.2)) ≤
            tangentAffine q p₀.1 - p₀.2 := by
          have := (le_div_iff₀ hden).mp hle
          linarith
        have hev := hlin_eval q
        linarith
      · rw [not_lt] at hneg
        have hev := hlin_eval q
        nlinarith
  have hHit : pStar.2 = tangentAffine qStar pStar.1 := by
    have hq' := Finset.mem_filter.mp hqStar_mem
    have hqQ₂ : qStar ∈ Q₂ := (Finset.mem_erase.mp hq'.1).2
    have hden : (tangentAffine qStar p₀.1 - p₀.2) - (tangentAffine qStar p₁.1 - p₁.2) ≠ 0 := by
      have h0 := hp₀.1 qStar hqQ₂
      have h1' := hq'.2
      linarith
    have hev := hlin_eval qStar
    have hzero : (1 - tStar) * (tangentAffine qStar p₀.1 - p₀.2) +
        tStar * (tangentAffine qStar p₁.1 - p₁.2) = 0 := by
      dsimp only [tStar, tVal]
      field_simp [hden]
      ring
    linarith
  have hqStar_in : qStar ∈ Q₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hqStar_mem).1).2
  have hqStar_ne : qStar ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp hqStar_mem).1).1
  have huf : IsUpperFacet A Q₂ qStar :=
    exists_upperFacet_of_boundary_hit hA hAbove hBelow hqStar_in hHit
  exact hqStar_ne (h2.2.2 qStar huf)

end BowlsAndLids

/-! ### 3. Identifying Vertices: Theorem 5 (`thm:orderk-vertices`) and Counterexamples -/

section IdentifyingVertices

variable {d : ℕ}

/-- Every chamber of depth `k ≥ 2` of a locally finite set `A ⊆ ℝ^d` has at least two distinct
upper facets (`main.tex:648-653`). -/
theorem exists_two_upperFacets_of_depth_ge_two {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hch : IsChamber A Q) (hk : 2 ≤ Q.card) :
    ∃ q₁ q₂ : EuclideanSpace ℝ (Fin d),
      q₁ ≠ q₂ ∧ IsUpperFacet A Q q₁ ∧ IsUpperFacet A Q q₂ := by
  classical
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨x₀, z₀⟩, hp₀⟩ := (isChamber_iff.mp hch).2
  rw [mem_arrOpenCell_iff] at hp₀
  -- Step 1: Move vertically upward to find a first upper facet `q₁`
  obtain ⟨q₁, hq₁Q, hq₁min⟩ := Finset.exists_min_image Q (fun q ↦ tangentAffine q x₀) hQne
  let pHit : EuclideanSpace ℝ (Fin d) × ℝ := (x₀, tangentAffine q₁ x₀)
  have hAbove : ∀ b ∈ A, b ∉ Q → tangentAffine b pHit.1 < pHit.2 := fun b hbA hbQ ↦
    lt_trans (hp₀.2.2 b hbA hbQ (Finset.notMem_empty _)) (hp₀.1 q₁ hq₁Q)
  have hBelow : ∀ q ∈ Q, pHit.2 ≤ tangentAffine q pHit.1 := fun q hq ↦ hq₁min q hq
  have huf₁ : IsUpperFacet A Q q₁ :=
    exists_upperFacet_of_boundary_hit hA hAbove hBelow hq₁Q rfl
  -- Step 2: By Lemma 4 (`lem_pbad`), `q₁` cannot be the unique upper facet of `Q`
  have hnot_unique : ¬ ∀ q, IsUpperFacet A Q q → q = q₁ := by
    intro hall
    have hLid₂ : IsLid A Q q₁ := isLid_iff.mpr ⟨hch, huf₁, hall⟩
    have hLid₁ : IsLid A {q₁} q₁ :=
      every_hyperplane_isLid_depth_one hA ((isChamber_iff.mp hch).1 hq₁Q)
    have hEq := lem_pbad hA (Finset.card_singleton q₁) hLid₁ hLid₂
    rw [hEq, Finset.card_singleton] at hk
    omega
  push Not at hnot_unique
  obtain ⟨q₂, huf₂, hne⟩ := hnot_unique
  exact ⟨q₁, q₂, hne.symm, huf₁, huf₂⟩

/-- Every order-`k` Delaunay vertex (`k ≥ 2`) of a locally finite set in general position is the
bottom vertex (generation `2`) of some `2`-rhomboid in `Rho(A)` (`main.tex:654-659`). -/
theorem exists_twoRhomboid_of_isOrderKVertex {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    {k : ℕ} (hk : 2 ≤ k) {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : IsOrderKVertex A k Q) :
    ∃ ρ : Rhomboid A, ρ.dim = 2 ∧ ρ.aIn ∪ ρ.aOn = Q := by
  classical
  have ⟨hcard, hch⟩ := (isOrderKVertex_iff_isChamber (by omega)).mp hQ
  obtain ⟨q₁, q₂, hqne, huf₁, huf₂⟩ := exists_two_upperFacets_of_depth_ge_two hA hch (by omega)
  obtain ⟨hq₁Q, p₁, hp₁⟩ := isUpperFacet_iff.mp huf₁
  obtain ⟨hq₂Q, p₂, hp₂⟩ := isUpperFacet_iff.mp huf₂
  rw [mem_arrOpenCell_iff] at hp₁ hp₂
  -- Move horizontally from `p₁.1` to `p₂.1` on `H_{q₁}` until hitting another `q ∈ Q.erase q₁`
  let cross : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Q.erase q₁).filter fun q ↦ tangentAffine q p₂.1 < tangentAffine q₁ p₂.1
  have hcross_ne : cross.Nonempty := by
    have hlt : tangentAffine q₂ p₂.1 < tangentAffine q₁ p₂.1 := by
      have h1 := hp₂.1 q₁ (Finset.mem_erase.mpr ⟨hqne, hq₁Q⟩)
      have h2 := hp₂.2.1 q₂ (Finset.mem_singleton_self q₂)
      linarith
    exact ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqne.symm, hq₂Q⟩, hlt⟩⟩
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q x ↦ tangentAffine q x - tangentAffine q₁ x
  let tVal : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ g q p₁.1 / (g q p₁.1 - g q p₂.1)
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := Finset.exists_min_image cross tVal hcross_ne
  have ht_bounds : ∀ q ∈ cross, 0 < tVal q ∧ tVal q < 1 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hpos : 0 < g q p₁.1 := by
      have h1 := hp₁.1 q hq'.1
      have h2 := hp₁.2.1 q₁ (Finset.mem_singleton_self q₁)
      dsimp only [g]; linarith
    have hneg : g q p₂.1 < 0 := sub_neg.mpr hq'.2
    have hden : 0 < g q p₁.1 - g q p₂.1 := by linarith
    exact ⟨div_pos hpos hden, (div_lt_one hden).mpr (by linarith)⟩
  let tStar : ℝ := tVal qStar
  have ht0 : 0 < tStar := (ht_bounds qStar hqStar_mem).1
  have ht1 : tStar < 1 := (ht_bounds qStar hqStar_mem).2
  let xStar : EuclideanSpace ℝ (Fin d) := (1 - tStar) • p₁.1 + tStar • p₂.1
  let zStar : ℝ := tangentAffine q₁ xStar
  let pStar : EuclideanSpace ℝ (Fin d) × ℝ := (xStar, zStar)
  have haff : ∀ a : EuclideanSpace ℝ (Fin d),
      tangentAffine a xStar = (1 - tStar) * tangentAffine a p₁.1 + tStar * tangentAffine a p₂.1 :=
    fun a ↦ by
      simp only [xStar, tangentAffine_apply, inner_add_left, real_inner_smul_left]
      ring
  have hBelow : ∀ q ∈ Q, zStar ≤ tangentAffine q xStar := by
    intro q hqQ
    by_cases hq1 : q = q₁
    · subst hq1; exact le_refl _
    · have hqE : q ∈ Q.erase q₁ := Finset.mem_erase.mpr ⟨hq1, hqQ⟩
      have hpos : 0 < g q p₁.1 := by
        have h1 := hp₁.1 q hqE
        have h2 := hp₁.2.1 q₁ (Finset.mem_singleton_self q₁)
        dsimp only [g]; linarith
      by_cases hneg : g q p₂.1 < 0
      · have hqcross : q ∈ cross := Finset.mem_filter.mpr ⟨hqE, sub_neg.mp hneg⟩
        have hle : tStar ≤ tVal q := hqStar_min q hqcross
        have hden : 0 < g q p₁.1 - g q p₂.1 := by linarith
        have hmul : tStar * (g q p₁.1 - g q p₂.1) ≤ g q p₁.1 := (le_div_iff₀ hden).mp hle
        have hdiff : tangentAffine q xStar - zStar = (1 - tStar) * g q p₁.1 + tStar * g q p₂.1 := by
          dsimp only [zStar, g]; rw [haff q, haff q₁]; ring
        linarith
      · rw [not_lt] at hneg
        have hdiff : tangentAffine q xStar - zStar = (1 - tStar) * g q p₁.1 + tStar * g q p₂.1 := by
          dsimp only [zStar, g]; rw [haff q, haff q₁]; ring
        nlinarith
  have hAbove : ∀ b ∈ A, b ∉ Q → tangentAffine b xStar < zStar := by
    intro b hbA hbNotQ
    have h1 : tangentAffine b p₁.1 < tangentAffine q₁ p₁.1 := by
      have ha := hp₁.2.2 b hbA (fun h ↦ hbNotQ (Finset.mem_of_mem_erase h))
        (fun h ↦ hbNotQ (Finset.mem_singleton.mp h ▸ hq₁Q))
      have hb := hp₁.2.1 q₁ (Finset.mem_singleton_self q₁)
      linarith
    have h2 : tangentAffine b p₂.1 < tangentAffine q₁ p₂.1 := by
      have ha := hp₂.2.2 b hbA (fun h ↦ hbNotQ (Finset.mem_of_mem_erase h))
        (fun h ↦ hbNotQ (Finset.mem_singleton.mp h ▸ hq₂Q))
      have hb := hp₂.1 q₁ (Finset.mem_erase.mpr ⟨hqne, hq₁Q⟩)
      linarith
    rw [haff b]
    dsimp only [zStar]
    rw [haff q₁]
    nlinarith
  have hHitStar : zStar = tangentAffine qStar xStar := by
    have hq' := Finset.mem_filter.mp hqStar_mem
    have hpos : 0 < g qStar p₁.1 := by
      have h1 := hp₁.1 qStar hq'.1
      have h2 := hp₁.2.1 q₁ (Finset.mem_singleton_self q₁)
      dsimp only [g]; linarith
    have hneg : g qStar p₂.1 < 0 := sub_neg.mpr hq'.2
    have hden : g qStar p₁.1 - g qStar p₂.1 ≠ 0 := by linarith
    have hdiff : tangentAffine qStar xStar - zStar =
        (1 - tStar) * g qStar p₁.1 + tStar * g qStar p₂.1 := by
      dsimp only [zStar, g]; rw [haff qStar, haff q₁]; ring
    have hzero : (1 - tStar) * g qStar p₁.1 + tStar * g qStar p₂.1 = 0 := by
      dsimp only [tStar, tVal]; field_simp [hden]; ring
    linarith
  -- Let `S = { q ∈ Q | zStar = tangentAffine q xStar }`; keep only `{q₁, qStar}` on sphere
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Q.filter fun q ↦ zStar = tangentAffine q xStar
  have hSsubQ : S ⊆ Q := Finset.filter_subset _ _
  have hq₁S : q₁ ∈ S := Finset.mem_filter.mpr ⟨hq₁Q, rfl⟩
  have hqStarS : qStar ∈ S :=
    Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hqStar_mem).1).2, hHitStar⟩
  have hqStar_ne : qStar ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp hqStar_mem).1).1
  have hpOpen : pStar ∈ arrOpenCell A (Q \ S) S := by
    rw [mem_arrOpenCell_iff]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ (Finset.mem_filter.mp hq).2, fun b hbA hb1 hb2 ↦ ?_⟩
    · have hq' := Finset.mem_sdiff.mp hq
      exact lt_of_le_of_ne (hBelow q hq'.1) fun h ↦ hq'.2 (Finset.mem_filter.mpr ⟨hq'.1, h⟩)
    · have hbNotQ : b ∉ Q := fun hbQ ↦ by
        by_cases hbS : b ∈ S
        · exact hb2 hbS
        · exact hb1 (Finset.mem_sdiff.mpr ⟨hbQ, hbS⟩)
      exact hAbove b hbA hbNotQ
  have hSA : (S : Set _) ⊆ A := (Finset.coe_subset.mpr hSsubQ).trans (isChamber_iff.mp hch).1
  have hS_real : IsRealizedBySphere A (Q \ S) S :=
    (isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty
      ((Finset.coe_subset.mpr Finset.sdiff_subset).trans (isChamber_iff.mp hch).1) hSA
      (Or.inr ⟨q₁, hq₁S⟩)).mpr ⟨pStar, hpOpen⟩
  let ρS : Rhomboid A :=
    ⟨Q \ S, S, (Finset.coe_subset.mpr Finset.sdiff_subset).trans (isChamber_iff.mp hch).1, hSA,
      Finset.sdiff_disjoint, hS_real⟩
  have hS_card : S.card ≤ d + 1 := by
    have := ρS.dim_le_add_one hgp
    rwa [Rhomboid.dim_eq] at this
  have hSind : AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)) :=
    hgp.affineIndependent hSA hS_card
  let target : S → ℝ := fun q ↦ if q.1 = q₁ ∨ q.1 = qStar then 0 else 1
  obtain ⟨v, hv⟩ := exists_perturbation_of_affineIndependent hSind target
  obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hpOpen (v := v)
  have hpr := hpres ε₀ hε₀ (le_refl ε₀)
  let aOn₂ : Finset (EuclideanSpace ℝ (Fin d)) := {q₁, qStar}
  let aIn₂ : Finset (EuclideanSpace ℝ (Fin d)) := Q \ aOn₂
  have haOn₂_sub_S : aOn₂ ⊆ S := Finset.insert_subset hq₁S (Finset.singleton_subset_iff.mpr hqStarS)
  have haOn₂_sub_Q : aOn₂ ⊆ Q := haOn₂_sub_S.trans hSsubQ
  have hp₂_open : pStar + ε₀ • v ∈ arrOpenCell A aIn₂ aOn₂ := by
    rw [mem_arrOpenCell_iff]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun b hbA hb1 hb2 ↦ ?_⟩
    · have hq' := Finset.mem_sdiff.mp hq
      by_cases hqS : q ∈ S
      · have h0 : pStar.2 = tangentAffine q pStar.1 := (Finset.mem_filter.mp hqS).2
        have hnot : ¬ (q = q₁ ∨ q = qStar) := by
          simpa [aOn₂] using hq'.2
        have h1 : 2 * ⟪v.1, q⟫ - v.2 = 1 := by
          have := hv ⟨q, hqS⟩
          dsimp only [target] at this
          rw [ite_eq_right hnot] at this
          exact this
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
          tangentAffine_add_smul]
        nlinarith
      · exact hpr.1 q (Finset.mem_sdiff.mpr ⟨hq'.1, hqS⟩)
    · have hqS : q ∈ S := haOn₂_sub_S hq
      have h0 : pStar.2 = tangentAffine q pStar.1 := (Finset.mem_filter.mp hqS).2
      have hmem : q = q₁ ∨ q = qStar := by simpa [aOn₂] using hq
      have h1 : 2 * ⟪v.1, q⟫ - v.2 = 0 := by
        have := hv ⟨q, hqS⟩
        dsimp only [target] at this
        rw [ite_eq_left hmem] at this
        exact this
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
        tangentAffine_add_smul]
      nlinarith
    · have hbNotQ : b ∉ Q := fun hbQ ↦ hb1 (Finset.mem_sdiff.mpr ⟨hbQ, hb2⟩)
      exact hpr.2 b hbA (fun h ↦ hbNotQ (Finset.mem_sdiff.mp h).1) (fun h ↦ hbNotQ (hSsubQ h))
  have haIn₂_A : (aIn₂ : Set _) ⊆ A :=
    (Finset.coe_subset.mpr Finset.sdiff_subset).trans (isChamber_iff.mp hch).1
  have haOn₂_A : (aOn₂ : Set _) ⊆ A :=
    (Finset.coe_subset.mpr haOn₂_sub_Q).trans (isChamber_iff.mp hch).1
  have hreal₂ : IsRealizedBySphere A aIn₂ aOn₂ :=
    (isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty haIn₂_A haOn₂_A
      (Or.inr (Finset.insert_nonempty q₁ {qStar}))).mpr ⟨pStar + ε₀ • v, hp₂_open⟩
  refine ⟨⟨aIn₂, aOn₂, haIn₂_A, haOn₂_A, Finset.sdiff_disjoint, hreal₂⟩, ?_, ?_⟩
  · rw [Rhomboid.dim_eq]
    exact Finset.card_pair hqStar_ne.symm
  · exact Finset.sdiff_union_of_subset haOn₂_sub_Q

/-- Extending any rhomboid `ρ ∈ Rho(A)` to a top-dimensional `(d + 1)`-rhomboid `ρTop` having `ρ`
as a face, under local finiteness, general position, and `#A ≥ d + 1` (`main.tex:660`). -/
theorem Rhomboid.exists_topRhomboid_isFace {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    (hAcard : (d + 1 : ℕ∞) ≤ A.encard) (ρ : Rhomboid A) :
    ∃ ρTop : Rhomboid A, ρ.IsFace ρTop ∧ ρTop.dim = d + 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ ρ₀ : Rhomboid A, d + 1 - ρ₀.dim ≤ m →
      ∃ ρTop : Rhomboid A, ρ₀.IsFace ρTop ∧ ρTop.dim = d + 1 from
    h (d + 1 - ρ.dim) ρ (le_refl _)
  intro m
  induction m with
  | zero =>
    intro ρ₀ hm
    have hle := ρ₀.dim_le_add_one hgp
    exact ⟨ρ₀, Rhomboid.IsFace.refl ρ₀, by omega⟩
  | succ n ih =>
    intro ρ₀ hm
    by_cases hfull : ρ₀.dim = d + 1
    · exact ⟨ρ₀, Rhomboid.IsFace.refl ρ₀, hfull⟩
    · have hdim_lt : ρ₀.aOn.card < d + 1 := by
        have hle := ρ₀.dim_le_add_one hgp
        rw [Rhomboid.dim_eq] at hle hfull
        omega
      -- Pick a point `b ∈ A \ ρ₀.aOn`
      have hex_b : ∃ b ∈ A, b ∉ ρ₀.aOn := by
        by_contra hno
        push Not at hno
        have hsub : A ⊆ (ρ₀.aOn : Set _) := hno
        have h1 : A.encard ≤ (ρ₀.aOn : Set _).encard := Set.encard_le_encard hsub
        rw [Set.encard_coe_eq_coe_finsetCard] at h1
        have h2 : (d + 1 : ℕ∞) ≤ (ρ₀.aOn.card : ℕ∞) := le_trans hAcard h1
        have h3 : d + 1 ≤ ρ₀.aOn.card := ENat.natCast_le_natCast.mp h2
        omega
      obtain ⟨b, hbA, hbNotOn⟩ := hex_b
      let B : Finset (EuclideanSpace ℝ (Fin d)) := insert b ρ₀.aOn
      have hBA : (B : Set _) ⊆ A := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_insert] at hx
        exact hx.elim (fun h ↦ h ▸ hbA) (fun h ↦ ρ₀.aOn_subset h)
      have hBcard : B.card ≤ d + 1 := by
        rw [Finset.card_insert_of_notMem hbNotOn]
        omega
      have hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) :=
        hgp.affineIndependent hBA hBcard
      obtain ⟨p, hp⟩ := ρ₀.arrOpenCell_nonempty
      have hpOpen := mem_arrOpenCell_iff.mp hp
      let s_b : ℝ := tangentAffine b p.1 - p.2
      have hsb_ne : s_b ≠ 0 := by
        by_cases hbIn : b ∈ ρ₀.aIn
        · linarith [hpOpen.1 b hbIn]
        · linarith [hpOpen.2.2 b hbA hbIn hbNotOn]
      let target : B → ℝ := fun a ↦ if a.1 = b then -s_b else 0
      obtain ⟨v, hv⟩ := exists_perturbation_of_affineIndependent hBind target
      -- All hyperplanes intersecting the compact segment `{p + t • v | t ∈ [0, 1]}` lie in a finite
      -- ball
      let M : ℝ := (‖p.1‖ + ‖v.1‖) ^ 2 + |p.2| + |v.2| + 1
      have hM : 0 ≤ M := by positivity
      let R : ℝ := ‖v.1‖ + Real.sqrt M + 1
      have hfin : (A ∩ Metric.closedBall p.1 R).Finite := hA.finite_of_subset_closedBall p.1 R
      let eval : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
        fun a t ↦ (tangentAffine a p.1 - p.2) + t * (2 * ⟪v.1, a⟫ - v.2)
      have heval_eq : ∀ (a : EuclideanSpace ℝ (Fin d)) (t : ℝ),
          tangentAffine a (p + t • v).1 - (p + t • v).2 = eval a t := fun a t ↦ by
        simp only [eval, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          tangentAffine_add_smul]
        ring
      have hfar : ∀ a ∈ A, a ∉ Metric.closedBall p.1 R → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          eval a t < 0 := by
        intro a haA hnotB t ht0 ht1
        rw [← heval_eq a t]
        rw [Metric.mem_closedBall, not_le] at hnotB
        have hstep : dist (p + t • v).1 p.1 ≤ ‖v.1‖ := by
          simp only [Prod.fst_add, Prod.smul_fst, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht0]
          exact mul_le_of_le_one_left (norm_nonneg _) ht1
        have htri : dist a p.1 ≤ dist a (p + t • v).1 + dist (p + t • v).1 p.1 :=
          dist_triangle a (p + t • v).1 p.1
        have hgt_sqrt : Real.sqrt M < dist (p + t • v).1 a := by
          rw [dist_comm]; dsimp only [R] at hnotB; linarith
        have hsq : M < dist (p + t • v).1 a ^ 2 := by
          have h1 := sq_lt_sq'
            (by linarith [Real.sqrt_nonneg M, dist_nonneg (x := (p + t • v).1) (y := a)]) hgt_sqrt
          rwa [Real.sq_sqrt hM] at h1
        have hnorm_le : ‖(p + t • v).1‖ ≤ ‖p.1‖ + ‖v.1‖ := by
          simp only [Prod.fst_add, Prod.smul_fst]
          calc ‖p.1 + t • v.1‖ ≤ ‖p.1‖ + ‖t • v.1‖ := norm_add_le _ _
            _ = ‖p.1‖ + t * ‖v.1‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
            _ ≤ ‖p.1‖ + ‖v.1‖ := by nlinarith [norm_nonneg v.1]
        have hnorm_sq : ‖(p + t • v).1‖ ^ 2 ≤ (‖p.1‖ + ‖v.1‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (p + t • v).1, norm_nonneg p.1, norm_nonneg v.1])
            hnorm_le
        have hz_bound : -(p + t • v).2 ≤ |p.2| + |v.2| := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          have h1 : -p.2 ≤ |p.2| := neg_le_abs p.2
          have h2 : -(t * v.2) ≤ |v.2| := by
            have : -(t * v.2) ≤ t * |v.2| := by nlinarith [neg_le_abs v.2]
            nlinarith [abs_nonneg v.2]
          linarith
        rw [tangentAffine_eq_norm_sq_sub_dist_sq]
        dsimp only [M] at hsq
        linarith
      -- Collect all `a ∈ A \ ρ₀.aOn` that cross zero on `(0, 1]`
      let cand : Finset (EuclideanSpace ℝ (Fin d)) :=
        (hfin.toFinset ∪ ρ₀.aIn).filter fun a ↦
          a ∉ ρ₀.aOn ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ eval a t = 0
      have hb_eval1 : eval b 1 = 0 := by
        have hv_b : 2 * ⟪v.1, b⟫ - v.2 = -s_b := by
          have := hv ⟨b, Finset.mem_insert_self b ρ₀.aOn⟩
          dsimp only [target] at this
          rw [ite_eq_left rfl] at this
          exact this
        dsimp only [eval, s_b]
        linarith
      have hb_ball : b ∈ Metric.closedBall p.1 R := by
        by_contra hnotB
        linarith [hfar b hbA hnotB 1 (by norm_num) (le_refl 1)]
      have hcand_ne : cand.Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hfin.mem_toFinset.mpr ⟨hbA, hb_ball⟩),
          hbNotOn, 1, one_pos, le_refl 1, hb_eval1⟩⟩
      let tHit : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun a ↦ -(tangentAffine a p.1 - p.2) / (2 * ⟪v.1, a⟫ - v.2)
      have htHit_spec : ∀ a ∈ cand, 0 < tHit a ∧ tHit a ≤ 1 ∧ eval a (tHit a) = 0 := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have haA : a ∈ A := by
          rcases Finset.mem_union.mp ha'.1 with h1 | h2
          · exact (hfin.mem_toFinset.mp h1).1
          · exact ρ₀.aIn_subset h2
        have ha0_ne : tangentAffine a p.1 - p.2 ≠ 0 := by
          by_cases haIn : a ∈ ρ₀.aIn
          · linarith [hpOpen.1 a haIn]
          · linarith [hpOpen.2.2 a haA haIn ha'.2.1]
        obtain ⟨t, ht0, ht1, hteq⟩ := ha'.2.2
        have hslope_ne : 2 * ⟪v.1, a⟫ - v.2 ≠ 0 := by
          intro h0
          dsimp only [eval] at hteq
          rw [h0, mul_zero, add_zero] at hteq
          exact ha0_ne hteq
        have ht_eq : tHit a = t := by
          dsimp only [tHit, eval] at hteq ⊢
          field_simp [hslope_ne]
          linarith
        rw [ht_eq]
        exact ⟨ht0, ht1, hteq⟩
      obtain ⟨aStar, haStar_mem, haStar_min⟩ := Finset.exists_min_image cand tHit hcand_ne
      let tStar : ℝ := tHit aStar
      have htStar0 : 0 < tStar := (htHit_spec aStar haStar_mem).1
      have htStar1 : tStar ≤ 1 := (htHit_spec aStar haStar_mem).2.1
      let pStar : EuclideanSpace ℝ (Fin d) × ℝ := p + tStar • v
      -- Define the new strict partition at `pStar`
      let Snew : Finset (EuclideanSpace ℝ (Fin d)) :=
        cand.filter fun a ↦ eval a tStar = 0
      have haStar_Snew : aStar ∈ Snew :=
        Finset.mem_filter.mpr ⟨haStar_mem, (htHit_spec aStar haStar_mem).2.2⟩
      have hSnew_A : (Snew : Set _) ⊆ A := by
        intro a ha
        have ha' := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
        rcases Finset.mem_union.mp ha'.1 with h1 | h2
        · exact (hfin.mem_toFinset.mp h1).1
        · exact ρ₀.aIn_subset h2
      have hSnew_disj_On : Disjoint Snew ρ₀.aOn := by
        rw [Finset.disjoint_left]
        intro a ha
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
      let aIn₁ : Finset (EuclideanSpace ℝ (Fin d)) := ρ₀.aIn \ Snew
      let aOn₁ : Finset (EuclideanSpace ℝ (Fin d)) := ρ₀.aOn ∪ Snew
      -- Every `a ∈ A \ aOn₁` maintains its exact initial sign at `tStar`!
      have hsign_pres : ∀ a ∈ A, a ∉ aOn₁ →
          (a ∈ ρ₀.aIn → eval a tStar > 0) ∧ (a ∉ ρ₀.aIn → eval a tStar < 0) := by
        intro a haA haNotOn₁
        have haNotOn₀ : a ∉ ρ₀.aOn := fun h ↦ haNotOn₁ (Finset.mem_union_left _ h)
        have haNotSnew : a ∉ Snew := fun h ↦ haNotOn₁ (Finset.mem_union_right _ h)
        have hnot_cross : ∀ t : ℝ, 0 < t → t ≤ tStar → eval a t ≠ 0 := by
          intro t ht0 htt hzero
          have ht1 : t ≤ 1 := le_trans htt htStar1
          have haBall : a ∈ Metric.closedBall p.1 R := by
            by_contra hnotB
            linarith [hfar a haA hnotB t ht0.le ht1]
          have haCand : a ∈ cand :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hfin.mem_toFinset.mpr ⟨haA, haBall⟩),
              haNotOn₀, t, ht0, ht1, hzero⟩
          have hle : tStar ≤ tHit a := haStar_min a haCand
          have ha0_ne : tangentAffine a p.1 - p.2 ≠ 0 := by
            by_cases haIn : a ∈ ρ₀.aIn
            · linarith [hpOpen.1 a haIn]
            · linarith [hpOpen.2.2 a haA haIn haNotOn₀]
          have hslope_ne : 2 * ⟪v.1, a⟫ - v.2 ≠ 0 := by
            intro h0; dsimp only [eval] at hzero; rw [h0, mul_zero, add_zero] at hzero
            exact ha0_ne hzero
          have ht_eq : tHit a = t := by
            dsimp only [tHit, eval] at hzero ⊢; field_simp [hslope_ne]; linarith
          have ht_eqStar : t = tStar := le_antisymm htt (ht_eq ▸ hle)
          rw [ht_eqStar] at hzero
          exact haNotSnew (Finset.mem_filter.mpr ⟨haCand, hzero⟩)
        constructor
        · intro haIn
          have h0 : 0 < eval a 0 := by dsimp only [eval]; linarith [hpOpen.1 a haIn]
          by_contra hle
          rw [not_lt] at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · let t₀ : ℝ := (tangentAffine a p.1 - p.2) /
                ((tangentAffine a p.1 - p.2) - eval a tStar) * tStar
            have hden : 0 < (tangentAffine a p.1 - p.2) - eval a tStar := by
              dsimp only [eval] at h0 ⊢; linarith
            have ht₀0 : 0 < t₀ := by
              dsimp only [t₀, eval] at h0 ⊢
              exact mul_pos (div_pos (by linarith) hden) htStar0
            have ht₀le : t₀ ≤ tStar := by
              dsimp only [t₀, eval] at h0 hlt ⊢
              have hdiv : (tangentAffine a p.1 - p.2) /
                  ((tangentAffine a p.1 - p.2) - eval a tStar) ≤ 1 :=
                (div_le_one hden).mpr (by linarith)
              nlinarith
            apply hnot_cross t₀ ht₀0 ht₀le
            dsimp only [eval, t₀] at hden ⊢
            field_simp [hden.ne']
            ring
          · exact hnot_cross tStar htStar0 (le_refl tStar) heq
        · intro haNotIn
          have h0 : eval a 0 < 0 := by
            dsimp only [eval]; linarith [hpOpen.2.2 a haA haNotIn haNotOn₀]
          by_contra hge
          rw [not_lt] at hge
          rcases lt_or_eq_of_le hge with hgt | heq
          · let t₀ : ℝ := -(tangentAffine a p.1 - p.2) /
                (eval a tStar - (tangentAffine a p.1 - p.2)) * tStar
            have hden : 0 < eval a tStar - (tangentAffine a p.1 - p.2) := by
              dsimp only [eval] at h0 ⊢; linarith
            have ht₀0 : 0 < t₀ := by
              dsimp only [t₀, eval] at h0 ⊢
              exact mul_pos (div_pos (by linarith) hden) htStar0
            have ht₀le : t₀ ≤ tStar := by
              dsimp only [t₀, eval] at h0 hgt ⊢
              have hdiv : -(tangentAffine a p.1 - p.2) /
                  (eval a tStar - (tangentAffine a p.1 - p.2)) ≤ 1 :=
                (div_le_one hden).mpr (by linarith)
              nlinarith
            apply hnot_cross t₀ ht₀0 ht₀le
            dsimp only [eval, t₀] at hden ⊢
            field_simp [hden.ne']
            ring
          · exact hnot_cross tStar htStar0 (le_refl tStar) heq.symm
      have hpStar_open : pStar ∈ arrOpenCell A aIn₁ aOn₁ := by
        rw [mem_arrOpenCell_iff]
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a haA ha1 ha2 ↦ ?_⟩
        · have ha' := Finset.mem_sdiff.mp ha
          have haNotOn₁ : a ∉ aOn₁ := by
            rw [Finset.mem_union, not_or]
            exact ⟨Finset.disjoint_left.mp ρ₀.disjoint_in_on ha'.1, ha'.2⟩
          have hpos := (hsign_pres a (ρ₀.aIn_subset ha'.1) haNotOn₁).1 ha'.1
          rw [← heval_eq a tStar] at hpos
          linarith
        · rcases Finset.mem_union.mp ha with haOn₀ | haSnew
          · have h0 : p.2 = tangentAffine a p.1 := hpOpen.2.1 a haOn₀
            have hne_b : a ≠ b := fun h ↦ hbNotOn (h ▸ haOn₀)
            have h1 : 2 * ⟪v.1, a⟫ - v.2 = 0 := by
              have := hv ⟨a, Finset.mem_insert_of_mem haOn₀⟩
              dsimp only [target] at this
              rw [ite_eq_right hne_b] at this
              exact this
            have hev := heval_eq a tStar
            dsimp only [eval, pStar] at hev ⊢
            rw [h1, mul_zero, add_zero] at hev
            linarith
          · have h0 : eval a tStar = 0 := (Finset.mem_filter.mp haSnew).2
            have hev := heval_eq a tStar
            linarith
        · have haNotIn₀ : a ∉ ρ₀.aIn := fun haIn₀ ↦
            ha1 (Finset.mem_sdiff.mpr ⟨haIn₀, fun h ↦ ha2 (Finset.mem_union_right _ h)⟩)
          have hneg := (hsign_pres a haA ha2).2 haNotIn₀
          rw [← heval_eq a tStar] at hneg
          linarith
      have haIn₁_A : (aIn₁ : Set _) ⊆ A :=
        (Finset.coe_subset.mpr Finset.sdiff_subset).trans ρ₀.aIn_subset
      have haOn₁_A : (aOn₁ : Set _) ⊆ A := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_union] at hx
        exact hx.elim (fun h ↦ ρ₀.aOn_subset h) (fun h ↦ hSnew_A h)
      have hdisj₁ : Disjoint aIn₁ aOn₁ :=
        Finset.disjoint_union_right.mpr ⟨ρ₀.disjoint_in_on.mono_left Finset.sdiff_subset,
          Finset.sdiff_disjoint⟩
      have hreal₁ : IsRealizedBySphere A aIn₁ aOn₁ :=
        (isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty haIn₁_A haOn₁_A
          (Or.inr ⟨aStar, Finset.mem_union_right _ haStar_Snew⟩)).mpr ⟨pStar, hpStar_open⟩
      let ρ₁ : Rhomboid A := ⟨aIn₁, aOn₁, haIn₁_A, haOn₁_A, hdisj₁, hreal₁⟩
      have hface : ρ₀.IsFace ρ₁ := by
        rw [Rhomboid.isFace_iff]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro a ha
        rcases Finset.mem_union.mp ha with haIn₀ | haOn₀
        · by_cases haS : a ∈ Snew
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ haS)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haIn₀, haS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ haOn₀)
      have hdim_gt : ρ₀.dim < ρ₁.dim := by
        rw [Rhomboid.dim_eq, Rhomboid.dim_eq]
        change ρ₀.aOn.card < (ρ₀.aOn ∪ Snew).card
        rw [Finset.card_union_of_disjoint hSnew_disj_On.symm]
        have hpos : 0 < Snew.card := Finset.card_pos.mpr ⟨aStar, haStar_Snew⟩
        omega
      obtain ⟨ρTop, hfaceTop, hdimTop⟩ := ih ρ₁ (by omega)
      exact ⟨ρTop, hface.trans hfaceTop, hdimTop⟩

/-- **Theorem 5 (`thm:orderk-vertices`, rhomboid form, `main.tex:642-665`)**:
For any `d ≥ 1`, locally finite `A ⊆ ℝ^d` in general position with `#A ≥ d + 1`, and `k ≥ 2`,
every vertex `Q` of `Del_k(A)` belongs to some `(d + 1)`-dimensional rhomboid `ρ ∈ Rho(A)` at
generation `g = k - #A_in(ρ) ≥ 2` (so `Q ∈ ρ.sliceVertices k` and `2 ≤ g ≤ d + 1`). -/
theorem thm_orderk_vertices_rhomboid {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    (hAcard : (d + 1 : ℕ∞) ≤ A.encard) {k : ℕ} (hk : 2 ≤ k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : IsOrderKVertex A k Q) :
    ∃ ρ : Rhomboid A, ρ.dim = d + 1 ∧ Q ∈ ρ.sliceVertices k ∧ 2 ≤ ρ.generation k := by
  obtain ⟨ρ₂, hdim₂, hU₂⟩ := exists_twoRhomboid_of_isOrderKVertex hA hgp hk hQ
  obtain ⟨ρTop, hface, hdimTop⟩ := ρ₂.exists_topRhomboid_isFace hA hgp hAcard
  have hface' := Rhomboid.isFace_iff.mp hface
  have hQcard : Q.card = k := (isOrderKVertex_iff.mp hQ).2.1
  refine ⟨ρTop, hdimTop, Rhomboid.mem_sliceVertices_iff.mpr ?_, ?_⟩
  · refine ⟨hface'.1.trans (hU₂ ▸ Finset.subset_union_left), hU₂ ▸ hface'.2, hQcard⟩
  · rw [Rhomboid.generation_eq]
    have hle : ρTop.aIn.card ≤ ρ₂.aIn.card := Finset.card_le_card hface'.1
    have hsum : ρ₂.aIn.card + 2 = k := by
      have := congrArg Finset.card hU₂
      rw [Finset.card_union_of_disjoint ρ₂.disjoint_in_on, hQcard] at this
      rw [Rhomboid.dim_eq] at hdim₂
      omega
    omega


end IdentifyingVertices

end Papers.arxiv_2011_03617
