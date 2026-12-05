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

public import Papers.arxiv_2011_03617.PowerDiagram

/-!
# Algorithm 1 (`alg:okdel2`) for Higher-Order Delaunay Mosaics

This module formalizes Section 4's **Algorithm 1 (`alg:okdel2`, `main.tex:670-748`)** from Herbert
Edelsbrunner and Georg Osang, *"A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha
Shapes"* (`arXiv:2011.03617`), together with exactness theorems for both the literal and repaired
algorithms and explicit counterexamples for the `d = 1` and `k = #A` boundary cases.

## Main definitions

* `IsWeightedDelaunayTriangulation`: geometric specification of an off-the-shelf weighted Delaunay
  triangulation black box coupled directly to `weightedVoronoiCell`, `barycenter`,
  `barycenterWeight`, and `AffineIndependent`.
* `AlgState`, `algInit`, `algProcessStep`, `algRun`, `algOkDel2`, `algOkDel2Repaired`: functional
  state-machine formalization of Algorithm 1 (`main.tex:718-746`) and its repaired variant.

## Main results

* `Rhomboid.isOrderKVertex_of_mem_sliceVertices`: every combinatorial vertex in a depth-`k` slice
  of a rhomboid is an order-`k` Delaunay vertex.
* `filter_firstGen_eq_firstGenDCells`: filtering a weighted Delaunay triangulation of `V(Del_j(A))`
  by `#(⋂ Vτ) = j - 1` produces the exact set of first-generation `d`-cells of `Del_j(A)`.
* `algOkDel2_correct`: exactness of literal Algorithm 1 (`main.tex:700-748`) for `d ≥ 2`, finite
  `A` in general position with `#A ≥ d + 1`, and `1 ≤ k < #A`.
* `algOkDel2Repaired_correct`: exactness of `algOkDel2Repaired` for all `d ≥ 1` and `1 ≤ k ≤ #A`.
* `counterexample_algOkDel2_dim_one`, `counterexample_algOkDel2_eq_card`: counterexamples showing
  literal `algOkDel2` misses vertices when `d = 1` or `k = #A`.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

/-! ### 2. Weighted Delaunay Triangulations and First-Generation Filtering -/

section WeightedDelaunay

variable {d : ℕ}

/-- Every combinatorial vertex `Q ∈ ρ.sliceVertices k` (`k ≥ 1`) of a rhomboid `ρ` in a locally
finite set `A ⊆ ℝ^d` in general position (`d ≥ 1`) is an order-`k` Delaunay vertex. -/
theorem Rhomboid.isOrderKVertex_of_mem_sliceVertices {A : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    {ρ : Rhomboid A} {k : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : Q ∈ ρ.sliceVertices k) :
    IsOrderKVertex A k Q := by
  have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQ
  have hxI : Q \ ρ.aIn ⊆ ρ.aOn := fun a ha ↦ by
    have ha' := Finset.mem_sdiff.mp ha
    exact (Finset.mem_union.mp (hQ'.2.1 ha'.1)).resolve_left ha'.2
  obtain ⟨v, hvIn, hvOn, _⟩ :=
    ρ.exists_face_of_partition hd hA hgp hxI (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  have hU : ρ.aIn ∪ (Q \ ρ.aIn) = Q := Finset.union_sdiff_of_subset hQ'.1
  rw [isOrderKVertex_iff]
  refine ⟨?_, hQ'.2.2, ?_⟩
  · rw [← hU, ← hvIn]; exact v.aIn_subset
  · rw [← hU, ← hvIn, ← hvOn]; exact v.realized

/-- Geometric specification of an off-the-shelf weighted Delaunay triangulation `D` for a finite
set of combinatorial vertices `V` weighted by `(barycenter, barycenterWeight)`:
1. Every output `d`-simplex `Vτ ∈ D` consists of `d + 1` affinely independent barycenters in `V`
   whose Laguerre weighted Voronoi cells share a common point `x ∈ ℝ^d`;
2. Every simplicial `d`-cell `Vσ ⊆ V` (`#Vσ = d + 1`, affinely independent barycenters, exact set
   of weighted Voronoi cells containing some vertex `x ∈ ℝ^d`) appears verbatim in `D`. -/
def IsWeightedDelaunayTriangulation (d : ℕ)
    (V : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (D : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))) : Prop :=
  (∀ Vτ ∈ D, Vτ ⊆ V ∧ Vτ.card = d + 1 ∧
      AffineIndependent ℝ (fun Q : Vτ ↦ barycenter Q.1) ∧
      ∃ x : EuclideanSpace ℝ (Fin d), ∀ Q : V, Q.1 ∈ Vτ →
        x ∈ weightedVoronoiCell (fun P : V ↦ barycenter P.1)
          (fun P : V ↦ barycenterWeight P.1) Q) ∧
  (∀ Vσ ⊆ V, Vσ.card = d + 1 →
      AffineIndependent ℝ (fun Q : Vσ ↦ barycenter Q.1) →
      (∃ x : EuclideanSpace ℝ (Fin d), ∀ Q : V, Q.1 ∈ Vσ ↔
        x ∈ weightedVoronoiCell (fun P : V ↦ barycenter P.1)
          (fun P : V ↦ barycenterWeight P.1) Q) →
      Vσ ∈ D)

/-- Characterization of `IsWeightedDelaunayTriangulation`. -/
theorem isWeightedDelaunayTriangulation_iff {d : ℕ}
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    {D : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))} :
    IsWeightedDelaunayTriangulation d V D ↔
      (∀ Vτ ∈ D, Vτ ⊆ V ∧ Vτ.card = d + 1 ∧
          AffineIndependent ℝ (fun Q : Vτ ↦ barycenter Q.1) ∧
          ∃ x : EuclideanSpace ℝ (Fin d), ∀ Q : V, Q.1 ∈ Vτ →
            x ∈ weightedVoronoiCell (fun P : V ↦ barycenter P.1)
              (fun P : V ↦ barycenterWeight P.1) Q) ∧
      (∀ Vσ ⊆ V, Vσ.card = d + 1 →
          AffineIndependent ℝ (fun Q : Vσ ↦ barycenter Q.1) →
          (∃ x : EuclideanSpace ℝ (Fin d), ∀ Q : V, Q.1 ∈ Vσ ↔
            x ∈ weightedVoronoiCell (fun P : V ↦ barycenter P.1)
              (fun P : V ↦ barycenterWeight P.1) Q) →
          Vσ ∈ D) :=
  Iff.rfl

/-- Every `d`-simplex `Vτ` in a weighted Delaunay triangulation of `V(Del_j(A))` (`d ≥ 1`, finite
`A` in general position, `1 ≤ j ≤ #A`) is contained in a `d`-cell of `Del_j(A)`. -/
theorem mem_weightedDelaunayTriangulation_subset_dCell
    {Af : Finset (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hgp : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin d)))) {j : ℕ} (hj1 : 1 ≤ j) (hjA : j ≤
      Af.card)
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hV : ∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) j Q)
    {D : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))}
    (hD : IsWeightedDelaunayTriangulation d V D)
    {Vτ : Finset (Finset (EuclideanSpace ℝ (Fin d)))} (hVτ : Vτ ∈ D) :
    ∃ Vσ, IsOrderKDCell (Af : Set (EuclideanSpace ℝ (Fin d))) j Vσ ∧ Vτ ⊆ Vσ := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := Af
  have hAlf : IsLocallyFinite A := isLocallyFinite_finset Af
  have hAcard : (j : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hjA
  obtain ⟨hVτ_sub, hVτ_card, hVτ_ind, x, hxW⟩ :=
    (isWeightedDelaunayTriangulation_iff.mp hD).1 Vτ hVτ
  -- Convert `x ∈ weightedVoronoiCell` into `x ∈ orderVoronoiDomain A Q` for every `Q ∈ Vτ`
  have hxDom : ∀ Q ∈ Vτ, x ∈ orderVoronoiDomain A Q := by
    intro Q hQ
    have hQV : Q ∈ V := hVτ_sub hQ
    have hQvtx : IsOrderKVertex A j Q := (hV Q).mp hQV
    have hx' := hxW ⟨Q, hQV⟩ hQ
    rw [← weightedVoronoiCell_barycenter_eq_orderVoronoiDomain hAlf hj1 hAcard
      (Q := ⟨Q, hQvtx⟩), mem_weightedVoronoiCell_iff]
    intro P
    have hPV : P.1 ∈ V := (hV P.1).mpr P.2
    exact mem_weightedVoronoiCell_iff.mp hx' ⟨P.1, hPV⟩
  -- Pick `Q₀ ∈ Vτ` and let `r = max_{q ∈ Q₀} dist x q`
  have hVτ_ne : Vτ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q₀, hQ₀⟩ := hVτ_ne
  have hQ₀_v := isOrderKVertex_iff.mp ((hV Q₀).mp (hVτ_sub hQ₀))
  have hQ₀_ne : Q₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨qMax, hqMax_mem, hqMax_eq⟩ := Finset.exists_mem_eq_sup' hQ₀_ne (fun q ↦ dist x q)
  let r : ℝ := dist x qMax
  have hr_nonneg : 0 ≤ r := dist_nonneg
  have hQ₀_le : ∀ q ∈ Q₀, dist x q ≤ r := fun q hq ↦ by
    dsimp only [r]; rw [← hqMax_eq]; exact Finset.le_sup' (fun a ↦ dist x a) hq
  -- Every `Q ∈ Vτ` has `∀ q ∈ Q, dist x q ≤ r` and `∀ b ∈ A \ Q, r ≤ dist x b`
  have hQ_le_r : ∀ Q ∈ Vτ, ∀ q ∈ Q, dist x q ≤ r := by
    intro Q hQ q hq
    by_cases hq₀ : q ∈ Q₀
    · exact hQ₀_le q hq₀
    · have hQ_v := isOrderKVertex_iff.mp ((hV Q).mp (hVτ_sub hQ))
      have hex_q₀ : ∃ a ∈ Q₀, a ∉ Q := by
        by_contra hall; push Not at hall
        exact hq₀ ((Finset.eq_of_subset_of_card_le hall (by omega)) ▸ hq)
      obtain ⟨a, haQ₀, haNotQ⟩ := hex_q₀
      exact le_trans (mem_orderVoronoiDomain_iff.mp (hxDom Q hQ) q hq a (hQ₀_v.1 haQ₀) haNotQ)
        (hQ₀_le a haQ₀)
  have hQ_ge_r : ∀ Q ∈ Vτ, ∀ b ∈ A, b ∉ Q → r ≤ dist x b := by
    intro Q hQ b hbA hbQ
    by_cases hqM : qMax ∈ Q
    · exact mem_orderVoronoiDomain_iff.mp (hxDom Q hQ) qMax hqM b hbA hbQ
    · have hQ_v := isOrderKVertex_iff.mp ((hV Q).mp (hVτ_sub hQ))
      have hex_q : ∃ a ∈ Q, a ∉ Q₀ := by
        by_contra hall; push Not at hall
        exact hqM ((Finset.eq_of_subset_of_card_le hall (by omega)) ▸ hqMax_mem)
      obtain ⟨a, haQ, haNotQ₀⟩ := hex_q
      have h1 : r ≤ dist x a :=
        mem_orderVoronoiDomain_iff.mp (hxDom Q₀ hQ₀) qMax hqMax_mem a (hQ_v.1 haQ) haNotQ₀
      have h2 : dist x a ≤ dist x b :=
        mem_orderVoronoiDomain_iff.mp (hxDom Q hQ) a haQ b hbA hbQ
      linarith
  -- Define `ρ` realized by `⟨x, r⟩`
  let aIn : Finset (EuclideanSpace ℝ (Fin d)) := Af.filter fun a ↦ dist x a < r
  let aOn : Finset (EuclideanSpace ℝ (Fin d)) := Af.filter fun a ↦ dist x a = r
  have haIn_A : (aIn : Set _) ⊆ A := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have haOn_A : (aOn : Set _) ⊆ A := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hdisj : Disjoint aIn aOn := by
    rw [Finset.disjoint_left]; intro a h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hreal : IsRealizedBySphere A aIn aOn := by
    rw [isRealizedBySphere_iff]
    refine ⟨⟨x, r⟩, isRealizingSphere_iff.mpr ⟨hr_nonneg, fun a haA ↦ ?_⟩⟩
    have haAf : a ∈ Af := Finset.mem_coe.mp haA
    simp only [aIn, aOn, Finset.mem_filter, haAf, true_and, dist_comm a x]
  let ρ : Rhomboid A := ⟨aIn, aOn, haIn_A, haOn_A, hdisj, hreal⟩
  have hVτ_slice : Vτ ⊆ ρ.sliceVertices j := by
    intro Q hQ
    have hQ_v := isOrderKVertex_iff.mp ((hV Q).mp (hVτ_sub hQ))
    rw [Rhomboid.mem_sliceVertices_iff]
    refine ⟨fun a ha ↦ ?_, fun q hq ↦ ?_, hQ_v.2.1⟩
    · have ha' := Finset.mem_filter.mp ha
      by_contra haQ
      linarith [hQ_ge_r Q hQ a (Finset.mem_coe.mpr ha'.1) haQ]
    · have hqAf : q ∈ Af := Finset.mem_coe.mp (hQ_v.1 hq)
      rcases lt_or_eq_of_le (hQ_le_r Q hQ q hq) with hlt | heq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqAf, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqAf, heq⟩)
  -- Show `1 ≤ j - #aIn < #aOn` and `ρ.dim = d + 1` via affine dimension of `barycenter '' Vτ`
  have hhas : ρ.HasSlice j := by
    have hQ₀s := Rhomboid.mem_sliceVertices_iff.mp (hVτ_slice hQ₀)
    have hle1 : ρ.aIn.card ≤ j := hQ₀s.2.2 ▸ Finset.card_le_card hQ₀s.1
    have hle2 : j ≤ ρ.aIn.card + ρ.aOn.card := by
      have := Finset.card_le_card hQ₀s.2.1
      rw [Finset.card_union_of_disjoint ρ.disjoint_in_on, hQ₀s.2.2] at this
      exact this
    exact Rhomboid.hasSlice_iff.mpr ⟨hle1, hle2⟩
  have hslice_ge2 : 2 ≤ (ρ.sliceVertices j).card := by
    calc 2 ≤ d + 1 := by omega
      _ = Vτ.card := hVτ_card.symm
      _ ≤ (ρ.sliceVertices j).card := Finset.card_le_card hVτ_slice
  rw [ρ.card_sliceVertices hhas, Rhomboid.dim_eq, Rhomboid.generation_eq] at hslice_ge2
  have hg_pos : 1 ≤ j - ρ.aIn.card := by
    by_contra h0
    have hEq : j - ρ.aIn.card = 0 := by omega
    rw [hEq, Nat.choose_zero_right] at hslice_ge2
    omega
  have hg_lt : j - ρ.aIn.card < ρ.aOn.card := by
    have hle : j - ρ.aIn.card ≤ ρ.aOn.card := by
      have := (Rhomboid.hasSlice_iff.mp hhas).2; omega
    by_contra hge
    have hEq : j - ρ.aIn.card = ρ.aOn.card := by omega
    rw [hEq, Nat.choose_self] at hslice_ge2
    omega
  have haOn_ne : ρ.aOn.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := haOn_ne
  -- Every difference `barycenter Q - barycenter Q₀` lies in `vectorSpan ℝ (ρ.aOn : Set _)`
  have hsub_span : ∀ Q ∈ Vτ,
      barycenter Q - barycenter Q₀ ∈ vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d))) := by
    intro Q hQ
    have hQ_s := Rhomboid.mem_sliceVertices_iff.mp (hVτ_slice hQ)
    have hQ₀_s := Rhomboid.mem_sliceVertices_iff.mp (hVτ_slice hQ₀)
    have hrepr : ∀ P : Finset (EuclideanSpace ℝ (Fin d)),
        ρ.aIn ⊆ P → P ⊆ ρ.aIn ∪ ρ.aOn → P.card = j →
        barycenter P - ((j : ℝ)⁻¹ • (∑ a ∈ ρ.aIn, a + ((j - ρ.aIn.card : ℕ) : ℝ) • a₀)) =
          (j : ℝ)⁻¹ • ∑ a ∈ P \ ρ.aIn, (a - a₀) := by
      intro P hP1 hP2 hPcard
      have hcard_diff : (P \ ρ.aIn).card = j - ρ.aIn.card := by
        rw [Finset.card_sdiff_of_subset hP1, hPcard]
      have hsumP : ∑ a ∈ P, a = ∑ a ∈ ρ.aIn, a + ∑ a ∈ P \ ρ.aIn, a := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP1]
      have hsub : ∑ a ∈ P \ ρ.aIn, (a - a₀) =
          ∑ a ∈ P \ ρ.aIn, a - ((j - ρ.aIn.card : ℕ) : ℝ) • a₀ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard_diff]
      have hbarP : barycenter P = (j : ℝ)⁻¹ • ∑ a ∈ P, a := by
        have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
        have h1 := card_smul_barycenter hPne
        rw [hPcard] at h1
        have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc barycenter P = (j : ℝ)⁻¹ • ((j : ℝ) • barycenter P) := by
              rw [smul_smul, inv_mul_cancel₀ hjne, one_smul]
          _ = (j : ℝ)⁻¹ • ∑ a ∈ P, a := by rw [h1]
      rw [hbarP, hsumP, hsub]
      module
    have h1 := hrepr Q hQ_s.1 hQ_s.2.1 hQ_s.2.2
    have h2 := hrepr Q₀ hQ₀_s.1 hQ₀_s.2.1 hQ₀_s.2.2
    have hdiff : barycenter Q - barycenter Q₀ =
        (j : ℝ)⁻¹ • ∑ a ∈ Q \ ρ.aIn, (a - a₀) -
          (j : ℝ)⁻¹ • ∑ a ∈ Q₀ \ ρ.aIn, (a - a₀) := by
      have := congrArg₂ (· - ·) h1 h2
      simpa only [sub_sub_sub_cancel_right] using this
    rw [hdiff]
    have hmem_part : ∀ P : Finset (EuclideanSpace ℝ (Fin d)),
        P ⊆ ρ.aIn ∪ ρ.aOn →
        (j : ℝ)⁻¹ • ∑ a ∈ P \ ρ.aIn, (a - a₀) ∈
          vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d))) := by
      intro P hP
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a ha ↦ ?_)
      have ha' := Finset.mem_sdiff.mp ha
      have haOn : a ∈ ρ.aOn := (Finset.mem_union.mp (hP ha'.1)).resolve_left ha'.2
      exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr haOn) (Finset.mem_coe.mpr ha₀)
    exact Submodule.sub_mem _ (hmem_part Q hQ_s.2.1) (hmem_part Q₀ hQ₀_s.2.1)
  -- `d ≤ finrank (vectorSpan ℝ ρ.aOn) ≤ #ρ.aOn - 1`, forcing `ρ.dim = d + 1`
  have hd_le_fr : d ≤ Module.finrank ℝ (vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d)))) := by
    let idx : {Q : Vτ // Q ≠ ⟨Q₀, hQ₀⟩} →
        vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d))) :=
      fun Q ↦ ⟨barycenter Q.1.1 - barycenter Q₀, hsub_span Q.1.1 Q.1.2⟩
    have hlin : LinearIndependent ℝ idx := by
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
        (fun Q : Vτ ↦ barycenter Q.1) ⟨Q₀, hQ₀⟩).mp hVτ_ind
      refine LinearIndependent.of_comp
        (vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d)))).subtype ?_
      exact hli
    have hcard_idx : Fintype.card {Q : Vτ // Q ≠ ⟨Q₀, hQ₀⟩} = d := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hVτ_card, Fintype.card_subtype_eq]
      omega
    simpa only [hcard_idx] using hlin.fintype_card_le_finrank
  have hfr_le :
      Module.finrank ℝ (vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ρ.aOn.card - 1 := by
    have hspan_eq : vectorSpan ℝ (ρ.aOn : Set (EuclideanSpace ℝ (Fin d))) =
        Submodule.span ℝ ((fun a ↦ a - a₀) '' ((ρ.aOn.erase a₀ : Finset _) : Set _)) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr ha₀)]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        by_cases hEq : a = a₀
        · subst hEq; simp
        · exact Submodule.subset_span ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hEq, ha⟩), rfl⟩
      · exact Submodule.span_mono fun _ ⟨a, ha, h⟩ ↦
          ⟨a, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp ha)), h⟩
    rw [hspan_eq]
    have hle := finrank_span_le_card (R := ℝ)
      ((fun a ↦ a - a₀) '' ((ρ.aOn.erase a₀ : Finset _) : Set _))
    have hcard_im : (((fun a ↦ a - a₀) '' ((ρ.aOn.erase a₀ : Finset _) : Set _))).toFinset.card ≤
        (ρ.aOn.erase a₀).card := by
      have hEq : (((fun a ↦ a - a₀) '' ((ρ.aOn.erase a₀ : Finset _) : Set _))).toFinset =
          (ρ.aOn.erase a₀).image (fun a ↦ a - a₀) := by
        ext z; simp [and_comm]
      rw [hEq]
      exact Finset.card_image_le
    rw [Finset.card_erase_of_mem ha₀] at hcard_im
    exact le_trans (by simpa [Set.toFinset_card] using hle) hcard_im
  have hdim_le : ρ.aOn.card ≤ d + 1 := by
    rw [← Rhomboid.dim_eq]; exact ρ.dim_le_add_one hgp
  have hdim_eq : ρ.dim = d + 1 := by rw [Rhomboid.dim_eq]; omega
  refine ⟨ρ.sliceVertices j, ?_, hVτ_slice⟩
  rw [isOrderKDCell_iff]
  refine ⟨j - ρ.aIn.card, ?_⟩
  rw [isOrderKDCellOfGen_iff]
  have hIn_le : ρ.aIn.card ≤ j := (Rhomboid.hasSlice_iff.mp hhas).1
  exact ⟨ρ, hdim_eq, hg_pos, by omega, by omega, rfl⟩

/-- Every first-generation `d`-cell of `Del_j(A)` (`d ≥ 1`, finite `A` in general position,
`1 ≤ j ≤ #A`) appears verbatim in every weighted Delaunay triangulation `D` of `V(Del_j(A))`. -/
theorem firstGenDCell_mem_weightedDelaunayTriangulation
    {Af : Finset (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hgp : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin d)))) {j : ℕ} (hj1 : 1 ≤ j) (hjA : j ≤
      Af.card)
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hV : ∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) j Q)
    {D : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))}
    (hD : IsWeightedDelaunayTriangulation d V D)
    {Vσ : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hfg : IsFirstGenDCell (Af : Set (EuclideanSpace ℝ (Fin d))) j Vσ) :
    Vσ ∈ D := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := Af
  have hAlf : IsLocallyFinite A := isLocallyFinite_finset Af
  have hAcard : (j : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hjA
  obtain ⟨ρ, hdim, _, _, hk, rfl⟩ := isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
  have hOn_card : ρ.aOn.card = d + 1 := by rwa [Rhomboid.dim_eq] at hdim
  have hhas : ρ.HasSlice j := Rhomboid.hasSlice_iff.mpr (by omega)
  have hsubV : ρ.sliceVertices j ⊆ V := fun Q hQ ↦
    (hV Q).mpr (ρ.isOrderKVertex_of_mem_sliceVertices hd hAlf hgp hQ)
  have hcard_slice : (ρ.sliceVertices j).card = d + 1 := by
    rw [ρ.card_sliceVertices hhas, hdim, Rhomboid.generation_eq,
      show j - ρ.aIn.card = 1 by omega, Nat.choose_one_right]
  -- Every `Q ∈ ρ.sliceVertices j` has `Q = insert a ρ.aIn` for a unique `a ∈ ρ.aOn`
  have hOn_ind : AffineIndependent ℝ ((↑) : ρ.aOn → EuclideanSpace ℝ (Fin d)) :=
    hgp.affineIndependent ρ.aOn_subset (by omega)
  have hbar_ind : AffineIndependent ℝ (fun Q : ρ.sliceVertices j ↦ barycenter Q.1) := by
    -- Relate `ρ.sliceVertices j` bijectively to `ρ.aOn` via `a ↦ insert a ρ.aIn`
    let e : ρ.aOn → ρ.sliceVertices j := fun a ↦
      ⟨insert a.1 ρ.aIn, Rhomboid.mem_sliceVertices_iff.mpr ⟨
        Finset.subset_insert a.1 ρ.aIn,
        Finset.insert_subset (Finset.mem_union_right _ a.2) Finset.subset_union_left,
        by
          have haNotIn : a.1 ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on a.2
          rw [Finset.card_insert_of_notMem haNotIn]; omega⟩⟩
    have he_bij : Function.Bijective e := by
      have hinj : Function.Injective e := by
        intro a₁ a₂ heq
        have hSet : insert a₁.1 ρ.aIn = insert a₂.1 ρ.aIn := congrArg Subtype.val heq
        have hmem : a₁.1 ∈ insert a₂.1 ρ.aIn := hSet ▸ Finset.mem_insert_self a₁.1 ρ.aIn
        have ha₁NotIn : a₁.1 ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on a₁.2
        exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right ha₁NotIn)
      refine ⟨hinj, (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, ?_⟩ |>.2⟩
      rw [Fintype.card_coe, Fintype.card_coe, hOn_card, hcard_slice]
    -- Show `barycenter (e a) = c₀ + (1/j) • a`, an injective affine map of `a`
    let c₀ : EuclideanSpace ℝ (Fin d) := (j : ℝ)⁻¹ • ∑ b ∈ ρ.aIn, b
    have hcomp : (fun Q : ρ.sliceVertices j ↦ barycenter Q.1) ∘ e =
        fun a : ρ.aOn ↦ c₀ + (j : ℝ)⁻¹ • a.1 := by
      funext a
      have haNotIn : a.1 ∉ ρ.aIn := Finset.disjoint_right.mp ρ.disjoint_in_on a.2
      have hcard_ins : (insert a.1 ρ.aIn).card = j := by
        rw [Finset.card_insert_of_notMem haNotIn]; exact hk
      have hbar_ins : barycenter (insert a.1 ρ.aIn) = (j : ℝ)⁻¹ • ∑ b ∈ insert a.1 ρ.aIn, b := by
        have h1 := card_smul_barycenter (Finset.insert_nonempty a.1 ρ.aIn)
        rw [hcard_ins] at h1
        have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc barycenter (insert a.1 ρ.aIn) =
          (j : ℝ)⁻¹ • ((j : ℝ) • barycenter (insert a.1 ρ.aIn)) :=
              by rw [smul_smul, inv_mul_cancel₀ hjne, one_smul]
          _ = (j : ℝ)⁻¹ • ∑ b ∈ insert a.1 ρ.aIn, b := by rw [h1]
      simp only [Function.comp_apply, e]
      rw [hbar_ins, Finset.sum_insert haNotIn]
      dsimp only [c₀]
      module
    have haff_ind : AffineIndependent ℝ (fun a : ρ.aOn ↦ c₀ + (j : ℝ)⁻¹ • a.1) := by
      rw [affineIndependent_iff_of_fintype]
      intro w hwsum hwvsub
      have hscale : ((j : ℝ)⁻¹) • Finset.univ.weightedVSub (fun a : ρ.aOn ↦ a.1) w = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum 0] at hwvsub ⊢
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hwvsub ⊢
        rw [Finset.smul_sum]
        have hrew : ∑ a : ρ.aOn, w a • (c₀ + (j : ℝ)⁻¹ • a.1) =
            (∑ a : ρ.aOn, w a) • c₀ + ∑ a : ρ.aOn, (j : ℝ)⁻¹ • (w a • a.1) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          module
        rw [hrew, hwsum, zero_smul, zero_add] at hwvsub
        exact hwvsub
      have hj_ne : (j : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      have hv0 : Finset.univ.weightedVSub (fun a : ρ.aOn ↦ a.1) w = 0 :=
        (smul_eq_zero.mp hscale).resolve_left hj_ne
      rw [affineIndependent_iff_of_fintype] at hOn_ind
      exact hOn_ind w hwsum hv0
    rw [← hcomp] at haff_ind
    exact (affineIndependent_equiv (Equiv.ofBijective e he_bij)).mp haff_ind
  -- Take `x = S.center` for any sphere realizing `ρ`; by Prop. 1, its Voronoi-incident set is `Vσ`
  obtain ⟨S, hS⟩ := isRealizedBySphere_iff.mp ρ.realized
  refine (isWeightedDelaunayTriangulation_iff.mp hD).2 (ρ.sliceVertices j) hsubV hcard_slice
    hbar_ind ⟨S.center, fun Q ↦ ?_⟩
  have hQvtx : IsOrderKVertex A j Q.1 := (hV Q.1).mp Q.2
  have hQcard : Q.1.card = j := (isOrderKVertex_iff.mp hQvtx).2.1
  have hEqCell : weightedVoronoiCell (fun P : V ↦ barycenter P.1)
      (fun P : V ↦ barycenterWeight P.1) Q = orderVoronoiDomain A Q.1 := by
    ext y
    rw [← weightedVoronoiCell_barycenter_eq_orderVoronoiDomain hAlf hj1 hAcard
      (Q := ⟨Q.1, hQvtx⟩), mem_weightedVoronoiCell_iff, mem_weightedVoronoiCell_iff]
    exact ⟨fun h P ↦ h ⟨P.1, (hV P.1).mpr P.2⟩, fun h P ↦ h ⟨P.1, (hV P.1).mp P.2⟩⟩
  rw [hEqCell]
  exact ρ.mem_sliceVertices_iff_mem_orderVoronoiDomain hS hhas
    (isOrderKVertex_iff.mp hQvtx).1 hQcard

/-- Filtering a weighted Delaunay triangulation `D` of `V(Del_j(A))` by `#(⋂ Vτ) = j - 1` produces
the exact set of first-generation `d`-cells of `Del_j(A)` (Algorithm 1, `main.tex:730-733`). -/
theorem filter_firstGen_eq_firstGenDCells
    {Af : Finset (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hgp : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin d)))) {j : ℕ} (hj1 : 1 ≤ j) (hjA : j ≤
      Af.card)
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
    (hV : ∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) j Q)
    {D : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))}
    (hD : IsWeightedDelaunayTriangulation d V D)
    {Vτ : Finset (Finset (EuclideanSpace ℝ (Fin d)))} :
    (Vτ ∈ D ∧ ∃ hne : Vτ.Nonempty, (Vτ.inf' hne id).card = j - 1) ↔
      IsFirstGenDCell (Af : Set (EuclideanSpace ℝ (Fin d))) j Vτ := by
  constructor
  · rintro ⟨hVτ, hne, hcard_inter⟩
    obtain ⟨Vσ, hσ, hsub⟩ :=
      mem_weightedDelaunayTriangulation_subset_dCell hd hgp hj1 hjA hV hD hVτ
    have hcard : Vτ.card = d + 1 := ((isWeightedDelaunayTriangulation_iff.mp hD).1 Vτ hVτ).2.1
    exact (isFirstGenDCell_iff_card_inter_eq hd hσ hsub hcard).mpr hcard_inter
  · intro hfg
    have hmem : Vτ ∈ D := firstGenDCell_mem_weightedDelaunayTriangulation hd hgp hj1 hjA hV hD hfg
    have hcard : Vτ.card = d + 1 := ((isWeightedDelaunayTriangulation_iff.mp hD).1 Vτ hmem).2.1
    have hne : Vτ.Nonempty := Finset.card_pos.mp (by omega)
    have hσ : IsOrderKDCell (Af : Set (EuclideanSpace ℝ (Fin d))) j Vτ := by
      rw [isOrderKDCell_iff]; exact ⟨1, isFirstGenDCell_iff.mp hfg⟩
    exact ⟨hmem, hne, (isFirstGenDCell_iff_card_inter_eq hd hσ Finset.Subset.rfl hcard).mp hfg⟩

end WeightedDelaunay

/-! ### 3. Algorithm 1 (`alg:okdel2`, `main.tex:700-748`) and Exactness Theorems -/

section Algorithm1

variable {d : ℕ}

/-- State of Algorithm 1 (`alg:okdel2`, `main.tex:718-746`), accumulating the combinatorial vertex
sets `verts m` and non-triangulated `d`-cell sets `cells m` for each order `m : ℕ`. -/
@[ext]
structure AlgState (d : ℕ) where
  /-- Accumulated combinatorial vertices `V(Del_m(A))` for each order `m`. -/
  verts : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d)))
  /-- Accumulated non-triangulated `d`-cells of `Del_m(A)` for each order `m`. -/
  cells : ℕ → Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))

/-- Initial state of Algorithm 1: `V(Del_1(A)) := { {a} | a ∈ A }`, all higher orders empty
(`main.tex:719`). -/
noncomputable def algInit (Af : Finset (EuclideanSpace ℝ (Fin d))) : AlgState d :=
  { verts := fun m ↦ if m = 1 then Af.image ({·}) else ∅
    cells := fun _ ↦ ∅ }

/-- One iteration `j` of Algorithm 1 (`main.tex:729-744`): given the weighted Delaunay
triangulation `D` of `st.verts j`, filter first-generation `d`-cells `Vτ` via
`#(⋂ Vτ) = j - 1`, recover `aIn = ⋂ Vτ` and `aOn = ⋃ Vτ \ aIn` via Lemma 2, and insert the
higher-generation slices `g ∈ {2, ..., d}` via Eq. (1). When `includeTopVertex = true`, also
insert the generation-`(d + 1)` bottom vertex `aIn ∪ aOn` into `verts (j + d)`. -/
noncomputable def algProcessStep (d : ℕ) (includeTopVertex : Bool) (j : ℕ)
    (D : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))) (st : AlgState d) : AlgState d :=
  let firstGen : Finset (Finset (Finset (EuclideanSpace ℝ (Fin d)))) :=
    D.filter fun Vτ ↦ if hne : Vτ.Nonempty then (Vτ.inf' hne id).card = j - 1 else False
  let sliceOf (Vτ : Finset (Finset (EuclideanSpace ℝ (Fin d)))) (g : ℕ) :
      Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    if hne : Vτ.Nonempty then
      let aIn := Vτ.inf' hne id
      let aOn := Vτ.biUnion id \ aIn
      (aOn.powersetCard g).image (fun R ↦ aIn ∪ R)
    else ∅
  { verts := fun m ↦
      st.verts m ∪
        firstGen.biUnion (fun Vτ ↦
          ((Finset.Icc 2 d).filter fun g ↦ j + g - 1 = m).biUnion (fun g ↦ sliceOf Vτ g) ∪
          if includeTopVertex ∧ j + d = m then sliceOf Vτ (d + 1) else ∅)
    cells := fun m ↦
      st.cells m ∪
        (if j = m then firstGen else ∅) ∪
        firstGen.biUnion (fun Vτ ↦
          ((Finset.Icc 2 d).filter fun g ↦ j + g - 1 = m).image (fun g ↦ sliceOf Vτ g)) }

/-- Execute `k` iterations `j = 1, ..., k` of Algorithm 1 using a weighted-Delaunay oracle. -/
noncomputable def algRun (d : ℕ) (includeTopVertex : Bool)
    (Af : Finset (EuclideanSpace ℝ (Fin d)))
    (oracle : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d))) →
      Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))) : ℕ → AlgState d
  | 0 => algInit Af
  | k + 1 =>
    let st := algRun d includeTopVertex Af oracle k
    algProcessStep d includeTopVertex (k + 1) (oracle (k + 1) (st.verts (k + 1))) st

/-- Literal Algorithm 1 (`alg:okdel2`, `main.tex:700-748`), running `for g from 2 to d`. -/
noncomputable def algOkDel2 (Af : Finset (EuclideanSpace ℝ (Fin d)))
    (oracle : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d))) →
      Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))) (k : ℕ) : AlgState d :=
  algRun d false Af oracle k

/-- Repaired Algorithm 1, which additionally inserts the generation-`(d + 1)` bottom vertex
`aIn ∪ aOn` into `verts (j + d)` so that `d = 1` and `k = #A` are handled without omission. -/
noncomputable def algOkDel2Repaired (Af : Finset (EuclideanSpace ℝ (Fin d)))
    (oracle : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d))) →
      Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))) (k : ℕ) : AlgState d :=
  algRun d true Af oracle k

/-- Shared loop-invariant lemma for `algRun`: after `n` iterations (`0 ≤ n ≤ k`), for every valid
oracle on orders `1..n`, every cell of order `m ≥ 1` whose anchor order `j = #aIn + 1` satisfies
`j ≤ n` is present in `cells m`, and every vertex reachable from an anchor order `j ≤ n` via
generation `g ∈ [2, d]` (or `g ∈ [2, d + 1]` when `includeTopVertex = true`) is present in
`verts m`. -/
private lemma algRun_invariant (includeTopVertex : Bool)
    {Af : Finset (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hgp : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin d))))
    (hGenVert : ∀ {m : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))},
      2 ≤ m → m ≤ Af.card →
      (includeTopVertex = true ∨ (2 ≤ d ∧ m < Af.card)) →
      IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) m Q →
      ∃ (ρ : Rhomboid (Af : Set (EuclideanSpace ℝ (Fin d)))) (g : ℕ),
        ρ.dim = d + 1 ∧ 2 ≤ g ∧ g ≤ (if includeTopVertex then d + 1 else d) ∧
        ρ.aIn.card + g = m ∧ Q ∈ ρ.sliceVertices m)
    {oracle : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d))) →
      Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))}
    {k : ℕ} (hkA : k ≤ Af.card) (hcond : includeTopVertex = true ∨ (2 ≤ d ∧ k < Af.card))
    (horacle : ∀ j V, 1 ≤ j → j ≤ k →
      (∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) j Q) →
      IsWeightedDelaunayTriangulation d V (oracle j V)) :
    ∀ n ≤ k,
      let st := algRun d includeTopVertex Af oracle n
      (∀ m, 1 ≤ m → m ≤ n + 1 → m ≤ k →
        ∀ Q, Q ∈ st.verts m ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) m Q) ∧
      (∀ m Q, Q ∈ st.verts m → IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) m Q) ∧
      (∀ m Vσ, Vσ ∈ st.cells m ↔
        ∃ (ρ : Rhomboid (Af : Set (EuclideanSpace ℝ (Fin d)))) (g : ℕ),
          ρ.dim = d + 1 ∧ 1 ≤ g ∧ g ≤ d ∧ ρ.aIn.card + 1 ≤ n ∧
          ρ.aIn.card + g = m ∧ Vσ = ρ.sliceVertices m) ∧
      (∀ m, 2 ≤ m → ∀ Q, Q ∈ st.verts m ↔
        ∃ (ρ : Rhomboid (Af : Set (EuclideanSpace ℝ (Fin d)))) (g : ℕ),
          ρ.dim = d + 1 ∧ 2 ≤ g ∧ g ≤ (if includeTopVertex then d + 1 else d) ∧
          ρ.aIn.card + 1 ≤ n ∧ ρ.aIn.card + g = m ∧ Q ∈ ρ.sliceVertices m) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := Af
  have hAlf : IsLocallyFinite A := isLocallyFinite_finset Af
  intro n
  induction n with
  | zero =>
    intro _
    dsimp only [algRun, algInit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm1 hmle _ Q
      have hm : m = 1 := by omega
      subst hm
      simp only [ite_true, Finset.mem_image, isOrderKVertex_one_iff hAlf, A, Finset.mem_coe]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, hEq.symm⟩, fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, hEq.symm⟩⟩
    · intro m Q hQ
      by_cases hm : m = 1
      · subst hm
        simp only [ite_true, Finset.mem_image] at hQ
        obtain ⟨a, ha, rfl⟩ := hQ
        exact (isOrderKVertex_one_iff hAlf).mpr ⟨a, Finset.mem_coe.mpr ha, rfl⟩
      · simp [hm] at hQ
    · intro m Vσ
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro ρ g _ _ _ hle
      omega
    · intro m hm2 Q
      have hm1 : m ≠ 1 := by omega
      simp only [ite_eq_right hm1, Finset.notMem_empty, false_iff, not_exists, not_and]
      intro ρ g _ _ _ hle
      omega
  | succ n ih =>
    intro hnk
    obtain ⟨ih_verts, ih_sound, ih_cells, ih_verts_ge2⟩ := ih (by omega)
    let st := algRun d includeTopVertex Af oracle n
    let j : ℕ := n + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le n)
    have hjk : j ≤ k := hnk
    have hjA : j ≤ Af.card := le_trans hjk hkA
    have hVj : ∀ Q, Q ∈ st.verts j ↔ IsOrderKVertex A j Q := ih_verts j hj1 (le_refl j) hjk
    have hD : IsWeightedDelaunayTriangulation d (st.verts j) (oracle j (st.verts j)) :=
      horacle j (st.verts j) hj1 hjk hVj
    have hfg_char : ∀ Vτ,
        Vτ ∈ (oracle j (st.verts j)).filter
          (fun Vτ ↦ if hne : Vτ.Nonempty then (Vτ.inf' hne id).card = j - 1 else False) ↔
        IsFirstGenDCell A j Vτ := fun Vτ ↦ by
      rw [Finset.mem_filter, ← filter_firstGen_eq_firstGenDCells hd hgp hj1 hjA hVj hD]
      by_cases hne : Vτ.Nonempty
      · simp [hne]
      · simp [hne]
    -- Helper: for a first-generation cell `Vτ = ρ.sliceVertices j`, `sliceOf Vτ g = ρ.sliceVertices
    -- (j + g - 1)`
    have hslice_eq : ∀ {Vτ : Finset (Finset (EuclideanSpace ℝ (Fin d)))} {ρ : Rhomboid A},
        ρ.dim = d + 1 → ρ.aIn.card + 1 = j → Vτ = ρ.sliceVertices j →
        ∀ g : ℕ, 1 ≤ g → g ≤ d + 1 →
        (if hne : Vτ.Nonempty then
          let aIn := Vτ.inf' hne id
          let aOn := Vτ.biUnion id \ aIn
          (aOn.powersetCard g).image (fun R ↦ aIn ∪ R)
        else ∅) = ρ.sliceVertices (ρ.aIn.card + g) := by
      intro Vτ ρ hdim hIn hEq g hg1 hgd1
      subst hEq
      have hOn_card : ρ.aOn.card = d + 1 := by rwa [Rhomboid.dim_eq] at hdim
      have hlt : ρ.aIn.card < j ∧ j < ρ.aIn.card + ρ.aOn.card := by omega
      obtain ⟨hne, hInter, hUnion, _⟩ := lem_xinxon (Or.inl hlt)
      rw [dite_eq_left hne]
      dsimp only
      rw [hInter, hUnion]
      ext Q
      simp only [Finset.mem_image, Finset.mem_powersetCard, Rhomboid.mem_sliceVertices_iff]
      constructor
      · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
        have hdisj : Disjoint ρ.aIn R := ρ.disjoint_in_on.mono_right hRsub
        exact ⟨Finset.subset_union_left, Finset.union_subset_union_right hRsub,
          by rw [Finset.card_union_of_disjoint hdisj, hRcard]⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨Q \ ρ.aIn, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset h1⟩
        · intro a ha
          have ha' := Finset.mem_sdiff.mp ha
          exact (Finset.mem_union.mp (h2 ha'.1)).resolve_left ha'.2
        · rw [Finset.card_sdiff_of_subset h1, h3]; omega
    -- First prove the `cells` and `verts (m ≥ 2)` exact invariants for `n + 1`
    have hcells_succ : ∀ m Vσ,
        Vσ ∈ (algRun d includeTopVertex Af oracle (n + 1)).cells m ↔
          ∃ (ρ : Rhomboid A) (g : ℕ),
            ρ.dim = d + 1 ∧ 1 ≤ g ∧ g ≤ d ∧ ρ.aIn.card + 1 ≤ n + 1 ∧
            ρ.aIn.card + g = m ∧ Vσ = ρ.sliceVertices m := by
      intro m Vσ
      change Vσ ∈ (algProcessStep d includeTopVertex j (oracle j (st.verts j)) st).cells m ↔ _
      dsimp only [algProcessStep]
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · rintro ((hprev | hgen1) | ⟨Vτ, hVτ, g, ⟨⟨hg2, hgd⟩, hgm⟩, hVσEq⟩)
        · obtain ⟨ρ, g, hdim, hg1, hgd, hle, hsum, rfl⟩ := (ih_cells m Vσ).mp hprev
          exact ⟨ρ, g, hdim, hg1, hgd, by omega, hsum, rfl⟩
        · by_cases hjm : j = m
          · rw [ite_eq_left hjm] at hgen1
            have hfg : IsFirstGenDCell A j Vσ := (hfg_char Vσ).mp hgen1
            obtain ⟨ρ, hdim, _, _, hIn, rfl⟩ :=
              isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
            exact ⟨ρ, 1, hdim, le_refl 1, hd, by omega, by omega, by rw [hjm]⟩
          · rw [ite_eq_right hjm] at hgen1
            exact absurd hgen1 (Finset.notMem_empty _)
        · have hfg : IsFirstGenDCell A j Vτ := (hfg_char Vτ).mp (Finset.mem_filter.mpr hVτ)
          obtain ⟨ρ, hdim, _, _, hIn, rfl⟩ := isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
          have hEq := hslice_eq hdim hIn rfl g (by omega) (by omega)
          rw [hEq] at hVσEq
          refine ⟨ρ, g, hdim, by omega, hgd, by omega, by omega, ?_⟩
          rw [← hVσEq, show ρ.aIn.card + g = m by omega]
      · rintro ⟨ρ, g, hdim, hg1, hgd, hle, hsum, rfl⟩
        by_cases hlt : ρ.aIn.card + 1 ≤ n
        · left; left
          exact (ih_cells m _).mpr ⟨ρ, g, hdim, hg1, hgd, hlt, hsum, rfl⟩
        · have hIn : ρ.aIn.card + 1 = j := by omega
          have hfg : IsFirstGenDCell A j (ρ.sliceVertices j) := by
            rw [isFirstGenDCell_iff, isOrderKDCellOfGen_iff]
            exact ⟨ρ, hdim, le_refl 1, hd, hIn, rfl⟩
          have hVτ_mem : ρ.sliceVertices j ∈ (oracle j (st.verts j)).filter
              (fun Vτ ↦ if hne : Vτ.Nonempty then (Vτ.inf' hne id).card = j - 1 else False) :=
            (hfg_char _).mpr hfg
          by_cases hg_eq1 : g = 1
          · subst hg_eq1
            have hjm : j = m := by omega
            left; right
            rw [ite_eq_left hjm, ← hjm]
            exact hVτ_mem
          · right
            refine ⟨ρ.sliceVertices j, Finset.mem_filter.mp hVτ_mem, g,
              ⟨⟨by omega, hgd⟩, by omega⟩, ?_⟩
            rw [hslice_eq hdim hIn rfl g (by omega) (by omega), hsum]
    have hverts_ge2_succ : ∀ m, 2 ≤ m → ∀ Q,
        Q ∈ (algRun d includeTopVertex Af oracle (n + 1)).verts m ↔
          ∃ (ρ : Rhomboid A) (g : ℕ),
            ρ.dim = d + 1 ∧ 2 ≤ g ∧ g ≤ (if includeTopVertex then d + 1 else d) ∧
            ρ.aIn.card + 1 ≤ n + 1 ∧ ρ.aIn.card + g = m ∧ Q ∈ ρ.sliceVertices m := by
      intro m hm2 Q
      change Q ∈ (algProcessStep d includeTopVertex j (oracle j (st.verts j)) st).verts m ↔ _
      dsimp only [algProcessStep]
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (hprev | ⟨Vτ, hVτ, ⟨g, ⟨⟨hg2, hgd⟩, hgm⟩, hQmem⟩ | htop⟩)
        · obtain ⟨ρ, g, hdim, hg2, hgle, hle, hsum, hQs⟩ := (ih_verts_ge2 m hm2 Q).mp hprev
          exact ⟨ρ, g, hdim, hg2, hgle, by omega, hsum, hQs⟩
        · have hfg : IsFirstGenDCell A j Vτ := (hfg_char Vτ).mp (Finset.mem_filter.mpr hVτ)
          obtain ⟨ρ, hdim, _, _, hIn, rfl⟩ := isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
          rw [hslice_eq hdim hIn rfl g (by omega) (by omega)] at hQmem
          have hsum : ρ.aIn.card + g = m := by omega
          refine ⟨ρ, g, hdim, hg2, ?_, by omega, hsum, hsum ▸ hQmem⟩
          cases includeTopVertex <;> simp <;> omega
        · by_cases htopC : includeTopVertex = true ∧ j + d = m
          · rw [ite_eq_left htopC] at htop
            have hfg : IsFirstGenDCell A j Vτ := (hfg_char Vτ).mp (Finset.mem_filter.mpr hVτ)
            obtain ⟨ρ, hdim, _, _, hIn, rfl⟩ :=
              isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
            rw [hslice_eq hdim hIn rfl (d + 1) (by omega) (le_refl _)] at htop
            have hsum : ρ.aIn.card + (d + 1) = m := by omega
            refine ⟨ρ, d + 1, hdim, by omega, ?_, by omega, hsum, hsum ▸ htop⟩
            simp [htopC.1]
          · rw [ite_eq_right htopC] at htop
            exact absurd htop (Finset.notMem_empty _)
      · rintro ⟨ρ, g, hdim, hg2, hgle, hle, hsum, hQs⟩
        by_cases hlt : ρ.aIn.card + 1 ≤ n
        · left
          exact (ih_verts_ge2 m hm2 Q).mpr ⟨ρ, g, hdim, hg2, hgle, hlt, hsum, hQs⟩
        · have hIn : ρ.aIn.card + 1 = j := by omega
          have hfg : IsFirstGenDCell A j (ρ.sliceVertices j) := by
            rw [isFirstGenDCell_iff, isOrderKDCellOfGen_iff]
            exact ⟨ρ, hdim, le_refl 1, hd, hIn, rfl⟩
          have hVτ_mem : ρ.sliceVertices j ∈ (oracle j (st.verts j)).filter
              (fun Vτ ↦ if hne : Vτ.Nonempty then (Vτ.inf' hne id).card = j - 1 else False) :=
            (hfg_char _).mpr hfg
          right
          refine ⟨ρ.sliceVertices j, Finset.mem_filter.mp hVτ_mem, ?_⟩
          by_cases hgd : g ≤ d
          · left
            refine ⟨g, ⟨⟨hg2, hgd⟩, by omega⟩, ?_⟩
            rw [hslice_eq hdim hIn rfl g (by omega) (by omega), hsum]
            exact hQs
          · right
            have hinc : includeTopVertex = true := by
              cases h : includeTopVertex
              · rw [h] at hgle; simp at hgle; omega
              · rfl
            have hg_eq : g = d + 1 := by rw [hinc] at hgle; simp at hgle; omega
            have hjm : j + d = m := by omega
            rw [ite_eq_left ⟨hinc, hjm⟩, hslice_eq hdim hIn rfl (d + 1) (by omega) (le_refl _),
              show ρ.aIn.card + (d + 1) = m by omega]
            exact hQs
    have hsound_succ : ∀ m Q,
        Q ∈ (algRun d includeTopVertex Af oracle (n + 1)).verts m → IsOrderKVertex A m Q := by
      intro m Q hQ
      by_cases hm2 : 2 ≤ m
      · obtain ⟨ρ, g, _, _, _, _, _, hQs⟩ := (hverts_ge2_succ m hm2 Q).mp hQ
        exact ρ.isOrderKVertex_of_mem_sliceVertices hd hAlf hgp hQs
      · change Q ∈ (algProcessStep d includeTopVertex j (oracle j (st.verts j)) st).verts m at hQ
        dsimp only [algProcessStep] at hQ
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc] at hQ
        rcases hQ with hprev | ⟨_, _, ⟨g, ⟨⟨hg2, _⟩, hgm⟩, _⟩ | htop⟩
        · exact ih_sound m Q hprev
        · omega
        · by_cases htopC : includeTopVertex = true ∧ j + d = m
          · omega
          · rw [ite_eq_right htopC] at htop; exact absurd htop (Finset.notMem_empty _)
    refine ⟨?_, hsound_succ, hcells_succ, hverts_ge2_succ⟩
    intro m hm1 hmle hmk Q
    constructor
    · exact hsound_succ m Q
    · intro hQvtx
      by_cases hm2 : 2 ≤ m
      · have hcond_m : includeTopVertex = true ∨ (2 ≤ d ∧ m < Af.card) := by
          rcases hcond with h | ⟨hd2, hlt⟩
          · exact Or.inl h
          · exact Or.inr ⟨hd2, by omega⟩
        obtain ⟨ρ, g, hdim, hg2, hgle, hsum, hQs⟩ :=
          hGenVert hm2 (le_trans hmk hkA) hcond_m hQvtx
        exact (hverts_ge2_succ m hm2 Q).mpr ⟨ρ, g, hdim, hg2, hgle, by omega, hsum, hQs⟩
      · have hm_eq1 : m = 1 := by omega
        subst hm_eq1
        have hprev : Q ∈ st.verts 1 := (ih_verts 1 (le_refl 1) (by omega) (by omega) Q).mpr hQvtx
        change Q ∈ (algProcessStep d includeTopVertex j (oracle j (st.verts j)) st).verts 1
        dsimp only [algProcessStep]
        exact Finset.mem_union_left _ hprev

/-- **Exactness of Algorithm 1 (`alg:okdel2`, `main.tex:700-748`)**:
For `d ≥ 2`, finite `Af ⊆ ℝ^d` in general position with `d + 1 ≤ #Af`, `1 ≤ k < #Af`, and any
valid weighted Delaunay triangulation oracle, `algOkDel2 Af oracle k` returns the exact vertex
set `V(Del_k(A))` and exact (non-triangulated) `d`-cell set of `Del_k(A)`. -/
theorem algOkDel2_correct {Af : Finset (EuclideanSpace ℝ (Fin d))} (hd : 2 ≤ d)
    (hgp : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin d)))) (hAcard : d + 1 ≤ Af.card)
    {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < Af.card)
    {oracle : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d))) →
      Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))}
    (horacle : ∀ j V, 1 ≤ j → j ≤ k →
      (∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) j Q) →
      IsWeightedDelaunayTriangulation d V (oracle j V)) :
    (∀ Q, Q ∈ (algOkDel2 Af oracle k).verts k ↔
      IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) k Q) ∧
    (∀ Vσ, Vσ ∈ (algOkDel2 Af oracle k).cells k ↔
      IsOrderKDCell (Af : Set (EuclideanSpace ℝ (Fin d))) k Vσ) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := Af
  have hAlf : IsLocallyFinite A := isLocallyFinite_finset Af
  have hAenc : (d + 1 : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hAcard
  have hGenVert : ∀ {m : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))},
      2 ≤ m → m ≤ Af.card →
      (false = true ∨ (2 ≤ d ∧ m < Af.card)) →
      IsOrderKVertex A m Q →
      ∃ (ρ : Rhomboid A) (g : ℕ),
        ρ.dim = d + 1 ∧ 2 ≤ g ∧ g ≤ (if false then d + 1 else d) ∧
        ρ.aIn.card + g = m ∧ Q ∈ ρ.sliceVertices m := by
    intro m Q hm2 _ hcond hQvtx
    have hmlt : m < Af.card := hcond.resolve_left Bool.false_ne_true |>.2
    have hQsub : Q ⊆ Af := fun a ha ↦ Finset.mem_coe.mp ((isOrderKVertex_iff.mp hQvtx).1 ha)
    have hQcard : Q.card = m := (isOrderKVertex_iff.mp hQvtx).2.1
    have hOut : (A \ (Q : Set _)).Nonempty := by
      have hne : (Af \ Q).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQsub, hQcard]; omega
      obtain ⟨b, hb⟩ := hne
      have hb' := Finset.mem_sdiff.mp hb
      exact ⟨b, Finset.mem_coe.mpr hb'.1, hb'.2⟩
    obtain ⟨g, V, hg2, hcell, hQV⟩ :=
      thm_orderk_vertices_dCell hd hAlf hgp hAenc hm2 hQvtx hOut
    obtain ⟨ρ, hdim, _, hgd, hsum, rfl⟩ := isOrderKDCellOfGen_iff.mp hcell
    exact ⟨ρ, g, hdim, hg2, by simpa using hgd, hsum, hQV⟩
  have hinv := algRun_invariant false (by omega) hgp hGenVert (le_of_lt hklt)
    (Or.inr ⟨hd, hklt⟩) horacle k (le_refl k)
  refine ⟨hinv.1 k hk1 (by omega) (le_refl k), fun Vσ ↦ ?_⟩
  dsimp only [algOkDel2]
  rw [hinv.2.2.1 k Vσ, isOrderKDCell_iff]
  constructor
  · rintro ⟨ρ, g, hdim, hg1, hgd, _, hsum, rfl⟩
    exact ⟨g, isOrderKDCellOfGen_iff.mpr ⟨ρ, hdim, hg1, hgd, hsum, rfl⟩⟩
  · rintro ⟨g, hcell⟩
    obtain ⟨ρ, hdim, hg1, hgd, hsum, rfl⟩ := isOrderKDCellOfGen_iff.mp hcell
    exact ⟨ρ, g, hdim, hg1, hgd, by omega, hsum, rfl⟩

/-- **Exactness of Repaired Algorithm 1**:
Adding the generation-`(d + 1)` bottom vertex `aIn ∪ aOn` into `verts (j + d)` makes Algorithm 1
exact for ALL dimensions `d ≥ 1`, finite `Af ⊆ ℝ^d` in general position with `d + 1 ≤ #Af`, and
ALL orders `1 ≤ k ≤ #Af` (including `d = 1` and `k = #Af`). -/
theorem algOkDel2Repaired_correct {Af : Finset (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hgp : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin d)))) (hAcard : d + 1 ≤ Af.card)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ Af.card)
    {oracle : ℕ → Finset (Finset (EuclideanSpace ℝ (Fin d))) →
      Finset (Finset (Finset (EuclideanSpace ℝ (Fin d))))}
    (horacle : ∀ j V, 1 ≤ j → j ≤ k →
      (∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) j Q) →
      IsWeightedDelaunayTriangulation d V (oracle j V)) :
    (∀ Q, Q ∈ (algOkDel2Repaired Af oracle k).verts k ↔
      IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin d))) k Q) ∧
    (∀ Vσ, Vσ ∈ (algOkDel2Repaired Af oracle k).cells k ↔
      IsOrderKDCell (Af : Set (EuclideanSpace ℝ (Fin d))) k Vσ) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := Af
  have hAlf : IsLocallyFinite A := isLocallyFinite_finset Af
  have hAenc : (d + 1 : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hAcard
  have hGenVert : ∀ {m : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))},
      2 ≤ m → m ≤ Af.card →
      (true = true ∨ (2 ≤ d ∧ m < Af.card)) →
      IsOrderKVertex A m Q →
      ∃ (ρ : Rhomboid A) (g : ℕ),
        ρ.dim = d + 1 ∧ 2 ≤ g ∧ g ≤ (if true then d + 1 else d) ∧
        ρ.aIn.card + g = m ∧ Q ∈ ρ.sliceVertices m := by
    intro m Q hm2 _ _ hQvtx
    obtain ⟨ρ, hdim, hQslice, hgen⟩ := thm_orderk_vertices_rhomboid hAlf hgp hAenc hm2 hQvtx
    have hQ' := Rhomboid.mem_sliceVertices_iff.mp hQslice
    have hIn_le : ρ.aIn.card ≤ m := hQ'.2.2 ▸ Finset.card_le_card hQ'.1
    have hm_le : m ≤ ρ.aIn.card + ρ.aOn.card := by
      have := Finset.card_le_card hQ'.2.1
      rw [Finset.card_union_of_disjoint ρ.disjoint_in_on, hQ'.2.2] at this
      exact this
    rw [Rhomboid.dim_eq] at hdim
    rw [Rhomboid.generation_eq] at hgen
    exact ⟨ρ, m - ρ.aIn.card, by rwa [Rhomboid.dim_eq], hgen, by simp; omega, by omega, hQslice⟩
  have hinv := algRun_invariant true hd hgp hGenVert hkA (Or.inl rfl) horacle k (le_refl k)
  refine ⟨hinv.1 k hk1 (by omega) (le_refl k), fun Vσ ↦ ?_⟩
  dsimp only [algOkDel2Repaired]
  rw [hinv.2.2.1 k Vσ, isOrderKDCell_iff]
  constructor
  · rintro ⟨ρ, g, hdim, hg1, hgd, _, hsum, rfl⟩
    exact ⟨g, isOrderKDCellOfGen_iff.mpr ⟨ρ, hdim, hg1, hgd, hsum, rfl⟩⟩
  · rintro ⟨g, hcell⟩
    obtain ⟨ρ, hdim, hg1, hgd, hsum, rfl⟩ := isOrderKDCellOfGen_iff.mp hcell
    exact ⟨ρ, g, hdim, hg1, hgd, by omega, hsum, rfl⟩

/-- Counterexample showing literal `algOkDel2` (`for g from 2 to d`, `main.tex:737`) produces an
empty vertex set at order `k = 2` in dimension `d = 1` for EVERY input `Af` and EVERY oracle
(since `Finset.Icc 2 1 = ∅`), missing every order-`2` vertex of `Del_2(A)`. -/
theorem counterexample_algOkDel2_dim_one :
    ∃ (Af : Finset (EuclideanSpace ℝ (Fin 1))) (Q : Finset (EuclideanSpace ℝ (Fin 1))),
      InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin 1))) ∧
        IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin 1))) 2 Q ∧
      ∀ oracle, Q ∉ (algOkDel2 Af oracle 2).verts 2 := by
  classical
  obtain ⟨A, Q, hlf, hgp, hQvtx, _⟩ := counterexample_orderk_vertices_dim_one
  -- Use the concrete `3`-point set `{0, 1, 2} ⊂ ℝ¹` directly
  let a0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 0
  let a1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a2 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have h01 : a0 ≠ a1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [a0, a1] at this
  have h02 : a0 ≠ a2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [a0, a2] at this
  have h12 : a1 ≠ a2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [a1, a2] at this
  let Af : Finset (EuclideanSpace ℝ (Fin 1)) := {a0, a1, a2}
  let Q₀ : Finset (EuclideanSpace ℝ (Fin 1)) := {a0, a1}
  have hgp₀ : InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [inGeneralPosition_iff]
    refine ⟨fun B hBA hBcard ↦ ?_,
      EuclideanSpace.inSphericalGeneralPosition_iff.mpr fun T hTA hTc ↦ ?_⟩
    · by_cases h1 : B.card ≤ 1
      · have : Subsingleton B :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe]; exact h1)
        exact affineIndependent_of_subsingleton ℝ _
      · have hB2 : B.card = 2 := by omega
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB2
        rw [affineIndependent_iff_of_fintype]
        intro w hwsum hwvsub
        have huniv : (Finset.univ : Finset ({x, y} : Finset _)) =
            {⟨x, Finset.mem_insert_self _ _⟩, ⟨y,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} := by
          ext ⟨z, hz⟩; simp [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hpair_ne : (⟨x, Finset.mem_insert_self _ _⟩ : ({x, y} : Finset _)) ≠
            ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
          fun h ↦ hxy (congrArg Subtype.val h)
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum 0] at hwvsub
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hwvsub
        rw [huniv, Finset.sum_pair hpair_ne] at hwsum hwvsub
        have h0 : w ⟨x, Finset.mem_insert_self _ _⟩ • (x - y) = 0 := by
          have : w ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
              -w ⟨x, Finset.mem_insert_self _ _⟩ := by linarith
          rw [this, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hwvsub
          exact hwvsub
        have hwx : w ⟨x, Finset.mem_insert_self _ _⟩ = 0 :=
          (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hxy)
        intro ⟨z, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> linarith
    · obtain ⟨c, r, hcr⟩ := hTc
      have hsub : T ⊆ {c + EuclideanSpace.single 0 r, c - EuclideanSpace.single 0 r} := by
        intro x hx
        have hd := hcr x hx
        rw [EuclideanSpace.dist_eq] at hd
        simp only [Fin.sum_univ_one, Real.dist_eq, sq_abs] at hd
        have habs : |x 0 - c 0| = r := by
          rwa [Real.sqrt_sq_eq_abs] at hd
        rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
        · have heq : x = c + EuclideanSpace.single 0 r := by
            ext i; fin_cases i; simp; linarith
          rw [heq]; exact Finset.mem_insert_self _ _
        · have heq : x = c - EuclideanSpace.single 0 r := by
            ext i; fin_cases i; simp; linarith
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hQvtx₀ : IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin 1))) 2 Q₀ := by
    rw [isOrderKVertex_iff]
    refine ⟨by intro x hx; simp [Af, Q₀] at hx ⊢; tauto, Finset.card_pair h01, ?_⟩
    rw [isRealizedBySphere_iff]
    refine ⟨⟨EuclideanSpace.single 0 (1 / 2), 1⟩,
      isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x = a0 ∨ x = a1 ∨ x = a2 := by simpa [Af] using hx
    rcases hx' with rfl | rfl | rfl
    · have hd : dist a0 (EuclideanSpace.single 0 (1 / 2)) = 1 / 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a0, Real.dist_eq]
      simp only [Q₀, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, true_or]
      rw [hd]; norm_num
    · have hd : dist a1 (EuclideanSpace.single 0 (1 / 2)) = 1 / 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a1, Real.dist_eq, Real.sqrt_sq_eq_abs]; norm_num
      simp only [Q₀, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_true]
      rw [hd]; norm_num
    · have hd : dist a2 (EuclideanSpace.single 0 (1 / 2)) = 3 / 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a2, Real.dist_eq, Real.sqrt_sq_eq_abs]; norm_num
      simp only [Q₀, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, h02.symm,
        h12.symm, or_self]
      rw [hd]; norm_num
  refine ⟨Af, Q₀, hgp₀, hQvtx₀, fun oracle ↦ ?_⟩
  simp [algOkDel2, algRun, algProcessStep, algInit]

/-- Counterexample showing literal `algOkDel2` (`for g from 2 to d`, `main.tex:737`) misses the
order-`#A` vertex `A` on the `3`-point triangle `crescentWitness3 ⊂ ℝ²` for every valid oracle
(because every output `verts 3` element requires a `2`-cell of `Del_3(A)` of generation `2`,
which does not exist when `#A = 3`). -/
theorem counterexample_algOkDel2_eq_card :
    ∃ (Af : Finset (EuclideanSpace ℝ (Fin 2))),
      InGeneralPosition (Af : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin 2))) 3 Af ∧
      ∀ oracle,
        (∀ j V, 1 ≤ j → j ≤ 3 →
          (∀ Q, Q ∈ V ↔ IsOrderKVertex (Af : Set (EuclideanSpace ℝ (Fin 2))) j Q) →
          IsWeightedDelaunayTriangulation 2 V (oracle j V)) →
        Af ∉ (algOkDel2 Af oracle 3).verts 3 := by
  classical
  let Af : Finset (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.crescentWitness3
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Af
  have hcard : Af.card = 3 := EuclideanSpace.card_crescentWitness3
  have hCgp : EuclideanSpace.InCrescentGeneralPosition A :=
    (EuclideanSpace.isCrescentConfig_iff.mp EuclideanSpace.isCrescentConfig_crescentWitness3).1
  have hAenc : (2 + 1 : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]; norm_num
  have hgp : InGeneralPosition A :=
    (inGeneralPosition_iff_inCrescentGeneralPosition hAenc).mpr hCgp
  have hQvtx : IsOrderKVertex A 3 Af := by
    rw [isOrderKVertex_iff]
    refine ⟨Set.Subset.rfl, hcard, ?_⟩
    rw [isRealizedBySphere_iff]
    refine ⟨⟨0, 10⟩, isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x ∈ Af := Finset.mem_coe.mp hx
    have hlt : dist x 0 < 10 := by
      have hx'' : x ∈ EuclideanSpace.crescentWitness3 := hx'
      rw [EuclideanSpace.crescentWitness3_def] at hx''
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx''
      rcases hx'' with rfl | rfl | rfl <;>
      · rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        norm_num
    exact ⟨⟨fun _ ↦ hx', fun _ ↦ hlt⟩,
      ⟨fun h ↦ absurd h hlt.ne, fun h ↦ absurd h (Finset.notMem_empty _)⟩⟩
  refine ⟨Af, hgp, hQvtx, fun oracle horacle hmem ↦ ?_⟩
  -- Check `algRun` step by step: at `j = 1`, `g = 2` writes only to `verts 2`; at `j = 2`,
  -- any first-generation `2`-cell would need `#aIn = 1` and `#aOn = 3`, impossible since `#Af = 3`!
  have hno_fg2 : ∀ {V D}, (∀ Q, Q ∈ V ↔ IsOrderKVertex A 2 Q) →
      IsWeightedDelaunayTriangulation 2 V D →
      ∀ Vτ ∈ D, ¬ (∃ hne : Vτ.Nonempty, (Vτ.inf' hne id).card = 2 - 1) := by
    intro V D hV hD Vτ hVτ hfg'
    have hfg : IsFirstGenDCell A 2 Vτ :=
      (filter_firstGen_eq_firstGenDCells (by norm_num) hgp (by norm_num) (by omega) hV hD).mp
        ⟨hVτ, hfg'⟩
    obtain ⟨ρ, hdim, _, _, hIn, _⟩ := isOrderKDCellOfGen_iff.mp (isFirstGenDCell_iff.mp hfg)
    rw [Rhomboid.dim_eq] at hdim
    have hsub : ρ.aIn ∪ ρ.aOn ⊆ Af := fun x hx ↦
      Finset.mem_coe.mp ((Finset.mem_union.mp hx).elim (fun h ↦ ρ.aIn_subset h)
        (fun h ↦ ρ.aOn_subset h))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint ρ.disjoint_in_on, hdim, hcard] at hle
    omega
  -- Verify `algOkDel2 Af oracle 2` has exact `verts 2` using `algOkDel2_correct` (since `2 < 3 =
  -- #Af`)!
  have hcorr2 := algOkDel2_correct (Af := Af) (le_refl 2) hgp (by omega) (by norm_num)
    (by omega : 2 < Af.card) (fun j V hj1 hj2 hV ↦ horacle j V hj1 (by omega) hV)
  have hstep1_empty : (algRun 2 false Af oracle 1).verts 3 = ∅ := by
    ext Q
    simp only [algRun, algProcessStep, algInit, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_or]
    refine ⟨by simp, ?_⟩
    rintro ⟨_, _, ⟨g, ⟨⟨hg2, hgd⟩, hgm⟩, _⟩ | hfalse⟩
    · omega
    · simp at hfalse
  have hV1 : ∀ Q, Q ∈ (algRun 2 false Af oracle 0).verts 1 ↔ IsOrderKVertex A 1 Q := by
    intro Q
    simp only [algRun, algInit, ite_true, Finset.mem_image,
      isOrderKVertex_one_iff (isLocallyFinite_finset Af), A, Finset.mem_coe]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, hEq.symm⟩, fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, hEq.symm⟩⟩
  have hV2 : ∀ Q, Q ∈ (algRun 2 false Af oracle 1).verts 2 ↔ IsOrderKVertex A 2 Q := by
    -- `algRun 2 false Af oracle 1` and `algOkDel2 Af oracle 2` have the same `verts 2`!
    intro Q
    have hEq2 : (algOkDel2 Af oracle 2).verts 2 = (algRun 2 false Af oracle 1).verts 2 := by
      ext P
      simp only [algOkDel2, algRun, algProcessStep, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_Icc, Bool.false_eq_true, false_and, ite_false,
        Finset.union_empty, or_iff_left_iff_imp]
      rintro ⟨_, _, g, ⟨⟨hg2, _⟩, hgm⟩, _⟩
      omega
    rw [← hEq2]
    exact hcorr2.1 Q
  have hD2 : IsWeightedDelaunayTriangulation 2 ((algRun 2 false Af oracle 1).verts 2)
      (oracle 2 ((algRun 2 false Af oracle 1).verts 2)) :=
    horacle 2 _ (by norm_num) (by norm_num) hV2
  have hstep2_empty : (algRun 2 false Af oracle 2).verts 3 = ∅ := by
    ext Q
    simp only [Finset.notMem_empty]
    change Q ∈ (algProcessStep 2 false 2 (oracle 2 ((algRun 2 false Af oracle 1).verts 2))
      (algRun 2 false Af oracle 1)).verts 3 ↔ False
    dsimp only [algProcessStep]
    rw [hstep1_empty]
    simp only [Finset.empty_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_Icc, Bool.false_eq_true, false_and, ite_false, Finset.union_empty, iff_false,
      not_exists, not_and]
    rintro Vτ ⟨hVτ, hfg'⟩ _ _ _
    have hfg'' : ∃ hne : Vτ.Nonempty, (Vτ.inf' hne id).card = 2 - 1 := by
      split_ifs at hfg' with hne
      · exact ⟨hne, hfg'⟩
    exact absurd hfg'' (hno_fg2 hV2 hD2 Vτ hVτ)
  change Af ∈ (algProcessStep 2 false 3 (oracle 3 ((algRun 2 false Af oracle 2).verts 3))
    (algRun 2 false Af oracle 2)).verts 3 at hmem
  dsimp only [algProcessStep] at hmem
  rw [hstep2_empty] at hmem
  simp only [Finset.empty_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_Icc, Bool.false_eq_true, false_and, ite_false, Finset.union_empty] at hmem
  obtain ⟨_, _, g, ⟨⟨hg2, _⟩, hgm⟩, _⟩ := hmem
  omega

end Algorithm1

end Papers.arxiv_2011_03617
