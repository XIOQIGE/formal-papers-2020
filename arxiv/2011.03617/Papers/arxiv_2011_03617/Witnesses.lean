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

public import Papers.arxiv_2011_03617.Algorithm
public import Papers.arxiv_2011_03617.IntervalAlgorithm

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module constructs a concrete, non-degenerate `4`-point planar configuration
`witnessConfig4 = {(0, 0), (4, 0), (2, 3), (2, 1)} ⊂ ℝ²` and proves unconditionally (under
standard Lean axioms) that it simultaneously inhabits all standing and local hypotheses of the
headline theorems in `Papers.arxiv_2011_03617`:

* `IsLocallyFinite`, `InGeneralPosition` (both affine and spherical), and `#A = 4 ≥ d + 1`;
* `IsOrderKVertex A 2 Q` with `A \ Q` nonempty (`thm_orderk_vertices_dCell`, `algOkDel2_correct`);
* `IsOrderKDCellOfGen A 2 1` (first-generation `2`-cell) and `IsOrderKDCellOfGen A 3 2`
  (second-generation `2`-cell) on the top-dimensional `3`-rhomboid
  `ρ = ({(2, 1)}, {(0,0), (4,0), (2,3)})`;
* `IsRadiusUpperBound` and circumcenter general position (`∀ a ∈ A_on(ρ), dist(a, c_a) ≠ R_a`) on
  both the acute `3`-rhomboid `({(2, 1)}, {(0,0),(4,0),(2,3)})` (all weights positive) and the
  obtuse `3`-rhomboid `(∅, {(0,0),(4,0),(2,1)})` (mixed positive and negative weights, giving a
  proper nonempty `A_I = {(0,0), (4,0)}`).
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

section Witnesses

/-- Non-degenerate `4`-point witness set `{(0, 0), (4, 0), (2, 3), (2, 1)} ⊂ ℝ²` (an acute outer
triangle with an interior fourth point, no 3 collinear, no 4 cocircular, and no right triangles
among the witnessed Delaunay triangles). -/
noncomputable def witnessConfig4 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(0 : ℝ), 0], !₂[(4 : ℝ), 0], !₂[(2 : ℝ), 3], !₂[(2 : ℝ), 1]}

private lemma witnessConfig4_card : witnessConfig4.card = 4 := by
  have h01 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[4, 0] := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num at this
  have h02 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 3] := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num at this
  have h03 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 1] := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num at this
  have h12 : (!₂[(4 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 3] := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num at this
  have h13 : (!₂[(4 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 1] := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num at this
  have h23 : (!₂[(2 : ℝ), 3] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 1] := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; norm_num at this
  dsimp only [witnessConfig4]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23]

/-- Helper: any triple `(a, b, c)` in `ℝ²` with nonzero `2 × 2` determinant is affinely
independent. -/
private lemma affineIndependent_triple_fin2 {a b c : EuclideanSpace ℝ (Fin 2)}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    AffineIndependent ℝ ((↑) : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) →
      EuclideanSpace ℝ (Fin 2)) := by
  have hab : a ≠ b := fun h ↦ hdet (by rw [h]; ring)
  have hac : a ≠ c := fun h ↦ hdet (by rw [h]; ring)
  have hbc : b ≠ c := fun h ↦ hdet (by rw [h]; ring)
  rw [affineIndependent_iff_of_fintype]
  intro w hwsum hwvsub
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
  let qa : T := ⟨a, by simp only [T, Finset.mem_insert, true_or]⟩
  let qb : T := ⟨b, by simp only [T, Finset.mem_insert, true_or, or_true]⟩
  let qc : T := ⟨c, by simp only [T, Finset.mem_insert, Finset.mem_singleton, or_true]⟩
  have hqab : qa ≠ qb := fun h ↦ hab (congrArg Subtype.val h)
  have hqac : qa ≠ qc := fun h ↦ hac (congrArg Subtype.val h)
  have hqbc : qb ≠ qc := fun h ↦ hbc (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset T) = {qa, qb, qc} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, qa, qb, qc]
    simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hx
  have hqa_not : qa ∉ ({qb, qc} : Finset T) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hqab, hqac⟩
  have h0 : w qa + w qb + w qc = 0 := by
    rw [huniv, Finset.sum_insert hqa_not, Finset.sum_pair hqbc] at hwsum
    linarith
  have h1 : w qb • (b - a) + w qc • (c - a) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum a] at hwvsub
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub] at hwvsub
    rw [huniv, Finset.sum_insert hqa_not, Finset.sum_pair hqbc] at hwvsub
    dsimp only [qa, qb, qc] at hwvsub
    rw [sub_self, smul_zero, zero_add] at hwvsub
    exact hwvsub
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h1
  have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply]
    at hc0 hc1
  have hwb : w qb = 0 := by
    have hmul : w qb * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      calc w qb * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
          = (w qb * (b 0 - a 0) + w qc * (c 0 - a 0)) * (c 1 - a 1) -
            (w qb * (b 1 - a 1) + w qc * (c 1 - a 1)) * (c 0 - a 0) := by ring
        _ = 0 * (c 1 - a 1) - 0 * (c 0 - a 0) := by rw [hc0, hc1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hwc : w qc = 0 := by
    have hmul : w qc * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      calc w qc * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
          = (w qb * (b 1 - a 1) + w qc * (c 1 - a 1)) * (b 0 - a 0) -
            (w qb * (b 0 - a 0) + w qc * (c 0 - a 0)) * (b 1 - a 1) := by ring
        _ = 0 * (b 0 - a 0) - 0 * (b 1 - a 1) := by rw [hc0, hc1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  intro ⟨x, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> linarith

/-- `witnessConfig4` is locally finite and in affine + spherical general position in `ℝ²`. -/
theorem inGeneralPosition_witnessConfig4 :
    IsLocallyFinite (witnessConfig4 : Set (EuclideanSpace ℝ (Fin 2))) ∧
    InGeneralPosition (witnessConfig4 : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[(4 : ℝ), 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 3]
  let p3 : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
  have h012 : AffineIndependent ℝ ((↑) : ({p0, p1, p2} : Finset _) → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_triple_fin2 (by norm_num [p0, p1, p2])
  have h013 : AffineIndependent ℝ ((↑) : ({p0, p1, p3} : Finset _) → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_triple_fin2 (by norm_num [p0, p1, p3])
  have h023 : AffineIndependent ℝ ((↑) : ({p0, p2, p3} : Finset _) → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_triple_fin2 (by norm_num [p0, p2, p3])
  have h123 : AffineIndependent ℝ ((↑) : ({p1, p2, p3} : Finset _) → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_triple_fin2 (by norm_num [p1, p2, p3])
  refine ⟨isLocallyFinite_finset witnessConfig4, inGeneralPosition_iff.mpr ⟨?_, ?_⟩⟩
  · intro B hBA hBcard
    have hW_eq : witnessConfig4 = {p0, p1, p2, p3} := rfl
    have hsub : B ⊆ {p0, p1, p2, p3} := fun x hx ↦ hW_eq ▸ Finset.mem_coe.mp (hBA hx)
    have hnot_all : ∃ q ∈ ({p0, p1, p2, p3} : Finset _), q ∉ B := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (hW_eq.symm ▸ hall : witnessConfig4 ⊆ B)
      rw [witnessConfig4_card] at hle; omega
    obtain ⟨q, hqW, hqNotB⟩ := hnot_all
    have hq_cases : q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hqW
    rcases hq_cases with rfl | rfl | rfl | rfl
    · have hBsub : B ⊆ {p1, p2, p3} := fun x hx ↦ by
        have hxW := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | h
        · exact absurd hx hqNotB
        · exact h
      exact affineIndependent_of_subset h123 hBsub
    · have hBsub : B ⊆ {p0, p2, p3} := fun x hx ↦ by
        have hxW := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | h
        · exact Or.inl rfl
        · exact absurd hx hqNotB
        · exact Or.inr h
      exact affineIndependent_of_subset h023 hBsub
    · have hBsub : B ⊆ {p0, p1, p3} := fun x hx ↦ by
        have hxW := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hx hqNotB
        · exact Or.inr (Or.inr h)
      exact affineIndependent_of_subset h013 hBsub
    · have hBsub : B ⊆ {p0, p1, p2} := fun x hx ↦ by
        have hxW := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
        rcases hxW with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hx hqNotB
      exact affineIndependent_of_subset h012 hBsub
  · rw [EuclideanSpace.inSphericalGeneralPosition_iff]
    intro T hTA hTc
    have hsub : T ⊆ witnessConfig4 := fun x hx ↦ Finset.mem_coe.mp (hTA hx)
    by_contra hgt
    rw [not_le] at hgt
    have hTeq : T = witnessConfig4 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [witnessConfig4_card]; omega)
    obtain ⟨c, r, hcr⟩ := hTc
    have hd_sq : ∀ x ∈ witnessConfig4, (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by
      intro x hx
      have h1 := hcr x (hTeq.symm ▸ hx)
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at h1
      have hsq : Real.sqrt ((dist (x 0) (c 0)) ^ 2 + (dist (x 1) (c 1)) ^ 2) ^ 2 = r ^ 2 := by
        rw [h1]
      rw [Real.sq_sqrt (by positivity), Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hsq
      exact hsq
    have h0 := hd_sq p0 (by simp [witnessConfig4, p0])
    have h1 := hd_sq p1 (by simp [witnessConfig4, p1])
    have h2 := hd_sq p2 (by simp [witnessConfig4, p2])
    have h3 := hd_sq p3 (by simp [witnessConfig4, p3])
    simp only [p0, p1, p2, p3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
    linarith

/-- Unconditional joint-hypothesis witness inhabiting the standing and local hypotheses of
`lem_xinxon`, `lem_identify_generation`, `thm_orderk_vertices_rhomboid`,
`thm_orderk_vertices_dCell`, `algOkDel2_correct`, `algOkDel2Repaired_correct`,
`lem_rhomboid_radius`, `lem_interval_vertex`, and `intervalAlgorithm_correct` simultaneously on
`witnessConfig4 ⊂ ℝ²` (including a proper-subset `A_I` obtuse rhomboid witnessing both signs of
barycentric circumcenter coordinates). -/
theorem joint_witness_all_headlines :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := witnessConfig4
    IsLocallyFinite A ∧ InGeneralPosition A ∧ (2 + 1 : ℕ∞) ≤ A.encard ∧
    (∃ (Q : Finset (EuclideanSpace ℝ (Fin 2))),
      IsOrderKVertex A 2 Q ∧ (A \ (Q : Set _)).Nonempty) ∧
    (∃ (ρ₁ ρ₂ : Rhomboid A)
      (hOnInd₁ : AffineIndependent ℝ ((↑) : ρ₁.aOn → EuclideanSpace ℝ (Fin 2)))
      (hOnInd₂ : AffineIndependent ℝ ((↑) : ρ₂.aOn → EuclideanSpace ℝ (Fin 2))),
      ρ₁.dim = 3 ∧ ρ₂.dim = 3 ∧
      IsFirstGenDCell A 2 (ρ₁.sliceVertices 2) ∧
      IsOrderKDCellOfGen A 3 2 (ρ₁.sliceVertices 3) ∧
      IsRadiusUpperBound A ρ₁ ∧ IsRadiusUpperBound A ρ₂ ∧
      (∀ (a : ρ₁.aOn) (hBane : (ρ₁.aOn.erase a.1).Nonempty),
        dist a.1
          (circumsphereOfFinset (ρ₁.aOn.erase a.1) hBane
            (affineIndependent_erase hOnInd₁ a.1)).center ≠
          (circumsphereOfFinset (ρ₁.aOn.erase a.1) hBane
            (affineIndependent_erase hOnInd₁ a.1)).radius) ∧
      (∀ (a : ρ₂.aOn) (hBane : (ρ₂.aOn.erase a.1).Nonempty),
        dist a.1
          (circumsphereOfFinset (ρ₂.aOn.erase a.1) hBane
            (affineIndependent_erase hOnInd₂ a.1)).center ≠
          (circumsphereOfFinset (ρ₂.aOn.erase a.1) hBane
            (affineIndependent_erase hOnInd₂ a.1)).radius)) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin 2)) := witnessConfig4
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[(4 : ℝ), 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 3]
  let p3 : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
  have h01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p0, p1] at this
  have h02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p0, p2] at this
  have h03 : p0 ≠ p3 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p0, p3] at this
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p1, p2] at this
  have h13 : p1 ≠ p3 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p1, p3] at this
  have h23 : p2 ≠ p3 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; norm_num [p2, p3] at this
  have ⟨hAlf, hgp⟩ := inGeneralPosition_witnessConfig4
  have hAenc : (2 + 1 : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, witnessConfig4_card]; norm_num
  -- Rhomboid 1: `ρ₁ = ({p3}, {p0, p1, p2})` realized by `⟨(2, 5/6), 13/6⟩`
  let c₁ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 5 / 6]
  have hreal₁ : IsRealizedBySphere A {p3} {p0, p1, p2} := by
    rw [isRealizedBySphere_iff]
    refine ⟨⟨c₁, 13 / 6⟩, isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by simpa [A, witnessConfig4] using hx
    rcases hx' with rfl | rfl | rfl | rfl
    · have hd : dist p0 c₁ = 13 / 6 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p0, c₁, Real.dist_eq]; norm_num
      simp only [Finset.mem_singleton, Finset.mem_insert, h03, h01, h02, true_or]
      rw [hd]; norm_num
    · have hd : dist p1 c₁ = 13 / 6 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p1, c₁, Real.dist_eq]; norm_num
      simp only [Finset.mem_singleton, Finset.mem_insert, h13, true_or, or_true]
      rw [hd]; norm_num
    · have hd : dist p2 c₁ = 13 / 6 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p2, c₁, Real.dist_eq]; norm_num
      simp only [Finset.mem_singleton, Finset.mem_insert, h23, or_true]
      rw [hd]; norm_num
    · have hd : dist p3 c₁ = 1 / 6 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p3, c₁, Real.dist_eq]; norm_num
      simp only [Finset.mem_singleton, Finset.mem_insert, h03.symm, h13.symm, h23.symm, or_self]
      rw [hd]; norm_num
  let ρ₁ : Rhomboid A :=
    ⟨{p3}, {p0, p1, p2}, by intro x hx; simp [A, witnessConfig4] at hx ⊢; tauto,
      by intro x hx; simp [A, witnessConfig4] at hx ⊢; tauto,
      by simp [h03.symm, h13.symm, h23.symm], hreal₁⟩
  -- Rhomboid 2: `ρ₂ = (∅, {p0, p1, p3})` realized by `⟨(2, -3/2), 5/2⟩`
  let c₂ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), -3 / 2]
  have hreal₂ : IsRealizedBySphere A ∅ {p0, p1, p3} := by
    rw [isRealizedBySphere_iff]
    refine ⟨⟨c₂, 5 / 2⟩, isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by simpa [A, witnessConfig4] using hx
    rcases hx' with rfl | rfl | rfl | rfl
    · have hd : dist p0 c₂ = 5 / 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p0, c₂, Real.dist_eq]; norm_num
      simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, true_or]
      rw [hd]; norm_num
    · have hd : dist p1 c₂ = 5 / 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p1, c₂, Real.dist_eq]; norm_num
      simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      rw [hd]; norm_num
    · have hd : dist p2 c₂ = 9 / 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p2, c₂, Real.dist_eq]; norm_num
      simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, h02.symm, h12.symm,
        h23, or_self]
      rw [hd]; norm_num
    · have hd : dist p3 c₂ = 5 / 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by norm_num)]
        simp [p3, c₂, Real.dist_eq]; norm_num
      simp only [Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, or_true]
      rw [hd]; norm_num
  let ρ₂ : Rhomboid A :=
    ⟨∅, {p0, p1, p3}, by simp,
      by intro x hx; simp [A, witnessConfig4] at hx ⊢; tauto,
      Finset.disjoint_empty_left _, hreal₂⟩
  have hdim₁ : ρ₁.dim = 3 := by
    rw [Rhomboid.dim_eq]; dsimp only [ρ₁]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hdim₂ : ρ₂.dim = 3 := by
    rw [Rhomboid.dim_eq]; dsimp only [ρ₂]
    rw [Finset.card_insert_of_notMem (by simp [h01, h03]), Finset.card_pair h13]
  have hQ_slice : ({p0, p3} : Finset _) ∈ ρ₁.sliceVertices 2 := by
    rw [Rhomboid.mem_sliceVertices_iff]
    exact ⟨by intro x hx; dsimp only [ρ₁] at hx; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢; exact Or.inr hx,
      by intro x hx; simp [ρ₁] at hx ⊢; tauto, Finset.card_pair h03⟩
  have hQ_vtx : IsOrderKVertex A 2 {p0, p3} :=
    ρ₁.isOrderKVertex_of_mem_sliceVertices (by norm_num) hAlf hgp hQ_slice
  have hQ_out : (A \ (({p0, p3} : Finset _) : Set _)).Nonempty :=
    ⟨p1, by simp [A, witnessConfig4, p1], by simp [h01.symm, h13]⟩
  have hfg₁ : IsFirstGenDCell A 2 (ρ₁.sliceVertices 2) := by
    rw [isFirstGenDCell_iff, isOrderKDCellOfGen_iff]
    exact ⟨ρ₁, hdim₁, le_refl 1, by norm_num, by simp [ρ₁], rfl⟩
  have hgen2₁ : IsOrderKDCellOfGen A 3 2 (ρ₁.sliceVertices 3) := by
    rw [isOrderKDCellOfGen_iff]
    exact ⟨ρ₁, hdim₁, by norm_num, le_refl 2, by simp [ρ₁], rfl⟩
  have hub₁ : IsRadiusUpperBound A ρ₁ := topRhomboid_isRadiusUpperBound hgp hdim₁
  have hub₂ : IsRadiusUpperBound A ρ₂ := topRhomboid_isRadiusUpperBound hgp hdim₂
  have hOnInd₁ : AffineIndependent ℝ ((↑) : ρ₁.aOn → EuclideanSpace ℝ (Fin 2)) :=
    hgp.affineIndependent ρ₁.aOn_subset (by rw [← Rhomboid.dim_eq]; omega)
  have hOnInd₂ : AffineIndependent ℝ ((↑) : ρ₂.aOn → EuclideanSpace ℝ (Fin 2)) :=
    hgp.affineIndependent ρ₂.aOn_subset (by rw [← Rhomboid.dim_eq]; omega)
  -- Helper: circumsphere of a pair `{u, v}` has center `(1/2)•(u+v)` and squared radius `‖u-v‖²/4`,
  -- so `dist w c_pair ≠ r_pair ↔ ⟪w - u, w - v⟫ ≠ 0` (non-right angle at `w`!)
  have hpair_nonright : ∀ {u v w : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
      (hBind : AffineIndependent ℝ ((↑) : ({u, v} : Finset _) → EuclideanSpace ℝ (Fin 2))),
      ⟪w - u, w - v⟫ ≠ 0 →
      dist w (circumsphereOfFinset ({u, v} : Finset _) ⟨u,
        Finset.mem_insert_self u {v}⟩ hBind).center ≠
        (circumsphereOfFinset ({u, v} : Finset _) ⟨u,
          Finset.mem_insert_self u {v}⟩ hBind).radius := by
    intro u v w huv hBind hinner hEq
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hm_span : m ∈ affineSpan ℝ (({u, v} : Finset _) : Set _) := by
      have hm_line : m = AffineMap.lineMap u v (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply_module]
        dsimp only [m]
        norm_num
      rw [hm_line, Finset.coe_pair]
      exact AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) u v
    have hmu : dist u m = dist u v / 2 := by
      rw [dist_eq_norm, dist_eq_norm, show u - m = (1 / 2 : ℝ) • (u - v) by dsimp only [m]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hmv : dist v m = dist u v / 2 := by
      rw [dist_eq_norm, dist_eq_norm, show v - m = -(1 / 2 : ℝ) • (u - v) by dsimp only [m]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hSp_eq : ⟨m, dist u v / 2⟩ =
        circumsphereOfFinset ({u, v} : Finset _) ⟨u, Finset.mem_insert_self u {v}⟩ hBind :=
      eq_circumsphereOfFinset _ hBind hm_span (fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact EuclideanGeometry.mem_sphere.mpr hmu
        · exact EuclideanGeometry.mem_sphere.mpr hmv)
    rw [← hSp_eq] at hEq
    have hsq : dist w m ^ 2 = (dist u v / 2) ^ 2 := by rw [hEq]
    have hdiff : dist w m ^ 2 - (dist u v / 2) ^ 2 = ⟪w - u, w - v⟫ := by
      rw [dist_eq_norm, dist_eq_norm,
        show w - m = (1 / 2 : ℝ) • ((w - u) + (w - v)) by dsimp only [m]; module,
        show u - v = (w - v) - (w - u) by abel,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, div_pow, div_pow,
        norm_add_sq_real (w - u) (w - v), norm_sub_sq_real (w - v) (w - u),
        real_inner_comm (w - v) (w - u)]
      ring
    exact hinner (by linarith)
  -- Helper to apply `hpair_nonright` when `B.erase a = {u, v}`
  have hcgp_of_triple : ∀ (B : Finset (EuclideanSpace ℝ (Fin 2))) (u v w : EuclideanSpace ℝ (Fin 2))
      (hBeq : B = {u, v, w}) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin 2))),
      ⟪u - v, u - w⟫ ≠ 0 → ⟪v - u, v - w⟫ ≠ 0 → ⟪w - u, w - v⟫ ≠ 0 →
      ∀ (a : B) (hBane : (B.erase a.1).Nonempty),
        dist a.1
          (circumsphereOfFinset (B.erase a.1) hBane (affineIndependent_erase hBind a.1)).center ≠
          (circumsphereOfFinset (B.erase a.1) hBane
            (affineIndependent_erase hBind a.1)).radius := by
    intro B u v w hBeq huv huw hvw hBind hi_u hi_v hi_w ⟨a, ha⟩ hBane
    have ha' : a = u ∨ a = v ∨ a = w := by rw [hBeq] at ha; simpa using ha
    have hBaind : AffineIndependent ℝ ((↑) : B.erase a → EuclideanSpace ℝ (Fin 2)) :=
      affineIndependent_erase hBind a
    rcases ha' with rfl | rfl | rfl
    · have hEr : B.erase a = {v, w} := by
        rw [hBeq]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨huw.symm, Or.inr (Or.inr rfl)⟩
      have hSp : circumsphereOfFinset (B.erase a) hBane hBaind =
          circumsphereOfFinset ({v, w} : Finset _) ⟨v, Finset.mem_insert_self v {w}⟩
            (hEr ▸ hBaind) := by
        exact eq_circumsphereOfFinset _ _
          (hEr ▸ (circumsphereOfFinset_spec hBane hBaind).1)
          (hEr ▸ (circumsphereOfFinset_spec hBane hBaind).2)
      rw [hSp]
      exact hpair_nonright hvw (hEr ▸ hBaind) hi_u
    · have hEr : B.erase a = {u, w} := by
        rw [hBeq]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨huv, Or.inl rfl⟩
          · exact ⟨hvw.symm, Or.inr (Or.inr rfl)⟩
      have hSp : circumsphereOfFinset (B.erase a) hBane hBaind =
          circumsphereOfFinset ({u, w} : Finset _) ⟨u, Finset.mem_insert_self u {w}⟩
            (hEr ▸ hBaind) := by
        exact eq_circumsphereOfFinset _ _
          (hEr ▸ (circumsphereOfFinset_spec hBane hBaind).1)
          (hEr ▸ (circumsphereOfFinset_spec hBane hBaind).2)
      rw [hSp]
      exact hpair_nonright huw (hEr ▸ hBaind) hi_v
    · have hEr : B.erase a = {u, v} := by
        rw [hBeq]; ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact ⟨huw, Or.inl rfl⟩
          · exact ⟨hvw, Or.inr (Or.inl rfl)⟩
      have hSp : circumsphereOfFinset (B.erase a) hBane hBaind =
          circumsphereOfFinset ({u, v} : Finset _) ⟨u, Finset.mem_insert_self u {v}⟩
            (hEr ▸ hBaind) := by
        exact eq_circumsphereOfFinset _ _
          (hEr ▸ (circumsphereOfFinset_spec hBane hBaind).1)
          (hEr ▸ (circumsphereOfFinset_spec hBane hBaind).2)
      rw [hSp]
      exact hpair_nonright huv (hEr ▸ hBaind) hi_w
  refine ⟨hAlf, hgp, hAenc, ⟨{p0, p3}, hQ_vtx, hQ_out⟩,
    ⟨ρ₁, ρ₂, hOnInd₁, hOnInd₂, hdim₁, hdim₂, hfg₁, hgen2₁, hub₁, hub₂, ?_, ?_⟩⟩
  · exact hcgp_of_triple ρ₁.aOn p0 p1 p2 rfl h01 h02 h12 hOnInd₁
      (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, p0, p1, p2,
        Fin.sum_univ_two])
      (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, p0, p1, p2,
        Fin.sum_univ_two]; norm_num)
      (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, p0, p1, p2,
        Fin.sum_univ_two]; norm_num)
  · exact hcgp_of_triple ρ₂.aOn p0 p1 p3 rfl h01 h03 h13 hOnInd₂
      (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, p0, p1, p3,
        Fin.sum_univ_two])
      (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, p0, p1, p3,
        Fin.sum_univ_two]; norm_num)
      (by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, p0, p1, p3,
        Fin.sum_univ_two]; norm_num)

end Witnesses

end Papers.arxiv_2011_03617
