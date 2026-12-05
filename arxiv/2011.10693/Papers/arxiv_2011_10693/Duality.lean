module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jordan Broussard, "Templates, Arrays, and Overlays", arXiv:2011.10693 (v1),
https://arxiv.org/abs/2011.10693v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2011_10693.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Pointwise Finiteness and Basis-Array Expansion

This module proves that for any overlay `B : Overlay F` over a field `F` and any initial conditions
layout `γ : Set (ℤ × ℤ)` (`IsInitialLayout B γ`), at every coordinate `(k, l) : ℤ × ℤ` only
finitely many basis arrays `basisArray B hγ p.1` (`p : γ`) have a nonzero entry at `(k, l)`.
Consequently, for any assignment `d : γ → F` of initial values, the pointwise linear combination
`basisSumArray B hγ d` is well-defined as a locally finite sum, is annihilated by `B`, agrees with
`B.extendLayout hγ d`, and expands every array annihilated by `B` in terms of its values on `γ`,
while the family `p ↦ basisArray B hγ p.1` is linearly independent over `F`.

The finiteness proof uses vector-space duality between `BiArray F` and finitely supported overlays
`Overlay F`: annihilation by `B` corresponds to vanishing on the subspace spanned by shifted copies
of `B`, and uniqueness of extension from `γ` forces those shifted overlays together with point
masses supported on `γ` to span `Overlay F`.

## Main declarations

* `Papers.arxiv_2011_10693.finite_basisArray_support`: for any initial conditions layout `γ` and
  cell `(k, l)`, `{p : γ | basisArray B hγ p.1 (k, l) ≠ 0}` is finite.
* `Papers.arxiv_2011_10693.finite_mul_basisArray_support`: for any coefficient family `a : γ → F`
  and cell `(k, l)`, `{p : γ | a p * basisArray B hγ p.1 (k, l) ≠ 0}` is finite.
* `Papers.arxiv_2011_10693.linearIndependent_basisArray`: linear independence of
  `fun p : γ ↦ basisArray B hγ p.1` over `F`.
* `Papers.arxiv_2011_10693.basisSumArray_on_layout`: restricting `basisSumArray B hγ d` to `γ`
  recovers `d`.
* `Papers.arxiv_2011_10693.apply_basisSumArray_of_finite`,
  `Papers.arxiv_2011_10693.eq_basisSumArray_of_finite`: annihilation and basis-expansion theorems
  under an explicit pointwise-finiteness hypothesis.
* `Papers.arxiv_2011_10693.apply_basisSumArray`,
  `Papers.arxiv_2011_10693.basisSumArray_eq_extendLayout`,
  `Papers.arxiv_2011_10693.eq_basisSumArray`: unconditional annihilation, extension-equivalence,
  and basis-expansion theorems for arbitrary initial conditions layouts.

## Source correspondence

* Theorem 5 (`Templates_Arrays_and_Overlays.tex:1269-1272`): `finite_basisArray_support`,
  `finite_mul_basisArray_support`.
* Lemma 7 (`Templates_Arrays_and_Overlays.tex:1320-1338`): `linearIndependent_basisArray`,
  `apply_basisSumArray_of_finite`, `eq_basisSumArray_of_finite`, `apply_basisSumArray`,
  `basisSumArray_on_layout`, `basisSumArray_eq_extendLayout`, `eq_basisSumArray`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_10693

section Duality

variable {F : Type*} [Field F]

private noncomputable def overlayPair (A : BiArray F) : Overlay F →ₗ[F] F where
  toFun w := ∑ q ∈ w.support, w q * A q
  map_add' w₁ w₂ := by
    change (w₁ + w₂).sum (fun q c ↦ c * A q) =
      w₁.sum (fun q c ↦ c * A q) + w₂.sum (fun q c ↦ c * A q)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' a w := by
    change (a • w).sum (fun q c ↦ c * A q) = a • w.sum (fun q c ↦ c * A q)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

private lemma overlayPair_single (A : BiArray F) (q : ℤ × ℤ) (c : F) :
    overlayPair A (Finsupp.single q c) = c * A q := by
  change (Finsupp.single q c).sum (fun p b ↦ b * A p) = c * A q
  exact Finsupp.sum_single_index (zero_mul _)

private lemma overlayPair_mapDomain {α : Type*} (A : BiArray F) (f : α → ℤ × ℤ) (w : α →₀ F) :
    overlayPair A (w.mapDomain f) = ∑ p ∈ w.support, w p * A (f p) := by
  change (w.mapDomain f).sum (fun q c ↦ c * A q) = w.sum (fun p c ↦ c * A (f p))
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma eq_overlayPair_of_dual (φ : Module.Dual F (Overlay F)) :
    φ = overlayPair (fun q ↦ φ (Finsupp.single q 1)) := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, overlayPair_single,
    one_mul]

private noncomputable def shiftedOverlay (B : Overlay F) (p : ℤ × ℤ) : Overlay F :=
  B.mapDomain (fun q ↦ (p.1 - q.1, p.2 - q.2))

private lemma overlayPair_shiftedOverlay (B : Overlay F) (A : BiArray F) (p : ℤ × ℤ) :
    overlayPair A (shiftedOverlay B p) = B.apply A p := by
  rw [shiftedOverlay, overlayPair_mapDomain, ← Overlay.apply_def]

private noncomputable def shiftedSpan (B : Overlay F) : Submodule F (Overlay F) :=
  Submodule.span F (Set.range (shiftedOverlay B))

private lemma shiftedSpan_le_ker_overlayPair_iff (B : Overlay F) (A : BiArray F) :
    shiftedSpan B ≤ LinearMap.ker (overlayPair A) ↔ B.apply A = 0 := by
  rw [shiftedSpan, Submodule.span_le, Set.range_subset_iff, funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [SetLike.mem_coe, LinearMap.mem_ker, overlayPair_shiftedOverlay, Pi.zero_apply]

private noncomputable def layoutFinsuppRange (γ : Set (ℤ × ℤ)) : Submodule F (Overlay F) :=
  LinearMap.range (Finsupp.lmapDomain F F (Subtype.val : γ → ℤ × ℤ))

private lemma shiftedSpan_sup_layoutFinsuppRange_eq_top (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) :
    shiftedSpan B ⊔ layoutFinsuppRange γ = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  let A : BiArray F := fun q ↦ φ (Finsupp.single q 1)
  have hφA : φ = overlayPair A := eq_overlayPair_of_dual φ
  have hvanish : ∀ z ∈ shiftedSpan B ⊔ layoutFinsuppRange γ, φ z = 0 := fun z hz ↦ by
    have hmem : φ z ∈ (⊥ : Submodule F F) := hφ_bot ▸ Submodule.mem_map_of_mem hz
    exact (Submodule.mem_bot F).mp hmem
  have hA_sol : B.apply A = 0 := by
    rw [← shiftedSpan_le_ker_overlayPair_iff]
    intro u hu
    rw [LinearMap.mem_ker, ← hφA]
    exact hvanish u (Submodule.mem_sup_left hu)
  have hA_layout : ∀ p : γ, A p.1 = 0 := fun p ↦ by
    have hsingle : Finsupp.single p.1 (1 : F) ∈ layoutFinsuppRange γ :=
      ⟨Finsupp.single p 1, by rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]⟩
    exact hvanish (Finsupp.single p.1 1) (Submodule.mem_sup_right hsingle)
  have hzero_sol : B.apply (0 : BiArray F) = 0 :=
    (Overlay.mem_solutionSpace_iff B 0).mp B.solutionSpace.zero_mem
  have hA_eq_zero : A = 0 :=
    ((isInitialLayout_def B γ).mp hγ 0).unique
      ⟨hA_sol, hA_layout⟩ ⟨hzero_sol, fun _ ↦ rfl⟩
  have hφ_zero : φ = 0 := by
    rw [hφA, hA_eq_zero]
    refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, overlayPair_single,
      Pi.zero_apply, mul_zero, LinearMap.zero_apply]
  exact hφ_ne hφ_zero

private lemma exists_layout_weights (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (k l : ℤ) :
    ∃ w : γ →₀ F, ∀ ⦃A : BiArray F⦄, B.apply A = 0 →
      A (k, l) = ∑ p ∈ w.support, w p * A p.1 := by
  have htop : Finsupp.single (k, l) (1 : F) ∈ shiftedSpan B ⊔ layoutFinsuppRange γ := by
    rw [shiftedSpan_sup_layoutFinsuppRange_eq_top B hγ]
    trivial
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, z, ⟨w, rfl⟩, heq⟩
  refine ⟨w, fun A hA ↦ ?_⟩
  have hu_zero : overlayPair A u = 0 :=
    (shiftedSpan_le_ker_overlayPair_iff B A).mpr hA hu
  have hpair := congrArg (overlayPair A) heq.symm
  rw [overlayPair_single, one_mul, map_add, hu_zero, zero_add] at hpair
  change A (k, l) = overlayPair A (w.mapDomain Subtype.val) at hpair
  rw [hpair, overlayPair_mapDomain]

/-- For any initial conditions layout `γ` of an overlay `B` over a field `F` and any cell
`(k, l) : ℤ × ℤ`, only finitely many points `p : γ` have a nonzero `(k, l)`-entry in the
corresponding basis array `basisArray B hγ p.1`. -/
theorem finite_basisArray_support (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (k l : ℤ) :
    {p : γ | basisArray B hγ p.1 (k, l) ≠ 0}.Finite := by
  classical
  obtain ⟨w, hw⟩ := exists_layout_weights B hγ k l
  have hval : ∀ q : γ, basisArray B hγ q.1 (k, l) = w q := fun q ↦ by
    rw [hw (apply_basisArray B hγ q.1)]
    have hsum :
        (∑ p ∈ w.support, w p * basisArray B hγ q.1 p.1) =
          ∑ p ∈ w.support, if p = q then w p else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [basisArray_apply_mem B hγ q.1 p.2]
      by_cases hpq : p = q
      · subst hpq; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right (Subtype.ext_iff.not.mp hpq), ite_eq_right hpq, mul_zero]
    rw [hsum, Finset.sum_ite_eq', Finsupp.if_mem_support]
  refine w.support.finite_toSet.subset fun q hq ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, ← hval q]
  exact hq

/-- For any initial conditions layout `γ` of an overlay `B` over a field `F`, any coefficient
family `a : γ → F`, and any cell `(k, l) : ℤ × ℤ`, only finitely many points `p : γ` contribute a
nonzero summand `a p * basisArray B hγ p.1 (k, l)`. -/
theorem finite_mul_basisArray_support (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (a : γ → F) (k l : ℤ) :
    {p : γ | a p * basisArray B hγ p.1 (k, l) ≠ 0}.Finite :=
  (finite_basisArray_support B hγ k l).subset fun _ hp ↦ right_ne_zero_of_mul hp

/-- On the initial conditions layout `γ`, the pointwise basis-array combination
`basisSumArray B hγ d` recovers the prescribed initial values `d`. -/
@[simp]
lemma basisSumArray_on_layout (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (d : γ → F) (p : γ) :
    basisSumArray B hγ d p.1 = d p := by
  rw [basisSumArray_def]
  dsimp only
  rw [finsum_eq_single _ p]
  · rw [basisArray_self B hγ p.2, mul_one]
  · intro q hqp
    have hne : p.1 ≠ q.1 := fun h ↦ hqp (Subtype.ext h.symm)
    rw [basisArray_of_ne B hγ q.1 p.2 hne, mul_zero]

/-- Assuming that at every cell `(r, c)` only finitely many basis arrays `basisArray B hγ p.1` are
nonzero, any pointwise combination `basisSumArray B hγ d` is annihilated by `B`. -/
theorem apply_basisSumArray_of_finite (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ)
    (hfin : ∀ r c : ℤ, {p : γ | basisArray B hγ p.1 (r, c) ≠ 0}.Finite) (d : γ → F) :
    B.apply (basisSumArray B hγ d) = 0 := by
  classical
  ext ⟨r, c⟩
  rw [Pi.zero_apply, Overlay.apply_def]
  have hU : (⋃ q ∈ (B.support : Set (ℤ × ℤ)),
      {p : γ | basisArray B hγ p.1 (r - q.1, c - q.2) ≠ 0}).Finite :=
    B.support.finite_toSet.biUnion fun q _ ↦ hfin (r - q.1) (c - q.2)
  let S : Finset γ := hU.toFinset
  have hterm : ∀ q ∈ B.support,
      basisSumArray B hγ d (r - q.1, c - q.2) =
        ∑ p ∈ S, d p * basisArray B hγ p.1 (r - q.1, c - q.2) := fun q hq ↦ by
    rw [basisSumArray_apply]
    refine finsum_eq_sum_of_support_subset _ fun p hp ↦ hU.mem_toFinset.mpr ?_
    exact Set.mem_biUnion hq (right_ne_zero_of_mul hp)
  have hrew :
      (∑ q ∈ B.support, B q * basisSumArray B hγ d (r - q.1, c - q.2)) =
        ∑ q ∈ B.support, ∑ p ∈ S, B q * (d p * basisArray B hγ p.1 (r - q.1, c - q.2)) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hterm q hq, Finset.mul_sum]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hfactor :
      (∑ q ∈ B.support, B q * (d p * basisArray B hγ p.1 (r - q.1, c - q.2))) =
        d p * B.apply (basisArray B hγ p.1) (r, c) := by
    rw [Overlay.apply_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfactor, apply_basisArray B hγ p.1, Pi.zero_apply, mul_zero]

/-- Assuming that at every cell `(r, c)` only finitely many basis arrays `basisArray B hγ p.1` are
nonzero, every array `A` annihilated by `B` equals the pointwise combination of basis arrays
weighted by the entries of `A` on `γ`. -/
theorem eq_basisSumArray_of_finite (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ)
    (hfin : ∀ r c : ℤ, {p : γ | basisArray B hγ p.1 (r, c) ≠ 0}.Finite)
    {A : BiArray F} (hA : B.apply A = 0) :
    A = basisSumArray B hγ (fun p ↦ A p.1) := by
  let g : γ → F := fun p ↦ A p.1
  exact ((isInitialLayout_def B γ).mp hγ g).unique
    ⟨hA, fun _ ↦ rfl⟩
    ⟨apply_basisSumArray_of_finite B hγ hfin g, basisSumArray_on_layout B hγ g⟩

/-- For any initial conditions layout `γ` of an overlay `B` over a field `F` and any initial
assignment `d : γ → F`, the pointwise combination `basisSumArray B hγ d` is annihilated by `B`. -/
theorem apply_basisSumArray (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (d : γ → F) :
    B.apply (basisSumArray B hγ d) = 0 :=
  apply_basisSumArray_of_finite B hγ (finite_basisArray_support B hγ) d

/-- For any initial conditions layout `γ` of an overlay `B` over a field `F` and any initial
assignment `d : γ → F`, the pointwise combination `basisSumArray B hγ d` coincides with the unique
extension `B.extendLayout hγ d`. -/
theorem basisSumArray_eq_extendLayout (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (d : γ → F) :
    basisSumArray B hγ d = B.extendLayout hγ d :=
  B.eq_extendLayout_of_eq_on hγ (apply_basisSumArray B hγ d) d (basisSumArray_on_layout B hγ d)

/-- The basis arrays `fun p : γ ↦ basisArray B hγ p.1` indexed by an initial conditions layout `γ`
are linearly independent over `F`. -/
theorem linearIndependent_basisArray (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) :
    LinearIndependent F (fun p : γ ↦ basisArray B hγ p.1) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg p hp ↦ ?_
  have heval := congrFun hg p.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsum :
      (∑ q ∈ s, g q * basisArray B hγ q.1 p.1) =
        ∑ q ∈ s, if q = p then g q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [basisArray_apply_mem B hγ q.1 p.2]
    by_cases hqp : q = p
    · subst hqp; simp
    · have hne : p.1 ≠ q.1 := fun h ↦ hqp (Subtype.ext h.symm)
      rw [ite_eq_right hne, mul_zero, ite_eq_right hqp]
  rw [hsum, Finset.sum_ite_eq', ite_eq_left hp] at heval
  exact heval

/-- Every array `A` annihilated by an overlay `B` over a field `F` equals the pointwise combination
of the basis arrays for any initial conditions layout `γ` weighted by the entries of `A` on `γ`. -/
theorem eq_basisSumArray (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) {A : BiArray F} (hA : B.apply A = 0) :
    A = basisSumArray B hγ (fun p ↦ A p.1) :=
  eq_basisSumArray_of_finite B hγ (finite_basisArray_support B hγ) hA

end Duality

end Papers.arxiv_2011_10693

end
