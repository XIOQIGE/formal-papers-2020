module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Spectra of locally
   matrix algebras", arXiv:2011.08264, https://arxiv.org/abs/2011.08264. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08264.CornerExtensions
public import Papers.arxiv_2011_08264.SaturatedClassification

import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
import PaperLib.RingTheory.SimpleRing.LocallyMatrix
import PaperLib.RingTheory.SimpleRing.LocallyMatrixInvariants
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Saturated Set Inclusion Trichotomy, Approximative Corners, and Embedding Refutation

This module formalizes Section 5 (`Embeddings of locally matrix algebras`) of Oksana Bezushchak,
*Spectra of locally matrix algebras* (`arXiv:2011.08264`), building on
`Papers.arxiv_2011_08264.SaturatedClassification` and
`Papers.arxiv_2011_08264.CornerExtensions`:

1. **Inclusion trichotomy for saturated sets** (`lem_II_3_1_new`): any
   two saturated subsets `S₁, S₂` of `TauCeti.Supernatural` are either disjoint or comparable
   under inclusion (`S₁ ∩ S₂ = ∅ ∨ S₁ ⊆ S₂ ∨ S₂ ⊆ S₁`).
2. **Locally matrix structure of approximative corners**
   (`isNonUnitalLocallyMatrix_of_isApproximativeCorner`): any approximative corner of a non-unital
   locally matrix `F`-algebra is itself non-unital locally matrix over `F`.
3. **Forward spectrum inclusion** (`lem_II_3_2_new_forward`, `\label{Lem_II.3.2_new}` `→`): if `B`
   embeds into `A` as an approximative corner, then `spec F B ⊆ spec F A` (valid for arbitrary
   associative `F`-algebras without locally matrix or countable-dimension hypotheses).
4. **Standard-Lean-axioms Case-2 refutation of `\label{Lem_II.3.2_new}`**
   (`not_exists_injective_finSuppMatrix_dyadic`, `standing_nonvacuity_lem_II_3_2_new`,
   `not_lem_II_3_2_new`): over any field `F`, the unital dyadic CAR algebra
   `A = Algebra.dyadicLocallyMatrixAlgebra F` and its infinite finitely supported matrix
   stabilization `B = Matrix.FinSuppMatrix ℕ A` are countable-dimensional locally matrix
   `F`-algebras with `spec F B = spec F A`, yet `B` admits no injective non-unital `F`-algebra
   homomorphism into `A`, refuting the converse implication of `\label{Lem_II.3.2_new}`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2011.08264`, Section 5):
  * `\label{Lem_II.3.1_new}` (`main.tex:451–461`) — `lem_II_3_1_new`.
  * Approximative corner locally matrix lemma (`main.tex:465`) —
    `isNonUnitalLocallyMatrix_of_isApproximativeCorner`.
  * `\label{Lem_II.3.2_new}` (`main.tex:469–478`) — `lem_II_3_2_new_forward` (`→` direction),
    `not_exists_injective_finSuppMatrix_dyadic`, `standing_nonvacuity_lem_II_3_2_new`,
    `not_lem_II_3_2_new` (`↔` refutation).

## Formalization Notes

* `\label{Lem_II.3.2_new}` (`main.tex:469`): the converse implication (`spec F B ⊆ spec F A`
  implies `B` embeds in `A` as an approximative corner for countable-dimensional locally matrix
  algebras `A, B`) is false in general. Over any field `F`, taking
  `A = Algebra.dyadicLocallyMatrixAlgebra F` and `B = Matrix.FinSuppMatrix ℕ A`, both algebras
  are countable-dimensional locally matrix with
  `spec F B = spec F A = satInftySet dyadicSupernatural`, but `A` is unital and carries a faithful
  normalized rank taking values in `[0, 1] ∩ ℚ`, so `A` cannot contain the infinite family of
  pairwise orthogonal mutually equivalent nonzero idempotents
  `Matrix.FinSuppMatrix.single k k 1` of `B`.
-/

public section

namespace Papers.arxiv_2011_08264

open scoped Matrix
open TauCeti (Supernatural)
open TauCeti.Supernatural

/-! ### 1. Inclusion Trichotomy for Saturated Sets -/

section SaturatedInclusion

private theorem satOpenSet_subset_satClosedSet (r : ℝ) (s : Supernatural) :
    satOpenSet r s ⊆ satClosedSet r s := by
  rintro t ⟨a, b, hb, hab, rfl⟩
  exact ⟨a, b, hb, hab.le, rfl⟩

private theorem satClosedSet_subset_satOpenSet_of_lt {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (s : Supernatural) : satClosedSet r₁ s ⊆ satOpenSet r₂ s := by
  rintro t ⟨a, b, hb, hab, rfl⟩
  have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
  exact ⟨a, b, hb, hab.trans_lt (mul_lt_mul_of_pos_right hr hb_pos), rfl⟩

private theorem subset_satInftySet_of_mem {S : Set Supernatural} (hS : IsSaturated S)
    {s : Supernatural} (hs : s ∈ S) : S ⊆ satInftySet s := fun t ht ↦
  mem_satInftySet_iff_rationallyConnected.mpr ((isSaturated_iff.mp hS).2.1 s hs t ht)

/-- Any two saturated sets of Steinitz numbers are either disjoint or comparable under
inclusion. -/
theorem lem_II_3_1_new {S₁ S₂ : Set Supernatural}
    (h₁ : IsSaturated S₁) (h₂ : IsSaturated S₂) :
    (S₁ ∩ S₂ = ∅) ∨ S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  by_cases hinter : (S₁ ∩ S₂).Nonempty
  · right
    rcases hinter with ⟨s, hs₁, hs₂⟩
    have hconn_nat : ∀ {S : Set Supernatural}, IsSaturated S → s ∈ S → s.IsNatural →
        ∀ t ∈ S, t.IsNatural := by
      intro S hS hs hs_nat t ht
      obtain ⟨a, b, _, hb, rfl⟩ :=
        rationallyConnected_iff_reduced.mp ((isSaturated_iff.mp hS).2.1 s hs t ht)
      exact (isNatural_ratMul_iff hb).mpr hs_nat
    have hconn_inf : ∀ {S : Set Supernatural}, IsSaturated S → s ∈ S → ¬ s.IsNatural →
        ∀ t ∈ S, ¬ t.IsNatural := by
      intro S hS hs hs_inf t ht
      obtain ⟨a, b, _, hb, rfl⟩ :=
        rationallyConnected_iff_reduced.mp ((isSaturated_iff.mp hS).2.1 s hs t ht)
      exact (isNatural_ratMul_iff hb).not.mpr hs_inf
    by_cases hs_nat : s.IsNatural
    · have hnat₁ : ∀ t ∈ S₁, t.IsNatural := hconn_nat h₁ hs₁ hs_nat
      have hnat₂ : ∀ t ∈ S₂, t.IsNatural := hconn_nat h₂ hs₂ hs_nat
      rcases lem_II_1_10_new h₁ hnat₁ with ⟨n₁, rfl⟩ | rfl
      · rcases lem_II_1_10_new h₂ hnat₂ with ⟨n₂, rfl⟩ | rfl
        · rcases le_total n₁ n₂ with hle | hle
          · left; rintro t ⟨k, hk, rfl⟩; exact ⟨k, hk.trans hle, rfl⟩
          · right; rintro t ⟨k, hk, rfl⟩; exact ⟨k, hk.trans hle, rfl⟩
        · left; rintro t ⟨k, _, rfl⟩; exact isNatural_ofNat k
      · rcases lem_II_1_10_new h₂ hnat₂ with ⟨n₂, rfl⟩ | rfl
        · right; rintro t ⟨k, _, rfl⟩; exact isNatural_ofNat k
        · left; exact Set.Subset.rfl
    · by_cases hinf₁ : IsInfiniteType S₁
      · right
        rw [lem_II_1_3_new_part2 h₁ hinf₁ s hs₁]
        exact subset_satInftySet_of_mem h₂ hs₂
      · by_cases hinf₂ : IsInfiniteType S₂
        · left
          rw [lem_II_1_3_new_part2 h₂ hinf₂ s hs₂]
          exact subset_satInftySet_of_mem h₁ hs₁
        · have hfin₁ : IsFiniteType S₁ := isFiniteType_iff_not_isInfiniteType.mpr hinf₁
          have hfin₂ : IsFiniteType S₂ := isFiniteType_iff_not_isInfiniteType.mpr hinf₂
          let r₁ : ℝ := satDensity S₁ s
          let r₂ : ℝ := satDensity S₂ s
          have hcls₁ : S₁ = satClosedSet r₁ s ∨ S₁ = satOpenSet r₁ s :=
            lem_II_1_9_new h₁ hfin₁ (hconn_inf h₁ hs₁ hs_nat) hs₁
          have hcls₂ : S₂ = satClosedSet r₂ s ∨ S₂ = satOpenSet r₂ s :=
            lem_II_1_9_new h₂ hfin₂ (hconn_inf h₂ hs₂ hs_nat) hs₂
          have hsub₁_closed : S₁ ⊆ satClosedSet r₁ s :=
            hcls₁.elim (fun h ↦ h.subset) fun h ↦ h ▸ satOpenSet_subset_satClosedSet r₁ s
          have hopen₁_sub : satOpenSet r₁ s ⊆ S₁ :=
            hcls₁.elim (fun h ↦ h ▸ satOpenSet_subset_satClosedSet r₁ s) fun h ↦ h.superset
          have hsub₂_closed : S₂ ⊆ satClosedSet r₂ s :=
            hcls₂.elim (fun h ↦ h.subset) fun h ↦ h ▸ satOpenSet_subset_satClosedSet r₂ s
          have hopen₂_sub : satOpenSet r₂ s ⊆ S₂ :=
            hcls₂.elim (fun h ↦ h ▸ satOpenSet_subset_satClosedSet r₂ s) fun h ↦ h.superset
          rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
          · left
            exact hsub₁_closed.trans
              ((satClosedSet_subset_satOpenSet_of_lt hlt s).trans hopen₂_sub)
          · rcases hcls₁ with h₁eq | h₁eq
            · rcases hcls₂ with h₂eq | h₂eq
              · left; rw [h₁eq, h₂eq, heq]
              · right; rw [h₁eq, h₂eq, heq]; exact satOpenSet_subset_satClosedSet r₂ s
            · left; rw [h₁eq, heq]; exact hopen₂_sub
          · right
            exact hsub₂_closed.trans
              ((satClosedSet_subset_satOpenSet_of_lt hgt s).trans hopen₁_sub)
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hinter

end SaturatedInclusion

/-! ### 2. Approximative Corners and Forward Spectrum Inclusion -/

section ApproximativeCorners

private noncomputable def nonUnitalAlgEquivOfBijective {F R S : Type*} [Monoid F]
    [NonUnitalNonAssocSemiring R] [DistribMulAction F R]
    [NonUnitalNonAssocSemiring S] [DistribMulAction F S]
    (f : R →ₙₐ[F] S) (hf : Function.Bijective f) : R ≃ₙₐ[F] S :=
  let e : R ≃ S := Equiv.ofBijective f hf
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := fun x y ↦ map_mul f x y
    map_add' := fun x y ↦ map_add f x y
    map_smul' := fun r x ↦ map_smul f r x }

private def cornerAlgEquivOfNonUnitalAlgEquiv {F R S : Type*} [Field F]
    [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R]
    [NonUnitalRing S] [Module F S] [IsScalarTower F S S] [SMulCommClass F S S]
    (e : R ≃ₙₐ[F] S) {p : R} (hp : IsIdempotentElem p) :
    have hpS : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
    hp.Corner ≃ₐ[F] hpS.Corner :=
  let hpS : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
  { toFun := fun x ↦ ⟨e x.1, (Subsemigroup.mem_corner_iff hpS).mpr
      ⟨by rw [← map_mul]; exact congrArg e (hp.mul_corner_val x),
       by rw [← map_mul]; exact congrArg e (hp.corner_val_mul x)⟩⟩
    invFun := fun y ↦ ⟨e.symm y.1, (Subsemigroup.mem_corner_iff hp).mpr
      ⟨e.injective (by
        change e (p * e.symm y.1) = e (e.symm y.1)
        have h1 : e (e.symm y.1) = y.1 := e.apply_symm_apply y.1
        rw [map_mul, h1]; exact hpS.mul_corner_val y),
       e.injective (by
        change e (e.symm y.1 * p) = e (e.symm y.1)
        have h1 : e (e.symm y.1) = y.1 := e.apply_symm_apply y.1
        rw [map_mul, h1]; exact hpS.corner_val_mul y)⟩⟩
    left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
    commutes' := fun r ↦ Subtype.ext (by
      change e (algebraMap F hp.Corner r).1 = (algebraMap F hpS.Corner r).1
      rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_algebraMap,
        map_smul]) }

private theorem spec_congr_nonUnitalAlgEquiv {F R S : Type*} [Field F]
    [NonUnitalRing R] [Module F R] [IsScalarTower F R R] [SMulCommClass F R R]
    [NonUnitalRing S] [Module F S] [IsScalarTower F S S] [SMulCommClass F S S]
    (e : R ≃ₙₐ[F] S) : spec F R = spec F S := by
  ext s
  simp only [mem_spec_iff]
  constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    have hpS : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
    refine ⟨e p, hpS, fun h ↦ hp0 (e.injective (h.trans (map_zero e).symm)), ?_⟩
    exact (steinitzNumber_congr_of_algEquiv (cornerAlgEquivOfNonUnitalAlgEquiv e hp)).symm
  · rintro ⟨q, hq, hq0, rfl⟩
    have hqR : IsIdempotentElem (e.symm q) := by rw [IsIdempotentElem, ← map_mul, hq.eq]
    refine ⟨e.symm q, hqR, fun h ↦ hq0 (e.symm.injective (h.trans (map_zero e.symm).symm)), ?_⟩
    exact (steinitzNumber_congr_of_algEquiv (cornerAlgEquivOfNonUnitalAlgEquiv e.symm hq)).symm

/-- Every approximative corner of a non-unital locally matrix `F`-algebra is itself a non-unital
locally matrix `F`-algebra. -/
theorem isNonUnitalLocallyMatrix_of_isApproximativeCorner {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hA : Algebra.IsNonUnitalLocallyMatrix F A)
    {C : NonUnitalSubalgebra F A} (hC : IsApproximativeCorner C) :
    Algebra.IsNonUnitalLocallyMatrix F C := by
  classical
  obtain ⟨e, he, he0, hmono, hcov⟩ := isApproximativeCorner_iff.mp hC
  have hmono_le : ∀ {i j : ℕ}, i ≤ j →
      (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e j) := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (hmono k)
  have hsub : ∀ i : ℕ, (Subsemigroup.corner (e i) : Set A) ⊆ C := fun i x hx ↦ by
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hidx_spec : ∀ x : C, ∃ i : ℕ, x.1 ∈ Subsemigroup.corner (e i) := fun x ↦ by
    have hx : x.1 ∈ (C : Set A) := x.2
    rw [hcov, Set.mem_iUnion] at hx
    exact hx
  choose idx hidx using hidx_spec
  intro S
  let N : ℕ := S.sup idx
  have hS_mem : ∀ x ∈ S, x.1 ∈ Subsemigroup.corner (e N) := fun x hx ↦
    hmono_le (Finset.le_sup hx) (hidx x)
  let E := (he N).Corner
  have hE : Algebra.IsLocallyMatrix F E := hA.isLocallyMatrix_corner (he N) (he0 N)
  let S' : Finset E := S.attach.image fun x ↦ ⟨x.1.1, hS_mem x.1 x.2⟩
  obtain ⟨n, hn, B, hS'B, ⟨φ⟩⟩ := hE S'
  let incl : E →ₙₐ[F] C :=
    { toFun := fun y ↦ ⟨y.1, hsub N y.2⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hincl_inj : Function.Injective incl := fun x y hxy ↦
    Subtype.ext (congrArg (fun z : C ↦ z.1) hxy)
  let B_nu : NonUnitalSubalgebra F E := B.toNonUnitalSubalgebra
  let φ_nu : B_nu ≃ₙₐ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun x ↦ φ ⟨x.1, x.2⟩
      invFun := fun M ↦ ⟨(φ.symm M).1, (φ.symm M).2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun M ↦ φ.apply_symm_apply M
      map_mul' := fun x y ↦ φ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_add' := fun x y ↦ φ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun r x ↦ map_smul φ r ⟨x.1, x.2⟩ }
  let g : B_nu →ₙₐ[F] B_nu.map incl :=
    { toFun := fun x ↦ ⟨incl x.1, x.1, x.2, rfl⟩
      map_zero' := Subtype.ext (map_zero incl)
      map_add' := fun x y ↦ Subtype.ext (map_add incl x.1 y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul incl x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul incl r x.1) }
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hincl_inj (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  let eqv := nonUnitalAlgEquivOfBijective g hbij
  refine ⟨n, hn, B_nu.map incl, fun x hx ↦ ?_, ⟨eqv.symm.trans φ_nu⟩⟩
  have hxS : x ∈ S := Finset.mem_coe.mp hx
  let y : E := ⟨x.1, hS_mem x hxS⟩
  have hyS' : y ∈ S' := Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_attach S ⟨x, hxS⟩, rfl⟩
  exact ⟨y, hS'B (Finset.mem_coe.mpr hyS'), Subtype.ext rfl⟩

/-- If an associative `F`-algebra `B` embeds into `A` as an approximative corner, then
`spec F B ⊆ spec F A`. This forward inclusion holds for arbitrary associative `F`-algebras
without requiring locally matrix or countable-dimension hypotheses. -/
theorem lem_II_3_2_new_forward {F A B : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B]
    (ι : B →ₙₐ[F] A) (hι : Function.Injective ι)
    (hcorner : IsApproximativeCorner ι.range) :
    spec F B ⊆ spec F A := by
  have hbij : Function.Bijective ι.rangeRestrict := by
    refine ⟨fun x y hxy ↦ hι (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, Subtype.ext rfl⟩
  have hspec_eq : spec F B = spec F ι.range :=
    spec_congr_nonUnitalAlgEquiv (nonUnitalAlgEquivOfBijective ι.rangeRestrict hbij)
  obtain ⟨e, he, he0, hmono, hcov⟩ := isApproximativeCorner_iff.mp hcorner
  rw [hspec_eq, lem_II_2_2_new_of_isApproximativeCorner ι.range he he0 hmono hcov]
  refine Set.iUnion_subset fun i s hs ↦ ?_
  rcases mem_spec_iff.mp hs with ⟨f', hf', hf'0, rfl⟩
  have hf₁ : IsIdempotentElem f'.1 := congrArg (fun z : (he i).Corner ↦ z.1) hf'.eq
  refine mem_spec_iff.mpr ⟨f'.1, hf₁, fun h ↦ hf'0 (Subtype.ext h), ?_⟩
  exact (steinitzNumber_congr_of_algEquiv (corner_corner_algEquiv (he i) hf' hf₁)).symm

end ApproximativeCorners

/-! ### 3. Case-2 Refutation of the Converse Embedding Claim -/

section Refutation
universe u

private theorem sum_rank_le_of_orthogonal_idempotents {F : Type*} [Field F] {N m : ℕ}
    (P : Fin N → Matrix (Fin m) (Fin m) F)
    (hidem : ∀ k, P k * P k = P k) (horth : ∀ j k, j ≠ k → P j * P k = 0) :
    ∑ k : Fin N, (P k).rank ≤ m := by
  classical
  let V : Fin N → Submodule F (Fin m → F) := fun k ↦ LinearMap.range (P k).mulVecLin
  let b : ∀ k : Fin N, Module.Basis (Fin (P k).rank) F (V k) := fun k ↦ Module.finBasis F (V k)
  let I := Σ k : Fin N, Fin (P k).rank
  let w : I → (Fin m → F) := fun p ↦ (b p.1 p.2).1
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨j, s⟩
    have hmul : (P j) *ᵥ (∑ p : I, c p • w p) = 0 := by
      rw [hc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hmul
    simp_rw [Matrix.mulVec_smul] at hmul
    rw [Fintype.sum_sigma] at hmul
    have hact : ∀ (k : Fin N) (r : Fin (P k).rank),
        (P j) *ᵥ w ⟨k, r⟩ = if k = j then w ⟨k, r⟩ else 0 := by
      intro k r
      obtain ⟨x, hx⟩ := (b k r).2
      have hwx : w ⟨k, r⟩ = (P k) *ᵥ x := hx.symm
      rw [hwx, Matrix.mulVec_mulVec]
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hidem k]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), horth j k (Ne.symm hkj),
          Matrix.zero_mulVec]
    have hterm : ∀ k : Fin N, k ≠ j →
        (∑ r : Fin (P k).rank, c ⟨k, r⟩ • ((P j) *ᵥ w ⟨k, r⟩)) = 0 := fun k hkj ↦
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hact k r, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), smul_zero]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ hkj ↦ hterm k hkj)] at hmul
    have hdiag : (∑ r : Fin (P j).rank, c ⟨j, r⟩ • ((P j) *ᵥ w ⟨j, r⟩)) =
        ∑ r : Fin (P j).rank, c ⟨j, r⟩ • w ⟨j, r⟩ :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [hact j r, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hdiag] at hmul
    have hsub : ∑ r : Fin (P j).rank, c ⟨j, r⟩ • b j r = 0 :=
      Subtype.ext (by simpa [w, Submodule.coe_sum, Submodule.coe_smul] using hmul)
    exact Fintype.linearIndependent_iff.mp (b j).linearIndependent _ hsub s
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_sigma, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcard
  simpa only [Fintype.card_fin] using hcard

/-- Over any field `F : Type u`, there is no injective non-unital `F`-algebra homomorphism from
`Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)` into
`Algebra.dyadicLocallyMatrixAlgebra F`. -/
theorem not_exists_injective_finSuppMatrix_dyadic (F : Type u) [Field F] :
    ¬ ∃ (ι : Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F) →ₙₐ[F]
        Algebra.dyadicLocallyMatrixAlgebra F), Function.Injective ι := by
  classical
  rintro ⟨ι, hι⟩
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  have hA := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have : Nontrivial A := hA.isNonUnitalLocallyMatrix.nontrivial
  let e : ℕ → Matrix.FinSuppMatrix ℕ A := fun k ↦ Matrix.FinSuppMatrix.single k k (1 : A)
  let p : ℕ → A := fun k ↦ ι (e k)
  have he0_ne : e 0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M : Matrix.FinSuppMatrix ℕ A ↦ M.entry 0 0) h0
    rw [Matrix.FinSuppMatrix.entry_single_same, Matrix.FinSuppMatrix.entry_zero] at h
    exact one_ne_zero h
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ he0_ne (hι (h0.trans (map_zero ι).symm))
  let q : ℚ := Algebra.normalizedRank F hA (p 0)
  have hq_pos : 0 < q := lt_of_le_of_ne (Algebra.normalizedRank_nonneg hA (p 0)) fun h ↦
    hp0_ne ((Algebra.normalizedRank_eq_zero_iff hA).mp h.symm)
  have hrank_eq : ∀ k : ℕ, Algebra.normalizedRank F hA (p k) = q := by
    intro k
    let u : A := ι (Matrix.FinSuppMatrix.single k 0 (1 : A))
    let v : A := ι (Matrix.FinSuppMatrix.single 0 k (1 : A))
    have hpk : p k = u * p 0 * v := by
      dsimp only [p, u, v, e]
      rw [← map_mul, ← map_mul, Matrix.FinSuppMatrix.single_mul_single_same, one_mul,
        Matrix.FinSuppMatrix.single_mul_single_same, mul_one]
    have hp0 : p 0 = v * p k * u := by
      dsimp only [p, u, v, e]
      rw [← map_mul, ← map_mul, Matrix.FinSuppMatrix.single_mul_single_same, one_mul,
        Matrix.FinSuppMatrix.single_mul_single_same, mul_one]
    obtain ⟨n, hn, M, hSM, ⟨eM⟩⟩ := hA {p 0, p k, u, v}
    have hp0_M : p 0 ∈ M := hSM (by simp)
    have hpk_M : p k ∈ M := hSM (by simp)
    have hu_M : u ∈ M := hSM (by simp)
    have hv_M : v ∈ M := hSM (by simp)
    let P₀ := eM ⟨p 0, hp0_M⟩
    let P_k := eM ⟨p k, hpk_M⟩
    let U := eM ⟨u, hu_M⟩
    let V := eM ⟨v, hv_M⟩
    have hP_k : P_k = U * P₀ * V := by
      change eM ⟨p k, hpk_M⟩ = eM ⟨u, hu_M⟩ * eM ⟨p 0, hp0_M⟩ * eM ⟨v, hv_M⟩
      rw [← map_mul, ← map_mul]
      exact congrArg eM (Subtype.ext hpk)
    have hP₀ : P₀ = V * P_k * U := by
      change eM ⟨p 0, hp0_M⟩ = eM ⟨v, hv_M⟩ * eM ⟨p k, hpk_M⟩ * eM ⟨u, hu_M⟩
      rw [← map_mul, ← map_mul]
      exact congrArg eM (Subtype.ext hp0)
    have hle₁ : P_k.rank ≤ P₀.rank := by
      rw [hP_k]
      exact (Matrix.rank_mul_le_left (U * P₀) V).trans (Matrix.rank_mul_le_right U P₀)
    have hle₂ : P₀.rank ≤ P_k.rank := by
      rw [hP₀]
      exact (Matrix.rank_mul_le_left (V * P_k) U).trans (Matrix.rank_mul_le_right V P_k)
    have hrk : P_k.rank = P₀.rank := le_antisymm hle₁ hle₂
    dsimp only [q]
    rw [Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA hn M eM hpk_M,
      Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA hn M eM hp0_M, hrk]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / q)
  have hNq : 1 < (N : ℚ) * q := (div_lt_iff₀ hq_pos).mp hN
  let S : Finset A := Finset.univ.image fun k : Fin N ↦ p k.1
  obtain ⟨m, hm, M, hSM, ⟨eM⟩⟩ := hA S
  have hp_M : ∀ k : Fin N, p k.1 ∈ M := fun k ↦
    hSM (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  let P : Fin N → Matrix (Fin m) (Fin m) F := fun k ↦ eM ⟨p k.1, hp_M k⟩
  have hidem : ∀ k : Fin N, P k * P k = P k := fun k ↦ by
    change eM ⟨p k.1, hp_M k⟩ * eM ⟨p k.1, hp_M k⟩ = eM ⟨p k.1, hp_M k⟩
    rw [← map_mul]
    refine congrArg eM (Subtype.ext ?_)
    change p k.1 * p k.1 = p k.1
    dsimp only [p, e]
    rw [← map_mul, Matrix.FinSuppMatrix.single_mul_single_same, mul_one]
  have horth : ∀ j k : Fin N, j ≠ k → P j * P k = 0 := fun j k hjk ↦ by
    change eM ⟨p j.1, hp_M j⟩ * eM ⟨p k.1, hp_M k⟩ = 0
    rw [← map_mul, ← map_zero eM]
    refine congrArg eM (Subtype.ext ?_)
    change p j.1 * p k.1 = 0
    dsimp only [p, e]
    rw [← map_mul, Matrix.FinSuppMatrix.single_mul_single_of_ne (Fin.val_ne_of_ne hjk), map_zero]
  have hsum_le : ∑ k : Fin N, (P k).rank ≤ m :=
    sum_rank_le_of_orthogonal_idempotents P hidem horth
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hsum_q : ∑ k : Fin N, Algebra.normalizedRank F hA (p k.1) = (N : ℚ) * q := by
    simp_rw [hrank_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_rank : ∑ k : Fin N, Algebra.normalizedRank F hA (p k.1) =
      (∑ k : Fin N, ((P k).rank : ℚ)) / (m : ℚ) := by
    dsimp only [P]
    simp_rw [Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA hm M eM (hp_M _),
      div_eq_mul_inv, ← Finset.sum_mul]
  have hle_one : (∑ k : Fin N, ((P k).rank : ℚ)) / (m : ℚ) ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast hsum_le
  linarith

/-- Non-vacuity witness for the hypotheses of the approximative-corner embedding conjecture: over
any field `F : Type u`, `A = Algebra.dyadicLocallyMatrixAlgebra F` and
`B = Matrix.FinSuppMatrix ℕ A` are countable-dimensional non-unital locally matrix `F`-algebras
satisfying `spec F B ⊆ spec F A`. -/
theorem standing_nonvacuity_lem_II_3_2_new (F : Type u) [Field F] :
    Algebra.IsNonUnitalLocallyMatrix F (Algebra.dyadicLocallyMatrixAlgebra F) ∧
      Algebra.IsNonUnitalLocallyMatrix F
        (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)) ∧
      Module.rank F (Algebra.dyadicLocallyMatrixAlgebra F) ≤ Cardinal.aleph0 ∧
      Module.rank F (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)) ≤
        Cardinal.aleph0 ∧
      spec F (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)) ⊆
        spec F (Algebra.dyadicLocallyMatrixAlgebra F) := by
  have hA_unital := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have hrkA : Module.rank F (Algebra.dyadicLocallyMatrixAlgebra F) ≤ Cardinal.aleph0 :=
    (Algebra.rank_dyadicLocallyMatrixAlgebra_eq_aleph0 F).le
  refine ⟨hA_unital.isNonUnitalLocallyMatrix,
    hA_unital.isNonUnitalLocallyMatrix_finSuppMatrix (Λ := ℕ), hrkA,
    Matrix.FinSuppMatrix.rank_le_aleph0 hrkA, ?_⟩
  rw [spec_finSuppMatrix_dyadic F, spec_dyadicLocallyMatrixAlgebra F]

/-- Standard-Lean-axioms Case-2 refutation of the converse approximative-corner embedding claim:
over any field `F : Type u`, countable-dimensional locally matrix `F`-algebras `A` and `B` with
`spec F B ⊆ spec F A` need not admit an injective `F`-algebra embedding of `B` into `A` as an
approximative corner, witnessed by `A = Algebra.dyadicLocallyMatrixAlgebra F` and
`B = Matrix.FinSuppMatrix ℕ A`. -/
theorem not_lem_II_3_2_new (F : Type u) [Field F] :
    ¬ ∀ (A B : Type u) [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
      [SMulCommClass F A A] [NonUnitalRing B] [Module F B] [IsScalarTower F B B]
      [SMulCommClass F B B],
      Algebra.IsNonUnitalLocallyMatrix F A → Algebra.IsNonUnitalLocallyMatrix F B →
      Module.rank F A ≤ Cardinal.aleph0 → Module.rank F B ≤ Cardinal.aleph0 →
      spec F B ⊆ spec F A →
      ∃ (ι : B →ₙₐ[F] A), Function.Injective ι ∧ IsApproximativeCorner ι.range := by
  intro H
  obtain ⟨hA, hB, hrkA, hrkB, hspec⟩ := standing_nonvacuity_lem_II_3_2_new F
  obtain ⟨ι, hι, _⟩ := H (Algebra.dyadicLocallyMatrixAlgebra F)
    (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F))
    hA hB hrkA hrkB hspec
  exact not_exists_injective_finSuppMatrix_dyadic F ⟨ι, hι⟩

end Refutation

end Papers.arxiv_2011_08264
