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

public import Papers.arxiv_2011_08264.Defs

import PaperLib.RingTheory.SimpleRing.GlimmClassification
import PaperLib.RingTheory.SimpleRing.LocallyMatrix
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Corner Spectrum, Automorphism Extensions, and Dyadic Refutations

This module formalizes Section 4 (`Countable-dimensional locally matrix algebras`) of Oksana
Bezushchak, *Spectra of locally matrix algebras* (`arXiv:2011.08264`):

1. **Spectrum of an ascending union of corners** (`lem_II_2_2_new`,
   `lem_II_2_2_new_of_isApproximativeCorner`): the spectrum of a union
   of corners equals the union of the spectra of those corners.
2. **Automorphism extension from finite matrix subalgebras** (`lem_II_2_3_new`): any
automorphism of a finite matrix subalgebra `A₁ ≃ₙₐ[F] M_n(F)`
   of an associative (possibly non-unital) `F`-algebra `A` extends to an automorphism of `A`.
   This holds for any associative `F`-algebra `A` without assuming `A` is locally matrix.
3. **Automorphism extension from nonzero idempotent corners** (`lem_II_2_4_new`): any
automorphism of a nonzero corner `e A e` of a unital locally
   matrix `F`-algebra `A` extends to an automorphism of `A`.
4. **Explicit dyadic spectrum computations** (`spec_dyadicLocallyMatrixAlgebra`,
   `spec_dyadicLocallyMatrixAlgebra_eq_satClosedSet`, `spec_finSuppMatrix_dyadic`): concrete
   spectra of `Algebra.dyadicLocallyMatrixAlgebra F` and its infinite finitely supported matrix
   stabilization `Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)`.
5. **Standard-Lean-axioms refutations of `Lem_II.2.5_new`–`Lem_II.2.7_new`**
   (`not_lem_II_2_5_new`, `not_lem_II_2_6_new`, `not_lem_II_2_7_new`): the paper's claimed
   isomorphism-extension and ascending-idempotent lemmas fail for unital locally matrix algebras
   with infinite Steinitz exponents, witnessed by `Algebra.dyadicLocallyMatrixAlgebra`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2011.08264`, Section 4):
  * `\label{Lem_II.2.2_new}` (`main.tex:337–339`) — `lem_II_2_2_new`,
    `lem_II_2_2_new_of_isApproximativeCorner`.
  * `\label{Lem_II.2.3_new}` (`main.tex:386–393`) — `lem_II_2_3_new`.
  * `\label{Lem_II.2.4_new}` (`main.tex:396–404`) — `lem_II_2_4_new`.
  * `main.tex:343–346` — `spec_dyadicLocallyMatrixAlgebra`,
    `spec_dyadicLocallyMatrixAlgebra_eq_satClosedSet`, `spec_finSuppMatrix_dyadic`.
  * `\label{Lem_II.2.5_new}`–`\label{Lem_II.2.7_new}` (`main.tex:407–427`) —
    `not_lem_II_2_5_new`, `not_lem_II_2_6_new`, `not_lem_II_2_7_new`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2011_08264

open TauCeti (Supernatural)
open TauCeti.Supernatural

/-! ### 1. Spectrum of an Ascending Union of Corners (`Lem_II.2.2_new`) -/

section CornerUnion

private theorem steinitzNumber_congr_algEquiv {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (e : A ≃ₐ[F] B) :
    Algebra.steinitzNumber F A = Algebra.steinitzNumber F B := by
  have hset : Algebra.matrixDegreeSet F A = Algebra.matrixDegreeSet F B := by
    ext d; simp only [Algebra.mem_matrixDegreeSet]
    refine ⟨fun ⟨S, ⟨φ⟩⟩ ↦ ⟨S.map e.toAlgHom,
        ⟨(S.equivMapOfInjective e.toAlgHom e.injective).symm.trans φ⟩⟩,
      fun ⟨S, ⟨φ⟩⟩ ↦ ⟨S.map e.symm.toAlgHom,
        ⟨(S.equivMapOfInjective e.symm.toAlgHom e.symm.injective).symm.trans φ⟩⟩⟩
  rw [Algebra.steinitzNumber_def, Algebra.steinitzNumber_def, hset]

private def cornerAlgEquivOfAlgEquiv {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (e : A ≃ₐ[F] B) {p : A} (hp : IsIdempotentElem p) :
    have hpB : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
    hp.Corner ≃ₐ[F] hpB.Corner :=
  let hpB : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
  { toFun := fun x ↦ ⟨e x.1, (Subsemigroup.mem_corner_iff hpB).mpr
      ⟨by rw [← map_mul]; exact congrArg e (hp.mul_corner_val x),
       by rw [← map_mul]; exact congrArg e (hp.corner_val_mul x)⟩⟩
    invFun := fun y ↦ ⟨e.symm y.1, (Subsemigroup.mem_corner_iff hp).mpr
      ⟨e.injective (by rw [map_mul, e.apply_symm_apply]; exact hpB.mul_corner_val y),
       e.injective (by rw [map_mul, e.apply_symm_apply]; exact hpB.corner_val_mul y)⟩⟩
    left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
    commutes' := fun r ↦ Subtype.ext (by
      change e (algebraMap F hp.Corner r).1 = (algebraMap F hpB.Corner r).1
      rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_algebraMap,
        map_smul]) }

private theorem spec_congr_algEquiv {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B]
    [Algebra F B] (e : A ≃ₐ[F] B) : spec F A = spec F B := by
  ext s; simp only [mem_spec_iff]; constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    have hpB : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
    refine ⟨e p, hpB, fun h ↦ hp0 (e.injective (h.trans (map_zero e).symm)), ?_⟩
    exact (steinitzNumber_congr_algEquiv (cornerAlgEquivOfAlgEquiv e hp)).symm
  · rintro ⟨q, hq, hq0, rfl⟩
    have hqA : IsIdempotentElem (e.symm q) := by rw [IsIdempotentElem, ← map_mul, hq.eq]
    refine ⟨e.symm q, hqA, fun h ↦ hq0 (e.symm.injective (h.trans (map_zero e.symm).symm)), ?_⟩
    exact (steinitzNumber_congr_algEquiv (cornerAlgEquivOfAlgEquiv e.symm hq)).symm

private def cornerAlgEquivOfMemCorner {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {e f : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hfe : f ∈ Subsemigroup.corner e) :
    let f' : he.Corner := ⟨f, hfe⟩
    let hf' : IsIdempotentElem f' := Subtype.ext hf.eq
    hf'.Corner ≃ₐ[F] hf.Corner := by
  intro f' hf'
  have he_f : e * f = f := ((Subsemigroup.mem_corner_iff he).mp hfe).1
  have hf_e : f * e = f := ((Subsemigroup.mem_corner_iff he).mp hfe).2
  refine
    { toFun := fun x ↦ ⟨x.1.1, (Subsemigroup.mem_corner_iff hf).mpr
        ⟨congrArg Subtype.val (hf'.mul_corner_val x),
         congrArg Subtype.val (hf'.corner_val_mul x)⟩⟩
      invFun := fun y ↦
        let hyf := (Subsemigroup.mem_corner_iff hf).mp y.2
        let y' : he.Corner := ⟨y.1, (Subsemigroup.mem_corner_iff he).mpr
          ⟨by rw [← hyf.1, ← mul_assoc, he_f], by rw [← hyf.2, mul_assoc, hf_e]⟩⟩
        ⟨y', (Subsemigroup.mem_corner_iff hf').mpr ⟨Subtype.ext hyf.1, Subtype.ext hyf.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun r ↦ Subtype.ext (by
        change (r • f' : he.Corner).1 = (algebraMap F hf.Corner r).1
        rw [IsIdempotentElem.Corner.val_smul, IsIdempotentElem.Corner.val_algebraMap]) }

/-- **Lemma II.2.2 (`Lem_II.2.2_new`)**: if an associative `F`-algebra `A` is covered by the
corners `e_i A e_i` of an increasing sequence of nonzero idempotents `e : ℕ → A`, then
`spec F A = ⋃ i : ℕ, spec F (he i).Corner`. -/
theorem lem_II_2_2_new {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (e : ℕ → A)
    (he : ∀ i, IsIdempotentElem (e i)) (_he0 : ∀ i, e i ≠ 0)
    (_hmono : ∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e (i + 1)))
    (hcov : ∀ x : A, ∃ i, x ∈ Subsemigroup.corner (e i)) :
    spec F A = ⋃ i : ℕ, spec F (he i).Corner := by
  ext s; simp only [Set.mem_iUnion, mem_spec_iff]; constructor
  · rintro ⟨f, hf, hf0, rfl⟩
    obtain ⟨i, hfi⟩ := hcov f
    let f' : (he i).Corner := ⟨f, hfi⟩
    have hf' : IsIdempotentElem f' := Subtype.ext hf.eq
    refine ⟨i, f', hf', fun h ↦ hf0 (congrArg Subtype.val h), ?_⟩
    exact steinitzNumber_congr_algEquiv (cornerAlgEquivOfMemCorner (he i) hf hfi)
  · rintro ⟨i, f', hf', hf'0, rfl⟩
    have hf : IsIdempotentElem f'.1 := congrArg Subtype.val hf'.eq
    refine ⟨f'.1, hf, fun h ↦ hf'0 (Subtype.ext h), ?_⟩
    exact (steinitzNumber_congr_algEquiv (cornerAlgEquivOfMemCorner (he i) hf f'.2)).symm

private def cornerAlgEquivSubalgebra {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (C : NonUnitalSubalgebra F A) {e : A}
    (he : IsIdempotentElem e) (hsub : (Subsemigroup.corner e : Set A) ⊆ C) (f : C)
    (hf : IsIdempotentElem f) (hfe : f.1 ∈ Subsemigroup.corner e) :
    let f' : he.Corner := ⟨f.1, hfe⟩
    let hf' : IsIdempotentElem f' := Subtype.ext (congrArg (fun z : C ↦ z.1) hf.eq)
    hf.Corner ≃ₐ[F] hf'.Corner := by
  intro f' hf'
  have he_f : e * f.1 = f.1 := ((Subsemigroup.mem_corner_iff he).mp hfe).1
  have hf_e : f.1 * e = f.1 := ((Subsemigroup.mem_corner_iff he).mp hfe).2
  refine
    { toFun := fun x ↦
        have hxf := (Subsemigroup.mem_corner_iff hf).mp x.2
        have hxf1 : f.1 * x.1.1 = x.1.1 := congrArg (fun z : C ↦ z.1) hxf.1
        have hxf2 : x.1.1 * f.1 = x.1.1 := congrArg (fun z : C ↦ z.1) hxf.2
        ⟨⟨x.1.1, (Subsemigroup.mem_corner_iff he).mpr
          ⟨by rw [← hxf1, ← mul_assoc, he_f], by rw [← hxf2, mul_assoc, hf_e]⟩⟩,
         (Subsemigroup.mem_corner_iff hf').mpr ⟨Subtype.ext hxf1, Subtype.ext hxf2⟩⟩
      invFun := fun y ↦
        have hyf' := (Subsemigroup.mem_corner_iff hf').mp y.2
        have hy1 : f.1 * y.1.1 = y.1.1 := congrArg (fun z : he.Corner ↦ z.1) hyf'.1
        have hy2 : y.1.1 * f.1 = y.1.1 := congrArg (fun z : he.Corner ↦ z.1) hyf'.2
        ⟨⟨y.1.1, hsub y.1.2⟩, (Subsemigroup.mem_corner_iff hf).mpr
          ⟨Subtype.ext hy1, Subtype.ext hy2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      commutes' := fun r ↦ Subtype.ext (Subtype.ext (by
        change (r • f.1) = (r • f' : he.Corner).1; rfl)) }

/-- **Lemma II.2.2 (`Lem_II.2.2_new`) for approximative corners**: if `e : ℕ → A` witnesses that
a non-unital subalgebra `C : NonUnitalSubalgebra F A` is an approximative corner, then
`spec F C = ⋃ i : ℕ, spec F (he i).Corner`. -/
theorem lem_II_2_2_new_of_isApproximativeCorner {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (C : NonUnitalSubalgebra F A)
    {e : ℕ → A} (he : ∀ i, IsIdempotentElem (e i)) (_he0 : ∀ i, e i ≠ 0)
    (_hmono : ∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e (i + 1)))
    (hcov : (C : Set A) = ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set A)) :
    spec F C = ⋃ i : ℕ, spec F (he i).Corner := by
  have hsub : ∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ C := fun i ↦ by
    rw [hcov]; exact Set.subset_iUnion (fun k ↦ (Subsemigroup.corner (e k) : Set A)) i
  ext s; simp only [Set.mem_iUnion, mem_spec_iff]; constructor
  · rintro ⟨f, hf, hf0, rfl⟩
    have hx : f.1 ∈ ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set A) := hcov ▸ f.2
    obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hx
    let f' : (he i).Corner := ⟨f.1, hfi⟩
    have hf' : IsIdempotentElem f' := Subtype.ext (congrArg (fun z : C ↦ z.1) hf.eq)
    refine ⟨i, f', hf', fun h ↦ hf0 (Subtype.ext (congrArg (fun z : (he i).Corner ↦ z.1) h)), ?_⟩
    exact (steinitzNumber_congr_algEquiv
      (cornerAlgEquivSubalgebra C (he i) (hsub i) f hf hfi)).symm
  · rintro ⟨i, f', hf', hf'0, rfl⟩
    let f : C := ⟨f'.1, hsub i f'.2⟩
    have hf : IsIdempotentElem f :=
      Subtype.ext (congrArg (fun z : (he i).Corner ↦ z.1) hf'.eq)
    refine ⟨f, hf, fun h ↦ hf'0 (Subtype.ext (congrArg (fun z : C ↦ z.1) h)), ?_⟩
    exact steinitzNumber_congr_algEquiv (cornerAlgEquivSubalgebra C (he i) (hsub i) f hf f'.2)

end CornerUnion

/-! ### 2. Automorphism Extension from Finite Matrix Subalgebras (`Lem_II.2.3_new`) -/

section MatrixSubalgebraExtension

private theorem nonUnitalSubalgebra_algEquiv_map_one {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] {n : ℕ} {A₁ : NonUnitalSubalgebra F A}
    (e₁ : A₁ ≃ₙₐ[F] Matrix (Fin n) (Fin n) F) (φ : A₁ ≃ₙₐ[F] A₁) :
    ((e₁.symm.trans φ).trans e₁) (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  let ψ := (e₁.symm.trans φ).trans e₁
  calc
    ψ (1 : Matrix (Fin n) (Fin n) F) = 1 * ψ 1 := (one_mul _).symm
    _ = ψ (ψ.symm 1) * ψ 1 := by rw [ψ.apply_symm_apply]
    _ = ψ (ψ.symm 1 * 1) := (map_mul ψ _ _).symm
    _ = 1 := by rw [mul_one, ψ.apply_symm_apply]

/-- **Lemma II.2.3 (`Lem_II.2.3_new`)**: every automorphism `φ` of a finite matrix subalgebra
`A₁ ≃ₙₐ[F] Matrix (Fin n) (Fin n) F` (`0 < n`) of an associative (possibly non-unital)
`F`-algebra `A` extends to an automorphism `Φ : A ≃ₙₐ[F] A`. This holds for arbitrary associative
`F`-algebras without requiring `A` to be locally matrix. -/
theorem lem_II_2_3_new {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} (hn : 0 < n)
    (A₁ : NonUnitalSubalgebra F A) (e₁ : A₁ ≃ₙₐ[F] Matrix (Fin n) (Fin n) F)
    (φ : A₁ ≃ₙₐ[F] A₁) :
    ∃ Φ : A ≃ₙₐ[F] A, ∀ x : A₁, Φ x.1 = (φ x).1 := by
  let ψ₀ : Matrix (Fin n) (Fin n) F ≃ₙₐ[F] Matrix (Fin n) (Fin n) F :=
    (e₁.symm.trans φ).trans e₁
  have hψ1 : ψ₀ 1 = 1 := nonUnitalSubalgebra_algEquiv_map_one e₁ φ
  let ψ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := ψ₀, map_one' := hψ1, map_mul' := fun x y ↦ map_mul ψ₀ x y,
      map_zero' := map_zero ψ₀, map_add' := fun x y ↦ map_add ψ₀ x y,
      commutes' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ1] }
  obtain ⟨U, hU⟩ := Matrix.exists_conj_of_algHom_eq hn hn (AlgHom.id F _) ψ
  let eA₁ : A₁ := e₁.symm 1; let xA₁ : A₁ := e₁.symm U.val
  let yA₁ : A₁ := e₁.symm (↑U⁻¹ : Matrix (Fin n) (Fin n) F)
  let e : A := eA₁.1; let x : A := xA₁.1; let y : A := yA₁.1
  have he_mul_A₁ : ∀ a : A₁, eA₁ * a = a := fun a ↦ e₁.injective (by
    change e₁ (e₁.symm 1 * a) = e₁ a; rw [map_mul, e₁.apply_symm_apply, one_mul])
  have hA₁_mul_e : ∀ a : A₁, a * eA₁ = a := fun a ↦ e₁.injective (by
    change e₁ (a * e₁.symm 1) = e₁ a; rw [map_mul, e₁.apply_symm_apply, mul_one])
  have he_idem : e * e = e := congrArg Subtype.val (he_mul_A₁ eA₁)
  have hex : e * x = x := congrArg Subtype.val (he_mul_A₁ xA₁)
  have hxe : x * e = x := congrArg Subtype.val (hA₁_mul_e xA₁)
  have hey : e * y = y := congrArg Subtype.val (he_mul_A₁ yA₁)
  have hye : y * e = y := congrArg Subtype.val (hA₁_mul_e yA₁)
  have hxy : x * y = e := congrArg Subtype.val (e₁.injective (by
    change e₁ (xA₁ * yA₁) = e₁ eA₁
    rw [map_mul, e₁.apply_symm_apply, e₁.apply_symm_apply, e₁.apply_symm_apply, Units.mul_inv]))
  have hyx : y * x = e := congrArg Subtype.val (e₁.injective (by
    change e₁ (yA₁ * xA₁) = e₁ eA₁
    rw [map_mul, e₁.apply_symm_apply, e₁.apply_symm_apply, e₁.apply_symm_apply, Units.inv_mul]))
  let u : A := x - e; let v : A := y - e
  have hvu : u + v + v * u = 0 := by
    have hmul : v * u = e - y - x + e := by
      dsimp only [u, v]; rw [sub_mul, mul_sub, mul_sub, hyx, hye, hex, he_idem]; abel
    rw [hmul]; dsimp only [u, v]; abel
  have huv : v + u + u * v = 0 := by
    have hmul : u * v = e - x - y + e := by
      dsimp only [u, v]; rw [sub_mul, mul_sub, mul_sub, hxy, hxe, hey, he_idem]; abel
    rw [hmul]; dsimp only [u, v]; abel
  let L : A → A → A := fun w a ↦ a + w * a
  let R : A → A → A := fun w a ↦ a + a * w
  have hLR_comm : ∀ w₁ w₂ a : A, L w₁ (R w₂ a) = R w₂ (L w₁ a) := fun w₁ w₂ a ↦ by
    dsimp only [L, R]; rw [mul_add, add_mul, mul_assoc]; abel
  have hL_add : ∀ w a b : A, L w (a + b) = L w a + L w b := fun _ _ _ ↦ by
    dsimp only [L]; rw [mul_add]; abel
  have hR_add : ∀ w a b : A, R w (a + b) = R w a + R w b := fun _ _ _ ↦ by
    dsimp only [R]; rw [add_mul]; abel
  have hL_smul : ∀ (w : A) (r : F) (a : A), L w (r • a) = r • L w a := fun _ _ _ ↦ by
    dsimp only [L]; rw [mul_smul_comm, smul_add]
  have hR_smul : ∀ (w : A) (r : F) (a : A), R w (r • a) = r • R w a := fun _ _ _ ↦ by
    dsimp only [R]; rw [smul_mul_assoc, smul_add]
  have hR_mul : ∀ w a b : A, a * R w b = R w (a * b) := fun _ _ _ ↦ by
    dsimp only [R]; rw [mul_add, mul_assoc]
  have hRL_cancel : ∀ a b : A, R v a * L u b = a * b := fun a b ↦ by
    dsimp only [R, L]
    have ht : a * (u * b) + a * v * b + a * v * (u * b) = a * ((u + v + v * u) * b) := by
      simp only [add_mul, mul_add, mul_assoc]
    calc
      (a + a * v) * (b + u * b)
        = a * b + (a * (u * b) + a * v * b + a * v * (u * b)) := by
            rw [mul_add, add_mul, add_mul]; abel
      _ = a * b := by rw [ht, hvu, zero_mul, mul_zero, add_zero]
  have hLL : ∀ w₁ w₂ : A, w₂ + w₁ + w₁ * w₂ = 0 → ∀ a : A, L w₁ (L w₂ a) = a :=
    fun w₁ w₂ h0 a ↦ by
      dsimp only [L]
      have ht : w₂ * a + w₁ * a + w₁ * (w₂ * a) = (w₂ + w₁ + w₁ * w₂) * a := by
        simp only [add_mul, mul_assoc]
      calc a + w₂ * a + w₁ * (a + w₂ * a)
          = a + (w₂ * a + w₁ * a + w₁ * (w₂ * a)) := by rw [mul_add]; abel
        _ = a := by rw [ht, h0, zero_mul, add_zero]
  have hRR : ∀ w₁ w₂ : A, w₁ + w₂ + w₁ * w₂ = 0 → ∀ a : A, R w₂ (R w₁ a) = a :=
    fun w₁ w₂ h0 a ↦ by
      dsimp only [R]
      have ht : a * w₁ + a * w₂ + a * w₁ * w₂ = a * (w₁ + w₂ + w₁ * w₂) := by
        simp only [mul_add, mul_assoc]
      calc a + a * w₁ + (a + a * w₁) * w₂
          = a + (a * w₁ + a * w₂ + a * w₁ * w₂) := by rw [add_mul]; abel
        _ = a := by rw [ht, h0, mul_zero, add_zero]
  let Φ : A ≃ₙₐ[F] A :=
    { toFun := fun a ↦ R v (L u a)
      invFun := fun a ↦ R u (L v a)
      left_inv := fun a ↦ by
        dsimp only; rw [hLR_comm, hLL v u hvu a, hRR v u (add_comm u v ▸ hvu) a]
      right_inv := fun a ↦ by
        dsimp only; rw [hLR_comm, hLL u v huv a, hRR u v (add_comm v u ▸ huv) a]
      map_mul' := fun a b ↦ by
        calc R v (L u (a * b))
            = R v (L u a * b) := by dsimp only [L]; rw [add_mul, mul_assoc]
          _ = R v (R v (L u a) * L u b) := by rw [hRL_cancel]
          _ = R v (L u a) * R v (L u b) := (hR_mul v (R v (L u a)) (L u b)).symm
      map_add' := fun a b ↦ by rw [hL_add, hR_add]
      map_smul' := fun r a ↦ by rw [hL_smul, hR_smul] }
  refine ⟨Φ, fun a ↦ ?_⟩
  have hφa : φ a = xA₁ * a * yA₁ := e₁.injective (by
    have h1 : ψ₀ (e₁ a) = e₁ (φ a) := congrArg e₁ (congrArg φ (e₁.symm_apply_apply a))
    have h2 : e₁ (xA₁ * a * yA₁) = U.val * e₁ a * (↑U⁻¹ : Matrix (Fin n) (Fin n) F) := by
      rw [map_mul, map_mul, e₁.apply_symm_apply, e₁.apply_symm_apply]
    exact h1.symm.trans ((hU (e₁ a)).symm.trans h2.symm))
  have he_a : e * a.1 = a.1 := congrArg Subtype.val (he_mul_A₁ a)
  have ha_e : a.1 * e = a.1 := congrArg Subtype.val (hA₁_mul_e a)
  change R v (L u a.1) = (φ a).1
  have hL : L u a.1 = x * a.1 := by dsimp only [L, u]; rw [sub_mul, he_a]; abel
  have hR : R v (x * a.1) = x * a.1 * y := by
    dsimp only [R, v]; rw [mul_sub, mul_assoc x a.1 e, ha_e]; abel
  rw [hL, hR, hφa]; rfl

end MatrixSubalgebraExtension

/-! ### 3. Automorphism Extension from Nonzero Idempotent Corners (`Lem_II.2.4_new`) -/

section CornerExtension

private theorem corner_val_sum {A : Type*} [NonUnitalRing A] {e : A} {he : IsIdempotentElem e}
    {ι : Type*} (s : Finset ι) (f : ι → he.Corner) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]

private def unitConjAlgEquiv {F R : Type*} [Field F] [Ring R] [Algebra F R] (u : Rˣ) :
    R ≃ₐ[F] R where
  toFun a := u.val * a * (↑u⁻¹ : R)
  invFun a := (↑u⁻¹ : R) * a * u.val
  left_inv a := by
    dsimp only; rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul,
      one_mul]
  right_inv a := by
    dsimp only; rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv,
      one_mul]
  map_mul' a b := by
    calc u.val * (a * b) * (↑u⁻¹ : R)
        = (u.val * a * 1) * (b * (↑u⁻¹ : R)) := by simp only [mul_one, mul_assoc]
      _ = (u.val * a * ((↑u⁻¹ : R) * u.val)) * (b * (↑u⁻¹ : R)) := by rw [Units.inv_mul]
      _ = (u.val * a * (↑u⁻¹ : R)) * (u.val * b * (↑u⁻¹ : R)) := by simp only [mul_assoc]
  map_add' _ _ := by rw [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]

private def cornerInnerConjExtension {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {e : A} (he : IsIdempotentElem e) (u_e : (he.Corner)ˣ) :
    { ψ : A ≃ₐ[F] A // ∀ x : he.Corner, ψ x.1 = (u_e * x * u_e⁻¹).1 } := by
  have hmul_zero_r : ∀ x : he.Corner, x.1 * (1 - e) = 0 := fun x ↦ by
    rw [mul_sub, mul_one, he.corner_val_mul, sub_self]
  have hmul_zero_l : ∀ x : he.Corner, (1 - e) * x.1 = 0 := fun x ↦ by
    rw [sub_mul, one_mul, he.mul_corner_val, sub_self]
  let u : Aˣ :=
    { val := u_e.val.1 + (1 - e)
      inv := (↑u_e⁻¹ : he.Corner).1 + (1 - e)
      val_inv := by
        rw [add_mul, mul_add, mul_add, hmul_zero_r, hmul_zero_l, he.one_sub.eq]
        change (u_e.val * ↑u_e⁻¹).1 + 0 + (0 + (1 - e)) = 1
        rw [Units.mul_inv, IsIdempotentElem.Corner.val_one]; abel
      inv_val := by
        rw [add_mul, mul_add, mul_add, hmul_zero_r, hmul_zero_l, he.one_sub.eq]
        change (↑u_e⁻¹ * u_e.val).1 + 0 + (0 + (1 - e)) = 1
        rw [Units.inv_mul, IsIdempotentElem.Corner.val_one]; abel }
  refine ⟨unitConjAlgEquiv u, fun x ↦ ?_⟩
  change (u_e.val.1 + (1 - e)) * x.1 * ((↑u_e⁻¹ : he.Corner).1 + (1 - e)) = (u_e * x * u_e⁻¹).1
  rw [add_mul, hmul_zero_l, add_zero, mul_add, ← IsIdempotentElem.Corner.val_mul u_e.val x,
    hmul_zero_r, add_zero]
  rfl

private theorem matrix_eq_sum_smul_single {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : F) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext a b; simp [Matrix.single_apply]

private theorem sum_castLE_ite {M : Type*} [AddCommMonoid M] {r n : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (f : Fin r → M) (g : Fin n → M) (h_in : ∀ a : Fin r, g (Fin.castLE hrn a) = f a)
    (h_out : ∀ i : Fin n, ¬ i.1 < r → g i = 0) :
    ∑ i : Fin n, g i = ∑ a : Fin r, f a := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r) g,
    Finset.sum_eq_zero (fun i hi ↦ h_out i (Finset.mem_filter.mp hi).2), add_zero]
  refine (Finset.sum_nbij' (Fin.castLE hrn)
    (fun i ↦ if hi : i.1 < r then ⟨i.1, hi⟩ else ⟨0, hr⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k _ ↦ by simp [k.2])
    (fun i hi ↦ by have hi' := (Finset.mem_filter.mp hi).2; simp [hi'])
    (fun k _ ↦ (h_in k).symm)).symm

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → (β →₀ M)) (b : β) : (∑ i ∈ s, g i) b = ∑ i ∈ s, g i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private theorem exists_conj_diag_prefix_of_idem {F : Type*} [Field F] {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) F} (hP : IsIdempotentElem P) (hr : P.rank = r) :
    ∃ U : (Matrix (Fin n) (Fin n) F)ˣ,
      U.val * P * (↑U⁻¹ : Matrix (Fin n) (Fin n) F) =
        Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0) := by
  classical
  let V₁ := LinearMap.range P.mulVecLin; let V₂ := LinearMap.ker P.mulVecLin
  have hcompl : IsCompl V₁ V₂ := by
    rw [isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨⟨y, rfl⟩, hx2⟩
      change P *ᵥ (P *ᵥ y) = 0 at hx2; rwa [Matrix.mulVec_mulVec, hP.eq] at hx2
    · rw [codisjoint_iff, Submodule.eq_top_iff']; intro x
      rw [← add_sub_cancel (P *ᵥ x) x]; refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change P *ᵥ (x - P *ᵥ x) = 0; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.eq, sub_self]
  have hdim_sum : r + Module.finrank F V₂ = n := by
    have h := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    change Module.finrank F V₁ + Module.finrank F V₂ = n at h
    have hr' : Module.finrank F V₁ = r := hr; omega
  have hrn : r ≤ n := by omega
  let b₁ : Module.Basis (Fin r) F V₁ := Module.finBasisOfFinrankEq F V₁ hr
  let b₂ : Module.Basis (Fin (n - r)) F V₂ := Module.finBasisOfFinrankEq F V₂ (by omega)
  let e_idx : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrn))
  let b : Module.Basis (Fin n) F (Fin n → F) :=
    ((b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V₁ V₂ hcompl)).reindex e_idx
  let b₀ : Module.Basis (Fin n) F (Fin n → F) := Pi.basisFun F (Fin n)
  refine ⟨⟨b.toMatrix b₀, b₀.toMatrix b,
    b.toMatrix_mul_toMatrix_flip b₀, b₀.toMatrix_mul_toMatrix_flip b⟩, ?_⟩
  have hact : ∀ i : Fin n, P *ᵥ (b i) = (if i.1 < r then (1 : F) else 0) • b i := by
    intro i; cases hs : e_idx.symm i with
    | inl j =>
        have hi_lt : i.1 < r := by rw [← e_idx.eq_symm_apply.mp hs.symm]; simp [e_idx]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi_lt h), one_smul]
        have hb : b i = (b₁ j : Fin n → F) := by simp [b, Module.Basis.reindex_apply, hs]
        rw [hb]; rcases (b₁ j).2 with ⟨y, hy⟩; rw [← hy]
        change P *ᵥ (P *ᵥ y) = P *ᵥ y; rw [Matrix.mulVec_mulVec, hP.eq]
    | inr j =>
        have hi_nlt : ¬ i.1 < r := by rw [← e_idx.eq_symm_apply.mp hs.symm]; simp [e_idx]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_nlt), zero_smul]
        have hb : b i = (b₂ j : Fin n → F) := by simp [b, Module.Basis.reindex_apply, hs]
        rw [hb]; exact (b₂ j).2
  ext a c
  have hQ : ∀ l j : Fin n, (b₀.toMatrix b) l j = b j l := fun l j ↦ by
    rw [Module.Basis.toMatrix_apply]; simp [b₀, Pi.basisFun_repr]
  have hPQ : ∀ l : Fin n, (P * b₀.toMatrix b) l c = (P *ᵥ b c) l := fun l ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ]
  have hexp : P *ᵥ b c = ∑ l : Fin n, (P *ᵥ b c) l • b₀ l := by
    ext t; simp [b₀, Pi.basisFun_apply, Pi.single_apply]
  have hrepr : b.repr (P *ᵥ b c) = ∑ l : Fin n, (P *ᵥ b c) l • b.repr (b₀ l) := by
    conv_lhs => rw [hexp, map_sum]; simp [map_smul]
  have hLHS : (b.toMatrix b₀ * P * b₀.toMatrix b) a c = b.repr (P *ᵥ b c) a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_congr rfl (fun l _ ↦ by rw [hPQ l]),
      hrepr, finsupp_finset_sum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, Module.Basis.toMatrix_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  change (b.toMatrix b₀ * P * b₀.toMatrix b) a c =
    Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0) a c
  rw [hLHS, hact c, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, Matrix.diagonal_apply]
  by_cases hac : a = c
  · subst hac; simp
  · simp [hac, Ne.symm hac]

private theorem rank_pos_of_ne_zero {F : Type*} [Field F] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) F} (hP0 : P ≠ 0) : 0 < P.rank := by
  by_contra hr0
  have hker : LinearMap.range P.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hr0)
  apply hP0; ext i j
  have hmem : P *ᵥ Pi.single j (1 : F) ∈ LinearMap.range P.mulVecLin := ⟨_, rfl⟩
  rw [hker, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congrFun hmem i

private def extendByZero {F : Type*} [Field F] {r n : ℕ}
    (M : Matrix (Fin r) (Fin r) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun a b ↦
    if ha : a.1 < r then if hb : b.1 < r then M ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0

private theorem extendByZero_one {F : Type*} [Field F] {r n : ℕ} :
    extendByZero (F := F) (r := r) (n := n) 1 =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0) := by
  ext a b; simp only [extendByZero, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; by_cases ha : a.1 < r <;> simp [ha]
  · by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;>
      simp [ha, hb, hab, Fin.val_ne_of_ne hab]

private theorem extendByZero_mul {F : Type*} [Field F] {r n : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (M N : Matrix (Fin r) (Fin r) F) :
    extendByZero (n := n) (M * N) = extendByZero (n := n) M * extendByZero (n := n) N := by
  ext a b; simp only [extendByZero, Matrix.of_apply, Matrix.mul_apply]
  by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp only [ha, hb, ↓reduceDIte]
  · exact (sum_castLE_ite hr hrn (fun k ↦ M ⟨a.1, ha⟩ k * N k ⟨b.1, hb⟩) _
      (fun k ↦ by simp [k.2]) (fun i hi ↦ by simp [hi])).symm
  · exact (Finset.sum_eq_zero fun c _ ↦ by by_cases hc : c.1 < r <;> simp [hc]).symm
  · exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  · exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm

private noncomputable def cornerDiagEmb {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) {e : A} (he : IsIdempotentElem e)
    (B : Subalgebra F A) (eB : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) (heB : e ∈ B)
    (hdiag : eB ⟨e, heB⟩ = Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0)) :
    Matrix (Fin r) (Fin r) F →ₐ[F] he.Corner where
  toFun M := ⟨(eB.symm (extendByZero (n := n) M) : A), (Subsemigroup.mem_corner_iff he).mpr (by
    have hmul_l : eB ⟨e, heB⟩ * extendByZero (n := n) M = extendByZero (n := n) M := by
      rw [hdiag]; ext a b; by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;>
        simp [extendByZero, ha, hb]
    have hmul_r : extendByZero (n := n) M * eB ⟨e, heB⟩ = extendByZero (n := n) M := by
      rw [hdiag]; ext a b; by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;>
        simp [extendByZero, ha, hb]
    refine ⟨?_, ?_⟩
    · exact congrArg Subtype.val (eB.injective (by
        change eB (⟨e, heB⟩ * eB.symm (extendByZero (n := n) M)) =
          eB (eB.symm (extendByZero (n := n) M))
        rw [map_mul, eB.apply_symm_apply, hmul_l]))
    · exact congrArg Subtype.val (eB.injective (by
        change eB (eB.symm (extendByZero (n := n) M) * ⟨e, heB⟩) =
          eB (eB.symm (extendByZero (n := n) M))
        rw [map_mul, eB.apply_symm_apply, hmul_r])))⟩
  map_one' := Subtype.ext (by
    rw [IsIdempotentElem.Corner.val_one]
    exact congrArg (fun z : B ↦ z.1) (eB.injective (by
      change eB (eB.symm (extendByZero (n := n) (1 : Matrix (Fin r) (Fin r) F))) = eB ⟨e, heB⟩
      rw [eB.apply_symm_apply, hdiag, extendByZero_one])))
  map_mul' M N := Subtype.ext (by
    change (eB.symm (extendByZero (n := n) (M * N)) : A) =
      (eB.symm (extendByZero (n := n) M) : A) * (eB.symm (extendByZero (n := n) N) : A)
    rw [extendByZero_mul hr hrn, map_mul]; rfl)
  map_zero' := Subtype.ext (by
    have hz : extendByZero (n := n) (0 : Matrix (Fin r) (Fin r) F) = 0 := by
      ext a b; by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp [extendByZero]
    change (eB.symm (extendByZero (n := n) 0) : A) = 0; rw [hz, map_zero]; rfl)
  map_add' M N := Subtype.ext (by
    have ha : extendByZero (n := n) (M + N) =
        extendByZero (n := n) M + extendByZero (n := n) N := by
      ext a b; by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp [extendByZero, ha, hb]
    change (eB.symm (extendByZero (n := n) (M + N)) : A) =
      (eB.symm (extendByZero (n := n) M) : A) + (eB.symm (extendByZero (n := n) N) : A)
    rw [ha, map_add]; rfl)
  commutes' c := Subtype.ext (by
    have hs : extendByZero (n := n) (algebraMap F (Matrix (Fin r) (Fin r) F) c) =
        c • Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0) := by
      rw [Algebra.algebraMap_eq_smul_one, ← extendByZero_one]
      ext a b; by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp [extendByZero, ha, hb]
    change (eB.symm (extendByZero (n := n) (algebraMap F (Matrix (Fin r) (Fin r) F) c)) : A) =
      (algebraMap F he.Corner c).1
    rw [hs, map_smul, ← hdiag, eB.symm_apply_apply, IsIdempotentElem.Corner.val_algebraMap]; rfl)

private theorem cornerDiagEmb_apply {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) {e : A} (he : IsIdempotentElem e)
    (B : Subalgebra F A) (eB : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) (heB : e ∈ B)
    (hdiag : eB ⟨e, heB⟩ = Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0))
    (M : Matrix (Fin r) (Fin r) F) :
    (cornerDiagEmb hr hrn he B eB heB hdiag M).1 = (eB.symm (extendByZero (n := n) M) : A) :=
  rfl

private theorem cornerDiagEmb_injective {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) {e : A} (he : IsIdempotentElem e)
    (B : Subalgebra F A) (eB : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) (heB : e ∈ B)
    (hdiag : eB ⟨e, heB⟩ = Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0)) :
    Function.Injective (cornerDiagEmb hr hrn he B eB heB hdiag) := by
  intro M N hMN
  have h0 : (eB.symm (extendByZero (n := n) M) : A) = (eB.symm (extendByZero (n := n) N) : A) :=
    by simpa only [cornerDiagEmb_apply] using congrArg (fun z : he.Corner ↦ z.1) hMN
  have h1 := eB.symm.injective (Subtype.ext h0)
  ext i j
  simpa [extendByZero, i.2, j.2] using
    congrFun (congrFun h1 (Fin.castLE hrn i)) (Fin.castLE hrn j)

private theorem mem_range_cornerDiagEmb_of_mem {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) {e : A} (he : IsIdempotentElem e)
    (B : Subalgebra F A) (eB : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) (heB : e ∈ B)
    (hdiag : eB ⟨e, heB⟩ = Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0))
    {x : he.Corner} (hxB : x.1 ∈ B) :
    x ∈ (cornerDiagEmb hr hrn he B eB heB hdiag).range := by
  let N : Matrix (Fin n) (Fin n) F := eB ⟨x.1, hxB⟩
  let M : Matrix (Fin r) (Fin r) F := Matrix.of fun i j ↦ N (Fin.castLE hrn i) (Fin.castLE hrn j)
  refine ⟨M, Subtype.ext ?_⟩
  have hmul_l : eB ⟨e, heB⟩ * N = N := by
    change eB ⟨e, heB⟩ * eB ⟨x.1, hxB⟩ = eB ⟨x.1, hxB⟩
    rw [← map_mul]; exact congrArg eB (Subtype.ext (he.mul_corner_val x))
  have hmul_r : N * eB ⟨e, heB⟩ = N := by
    change eB ⟨x.1, hxB⟩ * eB ⟨e, heB⟩ = eB ⟨x.1, hxB⟩
    rw [← map_mul]; exact congrArg eB (Subtype.ext (he.corner_val_mul x))
  have hN : extendByZero (n := n) M = N := by
    ext a b; by_cases ha : a.1 < r
    · by_cases hb : b.1 < r
      · simp [extendByZero, M, ha, hb]
      · have h0 := congrFun (congrFun hmul_r a) b
        rw [hdiag, Matrix.mul_diagonal] at h0; simpa [extendByZero, ha, hb] using h0
    · have h0 := congrFun (congrFun hmul_l a) b
      rw [hdiag, Matrix.diagonal_mul] at h0; simpa [extendByZero, ha] using h0
  change (eB.symm (extendByZero (n := n) M) : A) = x.1
  rw [hN]; exact congrArg Subtype.val (eB.symm_apply_apply ⟨x.1, hxB⟩)

private theorem corner_algEquiv_extend_of_fix {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n₁ r : ℕ} (hn₁ : 0 < n₁) (hr : 0 < r) (hrn₁ : r ≤ n₁)
    {e : A} (he : IsIdempotentElem e)
    (B₁ : Subalgebra F A) (eB₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F) (heB₁ : e ∈ B₁)
    (hdiag : eB₁ ⟨e, heB₁⟩ = Matrix.diagonal (fun i : Fin n₁ ↦ if i.1 < r then (1 : F) else 0))
    (φ' : he.Corner ≃ₐ[F] he.Corner)
    (hφ'_fix : ∀ M : Matrix (Fin r) (Fin r) F,
      φ' (cornerDiagEmb hr hrn₁ he B₁ eB₁ heB₁ hdiag M) =
        cornerDiagEmb hr hrn₁ he B₁ eB₁ heB₁ hdiag M) :
    ∃ Φ' : A ≃ₐ[F] A, ∀ x : he.Corner, Φ' x.1 = (φ' x).1 := by
  let emb₁ := cornerDiagEmb hr hrn₁ he B₁ eB₁ heB₁ hdiag
  let E₁ : Fin n₁ → Fin n₁ → A := fun i j ↦ (eB₁.symm (Matrix.single i j 1) : A)
  have hE₁ : Ring.IsMatrixUnits E₁ :=
    Matrix.isMatrixUnits_single.map (B₁.val.toRingHom.comp eB₁.symm.toRingHom)
  let ι : Fin r → Fin n₁ := Fin.castLE hrn₁
  have hE₁_eq_emb₁ : ∀ i j : Fin r, (emb₁ (Matrix.single i j 1)).1 = E₁ (ι i) (ι j) := by
    intro i j
    have hs : extendByZero (n := n₁) (Matrix.single i j (1 : F)) =
        Matrix.single (ι i) (ι j) 1 := by
      ext a b; simp only [extendByZero, Matrix.of_apply, Matrix.single_apply, ι]
      by_cases ha : a.1 < r
      · by_cases hb : b.1 < r
        · simp only [ha, hb, ↓reduceDIte, Fin.ext_iff, Fin.val_castLE]
        · have hne : ¬ (Fin.castLE hrn₁ i = a ∧ Fin.castLE hrn₁ j = b) :=
            fun ⟨_, h⟩ ↦ hb (congrArg Fin.val h ▸ j.2)
          simp only [ha, hb, ↓reduceDIte, hne, ↓reduceIte]
      · have hne : ¬ (Fin.castLE hrn₁ i = a ∧ Fin.castLE hrn₁ j = b) :=
          fun ⟨h, _⟩ ↦ ha (congrArg Fin.val h ▸ i.2)
        simp only [ha, ↓reduceDIte, hne, ↓reduceIte]
    rw [cornerDiagEmb_apply, hs]
  have he_sum : e = ∑ i : Fin r, E₁ (ι i) (ι i) := by
    have h1 : e = (emb₁ 1).1 := by rw [map_one]; rfl
    have h2 : (1 : Matrix (Fin r) (Fin r) F) = ∑ i : Fin r, Matrix.single i i 1 := by
      ext a b; rw [Matrix.sum_apply]; by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a (fun _ _ hx ↦ by simp [hx])
          (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
      · simp only [Matrix.one_apply, hab, ↓reduceIte]
        exact (Finset.sum_eq_zero fun x _ ↦ by
          simp [show ¬ (x = a ∧ x = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]).symm
    rw [h1, h2, map_sum, corner_val_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hE₁_eq_emb₁ i i
  let i₀ : Fin n₁ := ⟨0, hn₁⟩
  let r₀ : Fin r := ⟨0, hr⟩
  let p₀_corner : he.Corner := emb₁ (Matrix.single r₀ r₀ 1)
  have hp₀_val : p₀_corner.1 = E₁ i₀ i₀ := hE₁_eq_emb₁ r₀ r₀
  let hp₀ : IsIdempotentElem (E₁ i₀ i₀) := hE₁.isIdempotentElem_diag i₀
  have he_p₀ : e * E₁ i₀ i₀ = E₁ i₀ i₀ := by rw [← hp₀_val]; exact he.mul_corner_val p₀_corner
  have hp₀_e : E₁ i₀ i₀ * e = E₁ i₀ i₀ := by rw [← hp₀_val]; exact he.corner_val_mul p₀_corner
  have hp₀_to_e : ∀ c : hp₀.Corner, c.1 ∈ Subsemigroup.corner e := fun c ↦
    (Subsemigroup.mem_corner_iff he).mpr
      ⟨by rw [← hp₀.mul_corner_val c, ← mul_assoc, he_p₀],
       by rw [← hp₀.corner_val_mul c, mul_assoc, hp₀_e]⟩
  have hχ_mem : ∀ (χ : he.Corner ≃ₐ[F] he.Corner), χ p₀_corner = p₀_corner →
      ∀ c : hp₀.Corner, (χ ⟨c.1, hp₀_to_e c⟩).1 ∈ Subsemigroup.corner (E₁ i₀ i₀) := by
    intro χ hχ c
    have hc_l : p₀_corner * ⟨c.1, hp₀_to_e c⟩ = ⟨c.1, hp₀_to_e c⟩ := Subtype.ext
      (by change p₀_corner.1 * c.1 = c.1; rw [hp₀_val]; exact hp₀.mul_corner_val c)
    have hc_r : ⟨c.1, hp₀_to_e c⟩ * p₀_corner = ⟨c.1, hp₀_to_e c⟩ := Subtype.ext
      (by change c.1 * p₀_corner.1 = c.1; rw [hp₀_val]; exact hp₀.corner_val_mul c)
    have hl_c : p₀_corner * χ ⟨c.1, hp₀_to_e c⟩ = χ ⟨c.1, hp₀_to_e c⟩ :=
      ((congrArg (· * χ ⟨c.1, hp₀_to_e c⟩) hχ.symm).trans
        (map_mul χ p₀_corner ⟨c.1, hp₀_to_e c⟩).symm).trans (congrArg χ hc_l)
    have hr_c : χ ⟨c.1, hp₀_to_e c⟩ * p₀_corner = χ ⟨c.1, hp₀_to_e c⟩ :=
      ((congrArg (χ ⟨c.1, hp₀_to_e c⟩ * ·) hχ.symm).trans
        (map_mul χ ⟨c.1, hp₀_to_e c⟩ p₀_corner).symm).trans (congrArg χ hc_r)
    have hl : p₀_corner.1 * (χ ⟨c.1, hp₀_to_e c⟩).1 = (χ ⟨c.1, hp₀_to_e c⟩).1 :=
      congrArg (fun z : he.Corner ↦ z.1) hl_c
    have hr' : (χ ⟨c.1, hp₀_to_e c⟩).1 * p₀_corner.1 = (χ ⟨c.1, hp₀_to_e c⟩).1 :=
      congrArg (fun z : he.Corner ↦ z.1) hr_c
    rw [hp₀_val] at hl hr'
    exact (Subsemigroup.mem_corner_iff hp₀).mpr ⟨hl, hr'⟩
  let θ : hp₀.Corner ≃ₐ[F] hp₀.Corner :=
    { toFun := fun c ↦ ⟨(φ' ⟨c.1, hp₀_to_e c⟩).1, hχ_mem φ' (hφ'_fix _) c⟩
      invFun := fun c ↦
        ⟨(φ'.symm ⟨c.1, hp₀_to_e c⟩).1,
          hχ_mem φ'.symm (φ'.symm_apply_eq.mpr (hφ'_fix _).symm) c⟩
      left_inv := fun c ↦ Subtype.ext (congrArg (fun z : he.Corner ↦ z.1)
        (φ'.symm_apply_apply ⟨c.1, hp₀_to_e c⟩))
      right_inv := fun c ↦ Subtype.ext (congrArg (fun z : he.Corner ↦ z.1)
        (φ'.apply_symm_apply ⟨c.1, hp₀_to_e c⟩))
      map_mul' := fun c₁ c₂ ↦ Subtype.ext (congrArg (fun z : he.Corner ↦ z.1)
        (map_mul φ' ⟨c₁.1, hp₀_to_e c₁⟩ ⟨c₂.1, hp₀_to_e c₂⟩))
      map_add' := fun c₁ c₂ ↦ Subtype.ext (congrArg (fun z : he.Corner ↦ z.1)
        (map_add φ' ⟨c₁.1, hp₀_to_e c₁⟩ ⟨c₂.1, hp₀_to_e c₂⟩))
      commutes' := fun k ↦ Subtype.ext (by
        have hk_eq : (⟨(algebraMap F hp₀.Corner k).1,
            hp₀_to_e (algebraMap F hp₀.Corner k)⟩ : he.Corner) = k • p₀_corner :=
          Subtype.ext (by
            change (algebraMap F hp₀.Corner k).1 = (k • p₀_corner).1
            rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_smul,
              hp₀_val])
        change (φ' ⟨(algebraMap F hp₀.Corner k).1, _⟩).1 = (algebraMap F hp₀.Corner k).1
        rw [hk_eq, map_smul, hφ'_fix, IsIdempotentElem.Corner.val_smul, hp₀_val,
          IsIdempotentElem.Corner.val_algebraMap]) }
  have hθ_apply : ∀ c : hp₀.Corner, (θ c).1 = (φ' ⟨c.1, hp₀_to_e c⟩).1 := fun _ ↦ rfl
  let eqv := hE₁.algEquivMatrixCorner (k := F) i₀
  let Φ' : A ≃ₐ[F] A := eqv.trans (θ.mapMatrix.trans eqv.symm)
  refine ⟨Φ', fun x ↦ ?_⟩
  have heqv_eq : θ.mapMatrix (eqv x.1) = eqv (φ' x).1 := by
    ext i j; apply Subtype.ext
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    have hleft_zero : ∀ (y : he.Corner) (i : Fin n₁), ¬ i.1 < r → E₁ i₀ i * y.1 = 0 := by
      intro y i hi
      rw [← he.mul_corner_val y, ← mul_assoc]
      conv_lhs => arg 1; arg 2; rw [he_sum]
      rw [Finset.mul_sum, Finset.sum_eq_zero (fun k _ ↦
        hE₁.mul_of_ne i₀ (ι k) (fun h ↦ hi (by rw [congrArg Fin.val h]; exact k.2))), zero_mul]
    have hright_zero : ∀ (y : he.Corner) (j : Fin n₁), ¬ j.1 < r → y.1 * E₁ j i₀ = 0 := by
      intro y j hj
      rw [← he.corner_val_mul y, mul_assoc]
      conv_lhs => arg 2; arg 1; rw [he_sum]
      rw [Finset.sum_mul, Finset.sum_eq_zero (fun k _ ↦
        hE₁.mul_of_ne (ι k) i₀ (fun h ↦ hj (by rw [← congrArg Fin.val h]; exact k.2))), mul_zero]
    by_cases hi : i.1 < r
    · by_cases hj : j.1 < r
      · let a : Fin r := ⟨i.1, hi⟩
        let b : Fin r := ⟨j.1, hj⟩
        let L : he.Corner := emb₁ (Matrix.single r₀ a 1)
        let R : he.Corner := emb₁ (Matrix.single b r₀ 1)
        have hL : L.1 = E₁ i₀ i :=
          (hE₁_eq_emb₁ r₀ a).trans (congrArg₂ E₁ (Fin.ext rfl) (Fin.ext rfl))
        have hR : R.1 = E₁ j i₀ :=
          (hE₁_eq_emb₁ b r₀).trans (congrArg₂ E₁ (Fin.ext rfl) (Fin.ext rfl))
        have h_entry : (⟨((eqv x.1) i j).1, hp₀_to_e ((eqv x.1) i j)⟩ : he.Corner) =
            L * x * R := Subtype.ext (by
          dsimp only [eqv]
          rw [hE₁.val_algEquivMatrixCorner_apply, IsIdempotentElem.Corner.val_mul,
            IsIdempotentElem.Corner.val_mul, hL, hR])
        rw [hθ_apply, h_entry, map_mul, map_mul, hφ'_fix, hφ'_fix]
        dsimp only [eqv]
        rw [hE₁.val_algEquivMatrixCorner_apply, IsIdempotentElem.Corner.val_mul,
          IsIdempotentElem.Corner.val_mul, hL, hR]
      · have h0 : (eqv x.1) i j = 0 := Subtype.ext (by
          dsimp only [eqv]
          rw [hE₁.val_algEquivMatrixCorner_apply, mul_assoc, hright_zero x j hj, mul_zero,
            IsIdempotentElem.Corner.val_zero])
        have h1 : (eqv (φ' x).1) i j = 0 := Subtype.ext (by
          dsimp only [eqv]
          rw [hE₁.val_algEquivMatrixCorner_apply, mul_assoc, hright_zero (φ' x) j hj, mul_zero,
            IsIdempotentElem.Corner.val_zero])
        rw [h0, map_zero, h1]
    · have h0 : (eqv x.1) i j = 0 := Subtype.ext (by
        dsimp only [eqv]
        rw [hE₁.val_algEquivMatrixCorner_apply, hleft_zero x i hi, zero_mul,
          IsIdempotentElem.Corner.val_zero])
      have h1 : (eqv (φ' x).1) i j = 0 := Subtype.ext (by
        dsimp only [eqv]
        rw [hE₁.val_algEquivMatrixCorner_apply, hleft_zero (φ' x) i hi, zero_mul,
          IsIdempotentElem.Corner.val_zero])
      rw [h0, map_zero, h1]
  calc Φ' x.1 = eqv.symm (θ.mapMatrix (eqv x.1)) := rfl
    _ = eqv.symm (eqv (φ' x).1) := congrArg eqv.symm heqv_eq
    _ = (φ' x).1 := eqv.symm_apply_apply (φ' x).1

private theorem exists_diag_algEquiv_of_idem {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : Algebra.IsLocallyMatrix F A) {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (T : Finset A) (heT : e ∈ T) :
    ∃ (n r : ℕ) (_ : 0 < n) (_ : 0 < r) (_ : r ≤ n) (B : Subalgebra F A),
      (T : Set A) ⊆ B ∧ ∃ (heB : e ∈ B) (eB : B ≃ₐ[F] Matrix (Fin n) (Fin n) F),
        eB ⟨e, heB⟩ = Matrix.diagonal (fun i : Fin n ↦ if i.1 < r then (1 : F) else 0) := by
  obtain ⟨n, hn, B, hTB, ⟨eB₀⟩⟩ := hA T
  have heB : e ∈ B := hTB (Finset.mem_coe.mpr heT)
  let P : Matrix (Fin n) (Fin n) F := eB₀ ⟨e, heB⟩
  have hP : IsIdempotentElem P := by
    rw [IsIdempotentElem, ← map_mul]; exact congrArg eB₀ (Subtype.ext he.eq)
  have hP0 : P ≠ 0 := fun h0 ↦
    he0 (congrArg Subtype.val (eB₀.injective (h0.trans (map_zero eB₀).symm)))
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, P.rank = r := ⟨P.rank, rfl⟩
  have hr : 0 < r := hr_eq ▸ rank_pos_of_ne_zero hP0
  have hrn : r ≤ n := hr_eq ▸ Matrix.rank_le_width P
  obtain ⟨U, hU⟩ := exists_conj_diag_prefix_of_idem hP hr_eq
  exact ⟨n, r, hn, hr, hrn, B, hTB, heB, eB₀.trans (unitConjAlgEquiv U), hU⟩

/-- **Lemma II.2.4 (`Lem_II.2.4_new`)**: every automorphism `φ` of a nonzero idempotent corner
`he.Corner` of a unital locally matrix `F`-algebra `A` extends to an automorphism
`Φ : A ≃ₐ[F] A`. -/
theorem lem_II_2_4_new {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : Algebra.IsLocallyMatrix F A) {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (φ : he.Corner ≃ₐ[F] he.Corner) :
    ∃ Φ : A ≃ₐ[F] A, ∀ x : he.Corner, Φ x.1 = (φ x).1 := by
  classical
  obtain ⟨n₁, r, hn₁, hr, hrn₁, B₁, _, heB₁, eB₁, hdiag₁⟩ :=
    exists_diag_algEquiv_of_idem hA he he0 {e} (Finset.mem_singleton_self e)
  let emb₁ := cornerDiagEmb hr hrn₁ he B₁ eB₁ heB₁ hdiag₁
  let S : Finset A :=
    insert e ((Finset.univ.biUnion fun i : Fin r ↦
        Finset.univ.image fun j : Fin r ↦ (emb₁ (Matrix.single i j 1)).1) ∪
      Finset.univ.biUnion fun i : Fin r ↦
        Finset.univ.image fun j : Fin r ↦ (φ (emb₁ (Matrix.single i j 1))).1)
  obtain ⟨_n₂, s, _, hs, hrn₂, B₂, hSB₂, heB₂, eB₂, hdiag₂⟩ :=
    exists_diag_algEquiv_of_idem hA he he0 S (Finset.mem_insert_self e _)
  let emb₂ := cornerDiagEmb hs hrn₂ he B₂ eB₂ heB₂ hdiag₂
  have hemb₂_inj := cornerDiagEmb_injective hs hrn₂ he B₂ eB₂ heB₂ hdiag₂
  let eqv₂ : emb₂.range ≃ₐ[F] Matrix (Fin s) (Fin s) F :=
    (AlgEquiv.ofInjective emb₂ hemb₂_inj).symm
  have hmem_range_B₂ : ∀ (f : Matrix (Fin r) (Fin r) F →ₐ[F] he.Corner),
      (∀ i j : Fin r, (f (Matrix.single i j 1)).1 ∈ B₂) → ∀ M, f M ∈ emb₂.range := by
    intro f hf M
    apply mem_range_cornerDiagEmb_of_mem hs hrn₂ he B₂ eB₂ heB₂ hdiag₂
    rw [matrix_eq_sum_smul_single M]
    simp_rw [map_sum, map_smul, corner_val_sum, IsIdempotentElem.Corner.val_smul]
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦
      Subalgebra.smul_mem _ (hf i j) _
  have hmem₁ : ∀ M, emb₁ M ∈ emb₂.range := hmem_range_B₂ emb₁ fun i j ↦
    hSB₂ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩))))
  have hmem₂ : ∀ M, (φ.toAlgHom.comp emb₁) M ∈ emb₂.range :=
    hmem_range_B₂ (φ.toAlgHom.comp emb₁) fun i j ↦
      hSB₂ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩))))
  let ι₁ := eqv₂.toAlgHom.comp (emb₁.codRestrict emb₂.range hmem₁)
  let ι₂ := eqv₂.toAlgHom.comp ((φ.toAlgHom.comp emb₁).codRestrict emb₂.range hmem₂)
  obtain ⟨V, hV⟩ := Matrix.exists_conj_of_algHom_eq hr hs ι₁ ι₂
  let u_e : (he.Corner)ˣ := Units.map emb₂.toMonoidHom V
  obtain ⟨ψ, hψ⟩ := cornerInnerConjExtension (F := F) he u_e
  let ψ_corner : he.Corner ≃ₐ[F] he.Corner := unitConjAlgEquiv u_e
  let φ' : he.Corner ≃ₐ[F] he.Corner := φ.trans ψ_corner.symm
  have hφ'_fix : ∀ M : Matrix (Fin r) (Fin r) F, φ' (emb₁ M) = emb₁ M := fun M ↦ by
    have hV_M : u_e * emb₁ M * u_e⁻¹ = φ (emb₁ M) := by
      have h1 : emb₂ (ι₁ M) = emb₁ M := congrArg Subtype.val
        ((AlgEquiv.ofInjective emb₂ hemb₂_inj).apply_symm_apply ⟨emb₁ M, hmem₁ M⟩)
      have h2 : emb₂ (ι₂ M) = φ (emb₁ M) := congrArg Subtype.val
        ((AlgEquiv.ofInjective emb₂ hemb₂_inj).apply_symm_apply ⟨φ (emb₁ M), hmem₂ M⟩)
      have hu_val : (u_e : he.Corner) = emb₂ V.val := Units.coe_map emb₂.toMonoidHom V
      have hu_inv : ((u_e⁻¹ : (he.Corner)ˣ) : he.Corner) = emb₂ (↑V⁻¹) := by
        dsimp only [u_e]; rw [← map_inv, Units.coe_map]; rfl
      calc u_e * emb₁ M * u_e⁻¹
          = emb₂ V.val * emb₂ (ι₁ M) * emb₂ (↑V⁻¹) := by rw [hu_val, hu_inv, h1]
        _ = emb₂ (V.val * ι₁ M * ↑V⁻¹) := by rw [← map_mul, ← map_mul]
        _ = φ (emb₁ M) := by rw [hV M, h2]
    exact ψ_corner.symm_apply_eq.mpr hV_M.symm
  obtain ⟨Φ', hΦ'⟩ := corner_algEquiv_extend_of_fix hn₁ hr hrn₁ he B₁ eB₁ heB₁ hdiag₁ φ' hφ'_fix
  refine ⟨Φ'.trans ψ, fun x ↦ ?_⟩
  calc (Φ'.trans ψ) x.1 = ψ (Φ' x.1) := rfl
    _ = (ψ_corner (φ' x)).1 := by rw [hΦ' x]; exact hψ (φ' x)
    _ = (φ x).1 := congrArg Subtype.val (ψ_corner.apply_symm_apply (φ x))

end CornerExtension

/-! ### 4. Explicit Dyadic Spectrum Computations (`Spec_M_inf`) -/

section DyadicSpectrum

private theorem divNat_dyadicSupernatural (b : ℕ+) :
    divNat dyadicSupernatural b = dyadicSupernatural := by
  ext p; rw [divNat_apply]
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  by_cases hp : p = p₂
  · subst hp; rw [dyadicSupernatural_def]
    change primePower p₂ ⊤ p₂ - ofNat b p₂ = primePower p₂ ⊤ p₂
    rw [primePower_apply_self, ofNat_apply]; exact WithTop.top_sub_coe
  · rw [dyadicSupernatural_def, primePower_apply_of_ne hp]; exact zero_tsub _

private theorem two_pow_mem_omegaSet_dyadic (k : ℕ) :
    (⟨2 ^ k, pow_pos (by decide) k⟩ : ℕ+) ∈ omegaSet dyadicSupernatural := by
  let m : ℕ+ := ⟨2 ^ k, pow_pos (by decide) k⟩
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine mem_omegaSet_iff.mpr (le_iff.mpr fun p ↦ ?_)
  change ofNat m p ≤ dyadicSupernatural p
  by_cases hp : p = p₂
  · subst hp; rw [dyadicSupernatural_apply_two]; exact le_top
  · rw [dyadicSupernatural_def, primePower_apply_of_ne hp, ofNat_apply_eq_factorization]
    have hnd : ¬ (p : ℕ) ∣ (m : ℕ) := fun hdiv ↦ hp (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp (p.2.dvd_of_dvd_pow hdiv)))
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero]

private theorem exists_matrixDegree_dvd_of_dyadic (F : Type*) [Field F] (k : ℕ) :
    ∃ d ∈ Algebra.matrixDegreeSet F (Algebra.dyadicLocallyMatrixAlgebra F), 2 ^ k ∣ (d : ℕ) := by
  cases k with
  | zero =>
      obtain ⟨d, hd, B, _, ⟨eB⟩⟩ := (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F) ∅
      exact ⟨⟨d, hd⟩, ⟨B, ⟨eB⟩⟩, one_dvd d⟩
  | succ m =>
      let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
      have hlt : (m : ℕ∞) <
          (⨆ d ∈ Algebra.matrixDegreeSet F (Algebra.dyadicLocallyMatrixAlgebra F),
            TauCeti.Supernatural.ofNat d) p₂ := by
        rw [← Algebra.steinitzNumber_def, Algebra.steinitzNumber_dyadicLocallyMatrixAlgebra,
          dyadicSupernatural_apply_two]
        exact ENat.natCast_lt_top m
      rw [TauCeti.Supernatural.iSup_apply] at hlt
      obtain ⟨d, hd⟩ := lt_iSup_iff.mp hlt
      rw [TauCeti.Supernatural.iSup_apply] at hd
      obtain ⟨hd_mem, hd_lt⟩ := lt_iSup_iff.mp hd
      rw [ofNat_apply_eq_factorization, Nat.cast_lt] at hd_lt
      exact ⟨d, hd_mem,
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two d.ne_zero).mpr hd_lt⟩

private theorem rank_diagonal_prefix {F : Type*} [Field F] {r d : ℕ} (hrd : r ≤ d) :
    (Matrix.diagonal (fun i : Fin d ↦ if i.1 < r then (1 : F) else 0)).rank = r := by
  classical
  rw [Matrix.rank_diagonal]
  have heq : { i : Fin d // (if i.1 < r then (1 : F) else 0) ≠ 0 } ≃ Fin r :=
    { toFun := fun i ↦ ⟨i.1.1, by have hi := i.2; by_contra h; simp [h] at hi⟩
      invFun := fun k ↦ ⟨Fin.castLE hrd k, by simp [k.2]⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

private theorem single_zero_eq_diagonal_one {F : Type*} [Field F] {k : ℕ} (hk : 0 < k) :
    Matrix.single ⟨0, hk⟩ ⟨0, hk⟩ (1 : F) =
      Matrix.diagonal (fun i : Fin k ↦ if i.1 < 1 then (1 : F) else 0) := by
  ext i j
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;>
    simp [Matrix.diagonal_apply, Fin.ext_iff]

/-- **Spectrum of the dyadic CAR algebra**: `spec F (Algebra.dyadicLocallyMatrixAlgebra F)`
equals the infinite-type saturated set `satInftySet dyadicSupernatural`. -/
theorem spec_dyadicLocallyMatrixAlgebra (F : Type*) [Field F] :
    spec F (Algebra.dyadicLocallyMatrixAlgebra F) =
      satInftySet TauCeti.Supernatural.dyadicSupernatural := by
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  have hA := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have hst := Algebra.steinitzNumber_dyadicLocallyMatrixAlgebra F
  apply Set.Subset.antisymm
  · intro s hs
    rcases mem_spec_iff.mp hs with ⟨e, he, he0, rfl⟩
    obtain ⟨n, hn, B, hBe, ⟨eB⟩⟩ := hA {e}
    have heB : e ∈ B := hBe (Finset.mem_coe.mpr (Finset.mem_singleton_self e))
    have hP0 : eB ⟨e, heB⟩ ≠ 0 := fun h0 ↦
      he0 (congrArg Subtype.val (eB.injective (h0.trans (map_zero eB).symm)))
    have hr : 0 < (eB ⟨e, heB⟩).rank := rank_pos_of_ne_zero hP0
    have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hA hn hr B eB he heB rfl
    rw [hst] at hcorn
    let n' : ℕ+ := ⟨n, hn⟩
    have hn_mem : n' ∈ omegaSet dyadicSupernatural := by
      refine mem_omegaSet_iff.mpr ?_
      rw [← hst, Algebra.steinitzNumber_def]
      exact le_iSup₂ (f := fun d _ ↦ ofNat d) n' ⟨B, ⟨eB⟩⟩
    exact ⟨⟨(eB ⟨e, heB⟩).rank, hr⟩, n', hn_mem, (eq_ratMul_iff hn_mem).mpr hcorn⟩
  · intro t ht
    rcases mem_satInftySet_iff.mp ht with ⟨a, b, _, rfl⟩
    obtain ⟨d, ⟨B, ⟨eB⟩⟩, q, hd_eq⟩ := exists_matrixDegree_dvd_of_dyadic F (a : ℕ)
    have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd_eq
    let r := (a : ℕ) * q
    have hr : 0 < r := Nat.mul_pos a.pos hq
    have hrd : r ≤ (d : ℕ) :=
      hd_eq ▸ Nat.mul_le_mul_right q (Nat.lt_pow_self (by decide : 1 < 2)).le
    let P : Matrix (Fin d) (Fin d) F :=
      Matrix.diagonal (fun i : Fin d ↦ if i.1 < r then (1 : F) else 0)
    have hP : IsIdempotentElem P := by
      rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
    have hP0 : P ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun h0 ⟨0, d.pos⟩) ⟨0, d.pos⟩; simp [P, hr] at this
    let e : A := (eB.symm P : A)
    have he : IsIdempotentElem e := by
      rw [IsIdempotentElem, ← Subalgebra.coe_mul, ← map_mul, hP.eq]
    have he0 : e ≠ 0 := fun h0 ↦ hP0 (eB.symm.injective
      (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero eB.symm)).symm)))
    have heB : e ∈ B := (eB.symm P).2
    have hrank : (eB ⟨e, heB⟩).rank = r := by
      have h1 : eB ⟨e, heB⟩ = P := eB.apply_symm_apply P
      rw [h1, rank_diagonal_prefix hrd]
    have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hA d.pos hr B eB he heB hrank
    rw [hst] at hcorn
    let m : ℕ+ := ⟨2 ^ (a : ℕ), pow_pos (by decide) (a : ℕ)⟩
    let q' : ℕ+ := ⟨q, hq⟩
    have hd_eq' : (⟨(d : ℕ), d.pos⟩ : ℕ+) = q' * m := PNat.eq (hd_eq.trans (Nat.mul_comm _ _))
    have hr_eq' : (⟨r, hr⟩ : ℕ+) = q' * a := PNat.eq (Nat.mul_comm _ _)
    rw [hd_eq', hr_eq', ofNat_mul, ofNat_mul, mul_assoc, mul_assoc] at hcorn
    have hmcorn := ofNat_mul_left_cancel q' hcorn
    have hm_mem : m ∈ omegaSet dyadicSupernatural := two_pow_mem_omegaSet_dyadic (a : ℕ)
    have hst_eq : Algebra.steinitzNumber F he.Corner = ratMul a m dyadicSupernatural :=
      (eq_ratMul_iff hm_mem).mpr hmcorn
    have hrat_eq : ratMul a b dyadicSupernatural = ratMul a m dyadicSupernatural := by
      rw [ratMul_def, ratMul_def, divNat_dyadicSupernatural b, divNat_dyadicSupernatural m]
    exact mem_spec_iff.mpr ⟨e, he, he0, hst_eq.trans hrat_eq.symm⟩

/-- **Closed-interval characterization of the dyadic spectrum**:
`spec F (Algebra.dyadicLocallyMatrixAlgebra F) = satClosedSet 1 dyadicSupernatural`. -/
theorem spec_dyadicLocallyMatrixAlgebra_eq_satClosedSet (F : Type*) [Field F] :
    spec F (Algebra.dyadicLocallyMatrixAlgebra F) =
      satClosedSet 1 TauCeti.Supernatural.dyadicSupernatural := by
  rw [spec_dyadicLocallyMatrixAlgebra]
  ext t; simp only [mem_satInftySet_iff, mem_satClosedSet_iff]; constructor
  · rintro ⟨a, b, _, rfl⟩
    let b' : ℕ+ := ⟨2 ^ (a : ℕ), pow_pos (by decide) (a : ℕ)⟩
    have hb' : b' ∈ omegaSet dyadicSupernatural := two_pow_mem_omegaSet_dyadic (a : ℕ)
    have hle : ((a : ℕ) : ℝ) ≤ 1 * ((b' : ℕ) : ℝ) := by
      rw [one_mul]; exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2)).le
    refine ⟨a, b', hb', hle, ?_⟩
    rw [ratMul_def, ratMul_def, divNat_dyadicSupernatural b, divNat_dyadicSupernatural b']
  · rintro ⟨a, b, hb, _, h⟩; exact ⟨a, b, hb, h⟩

private def matrixMatrixAlgEquiv {F : Type*} [Field F] (m n : ℕ) :
    Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) F) ≃ₐ[F]
      Matrix (Fin (m * n)) (Fin (m * n)) F :=
  let b1 : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) F) ≃ₐ[F]
      Matrix (Fin m × Fin n) (Fin m × Fin n) F :=
    { toFun := fun M p q ↦ M p.1 q.1 p.2 q.2
      invFun := fun N i j a b ↦ N (i, a) (j, b)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun M₁ M₂ ↦ by
        ext p q
        change ((M₁ * M₂) p.1 q.1) p.2 q.2 =
          (Matrix.of (fun (r s : Fin m × Fin n) ↦ M₁ r.1 s.1 r.2 s.2) *
            Matrix.of (fun (r s : Fin m × Fin n) ↦ M₂ r.1 s.1 r.2 s.2)) p q
        rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Matrix.mul_apply, Matrix.of_apply]
      map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        change (algebraMap F (Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) F)) c) i₁ i₂ k₁ k₂ =
          (algebraMap F (Matrix (Fin m × Fin n) (Fin m × Fin n) F) c) (i₁, k₁) (i₂, k₂)
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Prod.mk.injEq]
        by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk, Matrix.one_apply] }
  b1.trans (Matrix.reindexAlgEquiv F F finProdFinEquiv)

private theorem isLocallyMatrix_matrix_alg {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : Algebra.IsLocallyMatrix F A) {k : ℕ} (hk : 0 < k) :
    Algebra.IsLocallyMatrix F (Matrix (Fin k) (Fin k) A) := by
  classical
  intro S
  let S_A : Finset A := Finset.univ.image fun q : S × (Fin k × Fin k) ↦ q.1.1 q.2.1 q.2.2
  obtain ⟨d, hd, D, hSD, ⟨φ⟩⟩ := hA S_A
  let inclD : Matrix (Fin k) (Fin k) D →ₐ[F] Matrix (Fin k) (Fin k) A := D.val.mapMatrix
  have hinj : Function.Injective inclD := fun M₁ M₂ h ↦ by
    ext i j; exact congrFun (congrFun h i) j
  refine ⟨k * d, Nat.mul_pos hk hd, inclD.range, fun X hxX ↦ ?_,
    ⟨(AlgEquiv.ofInjective inclD hinj).symm.trans (φ.mapMatrix.trans (matrixMatrixAlgEquiv k d))⟩⟩
  refine ⟨Matrix.of fun i j ↦ ⟨X i j, hSD (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
    (Finset.mem_univ ((⟨X, Finset.mem_coe.mp hxX⟩ : S), (i, j)))))⟩, ?_⟩
  ext i j; rfl

private theorem steinitzNumber_matrix_alg {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : Algebra.IsLocallyMatrix F A) {k : ℕ} (hk : 0 < k) :
    Algebra.steinitzNumber F (Matrix (Fin k) (Fin k) A) =
      TauCeti.Supernatural.ofNat ⟨k, hk⟩ * Algebra.steinitzNumber F A := by
  have : Nontrivial A := hA.isNonUnitalLocallyMatrix.nontrivial
  let hM := isLocallyMatrix_matrix_alg hA hk
  let i₀ : Fin k := ⟨0, hk⟩
  let ι₀ : Matrix (Fin k) (Fin k) F →ₐ[F] Matrix (Fin k) (Fin k) A :=
    (Algebra.ofId F A).mapMatrix
  have hι₀_inj : Function.Injective ι₀ := fun M N h ↦ by
    ext i j; exact (RingHom.injective (Algebra.ofId F A).toRingHom) (congrFun (congrFun h i) j)
  let eB : ι₀.range ≃ₐ[F] Matrix (Fin k) (Fin k) F := (AlgEquiv.ofInjective ι₀ hι₀_inj).symm
  let p : Matrix (Fin k) (Fin k) A := Matrix.single i₀ i₀ (1 : A)
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hx ↦ by simp [p, hx.symm])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    by_cases hi : i = i₀
    · subst hi; by_cases hj : j = i₀
      · subst hj; simp [p]
      · simp [p, Ne.symm hj]
    · simp [p, Ne.symm hi]
  have hsingle : ι₀ (Matrix.single i₀ i₀ (1 : F)) = p := by
    ext i j; by_cases hi : i = i₀
    · subst hi; by_cases hj : j = i₀
      · subst hj; simp [ι₀, p]
      · simp [ι₀, p, Ne.symm hj]
    · simp [ι₀, p, Ne.symm hi]
  have hpB : p ∈ ι₀.range := ⟨Matrix.single i₀ i₀ (1 : F), hsingle⟩
  have hrank : (eB ⟨p, hpB⟩).rank = 1 := by
    have h1 : eB ⟨p, hpB⟩ = Matrix.single i₀ i₀ (1 : F) :=
      (congrArg eB (Subtype.ext hsingle.symm)).trans (eB.apply_symm_apply _)
    rw [h1, single_zero_eq_diagonal_one hk, rank_diagonal_prefix hk]
  have hsingle_mul : ∀ a : A, p * Matrix.single i₀ i₀ a = Matrix.single i₀ i₀ a ∧
      Matrix.single i₀ i₀ a * p = Matrix.single i₀ i₀ a := fun a ↦ by
    refine ⟨?_, ?_⟩ <;> ext i j <;>
      (rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hx ↦ by simp [p, hx.symm])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)];
       by_cases hi : i = i₀
       · subst hi; by_cases hj : j = i₀
         · subst hj; simp [p]
         · simp [p, Ne.symm hj]
       · simp [p, Ne.symm hi])
  have hcorner : hp.Corner ≃ₐ[F] A :=
    { toFun := fun x ↦ x.1 i₀ i₀
      invFun := fun a ↦
        ⟨Matrix.single i₀ i₀ a, (Subsemigroup.mem_corner_iff hp).mpr (hsingle_mul a)⟩
      left_inv := fun x ↦ Subtype.ext (by
        have hx : p * x.1 * p = x.1 := by rw [hp.mul_corner_val, hp.corner_val_mul]
        ext i j; rw [← hx]
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hl ↦ by simp [p, hl.symm])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hl ↦ by simp [p, hl.symm])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        by_cases hi : i = i₀
        · subst hi; by_cases hj : j = i₀
          · subst hj; simp [p]
          · simp [p, Ne.symm hj]
        · simp [p, Ne.symm hi])
      right_inv := fun a ↦ by simp
      map_mul' := fun x y ↦ by
        change (x.1 * y.1) i₀ i₀ = x.1 i₀ i₀ * y.1 i₀ i₀
        have hy_zero : ∀ j : Fin k, j ≠ i₀ → y.1 j i₀ = 0 := fun j hj ↦ by
          have h := congrFun (congrFun (hp.mul_corner_val y) j) i₀
          rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hl ↦ by simp [p, hl.symm])
            (fun h' ↦ absurd (Finset.mem_univ i₀) h')] at h
          simpa [p, hj.symm] using h.symm
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀
          (fun j _ hj ↦ by rw [hy_zero j hj, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        rw [IsIdempotentElem.Corner.val_algebraMap, Matrix.smul_apply]
        dsimp only [p]; simp [Algebra.algebraMap_eq_smul_one] }
  have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hM hk Nat.one_pos ι₀.range eB hp hpB
    hrank
  let u1 : ℕ+ := ⟨1, Nat.one_pos⟩
  change ofNat ⟨k, hk⟩ * Algebra.steinitzNumber F hp.Corner =
    ofNat u1 * Algebra.steinitzNumber F (Matrix (Fin k) (Fin k) A) at hcorn
  have hu1 : u1 = 1 := rfl
  rw [hu1, ofNat_one, one_mul, steinitzNumber_congr_algEquiv hcorner] at hcorn
  exact hcorn.symm

private noncomputable def cornerDiagProjAlgEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (n : ℕ) :
    (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := A) (Finset.range n)).Corner
      ≃ₐ[F] Matrix (Fin n) (Fin n) A where
  toFun x := Matrix.of fun a b ↦ x.1.entry a.1 b.1
  invFun M := ⟨∑ a : Fin n, ∑ b : Fin n, Matrix.FinSuppMatrix.single a.1 b.1 (M a b),
    (Subsemigroup.mem_corner_iff
      (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := A) (Finset.range n))).mpr
      ⟨by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact Matrix.FinSuppMatrix.diagProj_mul_eq_self
            ((Matrix.FinSuppMatrix.rowSupport_single_subset _ _ _).trans
              (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr a.2))),
       by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact Matrix.FinSuppMatrix.mul_diagProj_eq_self
            ((Matrix.FinSuppMatrix.colSupport_single_subset _ _ _).trans
              (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr b.2)))⟩⟩
  left_inv x := Subtype.ext (by
    have hx := (Subsemigroup.mem_corner_iff
      (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := A)
        (Finset.range n))).mp x.2
    have hrow := Matrix.FinSuppMatrix.rowSupport_subset_of_diagProj_mul_eq hx.1
    have hcol := Matrix.FinSuppMatrix.colSupport_subset_of_mul_diagProj_eq hx.2
    calc (∑ a : Fin n, ∑ b : Fin n, Matrix.FinSuppMatrix.single a.1 b.1 (x.1.entry a.1 b.1))
        = ∑ a : Fin n, ∑ b ∈ Finset.range n,
            Matrix.FinSuppMatrix.single a.1 b (x.1.entry a.1 b) :=
            Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_eq_sum_range
              (fun b ↦ Matrix.FinSuppMatrix.single a.1 b (x.1.entry a.1 b)) n
      _ = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            Matrix.FinSuppMatrix.single a b (x.1.entry a b) :=
            Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b ∈ Finset.range n,
              Matrix.FinSuppMatrix.single a b (x.1.entry a b)) n
      _ = x.1 := Matrix.FinSuppMatrix.sum_single_eq_of_subset hrow hcol)
  right_inv M := by
    ext a b
    simp only [Matrix.of_apply, Matrix.FinSuppMatrix.entry_sum, Matrix.FinSuppMatrix.entry_single]
    rw [Finset.sum_eq_single a
      (fun _ _ ha' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Fin.val_ne_of_ne ha'])
      (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun _ _ hb' ↦ by simp [Fin.val_ne_of_ne hb'])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  map_mul' x y := by
    ext a b
    have hcol_x := Matrix.FinSuppMatrix.colSupport_subset_of_mul_diagProj_eq
      ((Subsemigroup.mem_corner_iff
        (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := A)
          (Finset.range n))).mp x.2).2
    simp only [Matrix.of_apply, Matrix.mul_apply, IsIdempotentElem.Corner.val_mul]
    rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_colSupport_subset hcol_x,
      ← Fin.sum_univ_eq_sum_range]
  map_add' _ _ := by ext a b; simp [Matrix.FinSuppMatrix.entry_add]
  commutes' c := by
    ext a b
    change ((c • Matrix.FinSuppMatrix.diagProj (Λ := ℕ) (S := A)
      (Finset.range n)).entry a.1 b.1) = (algebraMap F (Matrix (Fin n) (Fin n) A) c) a b
    rw [Matrix.FinSuppMatrix.entry_smul, Matrix.FinSuppMatrix.entry_diagProj,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [a.2]
    · simp [hab, Fin.val_ne_of_ne hab]

/-- **Spectrum of the infinite matrix stabilization `M_∞(A)`**:
`spec F (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F))` equals
`satInftySet dyadicSupernatural`. -/
theorem spec_finSuppMatrix_dyadic (F : Type*) [Field F] :
    spec F (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)) =
      satInftySet TauCeti.Supernatural.dyadicSupernatural := by
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  have hA := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have hst := Algebra.steinitzNumber_dyadicLocallyMatrixAlgebra F
  have hrk := Algebra.rank_dyadicLocallyMatrixAlgebra_eq_aleph0 F
  have : Nontrivial A := hA.isNonUnitalLocallyMatrix.nontrivial
  let e : ℕ → Matrix.FinSuppMatrix ℕ A := fun i ↦
    Matrix.FinSuppMatrix.diagProj (Finset.range (2 ^ i))
  have he : ∀ i, IsIdempotentElem (e i) := fun i ↦
    Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Finset.range (2 ^ i))
  have he0 : ∀ i, e i ≠ 0 := fun i h0 ↦ by
    have h := congrArg (fun M : Matrix.FinSuppMatrix ℕ A ↦ M.entry 0 0) h0
    rw [Matrix.FinSuppMatrix.entry_diagProj,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, Finset.mem_range.mpr (pow_pos (by decide) i)⟩
        hn),
      Matrix.FinSuppMatrix.entry_zero] at h
    exact one_ne_zero h
  have hmono : ∀ i, (Subsemigroup.corner (e i) : Set (Matrix.FinSuppMatrix ℕ A)) ⊆
      Subsemigroup.corner (e (i + 1)) := fun i x hx ↦ by
    have hx' := (Subsemigroup.mem_corner_iff (he i)).mp hx
    rw [SetLike.mem_coe, Subsemigroup.mem_corner_iff (he (i + 1))]
    have hsub : Finset.range (2 ^ i) ⊆ Finset.range (2 ^ (i + 1)) :=
      Finset.range_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ i))
    exact ⟨Matrix.FinSuppMatrix.diagProj_mul_eq_self
        ((Matrix.FinSuppMatrix.rowSupport_subset_of_diagProj_mul_eq hx'.1).trans hsub),
      Matrix.FinSuppMatrix.mul_diagProj_eq_self
        ((Matrix.FinSuppMatrix.colSupport_subset_of_mul_diagProj_eq hx'.2).trans hsub)⟩
  have hcov : ∀ x : Matrix.FinSuppMatrix ℕ A, ∃ i, x ∈ Subsemigroup.corner (e i) := fun x ↦ by
    let m := (x.rowSupport ∪ x.colSupport).sup id + 1
    refine ⟨m, (Subsemigroup.mem_corner_iff (he m)).mpr ?_⟩
    have hsub : x.rowSupport ∪ x.colSupport ⊆ Finset.range (2 ^ m) := fun k hk ↦
      Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans
        (Nat.lt_pow_self (by decide : 1 < 2)))
    exact ⟨Matrix.FinSuppMatrix.diagProj_mul_eq_self (Finset.subset_union_left.trans hsub),
      Matrix.FinSuppMatrix.mul_diagProj_eq_self (Finset.subset_union_right.trans hsub)⟩
  have he_eqv : ∀ i, Nonempty ((he i).Corner ≃ₐ[F] A) := fun i ↦ by
    have hM_inf := Algebra.IsLocallyMatrix.isNonUnitalLocallyMatrix_finSuppMatrix (Λ := ℕ) hA
    have hloc := Algebra.IsNonUnitalLocallyMatrix.isLocallyMatrix_corner hM_inf (he i) (he0 i)
    have hrk_i : Module.rank F (he i).Corner ≤ Cardinal.aleph0 := by
      let incl : (he i).Corner →ₗ[F] Matrix.FinSuppMatrix ℕ A :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (incl.rank_le_of_injective Subtype.val_injective).trans
        (Matrix.FinSuppMatrix.rank_le_aleph0 hrk.le)
    let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
    let m : ℕ+ := ⟨2 ^ i, pow_pos (by decide) i⟩
    have hst_i : Algebra.steinitzNumber F (he i).Corner = dyadicSupernatural := by
      rw [steinitzNumber_congr_algEquiv (cornerDiagProjAlgEquiv (2 ^ i)),
        steinitzNumber_matrix_alg hA (pow_pos (by decide) i), hst]
      change ofNat m * dyadicSupernatural = dyadicSupernatural
      ext p; by_cases hp : p = p₂
      · subst hp; rw [Supernatural.mul_apply, dyadicSupernatural_apply_two, add_top]
      · have hnd : ¬ (p : ℕ) ∣ (m : ℕ) := fun hdiv ↦ hp (Subtype.ext
          ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp (p.2.dvd_of_dvd_pow hdiv)))
        rw [Supernatural.mul_apply, dyadicSupernatural_def, primePower_apply_of_ne hp,
          ofNat_apply_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hnd,
          Nat.cast_zero, add_zero]
    exact (Algebra.isLocallyMatrix_algEquiv_of_rank_le_aleph0 hloc hA hrk_i hrk.le).mpr
      (hst_i.trans hst.symm)
  rw [lem_II_2_2_new e he he0 hmono hcov]
  have hspec_i : ∀ i, spec F (he i).Corner = satInftySet dyadicSupernatural := fun i ↦ by
    obtain ⟨φ⟩ := he_eqv i; rw [spec_congr_algEquiv φ, spec_dyadicLocallyMatrixAlgebra]
  simp_rw [hspec_i, Set.iUnion_const]

end DyadicSpectrum

/-! ### 5. Standard-Lean-Axioms Refutations of `Lem_II.2.5_new`–`Lem_II.2.7_new` -/

section Refutations
universe u

private def oneCornerAlgEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A] :
    (IsIdempotentElem.one (M := A)).Corner ≃ₐ[F] A where
  toFun x := x.1
  invFun a := ⟨a, (Subsemigroup.mem_corner_iff IsIdempotentElem.one).mpr ⟨one_mul a, mul_one a⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := by
    rw [IsIdempotentElem.Corner.val_algebraMap, Algebra.algebraMap_eq_smul_one]

private theorem exists_rank_one_idem_ne_one (F : Type u) [Field F] :
    ∃ (e₂ : Algebra.dyadicLocallyMatrixAlgebra F) (he₂ : IsIdempotentElem e₂),
      e₂ ≠ 0 ∧ e₂ ≠ 1 ∧
      Nonempty ((IsIdempotentElem.one (M := Algebra.dyadicLocallyMatrixAlgebra F)).Corner ≃ₐ[F]
        he₂.Corner) := by
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  have hA := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have hst := Algebra.steinitzNumber_dyadicLocallyMatrixAlgebra F
  have hrk := Algebra.rank_dyadicLocallyMatrixAlgebra_eq_aleph0 F
  obtain ⟨d, ⟨B, ⟨eB⟩⟩, h2d⟩ := exists_matrixDegree_dvd_of_dyadic F 1
  have hd2 : 2 ≤ (d : ℕ) := Nat.le_of_dvd d.pos (by simpa using h2d)
  let i₀ : Fin d := ⟨0, d.pos⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let P : Matrix (Fin d) (Fin d) F := Matrix.single i₀ i₀ (1 : F)
  have hP : IsIdempotentElem P := by
    rw [IsIdempotentElem]; ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hx ↦ by simp [P, hx.symm])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    by_cases ha : a = i₀
    · subst ha; by_cases hb : b = i₀
      · subst hb; simp [P]
      · simp [P, Ne.symm hb]
    · simp [P, Ne.symm ha]
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 i₀) i₀; simp [P] at this
  let e₂ : A := (eB.symm P : A)
  have he₂ : IsIdempotentElem e₂ := by
    rw [IsIdempotentElem, ← Subalgebra.coe_mul, ← map_mul, hP.eq]
  have he₂0 : e₂ ≠ 0 := fun h0 ↦ hP0 (eB.symm.injective
    (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero eB.symm)).symm)))
  have he₂1 : e₂ ≠ 1 := fun h1 ↦ by
    have hP1 : P = 1 := (eB.symm_apply_eq.mp (Subtype.ext h1 : eB.symm P = (1 : B))).trans
      (map_one eB)
    have := congrFun (congrFun hP1 i₁) i₁; simp [P, i₀, i₁, Fin.ext_iff] at this
  have he₂B : e₂ ∈ B := (eB.symm P).2
  have hrank : (eB ⟨e₂, he₂B⟩).rank = 1 := by
    have h1 : eB ⟨e₂, he₂B⟩ = P := eB.apply_symm_apply P
    rw [h1, show P = Matrix.single i₀ i₀ (1 : F) from rfl, single_zero_eq_diagonal_one d.pos,
      rank_diagonal_prefix d.pos]
  have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hA d.pos Nat.one_pos B eB he₂ he₂B
    hrank
  rw [hst] at hcorn
  have hd_mem : d ∈ omegaSet dyadicSupernatural := by
    refine mem_omegaSet_iff.mpr ?_
    rw [← hst, Algebra.steinitzNumber_def]
    exact le_iSup₂ (f := fun m _ ↦ ofNat m) d ⟨B, ⟨eB⟩⟩
  have hst₂ : Algebra.steinitzNumber F he₂.Corner = dyadicSupernatural := by
    let u1 : ℕ+ := ⟨1, Nat.one_pos⟩
    change ofNat d * Algebra.steinitzNumber F he₂.Corner = ofNat u1 * dyadicSupernatural at hcorn
    have hu1 : u1 = 1 := rfl
    rw [hu1, ofNat_one, one_mul] at hcorn
    exact ((eq_divNat_iff hd_mem).mpr hcorn).trans (divNat_dyadicSupernatural d)
  have hloc₂ : Algebra.IsLocallyMatrix F he₂.Corner :=
    Algebra.IsLocallyMatrix.isLocallyMatrix_corner hA d.pos Nat.one_pos B eB he₂ he₂B hrank
  have hrk₁ : Module.rank F (IsIdempotentElem.one (M := A)).Corner ≤ Cardinal.aleph0 := by
    rw [(oneCornerAlgEquiv (F := F) (A := A)).toLinearEquiv.rank_eq, hrk]
  have hrk₂ : Module.rank F he₂.Corner ≤ Cardinal.aleph0 := by
    let incl : he₂.Corner →ₗ[F] A :=
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (incl.rank_le_of_injective Subtype.val_injective).trans hrk.le
  have hst₁ : Algebra.steinitzNumber F (IsIdempotentElem.one (M := A)).Corner =
      dyadicSupernatural := by
    rw [steinitzNumber_congr_algEquiv (oneCornerAlgEquiv (F := F) (A := A)), hst]
  exact ⟨e₂, he₂, he₂0, he₂1, (Algebra.isLocallyMatrix_algEquiv_of_rank_le_aleph0
    (Algebra.isLocallyMatrix_of_algEquiv F hA (oneCornerAlgEquiv (F := F) (A := A)).symm)
    hloc₂ hrk₁ hrk₂).mpr (hst₁.trans hst₂.symm)⟩

/-- **Case-2 refutation of `Lem_II.2.5_new` (`main.tex:407–408`)**: not every isomorphism between
corners `e₁ A e₁ ≃ₐ[F] e₂ A e₂` of a unital locally matrix `F`-algebra `A` extends to an
automorphism of `A`. Witnessed over any field `F` by `A = Algebra.dyadicLocallyMatrixAlgebra F`,
`e₁ = 1`, and a rank-`1` matrix unit idempotent `e₂`. -/
theorem not_lem_II_2_5_new (F : Type u) [Field F] :
    ¬ ∀ (A : Type u) [Ring A] [Algebra F A],
      Algebra.IsLocallyMatrix F A →
      ∀ {e₁ e₂ : A} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂),
        e₁ ≠ 0 → e₂ ≠ 0 →
        ∀ (φ : he₁.Corner ≃ₐ[F] he₂.Corner),
          ∃ Φ : A ≃ₐ[F] A, ∀ x : he₁.Corner, Φ x.1 = (φ x).1 := by
  intro H
  have : Nontrivial (Algebra.dyadicLocallyMatrixAlgebra F) :=
    (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F).isNonUnitalLocallyMatrix.nontrivial
  obtain ⟨e₂, he₂, he₂0, he₂1, ⟨φ⟩⟩ := exists_rank_one_idem_ne_one F
  obtain ⟨Φ, hΦ⟩ := H (Algebra.dyadicLocallyMatrixAlgebra F)
    (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F)
    IsIdempotentElem.one he₂ one_ne_zero he₂0 φ
  have h1 := hΦ 1
  change Φ 1 = (φ 1).1 at h1
  rw [map_one Φ, map_one φ, IsIdempotentElem.Corner.val_one] at h1
  exact he₂1 h1.symm

/-- **Case-2 refutation of `Lem_II.2.6_new` (`main.tex:416`)**: not every isomorphism between
corners `e A e ≃ₐ[F] f B f` of isomorphic unital locally matrix `F`-algebras extends to an
isomorphism `A ≃ₐ[F] B`. Witnessed over any field `F` by `A = B = dyadicLocallyMatrixAlgebra F`,
`e = 1`, and a rank-`1` matrix unit idempotent `f`. -/
theorem not_lem_II_2_6_new (F : Type u) [Field F] :
    ¬ ∀ (A B : Type u) [Ring A] [Algebra F A] [Ring B] [Algebra F B],
      Algebra.IsLocallyMatrix F A → Algebra.IsLocallyMatrix F B →
      Nonempty (A ≃ₐ[F] B) →
      ∀ {e : A} {f : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f),
        e ≠ 0 → f ≠ 0 →
        ∀ (ψ : he.Corner ≃ₐ[F] hf.Corner),
          ∃ Φ : A ≃ₐ[F] B, ∀ x : he.Corner, Φ x.1 = (ψ x).1 := by
  intro H
  have : Nontrivial (Algebra.dyadicLocallyMatrixAlgebra F) :=
    (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F).isNonUnitalLocallyMatrix.nontrivial
  obtain ⟨f, hf, hf0, hf1, ⟨ψ⟩⟩ := exists_rank_one_idem_ne_one F
  obtain ⟨Φ, hΦ⟩ := H (Algebra.dyadicLocallyMatrixAlgebra F)
    (Algebra.dyadicLocallyMatrixAlgebra F)
    (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F)
    (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F)
    ⟨AlgEquiv.refl⟩ IsIdempotentElem.one hf one_ne_zero hf0 ψ
  have h1 := hΦ 1
  change Φ 1 = (ψ 1).1 at h1
  rw [map_one Φ, map_one ψ, IsIdempotentElem.Corner.val_one] at h1
  exact hf1 h1.symm

/-- **Case-2 refutation of `Lem_II.2.7_new` (`main.tex:421–422`)**: if `A` is unital locally
matrix, `s₁, s₂ ∈ spec F A` with `s₂ / s₁ > 1`, and `e₁ ∈ A` is an idempotent with
`steinitzNumber F he₁.Corner = s₁`, there need not exist an idempotent `e₂ > e₁` with
`steinitzNumber F he₂.Corner = s₂`. Witnessed over any field `F` by
`A = Algebra.dyadicLocallyMatrixAlgebra F`, `s₁ = 2^∞`, `s₂ = 3 · 2^∞`, and `e₁ = 1`. -/
theorem not_lem_II_2_7_new (F : Type u) [Field F] :
    ¬ ∀ (A : Type u) [Ring A] [Algebra F A],
      Algebra.IsLocallyMatrix F A →
      ∀ {s₁ s₂ : Supernatural},
        s₁ ∈ spec F A → s₂ ∈ spec F A →
        (∃ a b : ℕ+, b < a ∧ ofNat b * s₂ = ofNat a * s₁) →
        s₁ < s₂ →
        ∀ {e₁ : A} (he₁ : IsIdempotentElem e₁),
          e₁ ≠ 0 → Algebra.steinitzNumber F he₁.Corner = s₁ →
          ∃ (e₂ : A) (he₂ : IsIdempotentElem e₂),
            e₂ ≠ 0 ∧ idemLt e₁ e₂ ∧ Algebra.steinitzNumber F he₂.Corner = s₂ := by
  intro H
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  let s₁ := dyadicSupernatural
  let a₃ : ℕ+ := ⟨3, by decide⟩
  let s₂ := ofNat a₃ * dyadicSupernatural
  have hs₁ : s₁ ∈ spec F A := by
    rw [spec_dyadicLocallyMatrixAlgebra]
    exact ⟨1, 1, one_mem_omegaSet _, (ratMul_one_one _).symm⟩
  have hs₂ : s₂ ∈ spec F A := by
    rw [spec_dyadicLocallyMatrixAlgebra]
    exact ⟨a₃, 1, one_mem_omegaSet _, (ratMul_one_right a₃ _).symm⟩
  have hrat : ∃ a b : ℕ+, b < a ∧ ofNat b * s₂ = ofNat a * s₁ :=
    ⟨a₃, 1, show (1 : ℕ) < 3 by decide, by rw [ofNat_one, one_mul]⟩
  have hlt : s₁ < s₂ := by
    refine lt_iff_le_and_ne.mpr ⟨fun p ↦ ?_, fun h ↦ ?_⟩
    · simp only [s₂, Supernatural.mul_apply]; exact le_add_self
    · let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
      have h3 : dyadicSupernatural p₃ = (ofNat a₃ * dyadicSupernatural) p₃ :=
        congrArg (fun u : Supernatural ↦ u p₃) h
      have hs1_3 : dyadicSupernatural p₃ = 0 := by
        rw [dyadicSupernatural_def, primePower_apply_of_ne (Subtype.coe_ne_coe.mp (by decide))]
      have hs2_3 : (ofNat a₃ * dyadicSupernatural) p₃ = 1 := by
        rw [Supernatural.mul_apply, hs1_3, add_zero, ofNat_apply_eq_factorization]
        exact congrArg Nat.cast (Nat.Prime.factorization_self Nat.prime_three)
      rw [hs1_3, hs2_3] at h3; exact zero_ne_one h3
  have hst₁ : Algebra.steinitzNumber F (IsIdempotentElem.one (M := A)).Corner = s₁ := by
    rw [steinitzNumber_congr_algEquiv (oneCornerAlgEquiv (F := F) (A := A)),
      Algebra.steinitzNumber_dyadicLocallyMatrixAlgebra]
  have hone : (1 : A) ≠ 0 := by
    have :=
      (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F).isNonUnitalLocallyMatrix.nontrivial
    exact one_ne_zero
  obtain ⟨e₂, _, _, ⟨⟨he₂_mul, _⟩, hne⟩, _⟩ :=
    H A (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F) hs₁ hs₂ hrat hlt
      IsIdempotentElem.one hone hst₁
  rw [mul_one] at he₂_mul
  exact hne he₂_mul.symm

end Refutations

end Papers.arxiv_2011_08264
