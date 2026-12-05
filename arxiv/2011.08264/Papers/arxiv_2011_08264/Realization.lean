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

import PaperLib.RingTheory.SimpleRing.LocallyMatrix
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Realization of Saturated Spectra, Unital Criterion, and Case-2 Refutations

This module formalizes Section 4 of Oksana Bezushchak, *Spectra of locally matrix algebras*
(`arXiv:2011.08264`):

1. **General matrix and stabilization spectra** (`spec_matrix`, `spec_finSuppMatrix`): exact
   computation of `spec F (Matrix (Fin n) (Fin n) F)` and
   `spec F (Matrix.FinSuppMatrix ℕ R)` for arbitrary unital locally matrix `F`-algebras `R`.
2. **Realization theorem (`th_II_2_1_new_one`, `\label{Th_II.2.1_new}` (1))**: every saturated
   subset `S ⊆ TauCeti.Supernatural` is the spectrum of a countable-dimensional (possibly
   non-unital) locally matrix `F`-algebra `A`.
3. **Unital necessity (`th4_Spec_forward`, `\label{Th4_Spec}` `→`)**: every unital locally
   matrix `F`-algebra has spectrum equal to `natIntervalSet n` or `satClosedSet (u / v) s` with
   `¬ s.IsNatural`, `Nat.Coprime u v`, `v ∈ omegaSet s`, and `1 ≤ u / v`.
4. **Standard-Lean-axioms refutations (`not_th_II_2_1_new_two`, `not_th4_Spec`)**: refutations
   of `\label{Th_II.2.1_new}` (2) and the converse direction of `\label{Th4_Spec}` over any
   field `F`, witnessed by `Algebra.dyadicLocallyMatrixAlgebra F` and
   `Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2011.08264`):
  * `\label{Spec_M_inf}` (`main.tex:343–346`) — `spec_matrix`, `spec_finSuppMatrix`.
  * `\label{Th_II.2.1_new}` (1) (`main.tex:158`, proof `main.tex:342–379`) — `th_II_2_1_new_one`.
  * `\label{Th_II.2.1_new}` (2) (`main.tex:159`) — `not_th_II_2_1_new_two`.
  * `\label{Th4_Spec}` (`main.tex:169`, proof `main.tex:442`) — `th4_Spec_forward`,
    `not_th4_Spec`.

## Formalization Notes

* `\label{Th_II.2.1_new}` (2) (`main.tex:159`): false in general when `S` has an infinite prime
  exponent (e.g., `S = satInftySet dyadicSupernatural`), where both the unital algebra
  `dyadicLocallyMatrixAlgebra F` and the non-unital algebra
  `Matrix.FinSuppMatrix ℕ (dyadicLocallyMatrixAlgebra F)` are countable-dimensional locally
  matrix algebras with identical spectrum `satInftySet dyadicSupernatural`
  (`not_th_II_2_1_new_two`).
* `\label{Th4_Spec}` (`←`, `main.tex:169`): false in general when `s` has an infinite prime
  exponent (e.g., `s = dyadicSupernatural`, `u = v = 1`), since
  `Matrix.FinSuppMatrix ℕ (dyadicLocallyMatrixAlgebra F)` has spectrum
  `satClosedSet 1 dyadicSupernatural` yet is not unital (`not_th4_Spec`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2011_08264

open TauCeti (Supernatural)
open TauCeti.Supernatural

universe u

/-! ### 1. General Matrix and Stabilization Spectra -/

section GeneralSpectra

private def matrixOneAlgEquivSelf (F : Type*) [Field F] :
    F ≃ₐ[F] Matrix (Fin 1) (Fin 1) F where
  toFun c := Matrix.of fun _ _ ↦ c
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  map_mul' _ _ := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' _ := by
    ext i j; fin_cases i; fin_cases j; simp [Algebra.algebraMap_eq_smul_one]

private theorem isLocallyMatrix_field (F : Type*) [Field F] :
    Algebra.IsLocallyMatrix F F :=
  Algebra.isLocallyMatrix_of_algEquiv F (Algebra.isLocallyMatrix_matrix F Nat.one_pos)
    (matrixOneAlgEquivSelf F).symm

private theorem steinitzNumber_field (F : Type*) [Field F] :
    Algebra.steinitzNumber F F = ofNat 1 :=
  (steinitzNumber_congr_of_algEquiv (matrixOneAlgEquivSelf F)).trans
    (Algebra.steinitzNumber_matrix F Nat.one_pos)

private def cornerAlgEquivOfNonUnitalAlgEquiv {F A B : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] (e : A ≃ₙₐ[F] B) {p : A}
    (hp : IsIdempotentElem p) (hpB : IsIdempotentElem (e p)) :
    hp.Corner ≃ₐ[F] hpB.Corner where
  toFun := fun x ↦ ⟨e x.1, (Subsemigroup.mem_corner_iff hpB).mpr
    ⟨by rw [← map_mul]; exact congrArg e (hp.mul_corner_val x),
     by rw [← map_mul]; exact congrArg e (hp.corner_val_mul x)⟩⟩
  invFun := fun y ↦ ⟨e.symm y.1, (Subsemigroup.mem_corner_iff hp).mpr
    ⟨e.injective (calc
      e (p * e.symm y.1) = e p * e (e.symm y.1) := map_mul e _ _
      _ = e p * y.1 := by rw [e.apply_symm_apply]
      _ = y.1 := hpB.mul_corner_val y
      _ = e (e.symm y.1) := (e.apply_symm_apply _).symm),
     e.injective (calc
      e (e.symm y.1 * p) = e (e.symm y.1) * e p := map_mul e _ _
      _ = y.1 * e p := by rw [e.apply_symm_apply]
      _ = y.1 := hpB.corner_val_mul y
      _ = e (e.symm y.1) := (e.apply_symm_apply _).symm)⟩⟩
  left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
  right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
  map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
  map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
  commutes' := fun r ↦ Subtype.ext (by
    change e (algebraMap F hp.Corner r).1 = (algebraMap F hpB.Corner r).1
    rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_algebraMap,
      map_smul])

private theorem spec_congr_nonUnitalAlgEquiv {F A B : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B] (e : A ≃ₙₐ[F] B) :
    spec F A = spec F B := by
  ext s; simp only [mem_spec_iff]; constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    have hpB : IsIdempotentElem (e p) := by rw [IsIdempotentElem, ← map_mul, hp.eq]
    refine ⟨e p, hpB, fun h ↦ hp0 (e.injective (h.trans (map_zero e).symm)), ?_⟩
    exact (steinitzNumber_congr_of_algEquiv (cornerAlgEquivOfNonUnitalAlgEquiv e hp hpB)).symm
  · rintro ⟨q, hq, hq0, rfl⟩
    have hqA : IsIdempotentElem (e.symm q) := by rw [IsIdempotentElem, ← map_mul, hq.eq]
    refine ⟨e.symm q, hqA,
      fun h ↦ hq0 (e.symm.injective (h.trans (map_zero e.symm).symm)), ?_⟩
    exact (steinitzNumber_congr_of_algEquiv
      (cornerAlgEquivOfNonUnitalAlgEquiv e.symm hq hqA)).symm

private theorem spec_congr_algEquiv {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B]
    [Algebra F B] (e : A ≃ₐ[F] B) : spec F A = spec F B :=
  spec_congr_nonUnitalAlgEquiv
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_mul' := map_mul e, map_add' := map_add e, map_smul' := map_smul e }

private theorem matrix_rank_pos_of_ne_zero {F : Type*} [Field F] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) F} (hP0 : P ≠ 0) : 0 < P.rank := by
  by_contra hr0
  have hker : LinearMap.range P.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hr0)
  apply hP0; ext i j
  have hmem : P *ᵥ Pi.single j (1 : F) ∈ LinearMap.range P.mulVecLin := ⟨_, rfl⟩
  rw [hker, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congrFun hmem i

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

private theorem isIdempotentElem_diagonal_prefix {F : Type*} [Field F] (r d : ℕ) :
    IsIdempotentElem (Matrix.diagonal (fun i : Fin d ↦ if i.1 < r then (1 : F) else 0)) := by
  rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

private theorem mem_spec_iff_of_isLocallyMatrix {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hR : Algebra.IsLocallyMatrix F R) {t : Supernatural} :
    t ∈ spec F R ↔ ∃ a b : ℕ+, b ∈ omegaSet (Algebra.steinitzNumber F R) ∧ a ≤ b ∧
      t = ratMul a b (Algebra.steinitzNumber F R) := by
  classical
  constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    obtain ⟨n, hn, B, hpB, ⟨φ⟩⟩ := hR {p}
    have hpB' : p ∈ B := hpB (Finset.mem_coe.mpr (Finset.mem_singleton_self p))
    have hP0 : φ ⟨p, hpB'⟩ ≠ 0 := fun h0 ↦
      hp0 (congrArg Subtype.val (φ.injective (h0.trans (map_zero φ).symm)))
    have hr : 0 < (φ ⟨p, hpB'⟩).rank := matrix_rank_pos_of_ne_zero hP0
    let a : ℕ+ := ⟨(φ ⟨p, hpB'⟩).rank, hr⟩
    let b : ℕ+ := ⟨n, hn⟩
    have hab : a ≤ b := Matrix.rank_le_width (φ ⟨p, hpB'⟩)
    have hb_mem : b ∈ omegaSet (Algebra.steinitzNumber F R) := by
      rw [mem_omegaSet_iff, Algebra.steinitzNumber_def]
      exact le_iSup₂ (f := fun d _ ↦ ofNat d) b ⟨B, ⟨φ⟩⟩
    have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hR hn hr B φ hp hpB' rfl
    exact ⟨a, b, hb_mem, hab, (eq_ratMul_iff hb_mem).mpr hcorn⟩
  · rintro ⟨a, b, hb_mem, hab, rfl⟩
    obtain ⟨B, ⟨φ⟩⟩ := mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hR
      (mem_omegaSet_iff.mp hb_mem)
    let P : Matrix (Fin (b : ℕ)) (Fin (b : ℕ)) F :=
      Matrix.diagonal fun i : Fin (b : ℕ) ↦ if i.1 < (a : ℕ) then (1 : F) else 0
    have hP : IsIdempotentElem P := isIdempotentElem_diagonal_prefix (a : ℕ) (b : ℕ)
    have hP0 : P ≠ 0 := fun h0 ↦ by
      have h1 := congrFun (congrFun h0 ⟨0, b.pos⟩) ⟨0, b.pos⟩
      simp [P, a.pos] at h1
    let p : R := (φ.symm P : R)
    have hp : IsIdempotentElem p := by
      rw [IsIdempotentElem, ← Subalgebra.coe_mul, ← map_mul, hP.eq]
    have hp0 : p ≠ 0 := fun h0 ↦ hP0 (φ.symm.injective
      (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero φ.symm)).symm)))
    have hpB : p ∈ B := (φ.symm P).2
    have hrank : (φ ⟨p, hpB⟩).rank = (a : ℕ) := by
      have h1 : φ ⟨p, hpB⟩ = P := φ.apply_symm_apply P
      rw [h1]; exact rank_diagonal_prefix hab
    have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hR b.pos a.pos B φ hp hpB hrank
    exact ⟨p, hp, hp0, (eq_ratMul_iff hb_mem).mpr hcorn⟩

/-- **Spectrum of a finite matrix algebra**: for any field `F` and `0 < n`,
`spec F (Matrix (Fin n) (Fin n) F) = natIntervalSet ⟨n, hn⟩`. -/
theorem spec_matrix (F : Type u) [Field F] {n : ℕ} (hn : 0 < n) :
    spec F (Matrix (Fin n) (Fin n) F) = natIntervalSet ⟨n, hn⟩ := by
  suffices ∀ m : ℕ+, spec F (Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F) = natIntervalSet m from
    this ⟨n, hn⟩
  intro m
  have hM := Algebra.isLocallyMatrix_matrix F m.pos
  have hm_eq : (⟨(m : ℕ), m.pos⟩ : ℕ+) = m := PNat.eq rfl
  have hst : Algebra.steinitzNumber F (Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F) = ofNat m := by
    rw [← hm_eq]; exact Algebra.steinitzNumber_matrix F m.pos
  ext t
  rw [mem_spec_iff_of_isLocallyMatrix hM, hst, mem_natIntervalSet_iff]
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩
    have hbm : b ∣ m := ofNat_le_ofNat_iff.mp (mem_omegaSet_iff.mp hb)
    rcases hbm with ⟨q, hmq⟩
    have hrat : ratMul a b (ofNat m) = ofNat (a * q) := by
      symm
      rw [eq_ratMul_iff hb, ← ofNat_mul, ← ofNat_mul, hmq]
      exact congrArg ofNat (by ac_rfl)
    have hle : a * q ≤ m := by
      have h1 : (a : ℕ) * (q : ℕ) ≤ (b : ℕ) * (q : ℕ) := Nat.mul_le_mul_right (q : ℕ) hab
      have h2 : (b : ℕ) * (q : ℕ) = (m : ℕ) := congrArg PNat.val hmq.symm
      exact h1.trans_eq h2
    exact ⟨a * q, hle, hrat⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, m, self_mem_omegaSet_ofNat m, hk, ?_⟩
    exact (eq_ratMul_iff (self_mem_omegaSet_ofNat m)).mpr (mul_comm _ _)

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

private theorem isLocallyMatrix_matrix_alg {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hR : Algebra.IsLocallyMatrix F R) {k : ℕ} (hk : 0 < k) :
    Algebra.IsLocallyMatrix F (Matrix (Fin k) (Fin k) R) := by
  classical
  intro S
  let S_R : Finset R := Finset.univ.image fun q : S × (Fin k × Fin k) ↦ q.1.1 q.2.1 q.2.2
  obtain ⟨d, hd, D, hSD, ⟨φ⟩⟩ := hR S_R
  let inclD : Matrix (Fin k) (Fin k) D →ₐ[F] Matrix (Fin k) (Fin k) R := D.val.mapMatrix
  have hinj : Function.Injective inclD := fun M₁ M₂ h ↦ by
    ext i j; exact congrFun (congrFun h i) j
  refine ⟨k * d, Nat.mul_pos hk hd, inclD.range, fun X hxX ↦ ?_,
    ⟨(AlgEquiv.ofInjective inclD hinj).symm.trans (φ.mapMatrix.trans (matrixMatrixAlgEquiv k d))⟩⟩
  refine ⟨Matrix.of fun i j ↦ ⟨X i j, hSD (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
    (Finset.mem_univ ((⟨X, Finset.mem_coe.mp hxX⟩ : S), (i, j)))))⟩, ?_⟩
  ext i j; rfl

private theorem single_zero_eq_diagonal_one {F : Type*} [Field F] {k : ℕ} (hk : 0 < k) :
    Matrix.single ⟨0, hk⟩ ⟨0, hk⟩ (1 : F) =
      Matrix.diagonal (fun i : Fin k ↦ if i.1 < 1 then (1 : F) else 0) := by
  ext i j
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;>
    simp [Matrix.diagonal_apply, Fin.ext_iff]

private theorem steinitzNumber_matrix_alg {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hR : Algebra.IsLocallyMatrix F R) (k : ℕ+) :
    Algebra.steinitzNumber F (Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) R) =
      ofNat k * Algebra.steinitzNumber F R := by
  have : Nontrivial R := hR.isNonUnitalLocallyMatrix.nontrivial
  let hM := isLocallyMatrix_matrix_alg hR k.pos
  let i₀ : Fin (k : ℕ) := ⟨0, k.pos⟩
  let ι₀ : Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) F →ₐ[F] Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) R :=
    (Algebra.ofId F R).mapMatrix
  have hι₀_inj : Function.Injective ι₀ := fun M N h ↦ by
    ext i j; exact (RingHom.injective (Algebra.ofId F R).toRingHom) (congrFun (congrFun h i) j)
  let eB : ι₀.range ≃ₐ[F] Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) F :=
    (AlgEquiv.ofInjective ι₀ hι₀_inj).symm
  let p : Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) R := Matrix.single i₀ i₀ (1 : R)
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
    rw [h1, single_zero_eq_diagonal_one k.pos, rank_diagonal_prefix k.pos]
  have hsingle_mul : ∀ a : R, p * Matrix.single i₀ i₀ a = Matrix.single i₀ i₀ a ∧
      Matrix.single i₀ i₀ a * p = Matrix.single i₀ i₀ a := fun a ↦ by
    refine ⟨?_, ?_⟩ <;> ext i j <;>
      (rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun _ _ hx ↦ by simp [p, hx.symm])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)];
       by_cases hi : i = i₀
       · subst hi; by_cases hj : j = i₀
         · subst hj; simp [p]
         · simp [p, Ne.symm hj]
       · simp [p, Ne.symm hi])
  have hcorner : hp.Corner ≃ₐ[F] R :=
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
        have hy_zero : ∀ j : Fin (k : ℕ), j ≠ i₀ → y.1 j i₀ = 0 := fun j hj ↦ by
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
  have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hM k.pos Nat.one_pos ι₀.range eB hp
    hpB hrank
  have hk_eq : ofNat (⟨(k : ℕ), k.pos⟩ : ℕ+) = ofNat k := congrArg ofNat (PNat.eq rfl)
  have h1_eq : ofNat (⟨1, Nat.one_pos⟩ : ℕ+) = ofNat (1 : ℕ+) := rfl
  have hcorn1 : ofNat k * Algebra.steinitzNumber F hp.Corner =
      ofNat (1 : ℕ+) * Algebra.steinitzNumber F (Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) R) := by
    rw [← hk_eq, ← h1_eq]
    exact hcorn
  rw [ofNat_one, one_mul, steinitzNumber_congr_of_algEquiv hcorner] at hcorn1
  exact hcorn1.symm

private noncomputable def cornerDiagProjAlgEquiv {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (n : ℕ) :
    (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := R) (Finset.range n)).Corner
      ≃ₐ[F] Matrix (Fin n) (Fin n) R where
  toFun x := Matrix.of fun a b ↦ x.1.entry a.1 b.1
  invFun M := ⟨∑ a : Fin n, ∑ b : Fin n, Matrix.FinSuppMatrix.single a.1 b.1 (M a b),
    (Subsemigroup.mem_corner_iff
      (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := R) (Finset.range n))).mpr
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
      (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := R)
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
        (Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Λ := ℕ) (S := R)
          (Finset.range n))).mp x.2).2
    simp only [Matrix.of_apply, Matrix.mul_apply, IsIdempotentElem.Corner.val_mul]
    rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_colSupport_subset hcol_x,
      ← Fin.sum_univ_eq_sum_range]
  map_add' _ _ := by ext a b; simp [Matrix.FinSuppMatrix.entry_add]
  commutes' c := by
    ext a b
    change ((c • Matrix.FinSuppMatrix.diagProj (Λ := ℕ) (S := R)
      (Finset.range n)).entry a.1 b.1) = (algebraMap F (Matrix (Fin n) (Fin n) R) c) a b
    rw [Matrix.FinSuppMatrix.entry_smul, Matrix.FinSuppMatrix.entry_diagProj,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [a.2]
    · simp [hab, Fin.val_ne_of_ne hab]

/-- **Spectrum of the infinite matrix stabilization `M_∞(R)`** (`\label{Spec_M_inf}`,
`main.tex:343–346`): for any unital locally matrix `F`-algebra `R`,
`spec F (Matrix.FinSuppMatrix ℕ R) = satInftySet (Algebra.steinitzNumber F R)`. -/
theorem spec_finSuppMatrix {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hR : Algebra.IsLocallyMatrix F R) :
    spec F (Matrix.FinSuppMatrix ℕ R) = satInftySet (Algebra.steinitzNumber F R) := by
  have : Nontrivial R := hR.isNonUnitalLocallyMatrix.nontrivial
  let e : ℕ → Matrix.FinSuppMatrix ℕ R := fun i ↦
    Matrix.FinSuppMatrix.diagProj (Finset.range (i + 1))
  have he : ∀ i, IsIdempotentElem (e i) := fun i ↦
    Matrix.FinSuppMatrix.isIdempotentElem_diagProj (Finset.range (i + 1))
  have he0 : ∀ i, e i ≠ 0 := fun i h0 ↦ by
    have h := congrArg (fun M : Matrix.FinSuppMatrix ℕ R ↦ M.entry 0 0) h0
    rw [Matrix.FinSuppMatrix.entry_diagProj,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, Finset.mem_range.mpr (Nat.succ_pos i)⟩ hn),
      Matrix.FinSuppMatrix.entry_zero] at h
    exact one_ne_zero h
  have hmono : ∀ i, (Subsemigroup.corner (e i) : Set (Matrix.FinSuppMatrix ℕ R)) ⊆
      Subsemigroup.corner (e (i + 1)) := fun i x hx ↦ by
    have hx' := (Subsemigroup.mem_corner_iff (he i)).mp hx
    rw [SetLike.mem_coe, Subsemigroup.mem_corner_iff (he (i + 1))]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 2) :=
      Finset.range_mono (Nat.le_succ (i + 1))
    exact ⟨Matrix.FinSuppMatrix.diagProj_mul_eq_self
        ((Matrix.FinSuppMatrix.rowSupport_subset_of_diagProj_mul_eq hx'.1).trans hsub),
      Matrix.FinSuppMatrix.mul_diagProj_eq_self
        ((Matrix.FinSuppMatrix.colSupport_subset_of_mul_diagProj_eq hx'.2).trans hsub)⟩
  have hcov : ∀ x : Matrix.FinSuppMatrix ℕ R, ∃ i, x ∈ Subsemigroup.corner (e i) := fun x ↦ by
    let m := (x.rowSupport ∪ x.colSupport).sup id
    refine ⟨m, (Subsemigroup.mem_corner_iff (he m)).mpr ?_⟩
    have hsub : x.rowSupport ∪ x.colSupport ⊆ Finset.range (m + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    exact ⟨Matrix.FinSuppMatrix.diagProj_mul_eq_self (Finset.subset_union_left.trans hsub),
      Matrix.FinSuppMatrix.mul_diagProj_eq_self (Finset.subset_union_right.trans hsub)⟩
  rw [lem_II_2_2_new e he he0 hmono hcov]
  have hCi : ∀ i, Algebra.IsLocallyMatrix F (he i).Corner := fun i ↦
    (hR.isNonUnitalLocallyMatrix_finSuppMatrix (Λ := ℕ)).isLocallyMatrix_corner (he i) (he0 i)
  have hst_i : ∀ i, Algebra.steinitzNumber F (he i).Corner =
      ofNat i.succPNat * Algebra.steinitzNumber F R := fun i ↦ by
    rw [steinitzNumber_congr_of_algEquiv (cornerDiagProjAlgEquiv (i + 1))]
    exact steinitzNumber_matrix_alg hR i.succPNat
  ext t
  simp only [Set.mem_iUnion, mem_satInftySet_iff_rationallyConnected]
  constructor
  · rintro ⟨i, ht⟩
    rw [mem_spec_iff_of_isLocallyMatrix (hCi i), hst_i i] at ht
    rcases ht with ⟨a, b, hb, _, rfl⟩
    refine ⟨a * i.succPNat, b, ?_⟩
    rw [ofNat_mul_ratMul hb, ofNat_mul, mul_assoc]
  · rintro hrc
    obtain ⟨a, b, _, hb, rfl⟩ := rationallyConnected_iff_reduced.mp hrc
    let i : ℕ := (a : ℕ) - 1
    have hi_eq : i + 1 = (a : ℕ) := Nat.sub_add_cancel a.pos
    have ha_eq : i.succPNat = a := PNat.eq hi_eq
    refine ⟨i, ?_⟩
    rw [mem_spec_iff_of_isLocallyMatrix (hCi i), hst_i i, ha_eq]
    have hb' : b ∈ omegaSet (ofNat a * Algebra.steinitzNumber F R) := fun p ↦ by
      rw [Supernatural.mul_apply]
      exact (le_iff.mp (mem_omegaSet_iff.mp hb) p).trans le_add_self
    refine ⟨1, b, hb', b.pos, ?_⟩
    rw [eq_ratMul_iff hb', ofNat_one, one_mul, ofNat_mul_ratMul hb]

end GeneralSpectra

/-! ### 2. Realization of Saturated Spectra (`Th_II.2.1_new` (1)) -/

section Realization

private noncomputable def omegaChain (s : Supernatural) : ℕ → ℕ+
  | 0 => 1
  | k + 1 => by
      classical
      exact if k.succPNat ∈ omegaSet s then PNat.lcm (omegaChain s k) k.succPNat
        else omegaChain s k

private theorem omegaChain_mem (s : Supernatural) : ∀ k : ℕ, omegaChain s k ∈ omegaSet s
  | 0 => one_mem_omegaSet s
  | k + 1 => by
      classical
      dsimp only [omegaChain]
      split_ifs with h
      · exact lcm_mem_omegaSet (omegaChain_mem s k) h
      · exact omegaChain_mem s k

private theorem omegaChain_dvd_succ (s : Supernatural) (k : ℕ) :
    omegaChain s k ∣ omegaChain s (k + 1) := by
  classical
  dsimp only [omegaChain]
  split_ifs
  · exact PNat.dvd_lcm_left _ _
  · exact dvd_refl _

private theorem dvd_omegaChain_of_mem {s : Supernatural} {d : ℕ+} (hd : d ∈ omegaSet s) :
    d ∣ omegaChain s (d : ℕ) := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero d.ne_zero
  have hd_eq : k.succPNat = d := PNat.eq hk.symm
  rw [hk]
  dsimp only [omegaChain]
  split_ifs with h
  · rw [hd_eq]; exact PNat.dvd_lcm_right _ d
  · exact absurd (hd_eq ▸ hd) h

private theorem rank_add_of_orthog_idem {F : Type*} [Field F] {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) F} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    IsIdempotentElem (P + Q) ∧ (P + Q).rank = P.rank + Q.rank := by
  have hidem : IsIdempotentElem (P + Q) := by
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, hP.eq, hQ.eq, hPQ, hQP, add_zero, zero_add]
  refine ⟨hidem, ?_⟩
  let RP := LinearMap.range P.mulVecLin
  let RQ := LinearMap.range Q.mulVecLin
  let RPQ := LinearMap.range (P + Q).mulVecLin
  have hsup : RPQ = RP ⊔ RQ := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change (P + Q) *ᵥ v ∈ RP ⊔ RQ
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, rfl⟩
        refine ⟨P *ᵥ v, ?_⟩
        change (P + Q) *ᵥ (P *ᵥ v) = P *ᵥ v
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.eq, hQP,
          Matrix.zero_mulVec, add_zero]
      · rintro _ ⟨v, rfl⟩
        refine ⟨Q *ᵥ v, ?_⟩
        change (P + Q) *ᵥ (Q *ᵥ v) = Q *ᵥ v
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPQ, hQ.eq,
          Matrix.zero_mulVec, zero_add]
  have hdisj : RP ⊓ RQ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    have hv' : P *ᵥ v = x := hv
    have hw' : Q *ᵥ w = x := hw
    have hxP : P *ᵥ x = x := by rw [← hv', Matrix.mulVec_mulVec, hP.eq]
    have hx0 : P *ᵥ x = 0 := by rw [← hw', Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
    exact hxP.symm.trans hx0
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq RP RQ
  rw [hdisj, finrank_bot, add_zero, ← hsup] at hdim
  exact hdim

private theorem sum_orthog_idem_rank {F ι : Type*} [Field F] {d : ℕ}
    (K : Finset ι) (P : ι → Matrix (Fin d) (Fin d) F)
    (hP : ∀ i ∈ K, IsIdempotentElem (P i))
    (horth : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → P i * P j = 0) :
    IsIdempotentElem (∑ i ∈ K, P i) ∧ (∑ i ∈ K, P i).rank = ∑ i ∈ K, (P i).rank := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨by rw [IsIdempotentElem, zero_mul], ?_⟩
      change Module.finrank F (LinearMap.range (0 : Matrix (Fin d) (Fin d) F).mulVecLin) = 0
      have h0 : LinearMap.range (0 : Matrix (Fin d) (Fin d) F).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro _ ⟨v, rfl⟩; exact Matrix.zero_mulVec v
      rw [h0, finrank_bot]
  | @insert a s ha ih =>
      obtain ⟨hs_idem, hs_rank⟩ := ih
        (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
      have haP : IsIdempotentElem (P a) := hP a (Finset.mem_insert_self a s)
      have ha_s : P a * ∑ i ∈ s, P i = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
          (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
      have hs_a : (∑ i ∈ s, P i) * P a = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun i hi ↦ horth i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) (fun h ↦ ha (h.symm ▸ hi))
      obtain ⟨hsum_idem, hsum_rank⟩ := rank_add_of_orthog_idem haP hs_idem ha_s hs_a
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨hsum_idem, hsum_rank.trans (congrArg ((P a).rank + ·) hs_rank)⟩

private theorem steinitzNumber_of_orthog_idem_decomp {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e)
    (hC : Algebra.IsLocallyMatrix F he.Corner) {m : ℕ} (g : Fin (m + 1) → A)
    (hg : ∀ j, IsIdempotentElem (g j)) (hg0 : ∀ j, g j ≠ 0)
    (hge : ∀ j, g j ∈ Subsemigroup.corner e)
    (horth : ∀ i j, i ≠ j → g i * g j = 0) (hsum : ∑ j, g j = e)
    {t : Supernatural} (ht_fin : ∀ p, t p ≠ ⊤) (c : Fin (m + 1) → ℕ+)
    (hc : ∀ j, Algebra.steinitzNumber F (hg j).Corner = ofNat (c j) * t) :
    Algebra.steinitzNumber F he.Corner =
      ofNat ⟨∑ j : Fin (m + 1), (c j : ℕ),
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ 0, (c 0).pos⟩⟩ * t := by
  classical
  let f : Fin (m + 1) → he.Corner := fun j ↦ ⟨g j, hge j⟩
  have hf : ∀ j, IsIdempotentElem (f j) := fun j ↦ Subtype.ext (hg j).eq
  have hf0 : ∀ j, f j ≠ 0 := fun j h0 ↦ hg0 j (congrArg Subtype.val h0)
  obtain ⟨d, hd, B, hSB, ⟨φ⟩⟩ := hC (Finset.univ.image f)
  have hfB : ∀ j, f j ∈ B := fun j ↦
    hSB (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let P : Fin (m + 1) → Matrix (Fin d) (Fin d) F := fun j ↦ φ ⟨f j, hfB j⟩
  have hP : ∀ j, IsIdempotentElem (P j) := fun j ↦ by
    rw [IsIdempotentElem, ← map_mul]
    exact congrArg φ (Subtype.ext (hf j).eq)
  have hP0 : ∀ j, P j ≠ 0 := fun j h0 ↦
    hf0 j (congrArg Subtype.val (φ.injective (h0.trans (map_zero φ).symm)))
  have hr : ∀ j, 0 < (P j).rank := fun j ↦ matrix_rank_pos_of_ne_zero (hP0 j)
  have horth_P : ∀ i j, i ≠ j → P i * P j = 0 := fun i j hij ↦ by
    dsimp only [P]
    have h0 : (⟨f i, hfB i⟩ : B) * ⟨f j, hfB j⟩ = 0 :=
      Subtype.ext (Subtype.ext (horth i j hij))
    rw [← map_mul, h0, map_zero]
  have hsum_P : ∑ j : Fin (m + 1), P j = 1 := by
    have hval : ∀ (K : Finset (Fin (m + 1))), (∑ j ∈ K, f j).1 = ∑ j ∈ K, (f j).1 := by
      intro K; induction K using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]
    have hsum_f : ∑ j : Fin (m + 1), f j = 1 :=
      Subtype.ext ((hval Finset.univ).trans hsum)
    have h1 : (∑ j : Fin (m + 1), (⟨f j, hfB j⟩ : B)) = 1 :=
      Subtype.ext (by simp [hsum_f])
    simpa only [P, map_sum, map_one] using congrArg φ h1
  have hrank_sum : ∑ j : Fin (m + 1), (P j).rank = d := by
    have h := (sum_orthog_idem_rank Finset.univ P (fun j _ ↦ hP j)
      (fun i _ j _ hij ↦ horth_P i j hij)).2.symm
    rw [hsum_P] at h
    have h1 : (1 : Matrix (Fin d) (Fin d) F).rank = d := by
      have hdiag : (1 : Matrix (Fin d) (Fin d) F) =
          Matrix.diagonal fun i : Fin d ↦ if i.1 < d then (1 : F) else 0 := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [hdiag, rank_diagonal_prefix le_rfl]
    exact h.trans h1
  let dP : ℕ+ := ⟨d, hd⟩
  let rP : Fin (m + 1) → ℕ+ := fun j ↦ ⟨(P j).rank, hr j⟩
  have hcorn : ∀ j : Fin (m + 1),
      ofNat (dP * c j) * t = ofNat (rP j) * Algebra.steinitzNumber F he.Corner := fun j ↦ by
    have h := Algebra.IsLocallyMatrix.steinitzNumber_corner hC hd (hr j) B φ (hf j) (hfB j) rfl
    rw [steinitzNumber_congr_of_algEquiv (corner_corner_algEquiv he (hf j) (hg j)), hc j] at h
    change ofNat dP * (ofNat (c j) * t) = ofNat (rP j) * Algebra.steinitzNumber F he.Corner at h
    rwa [ofNat_mul, mul_assoc]
  have hC_fin : ∀ p : Nat.Primes, Algebra.steinitzNumber F he.Corner p ≠ ⊤ := fun p htop ↦ by
    have hp := congrArg (fun u : Supernatural ↦ u p) (hcorn 0)
    rw [Supernatural.mul_apply, Supernatural.mul_apply, htop, add_top] at hp
    have ht0 : ofNat (dP * c 0) p ≠ ⊤ := by
      rw [ofNat_apply]; exact ENat.natCast_ne_top _
    exact (WithTop.add_eq_top.mp hp).elim ht0 (ht_fin p)
  have hratio : ∀ j : Fin (m + 1), (rP j : ℕ) * (c 0 : ℕ) = (rP 0 : ℕ) * (c j : ℕ) := fun j ↦ by
    have hnat : rP j * c 0 = rP 0 * c j := by
      apply ofNat_mul_right_cancel hC_fin
      calc
        ofNat (rP j * c 0) * Algebra.steinitzNumber F he.Corner
            = ofNat (c 0) * (ofNat (rP j) * Algebra.steinitzNumber F he.Corner) := by
              rw [ofNat_mul, mul_comm (ofNat (rP j)), mul_assoc]
        _ = ofNat (c 0) * (ofNat (dP * c j) * t) := by rw [← hcorn j]
        _ = ofNat (c j) * (ofNat (dP * c 0) * t) := by
              simp only [ofNat_mul, mul_assoc]
              rw [mul_left_comm (ofNat (c 0)) (ofNat dP) (ofNat (c j) * t),
                mul_left_comm (ofNat (c 0)) (ofNat (c j)) t,
                mul_left_comm (ofNat (c j)) (ofNat dP) (ofNat (c 0) * t)]
        _ = ofNat (c j) * (ofNat (rP 0) * Algebra.steinitzNumber F he.Corner) := by rw [hcorn 0]
        _ = ofNat (rP 0 * c j) * Algebra.steinitzNumber F he.Corner := by
              rw [ofNat_mul, ← mul_assoc, mul_comm (ofNat (c j)) (ofNat (rP 0)), mul_assoc]
    exact congrArg PNat.val hnat
  let cSum : ℕ+ := ⟨∑ j : Fin (m + 1), (c j : ℕ),
    Finset.sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ 0, (c 0).pos⟩⟩
  have hsum_eq : dP * c 0 = rP 0 * cSum := PNat.eq (calc
    (dP : ℕ) * (c 0 : ℕ) = (∑ j : Fin (m + 1), (rP j : ℕ)) * (c 0 : ℕ) := by
          change d * (c 0 : ℕ) = (∑ j : Fin (m + 1), (P j).rank) * (c 0 : ℕ); rw [hrank_sum]
    _ = ∑ j : Fin (m + 1), (rP j : ℕ) * (c 0 : ℕ) := Finset.sum_mul _ _ _
    _ = ∑ j : Fin (m + 1), (rP 0 : ℕ) * (c j : ℕ) := Finset.sum_congr rfl fun j _ ↦ hratio j
    _ = (rP 0 : ℕ) * (cSum : ℕ) := (Finset.mul_sum _ _ _).symm)
  apply ofNat_mul_left_cancel (rP 0)
  rw [← hcorn 0, hsum_eq, ofNat_mul, mul_assoc]

private theorem mul_single_eq_zero_of_notMem_colSupport {R : Type*} [NonUnitalRing R]
    {A : Matrix.FinSuppMatrix ℕ R} {k : ℕ} (hk : k ∉ A.colSupport) (p : R) :
    A * Matrix.FinSuppMatrix.single k k p = 0 := by
  ext a b
  rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_rowSupport_subset
      (Matrix.FinSuppMatrix.rowSupport_single_subset k k p),
    Finset.sum_singleton, Matrix.FinSuppMatrix.entry_eq_zero_of_notMem_colSupport hk a, zero_mul,
    Matrix.FinSuppMatrix.entry_zero]

private theorem single_mul_eq_zero_of_notMem_rowSupport {R : Type*} [NonUnitalRing R]
    {A : Matrix.FinSuppMatrix ℕ R} {k : ℕ} (hk : k ∉ A.rowSupport) (p : R) :
    Matrix.FinSuppMatrix.single k k p * A = 0 := by
  ext a b
  rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_colSupport_subset
      (Matrix.FinSuppMatrix.colSupport_single_subset k k p),
    Finset.sum_singleton, Matrix.FinSuppMatrix.entry_eq_zero_of_notMem_rowSupport hk b, mul_zero,
    Matrix.FinSuppMatrix.entry_zero]

private theorem rowSupport_sum_subset {Λ R : Type*} [AddCommMonoid R] [DecidableEq Λ]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix.FinSuppMatrix Λ R) :
    (∑ i ∈ s, f i).rowSupport ⊆ s.biUnion (fun i ↦ (f i).rowSupport) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.biUnion_insert]
      exact (Matrix.FinSuppMatrix.rowSupport_add_subset _ _).trans
        (Finset.union_subset_union Finset.Subset.rfl ih)

private theorem colSupport_sum_subset {Λ R : Type*} [AddCommMonoid R] [DecidableEq Λ]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix.FinSuppMatrix Λ R) :
    (∑ i ∈ s, f i).colSupport ⊆ s.biUnion (fun i ↦ (f i).colSupport) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.biUnion_insert]
      exact (Matrix.FinSuppMatrix.colSupport_add_subset _ _).trans
        (Finset.union_subset_union Finset.Subset.rfl ih)

private theorem isIdempotentElem_single {R : Type*} [Ring R] {p : R}
    (hp : IsIdempotentElem p) (k : ℕ) :
    IsIdempotentElem (Matrix.FinSuppMatrix.single (Λ := ℕ) k k p) := by
  rw [IsIdempotentElem, Matrix.FinSuppMatrix.single_mul_single_same, hp.eq]

private theorem single_eq_of_mem_single_corner {R : Type*} [Ring R] {p : R}
    (hp : IsIdempotentElem p) (k : ℕ) (x : (isIdempotentElem_single hp k).Corner) :
    x.1 = Matrix.FinSuppMatrix.single k k (x.1.entry k k) := by
  have hx := (Subsemigroup.mem_corner_iff (isIdempotentElem_single hp k)).mp x.2
  have hrow : x.1.rowSupport ⊆ {k} := by
    rw [← hx.1]
    exact (Matrix.FinSuppMatrix.rowSupport_mul_subset _ _).trans
      (Matrix.FinSuppMatrix.rowSupport_single_subset k k p)
  have hcol : x.1.colSupport ⊆ {k} := by
    rw [← hx.2]
    exact (Matrix.FinSuppMatrix.colSupport_mul_subset _ _).trans
      (Matrix.FinSuppMatrix.colSupport_single_subset k k p)
  simpa only [Finset.sum_singleton] using
    (Matrix.FinSuppMatrix.sum_single_eq_of_subset hrow hcol).symm

private noncomputable def singleCornerAlgEquiv {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {p : R} (hp : IsIdempotentElem p) (k : ℕ) :
    (isIdempotentElem_single hp k).Corner ≃ₐ[F] hp.Corner where
  toFun x := ⟨x.1.entry k k, (Subsemigroup.mem_corner_iff hp).mpr (by
    have hx := (Subsemigroup.mem_corner_iff (isIdempotentElem_single hp k)).mp x.2
    have hx1 := congrArg (fun M : Matrix.FinSuppMatrix ℕ R ↦ M.entry k k) hx.1
    have hx2 := congrArg (fun M : Matrix.FinSuppMatrix ℕ R ↦ M.entry k k) hx.2
    conv_lhs at hx1 => rw [single_eq_of_mem_single_corner hp k x]
    conv_lhs at hx2 => rw [single_eq_of_mem_single_corner hp k x]
    rw [Matrix.FinSuppMatrix.single_mul_single_same,
      Matrix.FinSuppMatrix.entry_single_same] at hx1 hx2
    exact ⟨hx1, hx2⟩)⟩
  invFun y := ⟨Matrix.FinSuppMatrix.single k k y.1,
    (Subsemigroup.mem_corner_iff (isIdempotentElem_single hp k)).mpr
      ⟨by rw [Matrix.FinSuppMatrix.single_mul_single_same, hp.mul_corner_val y],
       by rw [Matrix.FinSuppMatrix.single_mul_single_same, hp.corner_val_mul y]⟩⟩
  left_inv x := Subtype.ext (single_eq_of_mem_single_corner hp k x).symm
  right_inv y := Subtype.ext (Matrix.FinSuppMatrix.entry_single_same k k y.1)
  map_mul' x y := Subtype.ext (by
    change (x.1 * y.1).entry k k = x.1.entry k k * y.1.entry k k
    conv_lhs => rw [single_eq_of_mem_single_corner hp k x, single_eq_of_mem_single_corner hp k y]
    rw [Matrix.FinSuppMatrix.single_mul_single_same, Matrix.FinSuppMatrix.entry_single_same])
  map_add' _ _ := Subtype.ext rfl
  commutes' r := Subtype.ext (by
    change (algebraMap F (isIdempotentElem_single hp k).Corner r).1.entry k k =
      (algebraMap F hp.Corner r).1
    rw [IsIdempotentElem.Corner.val_algebraMap, IsIdempotentElem.Corner.val_algebraMap,
      Matrix.FinSuppMatrix.entry_smul, Matrix.FinSuppMatrix.entry_single_same])

private structure RealizationStep (F : Type u) [Field F] (s : Supernatural)
    (b r : ℕ → ℕ+) (i : ℕ) where
  N : ℕ
  hN : 0 < N
  e : Matrix.FinSuppMatrix ℕ (Algebra.steinitzLocallyMatrixAlgebra F s)
  he : IsIdempotentElem e
  he0 : e ≠ 0
  hrow : e.rowSupport ⊆ Finset.range N
  hcol : e.colSupport ⊆ Finset.range N
  hst : Algebra.steinitzNumber F he.Corner = ratMul (r i) (b i) s

private noncomputable def nextRealizationStep {F : Type u} [Field F] {S : Set Supernatural}
    (hS : IsSaturated S) (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S)
    (hs_fin : ∀ p, s p ≠ ⊤) (b r : ℕ → ℕ+)
    (hb : ∀ i, b i ∈ omegaSet s) (hb_dvd : ∀ i, b i ∣ b (i + 1))
    (hr_eq : ∀ i, (r i : ℕ) = multBoundNat S s (b i))
    {i : ℕ} (st : RealizationStep F s b r i) :
    { st' : RealizationStep F s b r (i + 1) // st'.e * st.e = st.e ∧ st.e * st'.e = st.e } := by
  classical
  let R := Algebra.steinitzLocallyMatrixAlgebra F s
  let hR := Algebra.isLocallyMatrix_steinitzLocallyMatrixAlgebra F s
  let hstR := Algebra.steinitzNumber_steinitzLocallyMatrixAlgebra F s
  let q : ℕ+ := ⟨(b (i + 1) : ℕ) / (b i : ℕ),
    Nat.div_pos (Nat.le_of_dvd (b (i + 1)).pos (PNat.dvd_iff.mp (hb_dvd i))) (b i).pos⟩
  have hbq : b i * q = b (i + 1) := PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp (hb_dvd i)))
  have hle_next : (r i : ℕ) * (q : ℕ) ≤ (r (i + 1) : ℕ) := by
    rw [hr_eq i, hr_eq (i + 1)]
    exact multBoundNat_dvd_le hS hfin hs (hb i) (hb (i + 1)) (hb_dvd i)
  let rem : ℕ := (r (i + 1) : ℕ) - (r i : ℕ) * (q : ℕ)
  have hrem_eq : (r i : ℕ) * (q : ℕ) + rem = (r (i + 1) : ℕ) := Nat.add_sub_of_le hle_next
  let B_sub := (mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hR
    (hstR.symm ▸ mem_omegaSet_iff.mp (hb (i + 1)))).choose
  let φ : B_sub ≃ₐ[F] Matrix (Fin (b (i + 1) : ℕ)) (Fin (b (i + 1) : ℕ)) F :=
    (mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hR
      (hstR.symm ▸ mem_omegaSet_iff.mp (hb (i + 1)))).choose_spec.some
  let j₀ : Fin (b (i + 1) : ℕ) := ⟨0, (b (i + 1)).pos⟩
  let P₀ : Matrix (Fin (b (i + 1) : ℕ)) (Fin (b (i + 1) : ℕ)) F := Matrix.single j₀ j₀ 1
  have hP₀ : IsIdempotentElem P₀ := by rw [IsIdempotentElem]; simp [P₀]
  have hP₀0 : P₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun h0 j₀) j₀; simp [P₀] at h1
  let p : R := (φ.symm P₀ : R)
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem, ← Subalgebra.coe_mul, ← map_mul, hP₀.eq]
  have hp0 : p ≠ 0 := fun h0 ↦ hP₀0 (φ.symm.injective
    (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero φ.symm)).symm)))
  have hpB : p ∈ B_sub := (φ.symm P₀).2
  have hprank : (φ ⟨p, hpB⟩).rank = 1 := by
    have h1 : φ ⟨p, hpB⟩ = P₀ := φ.apply_symm_apply P₀
    rw [h1]
    dsimp only [P₀, j₀]
    rw [single_zero_eq_diagonal_one (b (i + 1)).pos, rank_diagonal_prefix (b (i + 1)).pos]
  have hp_st : Algebra.steinitzNumber F hp.Corner = divNat s (b (i + 1)) := by
    have hcorn := Algebra.IsLocallyMatrix.steinitzNumber_corner hR (b (i + 1)).pos Nat.one_pos
      B_sub φ hp hpB hprank
    rw [hstR] at hcorn
    let u1 : ℕ+ := ⟨1, Nat.one_pos⟩
    change ofNat (b (i + 1)) * Algebra.steinitzNumber F hp.Corner = ofNat u1 * s at hcorn
    have hu1 : u1 = 1 := rfl
    rw [hu1, ofNat_one, one_mul] at hcorn
    exact (eq_divNat_iff (hb (i + 1))).mpr hcorn
  let N' : ℕ := st.N + rem
  have hN' : 0 < N' := lt_of_lt_of_le st.hN (Nat.le_add_right _ _)
  let tail : Matrix.FinSuppMatrix ℕ R :=
    ∑ k ∈ Finset.Ico st.N N', Matrix.FinSuppMatrix.single k k p
  let e' : Matrix.FinSuppMatrix ℕ R := st.e + tail
  have he_tail : st.e * tail = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk ↦ mul_single_eq_zero_of_notMem_colSupport ?_ p
    intro hmem
    exact (Finset.mem_Ico.mp hk).1.not_gt (Finset.mem_range.mp (st.hcol hmem))
  have htail_e : tail * st.e = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k hk ↦ single_mul_eq_zero_of_notMem_rowSupport ?_ p
    intro hmem
    exact (Finset.mem_Ico.mp hk).1.not_gt (Finset.mem_range.mp (st.hrow hmem))
  have htail_single : ∀ k ∈ Finset.Ico st.N N',
      tail * Matrix.FinSuppMatrix.single k k p = Matrix.FinSuppMatrix.single k k p ∧
        Matrix.FinSuppMatrix.single k k p * tail = Matrix.FinSuppMatrix.single k k p := by
    intro k hk
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k hk (fun j _ hjk ↦
          Matrix.FinSuppMatrix.single_mul_single_of_ne hjk p p),
        Matrix.FinSuppMatrix.single_mul_single_same, hp.eq]
    · rw [Finset.mul_sum, Finset.sum_eq_single_of_mem k hk (fun j _ hjk ↦
          Matrix.FinSuppMatrix.single_mul_single_of_ne hjk.symm p p),
        Matrix.FinSuppMatrix.single_mul_single_same, hp.eq]
  have htail_idem : tail * tail = tail := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem k hk (fun j _ hjk ↦
        Matrix.FinSuppMatrix.single_mul_single_of_ne hjk.symm p p),
      Matrix.FinSuppMatrix.single_mul_single_same, hp.eq]
  have he'_idem : IsIdempotentElem e' := by
    dsimp only [e']
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, st.he.eq, he_tail, htail_e, htail_idem,
      add_zero, zero_add]
  have he'_e : e' * st.e = st.e := by
    dsimp only [e']; rw [add_mul, st.he.eq, htail_e, add_zero]
  have he_e' : st.e * e' = st.e := by
    dsimp only [e']; rw [mul_add, st.he.eq, he_tail, add_zero]
  have he'_ne : e' ≠ 0 := fun h0 ↦ st.he0 (by rw [← he'_e, h0, zero_mul])
  have he'_single : ∀ k ∈ Finset.Ico st.N N',
      e' * Matrix.FinSuppMatrix.single k k p = Matrix.FinSuppMatrix.single k k p ∧
        Matrix.FinSuppMatrix.single k k p * e' = Matrix.FinSuppMatrix.single k k p := by
    intro k hk
    have h1 : st.e * Matrix.FinSuppMatrix.single k k p = 0 :=
      mul_single_eq_zero_of_notMem_colSupport
        (fun hmem ↦ (Finset.mem_Ico.mp hk).1.not_gt (Finset.mem_range.mp (st.hcol hmem))) p
    have h2 : Matrix.FinSuppMatrix.single k k p * st.e = 0 :=
      single_mul_eq_zero_of_notMem_rowSupport
        (fun hmem ↦ (Finset.mem_Ico.mp hk).1.not_gt (Finset.mem_range.mp (st.hrow hmem))) p
    refine ⟨?_, ?_⟩
    · dsimp only [e']; rw [add_mul, h1, zero_add, (htail_single k hk).1]
    · dsimp only [e']; rw [mul_add, h2, zero_add, (htail_single k hk).2]
  have hrow' : e'.rowSupport ⊆ Finset.range N' := by
    refine (Matrix.FinSuppMatrix.rowSupport_add_subset st.e tail).trans (Finset.union_subset ?_ ?_)
    · exact st.hrow.trans (Finset.range_mono (Nat.le_add_right _ _))
    · refine (rowSupport_sum_subset _ _).trans ?_
      rw [Finset.biUnion_subset]
      intro k hk
      exact (Matrix.FinSuppMatrix.rowSupport_single_subset k k p).trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
  have hcol' : e'.colSupport ⊆ Finset.range N' := by
    refine (Matrix.FinSuppMatrix.colSupport_add_subset st.e tail).trans (Finset.union_subset ?_ ?_)
    · exact st.hcol.trans (Finset.range_mono (Nat.le_add_right _ _))
    · refine (colSupport_sum_subset _ _).trans ?_
      rw [Finset.biUnion_subset]
      intro k hk
      exact (Matrix.FinSuppMatrix.colSupport_single_subset k k p).trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
  let hAmb := (Algebra.isLocallyMatrix_steinitzLocallyMatrixAlgebra F s)
    |>.isNonUnitalLocallyMatrix_finSuppMatrix (Λ := ℕ)
  have hC' : Algebra.IsLocallyMatrix F he'_idem.Corner :=
    hAmb.isLocallyMatrix_corner he'_idem he'_ne
  let g : Fin (rem + 1) → Matrix.FinSuppMatrix ℕ R := fun j ↦
    Fin.cases st.e (fun k ↦ Matrix.FinSuppMatrix.single (st.N + k.1) (st.N + k.1) p) j
  have hg : ∀ j, IsIdempotentElem (g j) := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact st.he
    | succ k => exact isIdempotentElem_single hp (st.N + k.1)
  have hg0 : ∀ j, g j ≠ 0 := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact st.he0
    | succ k =>
        exact fun h0 ↦ hp0 (Matrix.FinSuppMatrix.single_injective (st.N + k.1) (st.N + k.1)
          (h0.trans (Matrix.FinSuppMatrix.single_zero _ _).symm))
  have hge : ∀ j, g j ∈ Subsemigroup.corner e' := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact (Subsemigroup.mem_corner_iff he'_idem).mpr ⟨he'_e, he_e'⟩
    | succ k =>
        exact (Subsemigroup.mem_corner_iff he'_idem).mpr
          (he'_single (st.N + k.1) (Finset.mem_Ico.mpr
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.2 st.N⟩))
  have horth : ∀ j₁ j₂ : Fin (rem + 1), j₁ ≠ j₂ → g j₁ * g j₂ = 0 := by
    intro j₁ j₂ hne
    cases j₁ using Fin.cases with
    | zero =>
        cases j₂ using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ k₂ =>
            refine mul_single_eq_zero_of_notMem_colSupport ?_ p
            intro hmem
            have hlt := Finset.mem_range.mp (st.hcol hmem)
            omega
    | succ k₁ =>
        cases j₂ using Fin.cases with
        | zero =>
            refine single_mul_eq_zero_of_notMem_rowSupport ?_ p
            intro hmem
            have hlt := Finset.mem_range.mp (st.hrow hmem)
            omega
        | succ k₂ =>
            have hkne : st.N + k₁.1 ≠ st.N + k₂.1 := fun heq ↦
              hne (congrArg Fin.succ (Fin.ext (Nat.add_left_cancel heq)))
            exact Matrix.FinSuppMatrix.single_mul_single_of_ne hkne p p
  have hsum : ∑ j : Fin (rem + 1), g j = e' := by
    rw [Fin.sum_univ_succ]
    change st.e + ∑ k : Fin rem, Matrix.FinSuppMatrix.single (st.N + k.1) (st.N + k.1) p = e'
    have htail_eq : tail = ∑ k : Fin rem,
        Matrix.FinSuppMatrix.single (st.N + k.1) (st.N + k.1) p := by
      dsimp only [tail]
      rw [Finset.sum_Ico_eq_sum_range,
        show N' - st.N = rem from Nat.add_sub_cancel_left st.N rem, ← Fin.sum_univ_eq_sum_range]
    rw [← htail_eq]
  let c : Fin (rem + 1) → ℕ+ := fun j ↦ Fin.cases (r i * q) (fun _ ↦ 1) j
  let t : Supernatural := divNat s (b (i + 1))
  have ht_fin : ∀ q', t q' ≠ ⊤ := fun q' htop ↦ by
    have h1 : t q' ≤ s q' := by
      dsimp only [t]; rw [divNat_apply]; exact tsub_le_self
    exact hs_fin q' (top_unique (htop ▸ h1))
  have hc : ∀ j : Fin (rem + 1), Algebra.steinitzNumber F (hg j).Corner = ofNat (c j) * t := by
    intro j
    cases j using Fin.cases with
    | zero =>
        change Algebra.steinitzNumber F st.he.Corner = ofNat (r i * q) * divNat s (b (i + 1))
        rw [st.hst, ← hbq, ← ratMul_def, mul_comm (b i) q, mul_comm (r i) q,
          ratMul_mul_left q (r i) (b i) (mul_comm (b i) q ▸ hbq ▸ hb (i + 1))]
    | succ k =>
        change Algebra.steinitzNumber F (isIdempotentElem_single hp (st.N + k.1)).Corner =
          ofNat (1 : ℕ+) * divNat s (b (i + 1))
        rw [steinitzNumber_congr_of_algEquiv (singleCornerAlgEquiv hp (st.N + k.1)), hp_st,
          ofNat_one, one_mul]
  have hst' := steinitzNumber_of_orthog_idem_decomp he'_idem hC' g hg hg0 hge horth hsum ht_fin
    c hc
  have hcsum_nat : (∑ j : Fin (rem + 1), (c j : ℕ)) = (r (i + 1) : ℕ) := by
    rw [Fin.sum_univ_succ]
    change (r i * q : ℕ+) + ∑ _k : Fin rem, ((1 : ℕ+) : ℕ) = (r (i + 1) : ℕ)
    simp only [PNat.mul_coe, PNat.one_coe, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one]
    exact hrem_eq
  have hcsum : (⟨∑ j : Fin (rem + 1), (c j : ℕ),
      Finset.sum_pos' (fun j _ ↦ Nat.zero_le _)
        ⟨0, Finset.mem_univ 0, (c 0).pos⟩⟩ : ℕ+) = r (i + 1) :=
    PNat.eq hcsum_nat
  rw [hcsum] at hst'
  exact ⟨⟨N', hN', e', he'_idem, he'_ne, hrow', hcol', hst'⟩, he'_e, he_e'⟩

private theorem isNonUnitalLocallyMatrix_of_approximativeCorner {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (C : NonUnitalSubalgebra F A) {e : ℕ → A} (he : ∀ i, IsIdempotentElem (e i))
    (hmono : ∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e (i + 1)))
    (hcov : (C : Set A) = ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set A))
    (hloc : ∀ i, Algebra.IsLocallyMatrix F (he i).Corner) :
    Algebra.IsNonUnitalLocallyMatrix F C := by
  classical
  intro T
  have hmono_le : ∀ {i j : ℕ}, i ≤ j →
      (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e j) := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (hmono m)
  have hsub : ∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ C := fun i ↦ by
    rw [hcov]; exact Set.subset_iUnion (fun k ↦ (Subsemigroup.corner (e k) : Set A)) i
  have hidx : ∀ x : C, ∃ i, x.1 ∈ Subsemigroup.corner (e i) := fun x ↦
    Set.mem_iUnion.mp (hcov ▸ x.2)
  let idx : C → ℕ := fun x ↦ (hidx x).choose
  let M : ℕ := T.sup idx
  have hT_sub : ∀ x ∈ T, x.1 ∈ Subsemigroup.corner (e M) := fun x hx ↦
    hmono_le (Finset.le_sup hx) (hidx x).choose_spec
  let T_C : Finset (he M).Corner := T.attach.image fun x ↦ ⟨x.1.1, hT_sub x.1 x.2⟩
  obtain ⟨n, hn, B, hTB, ⟨φ⟩⟩ := hloc M T_C
  let ι : (he M).Corner →ₙₐ[F] C :=
    { toFun := fun y ↦ ⟨y.1, hsub M y.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : C → A) h)
  let B₀ := B.toNonUnitalSubalgebra
  let hB_eq : B₀ ≃ₙₐ[F] B₀.map ι :=
    { toFun := fun y ↦ ⟨ι y.1, y.1, y.2, rfl⟩
      invFun := fun z ↦
        ⟨(z.2 : ∃ a ∈ B₀, ι a = z.1).choose, (z.2 : ∃ a ∈ B₀, ι a = z.1).choose_spec.1⟩
      left_inv := fun y ↦ Subtype.ext (hι_inj (by
        have hz : ∃ a ∈ B₀, ι a = ι y.1 := ⟨y.1, y.2, rfl⟩
        exact hz.choose_spec.2))
      right_inv := fun z ↦ Subtype.ext (by
        have hz : ∃ a ∈ B₀, ι a = z.1 := z.2
        exact hz.choose_spec.2)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul ι _ _) }
  have hB_mat : B₀ ≃ₙₐ[F] Matrix (Fin n) (Fin n) F :=
    { toRingEquiv := φ.toRingEquiv, map_smul' := fun c y ↦ map_smul φ c y }
  refine ⟨n, hn, B₀.map ι, fun x hx ↦ ?_, ⟨hB_eq.symm.trans hB_mat⟩⟩
  have hxC : (⟨x.1, hT_sub x (Finset.mem_coe.mp hx)⟩ : (he M).Corner) ∈ B :=
    hTB (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨x, Finset.mem_coe.mp hx⟩, Finset.mem_attach T _, rfl⟩))
  exact ⟨⟨x.1, hT_sub x (Finset.mem_coe.mp hx)⟩, hxC, Subtype.ext rfl⟩

private theorem realization_finiteType {F : Type u} [Field F] {S : Set Supernatural}
    (hS : IsSaturated S) (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S)
    (hs_inf : ¬ s.IsNatural) :
    ∃ (A : Type u) (_ : NonUnitalRing A) (_ : Module F A)
      (_ : IsScalarTower F A A) (_ : SMulCommClass F A A),
      Algebra.IsNonUnitalLocallyMatrix F A ∧
        Module.rank F A ≤ Cardinal.aleph0 ∧ spec F A = S := by
  classical
  have hs_fin : ∀ p, s p ≠ ⊤ := lem_II_1_2_new_finiteExponents hS hfin s hs
  have hall_inf : ∀ t ∈ S, ¬ t.IsNatural := fun t ht ↦ by
    obtain ⟨a, b, _, hb, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s hs t ht)
    exact (isNatural_ratMul_iff hb).not.mpr hs_inf
  let R := Algebra.steinitzLocallyMatrixAlgebra F s
  let Ambient := Matrix.FinSuppMatrix ℕ R
  have hR := Algebra.isLocallyMatrix_steinitzLocallyMatrixAlgebra F s
  have hstR := Algebra.steinitzNumber_steinitzLocallyMatrixAlgebra F s
  have hAmb := hR.isNonUnitalLocallyMatrix_finSuppMatrix (Λ := ℕ)
  have : Nontrivial R := hR.isNonUnitalLocallyMatrix.nontrivial
  let b : ℕ → ℕ+ := omegaChain s
  have hb : ∀ i, b i ∈ omegaSet s := omegaChain_mem s
  have hb_dvd : ∀ i, b i ∣ b (i + 1) := omegaChain_dvd_succ s
  let r : ℕ → ℕ+ := fun i ↦
    ⟨multBoundNat S s (b i), lt_of_lt_of_le (b i).pos (le_multBoundNat hS hfin hs (hb i))⟩
  have hr_eq : ∀ i, (r i : ℕ) = multBoundNat S s (b i) := fun _ ↦ rfl
  let N₀ : ℕ := (r 0 : ℕ)
  have hN₀ : 0 < N₀ := (r 0).pos
  let e₀ : Ambient := Matrix.FinSuppMatrix.diagProj (Finset.range N₀)
  have he₀ : IsIdempotentElem e₀ := Matrix.FinSuppMatrix.isIdempotentElem_diagProj _
  have he₀0 : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M : Ambient ↦ M.entry 0 0) h0
    rw [Matrix.FinSuppMatrix.entry_diagProj,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, Finset.mem_range.mpr hN₀⟩ hn),
      Matrix.FinSuppMatrix.entry_zero] at h
    exact one_ne_zero h
  have hst₀ : Algebra.steinitzNumber F he₀.Corner = ratMul (r 0) (b 0) s := by
    rw [steinitzNumber_congr_of_algEquiv (cornerDiagProjAlgEquiv N₀),
      steinitzNumber_matrix_alg hR (r 0), hstR]
    change ofNat (r 0) * s = ratMul (r 0) 1 s
    rw [ratMul_one_right]
  let st₀ : RealizationStep F s b r 0 :=
    ⟨N₀, hN₀, e₀, he₀, he₀0,
      Matrix.FinSuppMatrix.rowSupport_diagProj_subset _,
      Matrix.FinSuppMatrix.colSupport_diagProj_subset _, hst₀⟩
  let chainFun : ∀ i : ℕ, RealizationStep F s b r i :=
    Nat.rec st₀ fun i st ↦ (nextRealizationStep hS hfin hs hs_fin b r hb hb_dvd hr_eq st).1
  obtain ⟨chain, hmul_step⟩ : ∃ chain : ∀ i : ℕ, RealizationStep F s b r i,
      ∀ i, (chain (i + 1)).e * (chain i).e = (chain i).e ∧
        (chain i).e * (chain (i + 1)).e = (chain i).e :=
    ⟨chainFun, fun i ↦ (nextRealizationStep hS hfin hs hs_fin b r hb hb_dvd hr_eq (chainFun i)).2⟩
  let e : ℕ → Ambient := fun i ↦ (chain i).e
  have he : ∀ i, IsIdempotentElem (e i) := fun i ↦ (chain i).he
  have he0 : ∀ i, e i ≠ 0 := fun i ↦ (chain i).he0
  have hmono_corner : ∀ i, (Subsemigroup.corner (e i) : Set Ambient) ⊆
      Subsemigroup.corner (e (i + 1)) := by
    intro i x hx
    rw [SetLike.mem_coe, Subsemigroup.mem_corner_iff (he i)] at hx
    rw [SetLike.mem_coe, Subsemigroup.mem_corner_iff (he (i + 1))]
    exact ⟨by rw [← hx.1, ← mul_assoc, (hmul_step i).1],
      by rw [← hx.2, mul_assoc, (hmul_step i).2]⟩
  have hmono_le : ∀ {i j : ℕ}, i ≤ j →
      (Subsemigroup.corner (e i) : Set Ambient) ⊆ Subsemigroup.corner (e j) := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step m hkm ih => exact ih.trans (hmono_corner m)
  let A_sub : NonUnitalSubalgebra F Ambient :=
    { carrier := ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set Ambient)
      zero_mem' := Set.mem_iUnion.mpr
        ⟨0, (Subsemigroup.mem_corner_iff (he 0)).mpr ⟨mul_zero _, zero_mul _⟩⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
        have hxi' := (Subsemigroup.mem_corner_iff (he (max i j))).mp
          (hmono_le (le_max_left i j) hxi)
        have hyj' := (Subsemigroup.mem_corner_iff (he (max i j))).mp
          (hmono_le (le_max_right i j) hyj)
        exact Set.mem_iUnion.mpr ⟨max i j, (Subsemigroup.mem_corner_iff (he (max i j))).mpr
          ⟨by rw [mul_add, hxi'.1, hyj'.1], by rw [add_mul, hxi'.2, hyj'.2]⟩⟩
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max i j, mul_mem (hmono_le (le_max_left i j) hxi)
          (hmono_le (le_max_right i j) hyj)⟩
      smul_mem' := by
        rintro c x hx
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        have hx' := (Subsemigroup.mem_corner_iff (he i)).mp hxi
        refine Set.mem_iUnion.mpr ⟨i, (Subsemigroup.mem_corner_iff (he i)).mpr ?_⟩
        exact ⟨by rw [mul_smul_comm, hx'.1], by rw [smul_mul_assoc, hx'.2]⟩ }
  have hA_loc : Algebra.IsNonUnitalLocallyMatrix F A_sub :=
    isNonUnitalLocallyMatrix_of_approximativeCorner A_sub he hmono_corner rfl
      (fun i ↦ hAmb.isLocallyMatrix_corner (he i) (he0 i))
  have hA_rank : Module.rank F A_sub ≤ Cardinal.aleph0 :=
    (A_sub.toSubmodule.subtype.rank_le_of_injective Subtype.val_injective).trans
      (Matrix.FinSuppMatrix.rank_le_aleph0
        (Algebra.rank_steinitzLocallyMatrixAlgebra_le_aleph0 F s))
  have hA_spec : spec F A_sub = S := by
    rw [lem_II_2_2_new_of_isApproximativeCorner A_sub he he0 hmono_corner rfl]
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, ht⟩
      have hCi : Algebra.IsLocallyMatrix F (he i).Corner :=
        hAmb.isLocallyMatrix_corner (he i) (he0 i)
      rw [mem_spec_iff_of_isLocallyMatrix hCi, (chain i).hst] at ht
      rcases ht with ⟨a, c, hc, hac, rfl⟩
      obtain ⟨hbc'0, hdiv0⟩ := divNat_ratMul_eq (hb i) hc
      let d : ℕ+ := PNat.gcd (r i) c
      let r' : ℕ+ := ⟨(r i : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd (r i).pos
        (PNat.dvd_iff.mp (PNat.gcd_dvd_left (r i) c))) d.pos⟩
      let c' : ℕ+ := ⟨(c : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd c.pos
        (PNat.dvd_iff.mp (PNat.gcd_dvd_right (r i) c))) d.pos⟩
      have hbc' : b i * c' ∈ omegaSet s := hbc'0
      have hdiv : divNat (ratMul (r i) (b i) s) c = ratMul r' (b i * c') s := hdiv0
      have hrd : (d : ℕ) * (r' : ℕ) = (r i : ℕ) :=
        Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_left (r i) c))
      have hcd : (d : ℕ) * (c' : ℕ) = (c : ℕ) :=
        Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_right (r i) c))
      have hrat_eq : ratMul a c (ratMul (r i) (b i) s) = ratMul (a * r') (b i * c') s := by
        rw [ratMul_def, hdiv, ratMul_def, ratMul_def, ofNat_mul, mul_assoc]
      rw [hrat_eq]
      have hd_pos : (0 : ℝ) < ((d : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
      have hac_real : ((a : ℕ) : ℝ) ≤ ((c : ℕ) : ℝ) := Nat.cast_le.mpr hac
      have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := Nat.cast_pos.mpr a.pos
      have hmul_lhs : ((d : ℕ) : ℝ) * (((a * r' : ℕ+) : ℕ) : ℝ) =
          ((a : ℕ) : ℝ) * ((r i : ℕ) : ℝ) := by
        rw [PNat.mul_coe, Nat.cast_mul]
        have hrd_r : ((d : ℕ) : ℝ) * ((r' : ℕ) : ℝ) = ((r i : ℕ) : ℝ) := by exact_mod_cast hrd
        calc
          ((d : ℕ) : ℝ) * (((a : ℕ) : ℝ) * ((r' : ℕ) : ℝ))
              = ((a : ℕ) : ℝ) * (((d : ℕ) : ℝ) * ((r' : ℕ) : ℝ)) := by ring
          _ = ((a : ℕ) : ℝ) * ((r i : ℕ) : ℝ) := by rw [hrd_r]
      have hmul_rhs : ((d : ℕ) : ℝ) * (((b i * c' : ℕ+) : ℕ) : ℝ) =
          ((c : ℕ) : ℝ) * ((b i : ℕ) : ℝ) := by
        rw [PNat.mul_coe, Nat.cast_mul]
        have hcd_r : ((d : ℕ) : ℝ) * ((c' : ℕ) : ℝ) = ((c : ℕ) : ℝ) := by exact_mod_cast hcd
        calc
          ((d : ℕ) : ℝ) * (((b i : ℕ) : ℝ) * ((c' : ℕ) : ℝ))
              = (((d : ℕ) : ℝ) * ((c' : ℕ) : ℝ)) * ((b i : ℕ) : ℝ) := by ring
          _ = ((c : ℕ) : ℝ) * ((b i : ℕ) : ℝ) := by rw [hcd_r]
      have hdens_nonneg : 0 ≤ satDensity S s :=
        zero_le_one.trans (lem_II_1_4_new hS hfin hs hs_inf).1
      rcases lem_II_1_9_new hS hfin hall_inf hs with hclosed | hopen
      · rw [hclosed, mem_satClosedSet_iff_le_of_finiteExponents hs_fin hbc']
        have hri_le : ((r i : ℕ) : ℝ) ≤ satDensity S s * ((b i : ℕ) : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (b i).pos)).mp
            (multBoundNat_ratio_le_satDensity hS hfin hs (hb i))
        refine le_of_mul_le_mul_left ?_ hd_pos
        rw [hmul_lhs, mul_left_comm, hmul_rhs]
        calc
          ((a : ℕ) : ℝ) * ((r i : ℕ) : ℝ)
              ≤ ((a : ℕ) : ℝ) * (satDensity S s * ((b i : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hri_le ha_pos.le
          _ ≤ ((c : ℕ) : ℝ) * (satDensity S s * ((b i : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hac_real (mul_nonneg hdens_nonneg (Nat.cast_nonneg _))
          _ = satDensity S s * (((c : ℕ) : ℝ) * ((b i : ℕ) : ℝ)) := by ring
      · rw [hopen, mem_satOpenSet_iff_lt_of_finiteExponents hs_fin hbc']
        have hri_mem : ratMul (r i) (b i) s ∈ satOpenSet (satDensity S s) s := by
          rw [← hopen, ratMul_def]
          exact (mem_sat_mul_divNat_iff hS hfin hs (hb i)).mpr (hr_eq i).le
        have hri_lt : ((r i : ℕ) : ℝ) < satDensity S s * ((b i : ℕ) : ℝ) :=
          (mem_satOpenSet_iff_lt_of_finiteExponents hs_fin (hb i)).mp hri_mem
        refine lt_of_mul_lt_mul_left ?_ hd_pos.le
        rw [hmul_lhs, mul_left_comm, hmul_rhs]
        calc
          ((a : ℕ) : ℝ) * ((r i : ℕ) : ℝ)
              < ((a : ℕ) : ℝ) * (satDensity S s * ((b i : ℕ) : ℝ)) :=
                mul_lt_mul_of_pos_left hri_lt ha_pos
          _ ≤ ((c : ℕ) : ℝ) * (satDensity S s * ((b i : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hac_real (mul_nonneg hdens_nonneg (Nat.cast_nonneg _))
          _ = satDensity S s * (((c : ℕ) : ℝ) * ((b i : ℕ) : ℝ)) := by ring
    · intro ht
      obtain ⟨a, b₀, _, hb₀, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s hs t ht)
      let i : ℕ := (b₀ : ℕ)
      have hb₀_dvd : b₀ ∣ b i := dvd_omegaChain_of_mem hb₀
      let k : ℕ+ := ⟨(b i : ℕ) / (b₀ : ℕ),
        Nat.div_pos (Nat.le_of_dvd (b i).pos (PNat.dvd_iff.mp hb₀_dvd)) b₀.pos⟩
      have hkb : k * b₀ = b i := PNat.eq ((Nat.mul_comm _ _).trans
        (Nat.mul_div_cancel' (PNat.dvd_iff.mp hb₀_dvd)))
      have hrat_eq : ratMul (k * a) (b i) s = ratMul a b₀ s := by
        rw [← hkb]; exact ratMul_mul_left k a b₀ (hkb ▸ hb i)
      have hka_le : k * a ≤ r i := by
        change ((k * a : ℕ+) : ℕ) ≤ multBoundNat S s (b i)
        rw [← mem_sat_mul_divNat_iff hS hfin hs (hb i), ← ratMul_def, hrat_eq]
        exact ht
      have hr_mem : r i ∈ omegaSet (Algebra.steinitzNumber F (he i).Corner) := by
        rw [mem_omegaSet_iff, (chain i).hst, ratMul_def]
        intro p; rw [Supernatural.mul_apply]; exact le_self_add
      have hCi : Algebra.IsLocallyMatrix F (he i).Corner :=
        hAmb.isLocallyMatrix_corner (he i) (he0 i)
      refine ⟨i, (mem_spec_iff_of_isLocallyMatrix hCi).mpr ⟨k * a, r i, hr_mem, hka_le, ?_⟩⟩
      rw [(chain i).hst, ratMul_def (k * a), divNat_ratMul_left, ← ratMul_def (k * a), hrat_eq]
  exact ⟨A_sub, inferInstance, inferInstance, inferInstance, inferInstance, hA_loc, hA_rank,
    hA_spec⟩

/-- **Theorem II.2.1 (1)** (`main.tex:158`, `main.tex:342–379`):
For every field `F : Type u` and every saturated subset `S ⊆ TauCeti.Supernatural`, there exists
a countable-dimensional (possibly non-unital) locally matrix `F`-algebra `A : Type u` with
`spec F A = S`. -/
theorem th_II_2_1_new_one {F : Type u} [Field F] {S : Set Supernatural}
    (hS : IsSaturated S) :
    ∃ (A : Type u) (_ : NonUnitalRing A) (_ : Module F A)
      (_ : IsScalarTower F A A) (_ : SMulCommClass F A A),
      Algebra.IsNonUnitalLocallyMatrix F A ∧
        Module.rank F A ≤ Cardinal.aleph0 ∧ spec F A = S := by
  by_cases hnat : ∀ s ∈ S, s.IsNatural
  · rcases lem_II_1_10_new hS hnat with ⟨n, rfl⟩ | rfl
    · refine ⟨Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F, inferInstance, inferInstance,
        inferInstance, inferInstance,
        (Algebra.isLocallyMatrix_matrix F n.pos).isNonUnitalLocallyMatrix,
        (Module.rank_lt_aleph0 F (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F)).le,
        spec_matrix F n.pos⟩
    · refine ⟨Matrix.FinSuppMatrix ℕ F, inferInstance, inferInstance,
        inferInstance, inferInstance,
        (isLocallyMatrix_field F).isNonUnitalLocallyMatrix_finSuppMatrix,
        Matrix.FinSuppMatrix.rank_le_aleph0 (Module.rank_lt_aleph0 F F).le, ?_⟩
      rw [spec_finSuppMatrix (isLocallyMatrix_field F), steinitzNumber_field,
        satInftySet_of_isNatural (isNatural_ofNat 1)]
  · push Not at hnat
    rcases hnat with ⟨s₀, hs₀, hs₀_inf⟩
    by_cases hinf_type : IsInfiniteType S
    · have hS_eq := lem_II_1_3_new_part2 hS hinf_type s₀ hs₀
      refine ⟨Matrix.FinSuppMatrix ℕ (Algebra.steinitzLocallyMatrixAlgebra F s₀),
        inferInstance, inferInstance, inferInstance, inferInstance,
        (Algebra.isLocallyMatrix_steinitzLocallyMatrixAlgebra F s₀)
          |>.isNonUnitalLocallyMatrix_finSuppMatrix,
        Matrix.FinSuppMatrix.rank_le_aleph0
          (Algebra.rank_steinitzLocallyMatrixAlgebra_le_aleph0 F s₀), ?_⟩
      rw [spec_finSuppMatrix (Algebra.isLocallyMatrix_steinitzLocallyMatrixAlgebra F s₀),
        Algebra.steinitzNumber_steinitzLocallyMatrixAlgebra, ← hS_eq]
    · exact realization_finiteType hS (isFiniteType_iff_not_isInfiniteType.mpr hinf_type)
        hs₀ hs₀_inf

end Realization

/-! ### 3. Unital Criterion Forward Direction (`Th4_Spec` `→`) -/

section UnitalForward

/-- **Theorem 4 (`\label{Th4_Spec}`, `→` direction)** (`main.tex:169`, `main.tex:442`):
If a locally matrix `F`-algebra `A` is unital, then its spectrum is either `natIntervalSet n` for
some `n : ℕ+` or `satClosedSet (u / v) s` for an infinite Steinitz number `s` and coprime
`u, v : ℕ+` with `v ∈ omegaSet s` and `1 ≤ u / v`. -/
theorem th4_Spec_forward {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hA : Algebra.IsNonUnitalLocallyMatrix F A)
    (hunital : ∃ one : A, ∀ x : A, one * x = x ∧ x * one = x) :
    (∃ n : ℕ+, spec F A = natIntervalSet n) ∨
      ∃ (s : Supernatural) (u v : ℕ+), ¬ s.IsNatural ∧ Nat.Coprime (u : ℕ) (v : ℕ) ∧
        v ∈ omegaSet s ∧ 1 ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) ∧
        spec F A = satClosedSet (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) s := by
  obtain ⟨one, hone⟩ := hunital
  have hone_idem : IsIdempotentElem one := (hone one).1
  have hone_ne : one ≠ 0 := fun h0 ↦ by
    obtain ⟨x, y, hxy⟩ := hA.nontrivial
    exact hxy (by rw [← (hone x).1, ← (hone y).1, h0, zero_mul, zero_mul])
  let e_corner : A ≃ₙₐ[F] hone_idem.Corner :=
    { toFun := fun x ↦ ⟨x, (Subsemigroup.mem_corner_iff hone_idem).mpr (hone x)⟩
      invFun := fun y ↦ y.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hC : Algebra.IsLocallyMatrix F hone_idem.Corner :=
    hA.isLocallyMatrix_corner hone_idem hone_ne
  have hspec_eq : spec F A = spec F hone_idem.Corner := spec_congr_nonUnitalAlgEquiv e_corner
  let s := Algebra.steinitzNumber F hone_idem.Corner
  by_cases hs_nat : s.IsNatural
  · obtain ⟨n, hn⟩ := isNatural_def.mp hs_nat
    obtain ⟨φ⟩ := Algebra.IsLocallyMatrix.algEquiv_matrix_of_steinitzNumber_ofNat hC hn.symm
    left
    refine ⟨n, ?_⟩
    rw [hspec_eq, spec_congr_algEquiv φ, spec_matrix F n.pos]
    exact congrArg natIntervalSet (PNat.eq rfl)
  · right
    refine ⟨s, 1, 1, hs_nat, Nat.coprime_one_left 1, one_mem_omegaSet s, by norm_num, ?_⟩
    rw [hspec_eq]
    ext t
    rw [mem_spec_iff_of_isLocallyMatrix hC, mem_satClosedSet_iff]
    constructor
    · rintro ⟨a, b, hb, hab, rfl⟩
      refine ⟨a, b, hb, ?_, rfl⟩
      norm_num; exact hab
    · rintro ⟨a, b, hb, hab, rfl⟩
      refine ⟨a, b, hb, ?_, rfl⟩
      norm_num at hab; exact hab

end UnitalForward

/-! ### 4. Standard-Lean-Axioms Case-2 Refutations (`Th_II.2.1_new` (2) and `Th4_Spec`) -/

section Refutations

/-- **Case-2 refutation of `Th_II.2.1_new` (2)** (`main.tex:159`): countable-dimensional
locally matrix `F`-algebras are not uniquely determined up to isomorphism by their spectra.
Witnessed over any field `F` by the unital dyadic CAR algebra
`A = Algebra.dyadicLocallyMatrixAlgebra F` and the non-unital stabilization
`B = Matrix.FinSuppMatrix ℕ A`, which share the spectrum `satInftySet dyadicSupernatural`. -/
theorem not_th_II_2_1_new_two (F : Type u) [Field F] :
    ¬ ∀ (A B : Type u) [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
      [SMulCommClass F A A] [NonUnitalRing B] [Module F B] [IsScalarTower F B B]
      [SMulCommClass F B B],
      Algebra.IsNonUnitalLocallyMatrix F A → Algebra.IsNonUnitalLocallyMatrix F B →
      Module.rank F A ≤ Cardinal.aleph0 → Module.rank F B ≤ Cardinal.aleph0 →
      spec F A = spec F B → Nonempty (A ≃ₙₐ[F] B) := by
  intro H
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  let B := Matrix.FinSuppMatrix ℕ A
  have hA_unital := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have hA : Algebra.IsNonUnitalLocallyMatrix F A := hA_unital.isNonUnitalLocallyMatrix
  have hB : Algebra.IsNonUnitalLocallyMatrix F B :=
    hA_unital.isNonUnitalLocallyMatrix_finSuppMatrix
  have hrA : Module.rank F A ≤ Cardinal.aleph0 :=
    (Algebra.rank_dyadicLocallyMatrixAlgebra_eq_aleph0 F).le
  have hrB : Module.rank F B ≤ Cardinal.aleph0 := Matrix.FinSuppMatrix.rank_le_aleph0 hrA
  have hspec : spec F A = spec F B :=
    (spec_dyadicLocallyMatrixAlgebra F).trans (spec_finSuppMatrix_dyadic F).symm
  obtain ⟨φ⟩ := H A B hA hB hrA hrB hspec
  have : Nontrivial A := hA.nontrivial
  obtain ⟨x, hx⟩ := Matrix.FinSuppMatrix.exists_mul_ne_of_infinite (φ 1)
  apply hx
  calc
    φ 1 * x = φ 1 * φ (φ.symm x) := by rw [φ.apply_symm_apply]
    _ = φ (1 * φ.symm x) := (map_mul φ 1 (φ.symm x)).symm
    _ = x := by rw [one_mul, φ.apply_symm_apply]

/-- **Case-2 refutation of `Th4_Spec` (`←`)** (`main.tex:169`): a locally matrix `F`-algebra
whose spectrum has the form `satClosedSet (u / v) s` (`¬ s.IsNatural`, `Nat.Coprime u v`,
`v ∈ omegaSet s`, `1 ≤ u / v`) need not be unital. Witnessed over any field `F` by
`B = Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)` with `s = dyadicSupernatural`
and `u = v = 1`. -/
theorem not_th4_Spec (F : Type u) [Field F] :
    ¬ ∀ (A : Type u) [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
      [SMulCommClass F A A],
      Algebra.IsNonUnitalLocallyMatrix F A →
      ((∃ one : A, ∀ x : A, one * x = x ∧ x * one = x) ↔
        ((∃ n : ℕ+, spec F A = natIntervalSet n) ∨
          ∃ (s : Supernatural) (u v : ℕ+), ¬ s.IsNatural ∧ Nat.Coprime (u : ℕ) (v : ℕ) ∧
            v ∈ omegaSet s ∧ 1 ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) ∧
            spec F A = satClosedSet (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) s)) := by
  intro H
  let A := Algebra.dyadicLocallyMatrixAlgebra F
  let B := Matrix.FinSuppMatrix ℕ A
  have hA_unital := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra F
  have hB : Algebra.IsNonUnitalLocallyMatrix F B :=
    hA_unital.isNonUnitalLocallyMatrix_finSuppMatrix
  have hspec : spec F B =
      satClosedSet ((((1 : ℕ+) : ℕ) : ℝ) / (((1 : ℕ+) : ℕ) : ℝ)) dyadicSupernatural := by
    rw [spec_finSuppMatrix_dyadic F, ← spec_dyadicLocallyMatrixAlgebra F,
      spec_dyadicLocallyMatrixAlgebra_eq_satClosedSet F]
    norm_num
  have hrhs : (∃ n : ℕ+, spec F B = natIntervalSet n) ∨
      ∃ (s : Supernatural) (u v : ℕ+), ¬ s.IsNatural ∧ Nat.Coprime (u : ℕ) (v : ℕ) ∧
        v ∈ omegaSet s ∧ 1 ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) ∧
        spec F B = satClosedSet (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) s :=
    Or.inr ⟨dyadicSupernatural, 1, 1, not_isNatural_primePower_top ⟨2, Nat.prime_two⟩,
      Nat.coprime_one_left 1, one_mem_omegaSet dyadicSupernatural, by norm_num, hspec⟩
  obtain ⟨one, hone⟩ := (H B hB).mpr hrhs
  have : Nontrivial A := hA_unital.isNonUnitalLocallyMatrix.nontrivial
  obtain ⟨x, hx⟩ := Matrix.FinSuppMatrix.exists_mul_ne_of_infinite one
  exact hx (hone x).1

end Refutations

end Papers.arxiv_2011_08264
