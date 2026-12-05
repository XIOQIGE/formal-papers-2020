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

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Saturation of Spectra of Locally Matrix Algebras and Canonical Examples

This module formalizes Theorem 1, Examples 1–4, and Lemma
`\label{Lem_II.1.7_new}` from Oksana Bezushchak, *Spectra of locally matrix algebras*
(`arXiv:2011.08264`):

* **Idempotent corner and Steinitz helpers**: `exists_idemLe_upper`, `corner_corner_algEquiv`,
  `steinitzNumber_congr_of_algEquiv`, `mem_matrixDegreeSet_of_ofNat_le_steinitzNumber`, and
  `omegaSet_unbounded_of_not_isNatural`.
* **Theorem 1 (`th1_Spec`)**: For every locally matrix `F`-algebra `A`, `spec F A` is saturated.
* **Canonical saturated families**: `isSaturated_natIntervalSet` (Example 1),
  `isSaturated_natSet`, `isSaturated_satInftySet`, `satInftySet_eq_of_mem`,
  `satInftySet_of_isNatural` (Example 2), `isSaturated_satClosedSet` (Example 3 and
  `\label{Lem_II.1.7_new}`), and `isSaturated_satOpenSet_of_pos` (Example 4 and
  `\label{Lem_II.1.7_new}`).
* **Standing non-vacuity witnesses**: `standing_nonvacuity_dyadic_spec` and
  `standing_nonvacuity_finSuppMatrix_spec`.

## Source correspondence

* `main.tex` (`arXiv:2011.08264`):
  Theorem 1 (`\label{Th1_Spec}`, L123, L176–189), Examples 1–4 (L129–143),
  Lemma `\label{Lem_II.1.7_new}` (L284–289).

## Formalization Notes

None in statements; in the proof of Condition 3 of Theorem 1 (`main.tex:188`), the equality
`rk(e₂) = n * rk(e₁)` requires finite prime exponents in `st(e₃ A e₃)`, while the case where
some prime `p` has infinite exponent in `st(e₃ A e₃)` is handled directly by embedding
`Matrix (Fin (p^m)) (Fin (p^m)) F` into `e₁ A e₁`.
-/

public section

namespace Papers.arxiv_2011_08264

open TauCeti (Supernatural)
open TauCeti.Supernatural

section CornerAndSteinitzHelpers

private theorem ofNat_primePower_eq_zero_of_ne {p q : Nat.Primes} (hqp : q ≠ p) (m : ℕ) :
    ofNat ⟨(p : ℕ) ^ m, pow_pos (Nat.Prime.pos p.2) m⟩ q = 0 := by
  let pm : ℕ+ := ⟨(p : ℕ) ^ m, pow_pos (Nat.Prime.pos p.2) m⟩
  have hndvd : ¬ (q : ℕ) ∣ (pm : ℕ) := fun hdvd ↦
    hqp (Subtype.ext (((Nat.dvd_prime p.2).mp (Nat.Prime.dvd_of_dvd_pow q.2 hdvd)).resolve_left
      (Nat.Prime.ne_one q.2)))
  change ofNat pm q = 0
  rw [ofNat_apply_eq_factorization pm q, Nat.factorization_eq_zero_of_not_dvd hndvd,
    Nat.cast_zero]

private theorem prime_not_dvd_prod {q : Nat.Primes} {S : Finset Nat.Primes} (hq : q ∉ S) :
    ¬ (q : ℕ) ∣ ∏ t ∈ S, (t : ℕ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Nat.Prime.not_dvd_one q.2
  | @insert r S hrS ih =>
      rw [Finset.prod_insert hrS, Nat.Prime.dvd_mul q.2]
      rintro (hd | hd)
      · have hqr : q = r :=
          Subtype.ext (((Nat.dvd_prime r.2).mp hd).resolve_left (Nat.Prime.ne_one q.2))
        exact hq (hqr ▸ Finset.mem_insert_self r S)
      · exact ih (fun hqS ↦ hq (Finset.mem_insert_of_mem hqS)) hd

/-- Any two elements `e₁, e₂` of a non-unital locally matrix `F`-algebra `A` lie inside the
corner of a common nonzero idempotent `e₃ : A`. -/
theorem exists_idemLe_upper {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    (hA : Algebra.IsNonUnitalLocallyMatrix F A) (e₁ e₂ : A) :
    ∃ (e₃ : A) (_ : IsIdempotentElem e₃), e₃ ≠ 0 ∧ idemLe e₁ e₃ ∧ idemLe e₂ e₃ := by
  classical
  obtain ⟨n, hn, B, hS, ⟨φ⟩⟩ := hA {e₁, e₂}
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let e₃B : B := φ.symm 1
  have hφ1 : φ e₃B = 1 := φ.apply_symm_apply 1
  have he₃_idem : IsIdempotentElem (e₃B : A) := by
    rw [IsIdempotentElem]
    exact congrArg Subtype.val (φ.toRingEquiv.injective (by
      change φ (e₃B * e₃B) = φ e₃B; rw [map_mul, hφ1, mul_one]))
  have he₃_ne : (e₃B : A) ≠ 0 := fun h0 ↦ one_ne_zero (α := Matrix (Fin n) (Fin n) F) <| by
    simpa [hφ1] using congrArg φ (Subtype.ext h0 : e₃B = 0)
  have hle_of_mem : ∀ x ∈ B, idemLe x (e₃B : A) := fun x hx ↦
    ⟨congrArg Subtype.val (φ.toRingEquiv.injective (by
      change φ (e₃B * ⟨x, hx⟩) = φ ⟨x, hx⟩; rw [map_mul, hφ1, one_mul])),
     congrArg Subtype.val (φ.toRingEquiv.injective (by
      change φ (⟨x, hx⟩ * e₃B) = φ ⟨x, hx⟩; rw [map_mul, hφ1, mul_one]))⟩
  exact ⟨e₃B, he₃_idem, he₃_ne,
    hle_of_mem e₁ (hS (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))),
    hle_of_mem e₂ (hS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))))⟩

/-- If `f` is an idempotent in the corner `he.Corner`, its iterated corner inside `he.Corner`
is canonically isomorphic as an `F`-algebra to the ambient corner `hf₁.Corner`. -/
def corner_corner_algEquiv {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e)
    {f : he.Corner} (hf : IsIdempotentElem f) (hf₁ : IsIdempotentElem f.1) :
    hf.Corner ≃ₐ[F] hf₁.Corner where
  toFun x := ⟨x.1.1, (Subsemigroup.mem_corner_iff hf₁).mpr
    ⟨congrArg Subtype.val (hf.mul_corner_val x), congrArg Subtype.val (hf.corner_val_mul x)⟩⟩
  invFun y :=
    have hy_e : y.1 ∈ Subsemigroup.corner e := (Subsemigroup.mem_corner_iff he).mpr
      ⟨by rw [← hf₁.mul_corner_val y, ← mul_assoc, he.mul_corner_val f],
       by rw [← hf₁.corner_val_mul y, mul_assoc, he.corner_val_mul f]⟩
    ⟨⟨y.1, hy_e⟩, (Subsemigroup.mem_corner_iff hf).mpr
      ⟨Subtype.ext (hf₁.mul_corner_val y), Subtype.ext (hf₁.corner_val_mul y)⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' r := Subtype.ext (by
    change r • f.1 = (algebraMap F hf₁.Corner r).1; rw [IsIdempotentElem.Corner.val_algebraMap])

/-- The Steinitz number of a unital `F`-algebra is invariant under `F`-algebra isomorphisms. -/
theorem steinitzNumber_congr_of_algEquiv {F A C : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring C] [Algebra F C] (e : A ≃ₐ[F] C) :
    Algebra.steinitzNumber F A = Algebra.steinitzNumber F C := by
  have hset : Algebra.matrixDegreeSet F A = Algebra.matrixDegreeSet F C := by
    ext d; simp only [Algebra.mem_matrixDegreeSet]
    exact ⟨fun ⟨B, ⟨φ⟩⟩ ↦ ⟨B.map e.toAlgHom,
        ⟨(B.equivMapOfInjective e.toAlgHom e.injective).symm.trans φ⟩⟩,
      fun ⟨B, ⟨φ⟩⟩ ↦ ⟨B.map e.symm.toAlgHom,
        ⟨(B.equivMapOfInjective e.symm.toAlgHom e.symm.injective).symm.trans φ⟩⟩⟩
  rw [Algebra.steinitzNumber_def, Algebra.steinitzNumber_def, hset]

private noncomputable def matrixOneAlgEquivSelf (F : Type*) [Field F] :
    F ≃ₐ[F] Matrix (Fin 1) (Fin 1) F where
  toFun c := Matrix.of fun _ _ ↦ c
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  map_mul' _ _ := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' _ := by ext i j; fin_cases i; fin_cases j; simp [Algebra.algebraMap_eq_smul_one]

private theorem one_mem_matrixDegreeSet {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hR : Algebra.IsLocallyMatrix F R) : (1 : ℕ+) ∈ Algebra.matrixDegreeSet F R := by
  have : IsSimpleRing R := hR.isSimpleRing
  have : Nontrivial R := inferInstance
  rw [Algebra.mem_matrixDegreeSet]
  exact ⟨⊥, ⟨(Algebra.botEquiv F R).trans (matrixOneAlgEquivSelf F)⟩⟩

private theorem mem_matrixDegreeSet_of_dvd {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {c d : ℕ+} (hcd : c ∣ d) (hd : d ∈ Algebra.matrixDegreeSet F R) :
    c ∈ Algebra.matrixDegreeSet F R := by
  rcases hd with ⟨B, ⟨φ⟩⟩; rcases hcd with ⟨q, hq⟩
  have hmul : (d : ℕ) = (c : ℕ) * (q : ℕ) := congrArg PNat.val hq
  let reidx := Matrix.reindexAlgEquiv F F (finProdFinEquiv.trans (finCongr hmul.symm))
  let ι : Matrix (Fin (c : ℕ)) (Fin (c : ℕ)) F →ₐ[F]
      Matrix (Fin (c : ℕ) × Fin (q : ℕ)) (Fin (c : ℕ) × Fin (q : ℕ)) F :=
    { toFun := fun M ↦ Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin (q : ℕ)) (Fin (q : ℕ)) F)
      map_one' := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      map_mul' := fun M N ↦ by
        simpa using Matrix.mul_kronecker_mul M N (1 : Matrix (Fin (q : ℕ)) (Fin (q : ℕ)) F) 1
      map_zero' := by ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply]
      map_add' := fun M N ↦ by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, add_mul]
      commutes' := fun r ↦ by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Matrix.kroneckerMap_apply, Prod.ext_iff]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj] }
  have hι_inj : Function.Injective ι := fun M N hMN ↦ by
    ext i j
    simpa [ι, Matrix.kroneckerMap_apply, Matrix.one_apply] using
      congrFun (congrFun hMN (i, ⟨0, q.pos⟩)) (j, ⟨0, q.pos⟩)
  let f : Matrix (Fin (c : ℕ)) (Fin (c : ℕ)) F →ₐ[F] R :=
    B.val.comp (φ.symm.toAlgHom.comp (reidx.toAlgHom.comp ι))
  rw [Algebra.mem_matrixDegreeSet]
  exact ⟨f.range, ⟨(AlgEquiv.ofInjective f
    (Subtype.val_injective.comp (φ.symm.injective.comp (reidx.injective.comp hι_inj)))).symm⟩⟩

private theorem lcm_mem_matrixDegreeSet {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (hR : Algebra.IsLocallyMatrix F R) {d₁ d₂ : ℕ+}
    (hd₁ : d₁ ∈ Algebra.matrixDegreeSet F R) (hd₂ : d₂ ∈ Algebra.matrixDegreeSet F R) :
    PNat.lcm d₁ d₂ ∈ Algebra.matrixDegreeSet F R := by
  obtain ⟨d₃, hd₃, h₁, h₂⟩ := hR.matrixDegreeSet_directed hd₁ hd₂
  exact mem_matrixDegreeSet_of_dvd (PNat.lcm_dvd h₁ h₂) hd₃

/-- If `R` is a unital locally matrix `F`-algebra and `n : ℕ+` divides
`Algebra.steinitzNumber F R` (`ofNat n ≤ Algebra.steinitzNumber F R`), then
`n ∈ Algebra.matrixDegreeSet F R`. -/
theorem mem_matrixDegreeSet_of_ofNat_le_steinitzNumber {F R : Type*} [Field F] [Ring R]
    [Algebra F R] (hR : Algebra.IsLocallyMatrix F R) {n : ℕ+}
    (hn : ofNat n ≤ Algebra.steinitzNumber F R) : n ∈ Algebra.matrixDegreeSet F R := by
  classical
  have hprime_witness : ∀ p ∈ (n : ℕ).primeFactors, ∃ (hp : Nat.Prime p) (d : ℕ+),
      d ∈ Algebra.matrixDegreeSet F R ∧ ofNat n ⟨p, hp⟩ ≤ ofNat d ⟨p, hp⟩ := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    let q : Nat.Primes := ⟨p, hp_prime⟩; let k : ℕ := (n : ℕ).factorization p
    have hk_pos : 0 < k :=
      hp_prime.factorization_pos_of_dvd n.ne_zero (Nat.dvd_of_mem_primeFactors hp)
    have hq_le : (k : ℕ∞) ≤ ⨆ d ∈ Algebra.matrixDegreeSet F R, ofNat d q := by
      have h1 := le_iff.mp hn q
      rw [Algebra.steinitzNumber_def, ofNat_apply_eq_factorization n q] at h1
      simpa only [Supernatural.iSup_apply] using h1
    have hnot : ¬ (⨆ d ∈ Algebra.matrixDegreeSet F R, ofNat d q) ≤ ((k - 1 : ℕ) : ℕ∞) :=
      fun hle ↦ absurd (Nat.cast_le.mp (hq_le.trans hle)) (by omega)
    simp only [iSup_le_iff, not_forall] at hnot
    rcases hnot with ⟨d, hd, hgt⟩
    have hk_le : (k : ℕ∞) ≤ ofNat d q := by
      have hlt : ((k - 1 : ℕ) : ℕ∞) < ofNat d q := not_le.mp hgt
      cases hdq : ofNat d q with
      | top => exact le_top
      | coe m => rw [hdq] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
    exact ⟨hp_prime, d, hd, (ofNat_apply_eq_factorization n q).symm ▸ hk_le⟩
  have hfinset : ∀ S : Finset ℕ, S ⊆ (n : ℕ).primeFactors →
      ∃ D ∈ Algebra.matrixDegreeSet F R, ∀ p ∈ S, ∀ (hp : Nat.Prime p),
        ofNat n ⟨p, hp⟩ ≤ ofNat D ⟨p, hp⟩ := by
    intro S hS; induction S using Finset.induction_on with
    | empty =>
        exact ⟨1, one_mem_matrixDegreeSet hR, fun _ hp _ ↦ absurd hp (Finset.notMem_empty _)⟩
    | @insert p S _ ih =>
        obtain ⟨D₁, hD₁, hD₁_le⟩ := ih (fun q hq ↦ hS (Finset.mem_insert_of_mem hq))
        obtain ⟨_, d_p, hd_p, hdp_le⟩ := hprime_witness p (hS (Finset.mem_insert_self p S))
        refine ⟨PNat.lcm D₁ d_p, lcm_mem_matrixDegreeSet hR hD₁ hd_p, fun q hq hq_prime ↦ ?_⟩
        let q' : Nat.Primes := ⟨q, hq_prime⟩
        change ofNat n q' ≤ ofNat (PNat.lcm D₁ d_p) q'
        rw [ofNat_lcm, Supernatural.sup_apply]
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact le_trans hdp_le le_sup_right
        · exact le_trans (hD₁_le q hqS hq_prime) le_sup_left
  obtain ⟨D, hD, hD_le⟩ := hfinset (n : ℕ).primeFactors Finset.Subset.rfl
  have hn_le_D : ofNat n ≤ ofNat D := fun p ↦ by
    by_cases hp : (p : ℕ) ∈ (n : ℕ).primeFactors
    · exact hD_le p hp p.2
    · have hz : (n : ℕ).factorization (p : ℕ) = 0 := Nat.factorization_eq_zero_of_not_dvd
        fun hdvd ↦ hp (Nat.mem_primeFactors.mpr ⟨p.2, hdvd, n.ne_zero⟩)
      rw [ofNat_apply_eq_factorization, hz, Nat.cast_zero]; exact bot_le
  exact mem_matrixDegreeSet_of_dvd (ofNat_le_ofNat_iff.mp hn_le_D) hD

/-- For any infinite Steinitz number `s` (`¬ s.IsNatural`), the finite-divisor set `omegaSet s`
is unbounded in `ℕ+`. -/
theorem omegaSet_unbounded_of_not_isNatural {s : Supernatural} (hs : ¬ s.IsNatural) (M : ℕ) :
    ∃ b ∈ omegaSet s, M < (b : ℕ) := by
  rw [isNatural_iff, not_and_or, not_forall] at hs
  rcases hs with hinf | ⟨p, hp⟩
  · have hinf' : (support s).Infinite := hinf
    obtain ⟨T, hTs, hTcard⟩ := hinf'.exists_subset_card_eq (M + 1)
    have hT_le : ∀ S : Finset Nat.Primes, (S : Set Nat.Primes) ⊆ support s →
        ofNat ⟨∏ r ∈ S, (r : ℕ), Finset.prod_pos fun r _ ↦ Nat.Prime.pos r.2⟩ ≤ s := by
      intro S hSs; induction S using Finset.induction_on with
      | empty =>
          intro q
          let b0 : ℕ+ := ⟨∏ r ∈ (∅ : Finset Nat.Primes), (r : ℕ),
            Finset.prod_pos fun r _ ↦ Nat.Prime.pos r.2⟩
          have h1 : b0 = (1 : ℕ+) :=
            Subtype.ext (Finset.prod_empty (f := fun r : Nat.Primes ↦ (r : ℕ)))
          change ofNat b0 q ≤ s q; rw [h1, ofNat_one, one_apply]; exact bot_le
      | @insert r S hrS ih =>
          have ih' := ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert r S)) hSs)
          let bS : ℕ+ := ⟨∏ q ∈ S, (q : ℕ), Finset.prod_pos fun q _ ↦ Nat.Prime.pos q.2⟩
          let rP : ℕ+ := ⟨(r : ℕ), Nat.Prime.pos r.2⟩
          have hprod_eq : (⟨∏ q ∈ insert r S, (q : ℕ),
              Finset.prod_pos fun q _ ↦ Nat.Prime.pos q.2⟩ : ℕ+) = rP * bS :=
            Subtype.ext (Finset.prod_insert hrS)
          rw [hprod_eq, ofNat_mul]; intro q; rw [Supernatural.mul_apply]
          by_cases hqr : q = r
          · subst hqr
            have hbS_ndvd : ¬ (q : ℕ) ∣ (bS : ℕ) := prime_not_dvd_prod hrS
            have hbS0 : ofNat bS q = 0 := by
              rw [ofNat_apply_eq_factorization bS q,
                Nat.factorization_eq_zero_of_not_dvd hbS_ndvd, Nat.cast_zero]
            have hr1 : ofNat rP q = 1 := by
              rw [ofNat_apply_eq_factorization rP q]
              change ((q : ℕ).factorization (q : ℕ) : ℕ∞) = 1
              rw [Nat.Prime.factorization_self q.2, Nat.cast_one]
            rw [hr1, hbS0, add_zero]
            exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
              (mem_support.mp (hSs (Finset.mem_coe.mpr (Finset.mem_insert_self q S)))))
          · have hndvd : ¬ (q : ℕ) ∣ (rP : ℕ) := fun hdvd ↦ hqr (Subtype.ext
              (((Nat.dvd_prime r.2).mp hdvd).resolve_left (Nat.Prime.ne_one q.2)))
            have hr0 : ofNat rP q = 0 := by
              rw [ofNat_apply_eq_factorization rP q, Nat.factorization_eq_zero_of_not_dvd hndvd,
                Nat.cast_zero]
            rw [hr0, zero_add]; exact ih' q
    let b : ℕ+ := ⟨∏ r ∈ T, (r : ℕ), Finset.prod_pos fun r _ ↦ Nat.Prime.pos r.2⟩
    have hb_gt : M < (b : ℕ) := lt_of_lt_of_le (lt_of_lt_of_le
      (Nat.lt_pow_self (by decide : 1 < 2) (n := M))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ M)))
      ((by simp [hTcard] : 2 ^ (M + 1) = ∏ _r ∈ T, (2 : ℕ)).trans_le
        (Finset.prod_le_prod fun r _ ↦ Nat.Prime.two_le r.2))
    exact ⟨b, hT_le T hTs, hb_gt⟩
  · have hp_top : s p = ⊤ := not_ne_iff.mp hp
    let b : ℕ+ := ⟨(p : ℕ) ^ (M + 1), pow_pos (Nat.Prime.pos p.2) _⟩
    have hb_mem : b ∈ omegaSet s := fun q ↦ by
      by_cases hqp : q = p
      · subst hqp; rw [hp_top]; exact le_top
      · rw [ofNat_primePower_eq_zero_of_ne hqp]; exact bot_le
    exact ⟨b, hb_mem, lt_of_lt_of_le (Nat.lt_pow_self (Nat.Prime.one_lt p.2) (n := M))
      (Nat.pow_le_pow_right (Nat.Prime.pos p.2) (Nat.le_succ M))⟩

end CornerAndSteinitzHelpers

section Theorem1

private theorem matrix_rank_pos_of_ne_zero {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : M ≠ 0) : 0 < M.rank := by
  rw [Nat.pos_iff_ne_zero]; intro hr0
  have hker : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
  apply hM; ext i j; change M i j = 0
  have hmem : M.mulVec (Pi.single j (1 : F)) ∈ LinearMap.range M.mulVecLin := ⟨_, rfl⟩
  rw [hker, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i

private theorem rank_single_one {F : Type*} [Field F] {n : ℕ} (i₀ : Fin n) :
    (Matrix.single i₀ i₀ (1 : F)).rank = 1 := by
  let M : Matrix (Fin n) (Fin n) F := Matrix.single i₀ i₀ 1
  have hmul : ∀ v : Fin n → F, M.mulVec v = v i₀ • Pi.single i₀ (1 : F) := fun v ↦ by
    ext k; simp only [M, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases hk : k = i₀
    · subst hk
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun _ _ hjk ↦ by simp [Ne.symm hjk])]
      simp [mul_comm]
    · rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [Ne.symm hk])]; simp [hk]
  have hrange : LinearMap.range M.mulVecLin = Submodule.span F {Pi.single i₀ (1 : F)} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; change M.mulVec v ∈ _; rw [hmul v]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single i₀ (1 : F), ?_⟩
      change M.mulVec (Pi.single i₀ (1 : F)) = Pi.single i₀ (1 : F); rw [hmul]; simp
  have hne : (Pi.single i₀ (1 : F) : Fin n → F) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 i₀; simp at h1
  rw [Matrix.rank, hrange, finrank_span_singleton hne]

private theorem pull_back_corner_idempotent {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e) (k r : ℕ+)
    (hC : Algebra.IsLocallyMatrix F he.Corner) (B : Subalgebra F he.Corner)
    (φ : B ≃ₐ[F] Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) F)
    {M : Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) F} (hM_idem : IsIdempotentElem M) (hM_ne : M ≠ 0)
    (hM_rank : M.rank = (r : ℕ)) :
    ∃ (p : A) (hp : IsIdempotentElem p), p ≠ 0 ∧
      ofNat k * Algebra.steinitzNumber F hp.Corner =
        ofNat r * Algebra.steinitzNumber F he.Corner := by
  let pC : he.Corner := (φ.symm M : he.Corner)
  have hpC_idem : IsIdempotentElem pC := by
    rw [IsIdempotentElem]
    exact congrArg Subtype.val (φ.toRingEquiv.injective (by
      change φ (φ.symm M * φ.symm M) = φ (φ.symm M)
      rw [map_mul, φ.apply_symm_apply, hM_idem.eq]))
  have hpC_ne : pC ≠ 0 := fun h0 ↦ hM_ne <| by
    simpa [φ.apply_symm_apply] using congrArg φ (Subtype.ext h0 : φ.symm M = 0)
  have hp_idem : IsIdempotentElem pC.1 := by
    rw [IsIdempotentElem]; exact congrArg Subtype.val hpC_idem.eq
  have hrank : (φ ⟨pC, (φ.symm M).2⟩).rank = (r : ℕ) := by
    change (φ (φ.symm M)).rank = (r : ℕ); rw [φ.apply_symm_apply, hM_rank]
  have hst := hC.steinitzNumber_corner k.pos r.pos B φ hpC_idem (φ.symm M).2 hrank
  rw [steinitzNumber_congr_of_algEquiv (corner_corner_algEquiv he hpC_idem hp_idem)] at hst
  exact ⟨pC.1, hp_idem, fun h0 ↦ hpC_ne (Subtype.ext h0),
    by simpa only [show (⟨(k : ℕ), k.pos⟩ : ℕ+) = k from Subtype.ext rfl,
      show (⟨(r : ℕ), r.pos⟩ : ℕ+) = r from Subtype.ext rfl] using hst⟩

private theorem pull_back_diagonal_prefix {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e) (k r : ℕ+)
    (hrk : (r : ℕ) ≤ (k : ℕ)) (hC : Algebra.IsLocallyMatrix F he.Corner)
    (B : Subalgebra F he.Corner) (φ : B ≃ₐ[F] Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) F) :
    ∃ (p : A) (hp : IsIdempotentElem p), p ≠ 0 ∧
      ofNat k * Algebra.steinitzNumber F hp.Corner =
        ofNat r * Algebra.steinitzNumber F he.Corner := by
  classical
  let D : Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) F :=
    Matrix.diagonal fun j : Fin (k : ℕ) ↦ if j.1 < (r : ℕ) then 1 else 0
  have hD_idem : IsIdempotentElem D := by
    rw [IsIdempotentElem]; dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> simp
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun h0 ⟨0, k.pos⟩) ⟨0, k.pos⟩; simp [D, r.pos] at h1
  have hD_rank : D.rank = (r : ℕ) := by
    rw [Matrix.rank_diagonal]
    have heq : (fun j : Fin (k : ℕ) ↦ (if j.1 < (r : ℕ) then (1 : F) else 0) ≠ 0) =
        (fun j : Fin (k : ℕ) ↦ j.1 < (r : ℕ)) := by
      ext j; simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    simp only [Fintype.card_subtype, heq]
    let e' : { j : Fin (k : ℕ) // j.1 < (r : ℕ) } ≃ Fin (r : ℕ) :=
      ⟨fun j ↦ ⟨j.1.1, j.2⟩, fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hrk⟩, i.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fin]
  exact pull_back_corner_idempotent he k r hC B φ hD_idem hD_ne hD_rank

private theorem corner_elem_rank_pos {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {e₃ x : A} (he₃ : IsIdempotentElem e₃)
    (hx_mem : x ∈ Subsemigroup.corner e₃) (hx0 : x ≠ 0) {k : ℕ} {B : Subalgebra F he₃.Corner}
    (φ : B ≃ₐ[F] Matrix (Fin k) (Fin k) F) (hxB : (⟨x, hx_mem⟩ : he₃.Corner) ∈ B) :
    0 < (φ ⟨⟨x, hx_mem⟩, hxB⟩).rank :=
  matrix_rank_pos_of_ne_zero fun hm0 ↦ hx0 <|
    congrArg (fun z : B ↦ (z.1 : he₃.Corner).1) (φ.injective (hm0.trans (map_zero φ).symm))

private theorem exists_enclosing_corner_ranks {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hA : Algebra.IsNonUnitalLocallyMatrix F A) {e₁ e₂ : A} (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) :
    ∃ (e₃ : A) (he₃ : IsIdempotentElem e₃) (kP r₁ r₂ : ℕ+)
      (B : Subalgebra F he₃.Corner) (_ : B ≃ₐ[F] Matrix (Fin (kP : ℕ)) (Fin (kP : ℕ)) F),
      Algebra.IsLocallyMatrix F he₃.Corner ∧ (r₂ : ℕ) ≤ (kP : ℕ) ∧
      ofNat kP * Algebra.steinitzNumber F he₁.Corner =
        ofNat r₁ * Algebra.steinitzNumber F he₃.Corner ∧
      ofNat kP * Algebra.steinitzNumber F he₂.Corner =
        ofNat r₂ * Algebra.steinitzNumber F he₃.Corner := by
  classical
  obtain ⟨e₃, he₃, he₃0, h₁₃, h₂₃⟩ := exists_idemLe_upper hA e₁ e₂
  have he₁_mem : e₁ ∈ Subsemigroup.corner e₃ := (idemLe_iff_mem_corner he₃).mp h₁₃
  have he₂_mem : e₂ ∈ Subsemigroup.corner e₃ := (idemLe_iff_mem_corner he₃).mp h₂₃
  let e₁' : he₃.Corner := ⟨e₁, he₁_mem⟩; let e₂' : he₃.Corner := ⟨e₂, he₂_mem⟩
  have he₁' : IsIdempotentElem e₁' := Subtype.ext he₁.eq
  have he₂' : IsIdempotentElem e₂' := Subtype.ext he₂.eq
  have hC₃ : Algebra.IsLocallyMatrix F he₃.Corner := hA.isLocallyMatrix_corner he₃ he₃0
  obtain ⟨k, hk, B, hSB, ⟨φ⟩⟩ := hC₃ {e₁', e₂'}
  have he₁'B : e₁' ∈ B := hSB (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have he₂'B : e₂' ∈ B := hSB (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _)))
  have hr₁_pos : 0 < (φ ⟨e₁', he₁'B⟩).rank := corner_elem_rank_pos he₃ he₁_mem he₁0 φ he₁'B
  have hr₂_pos : 0 < (φ ⟨e₂', he₂'B⟩).rank := corner_elem_rank_pos he₃ he₂_mem he₂0 φ he₂'B
  let kP : ℕ+ := ⟨k, hk⟩
  let r₁ : ℕ+ := ⟨(φ ⟨e₁', he₁'B⟩).rank, hr₁_pos⟩
  let r₂ : ℕ+ := ⟨(φ ⟨e₂', he₂'B⟩).rank, hr₂_pos⟩
  have hst₁ : ofNat kP * Algebra.steinitzNumber F he₁.Corner =
      ofNat r₁ * Algebra.steinitzNumber F he₃.Corner := by
    rw [← steinitzNumber_congr_of_algEquiv (corner_corner_algEquiv he₃ he₁' he₁)]
    exact hC₃.steinitzNumber_corner hk hr₁_pos B φ he₁' he₁'B rfl
  have hst₂ : ofNat kP * Algebra.steinitzNumber F he₂.Corner =
      ofNat r₂ * Algebra.steinitzNumber F he₃.Corner := by
    rw [← steinitzNumber_congr_of_algEquiv (corner_corner_algEquiv he₃ he₂' he₂)]
    exact hC₃.steinitzNumber_corner hk hr₂_pos B φ he₂' he₂'B rfl
  exact ⟨e₃, he₃, kP, r₁, r₂, B, φ, hC₃, Matrix.rank_le_width (φ ⟨e₂', he₂'B⟩), hst₁, hst₂⟩

/-- **Theorem 1**: For every (possibly non-unital) locally matrix
`F`-algebra `A`, its spectrum `spec F A` is a saturated subset of `TauCeti.Supernatural`. -/
theorem th1_Spec {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hA : Algebra.IsNonUnitalLocallyMatrix F A) :
    IsSaturated (spec F A) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he0, he⟩ := hA.exists_nonzero_isIdempotentElem
    exact ⟨Algebra.steinitzNumber F he.Corner, e, he, he0, rfl⟩
  · rintro s₁ ⟨e₁, he₁, he₁0, rfl⟩ s₂ ⟨e₂, he₂, he₂0, rfl⟩
    obtain ⟨e₃, he₃, kP, r₁, r₂, _, _, _, _, hst₁, hst₂⟩ :=
      exists_enclosing_corner_ranks hA he₁ he₂ he₁0 he₂0
    refine ⟨r₂, r₁, ofNat_mul_left_cancel kP ?_⟩
    calc
      ofNat kP * (ofNat r₁ * Algebra.steinitzNumber F he₂.Corner)
          = ofNat r₁ * (ofNat kP * Algebra.steinitzNumber F he₂.Corner) := mul_left_comm _ _ _
      _ = ofNat r₂ * (ofNat r₁ * Algebra.steinitzNumber F he₃.Corner) := by
            rw [hst₂, mul_left_comm]
      _ = ofNat kP * (ofNat r₂ * Algebra.steinitzNumber F he₁.Corner) := by
            rw [← hst₁, mul_left_comm]
  · rintro s₁ s₂ ⟨e, he, he0, rfl⟩ ⟨b, hb, hmul⟩
    have hC : Algebra.IsLocallyMatrix F he.Corner := hA.isLocallyMatrix_corner he he0
    obtain ⟨B, ⟨φ⟩⟩ := mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hC (mem_omegaSet_iff.mp hb)
    let i₀ : Fin (b : ℕ) := ⟨0, b.pos⟩
    let M₀ : Matrix (Fin (b : ℕ)) (Fin (b : ℕ)) F := Matrix.single i₀ i₀ 1
    have hM₀_idem : IsIdempotentElem M₀ := by rw [IsIdempotentElem]; simp [M₀]
    have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun (congrFun h0 i₀) i₀; simp [M₀] at h1
    obtain ⟨p, hp, hp0, hst_p⟩ :=
      pull_back_corner_idempotent he b 1 hC B φ hM₀_idem hM₀_ne (rank_single_one i₀)
    exact ⟨p, hp, hp0, ofNat_mul_left_cancel b (by rw [hst_p, ofNat_one, one_mul, hmul])⟩
  · rintro s ⟨e₁, he₁, he₁0, rfl⟩ n ⟨e₂, he₂, he₂0, hst₂⟩ i hin
    obtain ⟨e₃, he₃, kP, r₁, r₂, B, φ, hC₃, hr₂_le, hst₁', hst₂'⟩ :=
      exists_enclosing_corner_ranks hA he₁ he₂ he₁0 he₂0
    rw [hst₂] at hst₂'
    by_cases hfin : ∀ p, Algebra.steinitzNumber F he₃.Corner p ≠ ⊤
    · have hmul_r : n * r₁ = r₂ := by
        apply ofNat_mul_right_cancel hfin
        apply ofNat_mul_left_cancel kP
        calc
          ofNat kP * (ofNat (n * r₁) * Algebra.steinitzNumber F he₃.Corner)
              = ofNat kP * (ofNat n * (ofNat kP * Algebra.steinitzNumber F he₁.Corner)) := by
                rw [ofNat_mul, mul_assoc, hst₁']
          _ = ofNat kP * (ofNat r₂ * Algebra.steinitzNumber F he₃.Corner) := by
                rw [mul_left_comm (ofNat n), hst₂']
      have hir_le : (i * r₁ : ℕ+) ≤ (kP : ℕ) :=
        (Nat.mul_le_mul_right (r₁ : ℕ) hin).trans ((congrArg PNat.val hmul_r).trans_le hr₂_le)
      obtain ⟨p, hp, hp0, hst_p⟩ := pull_back_diagonal_prefix he₃ kP (i * r₁) hir_le hC₃ B φ
      exact ⟨p, hp, hp0, ofNat_mul_left_cancel kP <| by
        rw [hst_p, ofNat_mul, mul_assoc, ← hst₁', mul_left_comm]⟩
    · push Not at hfin; rcases hfin with ⟨p, hp_top⟩
      have hsp_top : Algebra.steinitzNumber F he₁.Corner p = ⊤ := by
        have hp_eq := congrArg (fun u : Supernatural ↦ u p) hst₁'
        rw [Supernatural.mul_apply, Supernatural.mul_apply, hp_top, add_top] at hp_eq
        exact (WithTop.add_eq_top.mp hp_eq).resolve_left
          (by rw [ofNat_apply]; exact ENat.natCast_ne_top _)
      let q : ℕ+ := ⟨(p : ℕ) ^ (i : ℕ), pow_pos (Nat.Prime.pos p.2) _⟩
      have hq_mem : q ∈ omegaSet (Algebra.steinitzNumber F he₁.Corner) := fun r ↦ by
        by_cases hrp : r = p
        · subst hrp; rw [hsp_top]; exact le_top
        · rw [ofNat_primePower_eq_zero_of_ne hrp]; exact bot_le
      have hq_absorb : ofNat q * (ofNat i * Algebra.steinitzNumber F he₁.Corner) =
          ofNat i * Algebra.steinitzNumber F he₁.Corner := by
        ext r; rw [Supernatural.mul_apply]
        by_cases hrp : r = p
        · subst hrp; rw [Supernatural.mul_apply, hsp_top, add_top, add_top]
        · rw [ofNat_primePower_eq_zero_of_ne hrp, zero_add]
      have hC₁ : Algebra.IsLocallyMatrix F he₁.Corner := hA.isLocallyMatrix_corner he₁ he₁0
      obtain ⟨B₁, ⟨φ₁⟩⟩ := mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hC₁ hq_mem
      obtain ⟨p_elem, hp_idem, hp_ne, hst_p⟩ := pull_back_diagonal_prefix he₁ q i
        (Nat.lt_pow_self (Nat.Prime.one_lt p.2) (n := (i : ℕ))).le hC₁ B₁ φ₁
      exact ⟨p_elem, hp_idem, hp_ne, ofNat_mul_left_cancel q (hst_p.trans hq_absorb.symm)⟩

end Theorem1

section Examples

/-- **Example 1**: Every finite interval `{1, 2, ..., n}` (`n : ℕ+`) is saturated. -/
theorem isSaturated_natIntervalSet (n : ℕ+) : IsSaturated (natIntervalSet n) := by
  refine ⟨⟨ofNat 1, 1, one_le, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨k₁, _, rfl⟩ _ ⟨k₂, _, rfl⟩
    exact ⟨k₂, k₁, by rw [← ofNat_mul, ← ofNat_mul, mul_comm]⟩
  · rintro s₁ _ ⟨k₂, hk₂, rfl⟩ ⟨b, hb, hmul⟩
    have hbk₂ : b ∣ k₂ := ofNat_le_ofNat_iff.mp (mem_omegaSet_iff.mp hb)
    let q : ℕ+ := ⟨(k₂ : ℕ) / (b : ℕ), Nat.div_pos (Nat.le_of_dvd k₂.pos
      (PNat.dvd_iff.mp hbk₂)) b.pos⟩
    exact ⟨q, (Nat.div_le_self (k₂ : ℕ) (b : ℕ)).trans hk₂,
      ((eq_divNat_iff hb).mpr hmul).trans (divNat_ofNat_eq hbk₂)⟩
  · rintro _ ⟨k, _, rfl⟩ m ⟨k₂, hk₂, hmk⟩ i him
    have hmk_eq : m * k = k₂ := ofNat_injective (by rwa [ofNat_mul])
    exact ⟨i * k, (Nat.mul_le_mul_right (k : ℕ) him).trans
      (le_trans (congrArg PNat.val hmk_eq).le hk₂), (ofNat_mul i k).symm⟩

/-- The set `ℕ` of all positive natural Steinitz numbers is saturated. -/
theorem isSaturated_natSet : IsSaturated natSet := by
  refine ⟨⟨ofNat 1, isNatural_ofNat 1⟩, ?_, ?_, ?_⟩
  · rintro s₁ hs₁ s₂ hs₂
    rcases isNatural_def.mp hs₁ with ⟨k₁, rfl⟩; rcases isNatural_def.mp hs₂ with ⟨k₂, rfl⟩
    exact ⟨k₂, k₁, by rw [← ofNat_mul, ← ofNat_mul, mul_comm]⟩
  · rintro s₁ s₂ hs₂ ⟨b, hb, hmul⟩
    rcases isNatural_def.mp hs₂ with ⟨k₂, rfl⟩
    have hbk₂ : b ∣ k₂ := ofNat_le_ofNat_iff.mp (mem_omegaSet_iff.mp hb)
    have hs₁ : s₁ = ofNat ⟨(k₂ : ℕ) / (b : ℕ), Nat.div_pos (Nat.le_of_dvd k₂.pos
        (PNat.dvd_iff.mp hbk₂)) b.pos⟩ :=
      ((eq_divNat_iff hb).mpr hmul).trans (divNat_ofNat_eq hbk₂)
    rw [mem_natSet_iff, hs₁]; exact isNatural_ofNat _
  · rintro s hs n _ i _
    rcases isNatural_def.mp hs with ⟨k, rfl⟩
    rw [mem_natSet_iff, ← ofNat_mul]; exact isNatural_ofNat _

/-- **Example 2** (and Lemma `\label{Lem_II.1.3_new} (1)`): For any Steinitz number `s`, the
rational-connectedness class `satInftySet s` (`S(∞, s)`) is saturated. -/
theorem isSaturated_satInftySet (s : Supernatural) : IsSaturated (satInftySet s) := by
  refine ⟨⟨s, mem_satInftySet_iff_rationallyConnected.mpr (rationallyConnected_refl s)⟩,
    ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂
    rw [mem_satInftySet_iff_rationallyConnected] at hs₁ hs₂
    exact rationallyConnected_trans (rationallyConnected_symm hs₁) hs₂
  · rintro s₁ s₂ hs₂ ⟨b, _, hmul⟩
    rw [mem_satInftySet_iff_rationallyConnected] at hs₂ ⊢
    exact rationallyConnected_trans hs₂ ⟨1, b, by rwa [ofNat_one, one_mul]⟩
  · rintro t ht n _ i _
    rw [mem_satInftySet_iff_rationallyConnected] at ht ⊢
    exact rationallyConnected_trans ht ⟨i, 1, by rw [ofNat_one, one_mul]⟩

/-- **Example 2**: Any element `s' ∈ satInftySet s` generates the same set `satInftySet s'`. -/
theorem satInftySet_eq_of_mem {s s' : Supernatural} (hs' : s' ∈ satInftySet s) :
    satInftySet s = satInftySet s' := by
  rw [mem_satInftySet_iff_rationallyConnected] at hs'
  ext t; simp only [mem_satInftySet_iff_rationallyConnected]
  exact ⟨fun h ↦ rationallyConnected_trans (rationallyConnected_symm hs') h,
    fun h ↦ rationallyConnected_trans hs' h⟩

/-- **Example 2**: If `s` is natural, then `satInftySet s = natSet`. -/
theorem satInftySet_of_isNatural {s : Supernatural} (hs : s.IsNatural) :
    satInftySet s = natSet := by
  rcases isNatural_def.mp hs with ⟨m, rfl⟩
  ext t; simp only [mem_satInftySet_iff_rationallyConnected, mem_natSet_iff]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have hb_le : b ∈ omegaSet (ofNat (a * m)) := fun p ↦ by
      rw [ofNat_mul, ← hab, Supernatural.mul_apply]; exact le_self_add
    have hbm : b ∣ a * m := ofNat_le_ofNat_iff.mp (mem_omegaSet_iff.mp hb_le)
    rw [(eq_divNat_iff hb_le).mpr (hab.trans (ofNat_mul a m).symm), divNat_ofNat_eq hbm]
    exact isNatural_ofNat _
  · rcases isNatural_def.mp ht with ⟨k, rfl⟩
    exact ⟨k, m, by rw [← ofNat_mul, ← ofNat_mul, mul_comm]⟩

private theorem sat_rationallyConnected {s t₁ t₂ : Supernatural}
    (h₁ : ∃ a b : ℕ+, b ∈ omegaSet s ∧ t₁ = ratMul a b s)
    (h₂ : ∃ a b : ℕ+, b ∈ omegaSet s ∧ t₂ = ratMul a b s) :
    RationallyConnected t₁ t₂ := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩; rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  exact rationallyConnected_trans (rationallyConnected_symm ⟨a₁, b₁, ofNat_mul_ratMul hb₁⟩)
    ⟨a₂, b₂, ofNat_mul_ratMul hb₂⟩

private theorem ratMul_finDivides_step {s : Supernatural} {a b c : ℕ+} (hb : b ∈ omegaSet s)
    (hc : c ∈ omegaSet (ratMul a b s)) :
    ∃ (a' b' : ℕ+), b' ∈ omegaSet s ∧ divNat (ratMul a b s) c = ratMul a' b' s ∧
      ∀ (r : ℝ), 0 ≤ r →
        (((a : ℕ) : ℝ) ≤ r * (b : ℕ) → ((a' : ℕ) : ℝ) ≤ r * (b' : ℕ)) ∧
        (((a : ℕ) : ℝ) < r * (b : ℕ) → ((a' : ℕ) : ℝ) < r * (b' : ℕ)) := by
  obtain ⟨hbc', hdiv⟩ := divNat_ratMul_eq hb hc
  let d : ℕ+ := PNat.gcd a c
  let a' : ℕ+ := ⟨(a : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd a.pos
    (PNat.dvd_iff.mp (PNat.gcd_dvd_left a c))) d.pos⟩
  let c' : ℕ+ := ⟨(c : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd c.pos
    (PNat.dvd_iff.mp (PNat.gcd_dvd_right a c))) d.pos⟩
  have ha_nat : (d : ℕ) * (a' : ℕ) = (a : ℕ) :=
    Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_left a c))
  have hc_nat : (d : ℕ) * (c' : ℕ) = (c : ℕ) :=
    Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_right a c))
  have ha_real : ((d : ℕ) : ℝ) * (a' : ℕ) = (a : ℕ) := by rw [← Nat.cast_mul, ha_nat]
  have hbc_real : ((d : ℕ) : ℝ) * ((b * c' : ℕ+) : ℕ) = ((b : ℕ) : ℝ) * (c : ℕ) := by
    have h1 : (((b * c' : ℕ+) : ℕ) : ℝ) = ((b : ℕ) : ℝ) * (c' : ℕ) := by
      exact_mod_cast PNat.mul_coe b c'
    rw [h1, ← mul_left_comm, ← Nat.cast_mul, hc_nat]
  have hd_pos : (0 : ℝ) < ((d : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
  refine ⟨a', b * c', hbc', hdiv, fun r hr ↦ ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩⟩
  · refine le_of_mul_le_mul_left ?_ hd_pos
    calc
      ((d : ℕ) : ℝ) * (a' : ℕ) = (a : ℕ) := ha_real
      _ ≤ r * (b : ℕ) * (c : ℕ) := hab.trans (le_mul_of_one_le_right
            (mul_nonneg hr (Nat.cast_nonneg _)) (Nat.one_le_cast.mpr c.pos))
      _ = ((d : ℕ) : ℝ) * (r * ((b * c' : ℕ+) : ℕ)) := by rw [mul_assoc, ← hbc_real]; ring
  · refine lt_of_mul_lt_mul_left ?_ hd_pos.le
    calc
      ((d : ℕ) : ℝ) * (a' : ℕ) = (a : ℕ) := ha_real
      _ < r * (b : ℕ) * (c : ℕ) := lt_of_lt_of_le hab (le_mul_of_one_le_right
            (mul_nonneg hr (Nat.cast_nonneg _)) (Nat.one_le_cast.mpr c.pos))
      _ = ((d : ℕ) : ℝ) * (r * ((b * c' : ℕ+) : ℕ)) := by rw [mul_assoc, ← hbc_real]; ring

private theorem mul_real_eq_of_ratMul_mul {s : Supernatural} (hfin : ∀ p, s p ≠ ⊤)
    {n a₁ b₁ a₂ b₂ : ℕ+} (hb₁ : b₁ ∈ omegaSet s) (hb₂ : b₂ ∈ omegaSet s)
    (hmul_eq : ofNat n * ratMul a₁ b₁ s = ratMul a₂ b₂ s) :
    ((n : ℕ) : ℝ) * (a₁ : ℕ) * (b₂ : ℕ) = ((a₂ : ℕ) : ℝ) * (b₁ : ℕ) := by
  have hnat_eq : n * a₁ * b₂ = a₂ * b₁ := by
    apply ofNat_mul_right_cancel hfin
    have h1 := congrArg (fun u ↦ ofNat (b₁ * b₂) * u) hmul_eq
    have hlhs : ofNat (b₁ * b₂) * (ofNat n * ratMul a₁ b₁ s) = ofNat (n * a₁ * b₂) * s := by
      calc
        ofNat (b₁ * b₂) * (ofNat n * ratMul a₁ b₁ s)
            = ofNat b₂ * (ofNat n * (ofNat b₁ * ratMul a₁ b₁ s)) := by
              rw [ofNat_mul]; simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = ofNat (n * a₁ * b₂) * s := by
              rw [ofNat_mul_ratMul hb₁, ofNat_mul, ofNat_mul]
              simp only [mul_assoc, mul_left_comm, mul_comm]
    have hrhs : ofNat (b₁ * b₂) * ratMul a₂ b₂ s = ofNat (a₂ * b₁) * s := by
      rw [ofNat_mul, mul_assoc, ofNat_mul_ratMul hb₂, ofNat_mul, ← mul_assoc,
        mul_comm (ofNat b₁)]
    rwa [hlhs, hrhs] at h1
  have h1 : (((n * a₁ * b₂ : ℕ+) : ℕ) : ℝ) = ((n : ℕ) : ℝ) * (a₁ : ℕ) * (b₂ : ℕ) := by
    push_cast [PNat.mul_coe]; ring
  have h2 : (((a₂ * b₁ : ℕ+) : ℕ) : ℝ) = ((a₂ : ℕ) : ℝ) * (b₁ : ℕ) := by
    exact_mod_cast PNat.mul_coe a₂ b₁
  have hreal : (((n * a₁ * b₂ : ℕ+) : ℕ) : ℝ) = (((a₂ * b₁ : ℕ+) : ℕ) : ℝ) := by
    exact_mod_cast congrArg PNat.val hnat_eq
  linarith

private theorem ratMul_cond3_lhs {i n a₁ b₂ : ℕ+} (hin : i ≤ n) :
    (((i * a₁ : ℕ+) : ℕ) : ℝ) * (b₂ : ℕ) ≤ ((n : ℕ) : ℝ) * (a₁ : ℕ) * (b₂ : ℕ) := by
  have hia : (((i * a₁ : ℕ+) : ℕ) : ℝ) = ((i : ℕ) : ℝ) * (a₁ : ℕ) := by
    exact_mod_cast PNat.mul_coe i a₁
  rw [hia]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem ratMul_absorb_exponent_top {r : ℝ} (hr : 0 < r) {s : Supernatural}
    {p : Nat.Primes} (hp_top : s p = ⊤) (i a₁ b₁ : ℕ+) (hb₁ : b₁ ∈ omegaSet s) :
    ∃ b' ∈ omegaSet s, (((i * a₁ : ℕ+) : ℕ) : ℝ) < r * ((b' : ℕ) : ℝ) ∧
      ofNat i * ratMul a₁ b₁ s = ratMul (i * a₁) b' s := by
  have hrb_pos : 0 < r * ((b₁ : ℕ) : ℝ) := mul_pos hr (Nat.cast_pos.mpr b₁.pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((((i * a₁ : ℕ+) : ℕ) : ℝ) / (r * ((b₁ : ℕ) : ℝ)))
  let pm : ℕ+ := ⟨(p : ℕ) ^ N, pow_pos (Nat.Prime.pos p.2) N⟩
  have hN_pow : (N : ℝ) ≤ ((pm : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_pow_self (Nat.Prime.one_lt p.2) (n := N)).le
  have hlt : (((i * a₁ : ℕ+) : ℕ) : ℝ) < r * ((b₁ * pm : ℕ+) : ℕ) := by
    have h1 := (div_lt_iff₀ hrb_pos).mp (lt_of_lt_of_le hN hN_pow)
    have hcast : (((b₁ * pm : ℕ+) : ℕ) : ℝ) = ((b₁ : ℕ) : ℝ) * ((pm : ℕ) : ℝ) := by
      exact_mod_cast PNat.mul_coe b₁ pm
    rw [hcast]; linarith
  have hbp_mem : b₁ * pm ∈ omegaSet s := by
    rw [mem_omegaSet_iff, ofNat_mul]; intro q; rw [Supernatural.mul_apply]
    by_cases hqp : q = p
    · subst hqp; rw [hp_top]; exact le_top
    · rw [ofNat_primePower_eq_zero_of_ne hqp, add_zero]; exact le_iff.mp hb₁ q
  have hpm_div : divNat s pm = s := by
    ext q; rw [divNat_apply]
    by_cases hqp : q = p
    · subst hqp; simp [hp_top]
    · rw [ofNat_primePower_eq_zero_of_ne hqp, tsub_zero]
  exact ⟨b₁ * pm, hbp_mem, hlt, by
    rw [ratMul_def, ratMul_def, ofNat_mul, mul_assoc, mul_comm b₁ pm, ← divNat_divNat, hpm_div]⟩

/-- **Example 3** (and Lemma `\label{Lem_II.1.7_new}` for `S(r, s)`): For any real `r ≥ 1` and
Steinitz number `s`, `satClosedSet r s` (`S(r, s)`) is saturated. -/
theorem isSaturated_satClosedSet {r : ℝ} (hr : 1 ≤ r) (s : Supernatural) :
    IsSaturated (satClosedSet r s) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine ⟨⟨s, 1, 1, one_mem_omegaSet s, by simpa using hr, (ratMul_one_one s).symm⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨a₁, b₁, hb₁, _, h₁⟩ _ ⟨a₂, b₂, hb₂, _, h₂⟩
    exact sat_rationallyConnected ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
  · rintro s₁ _ ⟨a, b, hb, hab, rfl⟩ ⟨c, hc, hmul⟩
    obtain ⟨a', b', hb', hdiv, hle⟩ := ratMul_finDivides_step hb hc
    exact ⟨a', b', hb', (hle r hr_pos.le).1 hab, ((eq_divNat_iff hc).mpr hmul).trans hdiv⟩
  · rintro _ ⟨a₁, b₁, hb₁, _, rfl⟩ n ⟨a₂, b₂, hb₂, ha₂_le, hmul_eq⟩ i hin
    by_cases hfin : ∀ p, s p ≠ ⊤
    · have hreal_eq := mul_real_eq_of_ratMul_mul hfin hb₁ hb₂ hmul_eq
      have h2 : ((a₂ : ℕ) : ℝ) * (b₁ : ℕ) ≤ (r * ((b₁ : ℕ) : ℝ)) * (b₂ : ℕ) := by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right ha₂_le (Nat.cast_nonneg _)
      exact ⟨i * a₁, b₁, hb₁, le_of_mul_le_mul_right
        ((ratMul_cond3_lhs hin).trans (hreal_eq ▸ h2)) (Nat.cast_pos.mpr b₂.pos),
        by rw [ratMul_def, ratMul_def, ofNat_mul, mul_assoc]⟩
    · push Not at hfin; rcases hfin with ⟨p, hp_top⟩
      obtain ⟨b', hb', hlt, hmul⟩ := ratMul_absorb_exponent_top hr_pos hp_top i a₁ b₁ hb₁
      exact ⟨i * a₁, b', hb', hlt.le, hmul⟩

/-- **Example 4** and **Lemma `\label{Lem_II.1.7_new}`** for `S⁺(r, s)`: For any positive real
`r > 0` and any infinite Steinitz number `s` (`¬ s.IsNatural`), `satOpenSet r s` (`S⁺(r, s)`)
is saturated. -/
theorem isSaturated_satOpenSet_of_pos {r : ℝ} (hr : 0 < r) {s : Supernatural}
    (hs : ¬ s.IsNatural) : IsSaturated (satOpenSet r s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr
    obtain ⟨b, hb_mem, hb_gt⟩ := omegaSet_unbounded_of_not_isNatural hs M
    have hb_ge : ((M + 1 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb_gt
    have hM' : 1 / ((M + 1 : ℕ) : ℝ) < r := by push_cast; exact hM
    have hb_lt : (1 : ℝ) < r * (b : ℕ) := by
      have hdiv : 1 / ((b : ℕ) : ℝ) < r :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hb_ge) hM'
      simpa [one_div] using (div_lt_iff₀ (Nat.cast_pos.mpr b.pos)).mp hdiv
    exact ⟨ratMul 1 b s, 1, b, hb_mem, by simpa using hb_lt, rfl⟩
  · rintro _ ⟨a₁, b₁, hb₁, _, h₁⟩ _ ⟨a₂, b₂, hb₂, _, h₂⟩
    exact sat_rationallyConnected ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
  · rintro s₁ _ ⟨a, b, hb, hab, rfl⟩ ⟨c, hc, hmul⟩
    obtain ⟨a', b', hb', hdiv, hle⟩ := ratMul_finDivides_step hb hc
    exact ⟨a', b', hb', (hle r hr.le).2 hab, ((eq_divNat_iff hc).mpr hmul).trans hdiv⟩
  · rintro _ ⟨a₁, b₁, hb₁, _, rfl⟩ n ⟨a₂, b₂, hb₂, ha₂_lt, hmul_eq⟩ i hin
    by_cases hfin : ∀ p, s p ≠ ⊤
    · have hreal_eq := mul_real_eq_of_ratMul_mul hfin hb₁ hb₂ hmul_eq
      have h2 : ((a₂ : ℕ) : ℝ) * (b₁ : ℕ) < (r * ((b₁ : ℕ) : ℝ)) * (b₂ : ℕ) := by
        rw [mul_right_comm r ((b₁ : ℕ) : ℝ) ((b₂ : ℕ) : ℝ)]
        exact mul_lt_mul_of_pos_right ha₂_lt (Nat.cast_pos.mpr b₁.pos)
      exact ⟨i * a₁, b₁, hb₁, lt_of_mul_lt_mul_right
        (lt_of_le_of_lt (ratMul_cond3_lhs hin) (hreal_eq ▸ h2)) (Nat.cast_pos.mpr b₂.pos).le,
        by rw [ratMul_def, ratMul_def, ofNat_mul, mul_assoc]⟩
    · push Not at hfin; rcases hfin with ⟨p, hp_top⟩
      obtain ⟨b', hb', hlt, hmul⟩ := ratMul_absorb_exponent_top hr hp_top i a₁ b₁ hb₁
      exact ⟨i * a₁, b', hb', hlt, hmul⟩

end Examples

section NonVacuity

/-- Standing non-vacuity witness for the unital locally matrix case: the dyadic CAR algebra
over `ℚ` is locally matrix and its spectrum is saturated. -/
theorem standing_nonvacuity_dyadic_spec :
    Algebra.IsLocallyMatrix ℚ (Algebra.dyadicLocallyMatrixAlgebra ℚ) ∧
      IsSaturated (spec ℚ (Algebra.dyadicLocallyMatrixAlgebra ℚ)) :=
  let h := Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra ℚ
  ⟨h, th1_Spec h.isNonUnitalLocallyMatrix⟩

/-- Standing non-vacuity witness for the strictly non-unital locally matrix case: the finitely
supported infinite matrix algebra over the dyadic CAR algebra over `ℚ` is non-unital locally
matrix and its spectrum is saturated. -/
theorem standing_nonvacuity_finSuppMatrix_spec :
    Algebra.IsNonUnitalLocallyMatrix ℚ
        (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra ℚ)) ∧
      IsSaturated (spec ℚ (Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra ℚ))) :=
  let h :=
    (Algebra.isLocallyMatrix_dyadicLocallyMatrixAlgebra ℚ).isNonUnitalLocallyMatrix_finSuppMatrix
      (Λ := ℕ)
  ⟨h, th1_Spec h⟩

end NonVacuity

end Papers.arxiv_2011_08264
