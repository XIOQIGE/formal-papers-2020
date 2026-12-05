module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Mahmoud Chems-Eddin, "The rank of
   the 2-class group of some fields with large degree", arXiv:2001.00865 (v1),
   https://arxiv.org/abs/2001.00865, DOI: https://doi.org/10.1142/S1005386722000141. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00865.Decomposition

import PaperLib.NumberTheory.HilbertSymbol.DyadicInert
import PaperLib.NumberTheory.TwoPowerCyclotomic.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Cyclotomic Tower Embeddings, Hilbert Symbol Transfer, and Lemmas 5 and 6 (`arXiv:2001.00865v1`)

Formalizes canonical cyclotomic tower embeddings `K_m → K_n`, norm formulas for `ζ_{2^n}`,
`1 - ζ_{2^n}^k`, and `ξ_{k,n}`, the residue criterion and inert-prime norm transfer for
Hilbert norm residue symbols `(·, p / v)`, and Lemmas 5 and 6 of Chems-Eddin
(`arXiv:2001.00865v1`).

- Main declarations: `twoPowCyclotomicHom`, `twoPowUnder`, `norm_twoPowZeta`, `norm_xiUnit`,
  `hilbertSym_twoPowZeta_eq_of_inert`, `hilbertSym_xiUnit_eq_of_inert`,
  `lemma5_hilbertSym_mod8`, `lemma6_hilbertSym_mod16_nine`.
- Source correspondence (`main.tex`): Lemma 5 (`main.tex:309-325`), Lemma 6 (`main.tex:329-335`).
- Formalization notes: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00865

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic Polynomial TauCeti
open scoped NumberField Papers.arxiv_2001_00865 Pointwise

/-! ### 1. Cyclotomic Tower Embeddings and Prime Restriction -/

theorem twoPowZeta_pow_sub_isPrimitiveRoot {m n : ℕ} (hmn : m ≤ n) :
    IsPrimitiveRoot (twoPowZeta n ^ 2 ^ (n - m)) (2 ^ m) := by
  have h := (twoPowZeta_spec n).pow_of_dvd (Nat.two_pow_pos (n - m)).ne'
    (pow_dvd_pow 2 (Nat.sub_le n m))
  rwa [Nat.pow_div (Nat.sub_le n m) (by decide), Nat.sub_sub_self hmn] at h

/-- Canonical `ℚ`-algebra embedding `K_m →ₐ[ℚ] K_n` (`m ≤ n`) sending `ζ_{2^m}` to
`ζ_{2^n}^{2^{n-m}}`. -/
def twoPowCyclotomicHom (m n : ℕ) (hmn : m ≤ n) : KField m →ₐ[ℚ] KField n :=
  ((twoPowZeta_spec m).embeddingsEquivPrimitiveRoots (KField n)
    (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos m))).symm
    ⟨twoPowZeta n ^ 2 ^ (n - m),
      (mem_primitiveRoots (Nat.two_pow_pos m)).mpr (twoPowZeta_pow_sub_isPrimitiveRoot hmn)⟩

lemma twoPowCyclotomicHom_def (m n : ℕ) (hmn : m ≤ n) :
    twoPowCyclotomicHom m n hmn =
      ((twoPowZeta_spec m).embeddingsEquivPrimitiveRoots (KField n)
        (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos m))).symm
        ⟨twoPowZeta n ^ 2 ^ (n - m),
          (mem_primitiveRoots (Nat.two_pow_pos m)).mpr
            (twoPowZeta_pow_sub_isPrimitiveRoot hmn)⟩ := by
  rw [twoPowCyclotomicHom]

@[simp] theorem twoPowCyclotomicHom_twoPowZeta (m n : ℕ) (hmn : m ≤ n) :
    twoPowCyclotomicHom m n hmn (twoPowZeta m) = twoPowZeta n ^ 2 ^ (n - m) := by
  have hirr := Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos m)
  have h1 := (twoPowZeta_spec m).embeddingsEquivPrimitiveRoots_apply_coe (KField n) hirr
    (twoPowCyclotomicHom m n hmn)
  rw [twoPowCyclotomicHom_def, Equiv.apply_symm_apply] at h1
  exact h1.symm

theorem twoPowCyclotomicHom_ext {m : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    {f g : KField m →ₐ[ℚ] A} (h : f (twoPowZeta m) = g (twoPowZeta m)) : f = g := by
  refine ((twoPowZeta_spec m).powerBasis ℚ).algHom_ext ?_
  simpa [IsPrimitiveRoot.powerBasis_gen] using h

@[simp] theorem twoPowCyclotomicHom_self (n : ℕ) :
    twoPowCyclotomicHom n n le_rfl = AlgHom.id ℚ (KField n) :=
  twoPowCyclotomicHom_ext (by simp)

theorem twoPowCyclotomicHom_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    twoPowCyclotomicHom k n (hkm.trans hmn) =
      (twoPowCyclotomicHom m n hmn).comp (twoPowCyclotomicHom k m hkm) := by
  refine twoPowCyclotomicHom_ext ?_
  simp only [AlgHom.comp_apply, twoPowCyclotomicHom_twoPowZeta, map_pow, ← pow_mul, ← pow_add]
  congr 2; omega

/-- Canonical integral ring embedding `𝓞 (K_m) →+* 𝓞 (K_n)` for `m ≤ n`. -/
def twoPowRingHom (m n : ℕ) (hmn : m ≤ n) : 𝓞 (KField m) →+* 𝓞 (KField n) :=
  (NumberField.RingOfIntegers.mapAlgHom (twoPowCyclotomicHom m n hmn)).toRingHom

lemma twoPowRingHom_def (m n : ℕ) (hmn : m ≤ n) :
    twoPowRingHom m n hmn =
      (NumberField.RingOfIntegers.mapAlgHom (twoPowCyclotomicHom m n hmn)).toRingHom := by
  rw [twoPowRingHom]

@[simp] theorem coe_twoPowRingHom (m n : ℕ) (hmn : m ≤ n) (x : 𝓞 (KField m)) :
    (twoPowRingHom m n hmn x : KField n) = twoPowCyclotomicHom m n hmn (x : KField m) := by
  rw [twoPowRingHom]; rfl

theorem twoPowRingHom_injective (m n : ℕ) (hmn : m ≤ n) :
    Function.Injective (twoPowRingHom m n hmn) := fun _ _ h ↦
  RingOfIntegers.ext <| (twoPowCyclotomicHom m n hmn).injective <| by
    simpa [coe_twoPowRingHom] using congrArg (fun z : 𝓞 (KField n) ↦ (z : KField n)) h

@[simp] theorem twoPowRingHom_twoPowZetaInt (m n : ℕ) (hmn : m ≤ n) :
    twoPowRingHom m n hmn (twoPowZetaInt m) = twoPowZetaInt n ^ 2 ^ (n - m) :=
  RingOfIntegers.ext (by simp)

@[simp] theorem twoPowRingHom_self (n : ℕ) :
    twoPowRingHom n n le_rfl = RingHom.id (𝓞 (KField n)) :=
  RingHom.ext fun _ ↦ RingOfIntegers.ext (by simp)

theorem twoPowRingHom_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    twoPowRingHom k n (hkm.trans hmn) = (twoPowRingHom m n hmn).comp (twoPowRingHom k m hkm) :=
  RingHom.ext fun x ↦ RingOfIntegers.ext (by
    simp only [RingHom.comp_apply, coe_twoPowRingHom, twoPowCyclotomicHom_comp hkm hmn,
      AlgHom.comp_apply])

/-- Restriction (prime lying under) of a finite place of `K_n` to `K_m` along
`twoPowRingHom m n hmn`. -/
def twoPowUnder (m n : ℕ) (hmn : m ≤ n) (v : HeightOneSpectrum (𝓞 (KField n))) :
    HeightOneSpectrum (𝓞 (KField m)) where
  asIdeal := v.asIdeal.comap (twoPowRingHom m n hmn)
  isPrime := Ideal.IsPrime.comap _
  ne_bot := fun hbot ↦ by
    have hnorm0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have hmem_m : ((v.asIdeal.absNorm : ℕ) : 𝓞 (KField m)) ∈
        v.asIdeal.comap (twoPowRingHom m n hmn) := by
      simpa [Ideal.mem_comap] using Ideal.absNorm_mem v.asIdeal
    rw [hbot, Ideal.mem_bot] at hmem_m
    exact hnorm0 (Nat.cast_eq_zero.mp hmem_m)

lemma twoPowUnder_def (m n : ℕ) (hmn : m ≤ n) (v : HeightOneSpectrum (𝓞 (KField n))) :
    (twoPowUnder m n hmn v).asIdeal = v.asIdeal.comap (twoPowRingHom m n hmn) := by
  rw [twoPowUnder]

@[simp] theorem twoPowUnder_asIdeal (m n : ℕ) (hmn : m ≤ n)
    (v : HeightOneSpectrum (𝓞 (KField n))) :
    (twoPowUnder m n hmn v).asIdeal = v.asIdeal.comap (twoPowRingHom m n hmn) := by
  rw [twoPowUnder]

@[simp] theorem twoPowUnder_self (n : ℕ) (v : HeightOneSpectrum (𝓞 (KField n))) :
    twoPowUnder n n le_rfl v = v := by
  ext1; simp [twoPowUnder_asIdeal]

theorem twoPowUnder_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (v : HeightOneSpectrum (𝓞 (KField n))) :
    twoPowUnder k n (hkm.trans hmn) v = twoPowUnder k m hkm (twoPowUnder m n hmn v) := by
  ext1; simp only [twoPowUnder_asIdeal]; rw [twoPowRingHom_comp hkm hmn, Ideal.comap_comap]

theorem twoPowUnder_liesOver_span {m n p : ℕ} (hmn : m ≤ n)
    (v : HeightOneSpectrum (𝓞 (KField n))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (twoPowUnder m n hmn v).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  refine ⟨?_⟩
  rw [v.asIdeal.over_def (Ideal.span {(p : ℤ)}), twoPowUnder_asIdeal]
  change v.asIdeal.comap (algebraMap ℤ (𝓞 (KField n))) =
    (v.asIdeal.comap (twoPowRingHom m n hmn)).comap (algebraMap ℤ (𝓞 (KField m)))
  rw [Ideal.comap_comap]
  exact congrArg (v.asIdeal.comap ·) (RingHom.ext_int _ _)

/-! ### 2. Cyclotomic Tower Degree, Galois Group, and Norm Identities -/

private lemma isScalarTower_rat_twoPow {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    IsScalarTower ℚ (KField m) (KField n) := by
  let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun q ↦ ((twoPowCyclotomicHom m n hmn).commutes q).symm

private lemma isScalarTower_int_twoPow {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    IsScalarTower ℤ (KField m) (KField n) := by
  let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z ↦ by rw [eq_intCast, eq_intCast, map_intCast]

private lemma algebraMap_ringOfIntegers_eq_twoPowRingHom {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    algebraMap (𝓞 (KField m)) (𝓞 (KField n)) = twoPowRingHom m n hmn := by
  let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
  exact RingHom.ext fun x ↦ RingOfIntegers.ext (by rw [coe_twoPowRingHom]; rfl)

theorem finrank_KField_tower {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    Module.finrank (KField m) (KField n) = 2 ^ (n - m) := by
  let _ := (twoPowCyclotomicHom m n hmn).toAlgebra
  have _ := isScalarTower_rat_twoPow hmn
  have hmul := Module.finrank_mul_finrank ℚ (KField m) (KField n)
  rw [finrank_twoPowCyclotomic m hm, finrank_twoPowCyclotomic n (hm.trans hmn)] at hmul
  have hpow : 2 ^ (m - 1) * 2 ^ (n - m) = 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (hmul.trans hpow.symm)

theorem isGalois_KField_tower {m n : ℕ} (hmn : m ≤ n) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    IsGalois (KField m) (KField n) := by
  let _ := (twoPowCyclotomicHom m n hmn).toAlgebra
  have _ := isScalarTower_rat_twoPow hmn
  have _ : IsGalois ℚ (KField n) := IsCyclotomicExtension.isGalois {2 ^ n} ℚ (KField n)
  exact IsGalois.tower_top_of_isGalois ℚ (KField m) (KField n)

private lemma norm_step_twoPow {m : ℕ} (hm : 1 ≤ m) (x : KField (m + 1)) :
    let _ : Algebra (KField m) (KField (m + 1)) :=
      (twoPowCyclotomicHom m (m + 1) (Nat.le_succ m)).toAlgebra
    ∃ σ : Gal(KField (m + 1) / KField m),
      σ (twoPowZeta (m + 1)) = -twoPowZeta (m + 1) ∧
        twoPowCyclotomicHom m (m + 1) (Nat.le_succ m) (Algebra.norm (KField m) x) = x * σ x := by
  classical
  let _ := (twoPowCyclotomicHom m (m + 1) (Nat.le_succ m)).toAlgebra
  have _ := isGalois_KField_tower (Nat.le_succ m)
  obtain ⟨t, ht⟩ : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hodd : Odd (1 + 2 ^ m) := ⟨t, by omega⟩
  have hcop : Nat.Coprime (1 + 2 ^ m) (2 ^ (m + 1)) :=
    Nat.Coprime.pow_right (m + 1) hodd.coprime_two_right
  let σ₀ := (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (m + 1)) (KField (m + 1))).symm
    (ZMod.unitOfCoprime (1 + 2 ^ m) hcop)
  have hlt : 1 + 2 ^ m < 2 ^ (m + 1) := by
    have h2 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    rw [pow_succ']; omega
  have hσ₀_zeta : σ₀ (twoPowZeta (m + 1)) = -twoPowZeta (m + 1) := by
    have _ : NeZero (2 ^ (m + 1)) := ⟨(Nat.two_pow_pos _).ne'⟩
    rw [gal_twoPowZeta_eq, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt, pow_add, pow_one,
      show twoPowZeta (m + 1) ^ 2 ^ m = -1 by simpa using twoPowZeta_pow_half (m + 1) (by omega)]
    ring
  have hfix : σ₀.toAlgHom.comp (twoPowCyclotomicHom m (m + 1) (Nat.le_succ m)) =
      twoPowCyclotomicHom m (m + 1) (Nat.le_succ m) := by
    refine twoPowCyclotomicHom_ext ?_
    simp only [AlgHom.comp_apply, twoPowCyclotomicHom_twoPowZeta, Nat.add_sub_cancel_left,
      pow_one, map_pow]
    change σ₀ (twoPowZeta (m + 1)) ^ 2 = twoPowZeta (m + 1) ^ 2
    rw [hσ₀_zeta, neg_sq]
  let σ : Gal(KField (m + 1) / KField m) :=
    { toEquiv := σ₀.toEquiv, map_mul' := σ₀.map_mul', map_add' := σ₀.map_add',
      commutes' := fun y ↦ AlgHom.congr_fun hfix y }
  have hσ1 : σ ≠ 1 := fun h1 ↦ by
    have heq := congrArg (fun f : Gal(KField (m + 1) / KField m) ↦ f (twoPowZeta (m + 1))) h1
    rw [show σ (twoPowZeta (m + 1)) = -twoPowZeta (m + 1) from hσ₀_zeta,
      AlgEquiv.one_apply] at heq
    have h2z : (2 : KField (m + 1)) * twoPowZeta (m + 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp h2z with h2 | hz
    · norm_num at h2
    · exact twoPowZeta_ne_zero (m + 1) hz
  have huniv : ({1, σ} : Finset Gal(KField (m + 1) / KField m)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hσ1.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      finrank_KField_tower hm (Nat.le_succ m), show m + 1 - m = 1 by omega, pow_one]
  refine ⟨σ, hσ₀_zeta, ?_⟩
  change algebraMap (KField m) (KField (m + 1)) (Algebra.norm (KField m) x) = x * σ x
  rw [Algebra.norm_eq_prod_automorphisms, ← huniv, Finset.prod_pair hσ1.symm, AlgEquiv.one_apply]

private lemma norm_tower_twoPow {m k n : ℕ} (hmk : m < k) (hkn : k < n) (x : KField n) :
    @Algebra.norm (KField m) (KField n) _ _
        (twoPowCyclotomicHom m n (hmk.le.trans hkn.le)).toAlgebra x =
      @Algebra.norm (KField m) (KField k) _ _ (twoPowCyclotomicHom m k hmk.le).toAlgebra
        (@Algebra.norm (KField k) (KField n) _ _
          (twoPowCyclotomicHom k n hkn.le).toAlgebra x) := by
  let _ := (twoPowCyclotomicHom m k hmk.le).toAlgebra
  let _ := (twoPowCyclotomicHom k n hkn.le).toAlgebra
  let _ := (twoPowCyclotomicHom m n (hmk.le.trans hkn.le)).toAlgebra
  have _ : IsScalarTower (KField m) (KField k) (KField n) :=
    IsScalarTower.of_algebraMap_eq fun y ↦ by
      change twoPowCyclotomicHom m n (hmk.le.trans hkn.le) y =
        (twoPowCyclotomicHom k n hkn.le).comp (twoPowCyclotomicHom m k hmk.le) y
      rw [twoPowCyclotomicHom_comp hmk.le hkn.le]
  exact (Algebra.norm_norm (R := KField m) (S := KField k) (a := x)).symm

private lemma norm_twoPowZeta_step {r s : ℕ} (hr : 1 ≤ r) (hrs : s = r + 1) :
    @Algebra.norm (KField r) (KField s) _ _
        (twoPowCyclotomicHom r s (by omega)).toAlgebra (twoPowZeta s) = -twoPowZeta r := by
  subst hrs
  let _ := (twoPowCyclotomicHom r (r + 1) (Nat.le_succ r)).toAlgebra
  obtain ⟨σ, hσ_zeta, hnorm⟩ := norm_step_twoPow hr (twoPowZeta (r + 1))
  apply (twoPowCyclotomicHom r (r + 1) (Nat.le_succ r)).injective
  change twoPowCyclotomicHom r (r + 1) (Nat.le_succ r)
      (Algebra.norm (KField r) (twoPowZeta (r + 1))) =
    twoPowCyclotomicHom r (r + 1) (Nat.le_succ r) (-twoPowZeta r)
  rw [hnorm, hσ_zeta, map_neg, twoPowCyclotomicHom_twoPowZeta,
    show r + 1 - r = 1 by omega, pow_one]
  ring

private lemma norm_twoPowZeta_add {m d : ℕ} (hm : 1 ≤ m) :
    let _ : Algebra (KField m) (KField (m + d + 1)) :=
      (twoPowCyclotomicHom m (m + d + 1) (by omega)).toAlgebra
    Algebra.norm (KField m) (twoPowZeta (m + d + 1)) = -twoPowZeta m := by
  dsimp only
  induction d with
  | zero => exact norm_twoPowZeta_step hm rfl
  | succ d ih =>
    rw [norm_tower_twoPow (by omega : m < m + d + 1) (by omega : m + d + 1 < m + (d + 1) + 1),
      norm_twoPowZeta_step (by omega) (by omega)]
    let _ := (twoPowCyclotomicHom m (m + d + 1) (by omega)).toAlgebra
    rw [show -twoPowZeta (m + d + 1) = algebraMap (KField m) (KField (m + d + 1)) (-1) *
        twoPowZeta (m + d + 1) by simp, map_mul, Algebra.norm_algebraMap,
      finrank_KField_tower hm (by omega), ih,
      (even_two.pow_of_ne_zero (by omega)).neg_one_pow, one_mul]

/-- For `1 ≤ m < n`, `N_{K_n / K_m}(ζ_{2^n}) = -ζ_{2^m}`. -/
theorem norm_twoPowZeta {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn.le).toAlgebra
    Algebra.norm (KField m) (twoPowZeta n) = -twoPowZeta m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  exact norm_twoPowZeta_add hm

private lemma norm_one_sub_twoPowZeta_pow_step {r s k : ℕ} (hr : 1 ≤ r) (hrs : s = r + 1)
    (hk : Odd k) :
    @Algebra.norm (KField r) (KField s) _ _
        (twoPowCyclotomicHom r s (by omega)).toAlgebra (1 - twoPowZeta s ^ k) =
      1 - twoPowZeta r ^ k := by
  subst hrs
  let _ := (twoPowCyclotomicHom r (r + 1) (Nat.le_succ r)).toAlgebra
  obtain ⟨σ, hσ_zeta, hnorm⟩ := norm_step_twoPow hr (1 - twoPowZeta (r + 1) ^ k)
  apply (twoPowCyclotomicHom r (r + 1) (Nat.le_succ r)).injective
  change twoPowCyclotomicHom r (r + 1) (Nat.le_succ r)
      (Algebra.norm (KField r) (1 - twoPowZeta (r + 1) ^ k)) =
    twoPowCyclotomicHom r (r + 1) (Nat.le_succ r) (1 - twoPowZeta r ^ k)
  rw [hnorm, map_sub, map_one, map_pow, hσ_zeta, hk.neg_pow]
  have hsub : (1 - twoPowZeta (r + 1) ^ k) * (1 - -(twoPowZeta (r + 1) ^ k)) =
      1 - (twoPowZeta (r + 1) ^ 2) ^ k := by
    rw [sub_neg_eq_add, ← pow_mul, mul_comm 2 k, pow_mul]; ring
  rw [hsub, map_sub, map_one, map_pow, twoPowCyclotomicHom_twoPowZeta,
    show r + 1 - r = 1 by omega, pow_one]

private lemma norm_one_sub_twoPowZeta_pow_add {m d k : ℕ} (hm : 1 ≤ m) (hk : Odd k) :
    let _ : Algebra (KField m) (KField (m + d + 1)) :=
      (twoPowCyclotomicHom m (m + d + 1) (by omega)).toAlgebra
    Algebra.norm (KField m) (1 - twoPowZeta (m + d + 1) ^ k) = 1 - twoPowZeta m ^ k := by
  dsimp only
  induction d with
  | zero => exact norm_one_sub_twoPowZeta_pow_step hm rfl hk
  | succ d ih =>
    rw [norm_tower_twoPow (by omega : m < m + d + 1) (by omega : m + d + 1 < m + (d + 1) + 1),
      norm_one_sub_twoPowZeta_pow_step (by omega) (by omega) hk]
    exact ih

private lemma norm_eq_self_of_le_rfl {n : ℕ} (x : KField n) :
    @Algebra.norm (KField n) (KField n) _ _
        (twoPowCyclotomicHom n n le_rfl).toAlgebra x = x := by
  have hinst : (twoPowCyclotomicHom n n le_rfl).toAlgebra = Algebra.id (KField n) :=
    Algebra.algebra_ext _ _ fun r ↦ by
      change twoPowCyclotomicHom n n le_rfl r = r
      rw [twoPowCyclotomicHom_self, AlgHom.id_apply]
  rw [hinst, Algebra.norm_self, MonoidHom.id_apply]

/-- For `1 ≤ m ≤ n` and `Odd k`, `N_{K_n / K_m}(1 - ζ_{2^n}^k) = 1 - ζ_{2^m}^k`. -/
theorem norm_one_sub_twoPowZeta_pow {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : Odd k) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    Algebra.norm (KField m) (1 - twoPowZeta n ^ k) = 1 - twoPowZeta m ^ k := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact norm_eq_self_of_le_rfl _
  · obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
    exact norm_one_sub_twoPowZeta_pow_add hm hk

private lemma one_sub_twoPowZeta_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 : KField m) - twoPowZeta m ≠ 0 :=
  sub_ne_zero.mpr ((twoPowZeta_spec m).ne_one (Nat.one_lt_pow (by omega) (by decide))).symm

/-- For `1 ≤ m < n` and `Odd k`, `N_{K_n / K_m}(ξ_{k,n}) = (-1)^{k/2} · ξ_{k,m}`. -/
theorem norm_xiUnit {m n k : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hk : Odd k) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn.le).toAlgebra
    Algebra.norm (KField m) ((xiUnit n k : 𝓞 (KField n)) : KField n) =
      (-1) ^ (k / 2) * ((xiUnit m k : 𝓞 (KField m)) : KField m) := by
  dsimp only
  let _ := (twoPowCyclotomicHom m n hmn.le).toAlgebra
  have hrel_n :=
    congrArg (Algebra.norm (KField m)) (xiUnit_mul_one_sub_zeta (n := n) (by omega) hk)
  rw [map_mul, show (1 - twoPowZeta n) = 1 - twoPowZeta n ^ 1 by simp,
    norm_one_sub_twoPowZeta_pow hm hmn.le (by decide : Odd 1), pow_one, map_mul,
    Algebra.norm_zpow, norm_twoPowZeta hm hmn, norm_one_sub_twoPowZeta_pow hm hmn.le hk] at hrel_n
  have hexp : (1 - (k : ℤ)) / 2 = -((k / 2 : ℕ) : ℤ) := by
    obtain ⟨t, rfl⟩ := hk; push_cast; omega
  have hneg_pow : (-twoPowZeta m) ^ ((1 - (k : ℤ)) / 2) =
      (-1 : KField m) ^ (k / 2) * twoPowZeta m ^ ((1 - (k : ℤ)) / 2) := by
    rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_eq_neg_one_mul, mul_pow,
      mul_inv, show ((-1 : KField m) ^ (k / 2))⁻¹ = (-1 : KField m) ^ (k / 2) by
        rw [neg_one_pow_eq_ite]; split_ifs <;> norm_num]
  rw [hneg_pow, mul_assoc, ← xiUnit_mul_one_sub_zeta (n := m) hm hk] at hrel_n
  exact mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero hm)
    (hrel_n.trans (mul_assoc _ _ _).symm)

/-! ### 3. Residue Criterion and Inert-Prime Transfer for Hilbert Symbols -/

theorem hilbertSym_neg_one_left {n : ℕ} (hn : 2 ≤ n) (v : HeightOneSpectrum (𝓞 (KField n)))
    (b : (KField n)ˣ) : hilbertSym v (-1 : (KField n)ˣ) b = 1 := by
  let i : (KField n)ˣ :=
    Units.mk0 (twoPowZeta n ^ 2 ^ (n - 2)) (pow_ne_zero _ (twoPowZeta_ne_zero n))
  have hi2 : i ^ 2 = -1 := by
    ext
    simp only [i, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← pow_mul, show 2 ^ (n - 2) * 2 = 2 ^ (n - 1) by rw [← pow_succ]; congr 1; omega,
      twoPowZeta_pow_half n (by omega)]
  rw [← hi2, hilbertSym_sq_left]

theorem hilbertSym_neg_one_right {n : ℕ} (hn : 2 ≤ n) (v : HeightOneSpectrum (𝓞 (KField n)))
    (a : (KField n)ˣ) : hilbertSym v a (-1 : (KField n)ˣ) = 1 := by
  rw [hilbertSym_comm, hilbertSym_neg_one_left hn]

theorem hilbertSym_neg_left {n : ℕ} (hn : 2 ≤ n) (v : HeightOneSpectrum (𝓞 (KField n)))
    (a b : (KField n)ˣ) : hilbertSym v (-a) b = hilbertSym v a b := by
  rw [neg_eq_neg_one_mul, hilbertSym_mul_left, hilbertSym_neg_one_left hn, one_mul]

private lemma charP_quotient_of_liesOver {K : Type*} [Field K] {p : ℕ}
    (P : Ideal (𝓞 K)) [P.LiesOver (Ideal.span {(p : ℤ)})] : CharP (𝓞 K ⧸ P) p := ⟨fun k ↦ by
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
  have hmem_iff : (k : 𝓞 K) ∈ P ↔ (k : ℤ) ∈ P.under ℤ := by
    simp only [Ideal.mem_comap, eq_intCast, Int.cast_natCast]
  rw [hmem_iff, ← P.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton]
  exact Int.natCast_dvd_natCast⟩

private lemma absNorm_quotient_eq_pow_inertiaDeg {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm P = p ^ P.inertiaDeg ℤ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hPbot : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hcard := Ideal.cardQuot_pow_inertiaDeg (R := ℤ) (S := 𝓞 K) (Ideal.span {(p : ℤ)}) P
  have hp_card : (Ideal.span {(p : ℤ)}).cardQuot = p := by
    rw [Submodule.cardQuot_apply]
    simpa [← P.over_def (Ideal.span {(p : ℤ)})] using
      Ideal.natCard_quotient_under_of_liesOver (n := p) P
  rw [Ideal.absNorm_of_ne_bot hPbot, ← hcard, hp_card]

private lemma not_mem_two_of_liesOver {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (P : Ideal (𝓞 K)) [P.LiesOver (Ideal.span {(p : ℤ)})] :
    (2 : 𝓞 K) ∉ P := fun h2 ↦ by
  have hZ : (2 : ℤ) ∈ P.under ℤ := by simpa [Ideal.mem_comap] using h2
  rw [← P.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hZ
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd.mp hZ))

private lemma quot_two_ne_zero_of_charP {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : p ≠ 2) : (2 : R) ≠ 0 := fun h ↦
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff R p 2).mp (by simpa using h)))

private lemma quot_one_ne_neg_one_of_charP {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : p ≠ 2) : (1 : R) ≠ -1 := fun h ↦
  quot_two_ne_zero_of_charP hp hp2 <| calc
    (2 : R) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← h]
    _ = 0 := add_neg_cancel 1

private lemma units_int_eq_of_cast_eq {R : Type*} [Ring R] (hne : (1 : R) ≠ -1)
    {u v : ℤˣ} (h : ((u : ℤ) : R) = ((v : ℤ) : R)) : u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rfl
  · exact absurd (by simpa using h) hne
  · exact absurd (by simpa using h.symm) hne
  · rfl

/-- Residue-field power formula for `hilbertSym` at an odd prime `p` (`p ≠ 2`) and any integral
element `α ∉ v.asIdeal`. -/
theorem hilbertSym_unit_coe_residue {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (v : HeightOneSpectrum (𝓞 (KField n))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {α : 𝓞 (KField n)} (hα : α ∉ v.asIdeal) (hα0 : (α : KField n) ≠ 0) :
    ((hilbertSym v (Units.mk0 (α : KField n) hα0)
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) : ℤˣ) :
        𝓞 (KField n) ⧸ v.asIdeal) =
      (Ideal.Quotient.mk v.asIdeal α) ^ ((Ideal.absNorm v.asIdeal - 1) / 2) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have hv2 : v.valuation (KField n) 2 = 1 := by
    rw [← map_ofNat (algebraMap (𝓞 (KField n)) (KField n)) 2, v.valuation_of_algebraMap,
      v.intValuation_eq_one_iff]
    exact not_mem_two_of_liesOver hp hp2 v.asIdeal
  have hvα : v.valuation (KField n) (α : KField n) = 1 := by
    rw [show (α : KField n) = algebraMap (𝓞 (KField n)) (KField n) α from rfl,
      v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hα
  have hp_ndvd : ¬ p ∣ 2 ^ n := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hram : v.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (KField n) v.asIdeal hp_ndvd
  have hpO0 : ((p : 𝓞 (KField n)) : KField n) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmult : multiplicity v.asIdeal (Ideal.span {(p : 𝓞 (KField n))}) = 1 := by
    have h1 := v.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p)
    rw [v.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.mpr hp.ne_zero), hram] at h1
    have h2 := WithZero.exp_injective h1; omega
  have hbridge :=
    TauCeti.hilbertSymbol_unitAtFinitePlace_eq_powerResidueSymbol_of_odd_multiplicity
      hv2 hα0 hvα hpO0 (hmult ▸ odd_one)
  have hint_eq : intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero) =
      Units.mk0 ((p : 𝓞 (KField n)) : KField n) hpO0 := by
    ext; simp [coe_intUnitKField]
  rw [hilbertSym_def, hint_eq]
  have hmk := congrArg (Ideal.Quotient.mk v.asIdeal) hbridge
  have hcop : (Ideal.absNorm v.asIdeal).Coprime 2 := by
    rw [absNorm_quotient_eq_pow_inertiaDeg hp v.asIdeal]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left _
  rw [Ideal.mk_powerResidueSymbol hcop] at hmk
  simpa using hmk

/-- **Inert-prime norm transfer for `hilbertSym`**: if `p ≠ 2` has the same number of primes
above it in `K_m` and `K_n` (`m ≤ n`), then `(α, p / v_n) = (N_{K_n/K_m}(α), p / v_m)`
for every `α : 𝓞 (K_n)` outside `v_n`. -/
theorem hilbertSym_eq_of_inert_primesOver_ncard_eq {m n p : ℕ} (hmn : m ≤ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField m))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard)
    {α : 𝓞 (KField n)} (hα : α ∉ v.asIdeal) (hα0 : (α : KField n) ≠ 0) :
    let _ : Algebra (KField m) (KField n) := (twoPowCyclotomicHom m n hmn).toAlgebra
    ∀ hN0 : Algebra.norm (KField m) (α : KField n) ≠ 0,
      hilbertSym v (Units.mk0 (α : KField n) hα0)
          (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
        hilbertSym (twoPowUnder m n hmn v)
          (Units.mk0 (Algebra.norm (KField m) (α : KField n)) hN0)
          (intUnitKField m (Int.natCast_ne_zero.mpr hp.ne_zero)) := by
  dsimp only
  let _ := (twoPowCyclotomicHom m n hmn).toAlgebra
  intro hN0
  have _ : Fact p.Prime := ⟨hp⟩
  have _ := isScalarTower_rat_twoPow hmn
  have _ := isScalarTower_int_twoPow hmn
  have _ := isGalois_KField_tower hmn
  let v_m := twoPowUnder m n hmn v
  have _ : v_m.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := twoPowUnder_liesOver_span hmn v
  have hv_over_m : v.asIdeal.LiesOver v_m.asIdeal := ⟨by
    change v_m.asIdeal = v.asIdeal.comap (algebraMap (𝓞 (KField m)) (𝓞 (KField n)))
    rw [algebraMap_ringOfIntegers_eq_twoPowRingHom hmn, twoPowUnder_asIdeal]⟩
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have _ : v_m.asIdeal.IsMaximal := v_m.isMaximal
  have hp_ndvd_n : ¬ p ∣ 2 ^ n := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hp_ndvd_m : ¬ p ∣ 2 ^ m := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have _ : IsGalois ℚ (KField n) := IsCyclotomicExtension.isGalois {2 ^ n} ℚ (KField n)
  have _ : IsGalois ℚ (KField m) := IsCyclotomicExtension.isGalois {2 ^ m} ℚ (KField m)
  have hram_n : v.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (KField n) v.asIdeal hp_ndvd_n
  have hram_m : v_m.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (KField m) v_m.asIdeal hp_ndvd_m
  have hram_rel : Algebra.IsUnramifiedAt (𝓞 (KField m)) v.asIdeal := by
    rw [← Ideal.ramificationIdx_eq_one_iff]
    have ht := Ideal.ramificationIdx_tower (R := ℤ) v_m.asIdeal v.asIdeal
    rw [hram_n, hram_m, one_mul] at ht; exact ht.symm
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) v.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp
    (by rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]; exact hram_n)
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) v_m.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp
    (by rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]; exact hram_m)
  have hmul_n := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt (p := p)
    v.asIdeal
  have hmul_m := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt (p := p)
    v_m.asIdeal
  have hfin_rel : v.asIdeal.inertiaDeg (𝓞 (KField m)) = Module.finrank (KField m) (KField n) := by
    have hmul_rank := Module.finrank_mul_finrank ℚ (KField m) (KField n)
    rw [← hmul_m, ← hmul_n, hncard, mul_assoc] at hmul_rank
    have hpos_nc : 0 < (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard := by
      have hne : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).Nonempty :=
        ⟨v.asIdeal, v.isPrime, inferInstance⟩
      exact Nat.pos_of_ne_zero fun h0 ↦ by
        rw [Set.ncard_eq_zero (Set.finite_coe_iff.mp inferInstance)] at h0
        exact hne.ne_empty h0
    have hmul_deg := Nat.eq_of_mul_eq_mul_left hpos_nc hmul_rank
    rw [Ideal.inertiaDeg_tower (R := ℤ) v_m.asIdeal v.asIdeal] at hmul_deg
    have hpos_m : 0 < v_m.asIdeal.inertiaDeg ℤ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hmul_m
      exact (Module.finrank_pos (R := ℚ) (M := KField m)).ne' hmul_m.symm
    exact (Nat.eq_of_mul_eq_mul_left hpos_m hmul_deg).symm
  let τ : Gal(KField n / KField m) :=
    arithFrobAt (𝓞 (KField m)) Gal(KField n / KField m) v.asIdeal
  have hτ : IsArithFrobAt (𝓞 (KField m)) τ v.asIdeal := IsArithFrobAt.arithFrobAt _ _ _
  have hordτ : orderOf τ = Module.finrank (KField m) (KField n) := by
    rw [Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt v.asIdeal hτ, hfin_rel]
  set d := Module.finrank (KField m) (KField n)
  have hbij : Function.Bijective (fun j : Fin d ↦ τ ^ (j : ℕ)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, ?_⟩
    · wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
      · exact (this j i hij.symm (by omega)).symm
      have hpow1 : τ ^ ((j : ℕ) - (i : ℕ)) = 1 := by
        calc τ ^ ((j : ℕ) - (i : ℕ)) = τ ^ (j : ℕ) * (τ ^ (i : ℕ))⁻¹ := by
              rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, Nat.cast_sub hle,
                sub_eq_add_neg, zpow_add, zpow_neg]
          _ = 1 := mul_inv_eq_one.mpr hij.symm
      have hdvd : orderOf τ ∣ (j : ℕ) - (i : ℕ) := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      rw [hordτ] at hdvd
      exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let e : Fin d ≃ Gal(KField n / KField m) := Equiv.ofBijective _ hbij
  obtain ⟨N_int, hN_int_eq⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 (KField m))).mp
    (Algebra.isIntegral_norm (KField m) α.isIntegral_coe)
  have hN_coe : (N_int : KField m) = Algebra.norm (KField m) (α : KField n) := hN_int_eq
  have hN_prod : twoPowRingHom m n hmn N_int = ∏ j : Fin d, (τ ^ (j : ℕ)) • α := by
    refine RingOfIntegers.ext ?_
    rw [coe_twoPowRingHom, hN_coe]
    change algebraMap (KField m) (KField n) (Algebra.norm (KField m) (α : KField n)) =
      ((∏ j : Fin d, (τ ^ (j : ℕ)) • α : 𝓞 (KField n)) : KField n)
    rw [Algebra.norm_eq_prod_automorphisms, ← e.prod_comp]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, e, Equiv.ofBijective_apply,
      algebraMap.smul']
    rfl
  let q := Ideal.absNorm v_m.asIdeal
  have hmk_norm : Ideal.Quotient.mk v.asIdeal (twoPowRingHom m n hmn N_int) =
      (Ideal.Quotient.mk v.asIdeal α) ^ (∑ j ∈ Finset.range d, q ^ j) := by
    rw [hN_prod, map_prod]
    have hterm (j : Fin d) : Ideal.Quotient.mk v.asIdeal ((τ ^ (j : ℕ)) • α) =
        (Ideal.Quotient.mk v.asIdeal α) ^ (q ^ (j : ℕ)) := by
      have hmk := hτ.mk_pow_smul (j : ℕ) α
      have hunder : v.asIdeal.under (𝓞 (KField m)) = v_m.asIdeal := Ideal.LiesOver.over
      rwa [hunder, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at hmk
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum, Finset.sum_fin_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  have hN_notMem : N_int ∉ v_m.asIdeal := fun hmem ↦ by
    have hmem_n : twoPowRingHom m n hmn N_int ∈ v.asIdeal := by
      simpa [v_m, Ideal.mem_comap] using hmem
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_norm] at hmem_n
    let _ := Ideal.Quotient.field v.asIdeal
    exact hα (Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hmem_n))
  have hN_coe_ne : (N_int : KField m) ≠ 0 := by rwa [hN_coe]
  let φ : 𝓞 (KField m) ⧸ v_m.asIdeal →+* 𝓞 (KField n) ⧸ v.asIdeal :=
    Ideal.quotientMap v.asIdeal (twoPowRingHom m n hmn) le_rfl
  have hφ := congrArg φ (hilbertSym_unit_coe_residue hp hp2 v_m hN_notMem hN_coe_ne)
  simp only [map_intCast, map_pow] at hφ
  rw [show φ (Ideal.Quotient.mk v_m.asIdeal N_int) =
    Ideal.Quotient.mk v.asIdeal (twoPowRingHom m n hmn N_int) from Ideal.quotientMap_mk,
    hmk_norm, ← pow_mul] at hφ
  have hq_odd : Odd q := by
    change Odd (Ideal.absNorm v_m.asIdeal)
    rw [absNorm_quotient_eq_pow_inertiaDeg hp v_m.asIdeal]
    exact (hp.odd_of_ne_two hp2).pow
  have hexp_eq : (∑ j ∈ Finset.range d, q ^ j) * ((q - 1) / 2) =
      (Ideal.absNorm v.asIdeal - 1) / 2 := by
    have hnorm_n : Ideal.absNorm v.asIdeal = q ^ d := by
      have hcard := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 (KField m)) (S := 𝓞 (KField n))
        v_m.asIdeal v.asIdeal
      rw [hfin_rel, ← Ideal.absNorm_apply, ← Ideal.absNorm_apply] at hcard
      exact hcard.symm
    have hgeom := geom_sum_mul_of_one_le (Nat.succ_le_of_lt hq_odd.pos) d
    have h2q : q - 1 = 2 * ((q - 1) / 2) := by obtain ⟨t, ht⟩ := hq_odd; omega
    rw [h2q, ← mul_assoc, mul_comm _ 2, mul_assoc] at hgeom
    rw [hnorm_n, ← hgeom, Nat.mul_div_cancel_left _ (by decide)]
  rw [hexp_eq, ← hilbertSym_unit_coe_residue hp hp2 v hα hα0] at hφ
  have _ : CharP (𝓞 (KField n) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  have hmk_eq : Units.mk0 (Algebra.norm (KField m) (α : KField n)) hN0 =
      Units.mk0 (N_int : KField m) hN_coe_ne := Units.ext hN_coe.symm
  rw [hmk_eq]
  exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) hφ.symm

/-- Same-norm transfer for `hilbertSym`: when `v_n` over `v_m` has the same `absNorm`,
`(φ(α), p / v_n) = (α, p / v_m)` for `α ∉ v_m.asIdeal`. -/
theorem hilbertSym_twoPowCyclotomicHom_eq_of_absNorm_eq {m n p : ℕ} (hmn : m ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnorm : Ideal.absNorm v.asIdeal = Ideal.absNorm (twoPowUnder m n hmn v).asIdeal)
    {α : 𝓞 (KField m)} (hα : α ∉ (twoPowUnder m n hmn v).asIdeal) (hα0 : (α : KField m) ≠ 0) :
    let v_m := twoPowUnder m n hmn v
    have hα_n0 : (twoPowCyclotomicHom m n hmn (α : KField m) : KField n) ≠ 0 :=
      (map_ne_zero_iff (twoPowCyclotomicHom m n hmn) (twoPowCyclotomicHom m n hmn).injective).mpr
        hα0
    hilbertSym v (Units.mk0 (twoPowCyclotomicHom m n hmn (α : KField m)) hα_n0)
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
      hilbertSym v_m (Units.mk0 (α : KField m) hα0)
        (intUnitKField m (Int.natCast_ne_zero.mpr hp.ne_zero)) := by
  intro v_m hα_n0
  have _ : v_m.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := twoPowUnder_liesOver_span hmn v
  let α_n : 𝓞 (KField n) := twoPowRingHom m n hmn α
  have hα_n : α_n ∉ v.asIdeal := by simpa [α_n, v_m, Ideal.mem_comap] using hα
  have hα_ncoe : (α_n : KField n) = twoPowCyclotomicHom m n hmn (α : KField m) := rfl
  let φ : 𝓞 (KField m) ⧸ v_m.asIdeal →+* 𝓞 (KField n) ⧸ v.asIdeal :=
    Ideal.quotientMap v.asIdeal (twoPowRingHom m n hmn) le_rfl
  have hφ := congrArg φ (hilbertSym_unit_coe_residue hp hp2 v_m hα hα0)
  simp only [map_intCast, map_pow] at hφ
  rw [show φ (Ideal.Quotient.mk v_m.asIdeal α) = Ideal.Quotient.mk v.asIdeal α_n from
    Ideal.quotientMap_mk, ← hnorm,
    ← hilbertSym_unit_coe_residue hp hp2 v hα_n (hα_ncoe ▸ hα_n0)] at hφ
  have _ : CharP (𝓞 (KField n) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  have hmk_eq : Units.mk0 (twoPowCyclotomicHom m n hmn (α : KField m)) hα_n0 =
      Units.mk0 (α_n : KField n) (hα_ncoe ▸ hα_n0) := Units.ext hα_ncoe.symm
  rw [hmk_eq]
  exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) hφ.symm

/-- Inert-prime transfer for `twoPowZetaUnit`: `(ζ_{2^n}, p / v_n) = (ζ_{2^m}, p / v_m)`. -/
theorem hilbertSym_twoPowZeta_eq_of_inert {m n p : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField m))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard) :
    hilbertSym v (unitToKField (twoPowZetaUnit n))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
      hilbertSym (twoPowUnder m n hmn v) (unitToKField (twoPowZetaUnit m))
        (intUnitKField m (Int.natCast_ne_zero.mpr hp.ne_zero)) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [twoPowUnder_self]
  · let _ := (twoPowCyclotomicHom m n hmn).toAlgebra
    have hz_nmem : twoPowZetaInt n ∉ v.asIdeal := fun h ↦
      v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h (twoPowZetaUnit n).isUnit)
    have hN0 : Algebra.norm (KField m) ((twoPowZetaInt n : 𝓞 (KField n)) : KField n) ≠ 0 := by
      rw [coe_twoPowZetaInt, norm_twoPowZeta (by omega) hlt]
      exact neg_ne_zero.mpr (twoPowZeta_ne_zero m)
    have htrans := hilbertSym_eq_of_inert_primesOver_ncard_eq hmn hp hp2 v hncard
      hz_nmem (twoPowZeta_ne_zero n) hN0
    have hu_n : unitToKField (twoPowZetaUnit n) =
        Units.mk0 ((twoPowZetaInt n : 𝓞 (KField n)) : KField n) (twoPowZeta_ne_zero n) := by
      ext; simp
    have hu_m : Units.mk0 (Algebra.norm (KField m) ((twoPowZetaInt n : 𝓞 (KField n)) : KField n))
          hN0 = -(unitToKField (twoPowZetaUnit m)) := by
      ext; simp [norm_twoPowZeta (by omega) hlt]
    rw [hu_n, htrans, hu_m, hilbertSym_neg_left hm]

/-- Inert-prime transfer for `xiUnit`: `(ξ_{k,n}, p / v_n) = (ξ_{k,m}, p / v_m)` (`Odd k`). -/
theorem hilbertSym_xiUnit_eq_of_inert {m n p k : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : Odd k) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField m))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard) :
    hilbertSym v (unitToKField (xiUnit n k))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
      hilbertSym (twoPowUnder m n hmn v) (unitToKField (xiUnit m k))
        (intUnitKField m (Int.natCast_ne_zero.mpr hp.ne_zero)) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [twoPowUnder_self]
  · let _ := (twoPowCyclotomicHom m n hmn).toAlgebra
    have hxi_nmem : (xiUnit n k : 𝓞 (KField n)) ∉ v.asIdeal := fun h ↦
      v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h (xiUnit n k).isUnit)
    have hxi_ne : ((xiUnit n k : 𝓞 (KField n)) : KField n) ≠ 0 := by simp
    have hm_ne : ((xiUnit m k : 𝓞 (KField m)) : KField m) ≠ 0 := by simp
    have hN_eq := norm_xiUnit (k := k) (by omega) hlt hk
    have hN0 : Algebra.norm (KField m) ((xiUnit n k : 𝓞 (KField n)) : KField n) ≠ 0 := by
      rw [hN_eq]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hm_ne
    have htrans := hilbertSym_eq_of_inert_primesOver_ncard_eq hmn hp hp2 v hncard
      hxi_nmem hxi_ne hN0
    have hu_n : unitToKField (xiUnit n k) =
        Units.mk0 ((xiUnit n k : 𝓞 (KField n)) : KField n) hxi_ne := by ext; simp
    have hu_m : Units.mk0 (Algebra.norm (KField m) ((xiUnit n k : 𝓞 (KField n)) : KField n)) hN0 =
        (-1) ^ (k / 2) * unitToKField (xiUnit m k) := by ext; simp [hN_eq]
    rw [hu_n, htrans, hu_m, hilbertSym_mul_left]
    have hsign : hilbertSym (twoPowUnder m n hmn v) ((-1 : (KField m)ˣ) ^ (k / 2))
        (intUnitKField m (Int.natCast_ne_zero.mpr hp.ne_zero)) = 1 := by
      rcases Nat.even_or_odd (k / 2) with hev | hodd
      · rw [hev.neg_one_pow, hilbertSym_one_left]
      · rw [hodd.neg_one_pow, hilbertSym_neg_one_left hm]
    rw [hsign, one_mul]

/-- Exact periodicity of `ξ_{k,m}` modulo `2 ^ m`: `ξ_{k,m} = (-1)^{k / 2^m} * ξ_{k % 2^m, m}`. -/
theorem xiUnit_eq_neg_one_pow_mul_mod {m k : ℕ} (hm : 1 ≤ m) (hk : Odd k) :
    xiUnit m k = (-1) ^ (k / 2 ^ m) * xiUnit m (k % 2 ^ m) := by
  have hk_mod_odd : Odd (k % 2 ^ m) := Nat.odd_iff.mpr <| by
    rw [Nat.mod_mod_of_dvd k (dvd_pow_self 2 (by omega))]
    exact Nat.odd_iff.mp hk
  have hk_lt : k % 2 ^ m < 2 ^ m := Nat.mod_lt k (Nat.two_pow_pos m)
  have hu : ZMod.unitOfCoprime k (Nat.Coprime.pow_right m hk.coprime_two_right) =
      ZMod.unitOfCoprime (k % 2 ^ m)
        (Nat.Coprime.pow_right m hk_mod_odd.coprime_two_right) := by
    ext; simp
  conv_lhs => rw [xiUnit_def]
  rw [xiUnit_of_lt hm hk_mod_odd hk_lt]
  simp only [hm, hk, and_self, ↓reduceDIte, hu]

/-- Modulo-`2 ^ m` reduction of `(ξ_{k,m}, b / v)` for `2 ≤ m` and `Odd k`. -/
theorem hilbertSym_xiUnit_mod_twoPow {m k : ℕ} (hm : 2 ≤ m) (hk : Odd k)
    (v : HeightOneSpectrum (𝓞 (KField m))) (b : (KField m)ˣ) :
    hilbertSym v (unitToKField (xiUnit m k)) b =
      hilbertSym v (unitToKField (xiUnit m (k % 2 ^ m))) b := by
  have hneg1 : unitToKField (-1 : (𝓞 (KField m))ˣ) = -1 := by ext; simp
  rw [xiUnit_eq_neg_one_pow_mul_mod (by omega) hk, map_mul, map_pow, hneg1, hilbertSym_mul_left]
  have hsign : hilbertSym v ((-1 : (KField m)ˣ) ^ (k / 2 ^ m)) b = 1 := by
    rcases Nat.even_or_odd (k / 2 ^ m) with hev | hodd
    · rw [hev.neg_one_pow, hilbertSym_one_left]
    · rw [hodd.neg_one_pow, hilbertSym_neg_one_left hm]
  rw [hsign, one_mul]

theorem xiUnit_three_one_eq_one : xiUnit 3 1 = 1 := by
  rw [xiUnit_of_lt (by decide) (by decide) (by decide)]
  have hu : ZMod.unitOfCoprime 1 (Nat.Coprime.pow_right 3 (by decide : Nat.Coprime 1 2)) = 1 := by
    ext; decide
  rw [hu, realCyclotomicUnitTwoPow_one, map_one]

theorem xiUnit_three_seven_eq_one : xiUnit 3 7 = 1 := by
  rw [xiUnit_of_lt (by decide) (by decide) (by decide)]
  have hu : ZMod.unitOfCoprime 7 (Nat.Coprime.pow_right 3 (by decide : Nat.Coprime 7 2)) =
      -1 := by
    ext; decide
  rw [hu, realCyclotomicUnitTwoPow_neg, realCyclotomicUnitTwoPow_one, map_one]

theorem xiUnit_three_five_eq_xiUnit_three_three : xiUnit 3 5 = xiUnit 3 3 := by
  rw [xiUnit_of_lt (by decide) (by decide) (by decide),
    xiUnit_of_lt (by decide) (by decide) (by decide)]
  have hu : ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right 3 (by decide : Nat.Coprime 5 2)) =
      -(ZMod.unitOfCoprime 3 (Nat.Coprime.pow_right 3 (by decide : Nat.Coprime 3 2))) := by
    ext; decide
  rw [hu, realCyclotomicUnitTwoPow_neg]

theorem coe_xiUnit_three_three :
    ((xiUnit 3 3 : 𝓞 (KField 3)) : KField 3) = 1 + twoPowZeta 3 + (twoPowZeta 3)⁻¹ := by
  refine mul_right_cancel₀ (one_sub_twoPowZeta_ne_zero (by decide)) ?_
  rw [xiUnit_mul_one_sub_zeta (by decide) (by decide)]
  have hz : twoPowZeta 3 ≠ 0 := twoPowZeta_ne_zero 3
  rw [show (1 - ((3 : ℕ) : ℤ)) / 2 = (-1 : ℤ) by decide, zpow_neg_one]
  field_simp [hz]; ring

/-! ### 4. Lemma 5: Hilbert Symbols for `p ≡ 3, 5 (mod 8)` -/

private lemma absNorm_KField_eq_pow_orderOf {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (v : HeightOneSpectrum (𝓞 (KField n))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm v.asIdeal = p ^ orderOf (p : ZMod (2 ^ n)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have hp_ndvd : ¬ p ∣ 2 ^ n := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  rw [absNorm_quotient_eq_pow_inertiaDeg hp v.asIdeal,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (KField n) v.asIdeal hp_ndvd]

private lemma quotient_three_zeta_props (v : HeightOneSpectrum (𝓞 (KField 3))) :
    let _ := Ideal.Quotient.field v.asIdeal
    let z : 𝓞 (KField 3) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 3)
    z ^ 4 = -1 ∧ z ^ 8 = 1 ∧ z ≠ 0 ∧ (z + z⁻¹) ^ 2 = 2 ∧
      Ideal.Quotient.mk v.asIdeal (xiUnit 3 3 : 𝓞 (KField 3)) = 1 + (z + z⁻¹) := by
  let _ := Ideal.Quotient.field v.asIdeal
  let z : 𝓞 (KField 3) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 3)
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have hz4 : z ^ 4 = -1 := by
    have h4 : twoPowZetaInt 3 ^ 4 = -1 := twoPowZetaInt_pow_half 3 (by decide)
    simpa [z, map_pow, map_neg, map_one] using congrArg (Ideal.Quotient.mk v.asIdeal) h4
  have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hz4, neg_one_sq]
  have hz_ne : z ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hz8, h0, zero_pow (by decide)] : (1 : 𝓞 (KField 3) ⧸ v.asIdeal) = 0)
  have hz7 : z ^ 7 = z⁻¹ :=
    mul_left_cancel₀ hz_ne (by rw [← pow_succ', hz8, mul_inv_cancel₀ hz_ne])
  have hs2 : (z + z⁻¹) ^ 2 = 2 := by
    have hinv2 : z⁻¹ ^ 2 = -z ^ 2 := calc
      z⁻¹ ^ 2 = z⁻¹ ^ 2 * (z ^ 2 * z ^ 2) * (-1) := by
        rw [← pow_add, hz4]; ring
      _ = -((z * z⁻¹) ^ 2 * z ^ 2) := by ring
      _ = -z ^ 2 := by rw [mul_inv_cancel₀ hz_ne, one_pow, one_mul]
    calc (z + z⁻¹) ^ 2 = z ^ 2 + z⁻¹ ^ 2 + 2 * (z * z⁻¹) := by ring
      _ = 2 := by rw [hinv2, add_neg_cancel, zero_add, mul_inv_cancel₀ hz_ne, mul_one]
  have hxi_int : (xiUnit 3 3 : 𝓞 (KField 3)) = 1 + twoPowZetaInt 3 + twoPowZetaInt 3 ^ 7 := by
    refine RingOfIntegers.ext ?_
    rw [coe_xiUnit_three_three]
    push_cast
    simp [twoPowZeta_inv_eq_pow_pred 3]
  have hmk : Ideal.Quotient.mk v.asIdeal (xiUnit 3 3 : 𝓞 (KField 3)) = 1 + (z + z⁻¹) := by
    rw [hxi_int, map_add, map_add, map_one, map_pow]
    change 1 + z + z ^ 7 = 1 + (z + z⁻¹)
    rw [hz7, add_assoc]
  exact ⟨hz4, hz8, hz_ne, hs2, hmk⟩

private lemma hilbertSym_twoPowZeta_three_of_exp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (v : HeightOneSpectrum (𝓞 (KField 3))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hexp : ∃ m : ℕ, Odd m ∧ (Ideal.absNorm v.asIdeal - 1) / 2 = 4 * m) :
    hilbertSym v (unitToKField (twoPowZetaUnit 3))
        (intUnitKField 3 (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 := by
  have _ : CharP (𝓞 (KField 3) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  have hz_nmem : twoPowZetaInt 3 ∉ v.asIdeal := fun h ↦
    v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h (twoPowZetaUnit 3).isUnit)
  have hz0 : ((twoPowZetaInt 3 : 𝓞 (KField 3)) : KField 3) ≠ 0 := by
    rw [coe_twoPowZetaInt]; exact twoPowZeta_ne_zero 3
  have hres := hilbertSym_unit_coe_residue hp hp2 v hz_nmem hz0
  obtain ⟨hz4, -, -, -, -⟩ := quotient_three_zeta_props v
  obtain ⟨m, hm_odd, hm_eq⟩ := hexp
  rw [hm_eq, pow_mul, hz4, hm_odd.neg_one_pow] at hres
  have hu : unitToKField (twoPowZetaUnit 3) =
      Units.mk0 ((twoPowZetaInt 3 : 𝓞 (KField 3)) : KField 3) hz0 := by
    ext; simp only [coe_unitToKField, val_twoPowZetaUnit, Units.val_mk0]
  rw [hu]
  exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) (hres.trans (by simp))

private lemma hilbertSym_xiUnit_inert_three_cases {n p k : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : Odd k) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 3))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard)
    {ε : ℤˣ}
    (h33 : hilbertSym (twoPowUnder 3 n hn v) (unitToKField (xiUnit 3 3))
      (intUnitKField 3 (Int.natCast_ne_zero.mpr hp.ne_zero)) = ε) :
    hilbertSym v (unitToKField (xiUnit n k))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
      if k % 8 = 3 ∨ k % 8 = 5 then ε else 1 := by
  rw [hilbertSym_xiUnit_eq_of_inert (by decide) hn hp hp2 hk v hncard,
    hilbertSym_xiUnit_mod_twoPow (by decide) hk]
  have hmod : k % 2 ^ 3 = 1 ∨ k % 2 ^ 3 = 3 ∨ k % 2 ^ 3 = 5 ∨ k % 2 ^ 3 = 7 := by
    have := Nat.odd_iff.mp hk; omega
  rcases hmod with h | h | h | h
  · rw [h, xiUnit_three_one_eq_one, map_one, hilbertSym_one_left]
    split_ifs <;> first | rfl | omega
  · rw [h, h33]; split_ifs <;> first | rfl | omega
  · rw [h, xiUnit_three_five_eq_xiUnit_three_three, h33]; split_ifs <;> first | rfl | omega
  · rw [h, xiUnit_three_seven_eq_one, map_one, hilbertSym_one_left]
    split_ifs <;> first | rfl | omega

private lemma hilbertSym_xiUnit_three_three_mod8 {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) (v : HeightOneSpectrum (𝓞 (KField 3)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (xiUnit 3 3))
        (intUnitKField 3 (Int.natCast_ne_zero.mpr hp.ne_zero)) =
      if p % 8 = 3 then -1 else 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (𝓞 (KField 3) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  have hp2 : p ≠ 2 := by omega
  have hnorm : Ideal.absNorm v.asIdeal = p ^ 2 := by
    rw [absNorm_KField_eq_pow_orderOf hp hp2 v,
      orderOf_zmod_twoPow_eq_of_mod8_three_five le_rfl hp8]; norm_num
  have hxi_nmem : (xiUnit 3 3 : 𝓞 (KField 3)) ∉ v.asIdeal := fun h ↦
    v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h (xiUnit 3 3).isUnit)
  have hxi_ne : ((xiUnit 3 3 : 𝓞 (KField 3)) : KField 3) ≠ 0 := by simp
  have hres := hilbertSym_unit_coe_residue hp hp2 v hxi_nmem hxi_ne
  rw [hnorm] at hres
  let z : 𝓞 (KField 3) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 3)
  obtain ⟨hz4, hz8, hz_ne, hs2, hu_mk⟩ := quotient_three_zeta_props v
  let s : 𝓞 (KField 3) ⧸ v.asIdeal := z + z⁻¹
  have hz_pow_8q (q r : ℕ) : z ^ (8 * q + r) = z ^ r := by
    rw [pow_add, pow_mul, hz8, one_pow, one_mul]
  have hs_pow : s ^ p = -s := by
    dsimp [s]; rw [add_pow_char z z⁻¹ p]
    rcases hp8 with h3 | h5
    · have hzp : z ^ p = -z⁻¹ := by
        rw [show p = 8 * (p / 8) + 3 by omega, hz_pow_8q]
        calc z ^ 3 = (z ^ 3 * z) * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
          _ = z ^ 4 * z⁻¹ := by ring
          _ = -z⁻¹ := by rw [hz4, neg_one_mul]
      rw [hzp, inv_pow, hzp, inv_neg, inv_inv]; ring
    · have hzp : z ^ p = -z := by
        rw [show p = 8 * (p / 8) + 5 by omega, hz_pow_8q,
          show (5 : ℕ) = 4 + 1 by decide, pow_add, hz4, pow_one]; ring
      rw [hzp, inv_pow, hzp, inv_neg]; ring
  have hu_mul : (1 + s) * (1 + s) ^ p = -1 := by
    rw [add_pow_char 1 s p, one_pow, hs_pow, ← sub_eq_add_neg]
    calc (1 + s) * (1 - s) = 1 - s ^ 2 := by ring
      _ = -1 := by rw [hs2]; norm_num
  have hexp : (p ^ 2 - 1) / 2 = (p + 1) * ((p - 1) / 2) := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    have hmul : (2 * t + 1) ^ 2 - 1 = 2 * ((2 * t + 2) * t) := by
      rw [show (2 * t + 1) ^ 2 = 2 * ((2 * t + 2) * t) + 1 by ring, Nat.add_sub_cancel]
    rw [ht, hmul, Nat.mul_div_cancel_left _ (by decide),
      show 2 * t + 1 + 1 = 2 * t + 2 by ring,
      show 2 * t + 1 - 1 = 2 * t by omega, Nat.mul_div_cancel_left _ (by decide)]
  have hpow_res : (1 + s) ^ ((p ^ 2 - 1) / 2) = (-1) ^ ((p - 1) / 2) := by
    rw [hexp, pow_mul]
    congr 1
    calc (1 + s) ^ (p + 1) = (1 + s) * (1 + s) ^ p := by ring
      _ = -1 := hu_mul
  change _ = Ideal.Quotient.mk v.asIdeal (xiUnit 3 3 : 𝓞 (KField 3)) ^ ((p ^ 2 - 1) / 2) at hres
  rw [hu_mk, hpow_res] at hres
  have hu : unitToKField (xiUnit 3 3) =
      Units.mk0 ((xiUnit 3 3 : 𝓞 (KField 3)) : KField 3) hxi_ne := by ext; simp
  rw [hu]
  rcases hp8 with h3 | h5
  · have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at hres
    simp only [h3, ↓reduceIte]
    exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) (hres.trans (by simp))
  · have hev : Even ((p - 1) / 2) := Nat.even_iff.mpr (by omega)
    rw [hev.neg_one_pow] at hres
    simp only [show p % 8 ≠ 3 by omega, ↓reduceIte]
    exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) (hres.trans (by simp))

private lemma mod8_three_five_sq_sub_one_div_two {p : ℕ} (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    ∃ m : ℕ, Odd m ∧ (p ^ 2 - 1) / 2 = 4 * m := by
  set q := p / 8
  rcases hp8 with h3 | h5
  · refine ⟨8 * q ^ 2 + 6 * q + 1, ⟨4 * q ^ 2 + 3 * q, by ring⟩, ?_⟩
    rw [show p = 8 * q + 3 by omega,
      show (8 * q + 3) ^ 2 - 1 = 2 * (4 * (8 * q ^ 2 + 6 * q + 1)) by
        rw [show (8 * q + 3) ^ 2 = 2 * (4 * (8 * q ^ 2 + 6 * q + 1)) + 1 by ring,
          Nat.add_sub_cancel],
      Nat.mul_div_cancel_left _ (by decide)]
  · refine ⟨8 * q ^ 2 + 10 * q + 3, ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩, ?_⟩
    rw [show p = 8 * q + 5 by omega,
      show (8 * q + 5) ^ 2 - 1 = 2 * (4 * (8 * q ^ 2 + 10 * q + 3)) by
        rw [show (8 * q + 5) ^ 2 = 2 * (4 * (8 * q ^ 2 + 10 * q + 3)) + 1 by ring,
          Nat.add_sub_cancel],
      Nat.mul_div_cancel_left _ (by decide)]

/-- **Lemma 5 (`main.tex:309-325`), case `p ≡ 5 (mod 8)`**. -/
theorem lemma5_hilbertSym_mod8_five {n p k : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hp8 : p % 8 = 5)
    (hk : Odd k) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (twoPowZetaUnit n))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 ∧
      hilbertSym v (unitToKField (xiUnit n k))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 3))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard := by
    rw [ncard_primesOver_KField_eq_two_of_mod8 le_rfl hp (Or.inr hp8),
      ncard_primesOver_KField_eq_two_of_mod8 hn hp (Or.inr hp8)]
  let v3 := twoPowUnder 3 n hn v
  have _ : v3.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := twoPowUnder_liesOver_span hn v
  have hnorm : Ideal.absNorm v3.asIdeal = p ^ 2 := by
    rw [absNorm_KField_eq_pow_orderOf hp hp2 v3,
      orderOf_zmod_twoPow_eq_of_mod8_three_five le_rfl (Or.inr hp8)]; norm_num
  have h33 : hilbertSym v3 (unitToKField (xiUnit 3 3))
      (intUnitKField 3 (Int.natCast_ne_zero.mpr hp.ne_zero)) = 1 := by
    simpa [show p % 8 ≠ 3 by omega] using hilbertSym_xiUnit_three_three_mod8 hp (Or.inr hp8) v3
  refine ⟨?_, ?_⟩
  · rw [hilbertSym_twoPowZeta_eq_of_inert (by decide) hn hp hp2 v hncard]
    exact hilbertSym_twoPowZeta_three_of_exp hp hp2 v3
      (hnorm ▸ mod8_three_five_sq_sub_one_div_two (Or.inr hp8))
  · rw [hilbertSym_xiUnit_inert_three_cases hn hp hp2 hk v hncard h33]
    split_ifs <;> rfl

/-- **Lemma 5 (`main.tex:309-325`), case `p ≡ 3 (mod 8)`**. -/
theorem lemma5_hilbertSym_mod8_three {n p k : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hk : Odd k) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (twoPowZetaUnit n))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 ∧
      hilbertSym v (unitToKField (xiUnit n k))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
        if k % 8 = 3 ∨ k % 8 = 5 then -1 else 1 := by
  have hp2 : p ≠ 2 := by omega
  have hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 3))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard := by
    rw [ncard_primesOver_KField_eq_two_of_mod8 le_rfl hp (Or.inl hp8),
      ncard_primesOver_KField_eq_two_of_mod8 hn hp (Or.inl hp8)]
  let v3 := twoPowUnder 3 n hn v
  have _ : v3.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := twoPowUnder_liesOver_span hn v
  have hnorm : Ideal.absNorm v3.asIdeal = p ^ 2 := by
    rw [absNorm_KField_eq_pow_orderOf hp hp2 v3,
      orderOf_zmod_twoPow_eq_of_mod8_three_five le_rfl (Or.inl hp8)]; norm_num
  have h33 : hilbertSym v3 (unitToKField (xiUnit 3 3))
      (intUnitKField 3 (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 := by
    simpa [hp8] using hilbertSym_xiUnit_three_three_mod8 hp (Or.inl hp8) v3
  refine ⟨?_, hilbertSym_xiUnit_inert_three_cases hn hp hp2 hk v hncard h33⟩
  rw [hilbertSym_twoPowZeta_eq_of_inert (by decide) hn hp hp2 v hncard]
  exact hilbertSym_twoPowZeta_three_of_exp hp hp2 v3
    (hnorm ▸ mod8_three_five_sq_sub_one_div_two (Or.inl hp8))

/-- **Lemma 5 (`main.tex:309-325`)**: Hilbert symbols of `ζ_{2^n}` and `ξ_{k,n}` with `p` at
places of `K_n` above primes `p ≡ 3, 5 (mod 8)`. -/
theorem lemma5_hilbertSym_mod8 {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 (KField n))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (p % 8 = 5 →
      hilbertSym v (unitToKField (twoPowZetaUnit n))
          (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 ∧
        ∀ {k : ℕ}, Odd k →
          hilbertSym v (unitToKField (xiUnit n k))
            (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = 1) ∧
    (p % 8 = 3 →
      hilbertSym v (unitToKField (twoPowZetaUnit n))
          (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 ∧
        ∀ {k : ℕ}, Odd k →
          hilbertSym v (unitToKField (xiUnit n k))
            (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
            if k % 8 = 3 ∨ k % 8 = 5 then -1 else 1) :=
  ⟨fun hp5 ↦ ⟨(lemma5_hilbertSym_mod8_five hn hp hp5 odd_one v).1,
      fun hk ↦ (lemma5_hilbertSym_mod8_five hn hp hp5 hk v).2⟩,
    fun hp3 ↦ ⟨(lemma5_hilbertSym_mod8_three hn hp hp3 odd_one v).1,
      fun hk ↦ (lemma5_hilbertSym_mod8_three hn hp hp3 hk v).2⟩⟩

/-! ### 5. Lemma 6: Hilbert Symbols for `p ≡ 9 (mod 16)` -/

private lemma absNorm_three_eq_of_mod16_nine {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 9)
    (v : HeightOneSpectrum (𝓞 (KField 3))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm v.asIdeal = p := by
  have hp8 : (p : ZMod (2 ^ 3)) = 1 := by
    rw [← ZMod.natCast_mod p (2 ^ 3), show p % 2 ^ 3 = 1 by omega]; simp
  rw [absNorm_KField_eq_pow_orderOf hp (by omega) v, hp8, orderOf_one, pow_one]

private lemma hilbertSym_xiUnit_three_three_mod16_nine {p : ℕ} (hp : p.Prime)
    (hp16 : p % 16 = 9) (v : HeightOneSpectrum (𝓞 (KField 3)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (xiUnit 3 3))
        (intUnitKField 3 (Int.natCast_ne_zero.mpr hp.ne_zero)) = -(quarticResidueTwo p) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (𝓞 (KField 3) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  have hp2 : p ≠ 2 := by omega
  have hxi_nmem : (xiUnit 3 3 : 𝓞 (KField 3)) ∉ v.asIdeal := fun h ↦
    v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h (xiUnit 3 3).isUnit)
  have hxi_ne : ((xiUnit 3 3 : 𝓞 (KField 3)) : KField 3) ≠ 0 := by simp
  have hres := hilbertSym_unit_coe_residue hp hp2 v hxi_nmem hxi_ne
  rw [absNorm_three_eq_of_mod16_nine hp hp16 v] at hres
  let z : 𝓞 (KField 3) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 3)
  obtain ⟨hz4, -, -, hs2, hu3_eq⟩ := quotient_three_zeta_props v
  let u3 : 𝓞 (KField 3) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (xiUnit 3 3 : 𝓞 (KField 3))
  let s : 𝓞 (KField 3) ⧸ v.asIdeal := z + z⁻¹
  have hsu : s * u3 = 2 + s := by
    change s * Ideal.Quotient.mk v.asIdeal (xiUnit 3 3 : 𝓞 (KField 3)) = 2 + s
    rw [hu3_eq]
    calc s * (1 + s) = s ^ 2 + s := by ring
      _ = 2 + s := by rw [hs2]
  let _ := (twoPowCyclotomicHom 3 4 (by decide)).toAlgebra
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ_prime, hQ_over⟩ :=
    (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (KField 4))))
  have _ : Q.IsPrime := hQ_prime
  have _ : Q.LiesOver v.asIdeal := hQ_over
  have _ : Q.IsMaximal := hQ_prime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  let _ := Ideal.Quotient.field Q
  have hv_le : v.asIdeal ≤ Q.comap (twoPowRingHom 3 4 (by decide)) := by
    rw [← algebraMap_ringOfIntegers_eq_twoPowRingHom (by decide)]
    exact (Q.over_def v.asIdeal).le
  have _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    rw [v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Q.over_def v.asIdeal]
    change (Q.comap (algebraMap (𝓞 (KField 3)) (𝓞 (KField 4)))).comap
        (algebraMap ℤ (𝓞 (KField 3))) = Q.comap (algebraMap ℤ (𝓞 (KField 4)))
    rw [Ideal.comap_comap]
    exact congrArg (Q.comap ·) (RingHom.ext_int _ _)
  have _ : CharP (𝓞 (KField 4) ⧸ Q) p := charP_quotient_of_liesOver Q
  let φ : 𝓞 (KField 3) ⧸ v.asIdeal →+* 𝓞 (KField 4) ⧸ Q :=
    Ideal.quotientMap Q (twoPowRingHom 3 4 (by decide)) hv_le
  let w : 𝓞 (KField 4) ⧸ Q := Ideal.Quotient.mk Q (twoPowZetaInt 4)
  have hφz : φ z = w ^ 2 := by
    simp only [φ, z, Ideal.quotientMap_mk, twoPowRingHom_twoPowZetaInt, Nat.reduceSub, pow_one,
      map_pow]
    rfl
  have hw8 : w ^ 8 = -1 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, ← hφz, ← map_pow, hz4, map_neg, map_one]
  have hw16 : w ^ 16 = 1 := by rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, hw8, neg_one_sq]
  have hw_ne : w ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hw16, h0, zero_pow (by decide)] : (1 : 𝓞 (KField 4) ⧸ Q) = 0)
  let α : 𝓞 (KField 4) ⧸ Q := w + w⁻¹
  have hα_sq : α ^ 2 = φ (s * u3) := by
    rw [hsu, map_add, map_ofNat]
    dsimp [α, s]
    rw [map_add, hφz, map_inv₀, hφz, ← inv_pow]
    have hmul : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
    linear_combination 2 * hmul
  have hwp : w ^ p = -w := by
    rw [show p = 16 * (p / 16) + 9 by omega, pow_add, pow_mul, hw16, one_pow, one_mul,
      show (9 : ℕ) = 8 + 1 by decide, pow_add, hw8, pow_one]; ring
  have hα_pow_p : α ^ p = -α := by
    dsimp [α]; rw [add_pow_char w w⁻¹ p, hwp, inv_pow, hwp, inv_neg]; ring
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have h0' : φ (2 + s) = 0 := by rw [← hsu, ← hα_sq, h0, sq, zero_mul]
    have hs_eq : s = -2 := eq_neg_of_add_eq_zero_right (φ.injective (h0'.trans (map_zero φ).symm))
    have h2eq4 : (2 : 𝓞 (KField 3) ⧸ v.asIdeal) = 4 := by
      calc (2 : 𝓞 (KField 3) ⧸ v.asIdeal) = s ^ 2 := hs2.symm
        _ = (-2) ^ 2 := by rw [hs_eq]
        _ = 4 := by norm_num
    exact quot_two_ne_zero_of_charP hp hp2 (by linear_combination -h2eq4)
  have hα_pm1 : α ^ (p - 1) = -1 := mul_right_cancel₀ hα_ne <| by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos, hα_pow_p]; ring
  have hprod_pow : (s * u3) ^ ((p - 1) / 2) = -1 := φ.injective <| by
    rw [map_pow, ← hα_sq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega, hα_pm1, map_neg,
      map_one]
  have hs_pow : s ^ ((p - 1) / 2) = ((quarticResidueTwo p : ℤ) : 𝓞 (KField 3) ⧸ v.asIdeal) := by
    rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, hs2]
    have hcast := congrArg (ZMod.castHom (dvd_refl p) (𝓞 (KField 3) ⧸ v.asIdeal))
      (cast_quarticResidueTwo_eq_pow hp (by omega : p % 8 = 1))
    simpa only [map_intCast, map_pow, map_ofNat] using hcast.symm
  rw [mul_pow, hs_pow] at hprod_pow
  let ε := quarticResidueTwo p
  have hε2 : ((ε : ℤ) : 𝓞 (KField 3) ⧸ v.asIdeal) * ((ε : ℤ) : 𝓞 (KField 3) ⧸ v.asIdeal) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hu3_pow : u3 ^ ((p - 1) / 2) = ((-ε : ℤˣ) : 𝓞 (KField 3) ⧸ v.asIdeal) := calc
    u3 ^ ((p - 1) / 2) = ((ε : ℤ) : _) * (((ε : ℤ) : _) * u3 ^ ((p - 1) / 2)) := by
      rw [← mul_assoc, hε2, one_mul]
    _ = ((ε : ℤ) : _) * (-1) := by rw [hprod_pow]
    _ = ((-ε : ℤˣ) : _) := by simp
  change _ = u3 ^ ((p - 1) / 2) at hres
  rw [hu3_pow] at hres
  have hu : unitToKField (xiUnit 3 3) =
      Units.mk0 ((xiUnit 3 3 : 𝓞 (KField 3)) : KField 3) hxi_ne := by ext; simp
  rw [hu]
  exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) hres

/-- **Lemma 6 (`main.tex:329-335`)**: Hilbert symbols of `ζ_{2^n}` and `ξ_{k,n}` with `p` at
places of `K_n` above primes `p ≡ 9 (mod 16)` (`n ≥ 3`). -/
theorem lemma6_hilbertSym_mod16_nine {n p k : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hp16 : p % 16 = 9) (hk : Odd k) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (twoPowZetaUnit n))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 ∧
      hilbertSym v (unitToKField (xiUnit n k))
        (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) =
        if k % 8 = 3 ∨ k % 8 = 5 then -(quarticResidueTwo p) else 1 := by
  have hp2 : p ≠ 2 := by omega
  have hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 3))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard := by
    rw [ncard_primesOver_KField_eq_four_of_mod16_nine le_rfl hp hp16,
      ncard_primesOver_KField_eq_four_of_mod16_nine hn hp hp16]
  let v3 := twoPowUnder 3 n hn v
  have _ : v3.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := twoPowUnder_liesOver_span hn v
  refine ⟨?_, ?_⟩
  · rw [hilbertSym_twoPowZeta_eq_of_inert (by decide) hn hp hp2 v hncard]
    exact hilbertSym_twoPowZeta_three_of_exp hp hp2 v3
      ⟨(p - 1) / 8, ⟨p / 16, by omega⟩, by rw [absNorm_three_eq_of_mod16_nine hp hp16 v3]; omega⟩
  · exact hilbertSym_xiUnit_inert_three_cases hn hp hp2 hk v hncard
      (hilbertSym_xiUnit_three_three_mod16_nine hp hp16 v3)

end Papers.arxiv_2001_00865

end
