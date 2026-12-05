module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2010_15543.FiniteFieldRank
public import Papers.arxiv_2010_15543.InfinityGroup
public import Papers.arxiv_2010_15543.RingSplitting

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NormNum.Prime

/-!
# Structure Classification of Elliptic Curves over $\mathbb{Z}/N\mathbb{Z}$

This module formalizes the second half of Section 3 of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer), proved entirely under standard Lean axioms.

Building on `InfinityGroup`, `RingSplitting`, and `FiniteFieldRank`, we establish:

1. **Corollary 15**: Left splitting via the Chinese Remainder Theorem
   whenever `Nat.Coprime p #E(𝔽_p)` (in particular for `p ≥ 7` and `#E(𝔽_p) ≠ p`).
2. **Proposition 16**: The explicit coordinate-ratio homomorphism
   `Φ(P) = (π(P), (1 / p) * (qP)_x / (qP)_y)` for `1 ≤ e ≤ 5`, proved representative-independent
   and additive for all primes `p`, and bijective whenever `Nat.Coprime p q`.
3. **Anomalous and `q = 2p` dichotomies + concrete witnesses**: Full cyclic-vs.-split dichotomy
   for anomalous curves (`q = p`) and `q = 2p` curves (`p ∈ {3, 5}`), together with the concrete
   witnesses `E_{7,3}(ZMod 169) ≃+ ZMod 169` and `E_{1,6}(ZMod 169) ≃+ ZMod 13 × ZMod 13`.
4. **Theorem 17**: Complete group-structure classification over
   `ZMod N` for all `N ≥ 1`, plus the `7 ≤ p` specialization matching the source theorem verbatim.
5. **Erratum 3 counterexamples at `E_{3,5}(ZMod 25)`**: Disproofs of literal Corollary 15,
   literal Theorem 17, and the injectivity clause of literal Proposition 16 at `p = 5, e = 2,
   q = 10 ≠ 5`.

## Main declarations

* `nonAnomalous_addEquiv`, `nonAnomalous_toAffine_addEquiv`,
  `nonAnomalous_addEquiv_of_seven_le`, `nonAnomalous_toAffine_addEquiv_of_seven_le`:
  Corollary 15 non-anomalous splitting.
* `divPrimeZMod`, `infCoordRatio`, `explicitPhi`, `explicitPhiToAffine`,
  `explicitPhi_bijective_of_coprime`, `explicitPhiAddEquiv`, `explicitPhiToAffineAddEquiv`,
  `explicitPhi_bijective_of_seven_le`: Proposition 16 explicit homomorphism and isomorphism.
* `anomalous_cyclic_or_split`, `two_mul_prime_structure`, `e_7_3_zmod169_cyclic`,
  `e_1_6_zmod169_split`: anomalous and `2p` dichotomies and concrete `ZMod 169` witnesses.
* `shortCurve_zmod_primeFactors_addEquiv`, `classification_zmod`,
  `classification_zmod_of_seven_le`: Theorem 17 classification over `ZMod N`.
* `isElliptic_e35_zmod25`, `natCard_e35_zmod5`, `cor_structure_e35_zmod25_counterexample`,
  `explicitPhi_e35_zmod25_not_injective`: Erratum 3 counterexamples at `E_{3,5}(ZMod 25)`.

## Source correspondence

* Corollary 15 (, `main.tex` lines 690–713):
  `nonAnomalous_addEquiv`, `nonAnomalous_toAffine_addEquiv`,
  `nonAnomalous_addEquiv_of_seven_le`, `nonAnomalous_toAffine_addEquiv_of_seven_le`.
* Proposition 16 (, `main.tex` lines 717–755): `infCoordRatio`,
  `explicitPhi`, `explicitPhiToAffine`, `explicitPhi_bijective_of_coprime`,
  `explicitPhiAddEquiv`, `explicitPhiToAffineAddEquiv`, `explicitPhi_bijective_of_seven_le`.
* Anomalous dichotomy and examples (`main.tex` lines 757–774): `anomalous_cyclic_or_split`,
  `e_7_3_zmod169_cyclic`, `e_1_6_zmod169_split`.
* Theorem 17 (, `main.tex` lines 777–801):
  `shortCurve_zmod_primeFactors_addEquiv`, `classification_zmod`,
  `classification_zmod_of_seven_le`.

## Formalization Notes

* For `p ∈ {3, 5}`, `#E(𝔽_p) ≠ p` does not imply `Nat.Coprime p #E(𝔽_p)` because `#E(𝔽_p) = 2p`
  still lies in the Hasse interval. At `E_{3,5}(ZMod 25)` (`p = 5`, `e = 2`), `#E_{3,5}(𝔽_5) = 10`
  (so `≠ 5`), yet `E_{3,5}(ZMod 25)` has a point `(1 : 3 : 1)` with `10 • P ≠ 0`, so it is not
  isomorphic to `E_{3,5}(ZMod 5) × ZMod 5` (`cor_structure_e35_zmod25_counterexample`), and the
  explicit homomorphism `explicitPhi` is not injective because `genInfPoint 5 2` lies in its kernel
  (`explicitPhi_e35_zmod25_not_injective`). The sharp hypothesis is `Nat.Coprime p #E(𝔽_p)`
  (which is equivalent to `#E(𝔽_p) ≠ p` for all `p ≥ 7`).
-/

public section

namespace Papers.arxiv_2010_15543

open scoped Matrix

/-! ### 1. General group-theoretic splitting helpers and Corollary 15 -/

section NonAnomalousSplitting

private noncomputable def addEquivProdOfLeftSplit {K G Q : Type*}
    [AddCommGroup K] [AddCommGroup G] [AddCommGroup Q]
    (i : K →+ G) (π : G →+ Q) (r : G →+ K)
    (hex : Function.Exact i π) (hsurj : Function.Surjective π)
    (hsplit : ∀ x : K, r (i x) = x) : G ≃+ Q × K := by
  refine AddEquiv.ofBijective (π.prod r) ⟨fun g₁ g₂ h ↦ ?_, fun ⟨q, k⟩ ↦ ?_⟩
  · have hsub : π (g₁ - g₂) = 0 ∧ r (g₁ - g₂) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero]
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨x, hx⟩ := (hex (g₁ - g₂)).mp hsub.1
    have hx0 : x = 0 := by rw [← hsplit x, hx, hsub.2]
    exact sub_eq_zero.mp (by rw [← hx, hx0, map_zero])
  · obtain ⟨g₀, hg₀⟩ := hsurj q
    refine ⟨g₀ + i (k - r g₀), Prod.ext ?_ ?_⟩
    · change π (g₀ + i (k - r g₀)) = q
      rw [map_add, hg₀, (hex _).mpr ⟨k - r g₀, rfl⟩, add_zero]
    · change r (g₀ + i (k - r g₀)) = k
      rw [map_add, hsplit, add_sub_cancel]

private lemma natCard_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Finite G] (x : G) :
    Nat.card G • x = 0 := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := x))

private lemma addOrderOf_ne_one_of_ne_zero {G : Type*} [AddCommGroup G] {x : G} (hx : x ≠ 0) :
    addOrderOf x ≠ 1 := fun h1 ↦ hx (by rw [← one_nsmul x, ← h1]; exact addOrderOf_nsmul_eq_zero x)

private lemma addOrderOf_dvd_of_natCard {G : Type*} [AddCommGroup G] [Finite G] {n : ℕ}
    (hcard : Nat.card G = n) (x : G) : addOrderOf x ∣ n := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  have h := addOrderOf_dvd_card (x := x)
  rwa [← Nat.card_eq_fintype_card, hcard] at h

private lemma zmod_eq_zero_of_nsmul_eq_zero {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
    {x : G} {a : ZMod n} (hord : addOrderOf x = n) (ha : a.val • x = 0) : a = 0 := by
  have hdvd : n ∣ a.val := by
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
    rwa [hord] at h
  exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt)

private lemma zmod_lift_zmultiplesHom_apply {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
    (x : G) (hzero : zmultiplesHom G x (n : ℕ) = 0) (a : ZMod n) :
    ZMod.lift n ⟨zmultiplesHom G x, hzero⟩ a = a.val • x := by
  have ha : a = ((a.val : ℤ) : ZMod n) := by simp
  conv_lhs => rw [ha]
  rw [ZMod.lift_coe]; exact natCast_zsmul x a.val

private noncomputable def addEquivZModOfAddOrderOf {G : Type*} [AddCommGroup G] [Finite G]
    {n : ℕ} [NeZero n] (x : G) (hord : addOrderOf x = n) (hcard : Nat.card G = n) :
    G ≃+ ZMod n := by
  have hzero : zmultiplesHom G x (n : ℕ) = 0 := by
    change ((n : ℕ) : ℤ) • x = 0
    rw [natCast_zsmul, ← hord]; exact addOrderOf_nsmul_eq_zero x
  let φ : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G x, hzero⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun a ha ↦ by
    rw [zmod_lift_zmultiplesHom_apply] at ha
    exact zmod_eq_zero_of_nsmul_eq_zero hord ha
  have hcardEq : Nat.card G = Nat.card (ZMod n) := by rw [Nat.card_zmod, hcard]
  exact (AddEquiv.ofBijective φ (hinj.bijective_of_nat_card_le hcardEq.le)).symm

private noncomputable def addEquivZModProdOfSplit {G Q : Type*}
    [AddCommGroup G] [AddCommGroup Q] [Finite G] {m n : ℕ} [NeZero m] [NeZero n]
    (π : G →+ Q) (P g : G) (hmP : m • P = 0) (hnG : n • g = 0)
    (hπP : addOrderOf (π P) = m) (hπg : π g = 0) (hg : addOrderOf g = n)
    (hcard : Nat.card G = m * n) : G ≃+ ZMod m × ZMod n := by
  have hzm : zmultiplesHom G P (m : ℕ) = 0 := by
    change ((m : ℕ) : ℤ) • P = 0; rw [natCast_zsmul]; exact hmP
  have hzn : zmultiplesHom G g (n : ℕ) = 0 := by
    change ((n : ℕ) : ℤ) • g = 0; rw [natCast_zsmul]; exact hnG
  let φ₁ : ZMod m →+ G := ZMod.lift m ⟨zmultiplesHom G P, hzm⟩
  let φ₂ : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G g, hzn⟩
  let φ : ZMod m × ZMod n →+ G := φ₁.coprod φ₂
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun ⟨a, b⟩ hab ↦ by
    change φ₁ a + φ₂ b = 0 at hab
    rw [zmod_lift_zmultiplesHom_apply P hzm a, zmod_lift_zmultiplesHom_apply g hzn b] at hab
    have hπ := congrArg π hab
    rw [map_add, map_nsmul, map_nsmul, hπg, nsmul_zero, add_zero, map_zero] at hπ
    have ha0 : a = 0 := zmod_eq_zero_of_nsmul_eq_zero hπP hπ
    subst ha0; simp only [ZMod.val_zero, zero_smul, zero_add] at hab
    exact Prod.ext rfl (zmod_eq_zero_of_nsmul_eq_zero hg hab)
  have hcardEq : Nat.card G = Nat.card (ZMod m × ZMod n) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, hcard]
  exact (AddEquiv.ofBijective φ (hinj.bijective_of_nat_card_le hcardEq.le)).symm

/-- Left splitting for non-anomalous curves (sharp coprime form, projective target):
if `Nat.Coprime p #E(𝔽_p)`, then `E(ZMod (p ^ e)) ≃+ E(ZMod p) × ZMod (p ^ (e - 1))`. -/
noncomputable def nonAnomalous_addEquiv (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcop : p.Coprime (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point)) :
    @AddEquiv
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))
      (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)) × ZMod (p ^ (e - 1)))
      _
      (@Prod.instAdd _ _
        (@RingPoint.instAddCommGroupRingPoint (ZMod p) _ _ (shortCurve (A : ZMod p) (B : ZMod p))
          (isElliptic_shortCurve_zmod_prime_of_pow he)).toAdd _) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  set q := Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point
  let crt := Nat.chineseRemainder (hcop.pow_left (e - 1)) 1 0
  let k : ℕ := crt.1
  have hk1 : k ≡ 1 [MOD p ^ (e - 1)] := crt.2.1
  have hq_dvd_k : q ∣ k := Nat.dvd_of_mod_eq_zero crt.2.2
  have _ : Finite (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    Finite.of_equiv _ (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv
  have hk_mem : ∀ P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))),
      k • P ∈ AddSubgroup.zmultiples (genInfPoint p e he A B) := fun P ↦ by
    rw [← ker_zmodProjToAffine_eq_zmultiples p e he A B]
    change zmodProjToAffine p e he A B (k • P) = 0
    obtain ⟨m, hm⟩ := hq_dvd_k
    rw [map_nsmul, hm, mul_comm, mul_nsmul, natCard_nsmul_eq_zero]
  let r : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) →+
      AddSubgroup.zmultiples (genInfPoint p e he A B) :=
    { toFun := fun P ↦ ⟨k • P, hk_mem P⟩
      map_zero' := Subtype.ext (smul_zero k)
      map_add' := fun P₁ P₂ ↦ Subtype.ext (smul_add k P₁ P₂) }
  have hsplit : ∀ x : AddSubgroup.zmultiples (genInfPoint p e he A B),
      r ((AddSubgroup.zmultiples (genInfPoint p e he A B)).subtype x) = x := fun x ↦ by
    apply Subtype.ext; change k • x.1 = x.1
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp x.2; rw [← hm]
    have hpe : p ^ (e - 1) • genInfPoint p e he A B = 0 := by
      rw [← addOrderOf_genInfPoint p e he A B]; exact addOrderOf_nsmul_eq_zero _
    obtain ⟨t, ht⟩ : ((p ^ (e - 1) : ℕ) : ℤ) ∣ ((k : ℤ) - 1) := by
      exact_mod_cast (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk1.symm))
    have hmod : k • genInfPoint p e he A B = genInfPoint p e he A B := by
      rw [← natCast_zsmul, show (k : ℤ) = 1 + ((p ^ (e - 1) : ℕ) : ℤ) * t by omega,
        add_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hpe, zsmul_zero, add_zero]
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hmod]
  obtain ⟨_, hex, hsurj⟩ := structure_shortExact p e he A B
  exact (addEquivProdOfLeftSplit (AddSubgroup.zmultiples (genInfPoint p e he A B)).subtype
    (zmodProj p e he A B) r hex hsurj hsplit).trans
    ((AddEquiv.refl _).prodCongr (zmultiples_genInfPoint_addEquiv_zmod p e he A B))

/-- Left splitting for non-anomalous curves (sharp coprime form, affine target):
if `Nat.Coprime p #E(𝔽_p)`, then
`E(ZMod (p ^ e)) ≃+ (shortCurve A B over ZMod p).toAffine.Point × ZMod (p ^ (e - 1))`. -/
noncomputable def nonAnomalous_toAffine_addEquiv (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcop : p.Coprime (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point)) :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+
      (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point × ZMod (p ^ (e - 1)) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact (nonAnomalous_addEquiv p e he A B hcop).trans
    ((RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).prodCongr
      (AddEquiv.refl _))

/-- Left splitting for `p ≥ 7` and `#E(𝔽_p) ≠ p` (projective target):
`E(ZMod (p ^ e)) ≃+ E(ZMod p) × ZMod (p ^ (e - 1))`. -/
noncomputable def nonAnomalous_addEquiv_of_seven_le (p e : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hne : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≠ p) :
    @AddEquiv
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))
      (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)) × ZMod (p ^ (e - 1)))
      _
      (@Prod.instAdd _ _
        (@RingPoint.instAddCommGroupRingPoint (ZMod p) _ _ (shortCurve (A : ZMod p) (B : ZMod p))
          (isElliptic_shortCurve_zmod_prime_of_pow he)).toAdd _) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact nonAnomalous_addEquiv p e he A B
    ((coprime_card_point_zmod_iff_ne_of_seven_le hp7 _).mpr hne)

/-- Left splitting for `p ≥ 7` and `#E(𝔽_p) ≠ p` (affine target):
`E(ZMod (p ^ e)) ≃+ (shortCurve A B over ZMod p).toAffine.Point × ZMod (p ^ (e - 1))`. -/
noncomputable def nonAnomalous_toAffine_addEquiv_of_seven_le (p e : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hne : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≠ p) :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+
      (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point × ZMod (p ^ (e - 1)) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact nonAnomalous_toAffine_addEquiv p e he A B
    ((coprime_card_point_zmod_iff_ne_of_seven_le hp7 _).mpr hne)

end NonAnomalousSplitting

/-! ### 2. Proposition 16: explicit coordinate-ratio homomorphism `Φ` for `1 ≤ e ≤ 5` -/

section ExplicitIso

/-- Canonical division-by-`p` map from `ZMod (p ^ e)` to `ZMod (p ^ (e - 1))`, representing the
isomorphism `p (ZMod (p ^ e)) ≃+ ZMod (p ^ (e - 1))` on multiples of `p`. -/
def divPrimeZMod (p e : ℕ) (x : ZMod (p ^ e)) : ZMod (p ^ (e - 1)) :=
  ((x.val / p : ℕ) : ZMod (p ^ (e - 1)))

theorem divPrimeZMod_def (p e : ℕ) (x : ZMod (p ^ e)) :
    divPrimeZMod p e x = ((x.val / p : ℕ) : ZMod (p ^ (e - 1))) := by rfl

@[simp]
theorem divPrimeZMod_zero (p e : ℕ) : divPrimeZMod p e 0 = 0 := by simp [divPrimeZMod_def]

theorem divPrimeZMod_prime_mul {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (y : ZMod (p ^ e)) :
    divPrimeZMod p e ((p : ZMod (p ^ e)) * y) =
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le e 1)) (ZMod (p ^ (e - 1))) y := by
  have hp : p.Prime := Fact.out
  have hpow : p * p ^ (e - 1) = p ^ e := by
    conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hval : ((p : ZMod (p ^ e)) * y).val = (p * y.val) % (p ^ e) := by
    rw [show (p : ZMod (p ^ e)) * y = ((p * y.val : ℕ) : ZMod (p ^ e)) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.val_natCast]
  have hdiv : (p * y.val) % (p ^ e) / p = y.val % p ^ (e - 1) := by
    rw [show (p * y.val) % (p ^ e) = p * (y.val % p ^ (e - 1)) from
      (congrArg ((p * y.val) % ·) hpow.symm).trans (Nat.mul_mod_mul_left p y.val _),
      Nat.mul_div_cancel_left _ hp.pos]
  rw [divPrimeZMod_def, hval, hdiv, ZMod.natCast_mod]
  conv_rhs => rw [← ZMod.natCast_zmod_val y]
  rw [map_natCast]

theorem divPrimeZMod_add {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {x₁ x₂ : ZMod (p ^ e)}
    (hx₁ : (p : ZMod (p ^ e)) ∣ x₁) (hx₂ : (p : ZMod (p ^ e)) ∣ x₂) :
    divPrimeZMod p e (x₁ + x₂) = divPrimeZMod p e x₁ + divPrimeZMod p e x₂ := by
  obtain ⟨y₁, rfl⟩ := hx₁; obtain ⟨y₂, rfl⟩ := hx₂
  rw [← mul_add, divPrimeZMod_prime_mul he, divPrimeZMod_prime_mul he,
    divPrimeZMod_prime_mul he, map_add]

theorem divPrimeZMod_eq_zero_iff {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {x : ZMod (p ^ e)}
    (hx : (p : ZMod (p ^ e)) ∣ x) : divPrimeZMod p e x = 0 ↔ x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [divPrimeZMod_prime_mul he]
  have hpow : p * p ^ (e - 1) = p ^ e := by
    conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hhom : ZMod.castHom (pow_dvd_pow p (Nat.sub_le e 1)) (ZMod (p ^ (e - 1))) y =
      ((y.val : ℕ) : ZMod (p ^ (e - 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [hhom, ZMod.natCast_eq_zero_iff,
    show (p : ZMod (p ^ e)) * y = ((p * y.val : ℕ) : ZMod (p ^ e)) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val],
    ZMod.natCast_eq_zero_iff]
  generalize y.val = k
  rw [← hpow]
  exact ⟨fun hdvd ↦ Nat.mul_dvd_mul_left p hdvd,
    fun hmul ↦ (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp hmul⟩

/-- For any projective representative `(X : Y : Z)` of a point at infinity over `ZMod (p ^ e)`,
the middle coordinate `Y` is a unit and `p ∣ X`. -/
theorem isUnit_snd_and_prime_dvd_fst_of_isInfinity {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    {v : Fin 3 → ZMod (p ^ e)} (hv : Module.IsUnimodular (ZMod (p ^ e)) v)
    (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation v)
    (hinf : (RingPoint.mk hv heq).IsInfinity) :
    IsUnit (v 1) ∧ (p : ZMod (p ^ e)) ∣ v 0 := by
  obtain ⟨X, Z, hX, _, _, _, hEq⟩ := (isInfinity_zmodPow_iff_exists_rep he _).mp hinf
  obtain ⟨u, hu⟩ := (RingPoint.mk_eq_mk_iff _ _ _ _).mp hEq
  have hv1 : v 1 = (u : ZMod (p ^ e)) := by simpa [Units.smul_def] using (congrFun hu 1).symm
  have hv0 : v 0 = (u : ZMod (p ^ e)) * X := by simpa [Units.smul_def] using (congrFun hu 0).symm
  exact ⟨hv1 ▸ u.isUnit, hv0 ▸ dvd_mul_of_dvd_right hX _⟩

/-- The coordinate ratio `X / Y = v 0 * (v 1)⁻¹` is invariant under projective scaling `u • v`. -/
theorem coordRatio_smul {R : Type*} [CommRing R] (u : Rˣ) (v : Fin 3 → R)
    (hy : IsUnit (v 1)) (hy' : IsUnit ((u • v) 1)) :
    (u • v) 0 * (↑hy'.unit⁻¹ : R) = v 0 * (↑hy.unit⁻¹ : R) := by
  have hunit : hy'.unit = u * hy.unit :=
    Units.ext (by rw [IsUnit.unit_spec, Units.val_mul, IsUnit.unit_spec]; rfl)
  rw [hunit, mul_inv_rev, Units.val_mul]
  change ((u : R) * v 0) * ((↑hy.unit⁻¹ : R) * (↑u⁻¹ : R)) = v 0 * (↑hy.unit⁻¹ : R)
  calc ((u : R) * v 0) * ((↑hy.unit⁻¹ : R) * (↑u⁻¹ : R))
      = ((u : R) * (↑u⁻¹ : R)) * (v 0 * (↑hy.unit⁻¹ : R)) := by ring
    _ = v 0 * (↑hy.unit⁻¹ : R) := by rw [Units.mul_inv, one_mul]

/-- The projective coordinate ratio `P_x / P_y ∈ ZMod (p ^ e)` of a point `P` on `E(ZMod (p ^ e))`
(defined as `v 0 * (v 1)⁻¹` whenever `IsUnit (v 1)`, and `0` otherwise). On points at infinity,
`IsUnit (v 1)` always holds and the value is independent of the projective representative. -/
noncomputable def infCoordRatio (p e : ℕ) [Fact p.Prime] (A B : ℤ)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) : ZMod (p ^ e) := by
  classical
  exact RingPoint.lift
    (fun v _ _ ↦ if h : IsUnit (v 1) then v 0 * (↑h.unit⁻¹ : ZMod (p ^ e)) else 0)
    (fun u v _ _ ↦ by
      by_cases h : IsUnit (v 1)
      · have h' : IsUnit ((u • v) 1) := u.isUnit.mul h
        simp only [h, h', ↓reduceDIte]; exact coordRatio_smul u v h h'
      · have h' : ¬ IsUnit ((u • v) 1) := fun hu ↦ h ((IsUnit.mul_iff.mp hu).2)
        simp only [h, h', ↓reduceDIte])
    P

theorem infCoordRatio_mk {p e : ℕ} [Fact p.Prime] {A B : ℤ} {v : Fin 3 → ZMod (p ^ e)}
    (hv : Module.IsUnimodular (ZMod (p ^ e)) v)
    (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation v)
    (hY : IsUnit (v 1)) :
    infCoordRatio p e A B (RingPoint.mk hv heq) = v 0 * (↑hY.unit⁻¹ : ZMod (p ^ e)) := by
  classical
  simp only [infCoordRatio, RingPoint.lift_mk, hY, ↓reduceDIte]

@[simp]
theorem infCoordRatio_infPoint {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    (X : ZMod (p ^ e)) (hX : (p : ZMod (p ^ e)) ∣ X) :
    infCoordRatio p e A B (infPoint p e he A B X hX) = X := by
  let Z := (infPoly A B e).eval₂ (Int.castRingHom (ZMod (p ^ e))) X
  have hY : IsUnit (![X, 1, Z] (1 : Fin 3)) := by simp
  rw [infPoint_def, infCoordRatio_mk _ _ hY, show hY.unit = 1 from Units.ext (by simp)]; simp

@[simp]
theorem infCoordRatio_zero {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ) :
    infCoordRatio p e A B 0 = 0 := by rw [← infPoint_zero p e he A B, infCoordRatio_infPoint]

theorem prime_dvd_infCoordRatio_of_isInfinity {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    {P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))} (hP : P.IsInfinity) :
    (p : ZMod (p ^ e)) ∣ infCoordRatio p e A B P := by
  obtain ⟨X, ⟨hX, rfl⟩, -⟩ := exists_unique_infPoint_eq he hP
  rwa [infCoordRatio_infPoint]

/-- For every point `P` on `E(ZMod (p ^ e))`, `q • P` lies at infinity, where `q = #E(𝔽_p)`. -/
theorem isInfinity_card_nsmul {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point • P).IsInfinity := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  have _ : Finite (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    Finite.of_equiv _ (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv
  rw [isInfinity_zmodPow_iff_toAffine_eq_zero he, map_nsmul]; exact natCard_nsmul_eq_zero _

private lemma pow_e_eq_zero_zmodPow (p e : ℕ) : ((p : ZMod (p ^ e)) ^ e) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Explicit coordinate-ratio homomorphism (projective target): for any prime `p` and `1 ≤ e ≤ 5`,
`Φ(P) = (π(P), (1 / p) * ((q • P)_x / (q • P)_y))` is a well-defined group homomorphism
`E(ZMod (p ^ e)) →+ E(ZMod p) × ZMod (p ^ (e - 1))`, where `q = #E(𝔽_p)`. -/
noncomputable def explicitPhi (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    @AddMonoidHom
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))
      (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)) × ZMod (p ^ (e - 1)))
      _
      (@Prod.instAddZeroClass _ _
        (@RingPoint.instAddCommGroupRingPoint (ZMod p) _ _ (shortCurve (A : ZMod p) (B : ZMod p))
          (isElliptic_shortCurve_zmod_prime_of_pow he)).toAddZeroClass _).toAddZero :=
  let _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  { toFun := fun P ↦
      (zmodProj p e he A B P,
        divPrimeZMod p e (infCoordRatio p e A B
          (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point • P)))
    map_zero' := Prod.ext (zmodProj_zero p e he A B) (by
      change divPrimeZMod p e (infCoordRatio p e A B (_ • (0 : RingPoint _))) = 0
      rw [nsmul_zero, infCoordRatio_zero he, divPrimeZMod_zero])
    map_add' := fun P₁ P₂ ↦ Prod.ext (map_add (zmodProj p e he A B) P₁ P₂) (by
      change divPrimeZMod p e (infCoordRatio p e A B (_ • (P₁ + P₂))) =
        divPrimeZMod p e (infCoordRatio p e A B (_ • P₁)) +
          divPrimeZMod p e (infCoordRatio p e A B (_ • P₂))
      obtain ⟨X₁, ⟨hX₁, hEq₁⟩, -⟩ := exists_unique_infPoint_eq he (isInfinity_card_nsmul he P₁)
      obtain ⟨X₂, ⟨hX₂, hEq₂⟩, -⟩ := exists_unique_infPoint_eq he (isInfinity_card_nsmul he P₂)
      obtain ⟨X₃, hX₃, hadd, hcong⟩ := infPoint_add_congr he (A := A) (B := B) hX₁ hX₂
      have hm1 : 1 ≤ min (zmodVal p e X₁) (zmodVal p e X₂) :=
        le_min ((pow_dvd_iff_le_zmodVal he X₁).mp (by simpa using hX₁))
          ((pow_dvd_iff_le_zmodVal he X₂).mp (by simpa using hX₂))
      have hdvd_e : (p : ZMod (p ^ e)) ^ e ∣ X₃ - (X₁ + X₂) :=
        (pow_dvd_pow _ (by omega : e ≤ 5 * min (zmodVal p e X₁) (zmodVal p e X₂))).trans hcong
      rw [pow_e_eq_zero_zmodPow, zero_dvd_iff, sub_eq_zero] at hdvd_e
      rw [nsmul_add, hEq₁, hEq₂, hadd, infCoordRatio_infPoint, infCoordRatio_infPoint,
        infCoordRatio_infPoint, hdvd_e]
      exact divPrimeZMod_add he hX₁ hX₂) }

theorem explicitPhi_apply (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    explicitPhi p e he he5 A B P =
      (zmodProj p e he A B P,
        divPrimeZMod p e
          (infCoordRatio p e A B
            (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point • P))) := by rfl

/-- Explicit coordinate-ratio homomorphism landing in
`(shortCurve A B over ZMod p).toAffine.Point × ZMod (p ^ (e - 1))`. -/
noncomputable def explicitPhiToAffine (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5)
    (A B : ℤ) [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic] :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) →+
      (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point × ZMod (p ^ (e - 1)) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact ((RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).prodCongr
    (AddEquiv.refl _)).toAddMonoidHom.comp (explicitPhi p e he he5 A B)

theorem explicitPhiToAffine_apply (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    explicitPhiToAffine p e he he5 A B P =
      (zmodProjToAffine p e he A B P,
        divPrimeZMod p e
          (infCoordRatio p e A B
            (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point • P))) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact Prod.ext (zmodProjToAffine_apply p e he A B P).symm rfl

/-- When `Nat.Coprime p #E(𝔽_p)` and `1 ≤ e ≤ 5`, `explicitPhi` is bijective (`ker Φ = ⊥`). -/
theorem explicitPhi_bijective_of_coprime (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5)
    (A B : ℤ) [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcop : p.Coprime (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point)) :
    Function.Bijective (explicitPhi p e he he5 A B) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  set q := Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point
  have hinj : Function.Injective (explicitPhi p e he he5 A B) :=
    (injective_iff_map_eq_zero _).mpr fun P hP ↦ by
      rw [explicitPhi_apply] at hP
      have hP1 : zmodProj p e he A B P = 0 := congrArg Prod.fst hP
      have hP2 : divPrimeZMod p e (infCoordRatio p e A B (q • P)) = 0 := congrArg Prod.snd hP
      obtain ⟨X, ⟨hX, rfl⟩, -⟩ :=
        exists_unique_infPoint_eq he ((isInfinity_zmodPow_iff_mem_ker he P).mpr hP1)
      obtain ⟨X', hX', hqP, hcong⟩ := nsmul_infPoint_congr he (A := A) (B := B) q hX
      have hv1 : 1 ≤ zmodVal p e X := (pow_dvd_iff_le_zmodVal he X).mp (by simpa using hX)
      have hdvd_e : (p : ZMod (p ^ e)) ^ e ∣ X' - (q : ZMod (p ^ e)) * X :=
        (pow_dvd_pow _ (by omega : e ≤ 5 * zmodVal p e X)).trans hcong
      rw [pow_e_eq_zero_zmodPow, zero_dvd_iff, sub_eq_zero] at hdvd_e
      rw [hqP, infCoordRatio_infPoint, divPrimeZMod_eq_zero_iff he hX', hdvd_e] at hP2
      have hqunit : IsUnit (q : ZMod (p ^ e)) :=
        (ZMod.isUnit_iff_coprime q (p ^ e)).mpr (hcop.symm.pow_right e)
      have hX0 : X = 0 := hqunit.mul_right_eq_zero.mp hP2
      subst hX0; exact infPoint_zero p e he A B
  have hcard : Nat.card (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)) × ZMod (p ^ (e - 1))) =
      Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) := by
    rw [Nat.card_prod, Nat.card_zmod,
      Nat.card_congr (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv,
      natCard_ringPoint_zmodPow p e he A B, mul_comm]
  exact hinj.bijective_of_nat_card_le hcard.le

/-- Under `Nat.Coprime p #E(𝔽_p)` and `1 ≤ e ≤ 5`, `explicitPhi` promotes to an `AddEquiv`. -/
noncomputable def explicitPhiAddEquiv (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5)
    (A B : ℤ) [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcop : p.Coprime (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point)) :
    @AddEquiv
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))
      (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)) × ZMod (p ^ (e - 1)))
      _
      (@Prod.instAdd _ _
        (@RingPoint.instAddCommGroupRingPoint (ZMod p) _ _ (shortCurve (A : ZMod p) (B : ZMod p))
          (isElliptic_shortCurve_zmod_prime_of_pow he)).toAdd _) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact AddEquiv.ofBijective (explicitPhi p e he he5 A B)
    (explicitPhi_bijective_of_coprime p e he he5 A B hcop)

/-- Under `Nat.Coprime p #E(𝔽_p)` and `1 ≤ e ≤ 5`, `explicitPhiToAffine` promotes to an
`AddEquiv`. -/
noncomputable def explicitPhiToAffineAddEquiv (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (he5 : e ≤ 5)
    (A B : ℤ) [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcop : p.Coprime (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point)) :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+
      (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point × ZMod (p ^ (e - 1)) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact (explicitPhiAddEquiv p e he he5 A B hcop).trans
    ((RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).prodCongr
      (AddEquiv.refl _))

/-- For `p ≥ 7`, `1 ≤ e ≤ 5`, and `#E(𝔽_p) ≠ p`, `explicitPhi` is bijective. -/
theorem explicitPhi_bijective_of_seven_le (p e : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (he : 1 ≤ e) (he5 : e ≤ 5) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hne : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≠ p) :
    Function.Bijective (explicitPhi p e he he5 A B) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  exact explicitPhi_bijective_of_coprime p e he he5 A B
    ((coprime_card_point_zmod_iff_ne_of_seven_le hp7 _).mpr hne)

end ExplicitIso

/-! ### 3. Anomalous and `q = 2p` dichotomies, plus concrete `ZMod 169` witnesses -/

section AnomalousAndWitnesses

private theorem pgroup_cyclic_or_split_of_cyclic_ker {G Q : Type*}
    [AddCommGroup G] [AddCommGroup Q] [Finite G] [Finite Q] {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (π : G →+ Q) (g : G) (hg_ord : addOrderOf g = p ^ (e - 1))
    (hker : π.ker = AddSubgroup.zmultiples g) (hQ : Nat.card Q = p)
    (hsurj : Function.Surjective π) :
    Nonempty (G ≃+ ZMod (p ^ e)) ∨ Nonempty (G ≃+ ZMod p × ZMod (p ^ (e - 1))) := by
  classical
  have hp : p.Prime := Fact.out
  have hpe_mul : p ^ (e - 1) * p = p ^ e := by
    conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  have hcard_G : Nat.card G = p ^ e := by
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
    have hlag := AddSubgroup.card_mul_index π.ker
    rw [AddSubgroup.index_eq_card, heq, hker, Nat.card_zmultiples, hg_ord, hQ] at hlag
    rw [← hlag, hpe_mul]
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp.ne_zero⟩
  rcases eq_or_lt_of_le he with rfl | h2
  · left
    have hcard_p : Nat.card G = p := by simpa using hcard_G
    have hnt : Nontrivial G :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard_p]; exact hp.one_lt)
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    have hord : addOrderOf x = p ^ 1 := by
      rw [pow_one]
      exact (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_natCard hcard_p x)).resolve_left
        (addOrderOf_ne_one_of_ne_zero hx)
    exact ⟨addEquivZModOfAddOrderOf x hord hcard_G⟩
  · by_cases hcyc : ∃ P : G, p ^ (e - 1) • P ≠ 0
    · left
      obtain ⟨P, hP⟩ := hcyc
      obtain ⟨k, hke, hk⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_natCard hcard_G P)
      have hkeq : k = e := by
        by_contra hkne
        exact hP (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hk ▸ pow_dvd_pow p (by omega)))
      exact ⟨addEquivZModOfAddOrderOf P (hkeq ▸ hk) hcard_G⟩
    · right
      push Not at hcyc
      have hQnt : Nontrivial Q :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [hQ]; exact hp.one_lt)
      obtain ⟨Q₀, hQ₀⟩ := exists_ne (0 : Q)
      have hQ₀_ord : addOrderOf Q₀ = p :=
        (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_natCard hQ Q₀)).resolve_left
          (addOrderOf_ne_one_of_ne_zero hQ₀)
      obtain ⟨Qlift, hQlift⟩ := hsurj Q₀
      have hpQ_mem : p • Qlift ∈ AddSubgroup.zmultiples g := by
        rw [← hker]; change π (p • Qlift) = 0
        rw [map_nsmul, hQlift, ← hQ₀_ord]; exact addOrderOf_nsmul_eq_zero Q₀
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hpQ_mem
      have hkill : ((p ^ (e - 2) : ℕ) * m) • g = 0 := by
        have hmp : p ^ (e - 2) * p = p ^ (e - 1) := by
          conv_rhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
        rw [mul_zsmul, hm, natCast_zsmul, ← mul_nsmul, mul_comm p (p ^ (e - 2)), hmp]
        exact hcyc Qlift
      have hdvd_pe1 : (p ^ (e - 2) : ℤ) * (p : ℤ) ∣ (p ^ (e - 2) : ℤ) * m := by
        have h := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hkill
        rw [hg_ord, Nat.cast_pow, show e - 1 = (e - 2) + 1 by omega, pow_succ] at h; exact h
      have hne0 : (p ^ (e - 2) : ℤ) ≠ 0 := pow_ne_zero (e - 2) (Int.natCast_ne_zero.mpr hp.ne_zero)
      obtain ⟨r, rfl⟩ := (mul_dvd_mul_iff_left hne0).mp hdvd_pe1
      let Q' : G := Qlift - r • g
      have hg0 : π g = 0 := by change g ∈ π.ker; rw [hker]; exact AddSubgroup.mem_zmultiples g
      have hpQ' : p • Q' = 0 := by
        dsimp only [Q']; rw [smul_sub, ← hm, ← natCast_zsmul, ← mul_zsmul, sub_self]
      have hπQ' : π Q' = Q₀ := by
        dsimp only [Q']; rw [map_sub, hQlift, map_zsmul, hg0, smul_zero, sub_zero]
      have hgn : p ^ (e - 1) • g = 0 := by rw [← hg_ord]; exact addOrderOf_nsmul_eq_zero g
      exact ⟨addEquivZModProdOfSplit π Q' g hpQ' hgn (hπQ' ▸ hQ₀_ord) hg0 hg_ord
        (by rw [hcard_G, ← hpe_mul, mul_comm])⟩

/-- **Anomalous dichotomy (`Cyclic` vs. `Split`):**
If `E_{A,B}(ZMod (p ^ e))` is elliptic and anomalous (`#E_{A,B}(𝔽_p) = p`), then
`E_{A,B}(ZMod (p ^ e))` is isomorphic to either `ZMod (p ^ e)` or `ZMod p × ZMod (p ^ (e - 1))`. -/
theorem anomalous_cyclic_or_split (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hanom : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p) :
    Nonempty (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+ ZMod (p ^ e)) ∨
      Nonempty (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+
        ZMod p × ZMod (p ^ (e - 1))) := by
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  have _ : Finite (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    Finite.of_equiv _ (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv
  exact pgroup_cyclic_or_split_of_cyclic_ker he (zmodProjToAffine p e he A B)
    (genInfPoint p e he A B) (addOrderOf_genInfPoint p e he A B)
    (ker_zmodProjToAffine_eq_zmultiples p e he A B) hanom (zmodProjToAffine_surjective he)

private noncomputable def addEquivProdTorsionOfCoprime {G : Type*} [AddCommGroup G] [Finite G]
    {m n : ℕ} (hcard : Nat.card G = m * n) (hcop : m.Coprime n) :
    G ≃+ AddSubgroup.torsionBy G (m : ℤ) × AddSubgroup.torsionBy G (n : ℤ) := by
  let u : ℤ := Nat.gcdA m n; let v : ℤ := Nat.gcdB m n
  have hbez : (m : ℤ) * u + (n : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n; rw [hcop.gcd_eq_one] at h; exact h.symm
  have hmn : ∀ x : G, ((m : ℤ) * (n : ℤ)) • x = 0 := fun x ↦ by
    rw [← Nat.cast_mul, natCast_zsmul, ← hcard]; exact natCard_nsmul_eq_zero x
  refine
    { toFun := fun x ↦
        (⟨((n : ℤ) * v) • x, by
            change (m : ℤ) • (((n : ℤ) * v) • x) = 0
            rw [← mul_zsmul, show (m : ℤ) * ((n : ℤ) * v) = v * ((m : ℤ) * (n : ℤ)) by ring,
              mul_zsmul, hmn, zsmul_zero]⟩,
         ⟨((m : ℤ) * u) • x, by
            change (n : ℤ) • (((m : ℤ) * u) • x) = 0
            rw [← mul_zsmul, show (n : ℤ) * ((m : ℤ) * u) = u * ((m : ℤ) * (n : ℤ)) by ring,
              mul_zsmul, hmn, zsmul_zero]⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      left_inv := fun x ↦ by
        change ((n : ℤ) * v) • x + ((m : ℤ) * u) • x = x
        rw [← add_zsmul, add_comm, hbez, one_zsmul]
      right_inv := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ by
        have hx₁' : (m : ℤ) • x₁ = 0 := hx₁
        have hx₂' : (n : ℤ) • x₂ = 0 := hx₂
        have hx1_m : ((m : ℤ) * u) • x₁ = 0 := by rw [mul_comm, mul_zsmul, hx₁', zsmul_zero]
        have hx2_n : ((n : ℤ) * v) • x₂ = 0 := by rw [mul_comm, mul_zsmul, hx₂', zsmul_zero]
        have hx1_n : ((n : ℤ) * v) • x₁ = x₁ := by
          have h := congrArg (fun c : ℤ ↦ c • x₁) hbez
          rwa [add_zsmul, one_zsmul, hx1_m, zero_add] at h
        have hx2_m : ((m : ℤ) * u) • x₂ = x₂ := by
          have h := congrArg (fun c : ℤ ↦ c • x₂) hbez
          rwa [add_zsmul, one_zsmul, hx2_n, add_zero] at h
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ((n : ℤ) * v) • (x₁ + x₂) = x₁; rw [smul_add, hx1_n, hx2_n, add_zero]
        · change ((m : ℤ) * u) • (x₁ + x₂) = x₂; rw [smul_add, hx1_m, hx2_m, zero_add]
      map_add' := fun x y ↦ Prod.ext (Subtype.ext (smul_add _ x y))
        (Subtype.ext (smul_add _ x y)) }

private lemma card_torsion_two_mul_primePow {G : Type*} [AddCommGroup G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hcard : Nat.card G = 2 * p ^ k) :
    Nat.card (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ)) = 2 ∧
      Nat.card (AddSubgroup.torsionBy G ((p ^ k : ℕ) : ℤ)) = p ^ k := by
  have _ : Fact p.Prime := ⟨hp⟩; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2ne : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have heq := addEquivProdTorsionOfCoprime hcard (h2ne.pow_right k)
  have hprod : Nat.card (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ)) *
      Nat.card (AddSubgroup.torsionBy G ((p ^ k : ℕ) : ℤ)) = 2 * p ^ k := by
    rw [← Nat.card_prod, ← Nat.card_congr heq.toEquiv, hcard]
  have hP2 : IsPGroup 2 (Multiplicative (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ))) := fun x ↦
    ⟨1, by
      change (2 ^ 1 : ℕ) • Multiplicative.toAdd x = 0
      apply Subtype.ext; change (2 ^ 1 : ℕ) • (Multiplicative.toAdd x).1 = 0
      rw [pow_one, ← natCast_zsmul]; exact (Multiplicative.toAdd x).2⟩
  have hPp : IsPGroup p (Multiplicative (AddSubgroup.torsionBy G ((p ^ k : ℕ) : ℤ))) := fun x ↦
    ⟨k, by
      change (p ^ k : ℕ) • Multiplicative.toAdd x = 0
      apply Subtype.ext; change (p ^ k : ℕ) • (Multiplicative.toAdd x).1 = 0
      rw [← natCast_zsmul]; exact (Multiplicative.toAdd x).2⟩
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := 2)).mp hP2
  obtain ⟨b, hb⟩ := (IsPGroup.iff_card (p := p)).mp hPp
  have ha' : Nat.card (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ)) = 2 ^ a :=
    (Nat.card_congr Multiplicative.toAdd).symm.trans ha
  have hb' : Nat.card (AddSubgroup.torsionBy G ((p ^ k : ℕ) : ℤ)) = p ^ b :=
    (Nat.card_congr Multiplicative.toAdd).symm.trans hb
  rw [ha', hb'] at hprod
  have h2eq : 2 ^ a = 2 := Nat.dvd_antisymm
    ((h2ne.pow a k).dvd_of_dvd_mul_right ⟨p ^ b, hprod.symm⟩)
    ((h2ne.pow_right b).dvd_of_dvd_mul_right ⟨p ^ k, hprod⟩)
  rw [h2eq] at hprod
  exact ⟨ha'.trans h2eq, hb'.trans (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hprod)⟩

private noncomputable def addEquivZModOfNatCardPrime {G : Type*} [AddCommGroup G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hcard : Nat.card G = q) : G ≃+ ZMod q := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hq.one_lt)
  let x : G := (exists_ne (0 : G)).choose
  have hord : addOrderOf x = q :=
    (hq.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_natCard hcard x)).resolve_left
      (addOrderOf_ne_one_of_ne_zero (exists_ne (0 : G)).choose_spec)
  exact addEquivZModOfAddOrderOf x hord hcard

/-- **Dichotomy for `#E(𝔽_p) = 2 * p` (possible only for `p ∈ {3, 5}`):**
If `E_{A,B}(ZMod (p ^ e))` is elliptic and `#E_{A,B}(𝔽_p) = 2 * p`, then `E_{A,B}(ZMod (p ^ e))`
is isomorphic to either `ZMod 2 × ZMod (p ^ e)` or `E_{A,B}(𝔽_p) × ZMod (p ^ (e - 1))`. -/
theorem two_mul_prime_structure (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (h2p : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = 2 * p) :
    Nonempty (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+
        ZMod 2 × ZMod (p ^ e)) ∨
      Nonempty (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) ≃+
        (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point × ZMod (p ^ (e - 1))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := three_le_of_isElliptic_shortCurve_zmod he (A := A) (B := B)
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  have _ : Finite (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    Finite.of_equiv _ (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv
  let E := RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))
  have hpe_mul : p ^ (e - 1) * p = p ^ e := by
    conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  have hcardE : Nat.card E = 2 * p ^ e := by
    rw [natCard_ringPoint_zmodPow p e he A B, h2p]; linarith [hpe_mul]
  have h2ne : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  let T2 := AddSubgroup.torsionBy E ((2 : ℕ) : ℤ)
  let Tp := AddSubgroup.torsionBy E ((p ^ e : ℕ) : ℤ)
  let eSplit : E ≃+ T2 × Tp := addEquivProdTorsionOfCoprime hcardE (h2ne.pow_right e)
  have ⟨hcardT2, hcardTp⟩ := card_torsion_two_mul_primePow hp hp3 hcardE
  let eT2 : T2 ≃+ ZMod 2 := addEquivZModOfNatCardPrime Nat.prime_two hcardT2
  have hg_mem : genInfPoint p e he A B ∈ Tp := by
    change ((p ^ e : ℕ) : ℤ) • genInfPoint p e he A B = 0; rw [natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by rw [addOrderOf_genInfPoint]; exact pow_dvd_pow p (Nat.sub_le e 1))
  let gTp : Tp := ⟨genInfPoint p e he A B, hg_mem⟩
  have hgTp_ord : addOrderOf gTp = p ^ (e - 1) :=
    (AddSubgroup.addOrderOf_coe gTp).symm.trans (addOrderOf_genInfPoint p e he A B)
  let fTp : Tp →+ (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    (zmodProjToAffine p e he A B).comp Tp.subtype
  let πTp : Tp →+ fTp.range := fTp.rangeRestrict
  have hπTp_ker : πTp.ker = AddSubgroup.zmultiples gTp := by
    ext ⟨x, hx⟩
    change (⟨zmodProjToAffine p e he A B x, _⟩ : fTp.range) = 0 ↔ _
    rw [Subtype.ext_iff]
    change x ∈ (zmodProjToAffine p e he A B).ker ↔ _
    rw [ker_zmodProjToAffine_eq_zmultiples, AddSubgroup.mem_zmultiples_iff,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, congrArg Subtype.val hm⟩⟩
  have hπTp_surj : Function.Surjective πTp := AddMonoidHom.rangeRestrict_surjective fTp
  have hcard_range : Nat.card fTp.range = p := by
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective πTp hπTp_surj).toEquiv
    have hlag := AddSubgroup.card_mul_index πTp.ker
    rw [AddSubgroup.index_eq_card, heq, hπTp_ker, Nat.card_zmultiples, hgTp_ord, hcardTp] at hlag
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (e - 1)) (hlag.trans hpe_mul.symm)
  rcases pgroup_cyclic_or_split_of_cyclic_ker he πTp gTp hgTp_ord hπTp_ker hcard_range hπTp_surj
    with hCyc | hSpl
  · obtain ⟨eCyc⟩ := hCyc
    exact Or.inl ⟨eSplit.trans (eT2.prodCongr eCyc)⟩
  · obtain ⟨eSpl⟩ := hSpl
    have h2p1 : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = 2 * p ^ 1 := by
      simpa using h2p
    let eAffSplit := addEquivProdTorsionOfCoprime h2p1 (h2ne.pow_right 1)
    have ⟨hc2, hcp⟩ := card_torsion_two_mul_primePow hp hp3 h2p1
    let eAff : (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≃+ ZMod 2 × ZMod p :=
      eAffSplit.trans ((addEquivZModOfNatCardPrime Nat.prime_two hc2).prodCongr
        (addEquivZModOfNatCardPrime hp (by simpa using hcp)))
    exact Or.inr ⟨eSplit.trans <| (eT2.prodCongr eSpl).trans <|
      (AddEquiv.prodAssoc (M := ZMod 2) (N := ZMod p) (P := ZMod (p ^ (e - 1)))).symm.trans <|
        eAff.symm.prodCongr (AddEquiv.refl _)⟩

/-! #### Concrete `ZMod (p ^ 2)` computation helpers and witnesses -/

/-- Scoped primality fact for `5`. -/
scoped instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality fact for `13`. -/
scoped instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

private lemma natCard_shortCurve_zmod_eq (p : ℕ) [Fact p.Prime] (A B : ZMod p)
    [(shortCurve A B).IsElliptic] :
    Nat.card (shortCurve A B).toAffine.Point =
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun xy ↦ xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B).card := by
  classical
  let W := shortCurve A B
  have hpred : ∀ xy : ZMod p × ZMod p,
      W.toAffine.Nonsingular xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B := fun xy ↦ by
    rw [← W.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [W, shortCurve_def]
  rw [Nat.card_congr W.toAffine.nonsingularPointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p // W.toAffine.Nonsingular xy.1 xy.2}) = _
  rw [Nat.card_congr (Equiv.optionCongr (Equiv.subtypeEquivRight hpred)),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm]

private lemma ringPoint_add_via_T {n : ℕ} [NeZero n] {A B : ZMod n} [(shortCurve A B).IsElliptic]
    {v w u : Fin 3 → ZMod n} (hv : Module.IsUnimodular (ZMod n) v)
    (hveq : (shortCurve A B).toProjective.Equation v)
    (hw : Module.IsUnimodular (ZMod n) w)
    (hweq : (shortCurve A B).toProjective.Equation w)
    (hu : Module.IsUnimodular (ZMod n) u)
    (hueq : (shortCurve A B).toProjective.Equation u)
    (c cinv : ZMod n) (hc : c * cinv = 1)
    (h0 : bosmaLenstraT A B v w 0 = c * u 0) (h1 : bosmaLenstraT A B v w 1 = c * u 1)
    (h2 : bosmaLenstraT A B v w 2 = c * u 2) :
    RingPoint.mk hv hveq + RingPoint.mk hw hweq = RingPoint.mk hu hueq := by
  let uc : (ZMod n)ˣ := ⟨c, cinv, hc, mul_comm c cinv ▸ hc⟩
  have hT : bosmaLenstraT A B v w = uc • u := by
    ext i; fin_cases i
    · simpa [Units.smul_def, uc] using h0
    · simpa [Units.smul_def, uc] using h1
    · simpa [Units.smul_def, uc] using h2
  rw [RingPoint.add_eq_mk_of_bosmaLenstra hv hveq hw hweq 0 1 (by simp)
    (hT ▸ (Units.isUnimodular_smul_iff uc).mpr hu)
    (hT ▸ ((shortCurve A B).toProjective.equation_smul u uc.isUnit).mpr hueq),
    RingPoint.mk_eq_mk_iff]
  exact ⟨uc, hT.symm⟩

private lemma mk_inf_ne_zero {n : ℕ} {A B x : ZMod n} (hx : (0 : ZMod n) ≠ x)
    (hv : Module.IsUnimodular (ZMod n) ![x, 1, 0])
    (heq : (shortCurve A B).toProjective.Equation ![x, 1, 0]) :
    RingPoint.mk hv heq ≠ 0 := by
  intro h
  rw [RingPoint.zero_def, RingPoint.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have h0 := congrFun hu 0
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero] at h0
  exact hx h0

private lemma addSubgroup_eq_top_of_natCard {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (h : Nat.card H = Nat.card G) : H = ⊤ := by
  refine SetLike.coe_injective
    (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _))
  rw [AddSubgroup.coe_top, Set.ncard_univ, ← Nat.card_coe_set_eq]
  change Nat.card G ≤ Nat.card H; exact h.symm.le

/-- Ellipticity of `E_{7,3}` over `ZMod (13 ^ 2)`. -/
theorem isElliptic_e73_zmod169 : (shortCurve (7 : ZMod (13 ^ 2)) 3).IsElliptic := by
  rw [isElliptic_shortCurve_iff, paperDiscriminant_def]
  exact ⟨(ZMod.isUnit_iff_coprime 2 (13 ^ 2)).mpr (by decide),
    (by decide : -(4 * (7 : ZMod (13 ^ 2)) ^ 3 + 27 * 3 ^ 2) = (75 : ℕ)) ▸
      (ZMod.isUnit_iff_coprime 75 (13 ^ 2)).mpr (by decide)⟩

/-- Scoped ellipticity instance for `E_{7,3}` over `ZMod (13 ^ 2)`. -/
scoped instance instIsElliptic_e73_zmod169 : (shortCurve (7 : ZMod (13 ^ 2)) 3).IsElliptic :=
  isElliptic_e73_zmod169

/-- `E_{7,3}(𝔽_{13})` is anomalous of cardinality `13`. -/
theorem natCard_e73_zmod13 : Nat.card (shortCurve (7 : ZMod 13) 3).toAffine.Point = 13 := by
  have _ : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic := by
    simpa only [Int.cast_ofNat] using isElliptic_e73_zmod169
  have _ : (shortCurve (7 : ZMod 13) 3).IsElliptic := by
    simpa only [Int.cast_ofNat] using
      isElliptic_shortCurve_zmod_prime_of_pow (p := 13) (e := 2) (by decide) (A := 7) (B := 3)
  rw [natCard_shortCurve_zmod_eq 13 7 3]; decide

/-- Concrete cyclic anomalous witness: `E_{7,3}(ZMod (13 ^ 2))` is generated by `P = (0 : 61 : 1)`
and isomorphic to `ZMod (13 ^ 2)`, with `13 • P = (13 : 1 : 0) ≠ 0`. -/
theorem e_7_3_zmod169_cyclic :
    ∃ (hvP : Module.IsUnimodular (ZMod (13 ^ 2)) ![0, 61, 1])
      (hPeq : (shortCurve (7 : ZMod (13 ^ 2)) 3).toProjective.Equation ![0, 61, 1])
      (hvInf : Module.IsUnimodular (ZMod (13 ^ 2)) ![13, 1, 0])
      (hInfeq : (shortCurve (7 : ZMod (13 ^ 2)) 3).toProjective.Equation ![13, 1, 0]),
      let P : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) := RingPoint.mk hvP hPeq
      13 • P = RingPoint.mk hvInf hInfeq ∧
      13 • P ≠ 0 ∧
      AddSubgroup.zmultiples P = ⊤ ∧
      Nonempty (RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) ≃+ ZMod (13 ^ 2)) := by
  have mkEq (x y z : ZMod (13 ^ 2)) (h : y ^ 2 * z = x ^ 3 + 7 * x * z ^ 2 + 3 * z ^ 3) :
      (shortCurve (7 : ZMod (13 ^ 2)) 3).toProjective.Equation ![x, y, z] := by
    rw [WeierstrassCurve.Projective.equation_iff]; simp [shortCurve_def, h]
  have hU2 (x y : ZMod (13 ^ 2)) : Module.IsUnimodular (ZMod (13 ^ 2)) ![x, y, 1] :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have hU1 (x z : ZMod (13 ^ 2)) : Module.IsUnimodular (ZMod (13 ^ 2)) ![x, 1, z] :=
    IsUnit.isUnimodular_pi (i := 1) (by simp)
  have hvP := hU2 0 61; have hPeq := mkEq 0 61 1 (by decide)
  have hvInf := hU1 13 0; have hInfeq := mkEq 13 1 0 (by decide)
  refine ⟨hvP, hPeq, hvInf, hInfeq, ?_⟩; dsimp only
  let P1 : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) := RingPoint.mk hvP hPeq
  let P2 : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) :=
    RingPoint.mk (hU2 159 31) (mkEq 159 31 1 (by decide))
  let P3 : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) :=
    RingPoint.mk (hU2 19 51) (mkEq 19 51 1 (by decide))
  let P6 : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) :=
    RingPoint.mk (hU2 158 31) (mkEq 158 31 1 (by decide))
  let P12 : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) :=
    RingPoint.mk (hU2 65 17) (mkEq 65 17 1 (by decide))
  let P13 : RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3) := RingPoint.mk hvInf hInfeq
  have h2 : 2 • P1 = P2 := by
    rw [two_nsmul]; exact ringPoint_add_via_T _ _ _ _ _ _ 112 83 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h3 : 3 • P1 = P3 := by
    rw [show 3 • P1 = 2 • P1 + P1 by module, h2]
    exact ringPoint_add_via_T _ _ _ _ _ _ 160 75 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h6 : 6 • P1 = P6 := by
    rw [show 6 • P1 = 3 • P1 + 3 • P1 by module, h3]
    exact ringPoint_add_via_T _ _ _ _ _ _ 57 86 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h12 : 12 • P1 = P12 := by
    rw [show 12 • P1 = 6 • P1 + 6 • P1 by module, h6]
    exact ringPoint_add_via_T _ _ _ _ _ _ 38 129 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h13 : 13 • P1 = P13 := by
    rw [show 13 • P1 = 12 • P1 + P1 by module, h12]
    exact ringPoint_add_via_T _ _ _ _ _ _ 66 105 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h13_ne : 13 • P1 ≠ 0 := h13.symm ▸ mk_inf_ne_zero (by decide) hvInf hInfeq
  have hcard : Nat.card (RingPoint (shortCurve (7 : ZMod (13 ^ 2)) 3)) = 13 ^ 2 := by
    have _ : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic := by
      simpa only [Int.cast_ofNat] using isElliptic_e73_zmod169
    have h := natCard_ringPoint_zmodPow 13 2 (by decide) 7 3
    simp only [Int.cast_ofNat] at h; rw [h, natCard_e73_zmod13]; norm_num
  have hordP : addOrderOf P1 = 13 ^ 2 := by
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp
      (addOrderOf_dvd_of_natCard hcard P1)
    have hk_eq : k = 2 := by
      by_contra hkne
      have h13d : addOrderOf P1 ∣ 13 := by
        rw [hk]; simpa using pow_dvd_pow 13 (by omega : k ≤ 1)
      exact h13_ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp h13d)
    rw [hk, hk_eq]
  exact ⟨h13, h13_ne,
    addSubgroup_eq_top_of_natCard _ (by rw [Nat.card_zmultiples, hordP, hcard]),
    ⟨addEquivZModOfAddOrderOf P1 hordP hcard⟩⟩

/-- Ellipticity of `E_{1,6}` over `ZMod (13 ^ 2)`. -/
theorem isElliptic_e16_zmod169 : (shortCurve (1 : ZMod (13 ^ 2)) 6).IsElliptic := by
  rw [isElliptic_shortCurve_iff, paperDiscriminant_def]
  exact ⟨(ZMod.isUnit_iff_coprime 2 (13 ^ 2)).mpr (by decide),
    (by decide : -(4 * (1 : ZMod (13 ^ 2)) ^ 3 + 27 * 6 ^ 2) = (38 : ℕ)) ▸
      (ZMod.isUnit_iff_coprime 38 (13 ^ 2)).mpr (by decide)⟩

/-- Scoped ellipticity instance for `E_{1,6}` over `ZMod (13 ^ 2)`. -/
scoped instance instIsElliptic_e16_zmod169 : (shortCurve (1 : ZMod (13 ^ 2)) 6).IsElliptic :=
  isElliptic_e16_zmod169

/-- `E_{1,6}(𝔽_{13})` is anomalous of cardinality `13`. -/
theorem natCard_e16_zmod13 : Nat.card (shortCurve (1 : ZMod 13) 6).toAffine.Point = 13 := by
  have _ : (shortCurve ((1 : ℤ) : ZMod (13 ^ 2)) ((6 : ℤ) : ZMod (13 ^ 2))).IsElliptic := by
    simpa only [Int.cast_ofNat, Int.cast_one] using isElliptic_e16_zmod169
  have _ : (shortCurve (1 : ZMod 13) 6).IsElliptic := by
    simpa only [Int.cast_ofNat, Int.cast_one] using
      isElliptic_shortCurve_zmod_prime_of_pow (p := 13) (e := 2) (by decide) (A := 1) (B := 6)
  rw [natCard_shortCurve_zmod_eq 13 1 6]; decide

/-- Concrete split anomalous witness: `E_{1,6}(ZMod (13 ^ 2))` is the internal direct sum of
`⟨P⟩` and `⟨Q⟩` where `P = (2 : 4 : 1)` has order `13` (`13 • P = 0`) and `Q = (13 : 1 : 0)`
generates the infinity group of order `13`, giving `E_{1,6}(ZMod (13 ^ 2)) ≃+ ZMod 13 × ZMod 13`. -/
theorem e_1_6_zmod169_split :
    ∃ (hvP : Module.IsUnimodular (ZMod (13 ^ 2)) ![2, 4, 1])
      (hPeq : (shortCurve (1 : ZMod (13 ^ 2)) 6).toProjective.Equation ![2, 4, 1])
      (hvQ : Module.IsUnimodular (ZMod (13 ^ 2)) ![13, 1, 0])
      (hQeq : (shortCurve (1 : ZMod (13 ^ 2)) 6).toProjective.Equation ![13, 1, 0]),
      let P : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) := RingPoint.mk hvP hPeq
      let Q : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) := RingPoint.mk hvQ hQeq
      13 • P = 0 ∧
      addOrderOf P = 13 ∧
      addOrderOf Q = 13 ∧
      IsCompl (AddSubgroup.zmultiples P) (AddSubgroup.zmultiples Q) ∧
      Nonempty (RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) ≃+ ZMod 13 × ZMod 13) := by
  have mkEq (x y z : ZMod (13 ^ 2)) (h : y ^ 2 * z = x ^ 3 + 1 * x * z ^ 2 + 6 * z ^ 3) :
      (shortCurve (1 : ZMod (13 ^ 2)) 6).toProjective.Equation ![x, y, z] := by
    rw [WeierstrassCurve.Projective.equation_iff]; simp [shortCurve_def, h]
  have hU2 (x y : ZMod (13 ^ 2)) : Module.IsUnimodular (ZMod (13 ^ 2)) ![x, y, 1] :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have hU1 (x z : ZMod (13 ^ 2)) : Module.IsUnimodular (ZMod (13 ^ 2)) ![x, 1, z] :=
    IsUnit.isUnimodular_pi (i := 1) (by simp)
  have hvP := hU2 2 4; have hPeq := mkEq 2 4 1 (by decide)
  have hvQ := hU1 13 0; have hQeq := mkEq 13 1 0 (by decide)
  refine ⟨hvP, hPeq, hvQ, hQeq, ?_⟩; dsimp only
  let P : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) := RingPoint.mk hvP hPeq
  let Q : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) := RingPoint.mk hvQ hQeq
  let P2 : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) :=
    RingPoint.mk (hU2 165 48) (mkEq 165 48 1 (by decide))
  let P3 : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) :=
    RingPoint.mk (hU2 37 140) (mkEq 37 140 1 (by decide))
  let P6 : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) :=
    RingPoint.mk (hU2 95 81) (mkEq 95 81 1 (by decide))
  let P12 : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) :=
    RingPoint.mk (hU2 2 165) (mkEq 2 165 1 (by decide))
  let P13 : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) :=
    RingPoint.mk (hU1 0 0) (mkEq 0 1 0 (by decide))
  have h2 : 2 • P = P2 := by
    rw [two_nsmul]; exact ringPoint_add_via_T _ _ _ _ _ _ 5 34 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h3 : 3 • P = P3 := by
    rw [show 3 • P = 2 • P + P by module, h2]
    exact ringPoint_add_via_T _ _ _ _ _ _ 19 89 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h6 : 6 • P = P6 := by
    rw [show 6 • P = 3 • P + 3 • P by module, h3]
    exact ringPoint_add_via_T _ _ _ _ _ _ 83 112 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h12 : 12 • P = P12 := by
    rw [show 12 • P = 6 • P + 6 • P by module, h6]
    exact ringPoint_add_via_T _ _ _ _ _ _ 164 135 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h13P : 13 • P = 0 := by
    have h13 : 13 • P = P13 := by
      rw [show 13 • P = 12 • P + P by module, h12]
      exact ringPoint_add_via_T _ _ _ _ _ _ 71 50 (by decide)
        (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
        (by rw [bosmaLenstraT_two]; decide)
    rw [h13, RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
    exact ⟨1, by ext i; fin_cases i <;> simp⟩
  have hEint : (shortCurve ((1 : ℤ) : ZMod (13 ^ 2)) ((6 : ℤ) : ZMod (13 ^ 2))).IsElliptic := by
    simpa only [Int.cast_ofNat, Int.cast_one] using isElliptic_e16_zmod169
  have hW_eq : shortCurve (1 : ZMod (13 ^ 2)) 6 =
      shortCurve ((1 : ℤ) : ZMod (13 ^ 2)) ((6 : ℤ) : ZMod (13 ^ 2)) := by
    simp only [Int.cast_ofNat, Int.cast_one]
  let eCast := RingPoint.castAddEquiv hW_eq
  let π : RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6) →+
      (shortCurve ((1 : ℤ) : ZMod 13) ((6 : ℤ) : ZMod 13)).toAffine.Point :=
    (zmodProjToAffine 13 2 (by decide) 1 6).comp eCast.toAddMonoidHom
  have hπQ : π Q = 0 := by
    simp only [π, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, eCast,
      RingPoint.castAddEquiv_apply]
    rw [← isInfinity_zmodPow_iff_toAffine_eq_zero (p := 13) (e := 2) (by decide)]
    dsimp only [Q]; rw [RingPoint.cast_mk, RingPoint.isInfinity_mk_iff]
    simp only [Matrix.cons_val, isUnit_zero_iff]; decide
  have hπP_ne : π P ≠ 0 := by
    intro h0
    simp only [π, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, eCast,
      RingPoint.castAddEquiv_apply] at h0
    have hinf := (isInfinity_zmodPow_iff_toAffine_eq_zero (p := 13) (e := 2) (by decide) _).mpr h0
    dsimp only [P] at hinf; rw [RingPoint.cast_mk, RingPoint.isInfinity_mk_iff] at hinf
    exact hinf (by simp)
  have hcardBase :
      Nat.card (shortCurve ((1 : ℤ) : ZMod 13) ((6 : ℤ) : ZMod 13)).toAffine.Point = 13 := by
    simpa only [Int.cast_ofNat, Int.cast_one] using natCard_e16_zmod13
  have _ : (shortCurve ((1 : ℤ) : ZMod 13) ((6 : ℤ) : ZMod 13)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (p := 13) (e := 2) (by decide) (A := 1) (B := 6)
  have _ : Finite (shortCurve ((1 : ℤ) : ZMod 13) ((6 : ℤ) : ZMod 13)).toAffine.Point :=
    Finite.of_equiv _ (RingPoint.toAffineAddEquiv _).toEquiv
  have hπP_ord : addOrderOf (π P) = 13 :=
    ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd _
      (addOrderOf_dvd_of_natCard hcardBase (π P))).resolve_left
      (addOrderOf_ne_one_of_ne_zero hπP_ne)
  have hordP : addOrderOf P = 13 :=
    ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd _
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h13P)).resolve_left
      (addOrderOf_ne_one_of_ne_zero fun h0 ↦ hπP_ne (by rw [h0, map_zero]))
  have h13Q : 13 • Q = 0 := by
    apply eCast.injective; rw [map_nsmul, map_zero]
    have hmem : eCast Q ∈ (zmodProjToAffine 13 2 (by decide) 1 6).ker := hπQ
    rw [ker_zmodProjToAffine_eq_zmultiples] at hmem
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rw [← hm, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul]
    have h13g : 13 • genInfPoint 13 2 (by decide) 1 6 = 0 := by
      have h := addOrderOf_nsmul_eq_zero (genInfPoint 13 2 (by decide) 1 6)
      rwa [addOrderOf_genInfPoint, show 13 ^ (2 - 1) = 13 by norm_num] at h
    rw [h13g, zsmul_zero]
  have hordQ : addOrderOf Q = 13 :=
    ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd _
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h13Q)).resolve_left
      (addOrderOf_ne_one_of_ne_zero (mk_inf_ne_zero (by decide) hvQ hQeq))
  have hcardE : Nat.card (RingPoint (shortCurve (1 : ZMod (13 ^ 2)) 6)) = 13 * 13 := by
    have h := natCard_ringPoint_zmodPow 13 2 (by decide) 1 6
    simp only [Int.cast_ofNat, Int.cast_one] at h; rw [h, natCard_e16_zmod13]; norm_num
  let eProd := addEquivZModProdOfSplit π P Q h13P h13Q hπP_ord hπQ hordQ hcardE
  have hdisj : Disjoint (AddSubgroup.zmultiples P) (AddSubgroup.zmultiples Q) := by
    rw [disjoint_iff]; ext x
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot, AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
    have hπ : m • π P = 0 := by rw [← map_zsmul, hm, ← hn, map_zsmul, hπQ, zsmul_zero]
    obtain ⟨t, rfl⟩ : (13 : ℤ) ∣ m := by
      have h := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hπ; rwa [hπP_ord] at h
    rw [← hm, mul_comm, mul_zsmul, show (13 : ℤ) = ((13 : ℕ) : ℤ) by rfl, natCast_zsmul, h13P,
      zsmul_zero]
  have hcodisj : Codisjoint (AddSubgroup.zmultiples P) (AddSubgroup.zmultiples Q) := by
    rw [codisjoint_iff]
    let f : (AddSubgroup.zmultiples P × AddSubgroup.zmultiples Q) →
        (AddSubgroup.zmultiples P ⊔ AddSubgroup.zmultiples Q : AddSubgroup _) :=
      fun ab ↦ ⟨ab.1.1 + ab.2.1, AddSubgroup.add_mem_sup ab.1.2 ab.2.2⟩
    have hfinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have hval : a₁.1 + b₁.1 = a₂.1 + b₂.1 := congrArg Subtype.val h
      have hsub : a₁.1 - a₂.1 = b₂.1 - b₁.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm b₂.1, ← hval, add_comm])
      have hmem : a₁.1 - a₂.1 ∈ AddSubgroup.zmultiples P ⊓ AddSubgroup.zmultiples Q :=
        ⟨AddSubgroup.sub_mem _ a₁.2 a₂.2, hsub ▸ AddSubgroup.sub_mem _ b₂.2 b₁.2⟩
      rw [disjoint_iff.mp hdisj, AddSubgroup.mem_bot] at hmem
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
        (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hmem)).symm)
    have hle1 := Nat.card_le_card_of_injective f hfinj
    rw [Nat.card_prod, Nat.card_zmultiples, Nat.card_zmultiples, hordP, hordQ] at hle1
    exact addSubgroup_eq_top_of_natCard _
      (le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
        (hcardE ▸ hle1))
  exact ⟨h13P, hordP, hordQ, ⟨hdisj, hcodisj⟩, ⟨eProd⟩⟩

end AnomalousAndWitnesses

/-! ### 4. Theorem 17: full classification over `ZMod N` -/

section ClassificationZMod

/-- Explicit prime-power CRT splitting for short Weierstrass elliptic curves over `ZMod N`
(`1 ≤ N`). -/
noncomputable def shortCurve_zmod_primeFactors_addEquiv {N : ℕ} (hN : 1 ≤ N) (A B : ℤ)
    [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic] :
    @AddEquiv
      (RingPoint (shortCurve (A : ZMod N) (B : ZMod N)))
      (∀ p : N.primeFactors,
        RingPoint (shortCurve (A : ZMod ((p : ℕ) ^ N.factorization p))
          (B : ZMod ((p : ℕ) ^ N.factorization p))))
      (@RingPoint.instAddCommGroupRingPoint _ _
        (@instHasRankOneColumnCombinationZMod N ⟨by omega⟩) _ _).toAdd
      (@Pi.instAdd _ _ fun p ↦
        (@RingPoint.instAddCommGroupRingPoint _ _
          (@instHasRankOneColumnCombinationZMod ((p : ℕ) ^ N.factorization p)
            ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩) _
          (isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p))).toAdd) := by
  have _ : NeZero N := ⟨by omega⟩
  have _ (p : N.primeFactors) : NeZero ((p : ℕ) ^ N.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have _ (p : N.primeFactors) :
      (shortCurve (A : ZMod ((p : ℕ) ^ N.factorization p))
        (B : ZMod ((p : ℕ) ^ N.factorization p))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p)
  exact (zmod_primeFactors_addEquiv (by omega : N ≠ 0)
    (shortCurve (A : ZMod N) (B : ZMod N))).trans
    (AddEquiv.piCongrRight fun p ↦ RingPoint.castAddEquiv (by rw [map_shortCurve]; simp))

/-- Sharp full group-structure classification over `ZMod N` for all `N ≥ 1`:
for any positive integer `N` and short Weierstrass elliptic curve `E_{A,B}` over `ZMod N`,
`E_{A,B}(ZMod N)` decomposes as the finite product over `p ∈ N.primeFactors` of groups `G p`
where, writing `e = N.factorization p` and `q = #E_{A,B}(𝔽_p)`:
1. Exhaustively, `p.Coprime q`, `q = p`, or `(p = 3 ∨ p = 5) ∧ q = 2 * p`.
2. If `p.Coprime q`, then `G p ≃+ E_{A,B}(𝔽_p) × ZMod (p ^ (e - 1))`.
3. If `q = p`, then `G p ≃+ ZMod (p ^ e)` or `G p ≃+ ZMod p × ZMod (p ^ (e - 1))`.
4. If `q = 2 * p`, then `G p ≃+ ZMod 2 × ZMod (p ^ e)` or
   `G p ≃+ E_{A,B}(𝔽_p) × ZMod (p ^ (e - 1))`. -/
theorem classification_zmod {N : ℕ} (hN : 1 ≤ N) (A B : ℤ)
    [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic] :
    ∃ (G : N.primeFactors → Type) (_ : ∀ p, AddCommGroup (G p)),
      @Nonempty
        (@AddEquiv
          (RingPoint (shortCurve (A : ZMod N) (B : ZMod N)))
          (∀ p : N.primeFactors, G p)
          (@RingPoint.instAddCommGroupRingPoint _ _
            (@instHasRankOneColumnCombinationZMod N ⟨by omega⟩) _ _).toAdd _) ∧
      ∀ p : N.primeFactors,
        let _ : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        let e := N.factorization p
        let q := Nat.card (shortCurve (A : ZMod (p : ℕ)) (B : ZMod (p : ℕ))).toAffine.Point
        ((p : ℕ).Coprime q ∨ q = p ∨ (((p : ℕ) = 3 ∨ (p : ℕ) = 5) ∧ q = 2 * p)) ∧
        ((p : ℕ).Coprime q →
          Nonempty (G p ≃+
            (shortCurve (A : ZMod (p : ℕ)) (B : ZMod (p : ℕ))).toAffine.Point ×
              ZMod ((p : ℕ) ^ (e - 1)))) ∧
        (q = p →
          Nonempty (G p ≃+ ZMod ((p : ℕ) ^ e)) ∨
            Nonempty (G p ≃+ ZMod (p : ℕ) × ZMod ((p : ℕ) ^ (e - 1)))) ∧
        (q = 2 * p →
          Nonempty (G p ≃+ ZMod 2 × ZMod ((p : ℕ) ^ e)) ∨
            Nonempty (G p ≃+
              (shortCurve (A : ZMod (p : ℕ)) (B : ZMod (p : ℕ))).toAffine.Point ×
                ZMod ((p : ℕ) ^ (e - 1)))) := by
  have _ : NeZero N := ⟨by omega⟩
  have hNeP (p : N.primeFactors) : NeZero ((p : ℕ) ^ N.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hEp (p : N.primeFactors) :
      (shortCurve (A : ZMod ((p : ℕ) ^ N.factorization p))
        (B : ZMod ((p : ℕ) ^ N.factorization p))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p)
  refine ⟨fun p ↦ RingPoint (shortCurve (A : ZMod ((p : ℕ) ^ N.factorization p))
      (B : ZMod ((p : ℕ) ^ N.factorization p))),
    fun p ↦ @RingPoint.instAddCommGroupRingPoint _ _
      (@instHasRankOneColumnCombinationZMod ((p : ℕ) ^ N.factorization p) (hNeP p)) _ (hEp p),
    ⟨shortCurve_zmod_primeFactors_addEquiv hN A B⟩, fun p ↦ ?_⟩
  have hpPrime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  have _ : Fact (p : ℕ).Prime := ⟨hpPrime⟩
  have he : 1 ≤ N.factorization p :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact p.2))
  have _ : (shortCurve (A : ZMod (p : ℕ)) (B : ZMod (p : ℕ))).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (p := (p : ℕ)) (e := N.factorization p) he
  have hp3 : 3 ≤ (p : ℕ) :=
    three_le_of_isElliptic_shortCurve_zmod (p := (p : ℕ)) (e := N.factorization p) he
      (A := A) (B := B)
  refine ⟨?_, fun hcop ↦ ⟨nonAnomalous_toAffine_addEquiv _ _ he A B hcop⟩,
    fun hanom ↦ anomalous_cyclic_or_split _ _ he A B hanom,
    fun h2p ↦ two_mul_prime_structure _ _ he A B h2p⟩
  by_cases hdvd : (p : ℕ) ∣
      Nat.card (shortCurve (A : ZMod (p : ℕ)) (B : ZMod (p : ℕ))).toAffine.Point
  · exact Or.inr ((prime_dvd_card_point_zmod_iff hp3 _).mp hdvd)
  · exact Or.inl (hpPrime.coprime_iff_not_dvd.mpr hdvd)

/-- Group-structure classification over `ZMod N` when every prime divisor `p ∣ N` satisfies
`7 ≤ p`: `E_{A,B}(ZMod N)` splits into non-anomalous factors `E(𝔽_p) × ZMod (p ^ (v_p(N) - 1))`
and anomalous factors `G p` each isomorphic to `ZMod (p ^ v_p(N))` or
`ZMod p × ZMod (p ^ (v_p(N) - 1))`. -/
theorem classification_zmod_of_seven_le {N : ℕ} (hN : 1 ≤ N)
    (h7 : ∀ p ∈ N.primeFactors, 7 ≤ p) (A B : ℤ)
    [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic] :
    ∃ (G : {p : ℕ // p ∈ N.primeFactors ∧
        Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p} → Type)
      (_ : ∀ p, AddCommGroup (G p)),
      @Nonempty
        (@AddEquiv
          (RingPoint (shortCurve (A : ZMod N) (B : ZMod N)))
          ((∀ p : {p : ℕ // p ∈ N.primeFactors ∧
              Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≠ p},
            (shortCurve (A : ZMod p.1) (B : ZMod p.1)).toAffine.Point ×
              ZMod (p.1 ^ (N.factorization p.1 - 1))) ×
           (∀ p : {p : ℕ // p ∈ N.primeFactors ∧
              Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p}, G p))
          (@RingPoint.instAddCommGroupRingPoint _ _
            (@instHasRankOneColumnCombinationZMod N ⟨by omega⟩) _ _).toAdd
          (@Prod.instAdd _ _
            (@Pi.instAdd _ _ fun p ↦
              let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2.1⟩
              inferInstance) _)) ∧
      ∀ p : {p : ℕ // p ∈ N.primeFactors ∧
          Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p},
        Nonempty (G p ≃+ ZMod (p.1 ^ N.factorization p.1)) ∨
          Nonempty (G p ≃+ ZMod p.1 × ZMod (p.1 ^ (N.factorization p.1 - 1))) := by
  classical
  have _ : NeZero N := ⟨by omega⟩
  have hNeP (p : N.primeFactors) : NeZero ((p : ℕ) ^ N.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hEp (p : N.primeFactors) :
      (shortCurve (A : ZMod ((p : ℕ) ^ N.factorization p))
        (B : ZMod ((p : ℕ) ^ N.factorization p))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p)
  let AnomIdx := {p : ℕ // p ∈ N.primeFactors ∧
    Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p}
  let NonAnomIdx := {p : ℕ // p ∈ N.primeFactors ∧
    Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≠ p}
  let G : AnomIdx → Type := fun p ↦
    RingPoint (shortCurve (A : ZMod (p.1 ^ N.factorization p.1))
      (B : ZMod (p.1 ^ N.factorization p.1)))
  let instG : ∀ p : AnomIdx, AddCommGroup (G p) := fun p ↦
    @RingPoint.instAddCommGroupRingPoint _ _
      (@instHasRankOneColumnCombinationZMod (p.1 ^ N.factorization p.1)
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2.1).ne_zero⟩) _
      (isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p.1))
  refine ⟨G, instG, ?_, ?_⟩
  · have _ (p : NonAnomIdx) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2.1⟩
    let _ (p : AnomIdx) : AddCommGroup (G p) := instG p
    let F : N.primeFactors → Type := fun p ↦
      RingPoint (shortCurve (A : ZMod ((p : ℕ) ^ N.factorization p))
        (B : ZMod ((p : ℕ) ^ N.factorization p)))
    let _ : ∀ p, AddCommGroup (F p) := fun p ↦
      @RingPoint.instAddCommGroupRingPoint _ _
        (@instHasRankOneColumnCombinationZMod ((p : ℕ) ^ N.factorization p) (hNeP p)) _ (hEp p)
    let eCRT : RingPoint (shortCurve (A : ZMod N) (B : ZMod N)) ≃+ ∀ p : N.primeFactors, F p :=
      shortCurve_zmod_primeFactors_addEquiv hN A B
    let eNonAt (p : NonAnomIdx) :
        F ⟨p.1, p.2.1⟩ ≃+
          ((shortCurve (A : ZMod p.1) (B : ZMod p.1)).toAffine.Point ×
            ZMod (p.1 ^ (N.factorization p.1 - 1))) :=
      have _ : (shortCurve (A : ZMod (p.1 ^ N.factorization p.1))
          (B : ZMod (p.1 ^ N.factorization p.1))).IsElliptic :=
        isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p.1)
      have he : 1 ≤ N.factorization p.1 :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact p.2.1))
      nonAnomalous_toAffine_addEquiv_of_seven_le p.1 (N.factorization p.1)
        (h7 p.1 p.2.1) he A B p.2.2
    let eCombine :
        (∀ p : N.primeFactors, F p) ≃+
          ((∀ p : NonAnomIdx,
            (shortCurve (A : ZMod p.1) (B : ZMod p.1)).toAffine.Point ×
              ZMod (p.1 ^ (N.factorization p.1 - 1))) ×
           (∀ p : AnomIdx, G p)) :=
      { toFun := fun f ↦ (fun p ↦ eNonAt p (f ⟨p.1, p.2.1⟩), fun p ↦ f ⟨p.1, p.2.1⟩)
        invFun := fun fg p ↦
          if h : Nat.card (shortCurve (A : ZMod (p : ℕ)) (B : ZMod (p : ℕ))).toAffine.Point = p
          then fg.2 ⟨p.1, p.2, h⟩
          else (eNonAt ⟨p.1, p.2, h⟩).symm (fg.1 ⟨p.1, p.2, h⟩)
        left_inv := fun f ↦ funext fun ⟨p, hp⟩ ↦ by
          by_cases h : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p
          · simp [h]
          · simp only [h, ↓reduceDIte]
            exact (eNonAt ⟨p, hp, h⟩).symm_apply_apply (f ⟨p, hp⟩)
        right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
          (funext fun ⟨p, hp, hne⟩ ↦ by
            simp only [hne, ↓reduceDIte]
            exact (eNonAt ⟨p, hp, hne⟩).apply_symm_apply (f₁ ⟨p, hp, hne⟩))
          (funext fun ⟨p, hp, heq⟩ ↦ by simp [heq])
        map_add' := fun f₁ f₂ ↦ Prod.ext
          (funext fun p ↦ map_add (eNonAt p) (f₁ ⟨p.1, p.2.1⟩) (f₂ ⟨p.1, p.2.1⟩))
          rfl }
    exact ⟨eCRT.trans eCombine⟩
  · rintro ⟨p, hp, hanom⟩
    have _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have _ : (shortCurve (A : ZMod (p ^ N.factorization p))
        (B : ZMod (p ^ N.factorization p))).IsElliptic :=
      isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N p)
    have he : 1 ≤ N.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact hp))
    exact anomalous_cyclic_or_split p (N.factorization p) he A B hanom

end ClassificationZMod

/-! ### 5. Erratum 3 counterexamples at `E_{3,5}(ZMod 25)` (`p = 5, e = 2, q = 10 ≠ 5`) -/

section Erratum3Counterexamples

/-- Ellipticity of `E_{3,5}` over `ZMod 25` (`5 ^ 2 = 25`). -/
theorem isElliptic_e35_zmod25 : (shortCurve (3 : ZMod 25) 5).IsElliptic := by
  rw [isElliptic_shortCurve_iff, paperDiscriminant_def]
  exact ⟨(ZMod.isUnit_iff_coprime 2 25).mpr (by decide),
    (by decide : -(4 * (3 : ZMod 25) ^ 3 + 27 * 5 ^ 2) = (17 : ℕ)) ▸
      (ZMod.isUnit_iff_coprime 17 25).mpr (by decide)⟩

/-- Scoped ellipticity instance for `E_{3,5}` over `ZMod 25`. -/
scoped instance instIsElliptic_e35_zmod25 : (shortCurve (3 : ZMod 25) 5).IsElliptic :=
  isElliptic_e35_zmod25

/-- Scoped ellipticity instance for `E_{3,5}` over `ZMod (5 ^ 2)` with integer-cast parameters. -/
scoped instance instIsElliptic_e35_zmod5Pow2 :
    (shortCurve ((3 : ℤ) : ZMod (5 ^ 2)) ((5 : ℤ) : ZMod (5 ^ 2))).IsElliptic := by
  simpa only [Int.cast_ofNat] using isElliptic_e35_zmod25

/-- Scoped ellipticity instance for `E_{3,5}` over `ZMod 5`. -/
scoped instance instIsElliptic_e35_zmod5 : (shortCurve (3 : ZMod 5) 5).IsElliptic := by
  simpa only [Int.cast_ofNat] using
    isElliptic_shortCurve_zmod_prime_of_pow (p := 5) (e := 2) (by decide) (A := 3) (B := 5)

/-- `E_{3,5}(𝔽_5)` has exact cardinality `10` (so `≠ 5`, yet `5 ∣ 10`). -/
theorem natCard_e35_zmod5 : Nat.card (shortCurve (3 : ZMod 5) 5).toAffine.Point = 10 := by
  rw [natCard_shortCurve_zmod_eq 5 3 5]; decide

/-- Counterexample to naive non-anomalous splitting at `p = 5`: for `E_{3,5}` over `ZMod 25`,
the curve is elliptic and `#E_{3,5}(𝔽_5) = 10 ≠ 5`, yet `E_{3,5}(ZMod 25)` is NOT isomorphic
to `E_{3,5}(ZMod 5) × ZMod 5` because `P = (1 : 3 : 1)` satisfies `10 • P = (20 : 1 : 0) ≠ 0`,
whereas every element of `E_{3,5}(ZMod 5) × ZMod 5` is killed by `10`. -/
theorem cor_structure_e35_zmod25_counterexample :
    IsEmpty (RingPoint (shortCurve (3 : ZMod 25) 5) ≃+
      RingPoint (shortCurve (3 : ZMod 5) 5) × ZMod 5) := by
  refine ⟨fun e ↦ ?_⟩
  have mkEq (x y z : ZMod 25) (h : y ^ 2 * z = x ^ 3 + 3 * x * z ^ 2 + 5 * z ^ 3) :
      (shortCurve (3 : ZMod 25) 5).toProjective.Equation ![x, y, z] := by
    rw [WeierstrassCurve.Projective.equation_iff]; simp [shortCurve_def, h]
  have hU2 (x y : ZMod 25) : Module.IsUnimodular (ZMod 25) ![x, y, 1] :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have hU1 (x z : ZMod 25) : Module.IsUnimodular (ZMod 25) ![x, 1, z] :=
    IsUnit.isUnimodular_pi (i := 1) (by simp)
  let P1 : RingPoint (shortCurve (3 : ZMod 25) 5) :=
    RingPoint.mk (hU2 1 3) (mkEq 1 3 1 (by decide))
  let P2 : RingPoint (shortCurve (3 : ZMod 25) 5) :=
    RingPoint.mk (hU2 24 24) (mkEq 24 24 1 (by decide))
  let P4 : RingPoint (shortCurve (3 : ZMod 25) 5) :=
    RingPoint.mk (hU2 11 12) (mkEq 11 12 1 (by decide))
  let P5 : RingPoint (shortCurve (3 : ZMod 25) 5) :=
    RingPoint.mk (hU1 10 0) (mkEq 10 1 0 (by decide))
  let P10 : RingPoint (shortCurve (3 : ZMod 25) 5) :=
    RingPoint.mk (hU1 20 0) (mkEq 20 1 0 (by decide))
  have h2 : 2 • P1 = P2 := by
    rw [two_nsmul]; exact ringPoint_add_via_T _ _ _ _ _ _ 16 11 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h4 : 4 • P1 = P4 := by
    rw [show 4 • P1 = 2 • P1 + 2 • P1 by module, h2]
    exact ringPoint_add_via_T _ _ _ _ _ _ 17 3 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h5 : 5 • P1 = P5 := by
    rw [show 5 • P1 = 4 • P1 + P1 by module, h4]
    exact ringPoint_add_via_T _ _ _ _ _ _ 14 9 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h10 : 10 • P1 = P10 := by
    rw [show 10 • P1 = 5 • P1 + 5 • P1 by module, h5]
    exact ringPoint_add_via_T _ _ _ _ _ _ 1 1 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h10_ne : 10 • P1 ≠ 0 := h10.symm ▸ mk_inf_ne_zero (by decide) _ _
  have hkill : ∀ y : RingPoint (shortCurve (3 : ZMod 5) 5) × ZMod 5, 10 • y = 0 := fun ⟨y₁, y₂⟩ ↦ by
    refine Prod.ext ?_ ?_
    · have hcard : Nat.card (RingPoint (shortCurve (3 : ZMod 5) 5)) = 10 := by
        rw [Nat.card_congr (RingPoint.toAffineAddEquiv (shortCurve (3 : ZMod 5) 5)).toEquiv,
          natCard_e35_zmod5]
      rw [← hcard]; exact natCard_nsmul_eq_zero y₁
    · change 10 • y₂ = 0; rw [nsmul_eq_mul, show ((10 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
  exact h10_ne (e.injective (by rw [map_nsmul, hkill, map_zero]))

/-- Affine-target version of the non-splitting counterexample at `E_{3,5}(ZMod 25)`. -/
theorem cor_structure_e35_zmod25_toAffine_counterexample :
    IsEmpty (RingPoint (shortCurve (3 : ZMod 25) 5) ≃+
      (shortCurve (3 : ZMod 5) 5).toAffine.Point × ZMod 5) :=
  ⟨fun e ↦ cor_structure_e35_zmod25_counterexample.false <|
    e.trans ((RingPoint.toAffineAddEquiv (shortCurve (3 : ZMod 5) 5)).symm.prodCongr
      (AddEquiv.refl _))⟩

/-- Counterexample to injectivity of `explicitPhi` when `p ∣ #E(𝔽_p)` and `#E(𝔽_p) ≠ p`:
at `E_{3,5}(ZMod 25)` (`#E_{3,5}(𝔽_5) = 10`), `genInfPoint 5 2 ≠ 0` has order `5`, so
`10 • genInfPoint 5 2 = 0` and `explicitPhi (genInfPoint 5 2) = 0`. -/
theorem explicitPhi_e35_zmod25_not_injective :
    ¬ Function.Injective (explicitPhi 5 2 (by decide) (by decide) 3 5) := by
  intro hinj
  let g := genInfPoint 5 2 (by decide) 3 5
  have hord : addOrderOf g = 5 := by simpa using addOrderOf_genInfPoint 5 2 (by decide) 3 5
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hord; norm_num at hord
  have h5g : 5 • g = 0 := by
    have h := addOrderOf_nsmul_eq_zero g
    rwa [hord] at h
  have hcard5 :
      Nat.card (shortCurve ((3 : ℤ) : ZMod 5) ((5 : ℤ) : ZMod 5)).toAffine.Point = 10 := by
    simpa only [Int.cast_ofNat] using natCard_e35_zmod5
  have h10g :
      Nat.card (shortCurve ((3 : ℤ) : ZMod 5) ((5 : ℤ) : ZMod 5)).toAffine.Point • g = 0 := by
    rw [hcard5, show (10 : ℕ) = 2 * 5 by norm_num, mul_comm, mul_nsmul, h5g, nsmul_zero]
  have hπg : zmodProj 5 2 (by decide) 3 5 g = 0 := by
    have hmem : g ∈ AddSubgroup.zmultiples (genInfPoint 5 2 (by decide) 3 5) :=
      AddSubgroup.mem_zmultiples _
    rw [← ker_zmodProj_eq_zmultiples 5 2 (by decide) 3 5] at hmem; exact hmem
  have hφg : explicitPhi 5 2 (by decide) (by decide) 3 5 g = 0 := by
    rw [explicitPhi_apply]
    refine Prod.ext hπg ?_
    change divPrimeZMod 5 2 (infCoordRatio 5 2 3 5 _) = 0
    rw [h10g, infCoordRatio_zero (by decide), divPrimeZMod_zero]
  exact hg_ne (hinj (hφg.trans (map_zero _).symm))

/-- Affine-target version of the `explicitPhi` non-injectivity counterexample at `ZMod 25`. -/
theorem explicitPhiToAffine_e35_zmod25_not_injective :
    ¬ Function.Injective (explicitPhiToAffine 5 2 (by decide) (by decide) 3 5) := by
  intro hinj
  apply explicitPhi_e35_zmod25_not_injective
  intro P₁ P₂ h
  apply hinj
  have _ : (shortCurve ((3 : ℤ) : ZMod 5) ((5 : ℤ) : ZMod 5)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (p := 5) (e := 2) (by decide) (A := 3) (B := 5)
  rw [explicitPhiToAffine_apply, explicitPhiToAffine_apply]
  rw [explicitPhi_apply, explicitPhi_apply] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (by rw [zmodProjToAffine_apply, zmodProjToAffine_apply, h1]) h2

end Erratum3Counterexamples

end Papers.arxiv_2010_15543
