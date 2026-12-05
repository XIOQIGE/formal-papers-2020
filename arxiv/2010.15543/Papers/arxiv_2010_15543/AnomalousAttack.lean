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

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2010_15543.InfinityGroup

import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.NormNum

/-!
# Anomalous ECDLP Isomorphism Attack

This module formalizes Section 5 of *The group structure of elliptic curves over
$\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`, Massimiliano Sala and Daniele Taufer), under
standard Lean axioms.

Given a prime $p$, an exponent $e \ge 2$, and an elliptic curve
$E = E_{A,B}(\mathbb{Z}/p^e\mathbb{Z})$ whose point group is cyclic of order $p^e$ (hence its
reduction $E_{A,B}(\mathbb{F}_p)$ is anomalous of order $p$), we construct the explicit surjective
group homomorphism $\Theta : E_{A,B}(\mathbb{Z}/p^e\mathbb{Z}) \to \mathbb{F}_p$ with kernel
$\langle (p : 1 : \mathfrak{f}(p)) \rangle$ (Proposition 24, ), induce
the discrete-logarithm isomorphism $\Theta \circ \pi^{-1} : E_{A,B}(\mathbb{F}_p) \xrightarrow{\sim}
\mathbb{F}_p$ and explicit ECDLP recovery formula (Corollary 25, ), and verify
the Hensel-lift formula, 160-bit numerical parameters, and a complete joint non-vacuity witness on
$E_{7,3}(\mathbb{Z}/13^2\mathbb{Z}) \twoheadrightarrow E_{7,3}(\mathbb{F}_{13})$ (Example 26).

## Main declarations

* `pow_pred_smul_isInfinity`, `exists_unique_pow_pred_smul_infPoint`, `thetaFun`,
  `thetaFun_eq_of_pow_pred_smul_eq_infPoint`, `thetaFun_eq_div_of_rep`, `thetaHom`,
  `thetaHom_apply`, `thetaHom_eq_div_of_rep`, `thetaHom_eq_zero_iff`,
  `ker_thetaHom_eq_zmultiples`, `thetaHom_surjective`: well-definedness, representative
  independence, homomorphism structure, kernel, and surjectivity of $\Theta$.
* `andlogEquiv`, `andlogEquiv_zmodProj`, `andlogToAffineEquiv`,
  `andlogToAffineEquiv_zmodProjToAffine`, `ecdlp_recovery`, `ecdlp_recovery_toAffine`:
  induced anomalous-curve group isomorphisms $\Theta \circ \pi^{-1}$ and discrete-logarithm
  recovery.
* `henselLiftAffine_zmodSq_of_congr`, `henselLiftAffine_zmodSq`: algebraic Hensel-lift formula
  from $E_{A,B}(\mathbb{F}_p)$ to $E_{A,B}(\mathbb{Z}/p^2\mathbb{Z})$.
* `ex26_p`, `ex26_A`, `ex26_B`, `ex26_Px`, `ex26_Py`, `ex26_Qx`, `ex26_Qy`, `ex26_ThP`,
  `ex26_ThQ`, `ex26_N`, `ex26_P_on_curve`, `ex26_Q_on_curve`, `ex26_two_Py_coprime`,
  `ex26_two_Qy_coprime`, `ex26_disc_coprime`, `ex26_dlog_congr`, `ex26_ThP_coprime`:
  arithmetic verification of the 160-bit example parameters.
* `anomalousAttack_nonvacuity_witness_13`: joint non-vacuity witness instantiating all hypotheses
  of Proposition 24 and Corollary 25 on $E_{7,3}(\mathbb{Z}/13^2\mathbb{Z}) \twoheadrightarrow
  E_{7,3}(\mathbb{F}_{13})$ with an explicit discrete-logarithm recovery.

## Source correspondence

* Proposition 24 (, `main.tex`
  lines 968–1000): `thetaFun`, `thetaHom`, `thetaHom_eq_div_of_rep`, `ker_thetaHom_eq_zmultiples`,
  `thetaHom_surjective`.
* Corollary 25 (, `main.tex` lines 1004–1014): `andlogEquiv`,
  `andlogEquiv_zmodProj`, `andlogToAffineEquiv`, `andlogToAffineEquiv_zmodProjToAffine`,
  `ecdlp_recovery`, `ecdlp_recovery_toAffine`.
* Example 26 (`main.tex` lines 1019–1057): `henselLiftAffine_zmodSq`, `ex26_P_on_curve`,
  `ex26_Q_on_curve`, `ex26_two_Py_coprime`, `ex26_two_Qy_coprime`, `ex26_disc_coprime`,
  `ex26_dlog_congr`, `ex26_ThP_coprime`, `anomalousAttack_nonvacuity_witness_13`.
-/

public section

namespace Papers.arxiv_2010_15543

/-! ### 1. Proposition 24: The homomorphism `Θ : E_{A,B}(ZMod (p^e)) →+ ZMod p` -/

section HomomorphismTheta

private lemma pow_e_eq_zero_zmodPow (p e : ℕ) : ((p : ZMod (p ^ e)) ^ e) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma pow_dvd_zmodPow_iff_val {p e t : ℕ} [Fact p.Prime] (ht : t ≤ e) (X : ZMod (p ^ e)) :
    (p : ZMod (p ^ e)) ^ t ∣ X ↔ p ^ t ∣ X.val := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy : ((p : ZMod (p ^ e)) ^ t * y).val = (p ^ t * y.val) % (p ^ e) := by
      have hcast : (p : ZMod (p ^ e)) ^ t * y = ((p ^ t * y.val : ℕ) : ZMod (p ^ e)) := by
        rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
    rw [hy, Nat.dvd_mod_iff (pow_dvd_pow p ht)]
    exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ e)), ?_⟩
    rw [← ZMod.natCast_zmod_val X, hq, Nat.cast_mul, Nat.cast_pow]

private lemma pow_pred_dvd_val_of_le_zmodVal {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    {X : ZMod (p ^ e)} (hX : e - 1 ≤ zmodVal p e X) :
    p ^ (e - 1) ∣ X.val :=
  (pow_dvd_zmodPow_iff_val (by omega) X).mp ((pow_dvd_iff_le_zmodVal (by omega) X).mpr hX)

private lemma divPowPred_add {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    {X₁ X₂ : ZMod (p ^ e)} (h₁ : p ^ (e - 1) ∣ X₁.val) (h₂ : p ^ (e - 1) ∣ X₂.val) :
    (((X₁ + X₂).val / p ^ (e - 1) : ℕ) : ZMod p) =
      ((X₁.val / p ^ (e - 1) : ℕ) : ZMod p) + ((X₂.val / p ^ (e - 1) : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpow_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hsum : (X₁ + X₂).val = p ^ (e - 1) * ((a + b) % p) := by
    rw [ZMod.val_add, ha, hb, ← mul_add, hpe, Nat.mul_mod_mul_left]
  rw [hsum, ha, hb, Nat.mul_div_cancel_left _ hpow_pos, Nat.mul_div_cancel_left _ hpow_pos,
    Nat.mul_div_cancel_left _ hpow_pos, ZMod.natCast_mod, Nat.cast_add]

private lemma divPowPred_eq_zero_iff {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    {X : ZMod (p ^ e)} (hX : p ^ (e - 1) ∣ X.val) :
    (((X.val / p ^ (e - 1) : ℕ) : ZMod p) = 0) ↔ X = 0 := by
  have hp : p.Prime := Fact.out
  have hpow_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  obtain ⟨a, ha⟩ := hX
  have ha_lt : a < p := by
    have hlt : p ^ (e - 1) * a < p ^ (e - 1) * p := by
      rw [← ha, ← hpe]
      exact X.val_lt
    exact (Nat.mul_lt_mul_left hpow_pos).mp hlt
  rw [ha, Nat.mul_div_cancel_left _ hpow_pos, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdvd
    have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd ha_lt
    have hX0 : X.val = 0 := by rw [ha, ha0, mul_zero]
    exact (ZMod.val_eq_zero X).mp hX0
  · rintro rfl
    have h0 : p ^ (e - 1) * a = 0 := by rw [← ha, ZMod.val_zero]
    have ha0 : a = 0 := (mul_eq_zero.mp h0).resolve_left hpow_pos.ne'
    rw [ha0]
    exact dvd_zero p

private lemma natCard_base_eq_prime {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    Nat.card (RingPoint (shortCurve (A : ZMod p) (B : ZMod p))) = p := by
  have hp : p.Prime := Fact.out
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (by omega : 1 ≤ e)
  have hmul := natCard_ringPoint_zmodPow p e (by omega : 1 ≤ e) A B
  rw [hcard] at hmul
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  rw [hpe] at hmul
  have haff : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p :=
    (Nat.mul_right_inj (pow_pos hp.pos (e - 1)).ne').mp hmul.symm
  rw [Nat.card_congr (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv]
  exact haff

private lemma infPoint_add_exact {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    {X₁ X₂ : ZMod (p ^ e)} (hX₁ : (p : ZMod (p ^ e)) ∣ X₁) (hX₂ : (p : ZMod (p ^ e)) ∣ X₂)
    (hv₁ : e - 1 ≤ zmodVal p e X₁) (hv₂ : e - 1 ≤ zmodVal p e X₂) :
    infPoint p e (by omega) A B X₁ hX₁ + infPoint p e (by omega) A B X₂ hX₂ =
      infPoint p e (by omega) A B (X₁ + X₂) (dvd_add hX₁ hX₂) := by
  obtain ⟨X₃, hX₃, hadd, hcong⟩ :=
    infPoint_add_congr (p := p) (e := e) (by omega) (A := A) (B := B) hX₁ hX₂
  have hle : e ≤ 5 * min (zmodVal p e X₁) (zmodVal p e X₂) := by
    have : e - 1 ≤ min (zmodVal p e X₁) (zmodVal p e X₂) := le_min hv₁ hv₂
    omega
  have hzero : (p : ZMod (p ^ e)) ^ (5 * min (zmodVal p e X₁) (zmodVal p e X₂)) = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, pow_e_eq_zero_zmodPow, zero_mul]
  rw [hzero, zero_dvd_iff, sub_eq_zero] at hcong
  subst hcong
  exact hadd

private lemma nsmul_infPoint_exact {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (m : ℕ) {X : ZMod (p ^ e)} (hX : (p : ZMod (p ^ e)) ∣ X)
    (hv : e - 1 ≤ zmodVal p e X) :
    m • infPoint p e (by omega) A B X hX =
      infPoint p e (by omega) A B ((m : ZMod (p ^ e)) * X) (dvd_mul_of_dvd_right hX _) := by
  obtain ⟨X', hX', hmul, hcong⟩ :=
    nsmul_infPoint_congr (p := p) (e := e) (by omega) (A := A) (B := B) m hX
  have hle : e ≤ 5 * zmodVal p e X := by omega
  have hzero : (p : ZMod (p ^ e)) ^ (5 * zmodVal p e X) = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, pow_e_eq_zero_zmodPow, zero_mul]
  rw [hzero, zero_dvd_iff, sub_eq_zero] at hcong
  subst hcong
  exact hmul

/-- For an elliptic curve of order `p ^ e` over `ZMod (p ^ e)` (`2 ≤ e`), `p ^ (e - 1) • P` always
lies in the infinity subgroup `E^∞`. -/
theorem pow_pred_smul_isInfinity {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    (p ^ (e - 1) • P).IsInfinity := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (by omega : 1 ≤ e)
  rw [isInfinity_zmodPow_iff_mem_ker (by omega : 1 ≤ e)]
  change zmodProj p e (by omega) A B (p ^ (e - 1) • P) = 0
  rw [map_nsmul]
  have hbase : Nat.card (RingPoint (shortCurve (A : ZMod p) (B : ZMod p))) = p :=
    natCard_base_eq_prime he hcard
  have hFin : Finite (RingPoint (shortCurve (A : ZMod p) (B : ZMod p))) := inferInstance
  have := Fintype.ofFinite (RingPoint (shortCurve (A : ZMod p) (B : ZMod p)))
  have hord : addOrderOf (zmodProj p e (by omega) A B P) ∣ p := by
    have hd := addOrderOf_dvd_card (x := zmodProj p e (by omega) A B P)
    rwa [← Nat.card_eq_fintype_card, hbase] at hd
  have hp_dvd : p ∣ p ^ (e - 1) := dvd_pow_self p (by omega : e - 1 ≠ 0)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hord.trans hp_dvd)

/-- For an elliptic curve of order `p ^ e` over `ZMod (p ^ e)` (`2 ≤ e`), every point `P`
satisfies `p ^ (e - 1) • P = (X : 1 : infPoly(X))` for a unique `X ∈ ZMod (p ^ e)` with
`e - 1 ≤ zmodVal p e X`. -/
theorem exists_unique_pow_pred_smul_infPoint {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    ∃! X : ZMod (p ^ e), ∃ hX : (p : ZMod (p ^ e)) ∣ X,
      p ^ (e - 1) • P = infPoint p e (by omega) A B X hX ∧ e - 1 ≤ zmodVal p e X := by
  have hp : p.Prime := Fact.out
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (by omega : 1 ≤ e)
  have hinf : (p ^ (e - 1) • P).IsInfinity := pow_pred_smul_isInfinity he hcard P
  have hmem : p ^ (e - 1) • P ∈ AddSubgroup.zmultiples (genInfPoint p e (by omega) A B) := by
    rw [← ker_zmodProj_eq_zmultiples p e (by omega) A B]
    exact (isInfinity_zmodPow_iff_mem_ker (by omega) _).mp hinf
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hptors : p • (p ^ (e - 1) • P) = 0 := by
    rw [← mul_nsmul, show p ^ (e - 1) * p = p ^ e by
      conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ]]
    have := Fintype.ofFinite (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))
    have hord : addOrderOf P ∣ p ^ e := by
      have hd := addOrderOf_dvd_card (x := P)
      rwa [← Nat.card_eq_fintype_card, hcard] at hd
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hord
  have hk_zero : ((p : ℤ) * k) • genInfPoint p e (by omega) A B = 0 := by
    rw [mul_zsmul, hk, natCast_zsmul, hptors]
  have hord_gen : addOrderOf (genInfPoint p e (by omega) A B) = p ^ (e - 1) :=
    addOrderOf_genInfPoint p e (by omega) A B
  have hdvd_pk : ((p ^ (e - 1) : ℕ) : ℤ) ∣ (p : ℤ) * k := by
    rw [← hord_gen]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk_zero
  have hdvd_k : ((p ^ (e - 2) : ℕ) : ℤ) ∣ k := by
    have hpe1 : ((p ^ (e - 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (e - 2) : ℕ) : ℤ) := by
      have : p ^ (e - 1) = p * p ^ (e - 2) := by
        conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']
      exact_mod_cast this
    rw [hpe1] at hdvd_pk
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdvd_pk
  obtain ⟨q, rfl⟩ := hdvd_k
  set m : ℕ := Int.toNat (q % (p : ℤ))
  have hm_eq : (m : ℤ) ≡ q [ZMOD (p : ℤ)] := by
    have hnonneg : 0 ≤ q % (p : ℤ) := Int.emod_nonneg q (by exact_mod_cast hp.ne_zero)
    change ((Int.toNat (q % (p : ℤ)) : ℤ) % (p : ℤ)) = q % (p : ℤ)
    rw [Int.toNat_of_nonneg hnonneg, Int.emod_emod]
  have hpe_smul : p ^ (e - 1) • P = m • (p ^ (e - 2) • genInfPoint p e (by omega) A B) := by
    rw [← hk]
    have hdiff : (p : ℤ) ∣ (q - (m : ℤ)) :=
      Int.modEq_iff_dvd.mp hm_eq
    obtain ⟨t, ht⟩ := hdiff
    have hq_eq : q = (m : ℤ) + (p : ℤ) * t := by omega
    rw [hq_eq, mul_add, add_zsmul]
    have hkill : (((p ^ (e - 2) : ℕ) : ℤ) * ((p : ℤ) * t)) •
        genInfPoint p e (by omega) A B = 0 := by
      have hrew : ((p ^ (e - 2) : ℕ) : ℤ) * ((p : ℤ) * t) =
          t * ((p ^ (e - 1) : ℕ) : ℤ) := by
        have : p ^ (e - 1) = p ^ (e - 2) * p := by
          conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
        have hcast : ((p ^ (e - 1) : ℕ) : ℤ) = ((p ^ (e - 2) : ℕ) : ℤ) * (p : ℤ) := by
          exact_mod_cast this
        rw [hcast]
        ring
      rw [hrew, mul_zsmul, natCast_zsmul, ← hord_gen, addOrderOf_nsmul_eq_zero, zsmul_zero]
    rw [hkill, add_zero, mul_comm, mul_zsmul, natCast_zsmul, natCast_zsmul]
  obtain ⟨X₁, hX₁, hgen_eq, hval₁⟩ :=
    pow_smul_genInfPoint (p := p) (e := e) (by omega) (A := A) (B := B) (ε := e - 2) (by omega)
  have hval₁' : zmodVal p e X₁ = e - 1 := by omega
  have hpoint_eq : p ^ (e - 1) • P =
      infPoint p e (by omega) A B ((m : ZMod (p ^ e)) * X₁) (dvd_mul_of_dvd_right hX₁ _) := by
    rw [hpe_smul, hgen_eq, nsmul_infPoint_exact he m hX₁ (by omega)]
  have hval_mul : e - 1 ≤ zmodVal p e ((m : ZMod (p ^ e)) * X₁) := by
    refine (pow_dvd_iff_le_zmodVal (by omega) _).mp ?_
    exact dvd_mul_of_dvd_right ((pow_dvd_iff_le_zmodVal (by omega) X₁).mpr (by omega)) _
  refine ⟨(m : ZMod (p ^ e)) * X₁, ⟨dvd_mul_of_dvd_right hX₁ _, hpoint_eq, hval_mul⟩, ?_⟩
  rintro X' ⟨hX', hEq', _⟩
  have heq_inf : infPoint p e (by omega) A B X' hX' =
      infPoint p e (by omega) A B ((m : ZMod (p ^ e)) * X₁) (dvd_mul_of_dvd_right hX₁ _) :=
    hEq'.symm.trans hpoint_eq
  exact (infPoint_inj hX' (dvd_mul_of_dvd_right hX₁ _)).mp heq_inf

/-- Underlying function of the map `Θ : E_{A,B}(ZMod (p ^ e)) → ZMod p`: given `P`, write
`p ^ (e - 1) • P = (X : 1 : infPoly(X))` with `e - 1 ≤ zmodVal p e X`, and return
`(X.val / p ^ (e - 1) : ZMod p)`. -/
noncomputable def thetaFun (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) : ZMod p :=
  (((exists_unique_pow_pred_smul_infPoint he hcard P).choose.val / p ^ (e - 1) : ℕ) : ZMod p)

/-- Evaluating `thetaFun` on a point `P` whose multiple `p ^ (e - 1) • P` is explicitly given as
`infPoint p e _ A B X hX`. -/
theorem thetaFun_eq_of_pow_pred_smul_eq_infPoint {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    {P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))}
    {X : ZMod (p ^ e)} (hX : (p : ZMod (p ^ e)) ∣ X)
    (hP : p ^ (e - 1) • P = infPoint p e (by omega) A B X hX) :
    p ^ (e - 1) ∣ X.val ∧
      thetaFun p e he A B hcard P = ((X.val / p ^ (e - 1) : ℕ) : ZMod p) := by
  have hex := exists_unique_pow_pred_smul_infPoint he hcard P
  set X₀ := hex.choose
  obtain ⟨hX₀, hEq₀, hval₀⟩ := hex.choose_spec.1
  have hXeq : X = X₀ := (infPoint_inj hX hX₀).mp (hP.symm.trans hEq₀)
  subst hXeq
  refine ⟨pow_pred_dvd_val_of_le_zmodVal he hval₀, rfl⟩

/-- Representative-independence of `thetaFun`: for any projective representative `v = (X : Y : Z)`
of `p ^ (e - 1) • P`, `Y` is a unit in `ZMod (p ^ e)`, `p ^ (e - 1)` divides `(X * Y⁻¹).val`,
and `thetaFun ... P = ((X * Y⁻¹).val / p ^ (e - 1) : ZMod p)`. -/
theorem thetaFun_eq_div_of_rep {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    {P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))}
    {v : Fin 3 → ZMod (p ^ e)} (hv : Module.IsUnimodular (ZMod (p ^ e)) v)
    (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation v)
    (hrep : RingPoint.mk hv heq = p ^ (e - 1) • P) :
    IsUnit (v 1) ∧ p ^ (e - 1) ∣ (v 0 * (v 1)⁻¹).val ∧
      thetaFun p e he A B hcard P = (((v 0 * (v 1)⁻¹).val / p ^ (e - 1) : ℕ) : ZMod p) := by
  have hex := exists_unique_pow_pred_smul_infPoint he hcard P
  set X₀ := hex.choose
  obtain ⟨hX₀, hEq₀, hval₀⟩ := hex.choose_spec.1
  have hmk : RingPoint.mk hv heq = infPoint p e (by omega) A B X₀ hX₀ := hrep.trans hEq₀
  rw [infPoint_def, RingPoint.mk_eq_mk_iff] at hmk
  obtain ⟨u, hu⟩ := hmk
  have hu0 : (u : ZMod (p ^ e)) * X₀ = v 0 := by
    have := congrFun hu 0
    simpa [Units.smul_def] using this
  have hu1 : (u : ZMod (p ^ e)) = v 1 := by
    have := congrFun hu 1
    simpa [Units.smul_def] using this
  have hv1_unit : IsUnit (v 1) := hu1 ▸ Units.isUnit u
  have hmul_inv : v 1 * (v 1)⁻¹ = 1 := ZMod.mul_inv_of_unit (v 1) hv1_unit
  have hratio : v 0 * (v 1)⁻¹ = X₀ := by
    calc v 0 * (v 1)⁻¹ = (v 1 * X₀) * (v 1)⁻¹ := by rw [← hu1, hu0]
      _ = X₀ * (v 1 * (v 1)⁻¹) := by ring
      _ = X₀ := by rw [hmul_inv, mul_one]
  refine ⟨hv1_unit, ?_, ?_⟩
  · rw [hratio]
    exact pow_pred_dvd_val_of_le_zmodVal he hval₀
  · rw [hratio]
    exact (thetaFun_eq_of_pow_pred_smul_eq_infPoint he hcard hX₀ hEq₀).2

private lemma thetaFun_zero {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    thetaFun p e he A B hcard 0 = 0 := by
  have h0 : p ^ (e - 1) • (0 : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) =
      infPoint p e (by omega) A B 0 (dvd_zero _) := by
    simp
  rw [(thetaFun_eq_of_pow_pred_smul_eq_infPoint he hcard (dvd_zero _) h0).2]
  simp

private lemma thetaFun_add {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P Q : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    thetaFun p e he A B hcard (P + Q) =
      thetaFun p e he A B hcard P + thetaFun p e he A B hcard Q := by
  have hP := exists_unique_pow_pred_smul_infPoint he hcard P
  have hQ := exists_unique_pow_pred_smul_infPoint he hcard Q
  set X₁ := hP.choose
  set X₂ := hQ.choose
  obtain ⟨hX₁, hEq₁, hv₁⟩ := hP.choose_spec.1
  obtain ⟨hX₂, hEq₂, hv₂⟩ := hQ.choose_spec.1
  have hPQ : p ^ (e - 1) • (P + Q) =
      infPoint p e (by omega) A B (X₁ + X₂) (dvd_add hX₁ hX₂) := by
    rw [nsmul_add, hEq₁, hEq₂, infPoint_add_exact he hX₁ hX₂ hv₁ hv₂]
  rw [(thetaFun_eq_of_pow_pred_smul_eq_infPoint he hcard (dvd_add hX₁ hX₂) hPQ).2,
    (thetaFun_eq_of_pow_pred_smul_eq_infPoint he hcard hX₁ hEq₁).2,
    (thetaFun_eq_of_pow_pred_smul_eq_infPoint he hcard hX₂ hEq₂).2]
  exact divPowPred_add he
    (pow_pred_dvd_val_of_le_zmodVal he hv₁)
    (pow_pred_dvd_val_of_le_zmodVal he hv₂)

/-- For a prime `p`, `2 ≤ e`, and an elliptic curve `E_{A,B}(ZMod (p ^ e))` whose point group is
cyclic of order `p ^ e`, `Θ(P) = (1 / p ^ (e - 1)) * ((p ^ (e - 1) • P)_x / (p ^ (e - 1) • P)_y)`
is a well-defined group homomorphism `E_{A,B}(ZMod (p ^ e)) →+ ZMod p`. -/
noncomputable def thetaHom (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (_hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))) →+ ZMod p where
  toFun := thetaFun p e he A B hcard
  map_zero' := thetaFun_zero he hcard
  map_add' := thetaFun_add he hcard

@[simp]
theorem thetaHom_apply (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    thetaHom p e he A B hcyc hcard P = thetaFun p e he A B hcard P := by rfl

/-- Representative-independence of `thetaHom`: for any projective representative `(X : Y : Z)` of
`p ^ (e - 1) • P`, `Y` is a unit, `p ^ (e - 1) ∣ (X * Y⁻¹).val`, and
`thetaHom ... P = ((X * Y⁻¹).val / p ^ (e - 1) : ZMod p)`. -/
theorem thetaHom_eq_div_of_rep {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    {P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))}
    {v : Fin 3 → ZMod (p ^ e)} (hv : Module.IsUnimodular (ZMod (p ^ e)) v)
    (heq : (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).toProjective.Equation v)
    (hrep : RingPoint.mk hv heq = p ^ (e - 1) • P) :
    IsUnit (v 1) ∧ p ^ (e - 1) ∣ (v 0 * (v 1)⁻¹).val ∧
      thetaHom p e he A B hcyc hcard P =
        (((v 0 * (v 1)⁻¹).val / p ^ (e - 1) : ℕ) : ZMod p) :=
  thetaFun_eq_div_of_rep he hcard hv heq hrep

/-- `thetaHom ... P = 0` if and only if `p ^ (e - 1) • P = 0`. -/
theorem thetaHom_eq_zero_iff {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    thetaHom p e he A B hcyc hcard P = 0 ↔ p ^ (e - 1) • P = 0 := by
  have hex := exists_unique_pow_pred_smul_infPoint he hcard P
  set X₀ := hex.choose
  obtain ⟨hX₀, hEq₀, hv₀⟩ := hex.choose_spec.1
  rw [thetaHom_apply, (thetaFun_eq_of_pow_pred_smul_eq_infPoint he hcard hX₀ hEq₀).2,
    divPowPred_eq_zero_iff he (pow_pred_dvd_val_of_le_zmodVal he hv₀)]
  constructor
  · intro h0
    have hinf : infPoint p e (by omega) A B X₀ hX₀ = infPoint p e (by omega) A B 0 (dvd_zero _) :=
      (infPoint_inj hX₀ (dvd_zero _)).mpr h0
    rw [hEq₀, hinf, infPoint_zero]
  · intro h0
    rw [hEq₀, ← infPoint_zero p e (by omega) A B, infPoint_inj] at h0
    exact h0

/-- When `E_{A,B}(ZMod (p ^ e))` is cyclic of order `p ^ e` (`2 ≤ e`), the kernel of `Θ` is
the cyclic infinity subgroup `⟨(p : 1 : infPoly(p))⟩`. -/
theorem ker_thetaHom_eq_zmultiples (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    (thetaHom p e he A B hcyc hcard).ker =
      AddSubgroup.zmultiples (genInfPoint p e (by omega) A B) := by
  have hp : p.Prime := Fact.out
  have hle : AddSubgroup.zmultiples (genInfPoint p e (by omega) A B) ≤
      (thetaHom p e he A B hcyc hcard).ker := by
    refine AddSubgroup.zmultiples_le.mpr ?_
    change thetaHom p e he A B hcyc hcard (genInfPoint p e (by omega) A B) = 0
    rw [thetaHom_eq_zero_iff, ← addOrderOf_genInfPoint p e (by omega) A B]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨G, hG⟩ := hcyc.exists_generator
  have hG_top : AddSubgroup.zmultiples G = ⊤ := by
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact hG x
  have hord_G : addOrderOf G = p ^ e := by
    rw [← Nat.card_zmultiples, hG_top, Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard]
  have hker_eq_pG : (thetaHom p e he A B hcyc hcard).ker = AddSubgroup.zmultiples (p • G) := by
    ext P
    change thetaHom p e he A B hcyc hcard P = 0 ↔ P ∈ AddSubgroup.zmultiples (p • G)
    rw [thetaHom_eq_zero_iff]
    constructor
    · intro h0
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hG P)
      have hmz : ((p ^ (e - 1) : ℕ) * m : ℤ) • G = 0 := by
        rw [mul_zsmul, natCast_zsmul]
        exact h0
      have hdvd : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (e - 1) : ℕ) : ℤ) * m := by
        rw [← hord_G]
        exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hmz
      have hpe : ((p ^ e : ℕ) : ℤ) = ((p ^ (e - 1) : ℕ) : ℤ) * (p : ℤ) := by
        have : p ^ e = p ^ (e - 1) * p := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        exact_mod_cast this
      rw [hpe] at hdvd
      have hpm : (p : ℤ) ∣ m :=
        (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hp.pos (e - 1)).ne' :
          ((p ^ (e - 1) : ℕ) : ℤ) ≠ 0)).mp hdvd
      obtain ⟨k, rfl⟩ := hpm
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
      rw [← natCast_zsmul, mul_comm, mul_zsmul]
    · intro hmem
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul]
      have hrew : ((p ^ (e - 1) : ℕ) : ℤ) * k * (p : ℤ) =
          k * ((p ^ e : ℕ) : ℤ) := by
        have : p ^ e = p ^ (e - 1) * p := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        have hcast : ((p ^ e : ℕ) : ℤ) = ((p ^ (e - 1) : ℕ) : ℤ) * (p : ℤ) := by
          exact_mod_cast this
        rw [hcast]
        ring
      have hpeG : p ^ e • G = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hord_G)
      rw [hrew, mul_zsmul, natCast_zsmul, hpeG, zsmul_zero]
  have hord_pG : addOrderOf (p • G) = p ^ (e - 1) := by
    rw [addOrderOf_nsmul' G hp.ne_zero, hord_G]
    have hg : Nat.gcd (p ^ e) p = p := Nat.gcd_eq_right (dvd_pow_self p (by omega : e ≠ 0))
    rw [hg]
    have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    rw [hpe, Nat.mul_div_cancel _ hp.pos]
  have hcard_ker : Nat.card (thetaHom p e he A B hcyc hcard).ker = p ^ (e - 1) := by
    rw [hker_eq_pG, Nat.card_zmultiples, hord_pG]
  have hcard_zmult : Nat.card (AddSubgroup.zmultiples (genInfPoint p e (by omega) A B)) =
      p ^ (e - 1) := by
    rw [Nat.card_zmultiples, addOrderOf_genInfPoint]
  have hsub : (AddSubgroup.zmultiples (genInfPoint p e (by omega) A B) :
      Set (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))) ⊆
      ((thetaHom p e he A B hcyc hcard).ker :
        Set (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))) := hle
  have hfin : ((thetaHom p e he A B hcyc hcard).ker :
      Set (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))).Finite :=
    Set.toFinite _
  have heq_set : (AddSubgroup.zmultiples (genInfPoint p e (by omega) A B) :
      Set (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))) =
      ((thetaHom p e he A B hcyc hcard).ker :
        Set (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))))) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (thetaHom p e he A B hcyc hcard).ker ≤
      Nat.card (AddSubgroup.zmultiples (genInfPoint p e (by omega) A B))
    rw [hcard_ker, hcard_zmult]
  exact SetLike.coe_injective heq_set.symm

/-- When `E_{A,B}(ZMod (p ^ e))` is cyclic of order `p ^ e` (`2 ≤ e`),
`Θ : E_{A,B}(ZMod (p ^ e)) →+ ZMod p` is surjective. -/
theorem thetaHom_surjective (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    Function.Surjective (thetaHom p e he A B hcyc hcard) := by
  have hp : p.Prime := Fact.out
  obtain ⟨G, hG⟩ := hcyc.exists_generator
  have hG_top : AddSubgroup.zmultiples G = ⊤ := by
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact hG x
  have hord_G : addOrderOf G = p ^ e := by
    rw [← Nat.card_zmultiples, hG_top, Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard]
  have hG_ne : thetaHom p e he A B hcyc hcard G ≠ 0 := by
    intro h0
    have hsmul : p ^ (e - 1) • G = 0 := (thetaHom_eq_zero_iff he hcyc hcard G).mp h0
    have hdvd : p ^ e ∣ p ^ (e - 1) := by
      rw [← hord_G]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    exact not_le_of_gt hlt (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  intro y
  refine ⟨((y * (thetaHom p e he A B hcyc hcard G)⁻¹).val : ℕ) • G, ?_⟩
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hG_ne, mul_one]

end HomomorphismTheta

/-! ### 2. Corollary 25: Anomalous ECDLP isomorphism attack and discrete-log recovery -/

section AnomalousIsomorphismAttack

/-- The induced isomorphism `Θ ∘ π⁻¹ : E_{A,B}(ZMod p) ≃+ ZMod p` obtained by composing the
first-isomorphism-theorem identifications for `π = zmodProj` and `Θ = thetaHom`. -/
noncomputable def andlogEquiv (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    [(shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    RingPoint (shortCurve (A : ZMod p) (B : ZMod p)) ≃+ ZMod p := by
  let eProj := QuotientAddGroup.quotientKerEquivOfSurjective
    (zmodProj p e (by omega) A B) (zmodProj_surjective (by omega))
  let eTheta := QuotientAddGroup.quotientKerEquivOfSurjective
    (thetaHom p e he A B hcyc hcard) (thetaHom_surjective p e he A B hcyc hcard)
  have hker : (zmodProj p e (by omega) A B).ker = (thetaHom p e he A B hcyc hcard).ker := by
    rw [ker_zmodProj_eq_zmultiples p e (by omega) A B, ker_thetaHom_eq_zmultiples]
  exact eProj.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hker).trans eTheta)

/-- The anomalous isomorphism `andlogEquiv` satisfies `(Θ ∘ π⁻¹)(π(P)) = Θ(P)`. -/
@[simp]
theorem andlogEquiv_zmodProj (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    [(shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    andlogEquiv p e he A B hcyc hcard (zmodProj p e (by omega) A B P) =
      thetaHom p e he A B hcyc hcard P := by
  have hker : (zmodProj p e (by omega) A B).ker = (thetaHom p e he A B hcyc hcard).ker := by
    rw [ker_zmodProj_eq_zmultiples p e (by omega) A B, ker_thetaHom_eq_zmultiples]
  let eProj := QuotientAddGroup.quotientKerEquivOfSurjective
    (zmodProj p e (by omega) A B) (zmodProj_surjective (by omega))
  have hsymm : eProj.symm (zmodProj p e (by omega) A B P) = QuotientAddGroup.mk P := by
    apply eProj.injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  change QuotientAddGroup.quotientKerEquivOfSurjective
      (thetaHom p e he A B hcyc hcard) (thetaHom_surjective p e he A B hcyc hcard)
      (QuotientAddGroup.quotientAddEquivOfEq hker
        (eProj.symm (zmodProj p e (by omega) A B P))) =
      thetaHom p e he A B hcyc hcard P
  rw [hsymm]
  rfl

/-- The induced anomalous-curve isomorphism `(shortCurve A B).toAffine.Point ≃+ ZMod p` over
`ZMod p`. -/
noncomputable def andlogToAffineEquiv (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e) :
    (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ≃+ ZMod p := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (by omega : 1 ≤ e)
  exact (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).symm.trans
    (andlogEquiv p e he A B hcyc hcard)

/-- `andlogToAffineEquiv` composed with `zmodProjToAffine` equals `thetaHom`. -/
@[simp]
theorem andlogToAffineEquiv_zmodProjToAffine (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    (P : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) :
    andlogToAffineEquiv p e he A B hcyc hcard (zmodProjToAffine p e (by omega) A B P) =
      thetaHom p e he A B hcyc hcard P := by
  have : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (by omega : 1 ≤ e)
  change andlogEquiv p e he A B hcyc hcard
      ((RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).symm
        (zmodProjToAffine p e (by omega) A B P)) = thetaHom p e he A B hcyc hcard P
  rw [zmodProjToAffine_apply, AddEquiv.symm_apply_apply, andlogEquiv_zmodProj]

/-- **Explicit ECDLP recovery on `RingPoint E_{A,B}(ZMod p)`:** For any nonzero base point `P`
and target `Q` on `E_{A,B}(ZMod p)`, and ANY lifts `P_up, Q_up` on `E_{A,B}(ZMod (p ^ e))`,
we have `Θ(P_up) ≠ 0`, `n • P = Q ↔ (n : ZMod p) = Θ(Q_up) / Θ(P_up)` (both for `n : ℕ` and
`m : ℤ`), and `(Θ(Q_up) / Θ(P_up)).val • P = Q`. -/
theorem ecdlp_recovery {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    [(shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    {P Q : RingPoint (shortCurve (A : ZMod p) (B : ZMod p))} (hP : P ≠ 0)
    {P_up Q_up : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))}
    (hP_up : zmodProj p e (by omega) A B P_up = P)
    (hQ_up : zmodProj p e (by omega) A B Q_up = Q) :
    thetaHom p e he A B hcyc hcard P_up ≠ 0 ∧
      (∀ n : ℕ, n • P = Q ↔
        (n : ZMod p) =
          thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up) ∧
      (∀ m : ℤ, m • P = Q ↔
        (m : ZMod p) =
          thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up) ∧
      (thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up).val • P = Q := by
  let eIso := andlogEquiv p e he A B hcyc hcard
  have hThP : eIso P = thetaHom p e he A B hcyc hcard P_up := by
    rw [← hP_up, andlogEquiv_zmodProj]
  have hThQ : eIso Q = thetaHom p e he A B hcyc hcard Q_up := by
    rw [← hQ_up, andlogEquiv_zmodProj]
  have hPne : thetaHom p e he A B hcyc hcard P_up ≠ 0 := by
    rw [← hThP]
    exact fun h0 ↦ hP ((map_eq_zero_iff eIso eIso.injective).mp h0)
  have hnat : ∀ n : ℕ, n • P = Q ↔
      (n : ZMod p) =
        thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up := by
    intro n
    rw [← eIso.injective.eq_iff, map_nsmul, nsmul_eq_mul, hThP, hThQ, eq_div_iff hPne]
  have hint : ∀ m : ℤ, m • P = Q ↔
      (m : ZMod p) =
        thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up := by
    intro m
    rw [← eIso.injective.eq_iff, map_zsmul, zsmul_eq_mul, hThP, hThQ, eq_div_iff hPne]
  refine ⟨hPne, hnat, hint, ?_⟩
  exact (hnat _).mpr (ZMod.natCast_zmod_val _)

/-- **Explicit ECDLP recovery on Mathlib's `(shortCurve A B).toAffine.Point`:** Same discrete-log
recovery formula directly on affine points over `ZMod p`. -/
theorem ecdlp_recovery_toAffine {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hcyc : IsAddCyclic (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))
    (hcard : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) = p ^ e)
    {P Q : (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point} (hP : P ≠ 0)
    {P_up Q_up : RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))}
    (hP_up : zmodProjToAffine p e (by omega) A B P_up = P)
    (hQ_up : zmodProjToAffine p e (by omega) A B Q_up = Q) :
    thetaHom p e he A B hcyc hcard P_up ≠ 0 ∧
      (∀ n : ℕ, n • P = Q ↔
        (n : ZMod p) =
          thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up) ∧
      (∀ m : ℤ, m • P = Q ↔
        (m : ZMod p) =
          thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up) ∧
      (thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up).val • P = Q := by
  let eIso := andlogToAffineEquiv p e he A B hcyc hcard
  have hThP : eIso P = thetaHom p e he A B hcyc hcard P_up := by
    rw [← hP_up, andlogToAffineEquiv_zmodProjToAffine]
  have hThQ : eIso Q = thetaHom p e he A B hcyc hcard Q_up := by
    rw [← hQ_up, andlogToAffineEquiv_zmodProjToAffine]
  have hPne : thetaHom p e he A B hcyc hcard P_up ≠ 0 := by
    rw [← hThP]
    exact fun h0 ↦ hP ((map_eq_zero_iff eIso eIso.injective).mp h0)
  have hnat : ∀ n : ℕ, n • P = Q ↔
      (n : ZMod p) =
        thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up := by
    intro n
    rw [← eIso.injective.eq_iff, map_nsmul, nsmul_eq_mul, hThP, hThQ, eq_div_iff hPne]
  have hint : ∀ m : ℤ, m • P = Q ↔
      (m : ZMod p) =
        thetaHom p e he A B hcyc hcard Q_up / thetaHom p e he A B hcyc hcard P_up := by
    intro m
    rw [← eIso.injective.eq_iff, map_zsmul, zsmul_eq_mul, hThP, hThQ, eq_div_iff hPne]
  refine ⟨hPne, hnat, hint, ?_⟩
  exact (hnat _).mpr (ZMod.natCast_zmod_val _)

end AnomalousIsomorphismAttack

/-! ### 3. Example 26: Hensel-lift formula, 160-bit check, and `p = 13` non-vacuity witness -/

section Example26

/-- **Algebraic Hensel-lift equation modulo `p ^ 2`:** If `p ∣ (x₀^3 + A x₀ + B - y₀^2)` and
`2 y₀ α ≡ (x₀^3 + A x₀ + B - y₀^2) / p [ZMOD p]`, then `(x₀, y₀ + α p)` lies on
`E_{A,B}(ZMod (p ^ 2))`. -/
theorem henselLiftAffine_zmodSq_of_congr {p : ℕ} (A B x₀ y₀ α : ℤ)
    (hp_dvd : (p : ℤ) ∣ (x₀ ^ 3 + A * x₀ + B - y₀ ^ 2))
    (hα : 2 * y₀ * α ≡ (x₀ ^ 3 + A * x₀ + B - y₀ ^ 2) / (p : ℤ) [ZMOD (p : ℤ)]) :
    (shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))).toAffine.Equation
      (x₀ : ZMod (p ^ 2)) ((y₀ + α * (p : ℤ) : ℤ) : ZMod (p ^ 2)) := by
  set r : ℤ := (x₀ ^ 3 + A * x₀ + B - y₀ ^ 2) / (p : ℤ)
  have hpr : x₀ ^ 3 + A * x₀ + B - y₀ ^ 2 = (p : ℤ) * r := (Int.mul_ediv_cancel' hp_dvd).symm
  have hdvd_r : (p : ℤ) ∣ (r - 2 * y₀ * α) := Int.modEq_iff_dvd.mp hα
  obtain ⟨k, hk⟩ := hdvd_r
  have hid : (y₀ + α * (p : ℤ)) ^ 2 - (x₀ ^ 3 + A * x₀ + B) =
      ((p : ℤ) ^ 2) * (α ^ 2 - k) := by
    have h1 : x₀ ^ 3 + A * x₀ + B - (y₀ + α * (p : ℤ)) ^ 2 =
        (p : ℤ) * (r - 2 * y₀ * α) - α ^ 2 * (p : ℤ) ^ 2 := by
      linarith
    rw [hk] at h1
    calc (y₀ + α * (p : ℤ)) ^ 2 - (x₀ ^ 3 + A * x₀ + B)
        = -((x₀ ^ 3 + A * x₀ + B) - (y₀ + α * (p : ℤ)) ^ 2) := by ring
      _ = -((p : ℤ) * ((p : ℤ) * k) - α ^ 2 * (p : ℤ) ^ 2) := by rw [h1]
      _ = ((p : ℤ) ^ 2) * (α ^ 2 - k) := by ring
  have hmod : (((y₀ + α * (p : ℤ)) ^ 2 - (x₀ ^ 3 + A * x₀ + B) : ℤ) : ZMod (p ^ 2)) = 0 := by
    rw [hid]
    push_cast
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hp2, zero_mul]
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    zero_mul, add_zero]
  have hsub : ((y₀ + α * (p : ℤ) : ℤ) : ZMod (p ^ 2)) ^ 2 -
      ((x₀ : ZMod (p ^ 2)) ^ 3 + (A : ZMod (p ^ 2)) * (x₀ : ZMod (p ^ 2)) +
        (B : ZMod (p ^ 2))) = 0 := by
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using hmod
  exact sub_eq_zero.mp hsub

/-- Explicit Hensel lift from `E_{A,B}(ZMod p)` to `E_{A,B}(ZMod (p ^ 2))`: given `x₀, y₀ : ℤ`
with `p ∣ (x₀^3 + A x₀ + B - y₀^2)` and `¬ (p : ℤ) ∣ (2 * y₀)`, setting
`r = (x₀^3 + A x₀ + B - y₀^2) / p` and `α = (r / (2 y₀) mod p)`, the point
`P_up = (x₀ : y₀ + α p : 1)` lies on `E_{A,B}(ZMod (p ^ 2))` and reduces under `zmodProj p 2`
to `(x₀ : y₀ : 1)` on `E_{A,B}(ZMod p)`. -/
theorem henselLiftAffine_zmodSq {p : ℕ} [Fact p.Prime] (A B x₀ y₀ : ℤ)
    [(shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))).IsElliptic]
    (hp_dvd : (p : ℤ) ∣ (x₀ ^ 3 + A * x₀ + B - y₀ ^ 2))
    (h2y : ¬ (p : ℤ) ∣ (2 * y₀)) :
    let r : ℤ := (x₀ ^ 3 + A * x₀ + B - y₀ ^ 2) / (p : ℤ)
    let α : ℤ := (((r : ZMod p) * ((2 * y₀ : ℤ) : ZMod p)⁻¹).val : ℤ)
    2 * y₀ * α ≡ r [ZMOD (p : ℤ)] ∧
      ∃ (h_up : (shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))).toAffine.Equation
          (x₀ : ZMod (p ^ 2)) ((y₀ + α * (p : ℤ) : ℤ) : ZMod (p ^ 2)))
        (h_base : (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Equation
          (x₀ : ZMod p) (y₀ : ZMod p)),
        zmodProj p 2 (by omega) A B (RingPoint.some h_up) = RingPoint.some h_base := by
  intro r α
  have h2y_ne : (2 : ZMod p) * (y₀ : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 * y₀ : ℤ) : ZMod p) = 0 := by push_cast; exact h0
    exact h2y ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * y₀) p).mp h0')
  have hα : 2 * y₀ * α ≡ r [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast [α]
    rw [ZMod.natCast_zmod_val]
    calc (2 : ZMod p) * (y₀ : ZMod p) * ((r : ZMod p) * ((2 : ZMod p) * (y₀ : ZMod p))⁻¹)
        = (r : ZMod p) * (((2 : ZMod p) * (y₀ : ZMod p)) * ((2 : ZMod p) * (y₀ : ZMod p))⁻¹) := by
          ring
      _ = (r : ZMod p) := by rw [mul_inv_cancel₀ h2y_ne, mul_one]
  have h_up : (shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))).toAffine.Equation
      (x₀ : ZMod (p ^ 2)) ((y₀ + α * (p : ℤ) : ℤ) : ZMod (p ^ 2)) :=
    henselLiftAffine_zmodSq_of_congr A B x₀ y₀ α hp_dvd hα
  have h_base : (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Equation
      (x₀ : ZMod p) (y₀ : ZMod p) := by
    have h0 : ((x₀ ^ 3 + A * x₀ + B - y₀ ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
      zero_mul, add_zero]
    have hsub : (x₀ : ZMod p) ^ 3 + (A : ZMod p) * (x₀ : ZMod p) + (B : ZMod p) -
        (y₀ : ZMod p) ^ 2 = 0 := by
      simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using h0
    exact (sub_eq_zero.mp hsub).symm
  refine ⟨hα, h_up, h_base, ?_⟩
  rw [zmodProj_some, RingPoint.some_inj]
  constructor
  · exact map_intCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) x₀
  · rw [map_intCast]
    push_cast
    simp

/-! #### Concrete 160-bit anomalous ECDLP parameters and arithmetic verification -/

/-- Prime modulus `p` for the 160-bit anomalous ECDLP instance. -/
def ex26_p : ℤ := 730750818665451459112596905638433048232067471723

/-- Short Weierstrass coefficient `A` for the 160-bit anomalous ECDLP instance. -/
def ex26_A : ℤ := 425706413842211054102700238164133538302169176474

/-- Short Weierstrass coefficient `B` for the 160-bit anomalous ECDLP instance. -/
def ex26_B : ℤ := 203362936548826936673264444982866339953265530166

/-- Base-point `x`-coordinate `P_x` for the 160-bit anomalous ECDLP instance. -/
def ex26_Px : ℤ := 1

/-- Base-point `y`-coordinate `P_y` for the 160-bit anomalous ECDLP instance. -/
def ex26_Py : ℤ := 310536468939899693718962354338996655381367569020

/-- Target-point `x`-coordinate `Q_x` for the 160-bit anomalous ECDLP instance. -/
def ex26_Qx : ℤ := 3

/-- Target-point `y`-coordinate `Q_y` for the 160-bit anomalous ECDLP instance. -/
def ex26_Qy : ℤ := 38292783053156441019740319553956376819943854515

/-- Reported homomorphism image `Θ(P^↑)` for the 160-bit anomalous ECDLP instance. -/
def ex26_ThP : ℤ := 343088892565802863386490109374548044078624360215

/-- Reported homomorphism image `Θ(Q^↑)` for the 160-bit anomalous ECDLP instance. -/
def ex26_ThQ : ℤ := 470974712001084540433398653921983741661987449793

/-- Reported discrete logarithm `N` for the 160-bit anomalous ECDLP instance. -/
def ex26_N : ℤ := 113690975836469390483838646646828917131453128585

private lemma isCoprime_of_modEq_one {a m u : ℤ} (h : a * u ≡ 1 [ZMOD m]) :
    IsCoprime a m := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  refine ⟨u, -k, ?_⟩
  linarith

/-- The base point `(ex26_Px, ex26_Py)` satisfies the short Weierstrass congruence modulo
`ex26_p`. -/
theorem ex26_P_on_curve :
    ex26_Py ^ 2 ≡ ex26_Px ^ 3 + ex26_A * ex26_Px + ex26_B [ZMOD ex26_p] := by
  norm_num [Int.ModEq, ex26_p, ex26_A, ex26_B, ex26_Px, ex26_Py]

/-- The target point `(ex26_Qx, ex26_Qy)` satisfies the short Weierstrass congruence modulo
`ex26_p`. -/
theorem ex26_Q_on_curve :
    ex26_Qy ^ 2 ≡ ex26_Qx ^ 3 + ex26_A * ex26_Qx + ex26_B [ZMOD ex26_p] := by
  norm_num [Int.ModEq, ex26_p, ex26_A, ex26_B, ex26_Qx, ex26_Qy]

/-- `2 * ex26_Py` is coprime to `ex26_p`, so the Hensel lift denominator at `P` is invertible. -/
theorem ex26_two_Py_coprime : IsCoprime (2 * ex26_Py) ex26_p :=
  isCoprime_of_modEq_one (u := -175232247378394781309773003255214822622281638059) (by
    norm_num [Int.ModEq, ex26_p, ex26_Py])

/-- `2 * ex26_Qy` is coprime to `ex26_p`, so the Hensel lift denominator at `Q` is invertible. -/
theorem ex26_two_Qy_coprime : IsCoprime (2 * ex26_Qy) ex26_p :=
  isCoprime_of_modEq_one (u := -209144206548333988098892727305224484825129902752) (by
    norm_num [Int.ModEq, ex26_p, ex26_Qy])

/-- The short Weierstrass discriminant `-16 * (4 * A^3 + 27 * B^2)` is coprime to `ex26_p`. -/
theorem ex26_disc_coprime :
    IsCoprime (-16 * (4 * ex26_A ^ 3 + 27 * ex26_B ^ 2)) ex26_p :=
  isCoprime_of_modEq_one (u := 268512021768376852110026720550993482260904720853) (by
    norm_num [Int.ModEq, ex26_p, ex26_A, ex26_B])

/-- The reported discrete logarithm `ex26_N` satisfies
`ex26_N * ex26_ThP ≡ ex26_ThQ [ZMOD ex26_p]`. -/
theorem ex26_dlog_congr :
    ex26_N * ex26_ThP ≡ ex26_ThQ [ZMOD ex26_p] := by
  norm_num [Int.ModEq, ex26_p, ex26_N, ex26_ThP, ex26_ThQ]

/-- `ex26_ThP` is coprime to `ex26_p`, so `ex26_N ≡ ex26_ThQ / ex26_ThP` is uniquely determined
modulo `ex26_p`. -/
theorem ex26_ThP_coprime : IsCoprime ex26_ThP ex26_p :=
  isCoprime_of_modEq_one (u := 96985734722355410156740898490102886751923278040) (by
    norm_num [Int.ModEq, ex26_p, ex26_ThP])

/-! #### Concrete joint non-vacuity witness on `E_{7,3}(ZMod (13^2)) ↠ E_{7,3}(ZMod 13)` -/

private lemma isElliptic_7_3_169 :
    (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic := by
  rw [isElliptic_shortCurve_iff]
  refine ⟨?_, ?_⟩
  · exact isUnit_iff_exists_inv.mpr ⟨(85 : ZMod (13 ^ 2)), by decide⟩
  · rw [paperDiscriminant_def]
    exact isUnit_iff_exists_inv.mpr ⟨(160 : ZMod (13 ^ 2)), by decide⟩

private lemma card_affine_sols_7_3_13 :
    Fintype.card {xy : ZMod 13 × ZMod 13 // xy.2 ^ 2 = xy.1 ^ 3 + 7 * xy.1 + 3} = 12 := by
  decide

private lemma natCard_toAffine_7_3_13 :
    Nat.card (shortCurve ((7 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13)).toAffine.Point = 13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hE169 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic :=
    isElliptic_7_3_169
  have hE13 : (shortCurve ((7 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (p := 13) (e := 2) (by omega) (A := 7) (B := 3)
  let S := {xy : ZMod 13 × ZMod 13 // xy.2 ^ 2 = xy.1 ^ 3 + 7 * xy.1 + 3}
  let toPt : Option S → (shortCurve ((7 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13)).toAffine.Point
    | none => 0
    | some ⟨xy, hxy⟩ =>
        WeierstrassCurve.Affine.Point.some xy.1 xy.2
          ((WeierstrassCurve.Affine.equation_iff_nonsingular).mp (by
            rw [WeierstrassCurve.Affine.equation_iff]
            simpa [shortCurve_def] using hxy))
  have hbij : Function.Bijective toPt := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      rcases a with _ | ⟨⟨x₁, y₁⟩, h₁⟩ <;> rcases b with _ | ⟨⟨x₂, y₂⟩, h₂⟩
      · rfl
      · simp [toPt] at hab
      · simp [toPt] at hab
      · simp only [toPt, WeierstrassCurve.Affine.Point.some.injEq] at hab
        exact congrArg some (Subtype.ext (Prod.ext hab.1 hab.2))
    · intro P
      cases P with
      | zero => exact ⟨none, rfl⟩
      | @some x y hns =>
        have hxy : y ^ 2 = x ^ 3 + 7 * x + 3 := by
          have heq := (WeierstrassCurve.Affine.equation_iff_nonsingular).mpr hns
          rw [WeierstrassCurve.Affine.equation_iff] at heq
          simpa [shortCurve_def] using heq
        exact ⟨some ⟨(x, y), hxy⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toPt hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, card_affine_sols_7_3_13]

private lemma eq_proj_169 {v : Fin 3 → ZMod (13 ^ 2)}
    (h : v 1 ^ 2 * v 2 = v 0 ^ 3 + 7 * v 0 * v 2 ^ 2 + 3 * v 2 ^ 3) :
    (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation v := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    zero_mul, add_zero, Int.cast_ofNat]
  exact sub_eq_zero.mpr h

private lemma eq_proj_13 {v : Fin 3 → ZMod 13}
    (h : v 1 ^ 2 * v 2 = v 0 ^ 3 + 7 * v 0 * v 2 ^ 2 + 3 * v 2 ^ 3) :
    (shortCurve ((7 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13)).toProjective.Equation v := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    zero_mul, add_zero, Int.cast_ofNat]
  exact sub_eq_zero.mpr h

private lemma add_step_T_169
    {P Q V : Fin 3 → ZMod (13 ^ 2)}
    (hvP : Module.IsUnimodular (ZMod (13 ^ 2)) P)
    (hP : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation P)
    (hvQ : Module.IsUnimodular (ZMod (13 ^ 2)) Q)
    (hQ : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation Q)
    (c₁ : ZMod (13 ^ 2))
    (hV_eq : V = c₁ • bosmaLenstraT ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)) P Q)
    (hvV : Module.IsUnimodular (ZMod (13 ^ 2)) V)
    (hV : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation V) :
    @HAdd.hAdd _ _ _
      (@instHAdd _ (@RingPoint.instAddCommGroupRingPoint (ZMod (13 ^ 2)) _ _
        (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)))
        isElliptic_7_3_169).toAdd)
      (RingPoint.mk hvP hP) (RingPoint.mk hvQ hQ) = RingPoint.mk hvV hV := by
  have : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic :=
    isElliptic_7_3_169
  exact RingPoint.add_eq_mk_of_bosmaLenstra hvP hP hvQ hQ 0 c₁ (by simpa using hV_eq) hvV hV

private lemma witness_smul_169
    (hv1 : Module.IsUnimodular (ZMod (13 ^ 2)) (![0, 61, 1] : Fin 3 → ZMod (13 ^ 2)))
    (he1 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![0, 61, 1])
    (hv4 : Module.IsUnimodular (ZMod (13 ^ 2)) (![147, 132, 1] : Fin 3 → ZMod (13 ^ 2)))
    (he4 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![147, 132, 1]) :
    have : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic :=
      isElliptic_7_3_169
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    (4 : ℕ) • RingPoint.mk hv1 he1 = RingPoint.mk hv4 he4 ∧
      (13 : ℕ) • RingPoint.mk hv1 he1 =
        infPoint 13 2 (by omega) 7 3 (13 : ZMod (13 ^ 2)) dvd_rfl := by
  have : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic :=
    isElliptic_7_3_169
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let v2 : Fin 3 → ZMod (13 ^ 2) := ![159, 31, 1]
  let v8 : Fin 3 → ZMod (13 ^ 2) := ![21, 138, 1]
  let v12 : Fin 3 → ZMod (13 ^ 2) := ![65, 17, 1]
  let v13 : Fin 3 → ZMod (13 ^ 2) := ![13, 1, 0]
  have hv2 : Module.IsUnimodular (ZMod (13 ^ 2)) v2 :=
    IsUnit.isUnimodular_pi (i := 2) (by simp [v2])
  have hv8 : Module.IsUnimodular (ZMod (13 ^ 2)) v8 :=
    IsUnit.isUnimodular_pi (i := 2) (by simp [v8])
  have hv12 : Module.IsUnimodular (ZMod (13 ^ 2)) v12 :=
    IsUnit.isUnimodular_pi (i := 2) (by simp [v12])
  have hv13 : Module.IsUnimodular (ZMod (13 ^ 2)) v13 :=
    IsUnit.isUnimodular_pi (i := 1) (by simp [v13])
  have he2 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation v2 := eq_proj_169 (by decide)
  have he8 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation v8 := eq_proj_169 (by decide)
  have he12 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation v12 := eq_proj_169 (by decide)
  have he13 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation v13 := eq_proj_169 (by decide)
  have hstep2 : RingPoint.mk hv1 he1 + RingPoint.mk hv1 he1 = RingPoint.mk hv2 he2 :=
    add_step_T_169 hv1 he1 hv1 he1 83 (by
      ext i
      fin_cases i <;>
        (simp only [v2, bosmaLenstraT_def, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide)) hv2 he2
  have hstep4 : RingPoint.mk hv2 he2 + RingPoint.mk hv2 he2 = RingPoint.mk hv4 he4 :=
    add_step_T_169 hv2 he2 hv2 he2 129 (by
      ext i
      fin_cases i <;>
        (simp only [v2, bosmaLenstraT_def, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide)) hv4 he4
  have hstep8 : RingPoint.mk hv4 he4 + RingPoint.mk hv4 he4 = RingPoint.mk hv8 he8 :=
    add_step_T_169 hv4 he4 hv4 he4 129 (by
      ext i
      fin_cases i <;>
        (simp only [v8, bosmaLenstraT_def, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide)) hv8 he8
  have hstep12 : RingPoint.mk hv8 he8 + RingPoint.mk hv4 he4 = RingPoint.mk hv12 he12 :=
    add_step_T_169 hv8 he8 hv4 he4 7 (by
      ext i
      fin_cases i <;>
        (simp only [v8, v12, bosmaLenstraT_def, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide)) hv12 he12
  have hstep13 : RingPoint.mk hv12 he12 + RingPoint.mk hv1 he1 = RingPoint.mk hv13 he13 :=
    add_step_T_169 hv12 he12 hv1 he1 105 (by
      ext i
      fin_cases i <;>
        (simp only [v12, v13, bosmaLenstraT_def, Int.cast_ofNat, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide)) hv13 he13
  have h2_eq : (2 : ℕ) • RingPoint.mk hv1 he1 = RingPoint.mk hv2 he2 := by
    rw [two_nsmul, hstep2]
  have h4_eq : (4 : ℕ) • RingPoint.mk hv1 he1 = RingPoint.mk hv4 he4 := by
    calc (4 : ℕ) • RingPoint.mk hv1 he1 = (2 + 2) • RingPoint.mk hv1 he1 := rfl
      _ = (2 : ℕ) • RingPoint.mk hv1 he1 + (2 : ℕ) • RingPoint.mk hv1 he1 := add_nsmul _ 2 2
      _ = RingPoint.mk hv4 he4 := by rw [h2_eq, hstep4]
  have h8_eq : (8 : ℕ) • RingPoint.mk hv1 he1 = RingPoint.mk hv8 he8 := by
    calc (8 : ℕ) • RingPoint.mk hv1 he1 = (4 + 4) • RingPoint.mk hv1 he1 := rfl
      _ = (4 : ℕ) • RingPoint.mk hv1 he1 + (4 : ℕ) • RingPoint.mk hv1 he1 := add_nsmul _ 4 4
      _ = RingPoint.mk hv8 he8 := by rw [h4_eq, hstep8]
  have h12_eq : (12 : ℕ) • RingPoint.mk hv1 he1 = RingPoint.mk hv12 he12 := by
    calc (12 : ℕ) • RingPoint.mk hv1 he1 = (8 + 4) • RingPoint.mk hv1 he1 := rfl
      _ = (8 : ℕ) • RingPoint.mk hv1 he1 + (4 : ℕ) • RingPoint.mk hv1 he1 := add_nsmul _ 8 4
      _ = RingPoint.mk hv12 he12 := by rw [h8_eq, h4_eq, hstep12]
  have h13_eq : (13 : ℕ) • RingPoint.mk hv1 he1 = RingPoint.mk hv13 he13 := by
    calc (13 : ℕ) • RingPoint.mk hv1 he1 = (12 + 1) • RingPoint.mk hv1 he1 := rfl
      _ = (12 : ℕ) • RingPoint.mk hv1 he1 + (1 : ℕ) • RingPoint.mk hv1 he1 := add_nsmul _ 12 1
      _ = RingPoint.mk hv13 he13 := by rw [one_nsmul, h12_eq, hstep13]
  have hinf13 : RingPoint.mk hv13 he13 =
      infPoint 13 2 (by omega) 7 3 (13 : ZMod (13 ^ 2)) dvd_rfl := by
    have hZ0 : (infPoly 7 3 2).eval₂ (Int.castRingHom (ZMod (13 ^ 2)))
        (13 : ZMod (13 ^ 2)) = 0 := by
      have h3 := (infPoly_eval_equation (p := 13) (e := 2) 7 3 (X := (13 : ZMod (13 ^ 2)))
        dvd_rfl).1
      have h23 : (13 : ZMod (13 ^ 2)) ^ 2 ∣ (13 : ZMod (13 ^ 2)) ^ 3 :=
        pow_dvd_pow _ (by norm_num)
      have h0 : (13 : ZMod (13 ^ 2)) ^ 2 = 0 := pow_e_eq_zero_zmodPow 13 2
      have hdvd := h23.trans h3
      rw [h0, zero_dvd_iff] at hdvd
      exact hdvd
    rw [infPoint_def, RingPoint.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · simp [v13]
    · simp [v13]
    · change (1 : (ZMod (13 ^ 2))ˣ) •
          ((infPoly 7 3 2).eval₂ (Int.castRingHom (ZMod (13 ^ 2))) (13 : ZMod (13 ^ 2))) = 0
      rw [one_smul, hZ0]
  exact ⟨h4_eq, h13_eq.trans hinf13⟩

/-- Concrete joint non-vacuity witness on `E_{7,3}(ZMod (13^2)) ↠ E_{7,3}(ZMod 13)`:
all hypotheses of the anomalous isomorphism attack hold jointly for `p = 13, e = 2, A = 7, B = 3`,
with explicit evaluation `Θ((0 : 61 : 1)) = 1 ≠ 0` and discrete-logarithm recovery
`4 • (0 : 9 : 1) = (4 : 2 : 1)` via the Hensel lift `(4 : 67 : 1)` on `E_{7,3}(ZMod 13)`. -/
theorem anomalousAttack_nonvacuity_witness_13 :
    ∃ (hp : Fact (Nat.Prime 13))
      (hE : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic)
      (hE13 : (shortCurve ((7 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13)).IsElliptic)
      (hcyc : IsAddCyclic
        (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)))))
      (hcard : Nat.card
        (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)))) = 13 ^ 2)
      (hvP_up : Module.IsUnimodular (ZMod (13 ^ 2)) (![0, 61, 1] : Fin 3 → ZMod (13 ^ 2)))
      (heP_up : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
        ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![0, 61, 1])
      (hvQ_up : Module.IsUnimodular (ZMod (13 ^ 2)) (![4, 67, 1] : Fin 3 → ZMod (13 ^ 2)))
      (heQ_up : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
        ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![4, 67, 1])
      (hvP_base : Module.IsUnimodular (ZMod 13) (![0, 9, 1] : Fin 3 → ZMod 13))
      (heP_base : (shortCurve ((7 : ℤ) : ZMod 13)
        ((3 : ℤ) : ZMod 13)).toProjective.Equation ![0, 9, 1])
      (hvQ_base : Module.IsUnimodular (ZMod 13) (![4, 2, 1] : Fin 3 → ZMod 13))
      (heQ_base : (shortCurve ((7 : ℤ) : ZMod 13)
        ((3 : ℤ) : ZMod 13)).toProjective.Equation ![4, 2, 1]),
      let P_up := RingPoint.mk hvP_up heP_up
      let Q_up := RingPoint.mk hvQ_up heQ_up
      let P_base := RingPoint.mk hvP_base heP_base
      let Q_base := RingPoint.mk hvQ_base heQ_base
      zmodProj 13 2 (by omega) 7 3 P_up = P_base ∧
      zmodProj 13 2 (by omega) 7 3 Q_up = Q_base ∧
      (13 : ℕ) • P_up = infPoint 13 2 (by omega) 7 3 (13 : ZMod (13 ^ 2)) dvd_rfl ∧
      thetaHom 13 2 (by omega) 7 3 hcyc hcard P_up = 1 ∧
      thetaHom 13 2 (by omega) 7 3 hcyc hcard Q_up = 4 ∧
      (thetaHom 13 2 (by omega) 7 3 hcyc hcard Q_up /
        thetaHom 13 2 (by omega) 7 3 hcyc hcard P_up) = 4 ∧
      (4 : ℕ) • P_base = Q_base := by
  have hp : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hE : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))).IsElliptic :=
    isElliptic_7_3_169
  have hE13 : (shortCurve ((7 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (p := 13) (e := 2) (by omega) (A := 7) (B := 3)
  have hcard : Nat.card
      (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)))) = 13 ^ 2 := by
    rw [natCard_ringPoint_zmodPow 13 2 (by omega) 7 3, natCard_toAffine_7_3_13]
    norm_num
  have hvP_up : Module.IsUnimodular (ZMod (13 ^ 2)) (![0, 61, 1] : Fin 3 → ZMod (13 ^ 2)) :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have heP_up : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![0, 61, 1] := eq_proj_169 (by decide)
  have hvQ_up : Module.IsUnimodular (ZMod (13 ^ 2)) (![4, 67, 1] : Fin 3 → ZMod (13 ^ 2)) :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have heQ_up : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![4, 67, 1] := by
    have haff : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
        ((3 : ℤ) : ZMod (13 ^ 2))).toAffine.Equation 4 67 := by
      simpa [show (2 + 5 * (13 : ℤ) : ℤ) = 67 by norm_num] using
        henselLiftAffine_zmodSq_of_congr (p := 13) 7 3 4 2 5 (by norm_num)
          (by norm_num [Int.ModEq])
    exact ((shortCurve _ _).toProjective.equation_some 4 67).mpr haff
  have hv4 : Module.IsUnimodular (ZMod (13 ^ 2)) (![147, 132, 1] : Fin 3 → ZMod (13 ^ 2)) :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have he4 : (shortCurve ((7 : ℤ) : ZMod (13 ^ 2))
      ((3 : ℤ) : ZMod (13 ^ 2))).toProjective.Equation ![147, 132, 1] := eq_proj_169 (by decide)
  have hvP_base : Module.IsUnimodular (ZMod 13) (![0, 9, 1] : Fin 3 → ZMod 13) :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have heP_base : (shortCurve ((7 : ℤ) : ZMod 13)
      ((3 : ℤ) : ZMod 13)).toProjective.Equation ![0, 9, 1] :=
    eq_proj_13 (by
      norm_num
      exact (ZMod.natCast_eq_natCast_iff 81 3 13).mpr (by norm_num [Nat.ModEq]))
  have hvQ_base : Module.IsUnimodular (ZMod 13) (![4, 2, 1] : Fin 3 → ZMod 13) :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have heQ_base : (shortCurve ((7 : ℤ) : ZMod 13)
      ((3 : ℤ) : ZMod 13)).toProjective.Equation ![4, 2, 1] :=
    eq_proj_13 (by
      norm_num
      exact (ZMod.natCast_eq_natCast_iff 4 95 13).mpr (by norm_num [Nat.ModEq]))
  obtain ⟨h4_eq, h13_eq⟩ := witness_smul_169 hvP_up heP_up hv4 he4
  have h13_ne : (13 : ℕ) • RingPoint.mk hvP_up heP_up ≠ 0 := by
    intro h0
    rw [h13_eq, ← infPoint_zero 13 2 (by omega) 7 3, infPoint_inj] at h0
    exact (by decide : (13 : ZMod (13 ^ 2)) ≠ 0) h0
  have hord_P : addOrderOf (RingPoint.mk hvP_up heP_up) = 13 ^ 2 := by
    have := Fintype.ofFinite
      (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))))
    have hdvd : addOrderOf (RingPoint.mk hvP_up heP_up) ∣ 13 ^ 2 := by
      have hd := addOrderOf_dvd_card (x := RingPoint.mk hvP_up heP_up)
      rwa [← Nat.card_eq_fintype_card, hcard] at hd
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    rw [hk]
    have hne : k ≠ 0 ∧ k ≠ 1 := by
      constructor <;> rintro rfl
      · apply h13_ne
        have h0 := addOrderOf_nsmul_eq_zero (RingPoint.mk hvP_up heP_up)
        rw [hk, pow_zero, one_nsmul] at h0
        simp [h0]
      · apply h13_ne
        have h0 := addOrderOf_nsmul_eq_zero (RingPoint.mk hvP_up heP_up)
        rw [hk, pow_one] at h0
        exact h0
    have hk2 : k = 2 := by omega
    rw [hk2]
  have hcyc : IsAddCyclic
      (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)))) := by
    refine ⟨⟨RingPoint.mk hvP_up heP_up, ?_⟩⟩
    have hcard_z : Nat.card (AddSubgroup.zmultiples (RingPoint.mk hvP_up heP_up)) =
        Nat.card (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2)))) := by
      rw [Nat.card_zmultiples, hord_P, hcard]
    have hfin : (Set.univ : Set
        (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))))).Finite :=
      Set.toFinite _
    have hsub : (AddSubgroup.zmultiples (RingPoint.mk hvP_up heP_up) :
        Set (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))))) =
        Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ hfin
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univ _)]
      exact hcard_z.ge
    intro x
    have hx : x ∈ (Set.univ : Set
        (RingPoint (shortCurve ((7 : ℤ) : ZMod (13 ^ 2)) ((3 : ℤ) : ZMod (13 ^ 2))))) := trivial
    rw [← hsub] at hx
    exact hx
  refine ⟨hp, hE, hE13, hcyc, hcard, hvP_up, heP_up, hvQ_up, heQ_up,
    hvP_base, heP_base, hvQ_base, heQ_base, ?_⟩
  dsimp only
  have h13dvd : 13 ∣ 13 ^ 2 := dvd_pow_self 13 (by decide)
  have hprojP : zmodProj 13 2 (by omega) 7 3 (RingPoint.mk hvP_up heP_up) =
      RingPoint.mk hvP_base heP_base := by
    rw [zmodProj_mk, RingPoint.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, one_smul, Matrix.cons_val_one, Matrix.cons_val_zero,
        Function.comp_apply, ZMod.castHom_apply]
      rw [show (61 : ZMod (13 ^ 2)) = ((61 : ℕ) : ZMod (13 ^ 2)) from rfl,
        ZMod.cast_natCast h13dvd]
      exact (ZMod.natCast_eq_natCast_iff 9 61 13).mpr (by norm_num [Nat.ModEq])
    · simp
  have hprojQ : zmodProj 13 2 (by omega) 7 3 (RingPoint.mk hvQ_up heQ_up) =
      RingPoint.mk hvQ_base heQ_base := by
    rw [zmodProj_mk, RingPoint.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, one_smul, Matrix.cons_val_zero, Function.comp_apply,
        ZMod.castHom_apply]
      rw [show (4 : ZMod (13 ^ 2)) = ((4 : ℕ) : ZMod (13 ^ 2)) from rfl,
        ZMod.cast_natCast h13dvd]
      rfl
    · simp only [Fin.mk_one, Fin.isValue, one_smul, Matrix.cons_val_one, Matrix.cons_val_zero,
        Function.comp_apply, ZMod.castHom_apply]
      rw [show (67 : ZMod (13 ^ 2)) = ((67 : ℕ) : ZMod (13 ^ 2)) from rfl,
        ZMod.cast_natCast h13dvd]
      exact (ZMod.natCast_eq_natCast_iff 2 67 13).mpr (by norm_num [Nat.ModEq])
    · simp
  have hprojQ4 : zmodProj 13 2 (by omega) 7 3 (RingPoint.mk hv4 he4) =
      RingPoint.mk hvQ_base heQ_base := by
    rw [zmodProj_mk, RingPoint.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, one_smul, Matrix.cons_val_zero, Function.comp_apply,
        ZMod.castHom_apply]
      rw [show (147 : ZMod (13 ^ 2)) = ((147 : ℕ) : ZMod (13 ^ 2)) from rfl,
        ZMod.cast_natCast h13dvd]
      exact (ZMod.natCast_eq_natCast_iff 4 147 13).mpr (by norm_num [Nat.ModEq])
    · simp only [Fin.mk_one, Fin.isValue, one_smul, Matrix.cons_val_one, Matrix.cons_val_zero,
        Function.comp_apply, ZMod.castHom_apply]
      rw [show (132 : ZMod (13 ^ 2)) = ((132 : ℕ) : ZMod (13 ^ 2)) from rfl,
        ZMod.cast_natCast h13dvd]
      exact (ZMod.natCast_eq_natCast_iff 2 132 13).mpr (by norm_num [Nat.ModEq])
    · simp
  have hThP : thetaHom 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hvP_up heP_up) = 1 := by
    rw [thetaHom_apply,
      (thetaFun_eq_of_pow_pred_smul_eq_infPoint (p := 13) (e := 2) (by omega) hcard dvd_rfl
        (by simpa using h13_eq)).2]
    have hval13 : ((13 : ℕ) : ZMod (13 ^ 2)).val = 13 := ZMod.val_natCast_of_lt (by norm_num)
    rw [hval13]
    norm_num
  have hThQ : thetaHom 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hvQ_up heQ_up) = 4 := by
    have heq_th : thetaHom 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hvQ_up heQ_up) =
        thetaHom 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hv4 he4) := by
      rw [← andlogEquiv_zmodProj 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hvQ_up heQ_up),
        ← andlogEquiv_zmodProj 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hv4 he4),
        hprojQ, hprojQ4]
    rw [heq_th, ← h4_eq, map_nsmul, hThP]
    norm_num
  have hP_base_ne : RingPoint.mk hvP_base heP_base ≠ 0 := by
    intro h0
    rw [RingPoint.zero_def, RingPoint.mk_eq_mk_iff] at h0
    obtain ⟨u, hu⟩ := h0
    have h2 := congrFun hu 2
    simp at h2
  have hrec := (ecdlp_recovery (p := 13) (e := 2) (by omega) hcyc hcard hP_base_ne
    hprojP hprojQ).2.2.2
  have hdiv : thetaHom 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hvQ_up heQ_up) /
      thetaHom 13 2 (by omega) 7 3 hcyc hcard (RingPoint.mk hvP_up heP_up) = 4 := by
    rw [hThQ, hThP, div_one]
  refine ⟨hprojP, hprojQ, h13_eq, hThP, hThQ, hdiv, ?_⟩
  have h4val : (4 : ZMod 13).val = 4 := ZMod.val_natCast_of_lt (by norm_num)
  rwa [hdiv, h4val] at hrec

end Example26

end Papers.arxiv_2010_15543
