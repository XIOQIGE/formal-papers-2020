module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelam Saikia, "Zeros of hypergeometric
   functions in the $p$-adic setting", arXiv:2012.11173, https://arxiv.org/abs/2012.11173, DOI:
   https://doi.org/10.1007/s11139-022-00646-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2012_11173.Preliminaries

/-!
# Values and Zeros of `{_n\widetilde{G}_n}(t)` for `arXiv:2012.11173`

Formalizes Section 3 and the `{_n\widetilde{G}_n}(t)` results of Section 5 of Neelam Saikia,
*Zeros of hypergeometric functions in the $p$-adic setting* (`arXiv:2012.11173`) unconditionally
under standard Lean axioms:

* Proposition 5.3: `charSumA_eq`.
* Proposition 5.4: `charSumA_eq_mul_padicGTilde`.
* Theorem 3.1: `padicGTilde_eq`.
* Corollary 3.2: `padicGTilde_three_one`,
  `padicGTilde_three_eq_zero_of_irreducible`, `padicGTilde_three_of_unique_root`,
  `padicGTilde_three_of_three_roots`.
* Corollary 3.3: `padicGTilde_eq_zero_iff_of_even`,
  `padicGTilde_ne_zero_of_even`.
* Concrete joint non-vacuity witnesses over `p = 5`, `p = 7`, and `p = 11`.

## Source correspondence

* `main.tex` (`arXiv:2012.11173v1`):
  * `\label{proposition-3}`: `charSumA_eq`.
  * `\label{proposition-4}`: `charSumA_eq_mul_padicGTilde`.
  * `\label{special-value-2}`: `padicGTilde_eq`.
  * `\label{SV-2}`: `padicGTilde_three_one`,
    `padicGTilde_three_eq_zero_of_irreducible`, `padicGTilde_three_of_unique_root`,
    `padicGTilde_three_of_three_roots`.
  * `\label{cor-4}`: `padicGTilde_eq_zero_iff_of_even`, `padicGTilde_ne_zero_of_even`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_11173

public section

open Polynomial PaperLib

section Helpers

private lemma prime_ne_two_of_not_dvd_mul_pred {n p : ℕ} [Fact p.Prime]
    (hndvd : ¬ p ∣ n * (n - 1)) : p ≠ 2 := by
  rintro rfl; apply hndvd
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩

private lemma not_dvd_and_pred {n p : ℕ} (hndvd : ¬ p ∣ n * (n - 1)) :
    ¬ p ∣ n ∧ ¬ p ∣ n - 1 :=
  ⟨fun h ↦ hndvd (dvd_mul_of_dvd_left h _), fun h ↦ hndvd (dvd_mul_of_dvd_right h _)⟩

private lemma two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h0))

private lemma four_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 :=
  fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
    (hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from (ZMod.natCast_eq_zero_iff 4 p).mp h0)))

private lemma three_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 :=
  fun h0 ↦ by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h0); omega

private lemma one_sub_nat_ne_zero_zmod {n p : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n)
    (hn' : ¬ p ∣ n - 1) : (1 - (n : ZMod p)) ≠ 0 := fun h0 ↦
  hn' ((ZMod.natCast_eq_zero_iff (n - 1) p).mp (by
    rw [Nat.cast_sub hn1, Nat.cast_one]; linear_combination -h0))

private lemma natCast_ne_zero_zmod {n p : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) : (n : ZMod p) ≠ 0 :=
  fun h0 ↦ hn ((ZMod.natCast_eq_zero_iff n p).mp h0)

private lemma padicComplex_prime_ne_zero (p : ℕ) [hp : Fact p.Prime] : (p : ℂ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

private lemma padicComplex_prime_sub_one_ne_zero (p : ℕ) [hp : Fact p.Prime] :
    (p : ℂ_[p]) - 1 ≠ 0 := by
  rw [← Nat.cast_one, ← Nat.cast_sub hp.out.one_lt.le]
  exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hp.out.one_lt).ne'

private lemma half_prime_sub_one_div {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (((p - 1) / 2 : ℕ) : ℚ) / ((p : ℚ) - 1) = 1 / 2 := by
  have heven : Even (p - 1) := Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one
  have hs2 : 2 * ((p - 1) / 2) = p - 1 := (mul_comm 2 _).trans (Nat.div_mul_cancel heven.two_dvd)
  have h1 : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    have h2 : ((2 * ((p - 1) / 2) : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hs2
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h2
  have hs_pos : 0 < (p - 1) / 2 := by have := hp.out.two_le; omega
  rw [← h1]; field_simp [Nat.cast_ne_zero.mpr hs_pos.ne']

private noncomputable def quadCharC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ_[p] :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p])

private lemma quadCharC_apply {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadCharC p x = (quadraticChar (ZMod p) x : ℂ_[p]) := rfl

private lemma quadCharC_isQuadratic (p : ℕ) [Fact p.Prime] : (quadCharC p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ_[p])

private lemma quadCharC_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : quadCharC p ≠ 1 := by
  have hpR : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  intro h0
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hpR
  have hfa := congrArg (fun f : MulChar (ZMod p) ℂ_[p] ↦ f (a : ZMod p)) h0
  simp only [quadCharC_apply, ha, Int.cast_neg, Int.cast_one, MulChar.one_apply a.isUnit] at hfa
  exact two_ne_zero (by linear_combination -hfa : (2 : ℂ_[p]) = 0)

private lemma quadCharC_sq_eq_one {p : ℕ} [Fact p.Prime] : quadCharC p ^ 2 = 1 :=
  (quadCharC_isQuadratic p).sq_eq_one

private lemma quadCharC_inv {p : ℕ} [Fact p.Prime] : (quadCharC p)⁻¹ = quadCharC p :=
  (quadCharC_isQuadratic p).inv

private lemma quadCharC_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : quadCharC p 4 = 1 := by
  rw [quadCharC_apply, show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num,
    quadraticChar_sq_one' (two_ne_zero_zmod hp2), Int.cast_one]

private lemma quadCharC_alphaConst_of_even {n p : ℕ} [Fact p.Prime] (hn3 : 3 ≤ n)
    (heven : Even n) (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n * (n - 1)) :
    quadCharC p (alphaConst n p) = quadCharC p (1 - (n : ZMod p)) := by
  obtain ⟨k, rfl⟩ := heven
  have hnp := not_dvd_and_pred hndvd
  have hn0 : ((k + k : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_zmod hnp.1
  have h1n0 : (1 - ((k + k : ℕ) : ZMod p)) ≠ 0 := one_sub_nat_ne_zero_zmod (by omega) hnp.2
  set u : ZMod p :=
    (2 : ZMod p) * (1 - ((k + k : ℕ) : ZMod p)) ^ (k - 1) / ((k + k : ℕ) : ZMod p) ^ k
  have hu0 : u ≠ 0 :=
    div_ne_zero (mul_ne_zero (two_ne_zero_zmod hp2) (pow_ne_zero _ h1n0)) (pow_ne_zero _ hn0)
  have halpha : alphaConst (k + k) p = (1 - ((k + k : ℕ) : ZMod p)) * u ^ 2 := by
    rw [alphaConst_def]; dsimp only [u]
    have h1 : (1 - ((k + k : ℕ) : ZMod p)) ^ (k + k - 1) =
        (1 - ((k + k : ℕ) : ZMod p)) * ((1 - ((k + k : ℕ) : ZMod p)) ^ (k - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    have h2 : ((k + k : ℕ) : ZMod p) ^ (k + k) = (((k + k : ℕ) : ZMod p) ^ k) ^ 2 := by
      rw [← pow_mul, mul_two]
    rw [h1, h2]; field_simp [pow_ne_zero _ hn0]; ring
  rw [halpha, map_mul, quadCharC_apply (u ^ 2), quadraticChar_sq_one' hu0, Int.cast_one, mul_one]

private lemma mulChar_sq_eq_one_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (χ : MulChar (ZMod p) ℂ_[p]) :
    χ ^ 2 = 1 ↔ χ = 1 ∨ χ = quadCharC p := by
  refine ⟨fun hsq ↦ ?_, by rintro (rfl | rfl) <;> [exact one_pow 2; exact quadCharC_sq_eq_one]⟩
  obtain ⟨j, hj⟩ := (PadicComplex.bijective_teichmullerMulChar_pow p).surjective χ
  dsimp only at hj
  set jn : ℕ := (j : ℕ)
  change PadicComplex.teichmullerMulChar p ^ jn = χ at hj
  have hpow2 : PadicComplex.teichmullerMulChar p ^ (2 * jn) = 1 := by
    rw [mul_comm, pow_mul, hj, hsq]
  have hdvd : p - 1 ∣ 2 * jn := by
    rw [← PadicComplex.orderOf_teichmullerMulChar p]
    exact orderOf_dvd_of_pow_eq_one hpow2
  have h2s : p - 1 = 2 * ((p - 1) / 2) :=
    (Nat.mul_div_cancel' (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one).two_dvd).symm
  rw [h2s] at hdvd
  obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left two_pos).mp hdvd
  have hj_lt : jn < 2 * ((p - 1) / 2) := h2s ▸ j.isLt
  have hs_pos : 0 < (p - 1) / 2 := by have := hp.out.two_le; omega
  have hk_lt : k < 2 := by nlinarith
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · left; rw [← hj, hk, mul_zero, pow_zero]
  · right; rw [← hj, hk, mul_one, PadicComplex.teichmullerMulChar_pow_half hp2]; rfl

end Helpers

section Prop53

private noncomputable def charSumATerm (n p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ_[p]) (t : ZMod p) (χ : MulChar (ZMod p) ℂ_[p]) : ℂ_[p] :=
  gaussSum (quadCharC p * χ ^ (n - 1)) ψ * gaussSum (χ⁻¹ ^ n) ψ *
    gaussSum χ⁻¹ ψ * gaussSum (χ ^ 2) ψ * χ⁻¹ (alphaConst n p * t)

private noncomputable def charSumASTerm (n p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ_[p]) (t : ZMod p) (χ : MulChar (ZMod p) ℂ_[p]) : ℂ_[p] :=
  (p : ℂ_[p]) * gaussSum (quadCharC p) ψ *
    jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) * χ⁻¹ (alphaConst n p * t / 4)

private lemma mulChar_pred_mul_inv_pow {M R : Type*} [CommMonoid M] [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) (φ χ : MulChar M R) :
    φ * χ ^ (n - 1) * χ⁻¹ ^ n = φ * χ⁻¹ := by
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rhs; rw [hn1, pow_succ, mul_comm (χ⁻¹ ^ (n - 1)) χ⁻¹]
  rw [mul_assoc φ (χ ^ (n - 1)), mul_left_comm (χ ^ (n - 1)) χ⁻¹ (χ⁻¹ ^ (n - 1)),
    ← mul_assoc φ χ⁻¹, ← mul_pow, mul_inv_cancel, one_pow, mul_one]

private lemma charSumA_term_eq_of_ne {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hp2 : p ≠ 2)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (t : ZMod p) {χ : MulChar (ZMod p) ℂ_[p]}
    (hχ1 : χ ≠ 1) (hχφ : χ ≠ quadCharC p) :
    charSumATerm n p (AddChar.zmodChar p hζ.pow_eq_one) t χ =
      charSumASTerm n p (AddChar.zmodChar p hζ.pow_eq_one) t χ := by
  set ψ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := PadicComplex.isPrimitive_zmodChar hζ
  have hpC : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero p
  have hχsq_ne : χ ^ 2 ≠ 1 := fun h ↦ by
    rcases (mulChar_sq_eq_one_iff hp2 χ).mp h with rfl | rfl
    · exact hχ1 rfl
    · exact hχφ rfl
  have hφχ_ne : quadCharC p * χ⁻¹ ≠ 1 := fun h ↦ hχφ (by
    have h1 := eq_inv_of_mul_eq_one_left h; rw [inv_inv] at h1; exact h1.symm)
  have hprod_mul := mulChar_pred_mul_inv_pow (by omega : 1 ≤ n) (quadCharC p) χ
  have hjac := jacobiSum_eq_gaussSum_div_add hpC (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) hψ
  rw [hprod_mul, deltaIndicator_of_ne_one hφχ_ne, mul_zero, add_zero] at hjac
  have hjac_mul : gaussSum (quadCharC p * χ ^ (n - 1)) ψ * gaussSum (χ⁻¹ ^ n) ψ =
      jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) * gaussSum (quadCharC p * χ⁻¹) ψ := by
    rw [hjac, div_mul_cancel₀ _ (gaussSum_ne_zero hpC _ hψ)]
  have hhd := gaussSum_mul_quadraticChar_hasseDavenport hp2 hζ χ⁻¹
  change gaussSum χ⁻¹ ψ * gaussSum (quadCharC p * χ⁻¹) ψ =
    gaussSum (χ⁻¹ ^ 2) ψ * gaussSum (quadCharC p) ψ * (χ⁻¹)⁻¹ (4 : ZMod p) at hhd
  rw [inv_inv] at hhd
  have hinv_g : gaussSum (χ ^ 2) ψ * gaussSum (χ⁻¹ ^ 2) ψ = (p : ℂ_[p]) := by
    have h := gaussSum_mul_gaussSum_inv (χ ^ 2) hψ
    have hneg : (χ ^ 2) (-1) = 1 := by
      rw [MulChar.pow_apply' _ (by norm_num), sq, MulChar.apply_neg_one_mul_self]
    rwa [deltaIndicator_of_ne_one hχsq_ne, mul_zero, sub_zero, ← inv_pow, hneg, mul_one] at h
  have h4 : χ (4 : ZMod p) * χ⁻¹ (alphaConst n p * t) = χ⁻¹ (alphaConst n p * t / 4) := by
    rw [show χ (4 : ZMod p) = χ⁻¹ (4⁻¹ : ZMod p) by rw [MulChar.inv_apply', inv_inv],
      ← map_mul, div_eq_mul_inv, mul_comm (4⁻¹ : ZMod p)]
  dsimp only [charSumATerm, charSumASTerm]
  calc gaussSum (quadCharC p * χ ^ (n - 1)) ψ * gaussSum (χ⁻¹ ^ n) ψ *
          gaussSum χ⁻¹ ψ * gaussSum (χ ^ 2) ψ * χ⁻¹ (alphaConst n p * t)
      = jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) *
          (gaussSum χ⁻¹ ψ * gaussSum (quadCharC p * χ⁻¹) ψ) *
          gaussSum (χ ^ 2) ψ * χ⁻¹ (alphaConst n p * t) := by rw [hjac_mul]; ring
    _ = (gaussSum (χ ^ 2) ψ * gaussSum (χ⁻¹ ^ 2) ψ) * gaussSum (quadCharC p) ψ *
          jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) *
          (χ (4 : ZMod p) * χ⁻¹ (alphaConst n p * t)) := by rw [hhd]; ring
    _ = _ := by rw [hinv_g, h4]

private lemma charSumA_term_sub_one_add_quad {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n)
    (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n * (n - 1)) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {t : ZMod p} (ht : t ≠ 0) :
    (charSumATerm n p (AddChar.zmodChar p hζ.pow_eq_one) t 1 -
      charSumASTerm n p (AddChar.zmodChar p hζ.pow_eq_one) t 1) +
    (charSumATerm n p (AddChar.zmodChar p hζ.pow_eq_one) t (quadCharC p) -
      charSumASTerm n p (AddChar.zmodChar p hζ.pow_eq_one) t (quadCharC p)) =
      ((p : ℂ_[p]) - 1) * gaussSum (quadCharC p) (AddChar.zmodChar p hζ.pow_eq_one) *
        (betaFactor n p t : ℂ_[p]) := by
  set ψ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := PadicComplex.isPrimitive_zmodChar hζ
  have h1g : gaussSum (1 : MulChar (ZMod p) ℂ_[p]) ψ = -1 :=
    PadicComplex.gaussSum_one_zmodChar hζ
  have hnp := not_dvd_and_pred hndvd
  have hα : alphaConst n p ≠ 0 := alphaConst_ne_zero hp2 (by omega) hnp.1 hnp.2
  have hαt : IsUnit (alphaConst n p * t) := (mul_ne_zero hα ht).isUnit
  have hαt4 : IsUnit (alphaConst n p * t / 4) :=
    (div_ne_zero (mul_ne_zero hα ht) (four_ne_zero_zmod hp2)).isUnit
  have hj1 : jacobiSum (quadCharC p) (1 : MulChar (ZMod p) ℂ_[p]) = -1 :=
    MulChar.jacobiSum_nontrivial_one (quadCharC_ne_one hp2)
  have h1_term : charSumATerm n p ψ t 1 - charSumASTerm n p ψ t 1 =
      ((p : ℂ_[p]) - 1) * gaussSum (quadCharC p) ψ := by
    dsimp only [charSumATerm, charSumASTerm]
    simp only [one_pow, inv_one, mul_one, h1g, MulChar.one_apply hαt, MulChar.one_apply hαt4, hj1]
    ring
  have hφ4 : quadCharC p (alphaConst n p * t / 4) = quadCharC p (alphaConst n p * t) := by
    rw [div_eq_mul_inv, map_mul, show quadCharC p (4⁻¹ : ZMod p) = (quadCharC p)⁻¹ 4 from
      (MulChar.inv_apply' _ _).symm, quadCharC_inv, quadCharC_four hp2, mul_one]
  change (charSumATerm n p ψ t 1 - charSumASTerm n p ψ t 1) +
    (charSumATerm n p ψ t (quadCharC p) - charSumASTerm n p ψ t (quadCharC p)) = _
  rw [h1_term]
  dsimp only [charSumATerm, charSumASTerm]
  rw [quadCharC_inv, hφ4]
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, rfl⟩ := heven
    have hodd_sub : Odd (k + k - 1) := by
      rw [show k + k - 1 = 2 * (k - 1) + 1 by omega]; exact odd_two_mul_add_one _
    have hj11 : jacobiSum (1 : MulChar (ZMod p) ℂ_[p]) 1 = (p : ℂ_[p]) - 2 := by
      change jacobiSum (MulChar.trivial (ZMod p) ℂ_[p]) (MulChar.trivial (ZMod p) ℂ_[p]) = _
      rw [jacobiSum_trivial_trivial, ZMod.card]
    rw [(quadCharC_isQuadratic p).pow_odd hodd_sub,
      (quadCharC_isQuadratic p).pow_even ⟨k, rfl⟩, ← sq, quadCharC_sq_eq_one, h1g, hj11,
      betaFactor_of_even (⟨k, rfl⟩ : Even (k + k)), map_mul,
      quadCharC_alphaConst_of_even hn3 ⟨k, rfl⟩ hp2 hndvd,
      quadCharC_apply (1 - ((k + k : ℕ) : ZMod p)), quadCharC_apply t, map_mul]
    have hcast_p1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.out.one_lt.le; omega
    push_cast [hcast_p1]; ring
  · have hgsq : gaussSum (quadCharC p) ψ * gaussSum (quadCharC p) ψ =
        (p : ℂ_[p]) * quadCharC p (-1) := by
      have h := gaussSum_mul_gaussSum_inv (quadCharC p) hψ
      rwa [quadCharC_inv, deltaIndicator_of_ne_one (quadCharC_ne_one hp2), mul_zero, sub_zero] at h
    have hjφφ : jacobiSum (quadCharC p) (quadCharC p) = -quadCharC p (-1) :=
      MulChar.jacobiSum_of_mul_eq_one (by rw [← sq, quadCharC_sq_eq_one]) (quadCharC_ne_one hp2)
    rw [(quadCharC_isQuadratic p).pow_even (Nat.Odd.sub_odd hodd odd_one),
      (quadCharC_isQuadratic p).pow_odd hodd, mul_one, quadCharC_sq_eq_one, h1g, hjφφ,
      betaFactor_of_odd hodd, Int.cast_one]
    calc ((p : ℂ_[p]) - 1) * gaussSum (quadCharC p) ψ +
          ((gaussSum (quadCharC p) ψ * gaussSum (quadCharC p) ψ) *
              gaussSum (quadCharC p) ψ * (-1) * quadCharC p (alphaConst n p * t) -
            (p : ℂ_[p]) * gaussSum (quadCharC p) ψ * (-quadCharC p (-1)) *
              quadCharC p (alphaConst n p * t))
        = _ := by rw [hgsq]; ring

private lemma charSumA_S_sum_eq {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n * (n - 1)) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p}
    (ht : t ≠ 0) [Fintype (MulChar (ZMod p) ℂ_[p])] :
    ∑ χ : MulChar (ZMod p) ℂ_[p],
        charSumASTerm n p (AddChar.zmodChar p hζ.pow_eq_one) t χ =
      (p : ℂ_[p]) * ((p : ℂ_[p]) - 1) *
        gaussSum (quadCharC p) (AddChar.zmodChar p hζ.pow_eq_one) *
        ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ (polyFTilde n p t).eval a = 0),
          quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℂ_[p]) := by
  have hpC : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero p
  have hnp := not_dvd_and_pred hndvd
  have hα : alphaConst n p ≠ 0 := alphaConst_ne_zero hp2 (by omega) hnp.1 hnp.2
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp2
  have hden_ne : (-1 : ZMod p) ^ (n - 1) * alphaConst n p * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hα) ht
  have hterm (χ : MulChar (ZMod p) ℂ_[p]) :
      jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) * χ⁻¹ (alphaConst n p * t / 4) =
        ∑ y : ZMod p, quadCharC p (y * (y - 1)) *
          χ (4 * y ^ (n - 1) * (1 - y) / ((-1 : ZMod p) ^ (n - 1) * alphaConst n p * t)) := by
    have hgb1 : jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) =
        (χ ^ n) (-1) * (p : ℂ_[p]) * greeneBinom (quadCharC p * χ ^ (n - 1)) (χ ^ n) := by
      rw [greeneBinom_def, ZMod.card, ← inv_pow]
      have hsq : (χ ^ n) (-1) * (χ ^ n) (-1) = 1 := MulChar.apply_neg_one_mul_self (χ ^ n)
      have hp1 : (p : ℂ_[p]) / (p : ℂ_[p]) = 1 := div_self hpC
      calc jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n)
          = ((χ ^ n) (-1) * (χ ^ n) (-1)) * ((p : ℂ_[p]) / (p : ℂ_[p])) *
              jacobiSum (quadCharC p * χ ^ (n - 1)) (χ⁻¹ ^ n) := by rw [hsq, hp1, mul_one, one_mul]
        _ = _ := by ring
    have hmul_inv : (quadCharC p * χ ^ (n - 1)) * (χ ^ n)⁻¹ = quadCharC p * χ⁻¹ := by
      rw [← inv_pow]; exact mulChar_pred_mul_inv_pow (by omega : 1 ≤ n) (quadCharC p) χ
    have hinv_back : (quadCharC p * χ⁻¹)⁻¹ = quadCharC p * χ := by
      rw [mul_inv, quadCharC_inv, inv_inv]
    rw [hgb1, greeneBinom_eq_self_mul_inv, hmul_inv, greeneBinom_def, ZMod.card, hinv_back]
    have hsign : (χ ^ n) (-1) * (quadCharC p * χ⁻¹) (-1) =
        quadCharC p (-1) * χ ((-1 : ZMod p) ^ (n - 1)) := by
      have hn1 : χ ^ n = χ ^ (n - 1) * χ := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_add, pow_one]
      rw [MulChar.mul_apply, MulChar.inv_apply', inv_neg, inv_one, hn1, MulChar.mul_apply,
        MulChar.pow_apply' _ (by omega)]
      calc χ (-1) ^ (n - 1) * χ (-1) * (quadCharC p (-1) * χ (-1))
          = quadCharC p (-1) * (χ (-1) ^ (n - 1) * (χ (-1) * χ (-1))) := by ring
        _ = _ := by rw [MulChar.apply_neg_one_mul_self χ, mul_one, map_pow]
    have hcancel_p : (χ ^ n) (-1) * (p : ℂ_[p]) *
        ((quadCharC p * χ⁻¹) (-1) / (p : ℂ_[p]) *
          jacobiSum (quadCharC p * χ ^ (n - 1)) (quadCharC p * χ)) =
        quadCharC p (-1) * χ ((-1 : ZMod p) ^ (n - 1)) *
          jacobiSum (quadCharC p * χ ^ (n - 1)) (quadCharC p * χ) := by
      rw [← hsign]; field_simp [hpC]
    rw [hcancel_p, jacobiSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hneg_sq : ((-1 : ZMod p) ^ (n - 1)) * ((-1 : ZMod p) ^ (n - 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have harg : (-1 : ZMod p) ^ (n - 1) * (y ^ (n - 1) * (1 - y)) * (alphaConst n p * t / 4)⁻¹ =
        4 * y ^ (n - 1) * (1 - y) / ((-1 : ZMod p) ^ (n - 1) * alphaConst n p * t) := by
      calc _ = ((-1 : ZMod p) ^ (n - 1) * (-1 : ZMod p) ^ (n - 1)) *
            (4 * y ^ (n - 1) * (1 - y) / ((-1 : ZMod p) ^ (n - 1) * alphaConst n p * t)) :=
          (by field_simp [h4, mul_ne_zero hα ht, pow_ne_zero _ hm1])
        _ = _ := by rw [hneg_sq, one_mul]
    calc quadCharC p (-1) * χ ((-1 : ZMod p) ^ (n - 1)) *
            ((quadCharC p * χ ^ (n - 1)) y * (quadCharC p * χ) (1 - y)) *
            χ⁻¹ (alphaConst n p * t / 4)
        = (quadCharC p (-1) * quadCharC p y * quadCharC p (1 - y)) *
            (χ ((-1 : ZMod p) ^ (n - 1)) * ((χ ^ (n - 1)) y * χ (1 - y)) *
              χ⁻¹ (alphaConst n p * t / 4)) := by
          simp only [MulChar.mul_apply]; ring
      _ = quadCharC p (y * (y - 1)) *
            χ (4 * y ^ (n - 1) * (1 - y) / ((-1 : ZMod p) ^ (n - 1) * alphaConst n p * t)) := by
          rw [← map_mul, ← map_mul, show (-1 : ZMod p) * y * (1 - y) = y * (y - 1) by ring,
            MulChar.inv_apply', MulChar.pow_apply' _ (by omega), ← map_pow χ y, ← map_mul,
            ← map_mul, ← map_mul, harg]
  have hcond (y : ZMod p) :
      4 * y ^ (n - 1) * (1 - y) / ((-1 : ZMod p) ^ (n - 1) * alphaConst n p * t) = 1 ↔
        (polyFTilde n p t).eval y = 0 := by
    have hα_den : (-1 : ZMod p) ^ (n - 1) * alphaConst n p * t =
        4 * (((n - 1 : ZMod p) ^ (n - 1) * t) / (n : ZMod p) ^ n) := by
      rw [alphaConst_def]; field_simp [pow_ne_zero _ (natCast_ne_zero_zmod hnp.1)]
      rw [← mul_pow]; congr 1; ring
    have hyn : y ^ (n - 1) * (1 - y) = y ^ (n - 1) - y ^ n := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rhs; rw [hn1, pow_succ]
      ring
    rw [div_eq_one_iff_eq hden_ne, hα_den, polyFTilde_eval, mul_assoc 4, hyn]
    refine ⟨fun h ↦ ?_, fun h ↦ by linear_combination -4 * h⟩
    have h4_cancel : (4 : ZMod p) * (y ^ (n - 1) - y ^ n -
        ((n : ZMod p) - 1) ^ (n - 1) * t / (n : ZMod p) ^ n) = 0 := by linear_combination h
    linear_combination -(mul_eq_zero.mp h4_cancel).resolve_left h4
  let _ : HasEnoughRootsOfUnity ℂ_[p] (Monoid.exponent (ZMod p)ˣ) :=
    hasEnoughRootsOfUnity_padicComplex p
  dsimp only [charSumASTerm]
  simp_rw [mul_assoc ((p : ℂ_[p]) * gaussSum (quadCharC p) (AddChar.zmodChar p hζ.pow_eq_one))]
  rw [← Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hsum_y :
      (∑ y : ZMod p, ∑ χ : MulChar (ZMod p) ℂ_[p], quadCharC p (y * (y - 1)) *
          χ (4 * y ^ (n - 1) * (1 - y) / ((-1 : ZMod p) ^ (n - 1) * alphaConst n p * t))) =
        ((p : ℂ_[p]) - 1) *
          ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ (polyFTilde n p t).eval a = 0),
            quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℂ_[p]) := by
    simp_rw [← Finset.mul_sum, sum_mulChar_eq_ite, hcond, mul_ite, mul_zero]
    rw [Finset.sum_filter, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [quadCharC_apply]; ring
    · simp
  rw [hsum_y]; ring

end Prop53

/-- **Proposition 5.3**: evaluation of the character sum `charSumA` in
terms of the roots of `polyFTilde n p t` and `betaFactor n p t`. -/
theorem charSumA_eq {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hndvd : ¬ p ∣ n * (n - 1))
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} (ht : t ≠ 0) :
    charSumA n p ζ t =
      (p : ℂ_[p]) * ((p : ℂ_[p]) - 1) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
          (AddChar.zmodChar p hζ.pow_eq_one) *
        ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ (polyFTilde n p t).eval a = 0),
          quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℂ_[p]) +
      ((p : ℂ_[p]) - 1) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
          (AddChar.zmodChar p hζ.pow_eq_one) *
        (betaFactor n p t : ℂ_[p]) := by
  classical
  have hp2 : p ≠ 2 := prime_ne_two_of_not_dvd_mul_pred hndvd
  let _ : Fintype (MulChar (ZMod p) ℂ_[p]) := Fintype.ofFinite _
  rw [charSumA_def hζ]
  set ψ := AddChar.zmodChar p hζ.pow_eq_one
  change ∑ χ : MulChar (ZMod p) ℂ_[p], charSumATerm n p ψ t χ = _
  have hdecomp : ∑ χ : MulChar (ZMod p) ℂ_[p], charSumATerm n p ψ t χ =
      ∑ χ : MulChar (ZMod p) ℂ_[p], charSumASTerm n p ψ t χ +
        ∑ χ : MulChar (ZMod p) ℂ_[p], (charSumATerm n p ψ t χ - charSumASTerm n p ψ t χ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : ∑ χ : MulChar (ZMod p) ℂ_[p], (charSumATerm n p ψ t χ - charSumASTerm n p ψ t χ) =
      ((p : ℂ_[p]) - 1) * gaussSum (quadCharC p) ψ * (betaFactor n p t : ℂ_[p]) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar (ZMod p) ℂ_[p])),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨quadCharC_ne_one hp2, Finset.mem_univ _⟩)]
    have hrest : ∑ χ ∈ (Finset.univ.erase (1 : MulChar (ZMod p) ℂ_[p])).erase (quadCharC p),
        (charSumATerm n p ψ t χ - charSumASTerm n p ψ t χ) = 0 := Finset.sum_eq_zero fun χ hχ ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hχ
      exact sub_eq_zero.mpr (charSumA_term_eq_of_ne hn3 hp2 hζ t hχ.2.1 hχ.1)
    rw [hrest, add_zero]
    exact charSumA_term_sub_one_add_quad hn3 hp2 hndvd hζ ht
  rw [hdecomp, charSumA_S_sum_eq hn3 hp2 hndvd hζ ht, hdiff]; rfl

section Prop54

private noncomputable def gammaQ {p : ℕ} [Fact p.Prime] (q : ℚ) : ℚ_[p] :=
  if h : ¬ p ∣ q.den then
    ((PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat q h) : ℤ_[p]) : ℚ_[p])
  else 0

private lemma gammaQ_eq {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    ((PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat q hq) : ℤ_[p]) : ℚ_[p]) =
      gammaQ (p := p) q := by dsimp only [gammaQ]; split_ifs; rfl

private noncomputable def gammaRat {p : ℕ} [Fact p.Prime] (q : ℚ) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (gammaQ (p := p) q)

private lemma gammaRat_eq {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat q hq)) =
      gammaRat (p := p) q := by rw [PadicInt.toPadicComplex_apply, gammaRat, gammaQ_eq hq]

private lemma gammaRat_map_gammaQ {p : ℕ} [Fact p.Prime] (q : ℚ) :
    algebraMap ℚ_[p] ℂ_[p] (gammaQ (p := p) q) = gammaRat (p := p) q := rfl

private lemma gammaRat_ne_zero {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    gammaRat (p := p) q ≠ 0 := by
  rw [← gammaRat_eq hq]; intro h0
  exact (PadicInt.isUnit_moritaGamma _).ne_zero
    (PadicInt.toPadicComplex_injective (p := p) (h0.trans (map_zero _).symm))

private lemma prod_zpow_fin {α R : Type*} [CommGroupWithZero R] (s : Finset α) {x : R}
    (hx : x ≠ 0) (f : α → ℤ) : ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private def gTildeA (n k : ℕ) : ℚ :=
  if k = 0 then (1 / 2 : ℚ)
  else (((2 * (k - 1) + 1 : ℕ) : ℚ) / (2 * ((n - 1 : ℕ) : ℚ)))

private def gTildeB (n : ℕ) (k : Fin n) : ℚ := ((k : ℚ) / (n : ℚ))

private lemma gTildeA_fract {n : ℕ} (hn3 : 3 ≤ n) (k : Fin n) :
    Int.fract (gTildeA n k) = gTildeA n k := by
  rw [gTildeA]; split_ifs
  · exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  · refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
    have hden : (0 : ℚ) < 2 * ((n - 1 : ℕ) : ℚ) := by
      have : (2 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
      linarith
    rw [div_lt_one hden]
    exact_mod_cast (by have := k.isLt; omega : 2 * ((k : ℕ) - 1) + 1 < 2 * (n - 1))

private lemma fin_neg_rat_div_eq {n : ℕ} [NeZero n] (k : Fin n) :
    Int.fract (-((k : ℕ) : ℚ) / (n : ℚ)) = ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) ∧
      ∃ c : ℤ, -((k : ℕ) : ℚ) / (n : ℚ) = ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) + (c : ℚ) := by
  have hn_q_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0; exact ⟨by simp, 0, by simp⟩
  · have hk_val : ((-k : Fin n) : ℕ) = n - (k : ℕ) := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    have hc : -((k : ℕ) : ℚ) / (n : ℚ) =
        ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) + ((-1 : ℤ) : ℚ) := by
      rw [hk_val, Nat.cast_sub k.isLt.le]; field_simp [hn_q_pos.ne']; ring
    have hlt1 : (((-k : Fin n) : ℕ) : ℚ) / (n : ℚ) < 1 := by
      rw [div_lt_one hn_q_pos]; exact_mod_cast (-k).isLt
    exact ⟨by rw [hc, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity, hlt1⟩], -1, hc⟩

private lemma prod_gTildeA {n : ℕ} (hn3 : 3 ≤ n) {M : Type*} [CommMonoid M] (F : ℚ → M) :
    (∏ k : Fin n, F (gTildeA n k)) =
      F (1 / 2) * ∏ h ∈ Finset.range (n - 1),
        F ((1 + 2 * (h : ℚ)) / (2 * ((n - 1 : ℕ) : ℚ))) := by
  let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← Fintype.prod_equiv eFin _ _ (fun _ ↦ rfl), Fin.prod_univ_succ]
  simp only [eFin, finCongr_apply, Fin.val_zero, Fin.val_succ, Fin.val_cast]
  rw [Fin.prod_univ_eq_prod_range (fun h ↦ F (gTildeA n (h + 1))) (n - 1)]
  congr 1
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  simp [gTildeA]; congr 1; ring

private lemma prod_gTildeB_shift {n : ℕ} (hn : 0 < n) (x : ℚ) {M : Type*} [CommMonoid M]
    (F : ℚ → M) :
    (∏ k : Fin n, F (Int.fract (-gTildeB n k + x))) =
      ∏ h ∈ Finset.range n, F (Int.fract ((h : ℚ) / (n : ℚ) + x)) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← Fin.prod_univ_eq_prod_range]
  calc (∏ k : Fin n, F (Int.fract (-gTildeB n k + x)))
      = ∏ k : Fin n, F (Int.fract ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ) + x)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        obtain ⟨c, hc⟩ := (fin_neg_rat_div_eq k).2
        rw [gTildeB, ← neg_div, hc, add_right_comm, Int.fract_add_intCast]
    _ = ∏ k : Fin n, F (Int.fract (((k : ℕ) : ℚ) / (n : ℚ) + x)) :=
        Fintype.prod_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ rfl

private noncomputable def gTildeTerm (n p : ℕ) [Fact p.Prime] (t : ZMod p) (j : ℕ) : ℚ_[p] :=
  (-1 : ℚ_[p]) ^ (j * n) *
    ((((PadicInt.teichmullerMulChar p)⁻¹ ^ j) t : ℤ_[p]) : ℚ_[p]) *
    ∏ k : Fin n,
      (-(p : ℚ_[p])) ^
          (-(⌊Int.fract (gTildeA n k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
            ⌊Int.fract (-gTildeB n k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) *
        (gammaQ (p := p) (Int.fract (gTildeA n k - (j : ℚ) / ((p : ℚ) - 1))) /
          gammaQ (p := p) (Int.fract (gTildeA n k))) *
        (gammaQ (p := p) (Int.fract (-gTildeB n k + (j : ℚ) / ((p : ℚ) - 1))) /
          gammaQ (p := p) (Int.fract (-gTildeB n k)))

private lemma padicGTilde_eq_sum {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n * (n - 1)) (t : ZMod p) :
    padicGTilde n p t =
      (-1 : ℚ_[p]) / ((p : ℚ_[p]) - 1) *
        ∑ j ∈ Finset.range (p - 1), gTildeTerm n p t j := by
  have hden := padicGTilde_not_dvd_den (n := n) (p := p) hp2
    (not_dvd_and_pred hndvd).1 (not_dvd_and_pred hndvd).2
  rw [padicGTilde_def, padicHypergeom_eq_of_not_dvd hden.1 hden.2 t]
  congr 2; ext j; congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [gammaQ_eq, mul_div_assoc]; rfl

private lemma gTildeTerm_zero {n p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n * (n - 1)) {t : ZMod p} (ht : t ≠ 0) :
    gTildeTerm n p t 0 = 1 := by
  have hden := padicGTilde_not_dvd_den (n := n) (p := p) hp2
    (not_dvd_and_pred hndvd).1 (not_dvd_and_pred hndvd).2
  dsimp only [gTildeTerm]
  rw [zero_mul, pow_zero, pow_zero, MulChar.one_apply ht.isUnit, PadicInt.coe_one, one_mul, one_mul]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hflA : ⌊Int.fract (gTildeA n k)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hflB : ⌊Int.fract (-gTildeB n k)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  simp only [map_mul, map_div₀, map_one, Nat.cast_zero, zero_div, sub_zero, add_zero, hflA, hflB,
    neg_zero, zpow_zero, one_mul, gammaRat_map_gammaQ]
  have hA_ne : gammaRat (p := p) (Int.fract (gTildeA n k)) ≠ 0 :=
    gammaRat_ne_zero (PadicInt.GrossKoblitz.not_dvd_den_fract (hden.1 k))
  have hB_ne : gammaRat (p := p) (Int.fract (-gTildeB n k)) ≠ 0 :=
    gammaRat_ne_zero (PadicInt.GrossKoblitz.not_dvd_den_fract
      (PadicInt.GrossKoblitz.not_dvd_den_neg (hden.2 k)))
  rw [div_self hA_ne, div_self hB_ne, mul_one]

private lemma floor_mul_prime_sub_one_fract {p : ℕ} [hp : Fact p.Prime] (m : ℤ) (q : ℚ)
    (hmq : ((p : ℚ) - 1) * q = (m : ℚ)) :
    (Nat.floor (((p : ℚ) - 1) * Int.fract q) : ℤ) = m - ((p - 1 : ℕ) : ℤ) * ⌊q⌋ := by
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hp1_z : (((p - 1 : ℕ) : ℤ) : ℚ) = (p : ℚ) - 1 := by
    rw [Int.cast_natCast, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have hint : ((p : ℚ) - 1) * Int.fract q = ((m - ((p - 1 : ℕ) : ℤ) * ⌊q⌋ : ℤ) : ℚ) := by
    rw [Int.fract, mul_sub, hmq]; simp only [Int.cast_sub, Int.cast_mul, hp1_z]
  have hnn : 0 ≤ m - ((p - 1 : ℕ) : ℤ) * ⌊q⌋ := by
    exact_mod_cast hint ▸ mul_nonneg hp1_q_pos.le (Int.fract_nonneg _)
  have hnat : ((p : ℚ) - 1) * Int.fract q =
      (((m - ((p - 1 : ℕ) : ℤ) * ⌊q⌋).toNat : ℕ) : ℚ) := by
    rw [hint]; conv_rhs => rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hnat, Nat.floor_natCast, Int.toNat_of_nonneg hnn]

private lemma gTilde_exponent_eq {n p j : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hp2 : p ≠ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ p - 2) :
    (Nat.floor (((p : ℚ) - 1) * Int.fract ((1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1))) :
        ℤ) +
      (Nat.floor (((p : ℚ) - 1) * Int.fract ((n * j : ℚ) / ((p : ℚ) - 1))) : ℤ) +
      (Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1))) : ℤ) +
      (Nat.floor (((p : ℚ) - 1) * Int.fract ((-2 * (j : ℚ)) / ((p : ℚ) - 1))) : ℤ) =
    (((p - 1) / 2 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) *
      (1 - ∑ k : Fin n, (⌊Int.fract (gTildeA n k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
        ⌊Int.fract (-gTildeB n k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) := by
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hs_q := half_prime_sub_one_div hp2
  set s : ℕ := (p - 1) / 2
  have he1 : (Nat.floor (((p : ℚ) - 1) *
        Int.fract ((1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1))) : ℤ) =
      ((s : ℤ) - ((n - 1 : ℕ) : ℤ) * (j : ℤ)) -
        ((p - 1 : ℕ) : ℤ) * ⌊(1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1)⌋ := by
    refine floor_mul_prime_sub_one_fract ((s : ℤ) - ((n - 1 : ℕ) : ℤ) * (j : ℤ)) _ ?_
    rw [← hs_q, mul_sub, mul_div_cancel₀ _ hp1_q_pos.ne', mul_div_cancel₀ _ hp1_q_pos.ne']
    push_cast; ring
  have he2 : (Nat.floor (((p : ℚ) - 1) * Int.fract ((n * j : ℚ) / ((p : ℚ) - 1))) : ℤ) =
      ((n : ℤ) * (j : ℤ)) - ((p - 1 : ℕ) : ℤ) * ⌊(n * j : ℚ) / ((p : ℚ) - 1)⌋ :=
    floor_mul_prime_sub_one_fract ((n : ℤ) * (j : ℤ)) _ (by
      rw [mul_div_cancel₀ _ hp1_q_pos.ne']; push_cast; rfl)
  have he3 : (Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1))) : ℤ) = (j : ℤ) := by
    have hj_lt : (j : ℚ) / ((p : ℚ) - 1) < 1 := by
      rw [div_lt_one hp1_q_pos]
      have h1 : (j : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : j < p - 1)
      rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
    rw [Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hp1_q_pos.le, hj_lt⟩,
      mul_div_cancel₀ _ hp1_q_pos.ne', Nat.floor_natCast]
  have he4 : (Nat.floor (((p : ℚ) - 1) * Int.fract ((-2 * (j : ℚ)) / ((p : ℚ) - 1))) : ℤ) =
      (-2 * (j : ℤ)) - ((p - 1 : ℕ) : ℤ) * ⌊(-2 * (j : ℚ)) / ((p : ℚ) - 1)⌋ :=
    floor_mul_prime_sub_one_fract (-2 * (j : ℤ)) _ (by
      rw [mul_div_cancel₀ _ hp1_q_pos.ne']; push_cast; rfl)
  have hsumA : ∑ k : Fin n, ⌊Int.fract (gTildeA n k) - (j : ℚ) / ((p : ℚ) - 1)⌋ =
      ⌊(1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
        ⌊(1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1)⌋ := by
    let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    rw [← Fintype.sum_equiv eFin _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
    simp only [eFin, finCongr_apply, Fin.val_zero, Fin.val_succ, Fin.val_cast]
    rw [Fin.sum_univ_eq_sum_range (fun h ↦ ⌊Int.fract (gTildeA n (h + 1)) -
      (j : ℚ) / ((p : ℚ) - 1)⌋) (n - 1)]
    congr 1
    · rw [gTildeA_fract hn3 ⟨0, by omega⟩]; simp [gTildeA]
    · rw [floor_half_sub_mul_div_sub_one (by omega : 0 < n - 1) j]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh' : h + 1 < n := by rw [Finset.mem_range] at hh; omega
      rw [gTildeA_fract hn3 ⟨h + 1, hh'⟩]
      simp [gTildeA]; congr 2; ring
  have hsumB : ∑ k : Fin n, ⌊Int.fract (-gTildeB n k) + (j : ℚ) / ((p : ℚ) - 1)⌋ =
      ⌊(n * j : ℚ) / ((p : ℚ) - 1)⌋ := by
    have : NeZero n := ⟨by omega⟩
    rw [floor_mul_div_sub_one (by omega : 0 < n) j, ← Fin.sum_univ_eq_sum_range]
    calc (∑ k : Fin n, ⌊Int.fract (-gTildeB n k) + (j : ℚ) / ((p : ℚ) - 1)⌋)
        = ∑ k : Fin n, ⌊((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) + (j : ℚ) / ((p : ℚ) - 1)⌋ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [gTildeB, ← neg_div, (fin_neg_rat_div_eq k).1]
      _ = ∑ k : Fin n, ⌊((k : ℕ) : ℚ) / (n : ℚ) + (j : ℚ) / ((p : ℚ) - 1)⌋ :=
          Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ rfl
  rw [he1, he2, he3, he4, floor_neg_two_mul_div_sub_one hp2 hj1 hj2, Finset.sum_add_distrib,
    hsumA, hsumB, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by
      rw [Int.ofNat_sub (by omega : 1 ≤ n)]; rfl]
  ring

private lemma half_sub_mul_div_decomp {p m j : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    let num := (((p - 1) / 2 : ℕ) : ℤ) - (m : ℤ) * (j : ℤ)
    let q := num / ((p - 1 : ℕ) : ℤ)
    let r := (num % ((p - 1 : ℕ) : ℤ)).toNat
    (1 / 2 : ℚ) - ((m : ℕ) * j : ℚ) / ((p : ℚ) - 1) = (r : ℚ) / ((p : ℚ) - 1) + (q : ℚ) ∧
      r < p - 1 ∧
      Int.fract ((1 / 2 : ℚ) - ((m : ℕ) * j : ℚ) / ((p : ℚ) - 1)) = (r : ℚ) / ((p : ℚ) - 1) := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hs_q := half_prime_sub_one_div hp2
  intro num q r
  have hp1_z_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := Nat.cast_pos.mpr hp1_pos
  have hr_cast : (r : ℤ) = num % ((p - 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp1_z_pos.ne')
  have hr_lt : r < p - 1 := by have := Int.emod_lt_of_pos num hp1_z_pos; omega
  have h1 : (1 / 2 : ℚ) - ((m : ℕ) * j : ℚ) / ((p : ℚ) - 1) =
      (r : ℚ) / ((p : ℚ) - 1) + (q : ℚ) := by
    have hid := (Int.mul_ediv_add_emod num ((p - 1 : ℕ) : ℤ)).symm
    have hq : (num : ℚ) = ((p : ℚ) - 1) * (q : ℚ) + (r : ℚ) := by
      have hq' : (num : ℚ) = (((p - 1 : ℕ) : ℤ) : ℚ) * (q : ℚ) +
          ((num % ((p - 1 : ℕ) : ℤ) : ℤ) : ℚ) := by exact_mod_cast hid
      rwa [Int.cast_natCast, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one, ← hr_cast,
        Int.cast_natCast] at hq'
    have hnum_q : (1 / 2 : ℚ) - ((m : ℕ) * j : ℚ) / ((p : ℚ) - 1) =
        (num : ℚ) / ((p : ℚ) - 1) := by
      rw [← hs_q]; dsimp only [num]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp [hp1_q_pos.ne']
    rw [hnum_q, hq]; field_simp [hp1_q_pos.ne']; ring
  have hr_q_lt : (r : ℚ) / ((p : ℚ) - 1) < 1 := by
    rw [div_lt_one hp1_q_pos]
    have hlt_q : (r : ℚ) < ((p - 1 : ℕ) : ℚ) := Nat.cast_lt.mpr hr_lt
    rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at hlt_q
  refine ⟨h1, hr_lt, ?_⟩
  rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity, hr_q_lt⟩]

private lemma charSumA_gamma_a_mul {n p j : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hp2 : p ≠ 2)
    (hn1 : ¬ p ∣ n - 1) :
    gammaRat (p := p) (Int.fract (1 / 2 - ((n - 1 : ℕ) * j : ℚ) / (p - 1))) *
      (∏ h ∈ Finset.range (n - 1),
        gammaRat (p := p) ((1 + 2 * (h : ℚ)) / (2 * ((n - 1 : ℕ) : ℚ)))) =
      PadicInt.toPadicComplex p ((PadicInt.teichmullerMulChar p (n - 1 : ℕ)) ^ ((n - 1) * j)) *
        gammaRat (p := p) (1 / 2 : ℚ) *
        ∏ h ∈ Finset.range (n - 1), gammaRat (p := p)
          (Int.fract ((1 + 2 * (h : ℚ)) / (2 * ((n - 1 : ℕ) : ℚ)) - (j : ℚ) / (p - 1))) := by
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hs_q := half_prime_sub_one_div hp2
  have hs2 : 2 * ((p - 1) / 2) = p - 1 :=
    (mul_comm 2 _).trans (Nat.div_mul_cancel
      (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one).two_dvd)
  set s : ℕ := (p - 1) / 2
  set m : ℕ := n - 1
  have hm_pos : 0 < m := by omega
  have hm_z_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  set num1 : ℤ := (s : ℤ) - (m : ℤ) * (j : ℤ)
  set q1 : ℤ := num1 / ((p - 1 : ℕ) : ℤ)
  set r1 : ℕ := (num1 % ((p - 1 : ℕ) : ℤ)).toNat
  obtain ⟨hid_1, hr1_lt, hfract1⟩ := half_sub_mul_div_decomp (p := p) (m := m) (j := j) hp2
  have hp1_z_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt)
  have hr1_cast : (r1 : ℤ) = num1 % ((p - 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp1_z_pos.ne')
  have hA := congrArg (PadicInt.toPadicComplex p)
    (moritaGamma_mul_formula (p := p) hm_pos hn1 hr1_lt.le)
  have hB := congrArg (PadicInt.toPadicComplex p)
    (moritaGamma_mul_formula (p := p) hm_pos hn1 (by omega : s ≤ p - 1))
  simp only [map_mul, map_prod, gammaRat_eq] at hA hB
  have hmod_cast (z : ℤ) : ((z % (m : ℤ)).toNat : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm_z_pos.ne')
  have hmod_lt (z : ℤ) : (z % (m : ℤ)).toNat < m := by
    have := Int.emod_lt_of_pos z hm_z_pos; have := hmod_cast z; omega
  have hA_lhs :
      (∏ h ∈ Finset.range m, gammaRat (p := p) (((r1 : ℚ) / (p - 1) + h) / m)) =
        ∏ h ∈ Finset.range m, gammaRat (p := p)
          (Int.fract ((1 + 2 * (h : ℚ)) / (2 * (m : ℚ)) - (j : ℚ) / (p - 1))) := by
    let σ : ℕ → ℕ := fun h ↦ ((q1 + (h : ℤ)) % (m : ℤ)).toNat
    let τ : ℕ → ℕ := fun h' ↦ (((h' : ℤ) - q1) % (m : ℤ)).toNat
    symm
    refine Finset.prod_bij' (fun h _ ↦ σ h) (fun h' _ ↦ τ h')
      (fun h _ ↦ Finset.mem_range.mpr (hmod_lt _))
      (fun h' _ ↦ Finset.mem_range.mpr (hmod_lt _))
      (fun h hh ↦ by
        rw [Finset.mem_range] at hh; dsimp only [σ, τ]
        rw [hmod_cast, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg h) (Int.ofNat_lt.mpr hh), Int.toNat_natCast])
      (fun h' hh' ↦ by
        rw [Finset.mem_range] at hh'; dsimp only [σ, τ]
        rw [hmod_cast, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
          Int.emod_eq_of_lt (Int.natCast_nonneg h') (Int.ofNat_lt.mpr hh'), Int.toNat_natCast])
      (fun h _ ↦ ?_)
    congr 1
    have hid_m : (q1 : ℚ) + (h : ℚ) =
        (m : ℚ) * (((q1 + (h : ℤ)) / (m : ℤ) : ℤ) : ℚ) + (σ h : ℚ) := by
      exact_mod_cast (by rw [hmod_cast]; exact (Int.mul_ediv_add_emod (q1 + (h : ℤ)) (m : ℤ)).symm)
    have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hrew : (1 + 2 * (h : ℚ)) / (2 * (m : ℚ)) - (j : ℚ) / ((p : ℚ) - 1) =
        ((r1 : ℚ) / ((p : ℚ) - 1) + (σ h : ℚ)) / (m : ℚ) + ((q1 + (h : ℤ)) / (m : ℤ) : ℤ) := by
      calc _ = (((1 / 2 : ℚ) - ((m : ℕ) * j : ℚ) / ((p : ℚ) - 1)) + (h : ℚ)) / (m : ℚ) := by
            field_simp [hm_q, hp1_q_pos.ne']; ring
        _ = ((r1 : ℚ) / ((p : ℚ) - 1) + ((q1 : ℚ) + (h : ℚ))) / (m : ℚ) := by rw [hid_1, add_assoc]
        _ = _ := by rw [hid_m]; field_simp [hm_q]; ring
    have hσ_le : (σ h : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast (hmod_lt (q1 + (h : ℤ)))
    have hr1_lt1 : (r1 : ℚ) / ((p : ℚ) - 1) < 1 := by
      rw [div_lt_one hp1_q_pos]
      have hlt_q : (r1 : ℚ) < ((p - 1 : ℕ) : ℚ) := Nat.cast_lt.mpr hr1_lt
      rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at hlt_q
    rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity, by
      rw [div_lt_one (Nat.cast_pos.mpr hm_pos)]; linarith⟩]
  have hB_lhs :
      (∏ h ∈ Finset.range m, gammaRat (p := p) (((s : ℚ) / (p - 1) + h) / m)) =
        ∏ h ∈ Finset.range m, gammaRat (p := p) ((1 + 2 * (h : ℚ)) / (2 * (m : ℚ))) :=
    Finset.prod_congr rfl fun h _ ↦ by rw [hs_q]; congr 1; field_simp
  rw [hA_lhs, ← hfract1] at hA
  rw [hB_lhs, hs_q] at hB
  set ωm := PadicInt.teichmullerMulChar p (m : ℕ)
  have hω_exp_eq : ωm ^ r1 * ωm ^ (m * j) = ωm ^ s := by
    let um : ℤ_[p]ˣ := PadicInt.teichmullerUnits p
      (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hn1).symm)
    have hum : ωm = (um : ℤ_[p]) := by
      rw [← PadicInt.teichmullerMulChar_coe_unit, ZMod.coe_unitOfCoprime]
    have hum1 : um ^ ((p - 1 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, PadicInt.teichmullerUnits_pow_sub_one]
    have hexp : ((r1 : ℕ) : ℤ) + ((m * j : ℕ) : ℤ) = (s : ℤ) - ((p - 1 : ℕ) : ℤ) * q1 := by
      have hid := (Int.mul_ediv_add_emod num1 ((p - 1 : ℕ) : ℤ)).symm
      dsimp only [num1] at hid; rw [← hr1_cast] at hid; push_cast; linarith
    have hu_eq : um ^ ((r1 : ℕ) : ℤ) * um ^ ((m * j : ℕ) : ℤ) = um ^ (s : ℤ) := by
      rw [← zpow_add, hexp, zpow_sub, zpow_mul, hum1, one_zpow, inv_one, mul_one]
    rw [hum, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    rw [← zpow_natCast um r1, ← zpow_natCast um (m * j), hu_eq, zpow_natCast,
      Units.val_pow_eq_pow_val]
  have hω_s_sq : ωm ^ s * ωm ^ s = 1 := by
    rw [← pow_add, ← two_mul, hs2]
    exact PadicInt.teichmullerMulChar_pow_sub_one (natCast_ne_zero_zmod hn1)
  have hωC_sq : PadicInt.toPadicComplex p (ωm ^ s) * PadicInt.toPadicComplex p (ωm ^ s) = 1 := by
    rw [← map_mul, hω_s_sq, map_one]
  have hωC_exp : PadicInt.toPadicComplex p (ωm ^ r1) * PadicInt.toPadicComplex p (ωm ^ (m * j)) =
      PadicInt.toPadicComplex p (ωm ^ s) := by rw [← map_mul, hω_exp_eq]
  set G1 := gammaRat (p := p) (Int.fract (1 / 2 - ((m : ℕ) * j : ℚ) / (p - 1)))
  set PI := ∏ h ∈ Finset.Ico 1 m, gammaRat (p := p) ((h : ℚ) / m)
  set PP := ∏ h ∈ Finset.range m, gammaRat (p := p) ((1 + 2 * (h : ℚ)) / (2 * (m : ℚ)))
  set PR := ∏ h ∈ Finset.range m, gammaRat (p := p)
    (Int.fract ((1 + 2 * (h : ℚ)) / (2 * (m : ℚ)) - (j : ℚ) / (p - 1)))
  set GH := gammaRat (p := p) (1 / 2 : ℚ)
  calc G1 * PP = G1 * (PadicInt.toPadicComplex p (ωm ^ s) * GH * PI) := by rw [hB]
    _ = GH * (PadicInt.toPadicComplex p (ωm ^ s) * G1 * PI) := by
        calc _ = PadicInt.toPadicComplex p (ωm ^ s) * GH *
              (G1 * (PadicInt.toPadicComplex p (ωm ^ s) *
                PadicInt.toPadicComplex p (ωm ^ s)) * PI) := by rw [hωC_sq, mul_one]; ring
          _ = _ := by rw [hωC_sq, mul_one]; ring
    _ = PadicInt.toPadicComplex p (ωm ^ (m * j)) * GH *
          (PadicInt.toPadicComplex p (ωm ^ r1) * G1 * PI) := by rw [← hωC_exp]; ring
    _ = PadicInt.toPadicComplex p (ωm ^ (m * j)) * GH * PR := by rw [hA]

private lemma morita_gamma_ratio_identity {K : Type*} [Field K]
    {Γhalf Γa Γnj Γj Γneg2j PA0 PAsh PB0 PBsh Γ12sh Γrefl ωm ωn ω4 Tt sj sn sjn : K}
    (hΓ : Γhalf ≠ 0) (hA0 : PA0 ≠ 0) (hB0 : PB0 ≠ 0) (hm : ωm ≠ 0) (hn : ωn ≠ 0)
    (hga : Γa * PA0 = ωm * Γhalf * PAsh) (hgb : ωn * Γnj * PB0 = PBsh)
    (hgc : ω4⁻¹ * Γneg2j * Γhalf = Γ12sh * Γrefl) (hgr : Γrefl * Γj = -sj)
    (hsgn : sj * sn = sjn) :
    Γa * Γnj * Γj * Γneg2j * (ω4⁻¹ * sn * ωm⁻¹ * ωn * Tt) =
      -(Γhalf * (sjn * Tt * (Γ12sh * PAsh / (Γhalf * PA0)) * (PBsh / PB0))) := by
  have e1 : Γa = ωm * Γhalf * PAsh / PA0 := eq_div_of_mul_eq hA0 hga
  have e2 : Γnj = PBsh / (ωn * PB0) :=
    eq_div_of_mul_eq (mul_ne_zero hn hB0) (by linear_combination hgb)
  have e3 : ω4⁻¹ * Γneg2j = Γ12sh * Γrefl / Γhalf := eq_div_of_mul_eq hΓ hgc
  calc Γa * Γnj * Γj * Γneg2j * (ω4⁻¹ * sn * ωm⁻¹ * ωn * Tt)
      = (Γa * ωm⁻¹) * (ωn * Γnj) * ((ω4⁻¹ * Γneg2j) * Γj) * sn * Tt := by ring
    _ = ((ωm * Γhalf * PAsh / PA0) * ωm⁻¹) * (ωn * (PBsh / (ωn * PB0))) *
          ((Γ12sh * Γrefl / Γhalf) * Γj) * sn * Tt := by rw [e1, e2, e3]
    _ = Γhalf * (PAsh / PA0) * (PBsh / PB0) * (Γ12sh * (Γrefl * Γj) / Γhalf) * sn * Tt := by
        field_simp [hΓ, hA0, hB0, hm, hn]
    _ = -(Γhalf * ((sj * sn) * Tt * (Γ12sh * PAsh / (Γhalf * PA0)) * (PBsh / PB0))) := by
        rw [hgr]; field_simp [hΓ, hA0, hB0]
    _ = _ := by rw [hsgn]

private lemma term_algebra_assoc {K : Type*} [CommRing K]
    (p1 p2 p3 p4 Ga Gnj Gj Gneg o4 m1 om on T : K) :
    (p1 * Ga) * (p2 * Gnj) * (p3 * Gj) * (p4 * Gneg) * (o4 * m1 * om * on * T) =
      (p1 * p2 * p3 * p4) * (Ga * Gnj * Gj * Gneg * (o4 * m1 * om * on * T)) := by ring

private lemma charSumA_term_teichmuller {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n)
    (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n * (n - 1)) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {t : ZMod p} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 2) :
    charSumATerm n p (AddChar.zmodChar p hζ.pow_eq_one) t (PadicComplex.teichmullerMulChar p ^ j) =
      -(p : ℂ_[p]) * gaussSum (quadCharC p) (AddChar.zmodChar p hζ.pow_eq_one) *
        algebraMap ℚ_[p] ℂ_[p] (gTildeTerm n p t j) := by
  have hnp := not_dvd_and_pred hndvd
  have h2_dvd : ¬ p ∣ 2 := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  have hs_q := half_prime_sub_one_div hp2
  set s : ℕ := (p - 1) / 2
  set ω := PadicComplex.teichmullerMulChar p
  set ω₀ := PadicInt.teichmullerMulChar p
  set π := PadicComplex.dworkUniformizer hζ
  have hπ_ne : π ≠ 0 := PadicComplex.dworkUniformizer_ne_zero hζ
  have hchar1 : quadCharC p * (ω ^ j) ^ (n - 1) =
      ω⁻¹ ^ ((s : ℤ) - (((n - 1) * j : ℕ) : ℤ)) := by
    have hω_pow : ω ^ (p - 1) = 1 :=
      PadicComplex.orderOf_teichmullerMulChar p ▸ pow_orderOf_eq_one _
    have hs2 : s + s = p - 1 := by
      have := Nat.div_mul_cancel
        (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one).two_dvd; omega
    have hωs_inv : ω ^ s = ω⁻¹ ^ (s : ℤ) := by
      rw [zpow_natCast, inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, hs2, hω_pow]
    have hφ : quadCharC p = ω⁻¹ ^ (s : ℤ) := by
      change (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) = _
      rw [← PadicComplex.teichmullerMulChar_pow_half hp2, hωs_inv]
    have h2 : (ω ^ j) ^ (n - 1) = ω⁻¹ ^ (-(((n - 1) * j : ℕ) : ℤ)) := by
      rw [← pow_mul, mul_comm j (n - 1), zpow_neg, inv_zpow, inv_inv, zpow_natCast]
    rw [hφ, h2, ← zpow_add, sub_eq_add_neg]
  have hchar2 : ((ω ^ j)⁻¹ ^ n) = ω⁻¹ ^ (((n * j : ℕ) : ℤ)) := by
    rw [← inv_pow, ← pow_mul, mul_comm j n, zpow_natCast]
  have hchar3 : (ω ^ j)⁻¹ = ω⁻¹ ^ (j : ℤ) := by rw [← inv_pow, zpow_natCast]
  have hchar4 : (ω ^ j) ^ 2 = ω⁻¹ ^ (-(((2 * j : ℕ) : ℤ))) := by
    rw [← pow_mul, mul_comm j 2, zpow_neg, inv_zpow, inv_inv, zpow_natCast]
  have hq_gk : gaussSum (quadCharC p) (AddChar.zmodChar p hζ.pow_eq_one) =
      -π ^ s * gammaRat (p := p) (1 / 2 : ℚ) := by
    have h12 : (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
    rw [h12, ← gammaRat_eq (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
      (PadicInt.GrossKoblitz.not_dvd_den_natCast 1) h2_dvd)]
    exact grossKoblitz_quadraticChar hp2 hζ
  dsimp only [charSumATerm]
  rw [hchar1, hchar2, hchar3, hchar4]
  dsimp only [ω]
  dsimp only [π] at hq_gk
  rw [grossKoblitz_gaussSum hζ _, grossKoblitz_gaussSum hζ _,
    grossKoblitz_gaussSum hζ _, grossKoblitz_gaussSum hζ _, hq_gk]
  simp_rw [gammaRat_eq]
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hq1 : ((((s : ℤ) - (((n - 1) * j : ℕ) : ℤ) : ℤ) : ℚ) / ((p : ℚ) - 1)) =
      (1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1) := by
    push_cast; rw [← hs_q]; field_simp [hp1_q_pos.ne']
  have hq2 : ((((n * j : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1)) = (n * j : ℚ) / ((p : ℚ) - 1) := by
    push_cast; rfl
  have hq3 : (((j : ℤ) : ℚ) / ((p : ℚ) - 1)) = (j : ℚ) / ((p : ℚ) - 1) := by push_cast; rfl
  have hq4 : (((-(((2 * j : ℕ) : ℤ)) : ℤ) : ℚ) / ((p : ℚ) - 1)) =
      (-2 * (j : ℚ)) / ((p : ℚ) - 1) := by push_cast; ring
  simp_rw [hq1, hq2, hq3, hq4]
  have hga := charSumA_gamma_a_mul hn3 hp2 hnp.2 (j := j)
  have hgb := congrArg (PadicInt.toPadicComplex p)
    (moritaGamma_fract_pos_mul (p := p) (t := n) (j := j) (by omega) hnp.1 hj2)
  have hgc := congrArg (PadicInt.toPadicComplex p)
    (moritaGamma_fract_neg_mul (p := p) (t := 2) (j := j) two_pos h2_dvd hj2)
  have hgr := congrArg (PadicInt.toPadicComplex p) (moritaGamma_fract_refl (p := p) hj1 hj2)
  simp only [map_mul, map_prod, gammaRat_eq] at hgb hgc
  simp only [map_mul, map_neg, map_pow, gammaRat_eq] at hgr
  have hc_ω : ∀ z : ZMod p, ω z = PadicInt.toPadicComplex p (ω₀ z) :=
    fun z ↦ PadicComplex.teichmullerMulChar_apply z
  have h4_zpow : PadicInt.toPadicComplex p (((PadicInt.teichmullerUnits p
      (ZMod.unitOfCoprime 2 (hp.out.coprime_iff_not_dvd.mpr h2_dvd).symm) ^
        (-(2 * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p])) =
      (PadicInt.toPadicComplex p (ω₀ 4 ^ j))⁻¹ := by
    set u2 : ℤ_[p]ˣ := PadicInt.teichmullerUnits p
      (ZMod.unitOfCoprime 2 (hp.out.coprime_iff_not_dvd.mpr h2_dvd).symm)
    have hu2 : PadicInt.toPadicComplex p (u2 : ℤ_[p]) = ω 2 := by
      rw [← PadicInt.teichmullerMulChar_coe_unit, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, hc_ω]
    have hexp : -(2 * j : ℤ) = -(((2 * j : ℕ) : ℤ)) := by push_cast; ring
    have hu2_mul :
        ((u2 ^ (-(2 * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) * (u2 : ℤ_[p]) ^ (2 * j) = 1 := by
      rw [hexp, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
    have hmul := congrArg (PadicInt.toPadicComplex p) hu2_mul
    rw [map_mul, map_pow, map_one, hu2, pow_mul (ω 2) 2 j, sq, ← map_mul,
      show (2 : ZMod p) * 2 = 4 by norm_num, hc_ω 4, ← map_pow] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hgc_simp : (PadicInt.toPadicComplex p (ω₀ 4 ^ j))⁻¹ *
      gammaRat (p := p) (Int.fract ((-2 * (j : ℚ)) / ((p : ℚ) - 1))) *
      gammaRat (p := p) (1 / 2 : ℚ) =
      gammaRat (p := p) (Int.fract ((1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1))) *
      gammaRat (p := p) (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))) := by
    have hIco : Finset.Ico 1 2 = {1} := by decide
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [Nat.cast_ofNat] at hgc
    rw [hIco, hIcc, Finset.prod_singleton, Finset.prod_pair (by decide), h4_zpow] at hgc
    push_cast at hgc
    rw [← neg_mul, div_self (two_ne_zero : (2 : ℚ) ≠ 0)] at hgc
    exact hgc
  have hα_char : (ω⁻¹ ^ (j : ℤ)) (alphaConst n p * t) =
      (PadicInt.toPadicComplex p (ω₀ 4 ^ j))⁻¹ * (-1 : ℂ_[p]) ^ ((n - 1) * j) *
        (PadicInt.toPadicComplex p (ω₀ (n - 1 : ℕ) ^ ((n - 1) * j)))⁻¹ *
        PadicInt.toPadicComplex p (ω₀ n ^ (n * j)) *
        PadicInt.toPadicComplex p (((ω₀⁻¹ ^ j) t : ℤ_[p])) := by
    have ht_eq : PadicInt.toPadicComplex p (((ω₀⁻¹ ^ j) t : ℤ_[p])) = (ω⁻¹ ^ (j : ℤ)) t := by
      rw [zpow_natCast, MulChar.pow_apply' _ (by omega), MulChar.pow_apply' _ (by omega),
        MulChar.inv_apply', MulChar.inv_apply', map_pow, hc_ω]
    have h1n_eq : 1 - (n : ZMod p) = (-1 : ZMod p) * ((n - 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hωα : (ω⁻¹ ^ (j : ℤ)) (alphaConst n p) =
        (PadicInt.toPadicComplex p (ω₀ 4 ^ j))⁻¹ * (-1 : ℂ_[p]) ^ ((n - 1) * j) *
          (PadicInt.toPadicComplex p (ω₀ (n - 1 : ℕ) ^ ((n - 1) * j)))⁻¹ *
          PadicInt.toPadicComplex p (ω₀ n ^ (n * j)) := by
      have hω_inv : ∀ y : ZMod p, y ≠ 0 → ω y⁻¹ = (ω y)⁻¹ := fun y hy ↦
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hy, map_one])
      have hden_ne0 : (4 : ZMod p) * ((-1 : ZMod p) ^ (n - 1) *
          ((n - 1 : ℕ) : ZMod p) ^ (n - 1)) ≠ 0 :=
        mul_ne_zero (four_ne_zero_zmod hp2)
          (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
            (pow_ne_zero _ (natCast_ne_zero_zmod hnp.2)))
      have hm1_inv : ((-1 : ℂ_[p]) ^ (j * (n - 1)))⁻¹ = (-1 : ℂ_[p]) ^ (j * (n - 1)) := by
        rw [← inv_pow, inv_neg, inv_one]
      rw [zpow_natCast, MulChar.pow_apply' _ (by omega), MulChar.inv_apply', alphaConst_def,
        h1n_eq, mul_pow, inv_div, div_eq_mul_inv, map_mul, map_pow, map_pow, hω_inv _ hden_ne0,
        map_mul, map_mul, map_pow, map_pow, mul_inv, mul_inv, mul_pow, mul_pow, mul_pow, inv_pow,
        inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n j, mul_comm (n - 1) j,
        hc_ω 4, hc_ω (-1), hc_ω ((n - 1 : ℕ) : ZMod p), hc_ω n,
        PadicInt.teichmullerMulChar_neg_one hp2, map_neg, map_one, hm1_inv]
      simp only [map_pow]; ring
    rw [map_mul, hωα, ht_eq]
  set E : ℤ := ∑ k : Fin n,
    (⌊Int.fract (gTildeA n k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
      ⌊Int.fract (-gTildeB n k) + (j : ℚ) / ((p : ℚ) - 1)⌋)
  have hpi_pow :
      (-π ^ Nat.floor (((p : ℚ) - 1) *
          Int.fract ((1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1)))) *
        (-π ^ Nat.floor (((p : ℚ) - 1) * Int.fract ((n * j : ℚ) / ((p : ℚ) - 1)))) *
        (-π ^ Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1)))) *
        (-π ^ Nat.floor (((p : ℚ) - 1) * Int.fract ((-2 * (j : ℚ)) / ((p : ℚ) - 1)))) =
      π ^ s * (-(p : ℂ_[p])) * (-(p : ℂ_[p])) ^ (-E) := by
    set e1 := Nat.floor (((p : ℚ) - 1) *
      Int.fract ((1 / 2 : ℚ) - ((n - 1 : ℕ) * j : ℚ) / ((p : ℚ) - 1)))
    set e2 := Nat.floor (((p : ℚ) - 1) * Int.fract ((n * j : ℚ) / ((p : ℚ) - 1)))
    set e3 := Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1)))
    set e4 := Nat.floor (((p : ℚ) - 1) * Int.fract ((-2 * (j : ℚ)) / ((p : ℚ) - 1)))
    have hp_neg_ne : (-(p : ℂ_[p])) ≠ 0 := neg_ne_zero.mpr (padicComplex_prime_ne_zero p)
    have hcast : ((e1 + e2 + e3 + e4 : ℕ) : ℤ) = (s : ℤ) + ((p - 1 : ℕ) : ℤ) * (1 - E) := by
      push_cast; exact gTilde_exponent_eq hn3 hp2 hj1 hj2
    calc (-π ^ e1) * (-π ^ e2) * (-π ^ e3) * (-π ^ e4)
        = π ^ e1 * π ^ e2 * π ^ e3 * π ^ e4 := by ring
      _ = π ^ (e1 + e2 + e3 + e4) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ = (π : ℂ_[p]) ^ ((s : ℤ) + ((p - 1 : ℕ) : ℤ) * (1 - E)) := by rw [← zpow_natCast, hcast]
      _ = π ^ s * (-(p : ℂ_[p])) * (-(p : ℂ_[p])) ^ (-E) := by
          rw [zpow_add₀ hπ_ne, zpow_mul, zpow_natCast, zpow_natCast,
            PadicComplex.dworkUniformizer_pow_sub_one hζ,
            show (1 - E : ℤ) = 1 + (-E) by ring, zpow_add₀ hp_neg_ne, zpow_one, mul_assoc]
  set PA0 := ∏ h ∈ Finset.range (n - 1),
    gammaRat (p := p) ((1 + 2 * (h : ℚ)) / (2 * ((n - 1 : ℕ) : ℚ)))
  set PAsh := ∏ h ∈ Finset.range (n - 1), gammaRat (p := p)
    (Int.fract ((1 + 2 * (h : ℚ)) / (2 * ((n - 1 : ℕ) : ℚ)) - (j : ℚ) / ((p : ℚ) - 1)))
  set PB0 := ∏ h ∈ Finset.Ico 1 n, gammaRat (p := p) ((h : ℚ) / (n : ℚ))
  set PBsh := ∏ h ∈ Finset.range n,
    gammaRat (p := p) (Int.fract ((h : ℚ) / (n : ℚ) + (j : ℚ) / ((p : ℚ) - 1)))
  set Γhalf := gammaRat (p := p) (1 / 2 : ℚ)
  set Γ12sh := gammaRat (p := p) (Int.fract ((1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1)))
  have hfl_prod :
      algebraMap ℚ_[p] ℂ_[p] (gTildeTerm n p t j) =
        (-1 : ℂ_[p]) ^ (j * n) * PadicInt.toPadicComplex p (((ω₀⁻¹ ^ j) t : ℤ_[p])) *
          ((-(p : ℂ_[p])) ^ (-E) * ((Γ12sh * PAsh) / (Γhalf * PA0)) * (PBsh / PB0)) := by
    dsimp only [gTildeTerm]
    rw [map_mul, map_mul, map_pow, map_neg, map_one, ← PadicInt.toPadicComplex_apply, map_prod]
    simp only [map_mul, map_div₀, map_zpow₀, map_neg, map_natCast, gammaRat_map_gammaQ]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Finset.prod_div_distrib]
    have hp_neg_ne : (-(p : ℂ_[p])) ≠ 0 := neg_ne_zero.mpr (padicComplex_prime_ne_zero p)
    rw [prod_zpow_fin _ hp_neg_ne, Finset.sum_neg_distrib]
    have hA1 : (∏ k : Fin n, gammaRat (p := p) (Int.fract (gTildeA n k - (j : ℚ) / (p - 1)))) =
        Γ12sh * PAsh :=
      prod_gTildeA hn3 (fun q ↦ gammaRat (p := p) (Int.fract (q - (j : ℚ) / ((p : ℚ) - 1))))
    have hA2 : (∏ k : Fin n, gammaRat (p := p) (Int.fract (gTildeA n k))) = Γhalf * PA0 := by
      have h_eq : (∏ k : Fin n, gammaRat (p := p) (Int.fract (gTildeA n k))) =
          ∏ k : Fin n, gammaRat (p := p) (gTildeA n k) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [gTildeA_fract hn3]
      rw [h_eq, prod_gTildeA hn3 (gammaRat (p := p))]
    have hB1 : (∏ k : Fin n, gammaRat (p := p) (Int.fract (-gTildeB n k + (j : ℚ) / (p - 1)))) =
        PBsh :=
      prod_gTildeB_shift (by omega : 0 < n) ((j : ℚ) / ((p : ℚ) - 1)) (gammaRat (p := p))
    have hB2 : (∏ k : Fin n, gammaRat (p := p) (Int.fract (-gTildeB n k))) = PB0 := by
      have hrng : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h_zero : gammaRat (p := p) (Int.fract ((0 : ℚ) / (n : ℚ))) = 1 := by
        have hz0 : ¬ p ∣ (0 : ℚ).den := by simp [hp.out.ne_one]
        rw [zero_div, Int.fract_zero, ← gammaRat_eq hz0, PadicInt.GrossKoblitz.ofRat_zero,
          PadicInt.moritaGamma_zero, map_one]
      rw [show (∏ k : Fin n, gammaRat (p := p) (Int.fract (-gTildeB n k))) =
            ∏ k : Fin n, gammaRat (p := p) (Int.fract (-gTildeB n k + 0)) by simp,
        prod_gTildeB_shift (by omega : 0 < n) 0 (gammaRat (p := p)),
        hrng, Finset.prod_insert (by simp), Nat.cast_zero, add_zero, h_zero, one_mul]
      have hn_pos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
      refine Finset.prod_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_Ico] at hh
      rw [add_zero, Int.fract_eq_self.mpr
        ⟨by positivity, (div_lt_one hn_pos_q).mpr (by exact_mod_cast hh.2)⟩]
    rw [hA1, hA2, hB1, hB2]
  have hΓhalf_ne : Γhalf ≠ 0 := gammaRat_ne_zero (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
    (PadicInt.GrossKoblitz.not_dvd_den_natCast 1) h2_dvd)
  have hPA0_ne : PA0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦ by
    rw [show (1 + 2 * (h : ℚ)) / (2 * ((n - 1 : ℕ) : ℚ)) =
        (((1 + 2 * h : ℕ) : ℚ) / ((2 * (n - 1) : ℕ) : ℚ)) by push_cast; ring]
    exact gammaRat_ne_zero (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
      (PadicInt.GrossKoblitz.not_dvd_den_natCast (1 + 2 * h))
      (fun hd ↦ (hp.out.dvd_mul.mp hd).elim h2_dvd hnp.2))
  have hPB0_ne : PB0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦
    gammaRat_ne_zero (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
      (PadicInt.GrossKoblitz.not_dvd_den_natCast h) hnp.1)
  have hωm_ne : PadicInt.toPadicComplex p (ω₀ (n - 1 : ℕ) ^ ((n - 1) * j)) ≠ 0 := by
    rw [map_pow, ← hc_ω ((n - 1 : ℕ) : ZMod p)]
    exact pow_ne_zero _ (MulChar.apply_ne_zero_iff.mpr (natCast_ne_zero_zmod hnp.2).isUnit)
  have hωn_ne : PadicInt.toPadicComplex p (ω₀ n ^ (n * j)) ≠ 0 := by
    rw [map_pow, ← hc_ω (n : ZMod p)]
    exact pow_ne_zero _ (MulChar.apply_ne_zero_iff.mpr (natCast_ne_zero_zmod hnp.1).isUnit)
  have hgr' : gammaRat (p := p) (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1))) *
      gammaRat (p := p) (Int.fract ((j : ℚ) / ((p : ℚ) - 1))) = -((-1 : ℂ_[p]) ^ j) := by
    rwa [PadicInt.teichmullerMulChar_neg_one hp2, map_neg, map_one] at hgr
  have hsgn : (-1 : ℂ_[p]) ^ j * (-1 : ℂ_[p]) ^ ((n - 1) * j) = (-1 : ℂ_[p]) ^ (j * n) := by
    have hj_n : j + (n - 1) * j = j * n := by zify [show 1 ≤ n by omega]; ring
    rw [← pow_add, hj_n]
  have hmor := morita_gamma_ratio_identity hΓhalf_ne hPA0_ne hPB0_ne hωm_ne hωn_ne
    hga hgb hgc_simp hgr' hsgn (Tt := PadicInt.toPadicComplex p (((ω₀⁻¹ ^ j) t : ℤ_[p])))
  dsimp only [π] at hpi_pow
  rw [hfl_prod, hα_char, term_algebra_assoc, hpi_pow, hmor]
  ring

end Prop54

/-- **Proposition 5.4**: Gross--Koblitz bridge identity relating
`charSumA` to `padicGTilde`. -/
theorem charSumA_eq_mul_padicGTilde {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n * (n - 1)) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p}
    (ht : t ≠ 0) :
    charSumA n p ζ t =
      ((p : ℂ_[p]) - 1) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
          (AddChar.zmodChar p hζ.pow_eq_one) *
        (1 + (p : ℂ_[p]) * algebraMap ℚ_[p] ℂ_[p] (padicGTilde n p t)) := by
  classical
  let _ : Fintype (MulChar (ZMod p) ℂ_[p]) := Fintype.ofFinite _
  have hnp := not_dvd_and_pred hndvd
  have hαt : IsUnit (alphaConst n p * t) :=
    (mul_ne_zero (alphaConst_ne_zero hp2 (by omega) hnp.1 hnp.2) ht).isUnit
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hrng : Finset.range (p - 1) = insert 0 (Finset.Ico 1 (p - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  set ψ := AddChar.zmodChar p hζ.pow_eq_one
  have h1g : gaussSum (1 : MulChar (ZMod p) ℂ_[p]) ψ = -1 := PadicComplex.gaussSum_one_zmodChar hζ
  have hA : charSumA n p ζ t =
      -gaussSum (quadCharC p) ψ -
        (p : ℂ_[p]) * gaussSum (quadCharC p) ψ *
          ∑ j ∈ Finset.Ico 1 (p - 1), algebraMap ℚ_[p] ℂ_[p] (gTildeTerm n p t j) := by
    rw [charSumA_def hζ, PadicComplex.sum_univ_mulChar_eq_sum_range_teichmuller_pow,
      hrng, Finset.sum_insert (by simp)]
    change charSumATerm n p ψ t (PadicComplex.teichmullerMulChar p ^ 0) +
      ∑ j ∈ Finset.Ico 1 (p - 1), charSumATerm n p ψ t (PadicComplex.teichmullerMulChar p ^ j) = _
    have h0 : charSumATerm n p ψ t (PadicComplex.teichmullerMulChar p ^ 0) =
        -gaussSum (quadCharC p) ψ := by
      dsimp only [charSumATerm]
      simp only [pow_zero, one_pow, inv_one, mul_one, h1g, MulChar.one_apply hαt]; ring
    have hIco : ∑ j ∈ Finset.Ico 1 (p - 1),
        charSumATerm n p ψ t (PadicComplex.teichmullerMulChar p ^ j) =
        -(p : ℂ_[p]) * gaussSum (quadCharC p) ψ *
          ∑ j ∈ Finset.Ico 1 (p - 1), algebraMap ℚ_[p] ℂ_[p] (gTildeTerm n p t j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact charSumA_term_teichmuller hn3 hp2 hndvd hζ hj.1 (by omega)
    rw [h0, hIco]; ring
  rw [hA, padicGTilde_eq_sum hp2 hndvd t, hrng, Finset.sum_insert (by simp),
    gTildeTerm_zero hp2 hndvd ht]
  simp only [map_mul, map_div₀, map_neg, map_one, map_sub, map_natCast, map_add, map_sum]
  change -gaussSum (quadCharC p) ψ - _ = ((p : ℂ_[p]) - 1) * gaussSum (quadCharC p) ψ * _
  field_simp [padicComplex_prime_sub_one_ne_zero p]; ring

section MainFamilyGTilde

/-- **Theorem 3.1**: explicit value of `padicGTilde n p t` in terms
of `betaFactor` and the roots of `polyFTilde n p t` over `ZMod p`. -/
theorem padicGTilde_eq {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n * (n - 1)) {t : ZMod p} (ht : t ≠ 0) :
    padicGTilde n p t =
      ((betaFactor n p t - 1 : ℤ) : ℚ_[p]) / (p : ℚ_[p]) +
        ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ (polyFTilde n p t).eval a = 0),
          quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℚ_[p]) := by
  obtain ⟨ζ, hζ⟩ := PadicComplex.exists_isPrimitiveRoot_prime (p := p)
  have h1 := charSumA_eq hn3 hndvd hζ ht
  have h2 := charSumA_eq_mul_padicGTilde hn3 hp2 hndvd hζ ht
  have hpC : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero p
  set c := ((p : ℂ_[p]) - 1) * gaussSum
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
    (AddChar.zmodChar p hζ.pow_eq_one)
  have hc_ne : c ≠ 0 := mul_ne_zero (padicComplex_prime_sub_one_ne_zero p)
    (gaussSum_ne_zero hpC _ (PadicComplex.isPrimitive_zmodChar hζ))
  have hcomb : c * (1 + (p : ℂ_[p]) * algebraMap ℚ_[p] ℂ_[p] (padicGTilde n p t)) =
      c * ((p : ℂ_[p]) * ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦
          (polyFTilde n p t).eval a = 0),
        quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℂ_[p]) + (betaFactor n p t : ℂ_[p])) := by
    dsimp only [c]; rw [← h2, h1]; ring
  have hcancel := mul_left_cancel₀ hc_ne hcomb
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  simp only [map_add, map_div₀, map_intCast, Int.cast_sub, Int.cast_one, map_natCast,
    map_sub, map_one]
  field_simp [hpC]
  linear_combination hcancel

private lemma cubic_natDegree_three {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (t : ZMod p) :
    (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)).natDegree = 3 ∧
      C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t) ≠ 0 := by
  have h27 : (27 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide)
      (hp.out.dvd_of_dvd_pow (show p ∣ 3 ^ 3 from (ZMod.natCast_eq_zero_iff 27 p).mp h0))
    omega
  have hd3 : (C (27 : ZMod p) * X ^ 3).natDegree = 3 := natDegree_C_mul_X_pow 3 (27 : ZMod p) h27
  have hd2 : (C (27 : ZMod p) * X ^ 2).natDegree < (C (27 : ZMod p) * X ^ 3).natDegree := by
    rw [hd3, natDegree_C_mul_X_pow 2 (27 : ZMod p) h27]; omega
  have hd32 : (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hd2, hd3]
  have hd0 : (C (4 * t) : (ZMod p)[X]).natDegree <
      (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2).natDegree := by rw [natDegree_C, hd32]; omega
  have hdeg : (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt hd0, hd32]
  exact ⟨hdeg, fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega⟩

private lemma cubic_roots_nodup {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) {t : ZMod p}
    (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)).roots.Nodup := by
  set Q : (ZMod p)[X] := C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hlt
  have h1 : 1 < Q.rootMultiplicity a := by rw [← Polynomial.count_roots]; omega
  have hr0 : Q.IsRoot a := by
    simpa using Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega : 0 < _)
  have hr1 : (Polynomial.derivative Q).IsRoot a := by
    simpa using Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h1
  have hderiv : (Polynomial.derivative Q).eval a = 27 * a * (3 * a - 2) := by
    dsimp only [Q]; simp; ring
  have h27 : (27 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide)
      (hp.out.dvd_of_dvd_pow (show p ∣ 3 ^ 3 from (ZMod.natCast_eq_zero_iff 27 p).mp h0))
    omega
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod (by omega)
  have hQ_eval : 27 * a ^ 3 - 27 * a ^ 2 + 4 * t = 0 := by simpa [Q] using hr0
  rcases mul_eq_zero.mp (by rwa [← hderiv] : 27 * a * (3 * a - 2) = 0) with h27a | h3a
  · rw [(mul_eq_zero.mp h27a).resolve_left h27] at hQ_eval
    exact ht ((mul_eq_zero.mp (by linear_combination hQ_eval : 4 * t = 0)).resolve_left h4)
  · have hsub : (3 * a) ^ 3 - 3 * (3 * a) ^ 2 = 27 * a ^ 3 - 27 * a ^ 2 := by ring
    rw [sub_eq_zero.mp h3a] at hsub; rw [← hsub] at hQ_eval
    exact ht1 (sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hQ_eval : 4 * (t - 1) = 0)).resolve_left h4))

private lemma padicGTilde_three_eq_sum {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) {t : ZMod p}
    (ht : t ≠ 0) :
    padicGTilde 3 p t =
      ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦
          (27 : ZMod p) * a ^ 3 - 27 * a ^ 2 + 4 * t = 0),
        quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℚ_[p]) := by
  have hndvd : ¬ p ∣ 3 * (3 - 1) := fun hd ↦ by
    rcases hp.out.dvd_mul.mp hd with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  rw [padicGTilde_eq (by decide) (by omega) hndvd ht, betaFactor_of_odd (by decide)]
  simp only [sub_self, Int.cast_zero, zero_div, zero_add]
  congr 2; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact polyFTilde_three_eval_eq_zero_iff hp3 t a

/-- **Corollary 3.2, part 1**: `padicGTilde 3 p 1 = 1 + φ(-2)`,
evaluating to `2` for `p ≡ 1, 3 [MOD 8]` and `0` for `p ≡ 5, 7 [MOD 8]`. -/
theorem padicGTilde_three_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) :
    padicGTilde 3 p 1 = ((1 + quadraticChar (ZMod p) (-2) : ℤ) : ℚ_[p]) ∧
      ((p % 8 = 1 ∨ p % 8 = 3 → padicGTilde 3 p 1 = 2) ∧
        (p % 8 = 5 ∨ p % 8 = 7 → padicGTilde 3 p 1 = 0)) := by
  have hp2 : p ≠ 2 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp3
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  set r₁ : ZMod p := 2 / 3
  set r₂ : ZMod p := (-1) / 3
  have hr_ne : r₁ ≠ r₂ := fun heq ↦ h3 (by
    have hmul := congrArg (3 * ·) heq; dsimp only [r₁, r₂] at hmul; field_simp [h3] at hmul
    linear_combination hmul)
  have hfilt : Finset.univ.filter (fun a : ZMod p ↦
      (27 : ZMod p) * a ^ 3 - 27 * a ^ 2 + 4 * 1 = 0) = {r₁, r₂} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [show (27 : ZMod p) * a ^ 3 - 27 * a ^ 2 + 4 * 1 =
        (3 * a - 2) ^ 2 * (3 * a + 1) by ring, mul_eq_zero, sq_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · left; dsimp only [r₁]; field_simp [h3]; linear_combination h
      · right; dsimp only [r₂]; field_simp [h3]; linear_combination h
    · rintro (rfl | rfl)
      · left; dsimp only [r₁]; field_simp [h3]; ring
      · right; dsimp only [r₂]; field_simp [h3]; ring
  have hval1 : quadraticChar (ZMod p) (r₁ * (r₁ - 1)) = quadraticChar (ZMod p) (-2) := by
    rw [show r₁ * (r₁ - 1) = (-2) * (1 / 3 : ZMod p) ^ 2 by dsimp only [r₁]; field_simp [h3]; ring,
      map_mul, quadraticChar_sq_one' (div_ne_zero one_ne_zero h3), mul_one]
  have hval2 : quadraticChar (ZMod p) (r₂ * (r₂ - 1)) = 1 := by
    rw [show r₂ * (r₂ - 1) = (2 / 3 : ZMod p) ^ 2 by dsimp only [r₂]; field_simp [h3]; ring,
      quadraticChar_sq_one' (div_ne_zero h2 h3)]
  have hmain : padicGTilde 3 p 1 = ((1 + quadraticChar (ZMod p) (-2) : ℤ) : ℚ_[p]) := by
    rw [padicGTilde_three_eq_sum hp3 one_ne_zero, hfilt, Finset.sum_pair hr_ne, hval1, hval2,
      add_comm]
  refine ⟨hmain, fun h13 ↦ ?_, fun h57 ↦ ?_⟩
  · rw [hmain, (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr h2)).mpr
      ((ZMod.exists_sq_eq_neg_two_iff hp2).mpr h13)]; norm_num
  · have hnsq : ¬ IsSquare (-2 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_two_iff hp2]; omega
    rw [hmain, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; norm_num

/-- **Corollary 3.2, part 2**: when `27y^3 - 27y^2 + 4t` is irreducible over
`ZMod p`, `padicGTilde 3 p t = 0` (`t ≠ 1` follows automatically from irreducibility). -/
theorem padicGTilde_three_eq_zero_of_irreducible {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {t : ZMod p} (ht : t ≠ 0)
    (hirr : Irreducible (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t))) :
    padicGTilde 3 p t = 0 := by
  set Q : (ZMod p)[X] := C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)
  obtain ⟨hdeg, hQ0⟩ := cubic_natDegree_three hp3 t
  have hroots : Q.roots = 0 :=
    Polynomial.roots_eq_zero_of_irreducible_of_natDegree_ne_one hirr (by rw [hdeg]; decide)
  have hfilt : Finset.univ.filter (fun a : ZMod p ↦
      (27 : ZMod p) * a ^ 3 - 27 * a ^ 2 + 4 * t = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a _ ha
    have hmem : a ∈ Q.roots := (Polynomial.mem_roots hQ0).mpr (by simpa [Q] using ha)
    rw [hroots] at hmem; exact Multiset.notMem_zero a hmem
  rw [padicGTilde_three_eq_sum hp3 ht, hfilt, Finset.sum_empty, Int.cast_zero]

/-- Characterization of a unique root of `27y^3 - 27y^2 + 4t` for `t ≠ 0, 1`. -/
theorem cubic_roots_eq_singleton_iff {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {t : ZMod p} (ht : t ≠ 0) (ht1 : t ≠ 1) (a : ZMod p) :
    (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)).roots = {a} ↔
      ∀ x : ZMod p, (27 : ZMod p) * x ^ 3 - 27 * x ^ 2 + 4 * t = 0 ↔ x = a := by
  set Q : (ZMod p)[X] := C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)
  obtain ⟨_, hQ0⟩ := cubic_natDegree_three hp3 t
  have hnd := cubic_roots_nodup hp3 ht ht1
  have hisRoot : ∀ x : ZMod p, Q.IsRoot x ↔ (27 : ZMod p) * x ^ 3 - 27 * x ^ 2 + 4 * t = 0 :=
    fun x ↦ by simp [Q, Polynomial.IsRoot.def]
  constructor
  · intro hr x; rw [← hisRoot x, ← Polynomial.mem_roots hQ0, hr, Multiset.mem_singleton]
  · intro huniq
    ext x
    by_cases hx : x = a
    · subst hx
      have hmem : x ∈ Q.roots :=
        (Polynomial.mem_roots hQ0).mpr ((hisRoot x).mpr ((huniq x).mpr rfl))
      have hc1 : Q.roots.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd x
      have hc0 : 0 < Q.roots.count x := Multiset.count_pos.mpr hmem
      simp [show Q.roots.count x = 1 by omega]
    · have hnot : x ∉ Q.roots := by
        rw [Polynomial.mem_roots hQ0]; intro hev; exact hx ((huniq x).mp ((hisRoot x).mp hev))
      rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- **Corollary 3.2, part 3**: when `27y^3 - 27y^2 + 4t` has a single root `a`
in `ZMod p` counting with multiplicity (`t ≠ 0, 1`), `padicGTilde 3 p t = φ(a(a - 1))`. -/
theorem padicGTilde_three_of_unique_root {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {t : ZMod p} (ht : t ≠ 0) (ht1 : t ≠ 1) {a : ZMod p}
    (hroots : (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)).roots = {a}) :
    padicGTilde 3 p t = (quadraticChar (ZMod p) (a * (a - 1)) : ℚ_[p]) := by
  have huniq := (cubic_roots_eq_singleton_iff hp3 ht ht1 a).mp hroots
  have hfilt : Finset.univ.filter (fun x : ZMod p ↦
      (27 : ZMod p) * x ^ 3 - 27 * x ^ 2 + 4 * t = 0) = {a} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact huniq x
  rw [padicGTilde_three_eq_sum hp3 ht, hfilt, Finset.sum_singleton]

/-- **Corollary 3.2, part 4**: when `27y^3 - 27y^2 + 4t` splits into three
roots `a₁, a₂, a₃` in `ZMod p` (`t ≠ 0, 1`), `padicGTilde 3 p t = ∑ i, φ(a_i(a_i - 1))`. -/
theorem padicGTilde_three_of_three_roots {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {t : ZMod p} (ht : t ≠ 0) (ht1 : t ≠ 1) {a₁ a₂ a₃ : ZMod p}
    (hroots : (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)).roots = {a₁, a₂, a₃}) :
    padicGTilde 3 p t =
      ((quadraticChar (ZMod p) (a₁ * (a₁ - 1)) +
        quadraticChar (ZMod p) (a₂ * (a₂ - 1)) +
        quadraticChar (ZMod p) (a₃ * (a₃ - 1)) : ℤ) : ℚ_[p]) := by
  set Q : (ZMod p)[X] := C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)
  obtain ⟨_, hQ0⟩ := cubic_natDegree_three hp3 t
  have hnd : ({a₁, a₂, a₃} : Multiset (ZMod p)).Nodup := hroots ▸ cubic_roots_nodup hp3 ht ht1
  have h12 : a₁ ≠ a₂ := fun h ↦ (Multiset.nodup_cons.mp hnd).1 (by simp [h])
  have h13 : a₁ ≠ a₃ := fun h ↦ (Multiset.nodup_cons.mp hnd).1 (by simp [h])
  have h23 : a₂ ≠ a₃ := fun h ↦
    (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hnd).2).1 (by simp [h])
  have hfilt : Finset.univ.filter (fun x : ZMod p ↦
      (27 : ZMod p) * x ^ 3 - 27 * x ^ 2 + 4 * t = 0) = {a₁, a₂, a₃} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← show Q.IsRoot x ↔ (27 : ZMod p) * x ^ 3 - 27 * x ^ 2 + 4 * t = 0 by
        simp [Q, Polynomial.IsRoot.def], ← Polynomial.mem_roots hQ0, hroots]
    simp [Multiset.mem_cons]
  rw [padicGTilde_three_eq_sum hp3 ht, hfilt, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23, add_assoc]

/-- **Corollary 3.3**: for even `n > 3` and odd prime `p ∤ n(n - 1)`,
`padicGTilde n p t = 0 ↔ t = 0`. -/
theorem padicGTilde_eq_zero_iff_of_even {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 < n)
    (heven : Even n) (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n * (n - 1)) (t : ZMod p) :
    padicGTilde n p t = 0 ↔ t = 0 := by
  refine ⟨fun hz ↦ ?_, fun ht0 ↦ ht0 ▸ padicGTilde_zero_right n p⟩
  by_contra ht
  have hval := padicGTilde_eq (by omega) hp2 hndvd ht
  rw [hz, betaFactor_of_even heven] at hval
  set S : ℤ := ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ (polyFTilde n p t).eval a = 0),
    quadraticChar (ZMod p) (a * (a - 1))
  have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hint_Q : (((-((p - 1 : ℕ) : ℤ) * quadraticChar (ZMod p) ((1 - (n : ZMod p)) * t) : ℤ) :
      ℚ_[p])) = (((-(p : ℤ) * S : ℤ) : ℚ_[p])) := by
    have hmul := congrArg ((p : ℚ_[p]) * ·) hval
    simp only [mul_zero, mul_add] at hmul; rw [mul_div_cancel₀ _ hpQ] at hmul
    push_cast at hmul ⊢; linear_combination -hmul
  have hint : -((p - 1 : ℕ) : ℤ) * quadraticChar (ZMod p) ((1 - (n : ZMod p)) * t) =
      -(p : ℤ) * S := Int.cast_injective hint_Q
  have h1n : (1 - (n : ZMod p)) ≠ 0 :=
    one_sub_nat_ne_zero_zmod (by omega) (not_dvd_and_pred hndvd).2
  have hdvd : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    rcases quadraticChar_dichotomy (mul_ne_zero h1n ht) with hq | hq
    · exact ⟨S, by rw [hq] at hint; linear_combination -hint⟩
    · exact ⟨-S, by rw [hq] at hint; linear_combination hint⟩
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) (Int.natCast_dvd_natCast.mp hdvd)
  have := hp.out.two_le; omega

/-- **Corollary 3.3, contrapositive form**: for even `n > 3` and odd prime
`p ∤ n(n - 1)`, `t ≠ 0 → padicGTilde n p t ≠ 0`. -/
theorem padicGTilde_ne_zero_of_even {n p : ℕ} [hp : Fact p.Prime] (hn3 : 3 < n)
    (heven : Even n) (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n * (n - 1)) {t : ZMod p} (ht : t ≠ 0) :
    padicGTilde n p t ≠ 0 :=
  fun hz ↦ ht ((padicGTilde_eq_zero_iff_of_even hn3 heven hp2 hndvd t).mp hz)

end MainFamilyGTilde

section NonVacuity

private lemma cubic_irreducible_of_no_roots {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {t : ZMod p} (hno : ∀ a : ZMod p, (27 : ZMod p) * a ^ 3 - 27 * a ^ 2 + 4 * t ≠ 0) :
    Irreducible (C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)) := by
  set Q : (ZMod p)[X] := C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t)
  obtain ⟨hdeg, hQ0⟩ := cubic_natDegree_three hp3 t
  refine ⟨fun hu ↦ ?_, fun {A B} hAB ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hdeg] at h0; cases h0
  · have hA0 : A ≠ 0 := fun h ↦ hQ0 (by
      rw [show C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t) = A * B from hAB, h, zero_mul])
    have hB0 : B ≠ 0 := fun h ↦ hQ0 (by
      rw [show C (27 : ZMod p) * X ^ 3 - C 27 * X ^ 2 + C (4 * t) = A * B from hAB, h, mul_zero])
    have hsum : A.natDegree + B.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hdeg]
    have hroot1 : ∀ P : (ZMod p)[X], P.natDegree = 1 → (∃ a, P.eval a = 0) := fun P hP1 ↦ by
      have hP_eq : P = C (P.coeff 1) * X + C (P.coeff 0) := by
        ext k
        rcases lt_or_ge k 2 with hk | hk
        · interval_cases k <;> simp
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k), coeff_X, coeff_C,
            show 1 ≠ k by omega, show k ≠ 0 by omega]
      have hc1 : P.coeff 1 ≠ 0 := fun h0 ↦ by
        have : P.natDegree = 0 := by rw [hP_eq, h0, C_0, zero_mul, zero_add, natDegree_C]
        omega
      have hev : (C (P.coeff 1) * X + C (P.coeff 0)).eval (-P.coeff 0 / P.coeff 1) = 0 := by
        simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp [hc1]; ring
      exact ⟨-P.coeff 0 / P.coeff 1, by rwa [← hP_eq] at hev⟩
    rcases (by omega : A.natDegree = 0 ∨ B.natDegree = 0 ∨ A.natDegree = 1 ∨ B.natDegree = 1) with
        h0 | h0 | h1 | h1
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hA0 ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hA0))
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hB0 ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hB0))
    · obtain ⟨a, ha⟩ := hroot1 A h1
      exact False.elim (hno a (by have h := congrArg (eval a) hAB; simpa [Q, ha] using h))
    · obtain ⟨a, ha⟩ := hroot1 B h1
      exact False.elim (hno a (by have h := congrArg (eval a) hAB; simpa [Q, ha] using h))

/-- Joint non-vacuity witnesses instantiating `padicGTilde` Theorem 3.1, Corollary 3.2 (parts
1--4), and Corollary 3.3 on concrete prime residues `p = 5`, `p = 7`, and `p = 11`. -/
theorem nonVacuity_padicGTilde_witnesses :
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩;
      padicGTilde 3 5 1 = 0 ∧ padicGTilde 3 5 2 = 0 ∧ padicGTilde 3 5 3 = -1 ∧
        padicGTilde 4 5 1 ≠ 0) ∧
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩;
      padicGTilde 3 7 1 = 0) ∧
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩;
      padicGTilde 3 11 1 = 2 ∧ padicGTilde 3 11 6 = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    have h51 : padicGTilde 3 5 1 = 0 := (padicGTilde_three_one (p := 5) (by decide)).2.2 (by decide)
    have h52 : padicGTilde 3 5 2 = 0 := padicGTilde_three_eq_zero_of_irreducible (p := 5)
      (by decide) (by decide) (cubic_irreducible_of_no_roots (p := 5) (by decide) (by decide))
    have h53_roots : (C (27 : ZMod 5) * X ^ 3 - C 27 * X ^ 2 + C (4 * 3)).roots = {2} :=
      (cubic_roots_eq_singleton_iff (p := 5) (by decide) (by decide) (by decide) 2).mpr
        (by decide)
    have h53 : padicGTilde 3 5 3 = -1 := by
      rw [padicGTilde_three_of_unique_root (p := 5) (by decide) (by decide) (by decide) h53_roots]
      have hq : quadraticChar (ZMod 5) ((2 : ZMod 5) * (2 - 1)) = -1 := by decide
      rw [hq, Int.cast_neg, Int.cast_one]
    exact ⟨h51, h52, h53, padicGTilde_ne_zero_of_even (n := 4) (p := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · intro _; exact (padicGTilde_three_one (p := 7) (by decide)).2.2 (by decide)
  · intro _
    have h11_1 : padicGTilde 3 11 1 = 2 :=
      (padicGTilde_three_one (p := 11) (by decide)).2.1 (by decide)
    have hfac : C (27 : ZMod 11) * X ^ 3 - C 27 * X ^ 2 + C (4 * 6) =
        C (27 : ZMod 11) * ((X - C 2) * (X - C 4) * (X - C 6)) := by
      have h1 : (27 : ZMod 11) * (2 + 4 + 6) = 27 := by decide
      have h2 : (27 : ZMod 11) * (2 * 4 + 2 * 6 + 4 * 6) = 0 := by decide
      have h3 : (27 : ZMod 11) * (2 * 4 * 6) = -(4 * 6) := by decide
      calc C (27 : ZMod 11) * X ^ 3 - C 27 * X ^ 2 + C (4 * 6)
          = C (27 : ZMod 11) * X ^ 3 - C (27 * (2 + 4 + 6)) * X ^ 2 +
              C (27 * (2 * 4 + 2 * 6 + 4 * 6)) * X - C (27 * (2 * 4 * 6)) := by
            rw [h1, h2, h3, map_neg, C_0, zero_mul, add_zero, sub_neg_eq_add]
        _ = C (27 : ZMod 11) * ((X - C 2) * (X - C 4) * (X - C 6)) := by
            simp only [map_mul, map_add]; ring
    have hroots : (C (27 : ZMod 11) * X ^ 3 - C 27 * X ^ 2 + C (4 * 6)).roots = {2, 4, 6} := by
      rw [hfac, Polynomial.roots_C_mul _ (by decide),
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero 2) (X_sub_C_ne_zero 4))
          (X_sub_C_ne_zero 6)),
        Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero 2) (X_sub_C_ne_zero 4)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp [Multiset.insert_eq_cons]
    have h11_6 : padicGTilde 3 11 6 = -1 := by
      rw [padicGTilde_three_of_three_roots (p := 11) (by decide) (by decide) (by decide) hroots]
      have hq : quadraticChar (ZMod 11) ((2 : ZMod 11) * (2 - 1)) +
          quadraticChar (ZMod 11) ((4 : ZMod 11) * (4 - 1)) +
          quadraticChar (ZMod 11) ((6 : ZMod 11) * (6 - 1)) = -1 := by decide
      rw [hq, Int.cast_neg, Int.cast_one]
    exact ⟨h11_1, h11_6⟩

end NonVacuity

end

end Papers.arxiv_2012_11173
