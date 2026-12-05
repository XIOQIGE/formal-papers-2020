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

public import PaperLib.NumberTheory.GaussSum.JacobiSum
public import PaperLib.NumberTheory.Padics.GrossKoblitz.Formula
public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.GaussSum
public import Papers.arxiv_2012_11173.Defs

/-!
# Section 4 Preliminaries for `arXiv:2012.11173`

Formalizes Section 4 of Neelam Saikia, *Zeros of hypergeometric functions in the $p$-adic setting*
(`arXiv:2012.11173`) unconditionally under standard Lean axioms:

* Lemma 4.1: `sum_mulChar_eq_ite`.
* Lemma 4.2: `gaussSum_mul_gaussSum_inv`.
* Lemma 4.3: `jacobiSum_eq_gaussSum_div_add`.
* Theorem 4.4: `prod_gaussSum_hasseDavenport` (Hasse--Davenport product formula),
  proved unconditionally over any `[Field R] [CharZero R]` by transferring from a finitely
  generated algebraic subfield to `ℂ_[p]` via `IsAlgClosed.lift` and Gross--Koblitz + Morita's
  multiplication formula, plus the `m = 2` specialization
  `gaussSum_mul_quadraticChar_hasseDavenport`.
* Equations `(4.6)`--`(4.7)`: `greeneBinom_one_right`, `greeneBinom_self`,
  `greeneBinom_eq_self_mul_inv`.
* Proposition 4.5: `pow_div_gcd_eq_one_iff_exists_pow_eq`,
  `card_filter_pow_eq_zmod_of_pow_eq_one`, `card_filter_pow_eq_zmod_of_pow_ne_one`.
* Theorem 4.6, equations `(4.9)`--`(4.11)`, and reflection:
  `grossKoblitz_gaussSum`, `grossKoblitz_quadraticChar`, `moritaGamma_mul_formula`,
  `moritaGamma_fract_pos_mul`, `moritaGamma_fract_neg_mul`, `moritaGamma_fract_refl`.
* Lemma 4.7: `floor_mul_div_sub_one`, `floor_half_sub_mul_div_sub_one`,
  `floor_neg_two_mul_div_sub_one`.
-/

namespace Papers.arxiv_2012_11173

public section

open PaperLib

section CharacterPreliminaries

private lemma addChar_isPrimitive_ne_one {F R : Type*} [CommRing F] [Nontrivial F]
    [CommRing R] {ψ : AddChar F R} (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  simpa using hψ one_ne_zero

/-- `ℂ_[p]` has enough roots of unity of order `Monoid.exponent (ZMod p)ˣ`. -/
theorem hasEnoughRootsOfUnity_padicComplex (p : ℕ) [hp : Fact p.Prime] :
    HasEnoughRootsOfUnity ℂ_[p] (Monoid.exponent (ZMod p)ˣ) := by
  have hexp : Monoid.exponent (ZMod p)ˣ = p - 1 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have : NeZero (p - 1) := ⟨hp1_pos.ne'⟩
  have : NeZero ((p - 1 : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp1_pos.ne'⟩
  have hdeg : (Polynomial.cyclotomic (p - 1) ℂ_[p]).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos (p - 1) ℂ_[p] hp1_pos).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  have hprim : IsPrimitiveRoot ζ (Monoid.exponent (ZMod p)ˣ) :=
    hexp ▸ Polynomial.isRoot_cyclotomic_iff.mp hζ
  have : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨by rw [hexp]; exact hp1_pos.ne'⟩
  exact ⟨⟨ζ, hprim⟩, rootsOfUnity.isCyclic ℂ_[p] _⟩

/-- **Lemma 4.1**: character orthogonality on `ZMod p`. -/
theorem sum_mulChar_eq_ite {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod p)ˣ)]
    [Fintype (MulChar (ZMod p) R)] (x : ZMod p) :
    ∑ χ : MulChar (ZMod p) R, χ x = if x = 1 then (p : R) - 1 else 0 := by
  have h := MulChar.sum_apply_eq_ite (M := ZMod p) (R := R) x
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [hcard, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h
  exact h

private lemma addChar_inv_eq_mulShift_neg_one {F R : Type*} [CommRing F] [CommRing R]
    (ψ : AddChar F R) : ψ⁻¹ = ψ.mulShift ((-1 : Fˣ) : F) := by
  ext x
  simp [AddChar.mulShift_apply]

/-- **Lemma 4.2**: Gauss sum product formula
`g(χ) * g(χ⁻¹) = p * χ(-1) - (p - 1) * δ(χ)`. -/
theorem gaussSum_mul_gaussSum_inv {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [IsDomain R] (χ : MulChar (ZMod p) R) {ψ : AddChar (ZMod p) R} (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ = (p : R) * χ (-1) - ((p : R) - 1) * deltaIndicator χ := by
  by_cases hχ : χ = 1
  · subst hχ
    have h1 : gaussSum (1 : MulChar (ZMod p) R) ψ = -1 :=
      gaussSum_one_left (addChar_isPrimitive_ne_one hψ)
    have hneg : (1 : MulChar (ZMod p) R) (-1) = 1 := MulChar.one_apply isUnit_one.neg
    simp [h1, hneg]
  · have hχ1 : deltaIndicator χ = 0 := deltaIndicator_of_ne_one hχ
    rw [hχ1, mul_zero, sub_zero]
    have hcard : gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = (p : R) := by
      simpa [ZMod.card] using gaussSum_mul_gaussSum_eq_card hχ hψ
    have hshift : gaussSum χ⁻¹ ψ⁻¹ = χ (-1) * gaussSum χ⁻¹ ψ := by
      rw [addChar_inv_eq_mulShift_neg_one, gaussSum_mulShift_eq]
      simp
    rw [hshift] at hcard
    have hsq : χ (-1) * χ (-1) = 1 := MulChar.apply_neg_one_mul_self χ
    calc gaussSum χ ψ * gaussSum χ⁻¹ ψ
        = χ (-1) * χ (-1) * (gaussSum χ ψ * gaussSum χ⁻¹ ψ) := by rw [hsq, one_mul]
      _ = χ (-1) * (gaussSum χ ψ * (χ (-1) * gaussSum χ⁻¹ ψ)) := by ring
      _ = χ (-1) * (p : R) := by rw [hcard]
      _ = (p : R) * χ (-1) := mul_comm _ _

/-- Non-vanishing of `gaussSum χ ψ` when `(p : R) ≠ 0` and `ψ.IsPrimitive`. -/
theorem gaussSum_ne_zero {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    (hpR : (p : R) ≠ 0) (χ : MulChar (ZMod p) R) {ψ : AddChar (ZMod p) R}
    (hψ : ψ.IsPrimitive) : gaussSum χ ψ ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [gaussSum_one_left (addChar_isPrimitive_ne_one hψ)]
    exact neg_ne_zero.mpr one_ne_zero
  · have hprod := gaussSum_mul_gaussSum_inv χ hψ
    rw [deltaIndicator_of_ne_one hχ, mul_zero, sub_zero] at hprod
    intro h0
    rw [h0, zero_mul] at hprod
    have hχ1 : χ (-1 : ZMod p) ≠ 0 := (isUnit_one.neg.map χ.toMonoidHom).ne_zero
    exact mul_ne_zero hpR hχ1 hprod.symm

/-- **Lemma 4.3**: Gauss--Jacobi identity holding uniformly for all
characters `χ₁, χ₂ : MulChar (ZMod p) R`. -/
theorem jacobiSum_eq_gaussSum_div_add {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Field R]
    (hpR : (p : R) ≠ 0) (χ₁ χ₂ : MulChar (ZMod p) R) {ψ : AddChar (ZMod p) R}
    (hψ : ψ.IsPrimitive) :
    jacobiSum χ₁ χ₂ =
      gaussSum χ₁ ψ * gaussSum χ₂ ψ / gaussSum (χ₁ * χ₂) ψ +
        ((p : R) - 1) * χ₂ (-1) * deltaIndicator (χ₁ * χ₂) := by
  have hcard : (Fintype.card (ZMod p) : R) ≠ 0 := by simpa [ZMod.card] using hpR
  by_cases hmul : χ₁ * χ₂ = 1
  · rw [hmul, deltaIndicator_one, mul_one, gaussSum_one_left (addChar_isPrimitive_ne_one hψ)]
    have hχ₂ : χ₂ = χ₁⁻¹ := eq_inv_of_mul_eq_one_right hmul
    by_cases hχ₁ : χ₁ = 1
    · have h₂1 : χ₂ = 1 := by rw [hχ₂, hχ₁, inv_one]
      subst hχ₁ h₂1
      have hj : jacobiSum (1 : MulChar (ZMod p) R) 1 = (p : R) - 2 := by
        change jacobiSum (MulChar.trivial (ZMod p) R) (MulChar.trivial (ZMod p) R) = _
        rw [jacobiSum_trivial_trivial, ZMod.card]
      rw [hj, gaussSum_one_left (addChar_isPrimitive_ne_one hψ)]
      have hneg : (1 : MulChar (ZMod p) R) (-1) = 1 := MulChar.one_apply isUnit_one.neg
      rw [hneg]; ring
    · rw [MulChar.jacobiSum_of_mul_eq_one hmul hχ₁]
      have hinv := gaussSum_mul_gaussSum_inv χ₁ hψ
      rw [deltaIndicator_of_ne_one hχ₁, mul_zero, sub_zero, ← hχ₂] at hinv
      have hne : χ₂ (-1) = χ₁ (-1) := by
        rw [hχ₂, MulChar.inv_apply', inv_neg, inv_one]
      rw [hinv, hne]
      ring
  · rw [deltaIndicator_of_ne_one hmul, mul_zero, add_zero]
    exact MulChar.jacobiSum_eq_gaussSum_mul_div hcard hmul (addChar_isPrimitive_ne_one hψ)

/-- **Equation `(4.6)`**: Greene's binomial `\binom{\chi}{\varepsilon}`. -/
theorem greeneBinom_one_right {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Field R]
    (χ : MulChar (ZMod p) R) :
    greeneBinom χ (1 : MulChar (ZMod p) R) =
      -1 / (p : R) + ((p : R) - 1) / (p : R) * deltaIndicator χ := by
  rw [greeneBinom_def, ZMod.card, inv_one]
  have hneg : (1 : MulChar (ZMod p) R) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [hneg]
  by_cases hχ : χ = 1
  · subst hχ
    have hj : jacobiSum (1 : MulChar (ZMod p) R) 1 = (p : R) - 2 := by
      change jacobiSum (MulChar.trivial (ZMod p) R) (MulChar.trivial (ZMod p) R) = _
      rw [jacobiSum_trivial_trivial, ZMod.card]
    rw [hj, deltaIndicator_one, mul_one]
    by_cases hpR : (p : R) = 0
    · simp [hpR]
    · field_simp [hpR]; ring
  · rw [MulChar.jacobiSum_nontrivial_one hχ, deltaIndicator_of_ne_one hχ, mul_zero, add_zero]
    ring

/-- **Equation `(4.6)`**: Greene's binomial `\binom{\chi}{\chi}`. -/
theorem greeneBinom_self {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Field R]
    (χ : MulChar (ZMod p) R) :
    greeneBinom χ χ = greeneBinom χ (1 : MulChar (ZMod p) R) := by
  rw [greeneBinom_one_right, greeneBinom_def, ZMod.card]
  by_cases hχ : χ = 1
  · subst hχ
    have hj : jacobiSum (1 : MulChar (ZMod p) R) 1 = (p : R) - 2 := by
      change jacobiSum (MulChar.trivial (ZMod p) R) (MulChar.trivial (ZMod p) R) = _
      rw [jacobiSum_trivial_trivial, ZMod.card]
    have hneg : (1 : MulChar (ZMod p) R) (-1) = 1 := MulChar.one_apply isUnit_one.neg
    rw [inv_one, hj, deltaIndicator_one, mul_one, hneg]
    by_cases hpR : (p : R) = 0
    · simp [hpR]
    · field_simp [hpR]; ring
  · rw [MulChar.jacobiSum_of_mul_eq_one (mul_inv_cancel χ) hχ, deltaIndicator_of_ne_one hχ,
      mul_zero, add_zero]
    have hsq : χ (-1) * χ (-1) = 1 := MulChar.apply_neg_one_mul_self χ
    calc χ (-1) / (p : R) * (-χ (-1))
        = -(χ (-1) * χ (-1)) / (p : R) := by ring
      _ = -1 / (p : R) := by rw [hsq]

/-- **Equation `(4.7)`**: symmetry `\binom{\chi}{\psi} = \binom{\chi}{\chi \overline{\psi}}`. -/
theorem greeneBinom_eq_self_mul_inv {F R : Type*} [Field F] [Fintype F] [Field R]
    (χ ψ : MulChar F R) :
    greeneBinom χ ψ = greeneBinom χ (χ * ψ⁻¹) := by
  rw [greeneBinom_def, greeneBinom_def]
  have hinv : (χ * ψ⁻¹)⁻¹ = χ⁻¹ * ψ := by rw [mul_inv, inv_inv]
  have hj : jacobiSum χ (χ⁻¹ * ψ) = χ (-1) * jacobiSum χ ψ⁻¹ := by
    calc jacobiSum χ (χ⁻¹ * ψ)
        = jacobiSum (χ⁻¹ * ψ) χ := jacobiSum_comm _ _
      _ = χ (-1) * jacobiSum χ ((χ⁻¹ * ψ) * χ)⁻¹ :=
          MulChar.jacobiSum_eq_mul_swap_inv_left (χ⁻¹ * ψ) χ
      _ = χ (-1) * jacobiSum χ ψ⁻¹ := by
          rw [show (χ⁻¹ * ψ) * χ = ψ by rw [mul_comm χ⁻¹ ψ, mul_assoc, inv_mul_cancel, mul_one]]
  rw [hinv, hj, MulChar.mul_apply, MulChar.inv_apply', inv_neg, inv_one]
  have hsq : χ (-1) * χ (-1) = 1 := MulChar.apply_neg_one_mul_self χ
  calc ψ (-1) / (Fintype.card F : R) * jacobiSum χ ψ⁻¹
      = (χ (-1) * χ (-1)) * (ψ (-1) / (Fintype.card F : R) * jacobiSum χ ψ⁻¹) := by
        rw [hsq, one_mul]
    _ = χ (-1) * ψ (-1) / (Fintype.card F : R) * (χ (-1) * jacobiSum χ ψ⁻¹) := by ring

end CharacterPreliminaries

section HasseDavenport

private lemma map_gaussSum {F R S : Type*} [CommRing F] [Fintype F] [CommRing R] [CommRing S]
    (f : R →+* S) (χ : MulChar F R) (ψ : AddChar F R) :
    f (gaussSum χ ψ) = gaussSum (χ.ringHomComp f) (f.compAddChar ψ) := by
  simp only [gaussSum, map_sum, map_mul]
  rfl

private lemma coprime_perm_fin_range {m u : ℕ} (hm : 0 < m) (hcu : Nat.Coprime u m)
    {M : Type*} [CommMonoid M] (f : ℕ → M) (hf : ∀ i : ℕ, f (i % m) = f i) :
    ∏ i ∈ Finset.range m, f (u * i) = ∏ h ∈ Finset.range m, f h := by
  have hbij : Set.BijOn (fun i ↦ (u * i) % m)
      (Finset.range m : Set ℕ) (Finset.range m : Set ℕ) := by
    refine ⟨fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm)), ?_, ?_⟩
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hcong : (u : ZMod m) * (i : ZMod m) = (u : ZMod m) * (j : ZMod m) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
        exact hij
      have hunit : IsUnit (u : ZMod m) := (ZMod.isUnit_iff_coprime u m).mpr hcu
      have hijZ : (i : ZMod m) = (j : ZMod m) := hunit.mul_left_cancel hcong
      have hij_mod := (ZMod.natCast_eq_natCast_iff' i j m).mp hijZ
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij_mod
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_range] at hh
      have hunit := (ZMod.isUnit_iff_coprime u m).mpr hcu
      have : NeZero m := ⟨hm.ne'⟩
      let i : ℕ := ((hunit.unit⁻¹ : (ZMod m)ˣ) : ZMod m).val * h % m
      refine ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm)), ?_⟩
      have hZ : ((u * i : ℕ) : ZMod m) = (h : ZMod m) := by
        dsimp only [i]
        push_cast
        simp only [ZMod.natCast_mod]
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc]
        have hu1 : (u : ZMod m) * ((hunit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
          conv_lhs => lhs; rw [← hunit.unit_spec]
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hu1, one_mul]
      have hmod := (ZMod.natCast_eq_natCast_iff' (u * i) h m).mp hZ
      rwa [Nat.mod_eq_of_lt hh] at hmod
  calc ∏ i ∈ Finset.range m, f (u * i)
      = ∏ i ∈ Finset.range m, f ((u * i) % m) :=
        Finset.prod_congr rfl fun i _ ↦ (hf (u * i)).symm
    _ = ∏ h ∈ Finset.range m, f h :=
        Finset.prod_bij (fun i _ ↦ (u * i) % m)
          (fun i hi ↦ Finset.mem_coe.mp (hbij.mapsTo hi))
          (fun i hi j hj hij ↦ hbij.injOn hi hj hij)
          (fun h hh ↦ by
            obtain ⟨i, hi, rfl⟩ := hbij.surjOn hh
            exact ⟨i, hi, rfl⟩)
          (fun _ _ ↦ rfl)

private lemma padicComplex_hasseDavenport {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (χ ψ : MulChar (ZMod p) ℂ_[p]) :
    ∏ i ∈ Finset.range (orderOf ψ),
        gaussSum (χ * ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) =
      gaussSum (χ ^ orderOf ψ) (AddChar.zmodChar p hζ.pow_eq_one) *
        (χ⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p) *
        ∏ i ∈ Finset.Ico 1 (orderOf ψ),
          gaussSum (ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) := by
  set ωi : MulChar (ZMod p) ℂ_[p] := (PadicComplex.teichmullerMulChar p)⁻¹
  have hordωi : orderOf ωi = p - 1 := by
    rw [orderOf_inv, PadicComplex.orderOf_teichmullerMulChar]
  have hωipow : ωi ^ (p - 1) = 1 := hordωi ▸ pow_orderOf_eq_one ωi
  obtain ⟨r₀, hr₀⟩ := (PadicComplex.bijective_teichmullerMulChar_inv_pow p).surjective χ
  obtain ⟨k₀, hk₀⟩ := (PadicComplex.bijective_teichmullerMulChar_inv_pow p).surjective ψ
  set r : ℕ := r₀.val
  set k : ℕ := k₀.val
  have hχeq : χ = ωi ^ r := hr₀.symm
  have hψeq : ψ = ωi ^ k := hk₀.symm
  have hr_lt : r < p - 1 := r₀.isLt
  have hr_le : r ≤ p - 2 := by have := hp.out.two_le; omega
  have hψpow_sub1 : ψ ^ (p - 1) = 1 := by rw [hψeq, ← pow_mul, mul_comm, pow_mul, hωipow, one_pow]
  set m : ℕ := orderOf ψ
  have hm_dvd : m ∣ p - 1 := orderOf_dvd_of_pow_eq_one hψpow_sub1
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hp1_pos
  have hm_ndvd : ¬ p ∣ m := fun hd ↦ by
    have hp_dvd : p ∣ p - 1 := dvd_trans hd hm_dvd
    have := Nat.le_of_dvd hp1_pos hp_dvd
    omega
  set s : ℕ := (p - 1) / m
  have hms : m * s = p - 1 := Nat.mul_div_cancel' hm_dvd
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · rw [hs0, mul_zero] at hms; omega
    · exact hspos
  have hk_dvd : s ∣ k := by
    have hpow1 : ωi ^ (k * m) = 1 := by
      calc ωi ^ (k * m) = (ωi ^ k) ^ m := by rw [pow_mul]
        _ = ψ ^ m := by rw [← hψeq]
        _ = 1 := pow_orderOf_eq_one ψ
    have hdvd : p - 1 ∣ k * m := hordωi ▸ orderOf_dvd_of_pow_eq_one hpow1
    rw [← hms, mul_comm m s] at hdvd
    exact (Nat.mul_dvd_mul_iff_right hm_pos).mp hdvd
  obtain ⟨u, hu⟩ := hk_dvd
  set ψ₀ : MulChar (ZMod p) ℂ_[p] := ωi ^ s
  have hψ₀m : ψ₀ ^ m = 1 := by rw [← pow_mul, mul_comm, hms, hωipow]
  have hord_ψ₀ : orderOf ψ₀ = m := by
    rw [orderOf_pow' ωi hs_pos.ne', hordωi, ← hms, Nat.gcd_eq_right (dvd_mul_left s m)]
    exact Nat.mul_div_left m hs_pos
  have hψ_eq_pow : ψ = ψ₀ ^ u := by rw [hψeq, hu, pow_mul]
  have hcop_um : Nat.Coprime u m := by
    have hord_u : orderOf (ψ₀ ^ u) = m := hψ_eq_pow ▸ rfl
    rw [orderOf_pow ψ₀, hord_ψ₀] at hord_u
    rcases Nat.eq_zero_or_pos (Nat.gcd m u) with hg0 | hgpos
    · rw [hg0, Nat.div_zero] at hord_u; omega
    · have hg1 : Nat.gcd m u = 1 := by
        nlinarith [Nat.mul_div_cancel' (Nat.gcd_dvd_left m u)]
      exact Nat.coprime_comm.mp hg1
  have hprod_lhs :
      ∏ i ∈ Finset.range m, gaussSum (χ * ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) =
        ∏ h ∈ Finset.range m, gaussSum (χ * ψ₀ ^ h) (AddChar.zmodChar p hζ.pow_eq_one) := by
    have hcongr : ∀ i ∈ Finset.range m,
        gaussSum (χ * ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) =
          gaussSum (χ * ψ₀ ^ (u * i)) (AddChar.zmodChar p hζ.pow_eq_one) := by
      intro i _; rw [hψ_eq_pow, ← pow_mul]
    rw [Finset.prod_congr rfl hcongr]
    refine coprime_perm_fin_range hm_pos hcop_um
      (fun k ↦ gaussSum (χ * ψ₀ ^ k) (AddChar.zmodChar p hζ.pow_eq_one)) fun a ↦ ?_
    have ha : ψ₀ ^ (a % m) = ψ₀ ^ a := by
      conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hψ₀m, one_pow, one_mul]
    rw [ha]
  have hprod_rhs :
      ∏ i ∈ Finset.Ico 1 m, gaussSum (ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) =
        ∏ h ∈ Finset.Ico 1 m, gaussSum (ψ₀ ^ h) (AddChar.zmodChar p hζ.pow_eq_one) := by
    have hIco : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h1 := coprime_perm_fin_range hm_pos hcop_um
      (fun k ↦ gaussSum (ψ₀ ^ k) (AddChar.zmodChar p hζ.pow_eq_one)) fun a ↦ by
        have ha : ψ₀ ^ (a % m) = ψ₀ ^ a := by
          conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hψ₀m, one_pow, one_mul]
        rw [ha]
    rw [hIco, Finset.prod_insert (by simp), Finset.prod_insert (by simp), mul_zero] at h1
    have hne : gaussSum (ψ₀ ^ 0) (AddChar.zmodChar p hζ.pow_eq_one) ≠ 0 := by
      rw [pow_zero, gaussSum_one_left (PadicComplex.zmodChar_ne_one hζ)]
      exact neg_ne_zero.mpr one_ne_zero
    have h0 := mul_left_cancel₀ hne h1
    rw [← h0]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hψ_eq_pow, ← pow_mul]
  rw [hprod_lhs, hprod_rhs]
  set π : ℂ_[p] := PadicComplex.dworkUniformizer hζ
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have h2q : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hs_div : (s : ℚ) / ((p : ℚ) - 1) = 1 / (m : ℚ) := by
    have hms_q : (m : ℚ) * (s : ℚ) = (p : ℚ) - 1 := by
      have h1 : ((m * s : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hms
      rwa [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
    have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [← hms_q]; field_simp [hm_q]
  have hgk_lhs : ∀ h : ℕ,
      gaussSum (χ * ψ₀ ^ h) (AddChar.zmodChar p hζ.pow_eq_one) =
        -π ^ Nat.floor (((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m)) *
          PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
            (Int.fract ((h : ℚ) / m + (r : ℚ) / ((p : ℚ) - 1)))
            (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_add
              (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
                (PadicInt.GrossKoblitz.not_dvd_den_natCast h) hm_ndvd)
              (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                (PadicInt.GrossKoblitz.not_dvd_den_natCast r)))))) := by
    intro h
    have hch : χ * ψ₀ ^ h = ωi ^ ((r + s * h : ℕ) : ℤ) := by
      rw [zpow_natCast, hχeq, pow_add, pow_mul]
    have hq : (((r + s * h : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1) =
        (r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m := by
      calc (((r + s * h : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1)
          = (r : ℚ) / ((p : ℚ) - 1) + ((s : ℚ) / ((p : ℚ) - 1)) * (h : ℚ) := by
            push_cast; ring
        _ = (r : ℚ) / ((p : ℚ) - 1) + (1 / (m : ℚ)) * (h : ℚ) := by rw [hs_div]
        _ = (r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m := by ring
    have hfr : Int.fract ((((r + s * h : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1)) =
        Int.fract ((h : ℚ) / m + (r : ℚ) / ((p : ℚ) - 1)) := by
      rw [hq, add_comm]
    have hfl : Nat.floor (((p : ℚ) - 1) *
          Int.fract ((((r + s * h : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1))) =
        Nat.floor (((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m)) := by
      rw [hq]
    rw [hch, PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq hζ]
    change -π ^ _ * PadicInt.toPadicComplex p (PadicInt.moritaGamma _) =
      -π ^ _ * PadicInt.toPadicComplex p (PadicInt.moritaGamma _)
    rw [hfl]
    congr 3
    exact PadicInt.GrossKoblitz.ofRat_inj.mpr hfr
  have hgk_rhs0 :
      gaussSum (χ ^ m) (AddChar.zmodChar p hζ.pow_eq_one) =
        -π ^ Nat.floor (((p : ℚ) - 1) * Int.fract ((m * r : ℚ) / ((p : ℚ) - 1))) *
          PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
            (Int.fract ((m * r : ℚ) / ((p : ℚ) - 1)))
            (PadicInt.GrossKoblitz.not_dvd_den_fract
              (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                (PadicInt.GrossKoblitz.not_dvd_den_mul
                  (PadicInt.GrossKoblitz.not_dvd_den_natCast m)
                  (PadicInt.GrossKoblitz.not_dvd_den_natCast r)))))) := by
    have hch : χ ^ m = ωi ^ ((m * r : ℕ) : ℤ) := by
      rw [zpow_natCast, hχeq, ← pow_mul, mul_comm]
    have hq : (((m * r : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1) = (m * r : ℚ) / ((p : ℚ) - 1) := by
      push_cast; rfl
    have hfr : Int.fract ((((m * r : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1)) =
        Int.fract ((m * r : ℚ) / ((p : ℚ) - 1)) := by rw [hq]
    have hfl : Nat.floor (((p : ℚ) - 1) *
          Int.fract ((((m * r : ℕ) : ℤ) : ℚ) / ((p : ℚ) - 1))) =
        Nat.floor (((p : ℚ) - 1) * Int.fract ((m * r : ℚ) / ((p : ℚ) - 1))) := by
      rw [hq]
    rw [hch, PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq hζ]
    change -π ^ _ * PadicInt.toPadicComplex p (PadicInt.moritaGamma _) =
      -π ^ _ * PadicInt.toPadicComplex p (PadicInt.moritaGamma _)
    rw [hfl]
    congr 3
    exact PadicInt.GrossKoblitz.ofRat_inj.mpr hfr
  have hgk_rhsi : ∀ h ∈ Finset.Ico 1 m,
      gaussSum (ψ₀ ^ h) (AddChar.zmodChar p hζ.pow_eq_one) =
        -π ^ (s * h) * PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
          ((h : ℚ) / m)
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h) hm_ndvd))) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hsh_le : s * h ≤ p - 2 := by
      have hm1 : h ≤ m - 1 := Nat.le_pred_of_lt hh.2
      calc s * h ≤ s * (m - 1) := Nat.mul_le_mul_left s hm1
        _ = s * m - s := by rw [Nat.mul_sub_left_distrib s m 1, mul_one]
        _ = p - 1 - s := by rw [mul_comm s m, hms]
        _ ≤ p - 2 := by omega
    have hch : ψ₀ ^ h = ωi ^ (s * h) := by rw [← pow_mul]
    have hq : ((s * h : ℕ) : ℚ) / ((p : ℚ) - 1) = (h : ℚ) / m := by
      calc ((s * h : ℕ) : ℚ) / ((p : ℚ) - 1)
          = ((s : ℚ) / ((p : ℚ) - 1)) * (h : ℚ) := by push_cast; ring
        _ = (1 / (m : ℚ)) * (h : ℚ) := by rw [hs_div]
        _ = (h : ℚ) / m := by ring
    rw [hch, PadicComplex.gaussSum_teichmullerMulChar_inv_pow_nat_eq hζ hsh_le]
    congr 3
    exact PadicInt.GrossKoblitz.ofRat_inj.mpr hq
  have hchar_m : (χ⁻¹ ^ m) (m : ZMod p) =
      PadicInt.toPadicComplex p ((PadicInt.teichmullerMulChar p m) ^ (m * r)) := by
    rw [hχeq]
    dsimp only [ωi]
    rw [← inv_pow, inv_inv, ← pow_mul, mul_comm r m]
    rcases Nat.eq_zero_or_pos (m * r) with hmr | hmr
    · have hm0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hm_ndvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
      rw [hmr, pow_zero, pow_zero, map_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr hm0)]
    · rw [MulChar.pow_apply' _ hmr.ne', PadicComplex.teichmullerMulChar_apply, ← map_pow]
  rw [Finset.prod_congr rfl fun h _ ↦ hgk_lhs h, hgk_rhs0,
    Finset.prod_congr rfl hgk_rhsi, hchar_m]
  simp_rw [neg_mul, Finset.prod_neg, Finset.prod_mul_distrib, Finset.card_range]
  have hcard_Ico : (Finset.Ico 1 m).card = m - 1 := by simp
  rw [hcard_Ico, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hsign : (-1 : ℂ_[p]) ^ m = (-1 : ℂ_[p]) * (-1 : ℂ_[p]) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_add, pow_one, mul_comm]
  set eL := ∑ h ∈ Finset.range m,
    Nat.floor (((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m))
  set eR0 := Nat.floor (((p : ℚ) - 1) * Int.fract ((m * r : ℚ) / ((p : ℚ) - 1)))
  set eR1 := ∑ h ∈ Finset.Ico 1 m, s * h
  have hexp_eq : eL = eR0 + eR1 := by
    have hterm : ∀ h : ℕ,
        ((Nat.floor (((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m)) : ℕ) : ℤ) =
          (r : ℤ) + (s : ℤ) * (h : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋ := by
      intro h
      have hp1_z : (((p - 1 : ℕ) : ℤ) : ℚ) = (p : ℚ) - 1 := by
        rw [Int.cast_natCast, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
      have hint : ((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m) =
          (((r : ℤ) + (s : ℤ) * (h : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋ : ℤ) : ℚ) := by
        rw [Int.fract]
        have hsq : ((p : ℚ) - 1) * ((h : ℚ) / (m : ℚ)) = (s : ℚ) * (h : ℚ) := by
          calc ((p : ℚ) - 1) * ((h : ℚ) / (m : ℚ))
              = ((p : ℚ) - 1) * (1 / (m : ℚ)) * (h : ℚ) := by ring
            _ = ((p : ℚ) - 1) * ((s : ℚ) / ((p : ℚ) - 1)) * (h : ℚ) := by rw [← hs_div]
            _ = (s : ℚ) * (h : ℚ) := by field_simp [hp1_q_pos.ne']
        rw [mul_sub, mul_add, mul_div_cancel₀ _ hp1_q_pos.ne', hsq]
        rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
          Int.cast_natCast, Int.cast_mul, hp1_z]
      have hnn : 0 ≤ ((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m) :=
        mul_nonneg hp1_q_pos.le (Int.fract_nonneg _)
      have hz_nn : 0 ≤ (r : ℤ) + (s : ℤ) * (h : ℤ) -
          ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋ := by
        have : (0 : ℚ) ≤ (((r : ℤ) + (s : ℤ) * (h : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋ : ℤ) : ℚ) :=
          hint ▸ hnn
        exact_mod_cast this
      have hnat : ((p : ℚ) - 1) * Int.fract ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m) =
          ((((r : ℤ) + (s : ℤ) * (h : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋).toNat : ℕ) : ℚ) := by
        rw [hint]
        symm
        calc ((((r : ℤ) + (s : ℤ) * (h : ℤ) -
                ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋).toNat : ℕ) : ℚ)
            = ((((r : ℤ) + (s : ℤ) * (h : ℤ) -
                ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋).toNat : ℤ) : ℚ) :=
              (Int.cast_natCast _).symm
          _ = (((r : ℤ) + (s : ℤ) * (h : ℤ) -
                ((p - 1 : ℕ) : ℤ) * ⌊(r : ℚ) / ((p : ℚ) - 1) + (h : ℚ) / m⌋ : ℤ) : ℚ) := by
              rw [Int.toNat_of_nonneg hz_nn]
      rw [hnat, Nat.floor_natCast, Int.toNat_of_nonneg hz_nn]
    have heR0_eq : (eR0 : ℤ) = (m : ℤ) * (r : ℤ) -
        ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋ := by
      have hp1_z : (((p - 1 : ℕ) : ℤ) : ℚ) = (p : ℚ) - 1 := by
        rw [Int.cast_natCast, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
      have hint : ((p : ℚ) - 1) * Int.fract ((m * r : ℚ) / ((p : ℚ) - 1)) =
          (((m : ℤ) * (r : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋ : ℤ) : ℚ) := by
        rw [Int.fract]
        rw [mul_sub, mul_div_cancel₀ _ hp1_q_pos.ne']
        rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, hp1_z]
      have hnn : 0 ≤ ((p : ℚ) - 1) * Int.fract ((m * r : ℚ) / ((p : ℚ) - 1)) :=
        mul_nonneg hp1_q_pos.le (Int.fract_nonneg _)
      have hz_nn : 0 ≤ (m : ℤ) * (r : ℤ) -
          ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋ := by
        have : (0 : ℚ) ≤ (((m : ℤ) * (r : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋ : ℤ) : ℚ) := hint ▸ hnn
        exact_mod_cast this
      have hnat : ((p : ℚ) - 1) * Int.fract ((m * r : ℚ) / ((p : ℚ) - 1)) =
          ((((m : ℤ) * (r : ℤ) -
            ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋).toNat : ℕ) : ℚ) := by
        rw [hint]
        symm
        calc ((((m : ℤ) * (r : ℤ) -
                ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋).toNat : ℕ) : ℚ)
            = ((((m : ℤ) * (r : ℤ) -
                ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋).toNat : ℤ) : ℚ) :=
              (Int.cast_natCast _).symm
          _ = (((m : ℤ) * (r : ℤ) -
                ((p - 1 : ℕ) : ℤ) * ⌊(m * r : ℚ) / ((p : ℚ) - 1)⌋ : ℤ) : ℚ) := by
              rw [Int.toNat_of_nonneg hz_nn]
      dsimp only [eR0]
      rw [hnat, Nat.floor_natCast, Int.toNat_of_nonneg hz_nn]
    have hsum_z : (eL : ℤ) = (eR0 : ℤ) + (eR1 : ℤ) := by
      dsimp only [eL, eR1]
      rw [Nat.cast_sum, Finset.sum_congr rfl fun h _ ↦ hterm h, Nat.cast_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have hherm := Rat.sum_floor_add_div ((r : ℚ) / ((p : ℚ) - 1)) hm_pos
      have hm_mul_div :
          (m : ℚ) * ((r : ℚ) / ((p : ℚ) - 1)) = (m * r : ℚ) / ((p : ℚ) - 1) := by ring
      rw [hm_mul_div] at hherm
      rw [hherm, heR0_eq]
      have hIco : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_add, Nat.cast_mul, ← Finset.mul_sum]
      ring
    exact_mod_cast hsum_z
  have hgamma := congrArg (PadicInt.toPadicComplex p)
    (PadicInt.moritaGamma_fract_mul_div_sub_one (p := p) hm_pos hm_ndvd hr_le)
  simp only [map_mul, map_prod] at hgamma
  have hprod_gamma :
      ∏ x ∈ Finset.range m, PadicInt.toPadicComplex p (PadicInt.moritaGamma
        (PadicInt.GrossKoblitz.ofRat (Int.fract ((x : ℚ) / m + (r : ℚ) / ((p : ℚ) - 1))) _)) =
      PadicInt.toPadicComplex p (PadicInt.teichmullerMulChar p m ^ (m * r)) *
        PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
          (Int.fract ((m * r : ℚ) / ((p : ℚ) - 1))) _)) *
        ∏ h ∈ Finset.Ico 1 m, PadicInt.toPadicComplex p
          (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat ((h : ℚ) / m) _)) := hgamma.symm
  rw [hsign, hexp_eq, pow_add, hprod_gamma]
  ring

/-- **Theorem 4.4 (`\label{hd}`, Hasse--Davenport product relation)**:
for any field `R` of characteristic zero, primitive `p`-th root of unity `ζ : R`, and
multiplicative characters `χ, ψ : MulChar (ZMod p) R` with `m = orderOf ψ`,
`∏ i ∈ range m, g(χ ψ^i) = g(χ^m) * χ^{-m}(m) * ∏ i ∈ Ico 1 m, g(ψ^i)`. -/
theorem prod_gaussSum_hasseDavenport {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Field R]
    [CharZero R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) (χ ψ : MulChar (ZMod p) R) :
    ∏ i ∈ Finset.range (orderOf ψ),
        gaussSum (χ * ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) =
      gaussSum (χ ^ orderOf ψ) (AddChar.zmodChar p hζ.pow_eq_one) *
        (χ⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p) *
        ∏ i ∈ Finset.Ico 1 (orderOf ψ),
          gaussSum (ψ ^ i) (AddChar.zmodChar p hζ.pow_eq_one) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set S : Set R := {ζ, χ (g : ZMod p), ψ (g : ZMod p)}
  have hS_fin : S.Finite := by simp [S]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hg_ord : ∀ u : (ZMod p)ˣ, u ^ (p - 1) = 1 := fun u ↦ by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rw [← hcard, pow_card_eq_one]
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (IsIntegral.pow_iff (R := ℚ) hp.out.pos).mp (hζ.pow_eq_one ▸ isIntegral_one)
    · have hpow : χ (g : ZMod p) ^ (p - 1) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hg_ord g, Units.val_one, map_one]
      exact (IsIntegral.pow_iff (R := ℚ) hp1_pos).mp (hpow ▸ isIntegral_one)
    · have hpow : ψ (g : ZMod p) ^ (p - 1) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hg_ord g, Units.val_one, map_one]
      exact (IsIntegral.pow_iff (R := ℚ) hp1_pos).mp (hpow ▸ isIntegral_one)
  let K : IntermediateField ℚ R := IntermediateField.adjoin ℚ S
  have hfin : FiniteDimensional ℚ K := by
    have : Finite S := hS_fin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin hS_int
  have halg : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have hζK_mem : ζ ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hχ_mem : ∀ x : ZMod p, χ x ∈ K := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [MulChar.map_zero]; exact zero_mem K
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
      have hmem : χ (g : ZMod p) ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
      set m : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
      have hm_z : (m : ℤ) = k % ((p - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hp1_pos.ne'))
      have hk_eq : g ^ k = g ^ m := by
        have hdiv : k = ((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ)) + (m : ℤ) := by
          rw [hm_z]; exact (Int.mul_ediv_add_emod k _).symm
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hg_ord g, one_zpow, one_mul,
          zpow_natCast]
      have hx_eq : x = (g : ZMod p) ^ m := by
        rw [← Units.val_pow_eq_pow_val, ← hk_eq, hk, Units.val_mk0]
      rw [hx_eq, map_pow]
      exact pow_mem hmem m
  have hψ_mem : ∀ x : ZMod p, ψ x ∈ K := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [MulChar.map_zero]; exact zero_mem K
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
      have hmem : ψ (g : ZMod p) ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
      set m : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
      have hm_z : (m : ℤ) = k % ((p - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hp1_pos.ne'))
      have hk_eq : g ^ k = g ^ m := by
        have hdiv : k = ((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ)) + (m : ℤ) := by
          rw [hm_z]; exact (Int.mul_ediv_add_emod k _).symm
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hg_ord g, one_zpow, one_mul,
          zpow_natCast]
      have hx_eq : x = (g : ZMod p) ^ m := by
        rw [← Units.val_pow_eq_pow_val, ← hk_eq, hk, Units.val_mk0]
      rw [hx_eq, map_pow]
      exact pow_mem hmem m
  let ζK : K := ⟨ζ, hζK_mem⟩
  let χK : MulChar (ZMod p) K :=
    { toFun := fun x ↦ ⟨χ x, hχ_mem x⟩
      map_one' := Subtype.ext (χ.map_one)
      map_mul' := fun x y ↦ Subtype.ext (χ.map_mul x y)
      map_nonunit' := fun _ ha ↦ Subtype.ext (χ.map_nonunit ha) }
  let ψK : MulChar (ZMod p) K :=
    { toFun := fun x ↦ ⟨ψ x, hψ_mem x⟩
      map_one' := Subtype.ext (ψ.map_one)
      map_mul' := fun x y ↦ Subtype.ext (ψ.map_mul x y)
      map_nonunit' := fun _ ha ↦ Subtype.ext (ψ.map_nonunit ha) }
  let vK : K →+* R := K.val.toRingHom
  have hζK : IsPrimitiveRoot ζK p :=
    IsPrimitiveRoot.of_map_of_injective (f := vK) hζ K.val.injective
  let ι : K →+* ℂ_[p] := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ_[p]).toRingHom
  have hι_inj : Function.Injective ι := ι.injective
  have hζC : IsPrimitiveRoot (ι ζK) p := hζK.map_of_injective hι_inj
  have hord : orderOf (ψK.ringHomComp ι) = orderOf ψ := by
    rw [MulChar.orderOf_ringHomComp hι_inj]
    have hψR : ψK.ringHomComp vK = ψ := by ext x; rfl
    rw [← hψR, MulChar.orderOf_ringHomComp K.val.injective]
  have hC := padicComplex_hasseDavenport hζC (χK.ringHomComp ι) (ψK.ringHomComp ι)
  rw [hord] at hC
  have hmul_comp : ∀ α β : MulChar (ZMod p) K,
      (α * β).ringHomComp ι = α.ringHomComp ι * β.ringHomComp ι := fun α β ↦ by ext x; simp
  have hpow_comp : ∀ (α : MulChar (ZMod p) K) (k : ℕ),
      (α ^ k).ringHomComp ι = α.ringHomComp ι ^ k := fun α k ↦ by
    ext x
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [MulChar.one_apply x.isUnit]
    · simp [MulChar.pow_apply' _ hk.ne']
  have hinv_comp : ∀ α : MulChar (ZMod p) K,
      α⁻¹.ringHomComp ι = (α.ringHomComp ι)⁻¹ := fun α ↦ by
    ext u; rw [MulChar.ringHomComp_apply, MulChar.inv_apply, MulChar.inv_apply,
      MulChar.ringHomComp_apply]
  have hK_eq :
      ∏ i ∈ Finset.range (orderOf ψ),
          gaussSum (χK * ψK ^ i) (AddChar.zmodChar p hζK.pow_eq_one) =
        gaussSum (χK ^ orderOf ψ) (AddChar.zmodChar p hζK.pow_eq_one) *
          (χK⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p) *
          ∏ i ∈ Finset.Ico 1 (orderOf ψ),
            gaussSum (ψK ^ i) (AddChar.zmodChar p hζK.pow_eq_one) := by
    apply hι_inj
    simp only [map_mul, map_prod, map_gaussSum, hmul_comp, hpow_comp]
    have hadd : ι.compAddChar (AddChar.zmodChar p hζK.pow_eq_one) =
        AddChar.zmodChar p hζC.pow_eq_one := by
      ext a; simp [AddChar.zmodChar_apply]
    simp_rw [hadd]
    have hpt : ι ((χK⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p)) =
        ((χK.ringHomComp ι)⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p) := by
      have := hpow_comp χK⁻¹ (orderOf ψ)
      rw [hinv_comp] at this
      exact congrArg (fun f : MulChar (ZMod p) ℂ_[p] ↦ f (orderOf ψ : ZMod p)) this
    rw [hpt]
    exact hC
  have hR_eq := congrArg vK hK_eq
  simp only [map_mul, map_prod] at hR_eq
  have haddR : vK.compAddChar (AddChar.zmodChar p hζK.pow_eq_one) =
      AddChar.zmodChar p hζ.pow_eq_one := by
    ext a
    change vK ((AddChar.zmodChar p hζK.pow_eq_one) a) = (AddChar.zmodChar p hζ.pow_eq_one) a
    simp only [AddChar.zmodChar_apply, map_pow]
    rfl
  simp_rw [map_gaussSum, haddR] at hR_eq
  have hχR : χK.ringHomComp vK = χ := by ext x; rfl
  have hψR : ψK.ringHomComp vK = ψ := by ext x; rfl
  have hmulR : ∀ α β : MulChar (ZMod p) K,
      (α * β).ringHomComp vK = α.ringHomComp vK * β.ringHomComp vK := fun α β ↦ by
    ext u; simp
  have hpowR : ∀ (α : MulChar (ZMod p) K) (k : ℕ),
      (α ^ k).ringHomComp vK = α.ringHomComp vK ^ k := fun α k ↦ by
    ext u
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [MulChar.one_apply u.isUnit]
    · simp [MulChar.pow_apply' _ hk.ne']
  have hinvR : ∀ α : MulChar (ZMod p) K,
      α⁻¹.ringHomComp vK = (α.ringHomComp vK)⁻¹ := fun α ↦ by
    ext u; rw [MulChar.ringHomComp_apply, MulChar.inv_apply, MulChar.inv_apply,
      MulChar.ringHomComp_apply]
  have hptR : vK ((χK⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p)) =
      (χ⁻¹ ^ orderOf ψ) (orderOf ψ : ZMod p) := by
    have := hpowR χK⁻¹ (orderOf ψ)
    rw [hinvR, hχR] at this
    exact congrArg (fun f : MulChar (ZMod p) R ↦ f (orderOf ψ : ZMod p)) this
  simp only [hmulR, hpowR, hχR, hψR, hptR] at hR_eq
  exact hR_eq

/-- Hasse--Davenport specialization at `m = 2` (eq. `(4.4)` at `ψ = φ` in Proposition 5.3):
for an odd prime `p` and `χ : MulChar (ZMod p) R`,
`g(χ) * g(φ * χ) = g(χ ^ 2) * g(φ) * χ⁻¹ 4`. -/
theorem gaussSum_mul_quadraticChar_hasseDavenport {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [Field R] [CharZero R] {ζ : R} (hζ : IsPrimitiveRoot ζ p)
    (χ : MulChar (ZMod p) R) :
    gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R) * χ)
          (AddChar.zmodChar p hζ.pow_eq_one) =
      gaussSum (χ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R))
          (AddChar.zmodChar p hζ.pow_eq_one) *
        χ⁻¹ (4 : ZMod p) := by
  let φ : MulChar (ZMod p) R := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R)
  have hpR : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  have hφ_ne : φ ≠ 1 := by
    intro h0
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hpR
    have hfa := congrArg (fun f : MulChar (ZMod p) R ↦ f (a : ZMod p)) h0
    simp only [φ, MulChar.ringHomComp_apply, eq_intCast, ha, Int.cast_neg, Int.cast_one,
      MulChar.one_apply a.isUnit] at hfa
    exact two_ne_zero (by linear_combination -hfa : (2 : R) = 0)
  have hφ_sq : φ ^ 2 = 1 := by
    ext u
    rw [MulChar.pow_apply' _ (by norm_num)]
    dsimp only [φ]
    rw [MulChar.ringHomComp_apply, eq_intCast, ← Int.cast_pow, quadraticChar_sq_one u.ne_zero,
      Int.cast_one, MulChar.one_apply u.isUnit]
  have hord : orderOf φ = 2 := orderOf_eq_prime hφ_sq hφ_ne
  have hd := prod_gaussSum_hasseDavenport hζ χ φ
  rw [hord] at hd
  rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, mul_one, pow_one] at hd
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton, pow_one] at hd
  have h4 : (χ⁻¹ ^ 2) ((2 : ℕ) : ZMod p) = χ⁻¹ (4 : ZMod p) := by
    rw [MulChar.pow_apply' _ (by norm_num), ← map_pow]; norm_num
  rw [h4] at hd
  calc gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum (φ * χ) (AddChar.zmodChar p hζ.pow_eq_one)
      = gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum (χ * φ) (AddChar.zmodChar p hζ.pow_eq_one) := by rw [mul_comm φ χ]
    _ = gaussSum (χ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) *
          (χ⁻¹ (4 : ZMod p)) * gaussSum φ (AddChar.zmodChar p hζ.pow_eq_one) := hd
    _ = gaussSum (χ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum φ (AddChar.zmodChar p hζ.pow_eq_one) * χ⁻¹ (4 : ZMod p) := by ring

end HasseDavenport

section RootCounting

/-- **Proposition 4.5, existence criterion**:
for prime `p`, `b ≠ 0` in `ZMod p`, `0 < n`, and `d = gcd n (p - 1)`,
`b ^ ((p - 1) / d) = 1 ↔ ∃ y : ZMod p, y ^ n = b`. -/
theorem pow_div_gcd_eq_one_iff_exists_pow_eq {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {b : ZMod p} (hb : b ≠ 0) :
    b ^ ((p - 1) / Nat.gcd n (p - 1)) = 1 ↔ ∃ y : ZMod p, y ^ n = b := by
  set d := Nat.gcd n (p - 1)
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n (p - 1)
  have hd_dvd_p : d ∣ p - 1 := Nat.gcd_dvd_right n (p - 1)
  have hmul : n * ((p - 1) / d) = (n / d) * (p - 1) := by
    calc n * ((p - 1) / d) = (d * (n / d)) * ((p - 1) / d) := by
          rw [Nat.mul_div_cancel' hd_dvd_n]
      _ = (n / d) * (d * ((p - 1) / d)) := by ring
      _ = (n / d) * (p - 1) := by rw [Nat.mul_div_cancel' hd_dvd_p]
  constructor
  · intro hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    set u : (ZMod p)ˣ := Units.mk0 b hb
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    have hpow_u : g ^ (k * (((p - 1) / d : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
        Units.val_mk0, hpow]
    have hdvd_p1 : ((p - 1 : ℕ) : ℤ) ∣ k * (((p - 1) / d : ℕ) : ℤ) := by
      have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hpow_u
      rwa [hord_g] at h1
    have hdvd_k : (d : ℤ) ∣ k := by
      have hp1_eq : ((p - 1 : ℕ) : ℤ) = (d : ℤ) * (((p - 1) / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd_p).symm
      have hpos : (((p - 1) / d : ℕ) : ℤ) ≠ 0 := by
        have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hn
        exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hp1 hd_dvd_p) hd_pos).ne'
      rw [hp1_eq] at hdvd_p1
      exact (Int.mul_dvd_mul_iff_right hpos).mp hdvd_p1
    obtain ⟨q, hq⟩ := hdvd_k
    have hbez : (d : ℤ) = (n : ℤ) * Nat.gcdA n (p - 1) + ((p - 1 : ℕ) : ℤ) * Nat.gcdB n (p - 1) :=
      Nat.gcd_eq_gcd_ab n (p - 1)
    set y : (ZMod p)ˣ := g ^ (q * Nat.gcdA n (p - 1))
    refine ⟨(y : ZMod p), ?_⟩
    have hyu : y ^ n = u := by
      dsimp only [y]
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : q * Nat.gcdA n (p - 1) * (n : ℤ) =
          k - ((p - 1 : ℕ) : ℤ) * (q * Nat.gcdB n (p - 1)) := by
        dsimp only [d] at hbez hq
        rw [hq]
        linear_combination -q * hbez
      have hgp1 : g ^ ((p - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hcard, pow_card_eq_one]
      rw [hexp, zpow_sub, zpow_mul, hgp1, one_zpow, inv_one, mul_one, hk]
    rw [← Units.val_pow_eq_pow_val, hyu, Units.val_mk0]
  · rintro ⟨y, rfl⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hb (by rw [h0, zero_pow hn.ne'])
    rw [← pow_mul, hmul, mul_comm, pow_mul, ZMod.pow_card_sub_one_eq_one hy0, one_pow]

/-- **Proposition 4.5, `b^((p-1)/d) = 1` branch**:
for prime `p`, `b ≠ 0`, `0 < n`, if `b ^ ((p - 1) / d) = 1`, then `{y : ZMod p | y ^ n = b}`
has cardinality `d = gcd n (p - 1)`. -/
theorem card_filter_pow_eq_zmod_of_pow_eq_one {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {b : ZMod p} (hb : b ≠ 0) (hpow : b ^ ((p - 1) / Nat.gcd n (p - 1)) = 1) :
    (Finset.univ.filter (fun y : ZMod p ↦ y ^ n = b)).card = Nat.gcd n (p - 1) := by
  obtain ⟨y₀, hy₀⟩ := (pow_div_gcd_eq_one_iff_exists_pow_eq hn hb).mp hpow
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hb (by rw [← hy₀, h0, zero_pow hn.ne'])
  set u₀ : (ZMod p)ˣ := Units.mk0 y₀ hy₀_ne
  set b₀ : (ZMod p)ˣ := Units.mk0 b hb
  have hu₀ : u₀ ^ n = b₀ := Units.ext (by simp [u₀, b₀, hy₀])
  let φ : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom n
  have hker : Nat.card φ.ker = Nat.gcd n (p - 1) := by
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rw [IsCyclic.card_powMonoidHom_ker (G := (ZMod p)ˣ) n, hcard, Nat.gcd_comm]
  rw [← hker, Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun y hy ↦ ⟨Units.mk0 y (fun h0 ↦ hb (by
        rw [Finset.mem_filter] at hy; rw [← hy.2, h0, zero_pow hn.ne'])) * u₀⁻¹, by
      rw [Finset.mem_filter] at hy
      simp only [MonoidHom.mem_ker, φ, powMonoidHom_apply, mul_pow, inv_pow]
      have hyu : Units.mk0 y (fun h0 ↦ hb (by rw [← hy.2, h0, zero_pow hn.ne'])) ^ n = u₀ ^ n := by
        calc Units.mk0 y _ ^ n = b₀ := Units.ext (by simp [b₀, hy.2])
          _ = u₀ ^ n := hu₀.symm
      rw [hyu, mul_inv_cancel]⟩) ?_ ?_ ?_
  · intro y _; exact Finset.mem_univ _
  · intro y₁ _ y₂ _ heq
    have h1 := congrArg (fun k : φ.ker ↦ ((k : (ZMod p)ˣ) * u₀ : (ZMod p)ˣ).val) heq
    simpa [inv_mul_cancel_right] using h1
  · rintro ⟨k, hk⟩ _
    have hk_pow : k ^ n = 1 := by simpa [φ] using hk
    refine ⟨((k * u₀ : (ZMod p)ˣ) : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← Units.val_pow_eq_pow_val, mul_pow, hk_pow, one_mul, hu₀, Units.val_mk0]
    · ext; simp

/-- **Proposition 4.5, `b^((p-1)/d) ≠ 1` branch**:
for prime `p`, `b ≠ 0`, `0 < n`, if `b ^ ((p - 1) / d) ≠ 1`, then no `y : ZMod p` solves
`y ^ n = b`. -/
theorem card_filter_pow_eq_zmod_of_pow_ne_one {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {b : ZMod p} (hb : b ≠ 0) (hpow : b ^ ((p - 1) / Nat.gcd n (p - 1)) ≠ 1) :
    (Finset.univ.filter (fun y : ZMod p ↦ y ^ n = b)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy
  exact hpow ((pow_div_gcd_eq_one_iff_exists_pow_eq hn hb).mpr ⟨y, hy⟩)

end RootCounting

section PadicPreliminaries

/-- **Theorem 4.6**: Gross--Koblitz formula in `ℂ_[p]`
expressing `g(ω_p⁻¹ ^ j)` for any `j : ℤ`. -/
theorem grossKoblitz_gaussSum {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (j : ℤ) :
    gaussSum ((PadicComplex.teichmullerMulChar p)⁻¹ ^ j) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(PadicComplex.dworkUniformizer hζ) ^
          (Nat.floor (((p : ℚ) - 1) * Int.fract ((j : ℚ) / ((p : ℚ) - 1)))) *
        PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
          (Int.fract ((j : ℚ) / ((p : ℚ) - 1)))
          (PadicInt.GrossKoblitz.not_dvd_den_fract
            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
              (PadicInt.GrossKoblitz.not_dvd_den_intCast j))))) :=
  PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq hζ j

/-- Gross--Koblitz formula for the quadratic character `φ` at an odd prime `p`. -/
theorem grossKoblitz_quadraticChar {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
        (AddChar.zmodChar p hζ.pow_eq_one) =
      -(PadicComplex.dworkUniformizer hζ) ^ ((p - 1) / 2) *
        PadicInt.toPadicComplex p (PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat (1 / 2 : ℚ)
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast 1)
            (fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd))))) :=
  PadicComplex.gaussSum_quadraticChar_eq hp2 hζ

/-- **Equation `(4.9)`**: Morita's multiplication formula at `x = r / (p - 1)`. -/
theorem moritaGamma_mul_formula {p m r : ℕ} [Fact p.Prime] (hm0 : 0 < m) (hm : ¬ p ∣ m)
    (hr : r ≤ p - 1) :
    (∏ h ∈ Finset.range m, PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
        ((((r : ℚ) / (p - 1)) + h) / m)
        (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
          (PadicInt.GrossKoblitz.not_dvd_den_add
            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
              (PadicInt.GrossKoblitz.not_dvd_den_natCast r))
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h)) hm))) =
      (PadicInt.teichmullerMulChar p m) ^ r *
        PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat ((r : ℚ) / (p - 1))
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast r))) *
        ∏ h ∈ Finset.Ico 1 m, PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat ((h : ℚ) / m)
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h) hm)) :=
  PadicInt.prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow hm0 hm hr

/-- **Equation `(4.10)`**: positive fractional-part shift of Morita's multiplication formula. -/
theorem moritaGamma_fract_pos_mul {p t j : ℕ} [Fact p.Prime] (ht0 : 0 < t) (ht : ¬ p ∣ t)
    (hj : j ≤ p - 2) :
    (PadicInt.teichmullerMulChar p t) ^ (t * j) *
        PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat (Int.fract ((t * j : ℚ) / (p - 1)))
          (PadicInt.GrossKoblitz.not_dvd_den_fract
            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
              (PadicInt.GrossKoblitz.not_dvd_den_mul
                (PadicInt.GrossKoblitz.not_dvd_den_natCast t)
                (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) *
        (∏ h ∈ Finset.Ico 1 t, PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat ((h : ℚ) / t)
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h) ht))) =
      ∏ h ∈ Finset.range t, PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
        (Int.fract ((h : ℚ) / t + (j : ℚ) / (p - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_add
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h) ht)
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :=
  PadicInt.moritaGamma_fract_mul_div_sub_one ht0 ht hj

/-- **Equation `(4.11)`**: negative fractional-part shift of Morita's multiplication formula. -/
theorem moritaGamma_fract_neg_mul {p t j : ℕ} [hp : Fact p.Prime] (ht0 : 0 < t) (ht : ¬ p ∣ t)
    (hj : j ≤ p - 2) :
    (((PadicInt.teichmullerUnits p
        (ZMod.unitOfCoprime t (hp.out.coprime_iff_not_dvd.mpr ht).symm)) ^
          (-(t * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) *
        PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat (Int.fract (-(t * j : ℚ) / (p - 1)))
          (PadicInt.GrossKoblitz.not_dvd_den_fract
            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
              (PadicInt.GrossKoblitz.not_dvd_den_neg
                (PadicInt.GrossKoblitz.not_dvd_den_mul
                  (PadicInt.GrossKoblitz.not_dvd_den_natCast t)
                  (PadicInt.GrossKoblitz.not_dvd_den_natCast j)))))) *
        (∏ h ∈ Finset.Ico 1 t, PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat ((h : ℚ) / t)
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h) ht))) =
      ∏ h ∈ Finset.Icc 1 t, PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
        (Int.fract ((h : ℚ) / t - (j : ℚ) / (p - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_sub
          (PadicInt.GrossKoblitz.not_dvd_den_div_natCast
            (PadicInt.GrossKoblitz.not_dvd_den_natCast h) ht)
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :=
  PadicInt.moritaGamma_fract_neg_mul_div_sub_one ht0 ht hj

/-- Fractional-part `p`-adic Gamma reflection identity on `{1, ..., p - 2}` (eq. `(5.19)`). -/
theorem moritaGamma_fract_refl {p j : ℕ} [Fact p.Prime] (hj1 : 1 ≤ j) (hj2 : j ≤ p - 2) :
    PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
        (Int.fract (1 - (j : ℚ) / ((p : ℚ) - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_sub
          (PadicInt.GrossKoblitz.not_dvd_den_natCast 1)
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) *
      PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat (Int.fract ((j : ℚ) / ((p : ℚ) - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast j)))) =
      -(PadicInt.teichmullerMulChar p (-1) ^ j) :=
  PadicInt.moritaGamma_fract_mul_one_sub hj1 hj2

/-- **Lemma 4.7, part 1**:
`⌊m j / (p - 1)⌋ = ∑_{h=0}^{m-1} ⌊h / m + j / (p - 1)⌋`. -/
theorem floor_mul_div_sub_one {m p : ℕ} (hm : 0 < m) (j : ℕ) :
    ⌊(m * j : ℚ) / ((p : ℚ) - 1)⌋ =
      ∑ h ∈ Finset.range m, ⌊(h : ℚ) / (m : ℚ) + (j : ℚ) / ((p : ℚ) - 1)⌋ := by
  have h := Rat.sum_floor_add_div ((j : ℚ) / ((p : ℚ) - 1)) hm
  rw [show (m : ℚ) * ((j : ℚ) / ((p : ℚ) - 1)) = (m * j : ℚ) / ((p : ℚ) - 1) by ring] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm]

/-- **Lemma 4.7, part 2**:
`⌊1 / 2 - m j / (p - 1)⌋ = ∑_{h=0}^{m-1} ⌊(1 + 2h) / (2m) - j / (p - 1)⌋`. -/
theorem floor_half_sub_mul_div_sub_one {m p : ℕ} (hm : 0 < m) (j : ℕ) :
    ⌊(1 / 2 : ℚ) - (m * j : ℚ) / ((p : ℚ) - 1)⌋ =
      ∑ h ∈ Finset.range m,
        ⌊(1 + 2 * (h : ℚ)) / (2 * (m : ℚ)) - (j : ℚ) / ((p : ℚ) - 1)⌋ := by
  have h := Rat.sum_floor_add_div ((1 / (2 * (m : ℚ))) - (j : ℚ) / ((p : ℚ) - 1)) hm
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show (m : ℚ) * (1 / (2 * (m : ℚ)) - (j : ℚ) / ((p : ℚ) - 1)) =
      (1 / 2 : ℚ) - (m * j : ℚ) / ((p : ℚ) - 1) by field_simp [hm_ne]] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  field_simp [hm_ne]; ring

/-- **Lemma 4.7, part 3**:
for an odd prime `p` and `1 ≤ j ≤ p - 2`,
`⌊-2j / (p - 1)⌋ = -1 + ⌊1 / 2 - j / (p - 1)⌋`. -/
theorem floor_neg_two_mul_div_sub_one {p j : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ p - 2) :
    ⌊(-2 * (j : ℚ)) / ((p : ℚ) - 1)⌋ = -1 + ⌊(1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1)⌋ := by
  have hpodd : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨s, hs⟩ := show Even (p - 1) from Nat.Odd.sub_odd hpodd odd_one
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hs_q : (p : ℚ) - 1 = 2 * (s : ℚ) := by
    have h1 : ((p - 1 : ℕ) : ℚ) = ((2 * s : ℕ) : ℚ) := by exact_mod_cast (by omega : p - 1 = 2 * s)
    rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1
  have hs_pos : 0 < s := by have := hp.out.two_le; omega
  have hj_le_2s : (j : ℚ) ≤ 2 * (s : ℚ) - 1 := by
    have hnat : j + 1 ≤ 2 * s := by omega
    have hq : ((j + 1 : ℕ) : ℚ) ≤ ((2 * s : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq; linarith
  by_cases hjs : j ≤ s
  · have h2j : 2 * (j : ℚ) ≤ (p : ℚ) - 1 := by
      have : (j : ℚ) ≤ s := by exact_mod_cast hjs
      linarith [hs_q]
    have hL1 : ((-1 : ℤ) : ℚ) ≤ (-2 * (j : ℚ)) / ((p : ℚ) - 1) := by
      push_cast; rw [le_div_iff₀ hp1_pos]; linarith
    have hL2 : (-2 * (j : ℚ)) / ((p : ℚ) - 1) < ((-1 : ℤ) : ℚ) + 1 := by
      push_cast
      have hneg : (-2 * (j : ℚ)) / ((p : ℚ) - 1) < 0 := by
        rw [div_neg_iff]; right
        have : (0 : ℚ) < j := by exact_mod_cast hj1
        exact ⟨by linarith, hp1_pos⟩
      linarith
    have hR1 : ((0 : ℤ) : ℚ) ≤ (1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1) := by
      push_cast
      have : (j : ℚ) / ((p : ℚ) - 1) ≤ 1 / 2 := by rw [div_le_iff₀ hp1_pos]; linarith
      linarith
    have hR2 : (1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1) < ((0 : ℤ) : ℚ) + 1 := by
      push_cast
      have : (0 : ℚ) < (j : ℚ) / ((p : ℚ) - 1) := div_pos (by exact_mod_cast hj1) hp1_pos
      linarith
    rw [Int.floor_eq_iff.mpr ⟨hL1, hL2⟩, Int.floor_eq_iff.mpr ⟨hR1, hR2⟩]
    norm_num
  · have hjs' : s + 1 ≤ j := by omega
    have hL1 : ((-2 : ℤ) : ℚ) ≤ (-2 * (j : ℚ)) / ((p : ℚ) - 1) := by
      push_cast; rw [le_div_iff₀ hp1_pos]; linarith [hs_q]
    have hL2 : (-2 * (j : ℚ)) / ((p : ℚ) - 1) < ((-2 : ℤ) : ℚ) + 1 := by
      push_cast; rw [div_lt_iff₀ hp1_pos]
      have : (s : ℚ) + 1 ≤ j := by exact_mod_cast hjs'
      linarith [hs_q]
    have hR1 : ((-1 : ℤ) : ℚ) ≤ (1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1) := by
      push_cast
      have : (j : ℚ) / ((p : ℚ) - 1) ≤ 1 := by rw [div_le_iff₀ hp1_pos]; linarith [hs_q]
      linarith
    have hR2 : (1 / 2 : ℚ) - (j : ℚ) / ((p : ℚ) - 1) < ((-1 : ℤ) : ℚ) + 1 := by
      push_cast
      have : (1 / 2 : ℚ) < (j : ℚ) / ((p : ℚ) - 1) := by
        rw [lt_div_iff₀ hp1_pos]
        have : (s : ℚ) + 1 ≤ j := by exact_mod_cast hjs'
        linarith [hs_q]
      linarith
    rw [Int.floor_eq_iff.mpr ⟨hL1, hL2⟩, Int.floor_eq_iff.mpr ⟨hR1, hR2⟩]
    norm_num

end PadicPreliminaries

end

end Papers.arxiv_2012_11173
