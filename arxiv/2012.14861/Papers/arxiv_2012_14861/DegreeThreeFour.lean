module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.MainTheorems
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Explicit Maximum-Kernel Characterizations for $\sigma$-Degrees $3$ and $4$

This file formalizes Section 6 of Santonastaso and Zullo (*Linearized trinomials with maximum
kernel*, `arXiv:2012.14861`), all under standard Lean axioms:

* **Proposition 6.1** (`prop_d3_le_five`, `prop_d3_three_or_six`, `prop_d3_three_or_six_subNorm`,
  `prop_d3_three`, `prop_d3_seven`, `prop_d3_eight`): complete explicit classification of
  maximum-kernel $\sigma$-linearized trinomials $ax + bx^\sigma - x^{\sigma^3}$ for $n \le 8$,
  together with the counterexample `prop_d3_three_literal_norm6_counterexample` to the literal
  $N_{q^6/q^3}(a) = 1$ condition at $n = 3$.
* **Proposition 6.2** (`prop_d4_le_eleven`, `prop_d4_four_eight_twelve`,
  `prop_d4_four_eight_twelve_subNorm`, `prop_d4_thirteen`, `prop_d4_fourteen`, `prop_d4_fifteen`):
  complete explicit classification of maximum-kernel $\sigma$-linearized trinomials
  $ax + bx^\sigma - x^{\sigma^4}$ for $n \le 15$, together with the counterexample
  `prop_d4_fourteen_literal_counterexample` to the literal second relation
  $a^{1+\sigma} b^{\sigma^6 + \sigma^3} = -b$ at $n = 14$.
-/

public section

namespace Papers.arxiv_2012_14861

section FieldHelpers

/-- A finite field has even cardinality if and only if its characteristic is `2`. -/
lemma even_card_iff_ringChar_eq_two {F : Type*} [Field F] [Fintype F] :
    Even (Fintype.card F) ↔ ringChar F = 2 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  rw [even_iff_two_dvd, hn]
  constructor
  · intro hdvd
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)).symm
  · intro h2
    rw [h2]
    exact dvd_pow_self 2 n.pos.ne'

/-- A finite field has cardinality divisible by `3` if and only if its characteristic is `3`. -/
lemma card_mod_three_eq_zero_iff_ringChar_eq_three {F : Type*} [Field F] [Fintype F] :
    Fintype.card F % 3 = 0 ↔ ringChar F = 3 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  rw [← Nat.dvd_iff_mod_eq_zero, hn]
  constructor
  · intro hdvd
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd)).symm
  · intro h3
    rw [h3]
    exact dvd_pow_self 3 n.pos.ne'

private lemma exists_pow_ringChar_eq_prime_iff {F : Type*} [Field F] [Finite F] {r : ℕ}
    (hr : r.Prime) :
    (∃ e : ℕ, r = (ringChar F) ^ e) ↔ ringChar F = r := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | zero =>
      simp only [pow_zero] at he
      exact absurd he hr.ne_one
    | succ e =>
      have hdvd : ringChar F ∣ r := ⟨(ringChar F) ^ e, by rw [he, pow_succ']⟩
      exact (Nat.prime_dvd_prime_iff_eq hp hr).mp hdvd
  · intro h
    exact ⟨1, by rw [h, pow_one]⟩

private lemma card_mod_three_eq_two_iff_no_root_sq_add_add_one {F : Type*} [Field F] [Fintype F] :
    Fintype.card F % 3 = 2 ↔ ∀ x : F, x ^ 2 + x + 1 ≠ 0 := by
  classical
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  constructor
  · intro hmod x hx
    by_cases hx1 : x = 1
    · subst hx1
      have h3 : (3 : F) = 0 := by
        calc (3 : F) = 1 ^ 2 + 1 + 1 := by norm_num
          _ = 0 := hx
      have hchar3 : ringChar F = 3 := by
        have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by simpa using h3)
        exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Nat.prime_three).mp
          hdvd
      have h0 := card_mod_three_eq_zero_iff_ringChar_eq_three.mpr hchar3
      omega
    · have hx0 : x ≠ 0 := by
        intro h0
        rw [h0] at hx
        norm_num at hx
      let u : Fˣ := Units.mk0 x hx0
      have hu3 : u ^ 3 = 1 := by
        ext
        change x ^ 3 = 1
        have hdiff : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
        rw [hx, mul_zero] at hdiff
        exact sub_eq_zero.mp hdiff
      have hu_ne : u ≠ 1 := fun h => hx1 (congrArg Units.val h)
      have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
      have hord_ne1 : orderOf u ≠ 1 := by
        intro h1
        exact hu_ne (orderOf_eq_one_iff.mp h1)
      have hord : orderOf u = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ hord_dvd).resolve_left
        hord_ne1
      have hdvd : 3 ∣ Fintype.card Fˣ := hord ▸ orderOf_dvd_card
      rw [Fintype.card_units] at hdvd
      omega
  · intro hno
    have hne0 : Fintype.card F % 3 ≠ 0 := by
      intro h0
      have hchar3 : ringChar F = 3 := card_mod_three_eq_zero_iff_ringChar_eq_three.mp h0
      have h3 : (3 : F) = 0 := by
        have := (ringChar.spec F 3).mpr (by rw [hchar3])
        simpa using this
      apply hno 1
      calc (1 : F) ^ 2 + 1 + 1 = 3 := by norm_num
        _ = 0 := h3
    have hne1 : Fintype.card F % 3 ≠ 1 := by
      intro h1
      have hdvd : 3 ∣ Fintype.card Fˣ := by
        rw [Fintype.card_units]
        omega
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
      have hu3 : (u : F) ^ 3 = 1 := by
        have h := pow_orderOf_eq_one u
        rw [hu] at h
        exact congrArg Units.val h
      have hu_ne : (u : F) ≠ 1 := by
        intro h
        have hu1 : u = 1 := Units.ext h
        rw [hu1, orderOf_one] at hu
        omega
      have hfac : ((u : F) - 1) * ((u : F) ^ 2 + (u : F) + 1) = 0 := by
        linear_combination hu3
      exact hno (u : F) ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu_ne))
    omega

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sigma_pow_mod [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {n : ℕ} (hn : Module.finrank F E = n) (m : ℕ) (x : E) :
    (σ ^ m) x = (σ ^ (m % n)) x := by
  rw [← hn, hσ.pow_eq_pow_mod m]

private lemma sigma_pow_apply_pow [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {n : ℕ} (hn : Module.finrank F E = n) (m k : ℕ) (x : E) :
    (σ ^ m) ((σ ^ k) x) = (σ ^ ((m + k) % n)) x := by
  rw [← AlgEquiv.mul_apply, ← pow_add, sigma_pow_mod hσ hn]

private lemma sigma_apply_pow [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {n : ℕ} (hn : Module.finrank F E = n) (k : ℕ) (x : E) :
    σ ((σ ^ k) x) = (σ ^ ((1 + k) % n)) x := by
  simpa only [pow_one] using sigma_pow_apply_pow hσ hn 1 k x

private lemma norm_eq_of_finrank_ker_sigmaTrinomial_eq [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d) {a b : E}
    (hker : Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d) :
    Algebra.norm F a = (-1 : F) ^ (Module.finrank F E * (d + 1)) := by
  let c : Fin (d + 1) → E :=
    fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = d then -1 else 0
  have htri : sigmaTrinomial σ d a b = sigmaPolyEval σ d c :=
    sigmaTrinomial_eq_sigmaPolyEval σ (by omega) a b
  have hc_ne : c ≠ 0 := by
    intro h0
    have hd_val := congrFun h0 ⟨d, Nat.lt_succ_self d⟩
    simp only [c, show d ≠ 0 by omega, show d ≠ 1 by omega, ↓reduceIte, Pi.zero_apply] at hd_val
    exact neg_ne_zero.mpr one_ne_zero hd_val
  have hnorm := norm_eq_of_finrank_ker_sigmaPolyEval_eq hσ hc_ne (htri ▸ hker)
  have hc0 : c 0 = a := by simp [c]
  have hcd : c ⟨d, Nat.lt_succ_self d⟩ = -1 := by
    simp only [c, show d ≠ 0 by omega, show d ≠ 1 by omega, ↓reduceIte]
  rw [hc0, hcd, show (-1 : E) = algebraMap F E (-1) by simp, Algebra.norm_algebraMap] at hnorm
  rw [hnorm, ← pow_add, show Module.finrank F E * d + Module.finrank F E =
    Module.finrank F E * (d + 1) by ring]

private lemma ringChar_eq_of_cast_eq_zero [Finite F] {r : ℕ} (hr : r.Prime)
    (h : (r : E) = 0) : ringChar F = r := by
  have hF : (r : F) = 0 := (algebraMap F E).injective (by simpa using h)
  have hdvd : ringChar F ∣ r := (ringChar.spec F r).mp (by simpa using hF)
  exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) hr).mp hdvd

private lemma geoSigmaProd_two (σ : E ≃ₐ[F] E) (x : E) :
    geoSigmaProd σ x 2 = x * σ x := by
  rw [geoSigmaProd_succ, geoSigmaProd_one, pow_one]

private lemma geoSigmaProd_three (σ : E ≃ₐ[F] E) (x : E) :
    geoSigmaProd σ x 3 = x * σ x * (σ ^ 2) x := by
  rw [geoSigmaProd_succ, geoSigmaProd_two]

end FieldHelpers

section DegreeThree

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For a $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^3}$ over a finite extension
$E / F$ of degree $n \le 5$ with $n \ne 3$, the $F$-kernel dimension is strictly less than $3$. -/
theorem prop_d3_le_five [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E ≤ 5) (hne : Module.finrank F E ≠ 3) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 a b)) < 3 := by
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  refine mainMcG_part_a hσ (le_refl 3) (by omega) ?_ a b
  rintro ⟨k, hk⟩
  omega

/-- For $n \in \{3, 6\}$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^3}$ has
$F$-kernel dimension $3$ if and only if $b = 0$ and the norm of $a$ over the cubic fixed subfield
equals $1$. -/
theorem prop_d3_three_or_six [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 3 ∨ Module.finrank F E = 6) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 a b)) = 3 ↔
      b = 0 ∧ Algebra.norm (fixedSubfield σ 3) a = 1 := by
  have hle : Module.finrank F E ≤ 3 * (3 - 1) := by omega
  have hdvd : 3 ∣ Module.finrank F E := by
    rcases hn with h | h <;> omega
  exact mainMcG_part_b_norm hσ (le_refl 3) hle hdvd a b

/-- Relative-norm product form of `prop_d3_three_or_six` in terms of `subNorm σ 3 (n / 3) a`. -/
theorem prop_d3_three_or_six_subNorm [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 3 ∨ Module.finrank F E = 6) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 a b)) = 3 ↔
      b = 0 ∧ subNorm σ 3 (Module.finrank F E / 3) a = 1 := by
  have hle : Module.finrank F E ≤ 3 * (3 - 1) := by omega
  have hdvd : 3 ∣ Module.finrank F E := by
    rcases hn with h | h <;> omega
  exact mainMcG_part_b hσ (le_refl 3) hle hdvd a b

/-- When $[E : F] = 3$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^3}$ has
$F$-kernel dimension $3$ if and only if $b = 0$ and $a = 1$. -/
theorem prop_d3_three [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 3) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 a b)) = 3 ↔ b = 0 ∧ a = 1 := by
  rw [prop_d3_three_or_six_subNorm hσ (Or.inl hn) a b, hn]
  simp

/-- Counterexample at $n = 3$, $F = \mathbb{F}_3$, $E = \mathbb{F}_{27}$ showing that the literal
condition $N_{q^6/q^3}(a) = a^{q^3 + 1} = 1$ with $b = 0$ does not imply kernel dimension $3$:
for $a = -1$ and $b = 0$ we have $a^{3^3 + 1} = 1$, yet the kernel is trivial. -/
theorem prop_d3_three_literal_norm6_counterexample :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    let σ := frobeniusAlgEquiv (ZMod 3) (GaloisField 3 3)
    IsGalGenerator (ZMod 3) (GaloisField 3 3) σ ∧
    Module.finrank (ZMod 3) (GaloisField 3 3) = 3 ∧
    (-1 : GaloisField 3 3) ^ (3 ^ 3 + 1) = 1 ∧
    Module.finrank (ZMod 3) (LinearMap.ker (sigmaTrinomial σ 3 (-1) 0)) = 0 := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  let σ := frobeniusAlgEquiv (ZMod 3) (GaloisField 3 3)
  have hgen : IsGalGenerator (ZMod 3) (GaloisField 3 3) σ :=
    isGalGenerator_frobeniusAlgEquiv
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
    GaloisField.finrank 3 (by decide)
  refine ⟨hgen, hfin, by norm_num, ?_⟩
  have hker : LinearMap.ker (sigmaTrinomial σ 3 (-1) 0) = ⊥ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_bot, sigmaTrinomial_apply]
    have hpow3 : (σ ^ 3) x = x := by
      have h1 := hgen.pow_finrank_eq_one
      rw [hfin] at h1
      rw [h1, AlgEquiv.one_apply]
    rw [hpow3, zero_mul, add_zero, neg_one_mul]
    have hchar3 : (3 : GaloisField 3 3) = 0 := by
      have h0 : (3 : ZMod 3) = 0 := by decide
      have h := congrArg (algebraMap (ZMod 3) (GaloisField 3 3)) h0
      rwa [map_ofNat, map_zero] at h
    have heq : -x - x = x := by linear_combination -x * hchar3
    rw [heq]
  rw [hker, finrank_bot]

/-- When $[E : F] = 7$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^3}$ has
$F$-kernel dimension $3$ if and only if $N_{E/F}(a) = 1$, $b = -\sigma(\mathrm{subNorm}_\sigma(3,
3, a))$, and $|F|$ is even. -/
theorem prop_d3_seven [Fintype F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 7) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 a b)) = 3 ↔
      Algebra.norm F a = 1 ∧ b = -σ (subNorm σ 3 3 a) ∧ Even (Fintype.card F) := by
  rw [mainMcG_part_c hσ (le_refl 3) hn a b]
  simp only [show 3 - 1 = 2 from rfl, show (-1 : F) ^ 2 = 1 by norm_num,
    exists_pow_ringChar_eq_prime_iff Nat.prime_two, even_card_iff_ringChar_eq_two]

private lemma trinomialC_d3_n8 (σ : E ≃ₐ[F] E) (a b : E) :
    trinomialC σ 3 a b 6 2 0 = (σ ^ 5) a * (σ ^ 2) a ∧
    trinomialC σ 3 a b 6 2 1 = (σ ^ 5) b * (σ ^ 3) a + (σ ^ 5) a * (σ ^ 2) b ∧
    trinomialC σ 3 a b 6 2 2 = (σ ^ 5) b * (σ ^ 3) b := by
  refine ⟨?_, ?_, ?_⟩
  · simp [trinomialC_succ_zero, trinomialC_zero]
  · simp [trinomialC_succ_succ, trinomialC_succ_zero, trinomialC_zero]
  · simp [trinomialC_succ_succ, trinomialC_zero]

private lemma norm_prod_eight [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 8) (x : E) :
    algebraMap F E (Algebra.norm F x) =
      x * σ x * (σ ^ 2) x * (σ ^ 3) x * (σ ^ 4) x * (σ ^ 5) x * (σ ^ 6) x * (σ ^ 7) x := by
  rw [hσ.norm_eq_prod_range, hn]
  simp [Finset.prod_range_succ]

/-- When $[E : F] = 8$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^3}$ has
$F$-kernel dimension $3$ if and only if $N_{E/F}(a) = 1$, $|F| \equiv 0, 2 \pmod{3}$, and
$b = -\alpha / (a^{\sigma^6} a^{\sigma^3})$ for some root $\alpha \in E$ of $x^2 + x + 1$. -/
theorem prop_d3_eight [Fintype F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 8) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 a b)) = 3 ↔
      Algebra.norm F a = 1 ∧
      (Fintype.card F % 3 = 0 ∨ Fintype.card F % 3 = 2) ∧
      ∃ α : E, α ^ 2 + α + 1 = 0 ∧ b = -α / ((σ ^ 6) a * (σ ^ 3) a) := by
  have hchar := finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ (d := 3) (g := 2) (by decide)
    (by decide) (by decide) hn a b
  have ⟨hC0, hC1, hC2⟩ := trinomialC_d3_n8 σ a b
  constructor
  · intro hker
    have hNa : Algebra.norm F a = 1 := by
      have h := norm_eq_of_finrank_ker_sigmaTrinomial_eq hσ (le_refl 3) hker
      rw [hn, show 8 * (3 + 1) = 2 * 16 from rfl, pow_mul, neg_one_sq, one_pow] at h
      exact h
    have hNaE : a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a =
        1 := by
      rw [← norm_prod_eight hσ hn a, hNa, map_one]
    obtain ⟨ha, hC⟩ := hchar.mp hker
    have h0 := hC ⟨0, by decide⟩
    have h1 := hC ⟨1, by decide⟩
    have h2 := hC ⟨2, by decide⟩
    simp only [show 3 * (3 - 2) + 2 + 1 = 6 from rfl, Nat.cast_ofNat, show 3 - 1 = 2 from rfl,
      ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
      show 3 - 2 ≤ 1 by decide, show 3 - 2 ≤ 2 by decide, show 1 - (3 - 2) = 0 from rfl,
      show 2 - (3 - 2) = 1 from rfl, Nat.reduceAdd, geoSigmaProd_two, geoSigmaProd_one,
      geoSigmaProd_zero, pow_one, pow_zero, one_mul, show (-1 : E) ^ 2 = 1 by ring,
      neg_one_mul] at h0 h1 h2
    rw [hC0] at h0
    rw [hC1] at h1
    rw [hC2] at h2
    have hσa : ∀ k : ℕ, (σ ^ k) a ≠ 0 := fun k => (map_ne_zero (σ ^ k)).mpr ha
    have ha01 : a * σ a ≠ 0 := mul_ne_zero ha ((map_ne_zero σ).mpr ha)
    have heq0 : a * σ a * (σ ^ 2) a * (σ ^ 5) a = b * σ b := by
      have hm := congrArg (fun x => (a * σ a) * x) h0
      conv_rhs at hm => rw [← mul_assoc, mul_inv_cancel₀ ha01, one_mul]
      linear_combination hm
    have heq1 : a * (σ ^ 5) b * (σ ^ 3) a + a * (σ ^ 5) a * (σ ^ 2) b = 1 := by
      have hm := congrArg (fun x => a * x) h1
      rw [mul_inv_cancel₀ ha] at hm
      linear_combination hm
    have heq2 : a * σ a * (σ ^ 5) b * (σ ^ 3) b = -b := by
      have hm := congrArg (fun x => (a * σ a) * x) h2
      have hr : a * σ a * (-b * (a * σ a)⁻¹) = -b := by
        rw [neg_mul, mul_neg, mul_comm b, ← mul_assoc, mul_inv_cancel₀ ha01, one_mul]
      rw [hr] at hm
      linear_combination hm
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_mul] at heq0
      exact mul_ne_zero (mul_ne_zero ha01 (hσa 2)) (hσa 5) heq0
    have hrel0 : σ b * (σ ^ 3) b * (σ ^ 5) b = -((σ ^ 2) a * (σ ^ 5) a) := by
      have hmul : b * (σ b * (σ ^ 3) b * (σ ^ 5) b) = b * (-((σ ^ 2) a * (σ ^ 5) a)) := by
        have hstep : (a * σ a * (σ ^ 5) b * (σ ^ 3) b) * ((σ ^ 2) a * (σ ^ 5) a) =
            (a * σ a * (σ ^ 2) a * (σ ^ 5) a) * ((σ ^ 5) b * (σ ^ 3) b) := by ring
        rw [heq2, heq0] at hstep
        linear_combination -hstep
      exact mul_left_cancel₀ hb hmul
    have hshift : ∀ m : ℕ,
        (σ ^ ((m + 1) % 8)) b * (σ ^ ((m + 3) % 8)) b * (σ ^ ((m + 5) % 8)) b =
          -((σ ^ ((m + 2) % 8)) a * (σ ^ ((m + 5) % 8)) a) := fun m => by
      have hm := congrArg (σ ^ m) hrel0
      simp only [map_mul, map_neg, sigma_pow_apply_pow hσ hn,
        show (σ ^ m) (σ b) = (σ ^ ((m + 1) % 8)) b by
          simpa only [pow_one] using sigma_pow_apply_pow hσ hn m 1 b] at hm
      exact hm
    have hrel1 := hshift 1
    have hrel2 := hshift 2
    have hrel3 := hshift 3
    have hrel6 := hshift 6
    simp only [Nat.reduceAdd, Nat.reduceMod, pow_zero, AlgEquiv.one_apply,
      pow_one] at hrel1 hrel2 hrel3 hrel6
    set α : E := b * (σ ^ 2) b * (σ ^ 4) b * (σ ^ 6) b
    have hσα : σ α = σ b * (σ ^ 3) b * (σ ^ 5) b * (σ ^ 7) b := by
      simp only [α, map_mul, sigma_apply_pow hσ hn]
    have hα_mul : α * σ α = 1 := by
      calc α * σ α
          = (b * σ b) * ((σ ^ 2) b * (σ ^ 4) b * (σ ^ 6) b) *
              ((σ ^ 3) b * (σ ^ 5) b * (σ ^ 7) b) := by rw [hσα]; dsimp only [α]; ring
        _ = (a * σ a * (σ ^ 2) a * (σ ^ 5) a) * (-((σ ^ 3) a * (σ ^ 6) a)) *
              (-((σ ^ 4) a * (σ ^ 7) a)) := by rw [← heq0, hrel1, hrel2]
        _ = a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a := by
            ring
        _ = 1 := hNaE
    have hα_add : α + σ α = -1 := by
      have ht1 : a * (σ ^ 5) b * (σ ^ 3) a = -σ α := by
        rw [hσα]
        linear_combination (σ ^ 5) b * hrel6
      have ht2 : a * (σ ^ 5) a * (σ ^ 2) b = -α := by
        dsimp only [α]
        linear_combination (σ ^ 2) b * hrel3
      linear_combination -(heq1) + ht1 + ht2
    have hα_quad : α ^ 2 + α + 1 = 0 := by
      linear_combination α * hα_add - hα_mul
    have hb_eq : b = -α / ((σ ^ 6) a * (σ ^ 3) a) := by
      have hden : (σ ^ 6) a * (σ ^ 3) a ≠ 0 := mul_ne_zero (hσa 6) (hσa 3)
      rw [eq_div_iff hden]
      dsimp only [α]
      linear_combination b * hrel1
    refine ⟨hNa, ?_, α, hα_quad, hb_eq⟩
    by_cases hfix : σ α = α
    · left
      rw [card_mod_three_eq_zero_iff_ringChar_eq_three]
      have h3 : (3 : E) = 0 := by
        rw [hfix] at hα_add hα_mul
        linear_combination (2 * α - 1) * hα_add - 4 * hα_mul
      exact ringChar_eq_of_cast_eq_zero Nat.prime_three h3
    · right
      rw [card_mod_three_eq_two_iff_no_root_sq_add_add_one]
      intro x hx
      let x' : E := algebraMap F E x
      have hx' : x' ^ 2 + x' + 1 = 0 := by
        have h := congrArg (algebraMap F E) hx
        simpa [x'] using h
      have hfac : (x' - α) * (x' - σ α) = 0 := by
        linear_combination hx' - x' * hα_add + hα_mul
      rcases mul_eq_zero.mp hfac with h1' | h2'
      · have hxa : α = x' := (sub_eq_zero.mp h1').symm
        exact hfix (by rw [hxa, σ.commutes x])
      · have hxa : σ α = x' := (sub_eq_zero.mp h2').symm
        have h2a : (σ ^ 2) α = α := by
          rw [pow_two, AlgEquiv.mul_apply, hσα]
          simp only [map_mul, sigma_apply_pow hσ hn, Nat.reduceAdd, Nat.reduceMod, pow_zero,
            AlgEquiv.one_apply]
          have hσ1 : σ (σ b) = (σ ^ 2) b := by
            simpa only [pow_one] using sigma_apply_pow hσ hn 1 b
          rw [hσ1]; dsimp only [α]; ring
        have hfix' : σ (σ α) = σ α := by rw [hxa, σ.commutes x]
        rw [← AlgEquiv.mul_apply, ← pow_two, h2a] at hfix'
        exact hfix hfix'.symm
  · rintro ⟨hNa, hq, α, hα_quad, hb⟩
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, Algebra.norm_zero] at hNa
      exact zero_ne_one hNa
    have hNaE : a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a =
        1 := by
      rw [← norm_prod_eight hσ hn a, hNa, map_one]
    have hα_rel : (σ ^ 2) α = α ∧ α + σ α = -1 ∧ α * σ α = 1 := by
      rcases hq with hq0 | hq2
      · have hchar3 : ringChar F = 3 := card_mod_three_eq_zero_iff_ringChar_eq_three.mp hq0
        have h3F : (3 : F) = 0 := by
          have := (ringChar.spec F 3).mpr (by rw [hchar3])
          simpa using this
        have h3E : (3 : E) = 0 := by
          have h := congrArg (algebraMap F E) h3F
          rwa [map_ofNat, map_zero] at h
        have hsq : (α - 1) ^ 2 = 0 := by linear_combination hα_quad - α * h3E
        have hα1 : α = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [hα1, map_one, map_one]
        refine ⟨rfl, ?_, by ring⟩
        linear_combination h3E
      · have hno := card_mod_three_eq_two_iff_no_root_sq_add_add_one.mp hq2
        have hσα_ne : σ α ≠ α := by
          intro hfix
          obtain ⟨x, hx⟩ := hσ.fixed_iff.mp hfix
          apply hno x
          apply (algebraMap F E).injective
          simpa [hx] using hα_quad
        have hσα_quad : (σ α) ^ 2 + σ α + 1 = 0 := by
          have h := congrArg σ hα_quad
          simpa using h
        have hα3 : α ^ 3 = 1 := by
          have h : α ^ 3 - 1 = (α - 1) * (α ^ 2 + α + 1) := by ring
          rw [hα_quad, mul_zero] at h
          exact sub_eq_zero.mp h
        have hfac : (σ α - α) * (σ α - α ^ 2) = 0 := by
          linear_combination hσα_quad - σ α * hα_quad + hα3
        have hσα_eq : σ α = α ^ 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hσα_ne))
        refine ⟨?_, ?_, ?_⟩
        · rw [pow_two, AlgEquiv.mul_apply, hσα_eq, map_pow, hσα_eq]
          linear_combination α * hα3
        · rw [hσα_eq]; linear_combination hα_quad
        · rw [hσα_eq]; linear_combination hα3
    obtain ⟨hα2, hα_add, hα_mul⟩ := hα_rel
    have hσα_sq : (σ α) ^ 2 = α := by
      linear_combination (σ α - 1) * hα_add - hα_mul
    have hσa : ∀ k : ℕ, (σ ^ k) a ≠ 0 := fun k => (map_ne_zero (σ ^ k)).mpr ha
    have hb_shift : ∀ m : ℕ,
        (σ ^ m) b = -((σ ^ (m % 2)) α) /
          ((σ ^ ((m + 6) % 8)) a * (σ ^ ((m + 3) % 8)) a) := fun m => by
      have hm := congrArg (σ ^ m) hb
      simp only [map_div₀, map_neg, map_mul, sigma_pow_apply_pow hσ hn] at hm
      rw [hm]
      congr 2
      have hα_mod : ∀ k : ℕ, (σ ^ k) α = (σ ^ (k % 2)) α := by
        intro k
        have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, AlgEquiv.mul_apply]
        have hfix2 : ∀ r : ℕ, ((σ ^ 2) ^ r) α = α := by
          intro r
          induction r with
          | zero => simp
          | succ r ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hα2]
        rw [show ((σ ^ 2) ^ (k / 2)) ((σ ^ (k % 2)) α) = (σ ^ (k % 2)) (((σ ^ 2) ^ (k / 2)) α) by
          rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_mul, ← pow_add, ← pow_add,
            add_comm]]
        rw [hfix2]
      exact hα_mod m
    rw [hchar]
    refine ⟨ha, fun t => ?_⟩
    fin_cases t
    · simp only [↓reduceIte, show 3 * (3 - 2) + 2 + 1 = 6 from rfl, Nat.cast_ofNat,
        show 3 - 1 = 2 from rfl, geoSigmaProd_two, show (-1 : E) ^ 2 = 1 by ring, one_mul]
      rw [hC0]
      have hb1 : σ b = -σ α / ((σ ^ 7) a * (σ ^ 4) a) := by
        simpa using hb_shift 1
      rw [hb1, hb]
      have h1 : σ a ≠ 0 := hσa 1
      have h3 : (σ ^ 3) a ≠ 0 := hσa 3
      have h4 : (σ ^ 4) a ≠ 0 := hσa 4
      have h6 : (σ ^ 6) a ≠ 0 := hσa 6
      have h7 : (σ ^ 7) a ≠ 0 := hσa 7
      field_simp [ha, h1, h3, h4, h6, h7]
      linear_combination hNaE - hα_mul
    · simp only [show ¬ (1 : ℕ) = 0 by decide, show 3 - 2 ≤ 1 by decide, ↓reduceIte,
        show 3 * (3 - 2) + 2 + 1 = 6 from rfl, Nat.cast_ofNat, show 3 - 1 = 2 from rfl,
        show 1 - (3 - 2) = 0 from rfl, Nat.reduceAdd, pow_zero, geoSigmaProd_zero,
        geoSigmaProd_one, one_mul]
      rw [hC1]
      have hb5 : (σ ^ 5) b = -σ α / ((σ ^ 3) a * a) := by
        simpa using hb_shift 5
      have hb2 : (σ ^ 2) b = -α / (a * (σ ^ 5) a) := by
        simpa using hb_shift 2
      rw [hb5, hb2]
      have h3 : (σ ^ 3) a ≠ 0 := hσa 3
      have h5 : (σ ^ 5) a ≠ 0 := hσa 5
      field_simp [ha, h3, h5]
      linear_combination -hα_add
    · simp only [show ¬ (2 : ℕ) = 0 by decide, show 3 - 2 ≤ 2 by decide, ↓reduceIte,
        show 3 * (3 - 2) + 2 + 1 = 6 from rfl, Nat.cast_ofNat, show 3 - 1 = 2 from rfl,
        show 2 - (3 - 2) = 1 from rfl, Nat.reduceAdd, pow_one, geoSigmaProd_two, geoSigmaProd_one,
        neg_one_mul]
      rw [hC2]
      have hb5 : (σ ^ 5) b = -σ α / ((σ ^ 3) a * a) := by
        simpa using hb_shift 5
      have hb3 : (σ ^ 3) b = -σ α / (σ a * (σ ^ 6) a) := by
        simpa using hb_shift 3
      rw [hb5, hb3, hb]
      have h1 : σ a ≠ 0 := (map_ne_zero σ).mpr ha
      have h3 : (σ ^ 3) a ≠ 0 := hσa 3
      have h6 : (σ ^ 6) a ≠ 0 := hσa 6
      field_simp [ha, h1, h3, h6]
      rw [hσα_sq]

end DegreeThree

section DegreeFour

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For a $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^4}$ over a finite extension
$E / F$ of degree $n \le 11$ with $n \notin \{4, 8\}$, the $F$-kernel dimension is strictly less
than $4$. -/
theorem prop_d4_le_eleven [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E ≤ 11) (hne4 : Module.finrank F E ≠ 4)
    (hne8 : Module.finrank F E ≠ 8) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 a b)) < 4 := by
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  refine mainMcG_part_a hσ (by decide) (by omega) ?_ a b
  rintro ⟨k, hk⟩
  omega

/-- For $n \in \{4, 8, 12\}$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^4}$
has $F$-kernel dimension $4$ if and only if $b = 0$ and the norm of $a$ over the quartic fixed
subfield equals $1$. -/
theorem prop_d4_four_eight_twelve [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 4 ∨ Module.finrank F E = 8 ∨ Module.finrank F E = 12) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 a b)) = 4 ↔
      b = 0 ∧ Algebra.norm (fixedSubfield σ 4) a = 1 := by
  have hle : Module.finrank F E ≤ 4 * (4 - 1) := by omega
  have hdvd : 4 ∣ Module.finrank F E := by
    rcases hn with h | h | h <;> omega
  exact mainMcG_part_b_norm hσ (by decide) hle hdvd a b

/-- Relative-norm product form of `prop_d4_four_eight_twelve` in terms of
`subNorm σ 4 (n / 4) a`. -/
theorem prop_d4_four_eight_twelve_subNorm [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 4 ∨ Module.finrank F E = 8 ∨ Module.finrank F E = 12) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 a b)) = 4 ↔
      b = 0 ∧ subNorm σ 4 (Module.finrank F E / 4) a = 1 := by
  have hle : Module.finrank F E ≤ 4 * (4 - 1) := by omega
  have hdvd : 4 ∣ Module.finrank F E := by
    rcases hn with h | h | h <;> omega
  exact mainMcG_part_b hσ (by decide) hle hdvd a b

/-- When $[E : F] = 13$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^4}$ has
$F$-kernel dimension $4$ if and only if $N_{E/F}(a) = -1$, $b = -\sigma(\mathrm{subNorm}_\sigma(4,
4, a))$, and $\mathrm{char}(F) = 3$. -/
theorem prop_d4_thirteen [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 13) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 a b)) = 4 ↔
      Algebra.norm F a = -1 ∧ b = -σ (subNorm σ 4 4 a) ∧ ringChar F = 3 := by
  rw [mainMcG_part_c hσ (by decide) hn a b]
  simp only [show 4 - 1 = 3 from rfl, show (-1 : F) ^ 3 = -1 by ring,
    exists_pow_ringChar_eq_prime_iff Nat.prime_three]

private lemma trinomialC_d4_n14 (σ : E ≃ₐ[F] E) (a b : E) :
    trinomialC σ 4 a b 11 3 0 = (σ ^ 10) a * (σ ^ 6) a * (σ ^ 2) a ∧
    trinomialC σ 4 a b 11 3 1 =
      (σ ^ 10) a * (σ ^ 6) a * (σ ^ 2) b +
        (σ ^ 10) a * (σ ^ 6) b * (σ ^ 3) a +
        (σ ^ 10) b * (σ ^ 7) a * (σ ^ 3) a ∧
    trinomialC σ 4 a b 11 3 2 =
      (σ ^ 10) a * (σ ^ 6) b * (σ ^ 3) b +
        (σ ^ 10) b * (σ ^ 7) a * (σ ^ 3) b +
        (σ ^ 10) b * (σ ^ 7) b * (σ ^ 4) a ∧
    trinomialC σ 4 a b 11 3 3 = (σ ^ 10) b * (σ ^ 7) b * (σ ^ 4) b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [trinomialC_succ_zero, trinomialC_zero]
  · simp [trinomialC_succ_succ, trinomialC_succ_zero, trinomialC_zero]; ring
  · simp [trinomialC_succ_succ, trinomialC_succ_zero, trinomialC_zero]; ring
  · simp [trinomialC_succ_succ, trinomialC_zero]

/-- Explicit characterization of maximum-kernel $\sigma$-linearized trinomials
$ax + bx^\sigma - x^{\sigma^4}$ over an extension of degree $14$, with the corrected second
relation $a a^\sigma (b^{\sigma^{10}} b^{\sigma^7} b^{\sigma^4}) = -b$. -/
theorem prop_d4_fourteen [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 14) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 a b)) = 4 ↔
      a * ((σ ^ 10) a * (σ ^ 6) b * (σ ^ 3) b +
           (σ ^ 10) b * (σ ^ 7) a * (σ ^ 3) b +
           (σ ^ 10) b * (σ ^ 7) b * (σ ^ 4) a) = 1 ∧
      a * σ a * ((σ ^ 10) b * (σ ^ 7) b * (σ ^ 4) b) = -b ∧
      a * σ a * (σ ^ 2) a * (σ ^ 6) a * (σ ^ 10) a = b * σ b ∧
      (σ ^ 10) a * (σ ^ 6) a * (σ ^ 2) b +
        (σ ^ 10) a * (σ ^ 6) b * (σ ^ 3) a +
        (σ ^ 10) b * (σ ^ 7) a * (σ ^ 3) a = 0 := by
  rw [finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ (d := 4) (g := 2) (by decide) (by decide)
    (by decide) hn a b]
  have ⟨hC0, hC1, hC2, hC3⟩ := trinomialC_d4_n14 σ a b
  constructor
  · rintro ⟨ha, hC⟩
    have ha01 : a * σ a ≠ 0 := mul_ne_zero ha ((map_ne_zero σ).mpr ha)
    have h0 := hC ⟨0, by decide⟩
    have h1 := hC ⟨1, by decide⟩
    have h2 := hC ⟨2, by decide⟩
    have h3 := hC ⟨3, by decide⟩
    simp only [show 4 * (4 - 2) + 2 + 1 = 11 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
      ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
      show ¬ (3 : ℕ) = 0 by decide, show ¬ 4 - 2 ≤ 1 by decide, show 4 - 2 ≤ 2 by decide,
      show 4 - 2 ≤ 3 by decide, show 2 - (4 - 2) = 0 from rfl, show 3 - (4 - 2) = 1 from rfl,
      Nat.reduceAdd, geoSigmaProd_two, geoSigmaProd_one, geoSigmaProd_zero, pow_one, pow_zero,
      one_mul, show (-1 : E) ^ 2 = 1 by ring, neg_one_mul] at h0 h1 h2 h3
    rw [hC0] at h0
    rw [hC1] at h1
    rw [hC2] at h2
    rw [hC3] at h3
    refine ⟨?_, ?_, ?_, h1⟩
    · rw [h2, mul_inv_cancel₀ ha]
    · rw [h3]
      calc a * σ a * (-b * (a * σ a)⁻¹) = -(a * σ a * (a * σ a)⁻¹ * b) := by ring
        _ = -b := by rw [mul_inv_cancel₀ ha01, one_mul]
    · have hm := congrArg (fun x => (a * σ a) * x) h0
      conv_rhs at hm => rw [← mul_assoc, mul_inv_cancel₀ ha01, one_mul]
      linear_combination hm
  · rintro ⟨heq2, heq3, heq0, heq1⟩
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one heq2
    have ha01 : a * σ a ≠ 0 := mul_ne_zero ha ((map_ne_zero σ).mpr ha)
    refine ⟨ha, fun t => ?_⟩
    fin_cases t
    · simp only [↓reduceIte, show 4 * (4 - 2) + 2 + 1 = 11 from rfl, Nat.cast_ofNat,
        show 4 - 1 = 3 from rfl, geoSigmaProd_two, show (-1 : E) ^ 2 = 1 by ring, one_mul]
      rw [hC0]
      apply mul_left_cancel₀ ha01
      conv_rhs => rw [← mul_assoc, mul_inv_cancel₀ ha01, one_mul]
      linear_combination heq0
    · simp only [show ¬ (1 : ℕ) = 0 by decide, show ¬ 4 - 2 ≤ 1 by decide, ↓reduceIte,
        show 4 * (4 - 2) + 2 + 1 = 11 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl]
      rw [hC1]
      exact heq1
    · simp only [show ¬ (2 : ℕ) = 0 by decide, show 4 - 2 ≤ 2 by decide, ↓reduceIte,
        show 4 * (4 - 2) + 2 + 1 = 11 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
        show 2 - (4 - 2) = 0 from rfl, Nat.reduceAdd, pow_zero, geoSigmaProd_zero,
        geoSigmaProd_one, one_mul]
      rw [hC2]
      exact eq_inv_of_mul_eq_one_right heq2
    · simp only [show ¬ (3 : ℕ) = 0 by decide, show 4 - 2 ≤ 3 by decide, ↓reduceIte,
        show 4 * (4 - 2) + 2 + 1 = 11 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
        show 3 - (4 - 2) = 1 from rfl, Nat.reduceAdd, pow_one, geoSigmaProd_two, geoSigmaProd_one,
        neg_one_mul]
      rw [hC3]
      apply mul_left_cancel₀ ha01
      calc a * σ a * ((σ ^ 10) b * (σ ^ 7) b * (σ ^ 4) b) = -b := heq3
        _ = -(a * σ a * (a * σ a)⁻¹ * b) := by rw [mul_inv_cancel₀ ha01, one_mul]
        _ = a * σ a * (-b * (a * σ a)⁻¹) := by ring

/-- Counterexample over $\mathbb{F}_{2^{14}} / \mathbb{F}_2$ showing that the literal second
relation $a^{1+\sigma} b^{\sigma^6 + \sigma^3} = -b$ does not hold for all maximum-kernel
trinomials of $\sigma$-degree $4$ in degree $14$: taking $a = b = \omega$ where $\omega \in
\mathbb{F}_{2^{14}}$ has multiplicative order $3$ yields kernel dimension $4$ while
$\omega \sigma(\omega) \sigma^6(\omega) \sigma^3(\omega) = 1 \ne -\omega$. -/
theorem prop_d4_fourteen_literal_counterexample :
    let _ : Fintype (GaloisField 2 14) := Fintype.ofFinite (GaloisField 2 14)
    let σ := frobeniusAlgEquiv (ZMod 2) (GaloisField 2 14)
    ∃ ω : GaloisField 2 14,
      IsGalGenerator (ZMod 2) (GaloisField 2 14) σ ∧
      Module.finrank (ZMod 2) (GaloisField 2 14) = 14 ∧
      Module.finrank (ZMod 2) (LinearMap.ker (sigmaTrinomial σ 4 ω ω)) = 4 ∧
      ω * σ ω * ((σ ^ 6) ω * (σ ^ 3) ω) ≠ -ω := by
  classical
  dsimp only
  let _ : Fintype (GaloisField 2 14) := Fintype.ofFinite (GaloisField 2 14)
  set σ := frobeniusAlgEquiv (ZMod 2) (GaloisField 2 14)
  have hgen : IsGalGenerator (ZMod 2) (GaloisField 2 14) σ := isGalGenerator_frobeniusAlgEquiv
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 14) = 14 := GaloisField.finrank 2 (by decide)
  have hcardE : Fintype.card (GaloisField 2 14) = 2 ^ 14 := by
    have h := GaloisField.card 2 14 (by decide)
    rwa [Nat.card_eq_fintype_card] at h
  have hdvd : 3 ∣ Fintype.card (GaloisField 2 14)ˣ := by
    rw [Fintype.card_units, hcardE]
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  let ω : GaloisField 2 14 := u
  have hω3 : ω ^ 3 = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hu] at h
    exact congrArg Units.val h
  have hω_ne1 : ω ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    omega
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hchar2 : (2 : GaloisField 2 14) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := by decide
    have h := congrArg (algebraMap (ZMod 2) (GaloisField 2 14)) h0
    rwa [map_ofNat, map_zero] at h
  have hneg : ∀ x : GaloisField 2 14, -x = x := fun x => by linear_combination -x * hchar2
  have hσω : σ ω = ω ^ 2 := by
    rw [frobeniusAlgEquiv_apply, ZMod.card]
  have hσpow : ∀ m : ℕ, (σ ^ m) ω = if m % 2 = 0 then ω else ω ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, h1, ↓reduceIte, hσω]
      · have h1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, h1, ↓reduceIte, map_pow, hσω]
        linear_combination ω * hω3
  refine ⟨ω, hgen, hfin, ?_, ?_⟩
  · rw [prop_d4_fourteen hgen hfin ω ω]
    simp only [hσpow, hσω, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (ω ^ 3 + 1) * hω3 + ω ^ 5 * hchar2
    · rw [hneg]
      linear_combination (ω ^ 4 + ω) * hω3
    · linear_combination ω ^ 3 * hω3
    · linear_combination ω ^ 3 * hω_quad
  · simp only [hσpow, hσω, hneg, Nat.reduceMod, one_ne_zero, ↓reduceIte]
    have hlhs : ω * ω ^ 2 * (ω * ω ^ 2) = 1 := by linear_combination (ω ^ 3 + 1) * hω3
    rw [hlhs]
    exact hω_ne1.symm

private lemma trinomialC_d4_n15 (σ : E ≃ₐ[F] E) (a b : E) :
    trinomialC σ 4 a b 12 3 0 = (σ ^ 11) a * (σ ^ 7) a * (σ ^ 3) a ∧
    trinomialC σ 4 a b 12 3 1 =
      (σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) a +
        (σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) a +
        (σ ^ 11) a * (σ ^ 7) a * (σ ^ 3) b ∧
    trinomialC σ 4 a b 12 3 2 =
      (σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) a +
        (σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) b +
        (σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) b ∧
    trinomialC σ 4 a b 12 3 3 = (σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [trinomialC_succ_zero, trinomialC_zero]
  · simp [trinomialC_succ_succ, trinomialC_succ_zero, trinomialC_zero]; ring
  · simp [trinomialC_succ_succ, trinomialC_succ_zero, trinomialC_zero]; ring
  · simp [trinomialC_succ_succ, trinomialC_zero]

private lemma norm_prod_fifteen [Finite F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 15) (x : E) :
    algebraMap F E (Algebra.norm F x) =
      x * σ x * (σ ^ 2) x * (σ ^ 3) x * (σ ^ 4) x * (σ ^ 5) x * (σ ^ 6) x * (σ ^ 7) x *
        (σ ^ 8) x * (σ ^ 9) x * (σ ^ 10) x * (σ ^ 11) x * (σ ^ 12) x * (σ ^ 13) x * (σ ^ 14) x := by
  rw [hσ.norm_eq_prod_range, hn]
  simp [Finset.prod_range_succ]

/-- When $[E : F] = 15$, the $\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^4}$ has
$F$-kernel dimension $4$ if and only if $N_{E/F}(a) = 1$,
$b = (a^{\sigma^4} a^{\sigma^8} a^{\sigma^{12}})^{-1}$, and $|F|$ is even. -/
theorem prop_d4_fifteen [Fintype F] [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 15) (a b : E) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 a b)) = 4 ↔
      Algebra.norm F a = 1 ∧
      b = ((σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a)⁻¹ ∧
      Even (Fintype.card F) := by
  have hchar := finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ (d := 4) (g := 3) (by decide)
    (by decide) (by decide) hn a b
  have ⟨hC0, hC1, hC2, hC3⟩ := trinomialC_d4_n15 σ a b
  constructor
  · intro hker
    have hNa : Algebra.norm F a = -1 := by
      have h := norm_eq_of_finrank_ker_sigmaTrinomial_eq hσ (by decide) hker
      rw [hn, show 15 * (4 + 1) = 75 from rfl] at h
      simpa [show (-1 : F) ^ 75 = -1 by ring] using h
    have hNaE :
        a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a *
          (σ ^ 8) a * (σ ^ 9) a * (σ ^ 10) a * (σ ^ 11) a * (σ ^ 12) a * (σ ^ 13) a *
          (σ ^ 14) a = -1 := by
      rw [← norm_prod_fifteen hσ hn a, hNa, map_neg, map_one]
    obtain ⟨ha, hC⟩ := hchar.mp hker
    have h0 := hC ⟨0, by decide⟩
    have h1 := hC ⟨1, by decide⟩
    have h2 := hC ⟨2, by decide⟩
    have h3 := hC ⟨3, by decide⟩
    simp only [show 4 * (4 - 2) + 3 + 1 = 12 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
      ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
      show ¬ (3 : ℕ) = 0 by decide, show 4 - 3 ≤ 1 by decide, show 4 - 3 ≤ 2 by decide,
      show 4 - 3 ≤ 3 by decide, show 1 - (4 - 3) = 0 from rfl, show 2 - (4 - 3) = 1 from rfl,
      show 3 - (4 - 3) = 2 from rfl, Nat.reduceAdd, geoSigmaProd_three, geoSigmaProd_two,
      geoSigmaProd_one, geoSigmaProd_zero, pow_one, pow_zero, one_mul,
      show (-1 : E) ^ 2 = 1 by ring, show (-1 : E) ^ 3 = -1 by ring, neg_one_mul] at h0 h1 h2 h3
    rw [hC0] at h0
    rw [hC1] at h1
    rw [hC2] at h2
    rw [hC3] at h3
    have hσa : ∀ k : ℕ, (σ ^ k) a ≠ 0 := fun k => (map_ne_zero (σ ^ k)).mpr ha
    have ha01 : a * σ a ≠ 0 := mul_ne_zero ha (hσa 1)
    have ha012 : a * σ a * (σ ^ 2) a ≠ 0 := mul_ne_zero ha01 (hσa 2)
    have heq0 :
        a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 7) a * (σ ^ 11) a = -(b * σ b * (σ ^ 2) b) := by
      have hm := congrArg (fun x => (a * σ a * (σ ^ 2) a) * x) h0
      have hr : a * σ a * (σ ^ 2) a * (-(a * σ a * (σ ^ 2) a)⁻¹ * (b * σ b * (σ ^ 2) b)) =
          -(b * σ b * (σ ^ 2) b) := by
        rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha012, one_mul]
      rw [hr] at hm
      linear_combination hm
    have heq1 :
        a * (σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) a +
        a * (σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) a +
        a * (σ ^ 11) a * (σ ^ 7) a * (σ ^ 3) b = 1 := by
      have hm := congrArg (fun x => a * x) h1
      rw [mul_inv_cancel₀ ha] at hm
      linear_combination hm
    have heq2 :
        a * σ a * ((σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) a +
          (σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) b +
          (σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) b) = -b := by
      have hm := congrArg (fun x => (a * σ a) * x) h2
      have hr : a * σ a * (-b * (a * σ a)⁻¹) = -b := by
        rw [neg_mul, mul_neg, mul_comm b, ← mul_assoc, mul_inv_cancel₀ ha01, one_mul]
      rw [hr] at hm
      linear_combination hm
    have heq3 :
        a * σ a * (σ ^ 2) a * ((σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) b) = b * σ b := by
      have hm := congrArg (fun x => (a * σ a * (σ ^ 2) a) * x) h3
      have hr : a * σ a * (σ ^ 2) a * (b * σ b * (a * σ a * (σ ^ 2) a)⁻¹) = b * σ b := by
        rw [mul_comm (b * σ b), ← mul_assoc, mul_inv_cancel₀ ha012, one_mul]
      rw [hr] at hm
      linear_combination hm
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_mul, zero_mul, neg_zero] at heq0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha012 (hσa 3)) (hσa 7)) (hσa 11) heq0
    have hb01 : b * σ b ≠ 0 := mul_ne_zero hb ((map_ne_zero σ).mpr hb)
    have hstar :
        (σ ^ 2) b * (σ ^ 5) b * (σ ^ 8) b * (σ ^ 11) b = -((σ ^ 3) a * (σ ^ 7) a * (σ ^ 11) a) := by
      have hmul :
          (b * σ b) * ((σ ^ 2) b * (σ ^ 5) b * (σ ^ 8) b * (σ ^ 11) b) =
            (b * σ b) * (-((σ ^ 3) a * (σ ^ 7) a * (σ ^ 11) a)) := by
        have hstep :
            (a * σ a * (σ ^ 2) a * ((σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) b)) *
              ((σ ^ 3) a * (σ ^ 7) a * (σ ^ 11) a) =
            (a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 7) a * (σ ^ 11) a) *
              ((σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) b) := by ring
        rw [heq3, heq0] at hstep
        linear_combination hstep
      exact mul_left_cancel₀ hb01 hmul
    have hstar_shift : ∀ m : ℕ,
        (σ ^ ((m + 2) % 15)) b * (σ ^ ((m + 5) % 15)) b * (σ ^ ((m + 8) % 15)) b *
          (σ ^ ((m + 11) % 15)) b =
        -((σ ^ ((m + 3) % 15)) a * (σ ^ ((m + 7) % 15)) a * (σ ^ ((m + 11) % 15)) a) := fun m => by
      have hm := congrArg (σ ^ m) hstar
      simp only [map_mul, map_neg, sigma_pow_apply_pow hσ hn] at hm
      exact hm
    have hs1 := hstar_shift 1
    have hs2 := hstar_shift 2
    have hs3 := hstar_shift 3
    have hs4 := hstar_shift 4
    have hs8 := hstar_shift 8
    have hs12 := hstar_shift 12
    simp only [Nat.reduceAdd, Nat.reduceMod, pow_zero, AlgEquiv.one_apply,
      pow_one] at hs1 hs2 hs3 hs4 hs8 hs12
    set y : E := b * (σ ^ 3) b * (σ ^ 6) b * (σ ^ 9) b * (σ ^ 12) b
    set y₁ : E := σ y
    set y₂ : E := (σ ^ 2) y
    have hy₁_eq : y₁ = σ b * (σ ^ 4) b * (σ ^ 7) b * (σ ^ 10) b * (σ ^ 13) b := by
      simp only [y₁, y, map_mul, sigma_apply_pow hσ hn, Nat.reduceAdd, Nat.reduceMod]
    have hy₂_eq : y₂ = (σ ^ 2) b * (σ ^ 5) b * (σ ^ 8) b * (σ ^ 11) b * (σ ^ 14) b := by
      simp only [y₂, y, map_mul, sigma_pow_apply_pow hσ hn, Nat.reduceAdd, Nat.reduceMod]
    have hσy₁ : σ y₁ = y₂ := by
      dsimp only [y₁, y₂]; rw [← AlgEquiv.mul_apply, ← pow_two]
    have hσy₂ : σ y₂ = y := by
      rw [hy₂_eq]
      simp only [map_mul, sigma_apply_pow hσ hn, Nat.reduceAdd, Nat.reduceMod, pow_zero,
        AlgEquiv.one_apply]
      dsimp only [y]; ring
    have hσ3y : (σ ^ 3) y = y := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, AlgEquiv.mul_apply]
      exact hσy₂
    have hy_rel0 : b * (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a = -y := by
      dsimp only [y]
      linear_combination b * hs1
    have hy_prod : y * y₁ * y₂ = -1 := by
      have h1' : -(y * y₁ * y₂) = -(b * σ b * (σ ^ 2) b) *
          ((σ ^ 3) b * (σ ^ 6) b * (σ ^ 9) b * (σ ^ 12) b) *
          ((σ ^ 4) b * (σ ^ 7) b * (σ ^ 10) b * (σ ^ 13) b) *
          ((σ ^ 5) b * (σ ^ 8) b * (σ ^ 11) b * (σ ^ 14) b) := by
        rw [hy₁_eq, hy₂_eq]; dsimp only [y]; ring
      rw [← heq0, hs1, hs2, hs3] at h1'
      have h2' : -(y * y₁ * y₂) =
          -(a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a *
            (σ ^ 8) a * (σ ^ 9) a * (σ ^ 10) a * (σ ^ 11) a * (σ ^ 12) a * (σ ^ 13) a *
            (σ ^ 14) a) := by
        linear_combination h1'
      rw [hNaE] at h2'
      exact neg_inj.mp h2'
    have hy_sum : y + y₁ + y₂ = -1 := by
      have ht1 : a * (σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) a = -y₂ := by
        rw [hy₂_eq]; linear_combination (σ ^ 11) b * hs12
      have ht2 : a * (σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) a = -y₁ := by
        rw [hy₁_eq]; linear_combination (σ ^ 7) b * hs8
      have ht3 : a * (σ ^ 11) a * (σ ^ 7) a * (σ ^ 3) b = -y := by
        dsimp only [y]; linear_combination (σ ^ 3) b * hs4
      linear_combination -heq1 + ht1 + ht2 + ht3
    have hy_shift : ∀ m : ℕ,
        (σ ^ m) b * (σ ^ ((m + 4) % 15)) a * (σ ^ ((m + 8) % 15)) a * (σ ^ ((m + 12) % 15)) a =
          -((σ ^ (m % 3)) y) := fun m => by
      have hm := congrArg (σ ^ m) hy_rel0
      simp only [map_mul, map_neg, sigma_pow_apply_pow hσ hn] at hm
      rw [hm]
      congr 1
      have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, AlgEquiv.mul_apply]
      have hfix3 : ∀ r : ℕ, ((σ ^ 3) ^ r) y = y := fun r => by
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hσ3y]
      rw [show ((σ ^ 3) ^ (m / 3)) ((σ ^ (m % 3)) y) = (σ ^ (m % 3)) (((σ ^ 3) ^ (m / 3)) y) by
        rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_mul, ← pow_add, ← pow_add,
          add_comm], hfix3]
    have hy_m11 := hy_shift 11
    have hy_m8 := hy_shift 8
    have hy_m7 := hy_shift 7
    have hy_m4 := hy_shift 4
    simp only [Nat.reduceAdd, Nat.reduceMod, pow_zero, AlgEquiv.one_apply,
      pow_one] at hy_m11 hy_m8 hy_m7 hy_m4
    have hy_quad0 : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 = y := by
      have hm := congrArg (fun x => ((σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a) * x) heq2
      have hr : (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a * -b = y := by linear_combination -hy_rel0
      rw [hr] at hm
      have hterm1 :
          (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a * (a * σ a * ((σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) a)) =
            y₂ ^ 2 := by
        calc (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a *
              (a * σ a * ((σ ^ 11) b * (σ ^ 8) b * (σ ^ 5) a))
            = ((σ ^ 11) b * a * (σ ^ 4) a * (σ ^ 8) a) *
                ((σ ^ 8) b * (σ ^ 12) a * σ a * (σ ^ 5) a) := by ring
          _ = (-y₂) * (-y₂) := by rw [hy_m11, hy_m8]
          _ = y₂ ^ 2 := by ring
      have hterm2 :
          (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a * (a * σ a * ((σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) b)) =
            y₁ * y₂ := by
        calc (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a *
              (a * σ a * ((σ ^ 11) b * (σ ^ 8) a * (σ ^ 4) b))
            = ((σ ^ 11) b * a * (σ ^ 4) a * (σ ^ 8) a) *
                ((σ ^ 4) b * (σ ^ 8) a * (σ ^ 12) a * σ a) := by ring
          _ = (-y₂) * (-y₁) := by rw [hy_m11, hy_m4]
          _ = y₁ * y₂ := by ring
      have hterm3 :
          (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a * (a * σ a * ((σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) b)) =
            y₁ ^ 2 := by
        calc (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a *
              (a * σ a * ((σ ^ 11) a * (σ ^ 7) b * (σ ^ 4) b))
            = ((σ ^ 7) b * (σ ^ 11) a * a * (σ ^ 4) a) *
                ((σ ^ 4) b * (σ ^ 8) a * (σ ^ 12) a * σ a) := by ring
          _ = (-y₁) * (-y₁) := by rw [hy_m7, hy_m4]
          _ = y₁ ^ 2 := by ring
      linear_combination -hterm1 - hterm2 - hterm3 + hm
    have hy_quad1 : y₂ ^ 2 + y₂ * y + y ^ 2 = y₁ := by
      have h := congrArg σ hy_quad0
      simp only [map_add, map_pow, map_mul, hσy₁, hσy₂] at h
      exact h
    have hy_quad2 : y ^ 2 + y * y₁ + y₁ ^ 2 = y₂ := by
      have h := congrArg σ hy_quad1
      simp only [map_add, map_pow, map_mul, hσy₁, hσy₂] at h
      exact h
    set p2 : E := y ^ 2 + y₁ ^ 2 + y₂ ^ 2
    set s2 : E := y * y₁ + y * y₂ + y₁ * y₂
    have hp2s2_1 : 2 * p2 + s2 = -1 := by
      dsimp only [p2, s2]
      linear_combination hy_quad0 + hy_quad1 + hy_quad2 + hy_sum
    have hp2s2_2 : p2 + 2 * s2 = 1 := by
      dsimp only [p2, s2]
      linear_combination (y + y₁ + y₂ - 1) * hy_sum
    have hs2_3 : 3 * s2 = 3 := by linear_combination 2 * hp2s2_2 - hp2s2_1
    by_cases hchar3 : ringChar F = 3
    · exfalso
      have h3E : (3 : E) = 0 := by
        have h3F : (3 : F) = 0 := by
          have := (ringChar.spec F 3).mpr (by rw [hchar3])
          simpa using this
        have h := congrArg (algebraMap F E) h3F
        rwa [map_ofNat, map_zero] at h
      have h2E_ne : (2 : E) ≠ 0 := by
        intro h2
        have h1 : (1 : E) = 0 := by linear_combination h3E - h2
        exact one_ne_zero h1
      have hy_ne : y ≠ 0 := fun hy0 => by
        rw [hy0, zero_mul, zero_mul] at hy_prod
        exact one_ne_zero (neg_eq_zero.mp hy_prod.symm)
      have hy_fifth : y ^ 5 = y := by
        have hm0 := hy_rel0
        have hm3 := hy_shift 3
        have hm6 := hy_shift 6
        have hm9 := hy_shift 9
        have hm12 := hy_shift 12
        simp only [Nat.reduceAdd, Nat.reduceMod, pow_zero, AlgEquiv.one_apply,
          pow_one] at hm3 hm6 hm9 hm12
        have hprod5 :
            (b * (σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a) *
              ((σ ^ 3) b * (σ ^ 7) a * (σ ^ 11) a * a) *
              ((σ ^ 6) b * (σ ^ 10) a * (σ ^ 14) a * (σ ^ 3) a) *
              ((σ ^ 9) b * (σ ^ 13) a * (σ ^ 2) a * (σ ^ 6) a) *
              ((σ ^ 12) b * σ a * (σ ^ 5) a * (σ ^ 9) a) = (-y) ^ 5 := by
          rw [hm0, hm3, hm6, hm9, hm12]; ring
        have hprod5' :
            y * (a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a *
              (σ ^ 8) a * (σ ^ 9) a * (σ ^ 10) a * (σ ^ 11) a * (σ ^ 12) a * (σ ^ 13) a *
              (σ ^ 14) a) = -y ^ 5 := by
          dsimp only [y]
          linear_combination hprod5
        rw [hNaE] at hprod5'
        linear_combination hprod5'
      have hy4 : y ^ 4 = 1 := by
        have h : y * (y ^ 4 - 1) = 0 := by linear_combination hy_fifth
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy_ne)
      have hy2_cases : y ^ 2 = 1 ∨ y ^ 2 = -1 := by
        have h : (y ^ 2 - 1) * (y ^ 2 + 1) = 0 := by linear_combination hy4
        rcases mul_eq_zero.mp h with h1' | h2'
        · exact Or.inl (sub_eq_zero.mp h1')
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      have hy₁_sq : y₁ ^ 2 = y ^ 2 := by
        have h : σ (y ^ 2) = y ^ 2 := by
          rcases hy2_cases with h | h <;> (rw [h]; simp)
        simpa [y₁] using h
      have hy₂_sq : y₂ ^ 2 = y ^ 2 := by
        have h : σ (y₁ ^ 2) = y ^ 2 := by
          rw [hy₁_sq]
          rcases hy2_cases with h | h <;> (rw [h]; simp)
        simpa [hσy₁] using h
      have hp2_0 : p2 = 0 := by
        dsimp only [p2]
        rw [hy₁_sq, hy₂_sq]
        linear_combination y ^ 2 * h3E
      have hs2_neg1 : s2 = -1 := by
        rw [hp2_0, zero_add] at hp2s2_2
        linear_combination s2 * h3E - hp2s2_2
      have hcub : y ^ 3 + y ^ 2 - y + 1 = 0 := by
        have h0' : (y - y) * (y - y₁) * (y - y₂) = 0 := by simp
        have hs2_def : y * y₁ + y * y₂ + y₁ * y₂ = -1 := hs2_neg1
        linear_combination h0' + y ^ 2 * hy_sum - y * hs2_def + hy_prod
      rcases hy2_cases with h | h
      · apply h2E_ne
        linear_combination hcub - (y + 1) * h
      · apply hy_ne
        linear_combination hcub - (y + 1) * h + y * h3E
    · have h3_ne : (3 : E) ≠ 0 := fun h3 => hchar3 (ringChar_eq_of_cast_eq_zero Nat.prime_three h3)
      have hs2_1 : s2 = 1 := by
        have h : (3 : E) * (s2 - 1) = 0 := by linear_combination hs2_3
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3_ne)
      have hroot : (-1 - y) * (-1 - y₁) * (-1 - y₂) = 0 := by
        have hs2_def : y * y₁ + y * y₂ + y₁ * y₂ = 1 := hs2_1
        linear_combination -hy_sum - hs2_def - hy_prod
      have hy_neg1 : y = -1 := by
        rcases mul_eq_zero.mp hroot with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · linear_combination -h1'
          · have hy1 : y₁ = -1 := by linear_combination -h2'
            have hy2 : y₂ = -1 := by rw [← hσy₁, hy1, map_neg, map_one]
            rw [← hσy₂, hy2, map_neg, map_one]
        · have hy2 : y₂ = -1 := by linear_combination -h3'
          rw [← hσy₂, hy2, map_neg, map_one]
      have hy₁_neg1 : y₁ = -1 := by rw [show y₁ = σ y from rfl, hy_neg1, map_neg, map_one]
      have hy₂_neg1 : y₂ = -1 := by rw [← hσy₁, hy₁_neg1, map_neg, map_one]
      have h2E : (2 : E) = 0 := by
        rw [hy_neg1, hy₁_neg1, hy₂_neg1] at hy_sum
        linear_combination -hy_sum
      have hchar2 : ringChar F = 2 := ringChar_eq_of_cast_eq_zero Nat.prime_two h2E
      have heven : Even (Fintype.card F) := even_card_iff_ringChar_eq_two.mpr hchar2
      have h2F : (2 : F) = 0 := (algebraMap F E).injective (by rw [map_ofNat, map_zero, h2E])
      have hneg1F : (-1 : F) = 1 := by linear_combination -h2F
      refine ⟨by rw [hNa, hneg1F], ?_, heven⟩
      apply eq_inv_of_mul_eq_one_left
      rw [hy_neg1, neg_neg] at hy_rel0
      linear_combination hy_rel0
  · rintro ⟨hNa, hb, heven⟩
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, Algebra.norm_zero] at hNa
      exact zero_ne_one hNa
    have hchar2 : ringChar F = 2 := even_card_iff_ringChar_eq_two.mp heven
    have h2F : (2 : F) = 0 := by
      have := (ringChar.spec F 2).mpr (by rw [hchar2])
      simpa using this
    have h2E : (2 : E) = 0 := by
      have h := congrArg (algebraMap F E) h2F
      rwa [map_ofNat, map_zero] at h
    have hNaE :
        a * σ a * (σ ^ 2) a * (σ ^ 3) a * (σ ^ 4) a * (σ ^ 5) a * (σ ^ 6) a * (σ ^ 7) a *
          (σ ^ 8) a * (σ ^ 9) a * (σ ^ 10) a * (σ ^ 11) a * (σ ^ 12) a * (σ ^ 13) a *
          (σ ^ 14) a = 1 := by
      rw [← norm_prod_fifteen hσ hn a, hNa, map_one]
    have hσa : ∀ k : ℕ, (σ ^ k) a ≠ 0 := fun k => (map_ne_zero (σ ^ k)).mpr ha
    have hb_shift : ∀ m : ℕ,
        (σ ^ m) b =
          ((σ ^ ((m + 4) % 15)) a * (σ ^ ((m + 8) % 15)) a * (σ ^ ((m + 12) % 15)) a)⁻¹ :=
      fun m => by
        have hm := congrArg (σ ^ m) hb
        simp only [map_inv₀, map_mul, sigma_pow_apply_pow hσ hn] at hm
        exact hm
    rw [hchar]
    refine ⟨ha, fun t => ?_⟩
    fin_cases t
    · simp only [↓reduceIte, show 4 * (4 - 2) + 3 + 1 = 12 from rfl, Nat.cast_ofNat,
        show 4 - 1 = 3 from rfl, geoSigmaProd_three, show (-1 : E) ^ 3 = -1 by ring, neg_one_mul]
      rw [hC0]
      have hb1 : σ b = ((σ ^ 5) a * (σ ^ 9) a * (σ ^ 13) a)⁻¹ := by
        simpa only [pow_one, Nat.reduceAdd, Nat.reduceMod] using hb_shift 1
      have hb2 : (σ ^ 2) b = ((σ ^ 6) a * (σ ^ 10) a * (σ ^ 14) a)⁻¹ := by
        simpa only [Nat.reduceAdd, Nat.reduceMod] using hb_shift 2
      rw [hb2, hb1, hb]
      have h1 : σ a ≠ 0 := hσa 1
      have h2 : (σ ^ 2) a ≠ 0 := hσa 2
      have h4 : (σ ^ 4) a ≠ 0 := hσa 4
      have h5 : (σ ^ 5) a ≠ 0 := hσa 5
      have h6 : (σ ^ 6) a ≠ 0 := hσa 6
      have h8 : (σ ^ 8) a ≠ 0 := hσa 8
      have h9 : (σ ^ 9) a ≠ 0 := hσa 9
      have h10 : (σ ^ 10) a ≠ 0 := hσa 10
      have h12 : (σ ^ 12) a ≠ 0 := hσa 12
      have h13 : (σ ^ 13) a ≠ 0 := hσa 13
      have h14 : (σ ^ 14) a ≠ 0 := hσa 14
      field_simp [ha, h1, h2, h4, h5, h6, h8, h9, h10, h12, h13, h14]
      linear_combination hNaE + h2E
    · simp only [show ¬ (1 : ℕ) = 0 by decide, show 4 - 3 ≤ 1 by decide, ↓reduceIte,
        show 4 * (4 - 2) + 3 + 1 = 12 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
        show 1 - (4 - 3) = 0 from rfl, Nat.reduceAdd, pow_zero, geoSigmaProd_zero,
        geoSigmaProd_one, one_mul]
      rw [hC1]
      have hb11 : (σ ^ 11) b = (a * (σ ^ 4) a * (σ ^ 8) a)⁻¹ := by
        simpa only [pow_zero, AlgEquiv.one_apply, Nat.reduceAdd, Nat.reduceMod] using hb_shift 11
      have hb7 : (σ ^ 7) b = ((σ ^ 11) a * a * (σ ^ 4) a)⁻¹ := by
        simpa only [pow_zero, AlgEquiv.one_apply, Nat.reduceAdd, Nat.reduceMod] using hb_shift 7
      have hb3 : (σ ^ 3) b = ((σ ^ 7) a * (σ ^ 11) a * a)⁻¹ := by
        simpa only [pow_zero, AlgEquiv.one_apply, Nat.reduceAdd, Nat.reduceMod] using hb_shift 3
      rw [hb11, hb7, hb3]
      have h4 : (σ ^ 4) a ≠ 0 := hσa 4
      have h7 : (σ ^ 7) a ≠ 0 := hσa 7
      have h8 : (σ ^ 8) a ≠ 0 := hσa 8
      have h11 : (σ ^ 11) a ≠ 0 := hσa 11
      field_simp [ha, h4, h7, h8, h11]
      linear_combination h2E
    · simp only [show ¬ (2 : ℕ) = 0 by decide, show 4 - 3 ≤ 2 by decide, ↓reduceIte,
        show 4 * (4 - 2) + 3 + 1 = 12 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
        show 2 - (4 - 3) = 1 from rfl, Nat.reduceAdd, pow_one, geoSigmaProd_two, geoSigmaProd_one,
        neg_one_mul]
      rw [hC2]
      have hb11 : (σ ^ 11) b = (a * (σ ^ 4) a * (σ ^ 8) a)⁻¹ := by
        simpa only [pow_zero, AlgEquiv.one_apply, Nat.reduceAdd, Nat.reduceMod] using hb_shift 11
      have hb8 : (σ ^ 8) b = ((σ ^ 12) a * σ a * (σ ^ 5) a)⁻¹ := by
        simpa only [pow_one, Nat.reduceAdd, Nat.reduceMod] using hb_shift 8
      have hb7 : (σ ^ 7) b = ((σ ^ 11) a * a * (σ ^ 4) a)⁻¹ := by
        simpa only [pow_zero, AlgEquiv.one_apply, Nat.reduceAdd, Nat.reduceMod] using hb_shift 7
      have hb4 : (σ ^ 4) b = ((σ ^ 8) a * (σ ^ 12) a * σ a)⁻¹ := by
        simpa only [pow_one, Nat.reduceAdd, Nat.reduceMod] using hb_shift 4
      rw [hb11, hb8, hb7, hb4, hb]
      have h1 : σ a ≠ 0 := hσa 1
      have h4 : (σ ^ 4) a ≠ 0 := hσa 4
      have h5 : (σ ^ 5) a ≠ 0 := hσa 5
      have h8 : (σ ^ 8) a ≠ 0 := hσa 8
      have h11 : (σ ^ 11) a ≠ 0 := hσa 11
      have h12 : (σ ^ 12) a ≠ 0 := hσa 12
      field_simp [ha, h1, h4, h5, h8, h11, h12]
      linear_combination 2 * h2E
    · simp only [show ¬ (3 : ℕ) = 0 by decide, show 4 - 3 ≤ 3 by decide, ↓reduceIte,
        show 4 * (4 - 2) + 3 + 1 = 12 from rfl, Nat.cast_ofNat, show 4 - 1 = 3 from rfl,
        show 3 - (4 - 3) = 2 from rfl, Nat.reduceAdd, geoSigmaProd_three, geoSigmaProd_two,
        show (-1 : E) ^ 2 = 1 by ring, one_mul]
      rw [hC3]
      have hb11 : (σ ^ 11) b = (a * (σ ^ 4) a * (σ ^ 8) a)⁻¹ := by
        simpa only [pow_zero, AlgEquiv.one_apply, Nat.reduceAdd, Nat.reduceMod] using hb_shift 11
      have hb8 : (σ ^ 8) b = ((σ ^ 12) a * σ a * (σ ^ 5) a)⁻¹ := by
        simpa only [pow_one, Nat.reduceAdd, Nat.reduceMod] using hb_shift 8
      have hb5 : (σ ^ 5) b = ((σ ^ 9) a * (σ ^ 13) a * (σ ^ 2) a)⁻¹ := by
        simpa only [Nat.reduceAdd, Nat.reduceMod] using hb_shift 5
      have hb1 : σ b = ((σ ^ 5) a * (σ ^ 9) a * (σ ^ 13) a)⁻¹ := by
        simpa only [pow_one, Nat.reduceAdd, Nat.reduceMod] using hb_shift 1
      rw [hb11, hb8, hb5, hb1, hb]
      have h1 : σ a ≠ 0 := hσa 1
      have h2 : (σ ^ 2) a ≠ 0 := hσa 2
      have h4 : (σ ^ 4) a ≠ 0 := hσa 4
      have h5 : (σ ^ 5) a ≠ 0 := hσa 5
      have h8 : (σ ^ 8) a ≠ 0 := hσa 8
      have h9 : (σ ^ 9) a ≠ 0 := hσa 9
      have h12 : (σ ^ 12) a ≠ 0 := hσa 12
      have h13 : (σ ^ 13) a ≠ 0 := hσa 13
      field_simp [ha, h1, h2, h4, h5, h8, h9, h12, h13]

end DegreeFour

end Papers.arxiv_2012_14861
