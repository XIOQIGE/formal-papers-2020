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

public import PaperLib.NumberTheory.Iwasawa.CyclotomicTwoRank
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2001_00865.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Cyclotomic $\mathbb{Z}_2$-Tower and Fukuda Stabilization for `arXiv:2001.00865v1`

Formalizes the cyclotomic $\mathbb{Z}_2$-tower description from the Introduction (`L_{n,d}` as
the `(n - 2)`-th layer over `ℚ(√d, √(-1))`) and Lemma 1 (Fukuda's rank stabilization theorem
specialized to `L_{n,d}`) in Chems-Eddin (`arXiv:2001.00865v1`).

- Main declarations: `baseFieldTower`, `no_sqrt_two_baseFieldTower`,
  `ramificationIdx_le_two_baseFieldTower`, `nonempty_LField_algEquiv_zpLayer`,
  `twoRank_LField_eq_zpLayer`, `lemma1_fukuda_LField`.
- Source correspondence (`main.tex`): Introduction (`main.tex:95-97`), Lemma 1 (`main.tex:133-141`).
- Formalization notes: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00865

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic Polynomial Iwasawa
open scoped IntermediateField NumberField Papers.arxiv_2001_00865

/-! ### 1. Base Field `ℚ(√d, √(-1))`, Absence of `√2`, and Ramification at `2` -/

/-- Base field `k₀ = ℚ(√d, √(-1))` inside `AlgebraicClosure ℚ` for the cyclotomic
`ℤ_2`-tower over `L_{n,d}`. -/
def baseFieldTower (_d : ℤ) (θ_d i₀ : AlgebraicClosure ℚ) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  ℚ⟮θ_d⟯ ⊔ ℚ⟮i₀⟯

lemma baseFieldTower_def (d : ℤ) (θ_d i₀ : AlgebraicClosure ℚ) :
    baseFieldTower d θ_d i₀ = ℚ⟮θ_d⟯ ⊔ ℚ⟮i₀⟯ := by
  rw [baseFieldTower]

/-- `baseFieldTower d θ_d i₀` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_baseFieldTower (d : ℤ) (θ_d i₀ : AlgebraicClosure ℚ) :
    FiniteDimensional ℚ (baseFieldTower d θ_d i₀) := by
  rw [baseFieldTower_def]
  have _ : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  have _ : FiniteDimensional ℚ (ℚ⟮θ_d⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral θ_d)
  have _ : FiniteDimensional ℚ (ℚ⟮i₀⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i₀)
  exact IntermediateField.finiteDimensional_sup _ _

scoped instance instFiniteDimensional_baseFieldTower (d : ℤ) (θ_d i₀ : AlgebraicClosure ℚ) :
    FiniteDimensional ℚ (baseFieldTower d θ_d i₀) :=
  finiteDimensional_baseFieldTower d θ_d i₀

/-- `baseFieldTower d θ_d i₀` is a number field. -/
theorem numberField_baseFieldTower (d : ℤ) (θ_d i₀ : AlgebraicClosure ℚ) :
    NumberField (baseFieldTower d θ_d i₀) := by
  have _ : FiniteDimensional ℚ (baseFieldTower d θ_d i₀) :=
    finiteDimensional_baseFieldTower d θ_d i₀
  exact ⟨⟩

scoped instance instNumberField_baseFieldTower (d : ℤ) (θ_d i₀ : AlgebraicClosure ℚ) :
    NumberField (baseFieldTower d θ_d i₀) :=
  numberField_baseFieldTower d θ_d i₀

private lemma mem_adjoin_simple_of_sq_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {α : Ω} {c : K} (hα : α ^ 2 = algebraMap K Ω c) {x : Ω} (hx : x ∈ K⟮α⟯) :
    ∃ a b : K, x = algebraMap K Ω a + algebraMap K Ω b * α := by
  let M : IntermediateField K Ω :=
    { carrier := {y : Ω | ∃ a b : K, y = algebraMap K Ω a + algebraMap K Ω b * α}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * c, a₁ * b₂ + b₁ * a₂, ?_⟩
        simp only [map_add, map_mul]
        linear_combination (algebraMap K Ω b₁ * algebraMap K Ω b₂) * hα
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases h0 : algebraMap K Ω a + algebraMap K Ω b * α = 0
        · rw [h0, inv_zero]
          exact ⟨0, 0, by simp⟩
        · by_cases hn : a ^ 2 - b ^ 2 * c = 0
          · have hmul : (algebraMap K Ω a + algebraMap K Ω b * α) *
                (algebraMap K Ω a - algebraMap K Ω b * α) = 0 := by
              have hzero : algebraMap K Ω (a ^ 2 - b ^ 2 * c) = 0 := by rw [hn, map_zero]
              rw [map_sub, map_pow, map_mul, map_pow] at hzero
              linear_combination -(algebraMap K Ω b ^ 2) * hα + hzero
            have hsub : algebraMap K Ω a - algebraMap K Ω b * α = 0 :=
              (mul_eq_zero.mp hmul).resolve_left h0
            have h2a : algebraMap K Ω a + algebraMap K Ω b * α = algebraMap K Ω (2 * a) := by
              rw [map_mul, map_ofNat]
              linear_combination -hsub
            rw [h2a]
            refine ⟨(2 * a)⁻¹, 0, ?_⟩
            rw [map_zero, zero_mul, add_zero, map_inv₀]
          · refine ⟨a / (a ^ 2 - b ^ 2 * c), -b / (a ^ 2 - b ^ 2 * c), ?_⟩
            have hden : algebraMap K Ω (a ^ 2 - b ^ 2 * c) ≠ 0 :=
              (map_ne_zero (algebraMap K Ω)).mpr hn
            have hmul : (algebraMap K Ω a + algebraMap K Ω b * α) *
                (algebraMap K Ω a - algebraMap K Ω b * α) =
                  algebraMap K Ω (a ^ 2 - b ^ 2 * c) := by
              rw [map_sub, map_pow, map_mul, map_pow]
              linear_combination -(algebraMap K Ω b ^ 2) * hα
            have hfac : algebraMap K Ω (a / (a ^ 2 - b ^ 2 * c)) +
                algebraMap K Ω (-b / (a ^ 2 - b ^ 2 * c)) * α =
                  (algebraMap K Ω a - algebraMap K Ω b * α) *
                    (algebraMap K Ω (a ^ 2 - b ^ 2 * c))⁻¹ := by
              simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
              ring
            apply inv_eq_of_mul_eq_one_right
            rw [hfac, ← mul_assoc, hmul, mul_inv_cancel₀ hden]
      algebraMap_mem' := fun a ↦ ⟨a, 0, by simp⟩ }
  have hle : K⟮α⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.mpr ⟨0, 1, by simp⟩
  exact hle hx

private lemma exists_odd_prime_padicValRat_eq_one {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ padicValRat p (d : ℚ) = 1 := by
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_gt.ne'
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr hp_dvd
    obtain ⟨k, hk⟩ := hd_odd
    omega
  have _ : Fact p.Prime := ⟨hp⟩
  have hd0 : d ≠ 0 := by omega
  have h1 : (p : ℤ) ^ 1 ∣ d := by simpa using Int.natCast_dvd.mpr hp_dvd
  have h2 : ¬ (p : ℤ) ^ 2 ∣ d := by
    intro hdvd
    have hunit : IsUnit (p : ℤ) := hd_sf (p : ℤ) (by simpa [sq] using hdvd)
    rcases Int.isUnit_iff.mp hunit with h | h <;> exact hp.ne_one (by omega)
  have hge1 : 1 ≤ padicValInt p d := by
    rcases (padicValInt_dvd_iff 1 d).mp h1 with rfl | h
    · exact absurd rfl hd0
    · exact h
  have hlt2 : ¬ 2 ≤ padicValInt p d := fun h ↦ h2 ((padicValInt_dvd_iff 2 d).mpr (Or.inr h))
  refine ⟨p, hp, hp2, ?_⟩
  rw [padicValRat.of_int]
  omega

private lemma not_isSquare_rat_of_odd_squarefree {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) : ¬ IsSquare (d : ℚ) := by
  rintro ⟨q, hq⟩
  obtain ⟨p, hp, _, hval_d⟩ := exists_odd_prime_padicValRat_eq_one hd_odd hd_sf hd_gt
  have _ : Fact p.Prime := ⟨hp⟩
  have hval : padicValRat p (q * q) = 2 * padicValRat p q := by
    rw [← sq, padicValRat.pow]; norm_num
  rw [← hq, hval_d] at hval
  omega

private lemma sq_mul_intCast_ne_of_odd_squarefree {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) (a b : ℚ) {r : ℤ}
    (hr : r = -1 ∨ r = 2 ∨ r = -2) :
    ¬ (a ^ 2 + b ^ 2 * (d : ℚ) = (r : ℚ) ∧ 2 * a * b = 0) := by
  rintro ⟨heq, hmul⟩
  have hab : a = 0 ∨ b = 0 := mul_eq_zero.mp (by linarith)
  rcases hab with rfl | rfl
  · rw [zero_pow (by decide), zero_add] at heq
    obtain ⟨p, hp, hp2, hval_d⟩ := exists_odd_prime_padicValRat_eq_one hd_odd hd_sf hd_gt
    have _ : Fact p.Prime := ⟨hp⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide), zero_mul] at heq
      rcases hr with rfl | rfl | rfl <;> norm_num at heq
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hval_lhs : padicValRat p (b ^ 2 * (d : ℚ)) = 2 * padicValRat p b + 1 := by
      rw [padicValRat.mul (pow_ne_zero 2 hb0) hd0, padicValRat.pow, hval_d]
      norm_num
    have hval_rhs : padicValRat p (r : ℚ) = 0 := by
      have hndvd : ¬ p ∣ 2 := fun hdvd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      rcases hr with rfl | rfl | rfl
      · simp
      · rw [show ((2 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
          multiplicity_eq_zero_of_not_dvd hndvd]
        norm_num
      · rw [show ((-2 : ℤ) : ℚ) = -((2 : ℕ) : ℚ) by norm_num, padicValRat.neg,
          padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd]
        norm_num
    rw [heq, hval_rhs] at hval_lhs
    omega
  · rw [zero_pow (by decide), zero_mul, add_zero] at heq
    rcases hr with rfl | rfl | rfl
    · norm_num at heq
      nlinarith [sq_nonneg a]
    · norm_num at heq
      have h1 : padicValRat 2 (2 : ℚ) = 1 := by
        simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
      have h2 : padicValRat 2 (a ^ 2) = 2 * padicValRat 2 a := padicValRat.pow a
      rw [heq, h1] at h2
      omega
    · norm_num at heq
      nlinarith [sq_nonneg a]

private lemma eq_intCast_of_adjoin_sq_eq {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) {θ_d : AlgebraicClosure ℚ}
    (hθ : θ_d ^ 2 = (d : AlgebraicClosure ℚ)) {a b : ℚ} {r : ℤ}
    (hab : ((a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * θ_d) ^ 2 =
      (r : AlgebraicClosure ℚ)) :
    a ^ 2 + b ^ 2 * (d : ℚ) = (r : ℚ) ∧ 2 * a * b = 0 := by
  have hθ_not_rat : θ_d ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    rintro ⟨q, hq⟩
    change (q : AlgebraicClosure ℚ) = θ_d at hq
    have hq2 : q ^ 2 = (d : ℚ) := by
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      change ((q ^ 2 : ℚ) : AlgebraicClosure ℚ) = (d : AlgebraicClosure ℚ)
      rw [Rat.cast_pow, hq, hθ, Int.cast_inj]
    exact not_isSquare_rat_of_odd_squarefree hd_odd hd_sf hd_gt ⟨q, by simpa [sq] using hq2.symm⟩
  have hexp : ((a ^ 2 + b ^ 2 * (d : ℚ) - (r : ℚ) : ℚ) : AlgebraicClosure ℚ) +
      ((2 * a * b : ℚ) : AlgebraicClosure ℚ) * θ_d = 0 := by
    push_cast
    linear_combination hab - ((b : AlgebraicClosure ℚ) ^ 2) * hθ
  have h2ab : 2 * a * b = 0 := by
    by_contra hne
    have hne' : (algebraMap ℚ (AlgebraicClosure ℚ) (2 * a * b)) ≠ 0 :=
      (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hne
    have hθ_eq : θ_d = algebraMap ℚ (AlgebraicClosure ℚ)
        (-(a ^ 2 + b ^ 2 * (d : ℚ) - (r : ℚ)) / (2 * a * b)) := by
      rw [map_div₀, map_neg, eq_div_iff hne']
      change θ_d * ((2 * a * b : ℚ) : AlgebraicClosure ℚ) =
        -((a ^ 2 + b ^ 2 * (d : ℚ) - (r : ℚ) : ℚ) : AlgebraicClosure ℚ)
      linear_combination hexp
    exact hθ_not_rat ⟨_, hθ_eq.symm⟩
  have hre : a ^ 2 + b ^ 2 * (d : ℚ) = (r : ℚ) := by
    rw [h2ab, Rat.cast_zero, zero_mul, add_zero] at hexp
    have hzero : a ^ 2 + b ^ 2 * (d : ℚ) - (r : ℚ) = 0 := by exact_mod_cast hexp
    linarith
  exact ⟨hre, h2ab⟩

/-- For odd square-free `d` with `1 < |d|`, `baseFieldTower d θ_d i₀ = ℚ(√d, √(-1))` contains no
element of square `2`. -/
theorem no_sqrt_two_baseFieldTower {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) {θ_d i₀ : AlgebraicClosure ℚ}
    (hθ : θ_d ^ 2 = (d : AlgebraicClosure ℚ)) (hi₀ : i₀ ^ 2 = -1)
    (s : baseFieldTower d θ_d i₀) :
    (s : AlgebraicClosure ℚ) ^ 2 ≠ 2 := by
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮θ_d⟯
  have hF_le : F ≤ (F⟮i₀⟯).restrictScalars ℚ := fun x hx ↦ (F⟮i₀⟯).algebraMap_mem ⟨x, hx⟩
  have hi_le : ℚ⟮i₀⟯ ≤ (F⟮i₀⟯).restrictScalars ℚ :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self F i₀)
  have hs_mem : (s : AlgebraicClosure ℚ) ∈ F⟮i₀⟯ := by
    have hmem : (s : AlgebraicClosure ℚ) ∈ ℚ⟮θ_d⟯ ⊔ ℚ⟮i₀⟯ :=
      baseFieldTower_def d θ_d i₀ ▸ s.2
    exact (sup_le hF_le hi_le) hmem
  have hi₀_F : i₀ ^ 2 = algebraMap F (AlgebraicClosure ℚ) (-1) := by
    rw [map_neg, map_one, hi₀]
  obtain ⟨u, v, huv⟩ := mem_adjoin_simple_of_sq_eq hi₀_F hs_mem
  have hi₀_not_F : i₀ ∉ F := by
    intro hmem
    obtain ⟨a, b, hab⟩ := mem_adjoin_simple_of_sq_eq
      (show θ_d ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ) by simpa using hθ) hmem
    have hsq : ((a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * θ_d) ^ 2 =
        ((-1 : ℤ) : AlgebraicClosure ℚ) := by
      rw [show (a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * θ_d = i₀ from hab.symm, hi₀]
      norm_num
    exact sq_mul_intCast_ne_of_odd_squarefree hd_odd hd_sf hd_gt a b (Or.inl rfl)
      (eq_intCast_of_adjoin_sq_eq hd_odd hd_sf hd_gt hθ hsq)
  intro hs2
  have hexp : ((u ^ 2 - v ^ 2 - 2 : F) : AlgebraicClosure ℚ) +
      ((2 * u * v : F) : AlgebraicClosure ℚ) * i₀ = 0 := by
    change ((u : AlgebraicClosure ℚ) ^ 2 - (v : AlgebraicClosure ℚ) ^ 2 - 2) +
      (2 * (u : AlgebraicClosure ℚ) * (v : AlgebraicClosure ℚ)) * i₀ = 0
    have hs2' : ((u : AlgebraicClosure ℚ) + (v : AlgebraicClosure ℚ) * i₀) ^ 2 = 2 := by
      rw [show (u : AlgebraicClosure ℚ) + (v : AlgebraicClosure ℚ) * i₀ =
        (s : AlgebraicClosure ℚ) from huv.symm]
      exact hs2
    linear_combination hs2' - ((v : AlgebraicClosure ℚ) ^ 2) * hi₀
  have huv_zero : 2 * u * v = 0 := by
    by_contra hne
    have hne' : (algebraMap F (AlgebraicClosure ℚ) (2 * u * v)) ≠ 0 :=
      (map_ne_zero (algebraMap F (AlgebraicClosure ℚ))).mpr hne
    have hi₀_eq : i₀ = algebraMap F (AlgebraicClosure ℚ)
        (-(u ^ 2 - v ^ 2 - 2) / (2 * u * v)) := by
      rw [map_div₀, map_neg, eq_div_iff hne']
      change i₀ * ((2 * u * v : F) : AlgebraicClosure ℚ) =
        -((u ^ 2 - v ^ 2 - 2 : F) : AlgebraicClosure ℚ)
      linear_combination hexp
    exact hi₀_not_F (hi₀_eq ▸ (-(u ^ 2 - v ^ 2 - 2) / (2 * u * v)).2)
  have hre_F : u ^ 2 - v ^ 2 = 2 := by
    have hexp0 : ((u ^ 2 - v ^ 2 - 2 : F) : AlgebraicClosure ℚ) = 0 := by
      have hmul0 : ((2 * u * v : F) : AlgebraicClosure ℚ) * i₀ = 0 := by
        rw [huv_zero]; simp
      linear_combination hexp - hmul0
    exact sub_eq_zero.mp (Subtype.ext hexp0)
  have h2ne : (2 : F) ≠ 0 := two_ne_zero
  rcases mul_eq_zero.mp huv_zero with hu2 | hv0
  · have hu0 : u = 0 := (mul_eq_zero.mp hu2).resolve_left h2ne
    rw [hu0, zero_pow (by decide), zero_sub] at hre_F
    have hv2 : (v : AlgebraicClosure ℚ) ^ 2 = ((-2 : ℤ) : AlgebraicClosure ℚ) := by
      have hval := congrArg (Subtype.val : F → AlgebraicClosure ℚ) hre_F
      change -(v : AlgebraicClosure ℚ) ^ 2 = 2 at hval
      rw [show ((-2 : ℤ) : AlgebraicClosure ℚ) = -2 by norm_num]
      linear_combination -hval
    obtain ⟨a, b, hab⟩ := mem_adjoin_simple_of_sq_eq
      (show θ_d ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ) by simpa using hθ) v.2
    rw [show (v : AlgebraicClosure ℚ) = (a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * θ_d
      from hab] at hv2
    exact sq_mul_intCast_ne_of_odd_squarefree hd_odd hd_sf hd_gt a b (Or.inr (Or.inr rfl))
      (eq_intCast_of_adjoin_sq_eq hd_odd hd_sf hd_gt hθ hv2)
  · rw [hv0, zero_pow (by decide), sub_zero] at hre_F
    have hu2 : (u : AlgebraicClosure ℚ) ^ 2 = ((2 : ℤ) : AlgebraicClosure ℚ) := by
      have hval := congrArg (Subtype.val : F → AlgebraicClosure ℚ) hre_F
      change (u : AlgebraicClosure ℚ) ^ 2 = 2 at hval
      rw [show ((2 : ℤ) : AlgebraicClosure ℚ) = 2 by norm_num]
      exact hval
    obtain ⟨a, b, hab⟩ := mem_adjoin_simple_of_sq_eq
      (show θ_d ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ) by simpa using hθ) u.2
    rw [show (u : AlgebraicClosure ℚ) = (a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * θ_d
      from hab] at hu2
    exact sq_mul_intCast_ne_of_odd_squarefree hd_odd hd_sf hd_gt a b (Or.inr (Or.inl rfl))
      (eq_intCast_of_adjoin_sq_eq hd_odd hd_sf hd_gt hθ hu2)

private lemma ramificationIdx_eq_one_of_quad_mod_four {k₀ : Type*} [Field k₀] [NumberField k₀]
    (F : IntermediateField ℚ k₀) {d' : ℤ} (hd'_odd : Odd d') (hd'_sf : Squarefree d')
    (hd'_gt : 1 < d'.natAbs) (hd'_mod : d' % 4 = 1) {θ' : k₀}
    (hθ' : θ' ^ 2 = (d' : k₀)) (hF_eq : F = ℚ⟮θ'⟯)
    (w : Ideal (𝓞 F)) [hw_prime : w.IsPrime] [hw_over : w.LiesOver (Ideal.span {(2 : ℤ)})] :
    w.ramificationIdx ℤ = 1 := by
  subst hF_eq
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : p2.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have _ : p2.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (by simp [p2])
  have _ : FiniteDimensional ℚ (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral θ')
  have _ : NumberField (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) := ⟨⟩
  have hirr : Irreducible (X ^ 2 - C (d' : ℚ)) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
    · have hdeg : (X ^ 2 - C (d' : ℚ)).natDegree = 2 := by compute_degree!
      rw [hdeg]
      decide
    · simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
      exact not_isSquare_rat_of_odd_squarefree hd'_odd hd'_sf hd'_gt
        ⟨r, by simpa [sq] using hr.symm⟩
  have hmin : minpoly ℚ θ' = X ^ 2 - C (d' : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by
      simp only [aeval_sub, aeval_X_pow, aeval_C]
      rw [map_intCast, hθ', sub_self])
      (monic_X_pow_sub_C _ (by decide))).symm
  have hfin_F : Module.finrank ℚ (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ'), hmin]
    compute_degree!
  by_contra hne
  have _ : Finite (p2.primesOver (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀))) :=
    Algebra.QuasiFinite.finite_primesOver p2
  let _ : Fintype (p2.primesOver (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀))) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p2 (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀))
  rw [RingOfIntegers.rank, hfin_F] at hsum
  let wSub : p2.primesOver (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) := ⟨w, hw_prime, hw_over⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun q : p2.primesOver (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) ↦
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (Finset.mem_univ wSub)
  rw [hsum] at hsplit
  dsimp only [wSub] at hsplit
  have he_pos : 0 < w.ramificationIdx ℤ := Ideal.ramificationIdx_pos (R := ℤ) (q := w)
  have hf_pos : 0 < w.inertiaDeg ℤ := Ideal.inertiaDeg_pos w ℤ
  have he_ge : 2 ≤ w.ramificationIdx ℤ := by omega
  have hprod_ge : 2 ≤ w.ramificationIdx ℤ * w.inertiaDeg ℤ :=
    Nat.le_trans (by omega : 2 ≤ w.ramificationIdx ℤ) (Nat.le_mul_of_pos_right _ hf_pos)
  have hrest_zero : ∑ x ∈ Finset.univ.erase wSub,
      x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ = 0 := by
    have hle2 : ∑ x ∈ Finset.univ.erase wSub,
        x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ ≤ 0 := by
      have h1 : 2 + ∑ x ∈ Finset.univ.erase wSub,
          x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ ≤ 2 := by
        calc 2 + ∑ x ∈ Finset.univ.erase wSub, x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ
            ≤ w.ramificationIdx ℤ * w.inertiaDeg ℤ +
                ∑ x ∈ Finset.univ.erase wSub, x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ :=
              Nat.add_le_add_right hprod_ge _
          _ = 2 := hsplit
      omega
    exact Nat.le_zero.mp hle2
  have hf_eq_one : w.inertiaDeg ℤ = 1 := by
    have hprod_le : w.ramificationIdx ℤ * w.inertiaDeg ℤ ≤ 2 := by
      have h1 : w.ramificationIdx ℤ * w.inertiaDeg ℤ ≤
          w.ramificationIdx ℤ * w.inertiaDeg ℤ +
            ∑ x ∈ Finset.univ.erase wSub, x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ :=
        Nat.le_add_right _ _
      exact h1.trans hsplit.le
    have h2f : 2 * w.inertiaDeg ℤ ≤ w.ramificationIdx ℤ * w.inertiaDeg ℤ :=
      Nat.mul_le_mul_right _ he_ge
    have h2f_le : 2 * w.inertiaDeg ℤ ≤ 2 := le_trans h2f hprod_le
    omega
  have huniq : ∀ q : Ideal (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)),
      q.IsPrime → q.LiesOver p2 → q = w := by
    intro q hq_prime hq_over
    by_contra hqw
    let qSub : p2.primesOver (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) := ⟨q, hq_prime, hq_over⟩
    have hq_mem : qSub ∈ Finset.univ.erase wSub :=
      Finset.mem_erase.mpr ⟨fun h ↦ hqw (congrArg Subtype.val h), Finset.mem_univ _⟩
    have hq_pos : 0 < qSub.1.ramificationIdx ℤ * qSub.1.inertiaDeg ℤ :=
      mul_pos (Ideal.ramificationIdx_pos (R := ℤ) (q := q)) (Ideal.inertiaDeg_pos q ℤ)
    have hle : qSub.1.ramificationIdx ℤ * qSub.1.inertiaDeg ℤ ≤
        ∑ x ∈ Finset.univ.erase wSub, x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ :=
      Finset.single_le_sum
        (fun x _ ↦ Nat.zero_le (x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ)) hq_mem
    omega
  have hmin_neg : minpoly ℚ (-θ') = X ^ 2 - C (d' : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by
      simp only [aeval_sub, aeval_X_pow, aeval_C]
      rw [map_intCast, neg_sq, hθ', sub_self])
      (monic_X_pow_sub_C _ (by decide))).symm
  have hadj_eq : (ℚ⟮-θ'⟯ : IntermediateField ℚ k₀) = ℚ⟮θ'⟯ := by
    rw [show -θ' = θ' * algebraMap ℚ k₀ (-1) by simp]
    exact IntermediateField.adjoin_simple_mul_algebraMap θ' (-1) (by norm_num)
  let σ : (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ≃ₐ[ℚ] (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) :=
    (minpoly.algEquiv (Algebra.IsAlgebraic.isAlgebraic θ') (hmin.trans hmin_neg.symm)).trans
      (IntermediateField.equivOfEq hadj_eq)
  let θ'_F : (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) := IntermediateField.AdjoinSimple.gen ℚ θ'
  have hσ_θ' : σ θ'_F = -θ'_F := by
    apply Subtype.ext
    have h1 := minpoly.algEquiv_apply (Algebra.IsAlgebraic.isAlgebraic θ')
      (hmin.trans hmin_neg.symm)
    change (((IntermediateField.equivOfEq hadj_eq)
      ((minpoly.algEquiv (Algebra.IsAlgebraic.isAlgebraic θ')
        (hmin.trans hmin_neg.symm)) θ'_F) : ℚ⟮θ'⟯) : k₀) = ((-θ'_F : ℚ⟮θ'⟯) : k₀)
    rw [h1]
    rfl
  let σO := RingOfIntegers.mapAlgEquiv σ
  let w' : Ideal (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) := w.comap σO.toRingHom
  have hw'_prime : w'.IsPrime := hw_prime.comap _
  have hw'_over : w'.LiesOver p2 := by
    rw [Ideal.liesOver_iff]
    change p2 = Ideal.comap (algebraMap ℤ _) (Ideal.comap σO.toRingHom w)
    rw [Ideal.comap_comap]
    have hcomp : σO.toRingHom.comp (algebraMap ℤ _) = algebraMap ℤ _ := by
      refine RingHom.ext fun z ↦ ?_
      change σO (z : 𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) = (z : _)
      exact map_intCast σO z
    rw [hcomp]
    exact w.over_def p2
  have hw'_eq : w' = w := huniq w' hw'_prime hw'_over
  let k : ℤ := (1 - d') / 4
  have hk4 : 4 * k = 1 - d' := by omega
  let xF : (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) := (1 + θ'_F) / 2
  have hx_int : IsIntegral ℤ xF := by
    refine ⟨X ^ 2 - X + C k, ?_, ?_⟩
    · have hdeg : (-X + C k : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        compute_degree!
      rw [sub_eq_add_neg, add_assoc]
      exact (monic_X_pow 2).add_of_left hdeg
    · have hθ'_F2 : θ'_F ^ 2 = (d' : (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) := by
        apply Subtype.ext
        simpa [θ'_F] using hθ'
      simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      rw [eq_intCast]
      have hk_F : 4 * (k : (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) = 1 - (d' : _) := by
        exact_mod_cast hk4
      dsimp only [xF]
      field_simp
      linear_combination hθ'_F2 + hk_F
  let xO : 𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) := ⟨xF, hx_int⟩
  have hσ_xO : σO xO = 1 - xO := by
    apply RingOfIntegers.coe_injective
    change σ xF = 1 - xF
    simp only [xF, map_div₀, map_add, map_one, map_ofNat, hσ_θ']
    ring
  have hnorm_w : w.absNorm = 2 := by
    rw [← Ideal.absNorm_pow_inertiaDeg p2 w, hf_eq_one, pow_one, Int.absNorm_span_singleton]
    decide
  have hcard_w : Nat.card (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ⧸ w) = 2 := by
    rw [← Ideal.absNorm_eq_natCard, hnorm_w]
  have _ : Finite (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ⧸ w) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ⧸ w) := Fintype.ofFinite _
  have hfcard : Fintype.card (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ⧸ w) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_w]
  have h01_ne : (0 : 𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ⧸ w) ≠ 1 := by
    intro h01
    have h1mem : (1 : 𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) ∈ w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, ← h01]
    exact hw_prime.ne_top ((Ideal.eq_top_iff_one w).mpr h1mem)
  classical
  have h01 : ({0, 1} : Finset (𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀) ⧸ w)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair h01_ne, hfcard])
  have hmem_xO : xO ∈ w ↔ 1 - xO ∈ w := by
    rw [← hσ_xO]
    exact (Ideal.ext_iff.mp hw'_eq xO).symm
  have hq : Ideal.Quotient.mk w xO = 0 ∨ Ideal.Quotient.mk w xO = 1 := by
    have hmem := h01 ▸ Finset.mem_univ (Ideal.Quotient.mk w xO)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hboth : xO ∈ w ∧ 1 - xO ∈ w := by
    rcases hq with h0 | h1
    · have hx : xO ∈ w := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact ⟨hx, hmem_xO.mp hx⟩
    · have h1x : 1 - xO ∈ w := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
      exact ⟨hmem_xO.mpr h1x, h1x⟩
  have h1mem : (1 : 𝓞 (ℚ⟮θ'⟯ : IntermediateField ℚ k₀)) ∈ w := by
    simpa only [add_sub_cancel] using w.add_mem hboth.1 hboth.2
  exact hw_prime.ne_top ((Ideal.eq_top_iff_one w).mpr h1mem)

/-- Every prime of `𝓞 (baseFieldTower d θ_d i₀)` lying over `2` has ramification index at most
`2` over `ℤ`. -/
theorem ramificationIdx_le_two_baseFieldTower {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) {θ_d i₀ : AlgebraicClosure ℚ}
    (hθ : θ_d ^ 2 = (d : AlgebraicClosure ℚ)) (hi₀ : i₀ ^ 2 = -1)
    (v : HeightOneSpectrum (𝓞 (baseFieldTower d θ_d i₀)))
    (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    v.asIdeal.ramificationIdx ℤ ≤ 2 := by
  let k₀ := baseFieldTower d θ_d i₀
  let d' : ℤ := if d % 4 = 1 then d else -d
  have hd'_mod : d' % 4 = 1 := by
    obtain ⟨m, rfl⟩ := hd_odd
    dsimp [d']
    split_ifs <;> omega
  have hd'_odd : Odd d' := by
    dsimp [d']
    split_ifs
    · exact hd_odd
    · exact hd_odd.neg
  have hd'_sf : Squarefree d' := by
    dsimp [d']
    split_ifs
    · exact hd_sf
    · intro x hx
      exact hd_sf x (dvd_neg.mp hx)
  have hd'_gt : 1 < d'.natAbs := by dsimp [d']; split_ifs <;> simp [hd_gt]
  have hθ_mem : θ_d ∈ k₀ := by
    dsimp only [k₀]
    rw [baseFieldTower_def]
    exact (le_sup_left : ℚ⟮θ_d⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ θ_d)
  have hi₀_mem : i₀ ∈ k₀ := by
    dsimp only [k₀]
    rw [baseFieldTower_def]
    exact (le_sup_right : ℚ⟮i₀⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ i₀)
  let θ' : AlgebraicClosure ℚ := if d % 4 = 1 then θ_d else i₀ * θ_d
  have hθ'_mem : θ' ∈ k₀ := by
    dsimp [θ']
    split_ifs
    · exact hθ_mem
    · exact k₀.mul_mem hi₀_mem hθ_mem
  let θ'_k : k₀ := ⟨θ', hθ'_mem⟩
  let i₀_k : k₀ := ⟨i₀, hi₀_mem⟩
  have hθ'_sq : θ'_k ^ 2 = (d' : k₀) := by
    apply Subtype.ext
    change θ' ^ 2 = (d' : AlgebraicClosure ℚ)
    dsimp [θ', d']
    split_ifs
    · exact hθ
    · rw [mul_pow, hi₀, hθ]
      push_cast
      ring
  let F : IntermediateField ℚ k₀ := ℚ⟮θ'_k⟯
  have _ : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral θ'_k)
  have _ : NumberField F := ⟨⟩
  have htop : F⟮i₀_k⟯ = (⊤ : IntermediateField F k₀) := by
    rw [eq_top_iff]
    intro x _
    let R : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      ((F⟮i₀_k⟯).restrictScalars ℚ).map k₀.val
    have hi₀_R : i₀ ∈ R := ⟨i₀_k, IntermediateField.mem_adjoin_simple_self F i₀_k, rfl⟩
    have hθ'_R : θ' ∈ R := ⟨θ'_k, (F⟮i₀_k⟯).algebraMap_mem
      ⟨θ'_k, IntermediateField.mem_adjoin_simple_self ℚ θ'_k⟩, rfl⟩
    have hθ_R : θ_d ∈ R := by
      dsimp [θ'] at hθ'_R
      split_ifs at hθ'_R
      · exact hθ'_R
      · have hprod : (-i₀) * (i₀ * θ_d) = θ_d := by
          calc (-i₀) * (i₀ * θ_d) = (-(i₀ ^ 2)) * θ_d := by ring
            _ = (-(-1)) * θ_d := by rw [hi₀]
            _ = θ_d := by ring
        rw [← hprod]
        exact R.mul_mem (R.neg_mem hi₀_R) hθ'_R
    have hk0_le : k₀ ≤ R := by
      dsimp only [k₀]
      rw [baseFieldTower_def]
      exact sup_le (IntermediateField.adjoin_simple_le_iff.mpr hθ_R)
        (IntermediateField.adjoin_simple_le_iff.mpr hi₀_R)
    obtain ⟨y, hy, hyx⟩ := hk0_le x.2
    exact (Subtype.val_injective hyx : y = x) ▸ hy
  have hfin_k0_F : Module.finrank F k₀ ≤ 2 := by
    have heq := ((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    rw [← heq, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral i₀_k)]
    have hi₀_sq : i₀_k ^ 2 + 1 = 0 := Subtype.ext (by change i₀ ^ 2 + 1 = 0; rw [hi₀]; ring)
    have hdvd : minpoly F i₀_k ∣ X ^ 2 + 1 :=
      minpoly.dvd F i₀_k (by simp [hi₀_sq])
    have hne : (X ^ 2 + 1 : F[X]) ≠ 0 := (monic_X_pow_add_C 1 (by decide)).ne_zero
    calc (minpoly F i₀_k).natDegree
        ≤ (X ^ 2 + 1 : F[X]).natDegree := natDegree_le_of_dvd hdvd hne
      _ = 2 := by compute_degree!
  have _ : Algebra.IsIntegral ℤ (𝓞 F) := inferInstance
  let w : Ideal (𝓞 F) := v.asIdeal.under (𝓞 F)
  have _ : w.IsPrime := v.isPrime.comap _
  have _ : v.asIdeal.LiesOver w := ⟨rfl⟩
  have hv2 : Ideal.span {(2 : ℤ)} = v.asIdeal.under ℤ := Ideal.LiesOver.over
  have _ : w.LiesOver (Ideal.span {(2 : ℤ)}) := ⟨hv2.trans (by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq])⟩
  have hw_ram : w.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_quad_mod_four F hd'_odd hd'_sf hd'_gt hd'_mod hθ'_sq rfl w
  have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 F) (T := 𝓞 k₀) w v.asIdeal
  rw [htower, hw_ram, one_mul]
  exact le_trans (Ideal.ramificationIdx_le_finrank_of_numberField (K := F) v.asIdeal) hfin_k0_F

/-! ### 2. Tower Layer Identification and Fukuda Stabilization (Lemma 1) -/

/-- For odd square-free `d` with `1 < |d|`, `L_{r + 2, d}` is `ℚ`-isomorphic to the `r`-th layer
of the cyclotomic `ℤ_2`-extension over `k₀ = baseFieldTower d θ_d i₀` (`main.tex:95-97`). -/
theorem nonempty_LField_algEquiv_zpLayer {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) {θ_d i₀ : AlgebraicClosure ℚ}
    (hθ : θ_d ^ 2 = (d : AlgebraicClosure ℚ)) (hi₀ : i₀ ^ 2 = -1) (r : ℕ) :
    let k₀ := baseFieldTower d θ_d i₀
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    Nonempty (LField (r + 2) d ≃ₐ[ℚ] zpLayer 2 k₀ L₀ r) := by
  intro k₀ L₀ hzp
  have hi_mem : i₀ ∈ k₀ := by
    dsimp only [k₀]
    rw [baseFieldTower_def]
    exact (le_sup_right : ℚ⟮i₀⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ i₀)
  have hθ_mem : θ_d ∈ k₀ := by
    dsimp only [k₀]
    rw [baseFieldTower_def]
    exact (le_sup_left : ℚ⟮θ_d⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ θ_d)
  have hi : ∃ x : k₀, (x : AlgebraicClosure ℚ) ^ 2 = -1 := ⟨⟨i₀, hi_mem⟩, hi₀⟩
  have hno := no_sqrt_two_baseFieldTower hd_odd hd_sf hd_gt hθ hi₀
  let ι : KField (r + 2) →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨e⟩ := nonempty_adjoin_zeta_algEquiv_zpLayer_cyclotomicTwoTower k₀ hi hno r ι
  let M : IntermediateField k₀ (AlgebraicClosure ℚ) := k₀⟮ι (twoPowZeta (r + 2))⟯
  have hι_le : ι.fieldRange ≤ M.restrictScalars ℚ := by
    rintro y ⟨x, rfl⟩
    have hx_top : x ∈ (⊤ : Subalgebra ℚ (KField (r + 2))) := trivial
    rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 2 ^ (r + 2))
      (A := ℚ) (B := KField (r + 2)) (twoPowZeta_spec (r + 2))] at hx_top
    change ι x ∈ M
    have hmem : ∀ z ∈ Algebra.adjoin ℚ ({twoPowZeta (r + 2)} : Set (KField (r + 2))),
        ι z ∈ M := fun z hz ↦ by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact IntermediateField.subset_adjoin _ _ rfl
      · intro q
        rw [AlgHom.commutes]
        exact M.algebraMap_mem (algebraMap ℚ k₀ q)
      · intro a b _ _ ha hb
        rw [map_add]
        exact M.add_mem ha hb
      · intro a b _ _ ha hb
        rw [map_mul]
        exact M.mul_mem ha hb
    exact hmem x hx_top
  let ιM : KField (r + 2) →ₐ[ℚ] M :=
    { toFun := fun x ↦ ⟨ι x, hι_le ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a b)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a b)
      commutes' := fun q ↦ Subtype.ext (ι.commutes q) }
  let _ : Algebra (KField (r + 2)) M := ιM.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (KField (r + 2)) M := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ M q = ιM (algebraMap ℚ (KField (r + 2)) q)
    exact (ιM.commutes q).symm
  let θ_M : M := M.algebraMap_mem ⟨θ_d, hθ_mem⟩ |> fun h ↦ ⟨θ_d, h⟩
  have hθ_M2 : θ_M ^ 2 = ((d : ℤ) : M) := by
    apply Subtype.ext
    change θ_d ^ 2 = ((d : ℤ) : AlgebraicClosure ℚ)
    exact hθ
  let f : (KField (r + 2))[X] := X ^ 2 - C ((d : ℤ) : KField (r + 2))
  have hsplits : (f.map (algebraMap (KField (r + 2)) M)).Splits := by
    have hfac : f.map (algebraMap (KField (r + 2)) M) = (X - C θ_M) * (X + C θ_M) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rw [map_intCast, ← hθ_M2, C_pow]
      ring
    rw [hfac, show X + C θ_M = X - C (-θ_M) by rw [map_neg, sub_neg_eq_add]]
    exact (Splits.X_sub_C θ_M).mul (Splits.X_sub_C (-θ_M))
  let φK : LField (r + 2) d →ₐ[KField (r + 2)] M :=
    IsSplittingField.lift (LField (r + 2) d) f hsplits
  let φ₀ : LField (r + 2) d →ₐ[ℚ] M := φK.restrictScalars ℚ
  have hsurj : Function.Surjective φ₀ := by
    intro y
    let R : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      φ₀.fieldRange.map (M.val.restrictScalars ℚ)
    have hθ_M_range : θ_M ∈ φ₀.fieldRange := by
      obtain ⟨θ_L, hθ_L⟩ := exists_sq_eq_intCast_LField (r + 2) d
      have hsq : φ₀ θ_L ^ 2 = θ_M ^ 2 := by
        rw [← map_pow, hθ_L]
        change φK (algebraMap (KField (r + 2)) (LField (r + 2) d) ((d : ℤ) : KField (r + 2))) =
          θ_M ^ 2
        rw [AlgHom.commutes, hθ_M2]
        simp
      have hmul : (φ₀ θ_L - θ_M) * (φ₀ θ_L + θ_M) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hmul with h | h
      · exact ⟨θ_L, sub_eq_zero.mp h⟩
      · have hneg : φ₀ (-θ_L) = θ_M := by
          rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]
        exact ⟨-θ_L, hneg⟩
    have hιM_range : ∀ x : KField (r + 2), ιM x ∈ φ₀.fieldRange := fun x ↦
      ⟨algebraMap (KField (r + 2)) (LField (r + 2) d) x, φK.commutes x⟩
    have hθ_R : θ_d ∈ R := ⟨θ_M, hθ_M_range, rfl⟩
    have hζ_R : ι (twoPowZeta (r + 2)) ∈ R :=
      ⟨ιM (twoPowZeta (r + 2)), hιM_range _, rfl⟩
    have hi₀_R : i₀ ∈ R := by
      let z : KField (r + 2) := twoPowZeta (r + 2) ^ (2 ^ r)
      have hz2 : z ^ 2 = -1 := by
        have hq := twoPowZeta_pow_half (r + 2) (by omega)
        simpa [z, ← pow_mul, show 2 ^ r * 2 = 2 ^ ((r + 2) - 1) by simp [pow_succ]] using hq
      have hιz2 : (ι z) ^ 2 = i₀ ^ 2 := by
        rw [← map_pow, hz2, hi₀]; simp
      have hmul : (ι z - i₀) * (ι z + i₀) = 0 := by linear_combination hιz2
      rcases mul_eq_zero.mp hmul with h | h
      · rw [← sub_eq_zero.mp h]
        exact ⟨ιM z, hιM_range z, rfl⟩
      · rw [eq_neg_of_add_eq_zero_right h]
        exact ⟨ιM (-z), hιM_range (-z), map_neg ι z⟩
    have hk₀_le : k₀ ≤ R := by
      dsimp only [k₀]
      rw [baseFieldTower_def]
      exact sup_le (IntermediateField.adjoin_simple_le_iff.mpr hθ_R)
        (IntermediateField.adjoin_simple_le_iff.mpr hi₀_R)
    let E : IntermediateField k₀ (AlgebraicClosure ℚ) := IntermediateField.extendScalars hk₀_le
    have hM_le : M ≤ E := IntermediateField.adjoin_simple_le_iff.mpr hζ_R
    have hy_R : (y : AlgebraicClosure ℚ) ∈ R := hM_le y.2
    obtain ⟨w, hw, hwy⟩ := hy_R
    obtain ⟨l, rfl⟩ := hw
    exact ⟨l, Subtype.ext hwy⟩
  let φ : LField (r + 2) d ≃ₐ[ℚ] M := AlgEquiv.ofBijective φ₀ ⟨φ₀.injective, hsurj⟩
  exact ⟨φ.trans (e.restrictScalars ℚ)⟩

/-- `twoRank` of `L_{r + 2, d}` equals `twoRank` of the `r`-th layer of the cyclotomic
`ℤ_2`-tower over `baseFieldTower d θ_d i₀`. -/
theorem twoRank_LField_eq_zpLayer {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) {θ_d i₀ : AlgebraicClosure ℚ}
    (hθ : θ_d ^ 2 = (d : AlgebraicClosure ℚ)) (hi₀ : i₀ ^ 2 = -1) (r : ℕ) :
    let k₀ := baseFieldTower d θ_d i₀
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    ClassGroup.twoRank (𝓞 (LField (r + 2) d)) =
      ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ r)) := by
  intro k₀ L₀ hzp
  obtain ⟨e⟩ := nonempty_LField_algEquiv_zpLayer hd_odd hd_sf hd_gt hθ hi₀ r
  exact ClassGroup.twoRank_eq_of_mulEquiv
    (R := 𝓞 (LField (r + 2) d)) (S := 𝓞 (zpLayer 2 k₀ L₀ r))
    (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv))

/-- **Lemma 1 (`main.tex:133-141`)**: Fukuda's 2-rank stabilization theorem specialized to
`L_{n, d} = K_n(√d)`. For odd square-free `d` and `n ≥ 2`, if
`rk_2(Cl(L_{n, d})) = rk_2(Cl(L_{n + 1, d}))`, then `rk_2(Cl(L_{m, d})) = rk_2(Cl(L_{n, d}))`
for all `m ≥ n`. -/
theorem lemma1_fukuda_LField {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    {n : ℕ} (hn : 2 ≤ n)
    (heq : ClassGroup.twoRank (𝓞 (LField n d)) =
      ClassGroup.twoRank (𝓞 (LField (n + 1) d))) :
    ∀ {m : ℕ}, n ≤ m →
      ClassGroup.twoRank (𝓞 (LField m d)) =
        ClassGroup.twoRank (𝓞 (LField n d)) := by
  intro m hnm
  have hd_nat : d.natAbs ≠ 0 := by
    intro h0
    have hd0 : d = 0 := Int.natAbs_eq_zero.mp h0
    subst hd0
    exact absurd hd_odd (by decide)
  by_cases hd1 : d.natAbs = 1
  · have hd_pm : d = 1 ∨ d = -1 := Int.natAbs_eq_iff.mp (by simpa using hd1)
    rw [twoRank_LField_eq_zero_of_abs_eq_one (by omega) hd_pm,
      twoRank_LField_eq_zero_of_abs_eq_one hn hd_pm]
  · have hd_gt : 1 < d.natAbs := by omega
    obtain ⟨θ_d, hθ_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C (d : AlgebraicClosure ℚ))
      (by rw [degree_X_pow_sub_C (by decide : 0 < 2) (d : AlgebraicClosure ℚ)]; decide)
    have hθ : θ_d ^ 2 = (d : AlgebraicClosure ℚ) := by
      simpa only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hθ_root
    obtain ⟨i₀, hi₀_root⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : (AlgebraicClosure ℚ)[X])
      (by rw [← map_one C, degree_X_pow_add_C (by decide : 0 < 2) (1 : AlgebraicClosure ℚ)]
          decide)
    have hi₀ : i₀ ^ 2 = -1 := by
      simpa only [IsRoot, eval_add, eval_pow, eval_X, eval_one, add_eq_zero_iff_eq_neg] using
        hi₀_root
    let k₀ := baseFieldTower d θ_d i₀
    let L₀ := IntermediateField.extendScalars
      (le_sup_left (a := k₀) (b := ratCyclotomicZpExtension 2))
    have _ : IsZpExtension 2 k₀ L₀ :=
      isZpExtension_extendScalars_sup_left k₀ (ratCyclotomicZpExtension 2)
    have hi : ∃ x : k₀, (x : AlgebraicClosure ℚ) ^ 2 = -1 := by
      refine ⟨⟨i₀, ?_⟩, hi₀⟩
      dsimp only [k₀]
      rw [baseFieldTower_def]
      exact (le_sup_right : ℚ⟮i₀⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ i₀)
    have hno := no_sqrt_two_baseFieldTower hd_odd hd_sf hd_gt hθ hi₀
    have hram2 := ramificationIdx_le_two_baseFieldTower hd_odd hd_sf hd_gt hθ hi₀
    let r := n - 2
    let s := m - 2
    have hr : r + 2 = n := Nat.sub_add_cancel hn
    have hr1 : (r + 1) + 2 = n + 1 := by omega
    have hs : s + 2 = m := Nat.sub_add_cancel (le_trans hn hnm)
    have hrs : r ≤ s := by omega
    have heq_zp : ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ r)) =
        ClassGroup.twoRank (𝓞 (zpLayer 2 k₀ L₀ (r + 1))) := by
      rw [← twoRank_LField_eq_zpLayer hd_odd hd_sf hd_gt hθ hi₀ r,
        ← twoRank_LField_eq_zpLayer hd_odd hd_sf hd_gt hθ hi₀ (r + 1), hr, hr1]
      exact heq
    have hstab := twoRank_classGroup_zpLayer_eq_of_cyclotomicTwoTower k₀ hi hno hram2 heq_zp hrs
    rw [← hs, ← hr, twoRank_LField_eq_zpLayer hd_odd hd_sf hd_gt hθ hi₀ s,
      twoRank_LField_eq_zpLayer hd_odd hd_sf hd_gt hθ hi₀ r]
    exact hstab

end Papers.arxiv_2001_00865

end
