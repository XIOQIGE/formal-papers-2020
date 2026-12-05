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

public import PaperLib.NumberTheory.Padics.GrossKoblitz.Multiplication
public import PaperLib.NumberTheory.Padics.GrossKoblitz.Uniformizer
public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.JacobiSum.Basic

/-!
# Definitions for `arXiv:2012.11173`

Core definitions from Section 1 (`Definition 1.1` for `_n\mathbb{G}_n`, `_nG_n(t)`,
`_n\widetilde{G}_n(t)`), Section 3 (`f_t(y)`, `\beta_n(t)`), Section 4 (`\delta(\chi)`,
Greene's binomial `\binom{\chi}{\psi}`), and Section 5 (`B_n(t)`, `A_n(t)`, `\alpha`) of
Neelam Saikia, *Zeros of hypergeometric functions in the $p$-adic setting* (`arXiv:2012.11173`).

All definitions are kept in a plain non-`@[expose]` `public section` with explicit definitional
and simplification API lemmas.
-/

namespace Papers.arxiv_2012_11173

public section

open Polynomial PaperLib
open scoped Polynomial

section CoreDefs

/-- **Definition 1.1 (`_n\mathbb{G}_n`, McCarthy `p`-adic hypergeometric function)**:
given parameters `a, b : Fin n → ℚ` with denominators prime to `p` and `t : ZMod p`,
`_n\mathbb{G}_n[a; b | t]` in `ℚ_[p]`. When any parameter fails `¬ p ∣ den`, the value is
totalized to `0`. -/
noncomputable def padicHypergeom (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (a b : Fin n → ℚ) (t : ZMod p) : ℚ_[p] :=
  if h : (∀ k, ¬ p ∣ (a k).den) ∧ (∀ k, ¬ p ∣ (b k).den) then
    (-1 : ℚ_[p]) / ((p : ℚ_[p]) - 1) *
      ∑ j ∈ Finset.range (p - 1),
        (-1 : ℚ_[p]) ^ (j * n) *
          ((((PadicInt.teichmullerMulChar p)⁻¹ ^ j) t : ℤ_[p]) : ℚ_[p]) *
          ∏ k : Fin n,
            (-(p : ℚ_[p])) ^
                (-(⌊Int.fract (a k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
                  ⌊Int.fract (-b k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) *
              ((PadicInt.moritaGamma
                  (PadicInt.GrossKoblitz.ofRat
                    (Int.fract (a k - (j : ℚ) / ((p : ℚ) - 1)))
                    (PadicInt.GrossKoblitz.not_dvd_den_fract
                      (PadicInt.GrossKoblitz.not_dvd_den_sub (h.1 k)
                        (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                          (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :
                  ℤ_[p]) : ℚ_[p]) /
                ((PadicInt.moritaGamma
                    (PadicInt.GrossKoblitz.ofRat (Int.fract (a k))
                      (PadicInt.GrossKoblitz.not_dvd_den_fract (h.1 k))) :
                    ℤ_[p]) : ℚ_[p]) *
              (((PadicInt.moritaGamma
                  (PadicInt.GrossKoblitz.ofRat
                    (Int.fract (-b k + (j : ℚ) / ((p : ℚ) - 1)))
                    (PadicInt.GrossKoblitz.not_dvd_den_fract
                      (PadicInt.GrossKoblitz.not_dvd_den_add
                        (PadicInt.GrossKoblitz.not_dvd_den_neg (h.2 k))
                        (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                          (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :
                  ℤ_[p]) : ℚ_[p]) /
                ((PadicInt.moritaGamma
                    (PadicInt.GrossKoblitz.ofRat (Int.fract (-b k))
                      (PadicInt.GrossKoblitz.not_dvd_den_fract
                        (PadicInt.GrossKoblitz.not_dvd_den_neg (h.2 k)))) :
                    ℤ_[p]) : ℚ_[p]))
  else 0

/-- Definitional equation for `padicHypergeom`. -/
theorem padicHypergeom_def (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (a b : Fin n → ℚ) (t : ZMod p) :
    padicHypergeom p a b t =
      if h : (∀ k, ¬ p ∣ (a k).den) ∧ (∀ k, ¬ p ∣ (b k).den) then
        (-1 : ℚ_[p]) / ((p : ℚ_[p]) - 1) *
          ∑ j ∈ Finset.range (p - 1),
            (-1 : ℚ_[p]) ^ (j * n) *
              ((((PadicInt.teichmullerMulChar p)⁻¹ ^ j) t : ℤ_[p]) : ℚ_[p]) *
              ∏ k : Fin n,
                (-(p : ℚ_[p])) ^
                    (-(⌊Int.fract (a k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
                      ⌊Int.fract (-b k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) *
                  ((PadicInt.moritaGamma
                      (PadicInt.GrossKoblitz.ofRat
                        (Int.fract (a k - (j : ℚ) / ((p : ℚ) - 1)))
                        (PadicInt.GrossKoblitz.not_dvd_den_fract
                          (PadicInt.GrossKoblitz.not_dvd_den_sub (h.1 k)
                            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                              (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :
                      ℤ_[p]) : ℚ_[p]) /
                    ((PadicInt.moritaGamma
                        (PadicInt.GrossKoblitz.ofRat (Int.fract (a k))
                          (PadicInt.GrossKoblitz.not_dvd_den_fract (h.1 k))) :
                        ℤ_[p]) : ℚ_[p]) *
                  (((PadicInt.moritaGamma
                      (PadicInt.GrossKoblitz.ofRat
                        (Int.fract (-b k + (j : ℚ) / ((p : ℚ) - 1)))
                        (PadicInt.GrossKoblitz.not_dvd_den_fract
                          (PadicInt.GrossKoblitz.not_dvd_den_add
                            (PadicInt.GrossKoblitz.not_dvd_den_neg (h.2 k))
                            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                              (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :
                      ℤ_[p]) : ℚ_[p]) /
                    ((PadicInt.moritaGamma
                        (PadicInt.GrossKoblitz.ofRat (Int.fract (-b k))
                          (PadicInt.GrossKoblitz.not_dvd_den_fract
                            (PadicInt.GrossKoblitz.not_dvd_den_neg (h.2 k)))) :
                        ℤ_[p]) : ℚ_[p]))
      else 0 := by
  rfl

/-- Unfolded formula for `padicHypergeom` under explicit denominator hypotheses. -/
theorem padicHypergeom_eq_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    {a b : Fin n → ℚ} (ha : ∀ k, ¬ p ∣ (a k).den) (hb : ∀ k, ¬ p ∣ (b k).den)
    (t : ZMod p) :
    padicHypergeom p a b t =
      (-1 : ℚ_[p]) / ((p : ℚ_[p]) - 1) *
        ∑ j ∈ Finset.range (p - 1),
          (-1 : ℚ_[p]) ^ (j * n) *
            ((((PadicInt.teichmullerMulChar p)⁻¹ ^ j) t : ℤ_[p]) : ℚ_[p]) *
            ∏ k : Fin n,
              (-(p : ℚ_[p])) ^
                  (-(⌊Int.fract (a k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
                    ⌊Int.fract (-b k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) *
                ((PadicInt.moritaGamma
                    (PadicInt.GrossKoblitz.ofRat
                      (Int.fract (a k - (j : ℚ) / ((p : ℚ) - 1)))
                      (PadicInt.GrossKoblitz.not_dvd_den_fract
                        (PadicInt.GrossKoblitz.not_dvd_den_sub (ha k)
                          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                            (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :
                    ℤ_[p]) : ℚ_[p]) /
                  ((PadicInt.moritaGamma
                      (PadicInt.GrossKoblitz.ofRat (Int.fract (a k))
                        (PadicInt.GrossKoblitz.not_dvd_den_fract (ha k))) :
                      ℤ_[p]) : ℚ_[p]) *
                (((PadicInt.moritaGamma
                    (PadicInt.GrossKoblitz.ofRat
                      (Int.fract (-b k + (j : ℚ) / ((p : ℚ) - 1)))
                      (PadicInt.GrossKoblitz.not_dvd_den_fract
                        (PadicInt.GrossKoblitz.not_dvd_den_add
                          (PadicInt.GrossKoblitz.not_dvd_den_neg (hb k))
                          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
                            (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) :
                    ℤ_[p]) : ℚ_[p]) /
                  ((PadicInt.moritaGamma
                      (PadicInt.GrossKoblitz.ofRat (Int.fract (-b k))
                        (PadicInt.GrossKoblitz.not_dvd_den_fract
                          (PadicInt.GrossKoblitz.not_dvd_den_neg (hb k)))) :
                      ℤ_[p]) : ℚ_[p])) := by
  rw [padicHypergeom_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨ha, hb⟩ h

/-- At `t = 0`, `padicHypergeom p a b 0 = 0` because every character vanishes at `0`. -/
@[simp]
theorem padicHypergeom_zero_right (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (a b : Fin n → ℚ) : padicHypergeom p a b 0 = 0 := by
  rw [padicHypergeom_def]
  split_ifs with h
  · have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    have hz : ∀ j : ℕ, (((PadicInt.teichmullerMulChar p)⁻¹ ^ j) (0 : ZMod p)) = 0 :=
      fun j ↦ ((PadicInt.teichmullerMulChar p)⁻¹ ^ j).map_zero
    simp_rw [hz, PadicInt.coe_zero, mul_zero, zero_mul]
    simp
  · rfl

/-- Two parameter tuples with the same fractional parts define the same `padicHypergeom`. -/
theorem padicHypergeom_congr {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    {a₁ a₂ b₁ b₂ : Fin n → ℚ}
    (ha : ∀ k, Int.fract (a₁ k) = Int.fract (a₂ k))
    (hb : ∀ k, Int.fract (b₁ k) = Int.fract (b₂ k))
    (t : ZMod p) :
    padicHypergeom p a₁ b₁ t = padicHypergeom p a₂ b₂ t := by
  have hden_eq : ∀ q₁ q₂ : ℚ, Int.fract q₁ = Int.fract q₂ →
      (¬ p ∣ q₁.den ↔ ¬ p ∣ q₂.den) := fun q₁ q₂ hfr ↦ by
    have hq : ∀ u v : ℚ, Int.fract u = Int.fract v → ¬ p ∣ u.den → ¬ p ∣ v.den := by
      intro u v huv hu
      have hvf := Int.fract_add_floor v
      have hv : v = Int.fract u + (⌊v⌋ : ℚ) := by linarith
      rw [hv]
      exact PadicInt.GrossKoblitz.not_dvd_den_add
        (PadicInt.GrossKoblitz.not_dvd_den_fract hu)
        (PadicInt.GrossKoblitz.not_dvd_den_intCast ⌊v⌋)
    exact ⟨hq q₁ q₂ hfr, hq q₂ q₁ hfr.symm⟩
  have hneg_fr : ∀ k, Int.fract (-b₁ k) = Int.fract (-b₂ k) := fun k ↦ by
    have h1 := Int.fract_add_floor (b₁ k)
    have h2 := Int.fract_add_floor (b₂ k)
    have heq : -b₁ k = -b₂ k + ((⌊b₂ k⌋ - ⌊b₁ k⌋ : ℤ) : ℚ) := by
      rw [hb k] at h1; push_cast; linarith
    rw [heq, Int.fract_add_intCast]
  have hcond : ((∀ k, ¬ p ∣ (a₁ k).den) ∧ (∀ k, ¬ p ∣ (b₁ k).den)) ↔
      ((∀ k, ¬ p ∣ (a₂ k).den) ∧ (∀ k, ¬ p ∣ (b₂ k).den)) :=
    and_congr (forall_congr' fun k ↦ hden_eq _ _ (ha k))
      (forall_congr' fun k ↦ hden_eq _ _ (hb k))
  by_cases h₁ : (∀ k, ¬ p ∣ (a₁ k).den) ∧ (∀ k, ¬ p ∣ (b₁ k).den)
  · have h₂ := hcond.mp h₁
    rw [padicHypergeom_eq_of_not_dvd h₁.1 h₁.2, padicHypergeom_eq_of_not_dvd h₂.1 h₂.2]
    congr 2; ext j; congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have ha_sh : Int.fract (a₁ k - (j : ℚ) / ((p : ℚ) - 1)) =
        Int.fract (a₂ k - (j : ℚ) / ((p : ℚ) - 1)) := by
      have h1 := Int.fract_add_floor (a₁ k)
      have h2 := Int.fract_add_floor (a₂ k)
      have heq : a₁ k - (j : ℚ) / ((p : ℚ) - 1) =
          (a₂ k - (j : ℚ) / ((p : ℚ) - 1)) + ((⌊a₁ k⌋ - ⌊a₂ k⌋ : ℤ) : ℚ) := by
        rw [ha k] at h1; push_cast; linarith
      rw [heq, Int.fract_add_intCast]
    have hb_sh : Int.fract (-b₁ k + (j : ℚ) / ((p : ℚ) - 1)) =
        Int.fract (-b₂ k + (j : ℚ) / ((p : ℚ) - 1)) := by
      have h1 := Int.fract_add_floor (-b₁ k)
      have h2 := Int.fract_add_floor (-b₂ k)
      have heq : -b₁ k + (j : ℚ) / ((p : ℚ) - 1) =
          (-b₂ k + (j : ℚ) / ((p : ℚ) - 1)) + ((⌊-b₁ k⌋ - ⌊-b₂ k⌋ : ℤ) : ℚ) := by
        rw [hneg_fr k] at h1; push_cast; linarith
      rw [heq, Int.fract_add_intCast]
    have hexp : -(⌊Int.fract (a₁ k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
          ⌊Int.fract (-b₁ k) + (j : ℚ) / ((p : ℚ) - 1)⌋) =
        -(⌊Int.fract (a₂ k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
          ⌊Int.fract (-b₂ k) + (j : ℚ) / ((p : ℚ) - 1)⌋) := by
      rw [ha k, hneg_fr k]
    have ho1 : PadicInt.GrossKoblitz.ofRat (Int.fract (a₁ k))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (h₁.1 k)) =
        PadicInt.GrossKoblitz.ofRat (Int.fract (a₂ k))
          (PadicInt.GrossKoblitz.not_dvd_den_fract (h₂.1 k)) :=
      PadicInt.GrossKoblitz.ofRat_inj.mpr (ha k)
    have ho2 : PadicInt.GrossKoblitz.ofRat (Int.fract (-b₁ k))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_neg (h₁.2 k))) =
        PadicInt.GrossKoblitz.ofRat (Int.fract (-b₂ k))
          (PadicInt.GrossKoblitz.not_dvd_den_fract
            (PadicInt.GrossKoblitz.not_dvd_den_neg (h₂.2 k))) :=
      PadicInt.GrossKoblitz.ofRat_inj.mpr (hneg_fr k)
    have ho3 : PadicInt.GrossKoblitz.ofRat (Int.fract (a₁ k - (j : ℚ) / ((p : ℚ) - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_sub (h₁.1 k)
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast j)))) =
        PadicInt.GrossKoblitz.ofRat (Int.fract (a₂ k - (j : ℚ) / ((p : ℚ) - 1)))
          (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_sub (h₂.1 k)
            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
              (PadicInt.GrossKoblitz.not_dvd_den_natCast j)))) :=
      PadicInt.GrossKoblitz.ofRat_inj.mpr ha_sh
    have ho4 : PadicInt.GrossKoblitz.ofRat (Int.fract (-b₁ k + (j : ℚ) / ((p : ℚ) - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_add
          (PadicInt.GrossKoblitz.not_dvd_den_neg (h₁.2 k))
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_natCast j)))) =
        PadicInt.GrossKoblitz.ofRat (Int.fract (-b₂ k + (j : ℚ) / ((p : ℚ) - 1)))
          (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_add
            (PadicInt.GrossKoblitz.not_dvd_den_neg (h₂.2 k))
            (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
              (PadicInt.GrossKoblitz.not_dvd_den_natCast j)))) :=
      PadicInt.GrossKoblitz.ofRat_inj.mpr hb_sh
    rw [hexp, ho1, ho2, ho3, ho4]
  · have h₂ : ¬ ((∀ k, ¬ p ∣ (a₂ k).den) ∧ (∀ k, ¬ p ∣ (b₂ k).den)) := fun h ↦ h₁ (hcond.mpr h)
    rw [padicHypergeom_def, padicHypergeom_def,
      dite_eq_right_iff.mpr (fun h ↦ absurd h h₁),
      dite_eq_right_iff.mpr (fun h ↦ absurd h h₂)]

/-- Permuting numerator and denominator parameter tuples separately leaves `padicHypergeom`
invariant. -/
theorem padicHypergeom_perm {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (e₁ e₂ : Equiv.Perm (Fin n)) (a b : Fin n → ℚ) (t : ZMod p) :
    padicHypergeom p (a ∘ e₁) (b ∘ e₂) t = padicHypergeom p a b t := by
  have hcond : ((∀ k, ¬ p ∣ ((a ∘ e₁) k).den) ∧ (∀ k, ¬ p ∣ ((b ∘ e₂) k).den)) ↔
      ((∀ k, ¬ p ∣ (a k).den) ∧ (∀ k, ¬ p ∣ (b k).den)) :=
    and_congr ⟨fun h k ↦ by simpa using h (e₁.symm k), fun h k ↦ h (e₁ k)⟩
      ⟨fun h k ↦ by simpa using h (e₂.symm k), fun h k ↦ h (e₂ k)⟩
  by_cases h₁ : (∀ k, ¬ p ∣ ((a ∘ e₁) k).den) ∧ (∀ k, ¬ p ∣ ((b ∘ e₂) k).den)
  · have h₂ := hcond.mp h₁
    rw [padicHypergeom_eq_of_not_dvd h₁.1 h₁.2, padicHypergeom_eq_of_not_dvd h₂.1 h₂.2]
    congr 2; ext j; congr 1
    have hp1 : ∀ (f : Fin n → ℚ_[p]), ∏ k, f (e₁ k) = ∏ k, f k :=
      fun f ↦ Fintype.prod_equiv e₁ _ f fun _ ↦ rfl
    have hp2 : ∀ (f : Fin n → ℚ_[p]), ∏ k, f (e₂ k) = ∏ k, f k :=
      fun f ↦ Fintype.prod_equiv e₂ _ f fun _ ↦ rfl
    have hsplit : ∀ k : Fin n,
        (-(p : ℚ_[p])) ^ (-(⌊Int.fract (a k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
            ⌊Int.fract (-b k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) =
          (-(p : ℚ_[p])) ^ (-⌊Int.fract (a k) - (j : ℚ) / ((p : ℚ) - 1)⌋) *
            (-(p : ℚ_[p])) ^ (-⌊Int.fract (-b k) + (j : ℚ) / ((p : ℚ) - 1)⌋) := by
      intro k
      have hne : (-(p : ℚ_[p])) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [← zpow_add₀ hne]; congr 1; ring
    have hsplit' : ∀ k : Fin n,
        (-(p : ℚ_[p])) ^ (-(⌊Int.fract ((a ∘ e₁) k) - (j : ℚ) / ((p : ℚ) - 1)⌋ +
            ⌊Int.fract (-(b ∘ e₂) k) + (j : ℚ) / ((p : ℚ) - 1)⌋)) =
          (-(p : ℚ_[p])) ^ (-⌊Int.fract (a (e₁ k)) - (j : ℚ) / ((p : ℚ) - 1)⌋) *
            (-(p : ℚ_[p])) ^ (-⌊Int.fract (-b (e₂ k)) + (j : ℚ) / ((p : ℚ) - 1)⌋) := by
      intro k
      have hne : (-(p : ℚ_[p])) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      simp only [Function.comp_apply]
      rw [← zpow_add₀ hne]; congr 1; ring
    simp_rw [hsplit, hsplit', mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    have ha1 := hp1 (fun k ↦ (-(p : ℚ_[p])) ^ (-⌊Int.fract (a k) - (j : ℚ) / ((p : ℚ) - 1)⌋))
    have ha2 := hp1 (fun k ↦ ((PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
      (Int.fract (a k - (j : ℚ) / ((p : ℚ) - 1)))
      (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_sub (h₂.1 k)
        (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
          (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) : ℤ_[p]) : ℚ_[p]))
    have ha3 := hp1 (fun k ↦ ((PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
      (Int.fract (a k)) (PadicInt.GrossKoblitz.not_dvd_den_fract (h₂.1 k))) : ℤ_[p]) : ℚ_[p]))
    have hb1 := hp2 (fun k ↦ (-(p : ℚ_[p])) ^ (-⌊Int.fract (-b k) + (j : ℚ) / ((p : ℚ) - 1)⌋))
    have hb2 := hp2 (fun k ↦ ((PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
      (Int.fract (-b k + (j : ℚ) / ((p : ℚ) - 1)))
      (PadicInt.GrossKoblitz.not_dvd_den_fract (PadicInt.GrossKoblitz.not_dvd_den_add
        (PadicInt.GrossKoblitz.not_dvd_den_neg (h₂.2 k))
        (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
          (PadicInt.GrossKoblitz.not_dvd_den_natCast j))))) : ℤ_[p]) : ℚ_[p]))
    have hb3 := hp2 (fun k ↦ ((PadicInt.moritaGamma (PadicInt.GrossKoblitz.ofRat
      (Int.fract (-b k)) (PadicInt.GrossKoblitz.not_dvd_den_fract
        (PadicInt.GrossKoblitz.not_dvd_den_neg (h₂.2 k)))) : ℤ_[p]) : ℚ_[p]))
    dsimp only [Function.comp_def] at ha1 ha2 ha3 hb1 hb2 hb3 ⊢
    rw [ha1, ha2, ha3, hb1, hb2, hb3]
  · have h₂ : ¬ ((∀ k, ¬ p ∣ (a k).den) ∧ (∀ k, ¬ p ∣ (b k).den)) := fun h ↦ h₁ (hcond.mpr h)
    rw [padicHypergeom_def, padicHypergeom_def,
      dite_eq_right_iff.mpr (fun h ↦ absurd h h₁),
      dite_eq_right_iff.mpr (fun h ↦ absurd h h₂)]

/-- First hypergeometric family `{_nG_n}(t)` from Section 1:
parameters `(2k + 1) / (2n)` over `k / n` (`0 ≤ k < n`). -/
noncomputable def padicG (n p : ℕ) [Fact p.Prime] (t : ZMod p) : ℚ_[p] :=
  padicHypergeom p
    (fun k : Fin n ↦ ((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ))))
    (fun k : Fin n ↦ ((k : ℚ) / (n : ℚ))) t

/-- Definitional equation for `padicG`. -/
theorem padicG_def (n p : ℕ) [Fact p.Prime] (t : ZMod p) :
    padicG n p t =
      padicHypergeom p
        (fun k : Fin n ↦ ((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ))))
        (fun k : Fin n ↦ ((k : ℚ) / (n : ℚ))) t := by
  rfl

/-- At `t = 0`, `padicG n p 0 = 0`. -/
@[simp]
theorem padicG_zero_right (n p : ℕ) [Fact p.Prime] : padicG n p 0 = 0 :=
  padicHypergeom_zero_right p _ _

/-- Second hypergeometric family `{_n\widetilde{G}_n}(t)` from Section 1:
parameters `1/2, 1/(2(n-1)), 3/(2(n-1)), ..., (2n-3)/(2(n-1))` over `0, 1/n, ..., (n-1)/n`. -/
noncomputable def padicGTilde (n p : ℕ) [Fact p.Prime] (t : ZMod p) : ℚ_[p] :=
  padicHypergeom p
    (fun k : Fin n ↦
      if (k : ℕ) = 0 then (1 / 2 : ℚ)
      else (((2 * ((k : ℕ) - 1) + 1 : ℕ) : ℚ) / (2 * ((n - 1 : ℕ) : ℚ))))
    (fun k : Fin n ↦ ((k : ℚ) / (n : ℚ))) t

/-- Definitional equation for `padicGTilde`. -/
theorem padicGTilde_def (n p : ℕ) [Fact p.Prime] (t : ZMod p) :
    padicGTilde n p t =
      padicHypergeom p
        (fun k : Fin n ↦
          if (k : ℕ) = 0 then (1 / 2 : ℚ)
          else (((2 * ((k : ℕ) - 1) + 1 : ℕ) : ℚ) / (2 * ((n - 1 : ℕ) : ℚ))))
        (fun k : Fin n ↦ ((k : ℚ) / (n : ℚ))) t := by
  rfl

/-- At `t = 0`, `padicGTilde n p 0 = 0`. -/
@[simp]
theorem padicGTilde_zero_right (n p : ℕ) [Fact p.Prime] : padicGTilde n p 0 = 0 :=
  padicHypergeom_zero_right p _ _

/-- Denominator non-divisibility for the `padicG` parameter tuples when `p ≠ 2` and `¬ p ∣ n`. -/
lemma padicG_not_dvd_den {n p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hn : ¬ p ∣ n) :
    (∀ k : Fin n, ¬ p ∣ (((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ))).den)) ∧
      (∀ k : Fin n, ¬ p ∣ (((k : ℚ) / (n : ℚ)).den)) := by
  have h2 : ¬ p ∣ 2 := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  have h2n : ¬ p ∣ 2 * n := fun hd ↦ (hp.out.dvd_mul.mp hd).elim h2 hn
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hq := PadicInt.GrossKoblitz.not_dvd_den_div_natCast
      (PadicInt.GrossKoblitz.not_dvd_den_natCast (2 * (k : ℕ) + 1)) h2n
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hq
  · exact PadicInt.GrossKoblitz.not_dvd_den_div_natCast
      (PadicInt.GrossKoblitz.not_dvd_den_natCast k) hn

/-- Denominator non-divisibility for the `padicGTilde` parameter tuples when `p ≠ 2`,
`¬ p ∣ n`, and `¬ p ∣ n - 1`. -/
lemma padicGTilde_not_dvd_den {n p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hn : ¬ p ∣ n) (hn1 : ¬ p ∣ n - 1) :
    (∀ k : Fin n, ¬ p ∣ (if (k : ℕ) = 0 then (1 / 2 : ℚ)
        else (((2 * ((k : ℕ) - 1) + 1 : ℕ) : ℚ) / (2 * ((n - 1 : ℕ) : ℚ)))).den) ∧
      (∀ k : Fin n, ¬ p ∣ (((k : ℚ) / (n : ℚ)).den)) := by
  have h2 : ¬ p ∣ 2 := fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  have h2n1 : ¬ p ∣ 2 * (n - 1) := fun hd ↦ (hp.out.dvd_mul.mp hd).elim h2 hn1
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · split_ifs
    · simpa using PadicInt.GrossKoblitz.not_dvd_den_div_natCast
        (PadicInt.GrossKoblitz.not_dvd_den_natCast 1) h2
    · have hq := PadicInt.GrossKoblitz.not_dvd_den_div_natCast
        (PadicInt.GrossKoblitz.not_dvd_den_natCast (2 * ((k : ℕ) - 1) + 1)) h2n1
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hq
  · exact PadicInt.GrossKoblitz.not_dvd_den_div_natCast
      (PadicInt.GrossKoblitz.not_dvd_den_natCast k) hn

/-- Auxiliary polynomial `f_t(y) = y^n - y^(n-1) + ((n-1)^(n-1) * t) / n^n` over `ZMod p`
(Theorem 3.1). -/
noncomputable def polyFTilde (n p : ℕ) [Fact p.Prime] (t : ZMod p) : (ZMod p)[X] :=
  X ^ n - X ^ (n - 1) +
    Polynomial.C ((((n - 1 : ZMod p)) ^ (n - 1) * t) / (n : ZMod p) ^ n)

/-- Definitional equation for `polyFTilde`. -/
theorem polyFTilde_def (n p : ℕ) [Fact p.Prime] (t : ZMod p) :
    polyFTilde n p t =
      X ^ n - X ^ (n - 1) +
        Polynomial.C ((((n - 1 : ZMod p)) ^ (n - 1) * t) / (n : ZMod p) ^ n) := by
  rfl

/-- Evaluation of `polyFTilde n p t` at `a : ZMod p`. -/
@[simp]
theorem polyFTilde_eval (n p : ℕ) [Fact p.Prime] (t a : ZMod p) :
    (polyFTilde n p t).eval a =
      a ^ n - a ^ (n - 1) + (((n - 1 : ZMod p)) ^ (n - 1) * t) / (n : ZMod p) ^ n := by
  rw [polyFTilde_def]
  simp

/-- At `n = 3` and prime `p > 3`, `polyFTilde 3 p t` vanishes at `a` iff
`27 * a ^ 3 - 27 * a ^ 2 + 4 * t = 0` in `ZMod p`. -/
theorem polyFTilde_three_eval_eq_zero_iff {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    (t a : ZMod p) :
    (polyFTilde 3 p t).eval a = 0 ↔
      (27 : ZMod p) * a ^ 3 - 27 * a ^ 2 + 4 * t = 0 := by
  have h27 : (27 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 27 := (ZMod.natCast_eq_zero_iff 27 p).mp h0
    have hp3' : p ∣ 3 := hp.out.dvd_of_dvd_pow (show p ∣ 3 ^ 3 from hd)
    have := Nat.le_of_dvd (by omega) hp3'
    omega
  rw [polyFTilde_eval]
  have h3 : (((3 : ℕ) : ZMod p) - 1) ^ 2 = (4 : ZMod p) := by norm_num
  have h27' : ((3 : ℕ) : ZMod p) ^ 3 = (27 : ZMod p) := by norm_num
  rw [show (3 - 1 : ℕ) = 2 from rfl, h3, h27']
  constructor <;> intro h
  · field_simp [h27] at h
    linear_combination h
  · field_simp [h27]
    linear_combination h

/-- Integer factor `\beta_n(t)` in Theorem 3.1 / Proposition 5.3:
`1` if `n` is odd, and `1 - (p - 1) * φ((1 - n) * t)` if `n` is even. -/
noncomputable def betaFactor (n p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  if Even n then 1 - ((p - 1 : ℕ) : ℤ) * quadraticChar (ZMod p) ((1 - (n : ZMod p)) * t)
  else 1

/-- Definitional equation for `betaFactor`. -/
theorem betaFactor_def (n p : ℕ) [Fact p.Prime] (t : ZMod p) :
    betaFactor n p t =
      if Even n then 1 - ((p - 1 : ℕ) : ℤ) * quadraticChar (ZMod p) ((1 - (n : ZMod p)) * t)
      else 1 := by
  rfl

/-- `betaFactor` when `n` is odd. -/
@[simp]
theorem betaFactor_of_odd {n p : ℕ} [Fact p.Prime] (hn : Odd n) (t : ZMod p) :
    betaFactor n p t = 1 := by
  rw [betaFactor_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)

/-- `betaFactor` when `n` is even. -/
@[simp]
theorem betaFactor_of_even {n p : ℕ} [Fact p.Prime] (hn : Even n) (t : ZMod p) :
    betaFactor n p t =
      1 - ((p - 1 : ℕ) : ℤ) * quadraticChar (ZMod p) ((1 - (n : ZMod p)) * t) := by
  rw [betaFactor_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

/-- Constant `\alpha = 4 * (1 - n)^(n - 1) / n^n` in `ZMod p` (Propositions 5.3 and 5.4). -/
noncomputable def alphaConst (n p : ℕ) [Fact p.Prime] : ZMod p :=
  (4 * (1 - (n : ZMod p)) ^ (n - 1)) / (n : ZMod p) ^ n

/-- Definitional equation for `alphaConst`. -/
theorem alphaConst_def (n p : ℕ) [Fact p.Prime] :
    alphaConst n p = (4 * (1 - (n : ZMod p)) ^ (n - 1)) / (n : ZMod p) ^ n := by
  rfl

/-- `alphaConst n p ≠ 0` whenever `p` is an odd prime with `¬ p ∣ n`, `¬ p ∣ n - 1`, and `1 ≤ n`. -/
theorem alphaConst_ne_zero {n p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hn1 : 1 ≤ n)
    (hn : ¬ p ∣ n) (hn' : ¬ p ∣ n - 1) : alphaConst n p ≠ 0 := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
    have hp2' : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hp2')
  have hn0 : (n : ZMod p) ≠ 0 := fun h0 ↦ hn ((ZMod.natCast_eq_zero_iff n p).mp h0)
  have h1n0 : (1 - (n : ZMod p)) ≠ 0 := by
    intro h0
    have hEq : ((n - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; linear_combination -h0
    exact hn' ((ZMod.natCast_eq_zero_iff (n - 1) p).mp hEq)
  rw [alphaConst_def]
  exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero _ h1n0)) (pow_ne_zero _ hn0)

/-- Trivial-character indicator `\delta(\chi)` (Section 4): `1` if `\chi = 1`, else `0`. -/
noncomputable def deltaIndicator {M R : Type*} [CommMonoid M] [CommRing R]
    (χ : MulChar M R) : R := by
  classical exact if χ = 1 then 1 else 0

/-- Definitional equation for `deltaIndicator`. -/
theorem deltaIndicator_def {M R : Type*} [CommMonoid M] [CommRing R]
    [DecidableEq (MulChar M R)] (χ : MulChar M R) :
    deltaIndicator χ = if χ = 1 then (1 : R) else 0 := by
  classical
  dsimp [deltaIndicator]
  congr 1

/-- Value of `deltaIndicator` on the trivial character. -/
@[simp]
theorem deltaIndicator_one {M R : Type*} [CommMonoid M] [CommRing R] :
    deltaIndicator (1 : MulChar M R) = 1 := by
  classical
  dsimp [deltaIndicator]
  simp

/-- Value of `deltaIndicator` on a nontrivial character. -/
@[simp]
theorem deltaIndicator_of_ne_one {M R : Type*} [CommMonoid M] [CommRing R]
    {χ : MulChar M R} (hχ : χ ≠ 1) : deltaIndicator χ = 0 := by
  classical
  dsimp [deltaIndicator]
  simp [hχ]

/-- Greene's finite-field binomial coefficient `\binom{\chi}{\psi} = (\psi(-1) / p) J(\chi, \psi⁻¹)`
from eq. `(4.5)` of Section 4. -/
noncomputable def greeneBinom {F R : Type*} [Field F] [Fintype F] [Field R]
    (χ ψ : MulChar F R) : R :=
  ψ (-1) / (Fintype.card F : R) * jacobiSum χ ψ⁻¹

/-- Definitional equation for `greeneBinom`. -/
theorem greeneBinom_def {F R : Type*} [Field F] [Fintype F] [Field R]
    (χ ψ : MulChar F R) :
    greeneBinom χ ψ = ψ (-1) / (Fintype.card F : R) * jacobiSum χ ψ⁻¹ := by
  rfl

/-- Character sum `B_n(t)` over `ℂ_[p]` from Propositions 5.1 and 5.2:
`∑ χ, g(φ χ^n) * g(χ⁻¹ ^ n) * χ⁻¹((-1)^n * t)`. -/
noncomputable def charSumB (n p : ℕ) [Fact p.Prime] (ζ : ℂ_[p]) (t : ZMod p) : ℂ_[p] := by
  classical
  let : Fintype (MulChar (ZMod p) ℂ_[p]) := Fintype.ofFinite _
  let φ : MulChar (ZMod p) ℂ_[p] :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p])
  exact if hζ : IsPrimitiveRoot ζ p then
    ∑ χ : MulChar (ZMod p) ℂ_[p],
      gaussSum (φ * χ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum (χ⁻¹ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) *
        χ⁻¹ ((-1 : ZMod p) ^ n * t)
  else 0

/-- Definitional equation for `charSumB` when `IsPrimitiveRoot ζ p`. -/
theorem charSumB_def {n p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    [inst : Fintype (MulChar (ZMod p) ℂ_[p])] (t : ZMod p) :
    charSumB n p ζ t =
      ∑ χ : MulChar (ZMod p) ℂ_[p],
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) * χ ^ n)
            (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum (χ⁻¹ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) *
          χ⁻¹ ((-1 : ZMod p) ^ n * t) := by
  classical
  dsimp only [charSumB]
  split_ifs with h'
  · rw [Subsingleton.elim (Fintype.ofFinite (MulChar (ZMod p) ℂ_[p])) inst]
  · exact absurd hζ h'

/-- Character sum `A_n(t)` over `ℂ_[p]` from Propositions 5.3 and 5.4:
`∑ χ, g(φ χ^(n-1)) * g(χ⁻¹ ^ n) * g(χ⁻¹) * g(χ^2) * χ⁻¹(α * t)`. -/
noncomputable def charSumA (n p : ℕ) [Fact p.Prime] (ζ : ℂ_[p]) (t : ZMod p) : ℂ_[p] := by
  classical
  let : Fintype (MulChar (ZMod p) ℂ_[p]) := Fintype.ofFinite _
  exact if hζ : IsPrimitiveRoot ζ p then
    ∑ χ : MulChar (ZMod p) ℂ_[p],
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) * χ ^ (n - 1))
          (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum (χ⁻¹ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum χ⁻¹ (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum (χ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) *
        χ⁻¹ (alphaConst n p * t)
  else 0

/-- Definitional equation for `charSumA` when `IsPrimitiveRoot ζ p`. -/
theorem charSumA_def {n p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    [inst : Fintype (MulChar (ZMod p) ℂ_[p])] (t : ZMod p) :
    charSumA n p ζ t =
      ∑ χ : MulChar (ZMod p) ℂ_[p],
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) * χ ^ (n - 1))
            (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum (χ⁻¹ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum χ⁻¹ (AddChar.zmodChar p hζ.pow_eq_one) *
          gaussSum (χ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) *
          χ⁻¹ (alphaConst n p * t) := by
  classical
  dsimp only [charSumA]
  split_ifs with h'
  · rw [Subsingleton.elim (Fintype.ofFinite (MulChar (ZMod p) ℂ_[p])) inst]
  · exact absurd hζ h'

end CoreDefs

end

end Papers.arxiv_2012_11173
