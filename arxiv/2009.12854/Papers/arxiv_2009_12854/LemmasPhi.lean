module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Auxiliary Uniqueness Polynomial `\Phi`: Disproof and Repaired Root Structure

Formalizes the disproof without `\gcd(n, m) = 1` and the repaired root-multiplicity theorem
for Lemma 2.11 (`\label{2.11}`, `main.tex:253-255`,
`arXiv:2009.12854v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2009_12854.phiPoly`
* `Papers.arxiv_2009_12854.lemma_2_11_disproof`
* `Papers.arxiv_2009_12854.lemma_2_11_literal_false`
* `Papers.arxiv_2009_12854.lemma_2_11_repaired`

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 253--255: disproof without `\gcd(n, m) = 1` and repaired proof.

## Formalization Notes

* Lemma 2.11 omits `\gcd(n, m) = 1`, without which `(m, n, A, B) = (2, 6, 4, 3)` yields a
  root `-1 \ne 1` of multiplicity `4` (`lemma_2_11_disproof`, `lemma_2_11_literal_false`).
  Adding `Nat.Coprime n m` repairs the statement (`lemma_2_11_repaired`).
-/

public section

namespace Papers.arxiv_2009_12854

open Polynomial

/-- Auxiliary uniqueness polynomial
`\Phi(h) = A (h^n - 1)(h^(n - 2m) - 1) - B (h^(n - m) - 1)^2`. -/
noncomputable def phiPoly (A B : ℂ) (n m : ℕ) : Polynomial ℂ :=
  C A * (X ^ n - 1) * (X ^ (n - 2 * m) - 1) - C B * (X ^ (n - m) - 1) ^ 2

/-- Definitional formula for `phiPoly`. -/
theorem phiPoly_def (A B : ℂ) (n m : ℕ) :
    phiPoly A B n m =
      C A * (X ^ n - 1) * (X ^ (n - 2 * m) - 1) - C B * (X ^ (n - m) - 1) ^ 2 := by
  unfold phiPoly; rfl

/-- Pointwise evaluation of `phiPoly`. -/
@[simp]
theorem phiPoly_eval (A B : ℂ) (n m : ℕ) (z : ℂ) :
    (phiPoly A B n m).eval z =
      A * (z ^ n - 1) * (z ^ (n - 2 * m) - 1) - B * (z ^ (n - m) - 1) ^ 2 := by
  simp [phiPoly_def]

private noncomputable def phiBase (n m : ℕ) : Polynomial ℂ :=
  C (((n : ℂ) - m) ^ 2) * (X ^ n - 1) * (X ^ (n - 2 * m) - 1) -
    C ((n : ℂ) * ((n : ℂ) - 2 * m)) * (X ^ (n - m) - 1) ^ 2

/-- Counterexample without `\gcd(n, m) = 1`: `(m, n, A, B) = (2, 6, 4, 3)` satisfies all
parameter hypotheses while `-1 ≠ 1` is a root of multiplicity `4`. -/
theorem lemma_2_11_disproof :
    1 ≤ (2 : ℕ) ∧ 2 * (2 : ℕ) < (6 : ℕ) ∧ (4 : ℂ) ≠ 0 ∧ (3 : ℂ) ≠ 0 ∧
      (4 : ℂ) / 3 = ((6 : ℂ) - 2) ^ 2 / (6 * (6 - 2 * 2)) ∧
      (phiPoly 4 3 6 2).IsRoot (-1) ∧ (-1 : ℂ) ≠ 1 ∧
      (phiPoly 4 3 6 2).rootMultiplicity (-1) = 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [IsRoot]; norm_num, by norm_num, ?_⟩
  have hfac : phiPoly 4 3 6 2 = (X - C 1) ^ 4 * (X - C (-1)) ^ 4 := by
    rw [phiPoly_def, show (6 : ℕ) - 2 * 2 = 2 from rfl, show (6 : ℕ) - 2 = 4 from rfl]
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hfac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (X_sub_C_ne_zero 1))
      (pow_ne_zero 4 (X_sub_C_ne_zero (-1)))),
    rootMultiplicity_eq_zero (by simp [IsRoot]; norm_num), rootMultiplicity_X_sub_C_pow, zero_add]

/-- Universal negation of the root-simplicity claim for `phiPoly` without `\gcd(n, m) = 1`. -/
theorem lemma_2_11_literal_false :
    ¬ (∀ (A B : ℂ) (n m : ℕ), 1 ≤ m → 2 * m < n → A ≠ 0 → B ≠ 0 →
      A / B = ((n : ℂ) - m) ^ 2 / (n * (n - 2 * m)) →
      (phiPoly A B n m).natDegree = 2 * n - 2 * m ∧
        (phiPoly A B n m).rootMultiplicity 1 = 4 ∧
        ∀ r : ℂ, (phiPoly A B n m).IsRoot r → r ≠ 1 →
          (phiPoly A B n m).rootMultiplicity r = 1) := by
  intro h; obtain ⟨hm, hn, hA, hB, hAB, hroot, hne, _⟩ := lemma_2_11_disproof
  have := (h 4 3 6 2 hm hn hA hB hAB).2.2 (-1) hroot hne; omega

private lemma nat_cast_sub_ne_zero {a b : ℕ} (h : b < a) : (a : ℂ) - b ≠ 0 := by
  simpa [Nat.cast_sub h.le] using (Nat.cast_ne_zero.mpr (by omega) : ((a - b : ℕ) : ℂ) ≠ 0)

private lemma phiPoly_eq_C_mul_phiBase {A B : ℂ} {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m < n)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A / B = ((n : ℂ) - m) ^ 2 / (n * (n - 2 * m))) :
    ∃ c : ℂ, c ≠ 0 ∧ phiPoly A B n m = C c * phiBase n m := by
  have hnm0 := nat_cast_sub_ne_zero (by omega : m < n)
  have hnm20 : (n : ℂ) - 2 * m ≠ 0 := by simpa [Nat.cast_mul] using nat_cast_sub_ne_zero hn
  let c := A / ((n : ℂ) - m) ^ 2
  have hcross := (div_eq_div_iff hB (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hnm20)).mp hAB
  refine ⟨c, div_ne_zero hA (pow_ne_zero 2 hnm0), ?_⟩
  rw [phiPoly_def, phiBase,
    show A = c * ((n : ℂ) - m) ^ 2 from (div_mul_cancel₀ A (pow_ne_zero 2 hnm0)).symm,
    show B = c * ((n : ℂ) * ((n : ℂ) - 2 * m)) from by
      dsimp [c]; rw [div_mul_eq_mul_div, hcross]; field_simp [pow_ne_zero 2 hnm0],
    map_mul, map_mul]; ring

private lemma natDegree_phiBase {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m < n) :
    (phiBase n m).natDegree = 2 * n - 2 * m ∧ phiBase n m ≠ 0 := by
  let deg := 2 * n - 2 * m
  let a₁ : ℂ[X] := C (((n : ℂ) - m) ^ 2); let b₁ : ℂ[X] := C ((n : ℂ) * ((n : ℂ) - 2 * m))
  let rem : ℂ[X] := -(a₁ * X ^ n) - a₁ * X ^ (n - 2 * m) + C 2 * b₁ * X ^ (n - m) + C ((m : ℂ) ^ 2)
  have hdecomp : phiBase n m = C ((m : ℂ) ^ 2) * X ^ deg + rem := by
    have hx1 : (X : ℂ[X]) ^ n * X ^ (n - 2 * m) = X ^ deg := by
      rw [← pow_add, show n + (n - 2 * m) = deg by omega]
    have hx2 : ((X : ℂ[X]) ^ (n - m)) ^ 2 = X ^ deg := by
      rw [← pow_mul, mul_comm (n - m) 2, show 2 * (n - m) = deg by omega]
    have hcm : a₁ - b₁ = C ((m : ℂ) ^ 2) := by dsimp [a₁, b₁]; rw [← map_sub]; congr 1; ring
    rw [phiBase]; change a₁ * (X ^ n - 1) * (X ^ (n - 2 * m) - 1) - b₁ * (X ^ (n - m) - 1) ^ 2 = _
    calc a₁ * (X ^ n - 1) * (X ^ (n - 2 * m) - 1) - b₁ * (X ^ (n - m) - 1) ^ 2
        = (a₁ - b₁) * (X ^ n * X ^ (n - 2 * m)) + (-(a₁ * X ^ n) - a₁ * X ^ (n - 2 * m) +
            C 2 * b₁ * X ^ (n - m) + (a₁ - b₁)) -
            b₁ * (((X ^ (n - m)) ^ 2) - X ^ n * X ^ (n - 2 * m)) := by simp only [map_ofNat]; ring
      _ = C ((m : ℂ) ^ 2) * X ^ deg + rem := by rw [hx1, hx2, hcm, sub_self, mul_zero, sub_zero]
  have hlead :=
    natDegree_C_mul_X_pow deg ((m : ℂ) ^ 2) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  have hrem_deg : rem.natDegree < deg := (natDegree_add_le _ _).trans_lt (max_lt
    ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_sub_le _ _).trans_lt (max_lt
      (by rw [natDegree_neg]; exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))
      ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))))
    (by rw [← map_mul]; exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))))
    (by simpa using (show 0 < deg by omega)))
  have hdeg_eq : (phiBase n m).natDegree = deg := by
    rw [hdecomp,
      natDegree_add_eq_left_of_natDegree_lt (by simpa only [hlead] using hrem_deg), hlead]
  exact ⟨hdeg_eq, fun h0 ↦ by rw [h0, natDegree_zero] at hdeg_eq; omega⟩

private lemma rootMultiplicity_one_phiBase {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m < n) :
    (phiBase n m).rootMultiplicity 1 = 4 := by
  have hne := (natDegree_phiBase hm hn).2
  let Q := (phiBase n m).comp (X + 1)
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hne <| by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.comp (X - 1)) h0
    dsimp only [Q] at h1; rw [Polynomial.comp_assoc, zero_comp] at h1; simpa [add_comp] using h1
  rw [show (phiBase n m).rootMultiplicity 1 = Q.rootMultiplicity 0 from by
    simpa [Q] using (rootMultiplicity_comp_C_mul_X_add_C (phiBase n m) 1 1 0 isUnit_one).symm]
  let p₁ : ℂ[X] := (X + 1) ^ n - 1; let p₂ : ℂ[X] := (X + 1) ^ (n - 2 * m) - 1
  let p₃ : ℂ[X] := (X + 1) ^ (n - m) - 1
  have hQ_eq : Q =
      C (((n : ℂ) - m) ^ 2) * (p₁ * p₂) - C ((n : ℂ) * ((n : ℂ) - 2 * m)) * (p₃ * p₃) := by
    simp only [Q, phiBase, p₁, p₂, p₃, sub_comp, mul_comp, C_comp, pow_comp, X_comp, one_comp,
      sq, mul_assoc]
  have hch2 : ∀ k : ℕ, ((k.choose 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [Nat.choose_succ_succ, ih]; ring
  have hch3 : ∀ k : ℕ, ((k.choose 3 : ℕ) : ℂ) =
      (k : ℂ) * ((k : ℂ) - 1) * ((k : ℂ) - 2) / 6 := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [Nat.choose_succ_succ, hch2 k, ih]; ring
  have hc_sub : ∀ (k : ℕ) (p : ℂ[X]), p = (X + 1) ^ k - 1 →
      p.coeff 0 = 0 ∧ p.coeff 1 = (k : ℂ) ∧ p.coeff 2 = (k : ℂ) * ((k : ℂ) - 1) / 2 ∧
      p.coeff 3 = (k : ℂ) * ((k : ℂ) - 1) * ((k : ℂ) - 2) / 6 := by
    rintro k p rfl
    refine ⟨by simp [coeff_X_add_one_pow], by simp [coeff_X_add_one_pow, coeff_one], ?_, ?_⟩ <;>
      simp only [coeff_sub, coeff_X_add_one_pow, coeff_one] <;> norm_num [hch2, hch3]
  have hc_prod : ∀ (A B : ℂ[X]), A.coeff 0 = 0 → B.coeff 0 = 0 →
      (A * B).coeff 0 = 0 ∧ (A * B).coeff 1 = 0 ∧ (A * B).coeff 2 = A.coeff 1 * B.coeff 1 ∧
      (A * B).coeff 3 = A.coeff 1 * B.coeff 2 + A.coeff 2 * B.coeff 1 ∧
      (A * B).coeff 4 = A.coeff 1 * B.coeff 3 + A.coeff 2 * B.coeff 2 + A.coeff 3 * B.coeff 1 := by
    intro A B hA0 hB0; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * B.coeff j)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA0, hB0]; ring
  obtain ⟨hp1_0, hp1_1, hp1_2, hp1_3⟩ := hc_sub n p₁ rfl
  obtain ⟨hp2_0, hp2_1, hp2_2, hp2_3⟩ := hc_sub (n - 2 * m) p₂ rfl
  obtain ⟨hp3_0, hp3_1, hp3_2, hp3_3⟩ := hc_sub (n - m) p₃ rfl
  rw [show ((n - 2 * m : ℕ) : ℂ) = (n : ℂ) - 2 * m by rw [Nat.cast_sub hn.le]; push_cast; rfl]
    at hp2_1 hp2_2 hp2_3
  rw [Nat.cast_sub (by omega : m ≤ n)] at hp3_1 hp3_2 hp3_3
  obtain ⟨hm0, hm1, hm2, hm3, hm4⟩ := hc_prod p₁ p₂ hp1_0 hp2_0
  obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := hc_prod p₃ p₃ hp3_0 hp3_0
  have hQ_c : ∀ d : ℕ, Q.coeff d = ((n : ℂ) - m) ^ 2 * (p₁ * p₂).coeff d -
      (n : ℂ) * ((n : ℂ) - 2 * m) * (p₃ * p₃).coeff d := fun d ↦ by
    rw [hQ_eq, coeff_sub, coeff_C_mul, coeff_C_mul]
  have hQ03 : ∀ d < 4, Q.coeff d = 0 := fun d hd ↦ by
    interval_cases d
    · simp [hQ_c, hm0, hs0]
    · simp [hQ_c, hm1, hs1]
    · simp [hQ_c, hm2, hs2, hp1_1, hp2_1, hp3_1]; ring
    · simp [hQ_c, hm3, hs3, hp1_1, hp2_1, hp3_1, hp1_2, hp2_2, hp3_2]; ring
  have hQ4_ne : Q.coeff 4 ≠ 0 := by
    rw [hQ_c, hm4, hs4, hp1_1, hp2_1, hp3_1, hp1_2, hp2_2, hp3_2, hp1_3, hp2_3, hp3_3,
      show ((n : ℂ) - m) ^ 2 * (n * ((n - 2 * m) * (n - 2 * m - 1) * (n - 2 * m - 2) / 6) +
        n * (n - 1) / 2 * ((n - 2 * m) * (n - 2 * m - 1) / 2) +
        n * (n - 1) * (n - 2) / 6 * (n - 2 * m)) -
        n * (n - 2 * m) * ((n - m) * ((n - m) * (n - m - 1) * (n - m - 2) / 6) +
        (n - m) * (n - m - 1) / 2 * ((n - m) * (n - m - 1) / 2) +
        (n - m) * (n - m - 1) * (n - m - 2) / 6 * (n - m)) =
        (m : ℂ) ^ 2 * n * ((n : ℂ) - m) ^ 2 * ((n : ℂ) - 2 * m) / 12 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero 2 (nat_cast_sub_ne_zero (by omega))))
      (by simpa [Nat.cast_mul] using nat_cast_sub_ne_zero hn)) (by norm_num)
  have hle4 : 4 ≤ Q.rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hQ_ne).mpr <| by simpa using X_pow_dvd_iff.mpr hQ03
  have hlt5 : Q.rootMultiplicity 0 < 5 := by
    by_contra! hge5
    exact hQ4_ne
      (X_pow_dvd_iff.mp (by simpa using (le_rootMultiplicity_iff hQ_ne).mp hge5) 4 (by norm_num))
  omega

private lemma phiBase_derivative_identity {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m < n) (r : ℂ) :
    r * (r ^ m) ^ 2 * (phiBase n m).derivative.eval r =
      ((n : ℂ) - m) * (r ^ n) *
        (((n : ℂ) - m) * ((n : ℂ) * (r ^ n - (r ^ m) ^ 2) + ((n : ℂ) - 2 * m) * (r ^ n - 1)) -
          2 * (n : ℂ) * ((n : ℂ) - 2 * m) * (r ^ n - r ^ m)) := by
  have hd : (phiBase n m).derivative =
      C (((n : ℂ) - m) ^ 2) * (C (n : ℂ) * X ^ (n - 1) * (X ^ (n - 2 * m) - 1) +
        (X ^ n - 1) * (C ((n - 2 * m : ℕ) : ℂ) * X ^ (n - 2 * m - 1))) -
      C ((n : ℂ) * ((n : ℂ) - 2 * m)) *
        (C 2 * (X ^ (n - m) - 1) * (C ((n - m : ℕ) : ℂ) * X ^ (n - m - 1))) := by
    rw [phiBase, derivative_sub, derivative_mul, derivative_C_mul, derivative_sub, derivative_sub,
      derivative_one, sub_zero, sub_zero, derivative_X_pow, derivative_X_pow, derivative_C_mul,
      derivative_pow, derivative_sub, derivative_one, sub_zero, derivative_X_pow]; push_cast; ring
  rw [hd]; simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  rw [show ((n - 2 * m : ℕ) : ℂ) = (n : ℂ) - 2 * m by rw [Nat.cast_sub hn.le]; push_cast; rfl,
    show ((n - m : ℕ) : ℂ) = (n : ℂ) - m by rw [Nat.cast_sub (by omega)]]
  have hr1 : r * r ^ (n - 1) = r ^ n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hr2 : r * (r ^ m) ^ 2 * r ^ (n - 2 * m - 1) = r ^ n := by
    rw [show r * (r ^ m) ^ 2 * r ^ (n - 2 * m - 1) = r ^ (2 * m) * (r ^ (n - 2 * m - 1) * r) by
        ring, ← pow_succ, Nat.sub_add_cancel (by omega), ← pow_add,
      show 2 * m + (n - 2 * m) = n by omega]
  have hr3 : r * (r ^ m) * r ^ (n - m - 1) = r ^ n := by
    rw [show r * r ^ m * r ^ (n - m - 1) = r ^ m * (r ^ (n - m - 1) * r) by ring, ← pow_succ,
      Nat.sub_add_cancel (by omega), ← pow_add, show m + (n - m) = n by omega]
  have h1 : (r ^ m) ^ 2 * r ^ (n - 2 * m) = r ^ n := by
    rw [← pow_mul, mul_comm m 2, ← pow_add, show 2 * m + (n - 2 * m) = n by omega]
  have h2 : r ^ m * r ^ (n - m) = r ^ n := by rw [← pow_add, show m + (n - m) = n by omega]
  linear_combination ((n : ℂ) - m) ^ 2 * (n : ℂ) * (r ^ m) ^ 2 * (r ^ (n - 2 * m) - 1) * hr1 +
    ((n : ℂ) - m) ^ 2 * (n : ℂ) * (r ^ n) * h1 +
    ((n : ℂ) - m) ^ 2 * ((n : ℂ) - 2 * m) * (r ^ n - 1) * hr2 -
    2 * (n : ℂ) * ((n : ℂ) - 2 * m) * ((n : ℂ) - m) * (r ^ m) * (r ^ (n - m) - 1) * hr3 -
    2 * (n : ℂ) * ((n : ℂ) - 2 * m) * ((n : ℂ) - m) * (r ^ n) * h2

private lemma pow_coprime_eq_one {r : ℂ} {n m : ℕ} (hcop : Nat.Coprime n m)
    (hn : r ^ n = 1) (hm : r ^ m = 1) : r = 1 := by
  by_cases hr0 : r = 0
  · subst hr0; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.coprime_zero_left] at hcop; subst hcop; simp at hm
    · exact absurd hn (by simp [zero_pow hn_pos.ne'])
  let u : ℂˣ := Units.mk0 r hr0
  have hu1 : u ^ n = 1 := Units.ext (by simpa [u] using hn)
  have hu2 : u ^ m = 1 := Units.ext (by simpa [u] using hm)
  have hbez := Nat.gcd_eq_gcd_ab n m; rw [hcop.gcd_eq_one] at hbez
  exact congrArg Units.val <| calc u = u ^ (1 : ℤ) := (zpow_one u).symm
    _ = u ^ ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) := by norm_cast; rw [← hbez]; simp
    _ = (u ^ n) ^ Nat.gcdA n m * (u ^ m) ^ Nat.gcdB n m := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 := by rw [hu1, hu2, one_zpow, one_zpow, one_mul]

/-- Repaired root-structure statement for `phiPoly`: assuming `\gcd(n, m) = 1` alongside
`1 ≤ m`, `2m < n`, `A, B ≠ 0`, and `A / B = (n - m)^2 / (n (n - 2m))`, `phiPoly A B n m` has
degree `2n - 2m`, a zero of multiplicity `4` at `1`, and every other root is simple. -/
theorem lemma_2_11_repaired {A B : ℂ} {n m : ℕ}
    (hm : 1 ≤ m) (hn : 2 * m < n) (hcop : Nat.Coprime n m) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A / B = ((n : ℂ) - m) ^ 2 / (n * (n - 2 * m))) :
    (phiPoly A B n m).natDegree = 2 * n - 2 * m ∧
      (phiPoly A B n m).rootMultiplicity 1 = 4 ∧
      ∀ r : ℂ, (phiPoly A B n m).IsRoot r → r ≠ 1 →
        (phiPoly A B n m).rootMultiplicity r = 1 := by
  obtain ⟨c, hc0, hpoly⟩ := phiPoly_eq_C_mul_phiBase hm hn hA hB hAB
  obtain ⟨hdeg, hne⟩ := natDegree_phiBase hm hn
  refine ⟨by rw [hpoly, natDegree_C_mul hc0, hdeg],
    by rw [hpoly, rootMultiplicity_C_mul hc0, rootMultiplicity_one_phiBase hm hn], ?_⟩
  intro r hroot hr1; rw [hpoly, rootMultiplicity_C_mul hc0]
  have hroot0 : (phiBase n m).IsRoot r :=
    (mul_eq_zero.mp (by simpa [IsRoot, hpoly] using hroot)).resolve_left hc0
  have hge1 : 1 ≤ (phiBase n m).rootMultiplicity r := (rootMultiplicity_pos hne).mpr hroot0
  by_contra! hne1
  obtain ⟨_, hdroot⟩ :=
    (one_lt_rootMultiplicity_iff_isRoot hne).mp (by omega : 1 < (phiBase n m).rootMultiplicity r)
  have hr0 : r ≠ 0 := fun h0 ↦ by
    have hev0 : (phiBase n m).eval 0 = (m : ℂ) ^ 2 := by
      simp [phiBase, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - m ≠ 0),
        zero_pow (by omega : n - 2 * m ≠ 0)]; ring
    rw [IsRoot, h0, hev0] at hroot0; exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)) hroot0
  let x : ℂ := r ^ n; let y : ℂ := r ^ m
  let E₁ : ℂ :=
    ((n : ℂ) - m) ^ 2 * (x - 1) * (x - y ^ 2) - (n : ℂ) * ((n : ℂ) - 2 * m) * (x - y) ^ 2
  let E₂ : ℂ := ((n : ℂ) - m) * ((n : ℂ) * (x - y ^ 2) + ((n : ℂ) - 2 * m) * (x - 1)) -
    2 * (n : ℂ) * ((n : ℂ) - 2 * m) * (x - y)
  have hE1 : E₁ = 0 := by
    have h1 : y ^ 2 * r ^ (n - 2 * m) = x := by
      dsimp [x, y]; rw [← pow_mul, mul_comm m 2, ← pow_add, show 2 * m + (n - 2 * m) = n by omega]
    have h2 : y * r ^ (n - m) = x := by
      dsimp [x, y]; rw [← pow_add, show m + (n - m) = n by omega]
    have h1' : y ^ 2 * (phiBase n m).eval r = E₁ := by
      simp only [phiBase, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, E₁, x, y]
      linear_combination ((n : ℂ) - m) ^ 2 * (r ^ n - 1) * h1 -
        (n : ℂ) * ((n : ℂ) - 2 * m) * (y * r ^ (n - m) + x - 2 * y) * h2
    rw [← h1', show (phiBase n m).eval r = 0 from hroot0, mul_zero]
  have hE2 : E₂ = 0 := by
    have hid := phiBase_derivative_identity hm hn r
    rw [show (phiBase n m).derivative.eval r = 0 from hdroot, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left
      (mul_ne_zero (nat_cast_sub_ne_zero (by omega)) (pow_ne_zero n hr0))
  let Q : ℂ := 2 * (m : ℂ) ^ 4 * x - 2 * (m : ℂ) ^ 4 * y ^ 2 + 3 * (m : ℂ) ^ 3 * n * y ^ 2 -
    4 * (m : ℂ) ^ 3 * n * y + (m : ℂ) ^ 3 * n - (m : ℂ) ^ 2 * n ^ 2 * y ^ 2 +
    2 * (m : ℂ) ^ 2 * n ^ 2 * y - (m : ℂ) ^ 2 * n ^ 2
  have helim : 4 * (m : ℂ) ^ 4 * E₁ - Q * E₂ =
      (m : ℂ) ^ 2 * n * ((m : ℂ) - n) ^ 2 * (2 * m - n) * (y - 1) ^ 4 := by
    dsimp only [E₁, E₂, Q]; ring
  rw [hE1, hE2, mul_zero, mul_zero, sub_zero] at helim
  have hy1 : y = 1 := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero <|
    (mul_eq_zero.mp helim.symm).resolve_left <| mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero 2 (fun h0 ↦ by
        have : n = m := Nat.cast_injective (sub_eq_zero.mp h0).symm; omega)))
      (fun h0 ↦ by
        have : n = 2 * m := Nat.cast_injective (R := ℂ) (by
          rw [Nat.cast_mul, Nat.cast_ofNat]; linear_combination -h0)
        omega)
  have hx1 : x = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp <| by
    have : 2 * (m : ℂ) ^ 2 * (x - 1) = E₂ := by dsimp [E₂]; rw [hy1]; ring
    rw [this, hE2]).resolve_left
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))))
  exact hr1 (pow_coprime_eq_one hcop hx1 hy1)

end Papers.arxiv_2009_12854
