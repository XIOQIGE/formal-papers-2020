module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Felix Christian Clemen, "On
   stability of the Erd\H{o}s-Rademacher Problem", arXiv:2003.12917,
   https://arxiv.org/abs/2003.12917. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12917.Defs

import Papers.arxiv_2003_12917.Supersaturation
import Papers.arxiv_2003_12917.StructureHelpers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Structural Theorem and Literal `τ_r` Counterexample for `arXiv:2003.12917`

Repaired structural theorem  (`Katona.tex:188-271`) under
`τ_{r+1}(G) ≥ s`, the Case-1 counterexample refuting the literal `τ_r(G) ≥ s` binder in
`Katona.tex:190`, and an unconditional non-vacuity witness.
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

private lemma mul_nat_sqrt_le_of_sq_le {C n : ℕ} (hCn : C ^ 2 ≤ n) : C * Nat.sqrt n ≤ n := by
  rcases le_total (Nat.sqrt n) C with h | h
  · exact (Nat.mul_le_mul_left C h).trans (by simpa [sq] using hCn)
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.sqrt_le n)

private lemma part_card_bounds_of_abs_lt {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (c : V → Fin r)
    (habs : ∀ k : Fin r,
      |(#(Finset.univ.filter fun v ↦ c v = k) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| <
        Real.sqrt (Fintype.card V)) :
    (∀ k : Fin r,
      Fintype.card V / r - Nat.sqrt (Fintype.card V) - 1 ≤
        #(Finset.univ.filter fun v ↦ c v = k)) ∧
    (∀ k : Fin r,
      #(Finset.univ.filter fun v ↦ c v = k) ≤
        Fintype.card V / r + Nat.sqrt (Fintype.card V) + 1) := by
  set n := Fintype.card V
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv_le : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos, mul_comm]; exact_mod_cast Nat.mul_div_le n r
  have hlt_div : (n : ℝ) / (r : ℝ) < ((n / r : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hr_pos]
    have hdm := Nat.div_add_mod n r; have hmod := Nat.mod_lt n hr
    exact_mod_cast (by nlinarith : n < (n / r + 1) * r)
  have hsqrt_lt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n : n < (Nat.sqrt n + 1) ^ 2)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hle : n / r ≤ Nat.sqrt n + 1
    · omega
    · push Not at hle; obtain ⟨hlo, _⟩ := abs_lt.mp (habs k)
      have hlt : ((n / r - Nat.sqrt n - 1 : ℕ) : ℝ) <
          (#(Finset.univ.filter fun v ↦ c v = k) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
  · obtain ⟨_, hhi⟩ := abs_lt.mp (habs k)
    have hlt : (#(Finset.univ.filter fun v ↦ c v = k) : ℝ) <
        ((n / r + Nat.sqrt n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hnat : #(Finset.univ.filter fun v ↦ c v = k) < n / r + Nat.sqrt n + 2 :=
      Nat.cast_lt.mp hlt
    omega

private lemma exp_real_mul_div_le {a b : ℝ} {k m : ℕ} (ha : 0 < a) (hab : a ≤ b) (hm : 0 < m)
    (hkm : ((m + 1 : ℕ) : ℝ) * ((k : ℝ) * (b - a)) ≤ a) :
    (b / a) ^ k ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  let y : ℝ := (k : ℝ) * ((b - a) / a)
  have hba : b / a ≤ Real.exp ((b - a) / a) := by
    have h1 := Real.add_one_le_exp ((b - a) / a)
    have h2 : (b - a) / a + 1 = b / a := by rw [div_add_one ha.ne', sub_add_cancel]
    linarith
  have hpow : (b / a) ^ k ≤ Real.exp y := calc
    (b / a) ^ k ≤ (Real.exp ((b - a) / a)) ^ k :=
      pow_le_pow_left₀ (div_nonneg (ha.le.trans hab) ha.le) hba k
    _ = Real.exp y := (Real.exp_nat_mul _ k).symm
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp_mul : Real.exp y * (1 - y) ≤ 1 := calc
    Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-y)]) hexp_pos.le
    _ = 1 := by rw [← Real.exp_add]; simp
  have hy_le : ((m + 1 : ℕ) : ℝ) * y ≤ 1 := by
    rw [show ((m + 1 : ℕ) : ℝ) * y = (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * (b - a))) / a by
      simp only [y]; ring, div_le_one ha]
    exact hkm
  have hm_le : (m : ℝ) ≤ (1 - y) * ((m + 1 : ℕ) : ℝ) := by
    have hpush : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hpush] at hy_le ⊢; nlinarith
  have hexp_m : Real.exp y * (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := calc
    Real.exp y * (m : ℝ) ≤ Real.exp y * ((1 - y) * ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hm_le hexp_pos.le
    _ = (Real.exp y * (1 - y)) * ((m + 1 : ℕ) : ℝ) := by ring
    _ ≤ 1 * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hexp_mul (by positivity)
    _ = ((m + 1 : ℕ) : ℝ) := one_mul _
  exact hpow.trans ((le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr hexp_m)

private lemma propositionmainclique_far {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t s : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (hts : t < s) (hns : 2 * s ≤ Fintype.card V / r)
    (hedge : #G.edgeFinset = turanNumber (Fintype.card V) r + t)
    (hfar : IsFarFromPartite G r
      (2 * (s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ)))) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      FamilyH r s t H ∧ #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) := by
  set n := Fintype.card V
  let X : ℝ := 2 * (s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ))
  have hsup := cliquesupersat G (by omega : 1 ≤ r) X hfar
  have htur := turanNumber_ge_real n r (by omega : 1 ≤ r)
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hexp_ge : (r : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (r : ℝ))]
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
  have hrfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hX_ge : (s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ)) + (r : ℝ) ≤ X := by
    have hsr1 : (1 : ℝ) ≤ (s : ℝ) * (r.factorial : ℝ) := by nlinarith
    have hsr : (r : ℝ) ≤ (s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ)) := calc
      (r : ℝ) ≤ Real.exp (2 * (r : ℝ)) := hexp_ge
      _ = 1 * Real.exp (2 * (r : ℝ)) := (one_mul _).symm
      _ ≤ ((s : ℝ) * (r.factorial : ℝ)) * Real.exp (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hsr1 (Real.exp_pos _).le
    dsimp [X]; linarith
  have hdiff_ge : (s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ)) ≤
      (#G.edgeFinset : ℝ) + X - (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 := by
    have hedR : (#G.edgeFinset : ℝ) = (turanNumber n r : ℝ) + (t : ℝ) := by exact_mod_cast hedge
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hclq_real : (s : ℝ) * (n : ℝ) ^ (r - 1) ≤ (#(G.cliqueFinset (r + 1)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (by positivity :
      0 ≤ (n : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)))
    have hexp_ne : Real.exp (2 * (r : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hid : ((n : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
        ((s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ))) = (s : ℝ) * (n : ℝ) ^ (r - 1) := by
      field_simp [hexp_ne, hfac_ne]
    linarith
  obtain ⟨H, hHdec, hfam, hHclq⟩ := exists_mem_familyH_and_card_cliqueFinset_le hr ht hts hns
  refine ⟨H, hHdec, hfam, hHclq.trans ?_⟩
  have hdiv_le : n / r + 1 ≤ n := by
    have h1 : n / r ≤ n / 2 := Nat.div_le_div_left hr (by omega)
    omega
  exact (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hdiv_le (r - 1))).trans
    (by exact_mod_cast hclq_real)

private lemma pow_two_r_mul_two_le {r : ℕ} (hr3 : 3 ≤ r) :
    (2 * r) ^ (r - 3) * 2 ^ (r - 2) ≤ (4 * r) ^ r := by
  have hpow_eq : (4 * r) ^ r = (4 * r) ^ (r - 3) * (4 * r) ^ 3 := by
    rw [← pow_add, Nat.sub_add_cancel hr3]
  have h2_le : 2 ≤ (4 * r) ^ 3 := (by omega : 2 ≤ 4 * r).trans (Nat.le_self_pow (by omega) _)
  calc (2 * r) ^ (r - 3) * 2 ^ (r - 2)
      = (2 * r) ^ (r - 3) * (2 ^ (r - 3) * 2) := by
        rw [show r - 2 = (r - 3) + 1 by omega, pow_succ]
    _ = ((2 * r) ^ (r - 3) * 2 ^ (r - 3)) * 2 := by ring
    _ = (4 * r) ^ (r - 3) * 2 := by rw [← mul_pow, show 2 * r * 2 = 4 * r by ring]
    _ ≤ (4 * r) ^ (r - 3) * (4 * r) ^ 3 := Nat.mul_le_mul_left _ h2_le
    _ = (4 * r) ^ r := hpow_eq.symm

private lemma hswap_bound_aux {r s L U q : ℕ} (hr3 : 3 ≤ r) (hs : 0 < s) (hU2q : U ≤ 2 * q)
    (hq2L : q ≤ 2 * (L - s)) (hB : 8 * s ^ 2 * (4 * r) ^ r ≤ q) :
    s * ((r - 3) * U) ^ (r - 3) < (L - s) ^ (r - 2) := by
  have hcoef : s * (2 * r) ^ (r - 3) * 2 ^ (r - 2) < q := by
    have hs1 : s < 8 * s ^ 2 := by nlinarith
    calc s * (2 * r) ^ (r - 3) * 2 ^ (r - 2)
        = s * ((2 * r) ^ (r - 3) * 2 ^ (r - 2)) := by ring
      _ ≤ s * (4 * r) ^ r := Nat.mul_le_mul_left s (pow_two_r_mul_two_le hr3)
      _ < (8 * s ^ 2) * (4 * r) ^ r := Nat.mul_lt_mul_of_pos_right hs1 (by positivity)
      _ ≤ q := hB
  have hq_pos : 0 < q := by omega
  have hlhs : s * ((r - 3) * U) ^ (r - 3) ≤ s * (2 * r) ^ (r - 3) * q ^ (r - 3) := by
    have hru : (r - 3) * U ≤ (2 * r) * q := calc
      (r - 3) * U ≤ r * U := Nat.mul_le_mul_right U (Nat.sub_le r 3)
      _ ≤ r * (2 * q) := Nat.mul_le_mul_left r hU2q
      _ = (2 * r) * q := by ring
    calc s * ((r - 3) * U) ^ (r - 3) ≤ s * ((2 * r) * q) ^ (r - 3) :=
          Nat.mul_le_mul_left s (Nat.pow_le_pow_left hru (r - 3))
      _ = s * (2 * r) ^ (r - 3) * q ^ (r - 3) := by rw [mul_pow]; ring
  have hmid : (s * (2 * r) ^ (r - 3) * q ^ (r - 3)) * 2 ^ (r - 2) <
      (L - s) ^ (r - 2) * 2 ^ (r - 2) := calc
    (s * (2 * r) ^ (r - 3) * q ^ (r - 3)) * 2 ^ (r - 2)
        = (s * (2 * r) ^ (r - 3) * 2 ^ (r - 2)) * q ^ (r - 3) := by ring
      _ < q * q ^ (r - 3) := Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = q ^ (r - 2) := by rw [show r - 2 = (r - 3) + 1 by omega, pow_succ']
      _ ≤ (2 * (L - s)) ^ (r - 2) := Nat.pow_le_pow_left hq2L (r - 2)
      _ = (L - s) ^ (r - 2) * 2 ^ (r - 2) := by rw [mul_pow, mul_comm]
  exact hlhs.trans_lt (Nat.lt_of_mul_lt_mul_right hmid)

private lemma mixed_bound_aux {r s M L U q m : ℕ} (hr : 2 ≤ r) (hs : 0 < s)
    (hM_pos : 1 ≤ M) (hM_le : M ≤ s) (hU_ge : L - 2 * s ≤ U)
    (hdiff_eq : U - (L - 2 * s) = 2 * m + 2 * s + 2)
    (hA : (4 * s + 1) * r * (2 * m + 2 * s + 2) ≤ L - 2 * s)
    (hU2q : U ≤ 2 * q) (hq2L : q ≤ 2 * (L - 2 * s)) (hB : 8 * s ^ 2 * (4 * r) ^ r ≤ q) :
    (2 * M - 1) * U ^ (r - 2) +
        (if 3 ≤ r then M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3) else 0) ≤
      2 * M * (L - 2 * s) ^ (r - 2) := by
  split_ifs with hr3
  · have hcoef : 4 * s ^ 2 * (2 * r) ^ (r - 3) * 2 ^ (r - 2) ≤ q := calc
      4 * s ^ 2 * (2 * r) ^ (r - 3) * 2 ^ (r - 2)
          = 4 * s ^ 2 * ((2 * r) ^ (r - 3) * 2 ^ (r - 2)) := by ring
      _ ≤ 4 * s ^ 2 * (4 * r) ^ r := Nat.mul_le_mul_left _ (pow_two_r_mul_two_le hr3)
      _ ≤ 8 * s ^ 2 * (4 * r) ^ r := Nat.mul_le_mul_right _ (by omega)
      _ ≤ q := hB
    have htail_nat : 2 * (M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3)) ≤
        (L - 2 * s) ^ (r - 2) := by
      have ht1 : M * s * U ^ (r - 3) ≤ s ^ 2 * (r * U) ^ (r - 3) :=
        Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left U (by omega)) _)
      have ht2 : 2 * (M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3)) ≤
          4 * s ^ 2 * (2 * r) ^ (r - 3) * q ^ (r - 3) := calc
        2 * (M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3))
            ≤ 2 * (s ^ 2 * (r * U) ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3)) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add_right ht1 _)
        _ = 4 * s ^ 2 * (r * U) ^ (r - 3) := by ring
        _ ≤ 4 * s ^ 2 * (2 * r * q) ^ (r - 3) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
              calc r * U ≤ r * (2 * q) := Nat.mul_le_mul_left r hU2q
                _ = 2 * r * q := by ring) (r - 3))
        _ = 4 * s ^ 2 * (2 * r) ^ (r - 3) * q ^ (r - 3) := by rw [mul_pow]; ring
      have hmid : (4 * s ^ 2 * (2 * r) ^ (r - 3) * q ^ (r - 3)) * 2 ^ (r - 2) ≤
          (L - 2 * s) ^ (r - 2) * 2 ^ (r - 2) := calc
        (4 * s ^ 2 * (2 * r) ^ (r - 3) * q ^ (r - 3)) * 2 ^ (r - 2)
            = (4 * s ^ 2 * (2 * r) ^ (r - 3) * 2 ^ (r - 2)) * q ^ (r - 3) := by ring
          _ ≤ q * q ^ (r - 3) := Nat.mul_le_mul_right _ hcoef
          _ = q ^ (r - 2) := by rw [show r - 2 = (r - 3) + 1 by omega, pow_succ']
          _ ≤ (2 * (L - 2 * s)) ^ (r - 2) := Nat.pow_le_pow_left hq2L (r - 2)
          _ = (L - 2 * s) ^ (r - 2) * 2 ^ (r - 2) := by rw [mul_pow, mul_comm]
      exact ht2.trans (Nat.le_of_mul_le_mul_right hmid (by positivity))
    have hL2s_pos : (0 : ℝ) < ((L - 2 * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 2 * s)
    have hkm : ((4 * s + 1 : ℕ) : ℝ) *
        (((r - 2 : ℕ) : ℝ) * ((U : ℝ) - ((L - 2 * s : ℕ) : ℝ))) ≤ ((L - 2 * s : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hU_ge, hdiff_eq]
      exact_mod_cast (by
        have h := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le r 2))).trans hA
        rwa [mul_assoc] at h :
        (4 * s + 1) * ((r - 2) * (2 * m + 2 * s + 2)) ≤ L - 2 * s)
    have hexp := exp_real_mul_div_le hL2s_pos (by exact_mod_cast hU_ge) (by omega : 0 < 4 * s) hkm
    rw [div_pow, div_le_iff₀ (pow_pos hL2s_pos _)] at hexp
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have h2M1 : ((2 * M - 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
      exact_mod_cast (by omega : 2 * M - 1 ≤ 2 * s)
    have hcoef_le : ((2 * M - 1 : ℕ) : ℝ) *
        (((4 * s + 1 : ℕ) : ℝ) / ((4 * s : ℕ) : ℝ)) ≤ ((2 * M - 1 : ℕ) : ℝ) + 1 / 2 := by
      have h1 : (((4 * s + 1 : ℕ) : ℝ) / ((4 * s : ℕ) : ℝ)) = 1 + 1 / (4 * (s : ℝ)) := by
        push_cast; field_simp [hs_pos.ne']
      rw [h1, mul_add, mul_one]
      have h2 : ((2 * M - 1 : ℕ) : ℝ) * (1 / (4 * (s : ℝ))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have hlead : ((2 * M - 1 : ℕ) : ℝ) * (U : ℝ) ^ (r - 2) ≤
        (((2 * M - 1 : ℕ) : ℝ) + 1 / 2) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) := calc
      ((2 * M - 1 : ℕ) : ℝ) * (U : ℝ) ^ (r - 2)
          ≤ ((2 * M - 1 : ℕ) : ℝ) *
              (((4 * s + 1 : ℕ) : ℝ) / ((4 * s : ℕ) : ℝ) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (((2 * M - 1 : ℕ) : ℝ) + 1 / 2) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    have htail_r : ((M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3) : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) := by
      have h1 : (2 : ℝ) * ((M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3) : ℕ) : ℝ) ≤
          ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) := by exact_mod_cast htail_nat
      linarith
    have h2M : ((2 * M - 1 : ℕ) : ℝ) + 1 = ((2 * M : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (2 * M - 1) + 1 = 2 * M)
    have htot_real : (((2 * M - 1) * U ^ (r - 2) +
        (M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3)) : ℕ) : ℝ) ≤
        ((2 * M * (L - 2 * s) ^ (r - 2) : ℕ) : ℝ) := calc
      (((2 * M - 1) * U ^ (r - 2) +
            (M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3)) : ℕ) : ℝ)
          = ((2 * M - 1 : ℕ) : ℝ) * (U : ℝ) ^ (r - 2) +
              ((M * s * U ^ (r - 3) + s ^ 2 * (r * U) ^ (r - 3) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (((2 * M - 1 : ℕ) : ℝ) + 1 / 2) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) +
            (1 / 2 : ℝ) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) := add_le_add hlead htail_r
      _ = (((2 * M - 1 : ℕ) : ℝ) + 1) * ((L - 2 * s : ℕ) : ℝ) ^ (r - 2) := by ring
      _ = ((2 * M * (L - 2 * s) ^ (r - 2) : ℕ) : ℝ) := by rw [h2M]; push_cast; rfl
    exact_mod_cast htot_real
  · have hr2 : r = 2 := by omega
    subst hr2; simp only [Nat.sub_self, pow_zero, mul_one, add_zero]; omega

private lemma near_arith_bounds {n r s t M0 : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hts : t < s)
    (hA : 4 * (4 * s + 1) * r * (Nat.sqrt n + M0 + 2 * s + 4) ≤ n / r) :
    let q := n / r
    let L := q - Nat.sqrt n - 1
    let U := q + Nat.sqrt n + 1
    2 * s ≤ q ∧
    L - M0 ≤ q + 1 ∧
    0 < L - M0 ∧
    (q + 1) - (L - M0) = Nat.sqrt n + M0 + 2 ∧
    (s + 1) * ((r - 1) * (Nat.sqrt n + M0 + 2)) ≤ L - M0 ∧
    3 * s < L ∧
    U ≤ 2 * q ∧
    q ≤ 2 * (L - s) ∧
    2 * s < L ∧
    L - 2 * s ≤ U ∧
    U - (L - 2 * s) = 2 * Nat.sqrt n + 2 * s + 2 ∧
    q ≤ 2 * (L - 2 * s) ∧
    (4 * s + 1) * r * (2 * Nat.sqrt n + 2 * s + 2) ≤ L - 2 * s := by
  dsimp only
  set q := n / r
  set sq := Nat.sqrt n
  set L := q - sq - 1
  set U := q + sq + 1
  set P := 2 * (4 * s + 1) * r * (sq + M0 + 2 * s + 4)
  have h2P : 2 * P ≤ q := calc
    2 * P = 4 * (4 * s + 1) * r * (sq + M0 + 2 * s + 4) := by ring
    _ ≤ q := hA
  have hr_ge : 8 ≤ 4 * (4 * s + 1) * r := by nlinarith
  have h8 : 8 * (sq + M0 + 2 * s + 4) ≤ q := (Nat.mul_le_mul_right _ hr_ge).trans hA
  have h1_le : 1 ≤ 2 * (4 * s + 1) * r := by nlinarith
  have hsq_P : sq + M0 + 2 * s + 4 ≤ P := by
    simpa [P] using Nat.mul_le_mul_right (sq + M0 + 2 * s + 4) h1_le
  have hmul_le : (s + 1) * (r - 1) ≤ 2 * (4 * s + 1) * r := by
    have hr1 : r - 1 ≤ r := Nat.sub_le r 1
    nlinarith
  have hkm1 : (s + 1) * ((r - 1) * (sq + M0 + 2)) ≤ P := calc
    (s + 1) * ((r - 1) * (sq + M0 + 2))
        = ((s + 1) * (r - 1)) * (sq + M0 + 2) := by ring
    _ ≤ (2 * (4 * s + 1) * r) * (sq + M0 + 2 * s + 4) := Nat.mul_le_mul hmul_le (by omega)
    _ = P := by ring
  have hkm2 : (4 * s + 1) * r * (2 * sq + 2 * s + 2) ≤ P := calc
    (4 * s + 1) * r * (2 * sq + 2 * s + 2)
        ≤ (4 * s + 1) * r * (2 * (sq + M0 + 2 * s + 4)) := Nat.mul_le_mul_left _ (by omega)
    _ = P := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

private lemma propositionmainclique_near {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t s : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (hts : t < s) (c : V → Fin r)
    (hedge : #G.edgeFinset = turanNumber (Fintype.card V) r + t)
    (hcov : s ≤ cliqueCoveringNumber G (r + 1))
    {M0 : ℕ} (hce_le : #(G.monoEdges c) ≤ M0)
    (hL : ∀ i : Fin r,
      Fintype.card V / r - Nat.sqrt (Fintype.card V) - 1 ≤
        #(Finset.univ.filter fun v ↦ c v = i))
    (hU : ∀ i : Fin r,
      #(Finset.univ.filter fun v ↦ c v = i) ≤
        Fintype.card V / r + Nat.sqrt (Fintype.card V) + 1)
    (hA : 4 * (4 * s + 1) * r * (Nat.sqrt (Fintype.card V) + M0 + 2 * s + 4) ≤
      Fintype.card V / r)
    (hB : 8 * s ^ 2 * (4 * r) ^ r ≤ Fintype.card V / r) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      FamilyH r s t H ∧ #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) := by
  set n := Fintype.card V
  set q := n / r
  set L := q - Nat.sqrt n - 1
  set U := q + Nat.sqrt n + 1
  obtain ⟨hns, hLM0_le, hLM0_pos, hdiff1, hkm_nat, h3sL, hU2q, hq2Ls, h2sL, hL2s_U, hU_diff,
      hq2L2s, hA_mix⟩ := near_arith_bounds hr ht hts hA
  have hce_ge : s ≤ #(G.monoEdges c) := hcov.trans (cliqueCoveringNumber_le_card_classEdges G c)
  have hmiss_le_ce : #(missingCrossEdges G c) + t ≤ #(G.monoEdges c) := by
    have h1 := card_edgeFinset_add_card_missingCrossEdges G c
    have h2 : #(completeMultipartite c).edgeFinset ≤ turanNumber n r :=
      card_edgeFinset_completeMultipartite_le_turanNumber c
    omega
  rcases Nat.lt_or_eq_of_le hce_ge with hce_gt | hce_eq
  · have hmiss_M0 : #(missingCrossEdges G c) ≤ M0 := by omega
    have hclq_ge := card_cliqueFinset_ge_of_more_than_s_classEdges G hr c hL hmiss_M0
    obtain ⟨H, hHdec, hfam, hHclq⟩ := exists_mem_familyH_and_card_cliqueFinset_le hr ht hts hns
    refine ⟨H, hHdec, hfam, hHclq.trans ?_⟩
    have ha_pos : (0 : ℝ) < ((L - M0 : ℕ) : ℝ) := by exact_mod_cast hLM0_pos
    have hkm : ((s + 1 : ℕ) : ℝ) *
        (((r - 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - ((L - M0 : ℕ) : ℝ))) ≤
        ((L - M0 : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hLM0_le, hdiff1]
      exact_mod_cast hkm_nat
    have hexp := exp_real_mul_div_le ha_pos (by exact_mod_cast hLM0_le) (by omega : 0 < s) hkm
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    rw [div_pow, div_le_div_iff₀ (pow_pos ha_pos _) hs_pos] at hexp
    have hnat_le : s * (q + 1) ^ (r - 1) ≤ (s + 1) * (L - M0) ^ (r - 1) := by
      exact_mod_cast (by linarith : (s : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (r - 1) ≤
        ((s + 1 : ℕ) : ℝ) * ((L - M0 : ℕ) : ℝ) ^ (r - 1))
    exact hnat_le.trans ((Nat.mul_le_mul_right _ hce_gt).trans hclq_ge)
  · have hce_eq' : #(G.monoEdges c) = s := hce_eq.symm
    have hmatch := classEdges_matching_of_card_eq_s G c hce_eq' hcov
    have hmiss_st : #(missingCrossEdges G c) ≤ s - t := by omega
    obtain ⟨G1, hG1dec, hG1e, hG1c, hG1m, hG1clq, hG1inc⟩ :=
      exists_graph_swap_unincident_missing G hr (by omega : 0 < s) c hce_eq' hmatch
        (by omega : #(missingCrossEdges G c) ≤ s) hL hU h3sL
        fun hr3 ↦ hswap_bound_aux hr3 (by omega) hU2q hq2Ls hB
    have hG1miss_st : #(missingCrossEdges G1 c) ≤ s - t := hG1m ▸ hmiss_st
    by_cases hm : ∃ i : Fin r, ∀ u v : V, s(u, v) ∈ G1.monoEdges c → c u = i
    · exact ⟨G1, hG1dec, (familyH_def r s t G1).mpr ⟨c, ⟨hG1e.trans hedge, hG1c ▸ hce_eq',
        hG1c ▸ hmatch, hG1miss_st, hG1inc, fun hnot ↦ absurd hm hnot⟩⟩, hG1clq⟩
    · by_cases hm0 : #(missingCrossEdges G1 c) = 0
      · have hemp : missingCrossEdges G1 c = ∅ := Finset.card_eq_zero.mp hm0
        refine ⟨G1, hG1dec, (familyH_def r s t G1).mpr ⟨c, ⟨hG1e.trans hedge, hG1c ▸ hce_eq',
          hG1c ▸ hmatch, hG1miss_st, hG1inc, fun _ u v huv ↦ ?_⟩⟩, hG1clq⟩
        rw [hemp] at huv; simp at huv
      · have hbound := mixed_bound_aux hr (by omega : 0 < s) (Nat.pos_of_ne_zero hm0)
          (by omega : #(missingCrossEdges G1 c) ≤ s) hL2s_U hU_diff
          hA_mix hU2q hq2L2s hB
        obtain ⟨H, hHdec, hfam, hHclq⟩ :=
          exists_graph_swap_mixed_classEdges G1 hr ht hts c (hG1e.trans hedge)
            (hG1c ▸ hce_eq') (hG1c ▸ hmatch) hG1miss_st hG1inc hm hL hU
            h2sL hbound
        exact ⟨H, hHdec, (familyH_def r s t H).mpr ⟨c, hfam⟩, hHclq.trans hG1clq⟩

/-- Repaired structural theorem (`Katona.tex:188-271`) under the sharp covering hypothesis
`τ_{r+1}(G) ≥ s`: for `r ≥ 2`, `0 < t < s`, and sufficiently large `n ≥ N`, every `n`-vertex graph
with `t_r(n) + t` edges and `τ_{r+1}(G) ≥ s` admits a graph `H ∈ ℋ` on the same vertex set with at
most as many `(r + 1)`-cliques. -/
theorem propositionmainclique (r t s : ℕ) (hr : 2 ≤ r) (ht : 0 < t) (hts : t < s) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        #G.edgeFinset = turanNumber n r + t →
        s ≤ cliqueCoveringNumber G (r + 1) →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          FamilyH r s t H ∧ #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) := by
  let X : ℝ := 2 * (s : ℝ) * (r.factorial : ℝ) * Real.exp (2 * (r : ℝ))
  let M0 : ℕ := Nat.ceil X + 1
  let A : ℕ := 8 * (4 * s + 1) * r ^ 2 * (M0 + 2 * s + 4)
  let B : ℕ := 8 * s ^ 2 * r * (4 * r) ^ r
  refine ⟨A ^ 2 + B + 100, fun n hn V _ _ G _ hcard hedge hcov ↦ ?_⟩
  subst hcard
  set m := Fintype.card V
  have hmA : A * Nat.sqrt m ≤ m := mul_nat_sqrt_le_of_sq_le (by omega)
  have h4r : 1 ≤ (4 * r) ^ r := Nat.one_le_pow r (4 * r) (by omega)
  have hms : 2 * s ≤ m / r := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]
    have h1 : 2 * s * r ≤ 8 * s ^ 2 * r :=
      Nat.mul_le_mul_right r (by nlinarith : 2 * s ≤ 8 * s ^ 2)
    have h2 : 8 * s ^ 2 * r ≤ B := by
      simpa [B] using Nat.mul_le_mul_left (8 * s ^ 2 * r) h4r
    omega
  by_cases hfar : IsFarFromPartite G r X
  · exact propositionmainclique_far G hr ht hts hms hedge hfar
  · rw [isFarFromPartite_def] at hfar; push Not at hfar
    obtain ⟨G', hG'dec, hG'le, hG'edge, ⟨col⟩⟩ := hfar
    let c : V → Fin r := col
    have hG'sub_cm : G' ≤ completeMultipartite c := fun u v huv ↦
      (completeMultipartite_adj c u v).mpr (col.valid huv)
    have hce_le : #(G.monoEdges c) ≤ M0 := by
      have hG'sub_cross : G'.edgeFinset ⊆ crossEdges G c := by
        rw [crossEdges_eq_inter]
        exact Finset.subset_inter (SimpleGraph.edgeFinset_mono hG'le)
          (SimpleGraph.edgeFinset_mono hG'sub_cm)
      have hX_lt : X < (M0 : ℝ) := (Nat.le_ceil X).trans_lt (by
        exact_mod_cast Nat.lt_succ_self (Nat.ceil X))
      have hce_lt : (#(G.monoEdges c) : ℝ) < (M0 : ℝ) := by
        have h1 : (#(crossEdges G c) : ℝ) + (#(G.monoEdges c) : ℝ) = (#G.edgeFinset : ℝ) := by
          exact_mod_cast card_crossEdges_add_card_monoEdges G c
        have h2 : (#G'.edgeFinset : ℝ) ≤ (#(crossEdges G c) : ℝ) := by
          exact_mod_cast Finset.card_le_card hG'sub_cross
        linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp hce_lt)
    have hCm : 2 * (X + (r : ℝ)) ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      have hX_le : X ≤ (M0 : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast Nat.le_succ _)
      have hm_ge : 2 * (M0 + r) ≤ m := by
        have h1 : 2 * (M0 + r) ≤ 2 * (r * (M0 + 2 * s + 4)) := by nlinarith
        have h2 : 2 * (r * (M0 + 2 * s + 4)) ≤ A := by
          have hr2 : r ≤ r ^ 2 := by nlinarith
          have hs1 : 2 ≤ 8 * (4 * s + 1) := by omega
          calc 2 * (r * (M0 + 2 * s + 4))
              = 2 * r * (M0 + 2 * s + 4) := by ring
            _ ≤ (8 * (4 * s + 1)) * r ^ 2 * (M0 + 2 * s + 4) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hs1 hr2)
        have hA2 : A ≤ A ^ 2 := Nat.le_self_pow (by omega) A
        omega
      calc 2 * (X + (r : ℝ)) ≤ 2 * ((M0 : ℝ) + (r : ℝ)) := by linarith [hX_le]
        _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hcm_gt : (turanNumber m r : ℝ) - X < (#(completeMultipartite c).edgeFinset : ℝ) := by
      have h1 : (#G'.edgeFinset : ℝ) ≤ (#(completeMultipartite c).edgeFinset : ℝ) := by
        exact_mod_cast Finset.card_le_card (SimpleGraph.edgeFinset_mono hG'sub_cm)
      have h2 : (turanNumber m r : ℝ) ≤ (#G.edgeFinset : ℝ) := by
        exact_mod_cast (by omega : turanNumber m r ≤ #G.edgeFinset)
      linarith
    obtain ⟨hL, hU⟩ := part_card_bounds_of_abs_lt (by omega : 1 ≤ r) c
      (abs_part_card_sub_div_lt hr c (Real.sqrt_nonneg m) hCm hcm_gt)
    have hA_div : 4 * (4 * s + 1) * r * (Nat.sqrt m + M0 + 2 * s + 4) ≤ m / r := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]
      have h1 : 4 * (4 * s + 1) * r ^ 2 * Nat.sqrt m ≤ m / 2 := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
        have hA_eq : 2 * (4 * (4 * s + 1) * r ^ 2) ≤ A := calc
          2 * (4 * (4 * s + 1) * r ^ 2) = 8 * (4 * s + 1) * r ^ 2 * 1 := by ring
          _ ≤ 8 * (4 * s + 1) * r ^ 2 * (M0 + 2 * s + 4) := Nat.mul_le_mul_left _ (by omega)
        calc (4 * (4 * s + 1) * r ^ 2 * Nat.sqrt m) * 2
            = (2 * (4 * (4 * s + 1) * r ^ 2)) * Nat.sqrt m := by ring
          _ ≤ A * Nat.sqrt m := Nat.mul_le_mul_right _ hA_eq
          _ ≤ m := hmA
      have h2 : 4 * (4 * s + 1) * r ^ 2 * (M0 + 2 * s + 4) ≤ m / 2 := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
        have hA_sq : A * A ≤ m := by simpa [sq] using (by omega : A ^ 2 ≤ m)
        have hA_ge2 : 2 ≤ A := by
          have hr1 : 1 ≤ r ^ 2 := by nlinarith
          calc 2 ≤ 8 * (4 * s + 1) := by omega
            _ = 8 * (4 * s + 1) * 1 * 1 := by ring
            _ ≤ 8 * (4 * s + 1) * r ^ 2 * (M0 + 2 * s + 4) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (by omega)
        calc (4 * (4 * s + 1) * r ^ 2 * (M0 + 2 * s + 4)) * 2 = A := by ring
          _ ≤ A * 2 := by omega
          _ ≤ A * A := Nat.mul_le_mul_left A hA_ge2
          _ ≤ m := hA_sq
      rw [show (4 * (4 * s + 1) * r * (Nat.sqrt m + M0 + 2 * s + 4)) * r =
        4 * (4 * s + 1) * r ^ 2 * Nat.sqrt m + 4 * (4 * s + 1) * r ^ 2 * (M0 + 2 * s + 4) by
        ring]
      omega
    have hB_div : 8 * s ^ 2 * (4 * r) ^ r ≤ m / r := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < r), show 8 * s ^ 2 * (4 * r) ^ r * r = B by ring]
      omega
    exact propositionmainclique_near G hr ht hts c hedge hcov hce_le hL hU hA_div hB_div

private def turanPlusEdge (n : ℕ) (hn : 4 ≤ n) : SimpleGraph (Fin n) where
  Adj i j := (turanGraph n 2).Adj i j ∨ s(i, j) = s(⟨0, by omega⟩, ⟨2, by omega⟩)
  symm := ⟨fun _ _ h ↦ h.imp (·.symm) (by rw [Sym2.eq_swap]; exact id)⟩
  loopless := ⟨fun i h ↦ h.elim ((turanGraph n 2).loopless.irrefl i) fun heq ↦ by
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ s(i, i) := heq ▸ by simp
    have h2 : (⟨2, by omega⟩ : Fin n) ∈ s(i, i) := heq ▸ by simp
    simp only [Sym2.mem_iff, or_self] at h0 h2
    exact absurd (h0.trans h2.symm) (by simp [Fin.ext_iff])⟩

private instance (n : ℕ) (hn : 4 ≤ n) : DecidableRel (turanPlusEdge n hn).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma turanPlusEdge_props (m : ℕ) (hm : 8 ≤ m) :
    #(turanPlusEdge (2 * m) (by omega)).edgeFinset = turanNumber (2 * m) 2 + 1 ∧
    3 ≤ cliqueCoveringNumber (turanPlusEdge (2 * m) (by omega)) 2 ∧
    #((turanPlusEdge (2 * m) (by omega)).cliqueFinset 3) ≤ m := by
  let n := 2 * m; let G := turanPlusEdge n (by omega)
  let v0 : Fin n := ⟨0, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
  have hv02 : v0 ≠ v2 := by simp [Fin.ext_iff, v0, v2]
  refine ⟨?_, ?_, ?_⟩
  · have hnot : s(v0, v2) ∉ (turanGraph n 2).edgeFinset := by
      simp [SimpleGraph.mem_edgeFinset, turanGraph_adj, v0, v2]
    have hset : G.edgeFinset = insert s(v0, v2) (turanGraph n 2).edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, SimpleGraph.mem_edgeFinset]
      change ((turanGraph n 2).Adj a b ∨ s(a, b) = s(v0, v2)) ↔
        s(a, b) = s(v0, v2) ∨ (turanGraph n 2).Adj a b
      tauto
    rw [hset, Finset.card_insert_of_notMem hnot]
  · rw [le_cliqueCoveringNumber_iff G (by omega : 1 ≤ 2) 3]
    intro S hS; rw [isCliqueCoveringSet_def] at hS
    let f : S → Fin m := fun x ↦ ⟨x.1.1 / 2, by omega⟩
    have hsurj : Function.Surjective f := fun k ↦ by
      let p : Fin n := ⟨2 * k.1, by omega⟩; let q : Fin n := ⟨2 * k.1 + 1, by omega⟩
      have hpq_ne : p ≠ q := by simp [Fin.ext_iff, p, q]
      have hclq : G.IsNClique 2 {p, q} := by
        refine ⟨fun a ha b hb hab ↦ ?_, Finset.card_pair hpq_ne⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact Or.inl (by simp [turanGraph_adj, p, q])
        · exact Or.inl (by simp [turanGraph_adj, p, q])
        · exact (hab rfl).elim
      obtain ⟨x, hxC, hxS⟩ := hS {p, q} hclq
      refine ⟨⟨x, hxS⟩, Fin.ext ?_⟩
      rcases Finset.mem_insert.mp hxC with rfl | hxC'
      · simp [f, p]
      · obtain rfl := Finset.mem_singleton.mp hxC'
        simp [f, q]; omega
    have hcard_S : m ≤ S.card := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_surjective f hsurj
    omega
  · let oddV : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.1 % 2 = 1
    have hsub : G.cliqueFinset 3 ⊆ oddV.image (fun w ↦ insert v0 (insert v2 {w})) := by
      intro C hC; rw [mem_cliqueFinset_iff] at hC
      have hv02_mem : v0 ∈ C ∧ v2 ∈ C := by
        by_contra hnot
        have htur : (turanGraph n 2).IsClique (C : Set (Fin n)) := fun a ha b hb hab ↦ by
          rcases hC.isClique ha hb hab with hadj | heq
          · exact hadj
          · exfalso
            have hv0_in : v0 ∈ C := by
              have h0 : v0 ∈ s(a, b) := heq ▸ (by simp [v0])
              rcases Sym2.mem_iff.mp h0 with rfl | rfl <;> assumption
            have hv2_in : v2 ∈ C := by
              have h2 : v2 ∈ s(a, b) := heq ▸ (by simp [v2])
              rcases Sym2.mem_iff.mp h2 with rfl | rfl <;> assumption
            exact hnot ⟨hv0_in, hv2_in⟩
        have hmap : ∀ x ∈ C, x.1 % 2 ∈ ({0, 1} : Finset ℕ) := fun x _ ↦ by
          have : x.1 % 2 < 2 := Nat.mod_lt x.1 (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hcard_lt : ({0, 1} : Finset ℕ).card < C.card := by
          rw [hC.card_eq]; exact (Finset.card_insert_le 0 {1}).trans_lt (by simp)
        obtain ⟨x, hx, y, hy, hxy, hmod⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmap
        exact (turanGraph_adj.mp (htur hx hy hxy)) hmod
      have her_card : ((C.erase v0).erase v2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv02.symm, hv02_mem.2⟩),
          Finset.card_erase_of_mem hv02_mem.1, hC.card_eq]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her_card
      have hw_er : w ∈ (C.erase v0).erase v2 := hw_eq ▸ Finset.mem_singleton_self w
      have hw2 : w ≠ v2 := (Finset.mem_erase.mp hw_er).1
      have hw0 : w ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).1
      have hwC : w ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).2
      have hw_odd : w.1 % 2 = 1 := by
        rcases hC.isClique hv02_mem.1 hwC hw0.symm with hadj | heq
        · simp only [turanGraph_adj, v0] at hadj; omega
        · exfalso
          rcases Sym2.mem_iff.mp (heq ▸ by simp : w ∈ s(v0, v2)) with rfl | rfl
          · exact hw0 rfl
          · exact hw2 rfl
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_odd⟩, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl)
        · exact hv02_mem.1
        · exact hv02_mem.2
        · exact hwC
      · intro hx; by_cases hx0 : x = v0
        · exact Or.inl hx0
        · by_cases hx2 : x = v2
          · exact Or.inr (Or.inl hx2)
          · have hx_er : x ∈ (C.erase v0).erase v2 :=
              Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx0, hx⟩⟩
            rw [hw_eq, Finset.mem_singleton] at hx_er; exact Or.inr (Or.inr hx_er)
    have hodd_le : oddV.card ≤ m := by
      let g : oddV → Fin m := fun x ↦ ⟨x.1.1 / 2, by omega⟩
      have hinj : Function.Injective g := fun x y hxy ↦ Subtype.ext (Fin.ext (by
        have hx1 : x.1.1 % 2 = 1 := (Finset.mem_filter.mp x.2).2
        have hy1 : y.1.1 % 2 = 1 := (Finset.mem_filter.mp y.2).2
        have hq : x.1.1 / 2 = y.1.1 / 2 := Fin.ext_iff.mp hxy; omega))
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hinj
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hodd_le)

private lemma not_literal_tau_r_of_witness {N m : ℕ} (hm8 : 8 ≤ m) (hNm : 2 * m ≥ N)
    (hN : ∀ n ≥ N,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        #G.edgeFinset = turanNumber n 2 + 1 →
        3 ≤ cliqueCoveringNumber G 2 →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          FamilyH 2 3 1 H ∧ #(H.cliqueFinset (2 + 1)) ≤ #(G.cliqueFinset (2 + 1))) :
    False := by
  obtain ⟨hedge, hcov, hG_clq⟩ := turanPlusEdge_props m hm8
  obtain ⟨H, hHdec, hfam, hHclq⟩ := hN (2 * m) hNm (Fin (2 * m))
    (turanPlusEdge (2 * m) (by omega)) (Fintype.card_fin (2 * m)) hedge hcov
  obtain ⟨c, hc⟩ := (familyH_def 2 3 1 H).mp hfam
  have hcm_gt : (turanNumber (Fintype.card (Fin (2 * m))) 2 : ℝ) - 3 <
      (#(completeMultipartite c).edgeFinset : ℝ) := by
    rw [Fintype.card_fin]
    have h1 := card_edgeFinset_add_card_missingCrossEdges H c
    rw [hc.edge_card, hc.classEdges_card, Fintype.card_fin] at h1
    have h2 : (turanNumber (2 * m) 2 : ℝ) ≤ (#(completeMultipartite c).edgeFinset : ℝ) + 2 := by
      exact_mod_cast (by omega : turanNumber (2 * m) 2 ≤ #(completeMultipartite c).edgeFinset + 2)
    linarith
  have habs := abs_part_card_sub_div_lt (by omega : 2 ≤ 2) c (C := 3) (m := 4)
    (by positivity) (by norm_num) hcm_gt
  have hL : ∀ i : Fin 2, m - 3 ≤ #(Finset.univ.filter fun v ↦ c v = i) := fun i ↦ by
    obtain ⟨hlo, _⟩ := abs_lt.mp (habs i)
    have hdiv : (Fintype.card (Fin (2 * m)) : ℝ) / ((2 : ℕ) : ℝ) = (m : ℝ) := by
      rw [Fintype.card_fin]; push_cast; ring
    rw [hdiv] at hlo
    have hsub : ((m - 4 : ℕ) : ℝ) = (m : ℝ) - 4 := by
      exact_mod_cast (show ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 by omega)
    have hlt : m - 4 < #(Finset.univ.filter fun v ↦ c v = i) :=
      Nat.cast_lt.mp (by linarith :
        ((m - 4 : ℕ) : ℝ) < (#(Finset.univ.filter fun v ↦ c v = i) : ℝ))
    omega
  have hH_ge := card_cliqueFinset_ge_of_more_than_s_classEdges H (by omega : 2 ≤ 2) c
    (M := 2) hL (by simpa using hc.missingCrossEdges_le)
  rw [hc.classEdges_card] at hH_ge
  have h3m : 3 * (m - 3 - 2) ^ (2 - 1) ≤ m := hH_ge.trans (hHclq.trans hG_clq)
  simp only [Nat.reduceSub, pow_one] at h3m
  omega

/-- Case-1 counterexample to the literal `τ_r(G) ≥ s` binder in `Katona.tex:190`: for
`r = 2`, `t = 1`, `s = 3`, and even `n = 2m ≥ max N 16`, adding one edge `{0, 2}` inside the
even part of `T_{n, 2}` gives `e(G) = t_2(n) + 1` and `τ_2(G) ≥ m ≥ 3`, yet `G` has only `m`
triangles whereas any `H ∈ ℋ(2, 3, 1)` has at least `3(m - 5) > m` triangles. -/
theorem not_propositionmainclique_literal_tau_r :
    ¬ (∀ r t s : ℕ, 2 ≤ r → 0 < t → t < s → ∃ N : ℕ, ∀ n ≥ N,
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n →
          #G.edgeFinset = turanNumber n r + t →
          s ≤ cliqueCoveringNumber G r →
          ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
            FamilyH r s t H ∧ #(H.cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1))) := by
  intro h
  obtain ⟨N, hN⟩ := h 2 1 3 (by omega) (by omega) (by omega)
  exact not_literal_tau_r_of_witness (by omega) (by omega : 2 * (N + 8) ≥ N) hN

/-- Unconditional non-vacuity witness for `propositionmainclique` (`r = 2`, `t = 1`, `s = 2`):
for all `n ≥ 6`, deleting `{0, 1}` and adding `{0, 2}` and `{1, 3}` in `T_{n, 2}` yields an
`n`-vertex graph with `t_2(n) + 1` edges and `2 ≤ τ_3(G)` (via vertex-disjoint triangles
`{0, 2, 5}` and `{1, 3, 4}`). -/
theorem propositionmainclique_nonvacuous :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        Fintype.card (Fin n) = n ∧
        #G.edgeFinset = turanNumber n 2 + 1 ∧
        2 ≤ cliqueCoveringNumber G 3 := by
  refine ⟨6, fun n hn ↦ ?_⟩
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩
  let v4 : Fin n := ⟨4, by omega⟩; let v5 : Fin n := ⟨5, by omega⟩
  have hne_val : ∀ {a b : Fin n}, a.1 ≠ b.1 → a ≠ b := fun h hab ↦ h (congrArg Fin.val hab)
  have hne_pair : ∀ {a b c d : Fin n}, a.1 ≠ c.1 → a.1 ≠ d.1 → s(a, b) ≠ s(c, d) :=
    fun {a _ c d} hac had h ↦ (Sym2.mem_iff.mp (h ▸ by simp : a ∈ s(c, d))).elim
      (fun ha ↦ hac (congrArg Fin.val ha)) (fun ha ↦ had (congrArg Fin.val ha))
  have hne_pair' : ∀ {a b c d : Fin n}, b.1 ≠ c.1 → b.1 ≠ d.1 → s(a, b) ≠ s(c, d) :=
    fun {_ _ _ _} hbc hbd h ↦ hne_pair hbc hbd (Sym2.eq_swap.trans h)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦
        ((turanGraph n 2).Adj i j ∧ s(i, j) ≠ s(v0, v1)) ∨
          s(i, j) = s(v0, v2) ∨ s(i, j) = s(v1, v3)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩)
        (·.elim (fun h ↦ Or.inr (Or.inl (by rwa [Sym2.eq_swap])))
          (fun h ↦ Or.inr (Or.inr (by rwa [Sym2.eq_swap]))))⟩
      loopless := ⟨fun i h ↦ h.elim (fun ⟨h1, _⟩ ↦ (turanGraph n 2).loopless.irrefl i h1)
        (·.elim
          (fun h ↦ by
            have h0 : v0 = i := by simpa using (h ▸ (by simp : v0 ∈ s(v0, v2)) : v0 ∈ s(i, i))
            have h2 : v2 = i := by simpa using (h ▸ (by simp : v2 ∈ s(v0, v2)) : v2 ∈ s(i, i))
            exact hne_val (by dsimp [v0, v2]; omega) (h0.trans h2.symm))
          (fun h ↦ by
            have h1 : v1 = i := by simpa using (h ▸ (by simp : v1 ∈ s(v1, v3)) : v1 ∈ s(i, i))
            have h3 : v3 = i := by simpa using (h ▸ (by simp : v3 ∈ s(v1, v3)) : v3 ∈ s(i, i))
            exact hne_val (by dsimp [v1, v3]; omega) (h1.trans h3.symm)))⟩ }
  let hGdec : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  refine ⟨G, hGdec, Fintype.card_fin n, ?_, ?_⟩
  · have h01 : s(v0, v1) ∈ (turanGraph n 2).edgeFinset := by
      simp [SimpleGraph.mem_edgeFinset, turanGraph_adj, v0, v1]
    have h02 : s(v0, v2) ∉ (turanGraph n 2).edgeFinset := by
      simp [SimpleGraph.mem_edgeFinset, turanGraph_adj, v0, v2]
    have h13 : s(v1, v3) ∉ (turanGraph n 2).edgeFinset := by
      simp [SimpleGraph.mem_edgeFinset, turanGraph_adj, v1, v3]
    have h02_13 : s(v0, v2) ≠ s(v1, v3) := hne_pair (by dsimp [v0, v1]; omega)
      (by dsimp [v0, v3]; omega)
    have hset : G.edgeFinset =
        insert s(v0, v2) (insert s(v1, v3) ((turanGraph n 2).edgeFinset.erase s(v0, v1))) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset]
      change (((turanGraph n 2).Adj a b ∧ s(a, b) ≠ s(v0, v1)) ∨
          s(a, b) = s(v0, v2) ∨ s(a, b) = s(v1, v3)) ↔
        s(a, b) = s(v0, v2) ∨ s(a, b) = s(v1, v3) ∨
          s(a, b) ≠ s(v0, v1) ∧ (turanGraph n 2).Adj a b
      tauto
    rw [hset, Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim h02_13
        fun h' ↦ h02 (Finset.mem_of_mem_erase h')),
      Finset.card_insert_of_notMem (fun h ↦ h13 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem h01]
    have hpos : 1 ≤ #(turanGraph n 2).edgeFinset := Finset.card_pos.mpr ⟨s(v0, v1), h01⟩
    change (#(turanGraph n 2).edgeFinset - 1) + 1 + 1 = #(turanGraph n 2).edgeFinset + 1
    omega
  · rw [le_cliqueCoveringNumber_iff G (by omega : 1 ≤ 3) 2]
    intro S hS; rw [isCliqueCoveringSet_def] at hS
    let T1 : Finset (Fin n) := {v0, v2, v5}; let T2 : Finset (Fin n) := {v1, v3, v4}
    have hT1 : G.IsNClique 3 T1 := by
      refine ⟨fun a ha b hb hab ↦ ?_, by
        rw [Finset.card_insert_of_notMem (by simp [v0, v2, v5, Fin.ext_iff]),
          Finset.card_pair (hne_val (by dsimp [v2, v5]; omega))]⟩
      simp only [T1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨by simp [turanGraph_adj, v0, v5],
          hne_pair' (by dsimp [v5, v0]; omega) (by dsimp [v5, v1]; omega)⟩
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact (hab rfl).elim
      · exact Or.inl ⟨by simp [turanGraph_adj, v2, v5],
          hne_pair (by dsimp [v2, v0]; omega) (by dsimp [v2, v1]; omega)⟩
      · exact Or.inl ⟨by simp [turanGraph_adj, v5, v0],
          hne_pair (by dsimp [v5, v0]; omega) (by dsimp [v5, v1]; omega)⟩
      · exact Or.inl ⟨by simp [turanGraph_adj, v5, v2],
          hne_pair (by dsimp [v5, v0]; omega) (by dsimp [v5, v1]; omega)⟩
      · exact (hab rfl).elim
    have hT2 : G.IsNClique 3 T2 := by
      refine ⟨fun a ha b hb hab ↦ ?_, by
        rw [Finset.card_insert_of_notMem (by simp [v1, v3, v4, Fin.ext_iff]),
          Finset.card_pair (hne_val (by dsimp [v3, v4]; omega))]⟩
      simp only [T2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨by simp [turanGraph_adj, v1, v4],
          hne_pair' (by dsimp [v4, v0]; omega) (by dsimp [v4, v1]; omega)⟩
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact (hab rfl).elim
      · exact Or.inl ⟨by simp [turanGraph_adj, v3, v4],
          hne_pair (by dsimp [v3, v0]; omega) (by dsimp [v3, v1]; omega)⟩
      · exact Or.inl ⟨by simp [turanGraph_adj, v4, v1],
          hne_pair (by dsimp [v4, v0]; omega) (by dsimp [v4, v1]; omega)⟩
      · exact Or.inl ⟨by simp [turanGraph_adj, v4, v3],
          hne_pair (by dsimp [v4, v0]; omega) (by dsimp [v4, v1]; omega)⟩
      · exact (hab rfl).elim
    have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [T1, T2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with h1 | h1 | h1 <;> rcases hx2 with h2 | h2 | h2 <;>
        exact absurd (congrArg Fin.val (h1.symm.trans h2))
          (by dsimp [v0, v1, v2, v3, v4, v5]; omega)
    obtain ⟨x, hx1, hxS⟩ := hS T1 hT1; obtain ⟨y, hy2, hyS⟩ := hS T2 hT2
    exact Finset.one_lt_card.mpr
      ⟨x, hxS, y, hyS, fun hxy ↦ Finset.disjoint_left.mp hdisj hx1 (hxy ▸ hy2)⟩

end Papers.arxiv_2003_12917
