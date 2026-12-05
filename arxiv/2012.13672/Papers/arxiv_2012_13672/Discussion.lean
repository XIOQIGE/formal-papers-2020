module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor J. W. Guo, Ji-Cai Liu, Michael J.
   Schlosser, "An extension of a supercongruence of Long and Ramakrishna", arXiv:2012.13672,
   https://arxiv.org/abs/2012.13672v1, DOI: https://doi.org/10.1090/proc/16179. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_13672.DiscussionConjectures

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Modulo-$p^2$ Proof of Conjecture 2 (`arXiv:2012.13672v1`)

Completes the formalization of Section 4 (, lines 566–568) of Victor J. W. Guo,
Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of Long and Ramakrishna*
(`arXiv:2012.13672v1`), proving the remark that Conjecture 2 (`\eqref{conj-3}`) holds modulo $p^2$
under standard Lean axioms via Liu's `₇F₆` to `₄F₃` transformation and Morita's $p$-adic Gamma
function, together with concrete witnesses at $(r, p) = (1, 7)$ and $(r, p) = (-1, 11)$.

## Main declarations

- `Papers.arxiv_2012_13672.conjectureTwo_mod_sq`
- `Papers.arxiv_2012_13672.conjectureTwo_mod_sq_witness_one_seven`
- `Papers.arxiv_2012_13672.conjectureTwo_mod_sq_witness_neg_one_eleven`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{conj-3}`, lines 566–568):
  `conjectureTwo_mod_sq`, `conjectureTwo_mod_sq_witness_one_seven`,
  `conjectureTwo_mod_sq_witness_neg_one_eleven`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

private lemma conj2_S4_qModEq {r : ℤ} {p n m : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hcop : Int.gcd r 3 = 1) (hbound : 3 - 2 * r ≤ (p : ℤ))
    (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r) (hm_eq : (m : ℤ) = 1 - r) (hm_lt_p : m < p) :
    Rat.QModEq p
      (Hypergeometric.terminatingGeneralized m
        ![-(m : ℚ), -(n : ℚ), 0 + 0 + 0 + 1 - m - 2 * ((r : ℚ) / 3),
          0 + 0 + 0 + 1 + n - m - (r : ℚ) / 3]
        ![0 + 0 + 1 - m - (r : ℚ) / 3, 0 + 0 + 1 - m - (r : ℚ) / 3,
          0 + 0 + 1 - m - (r : ℚ) / 3] 1)
      (∑ k ∈ Finset.range (m + 1),
        (ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
          ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)) ∧
    (∑ k ∈ Finset.range (m + 1),
      (ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
        ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)) ∈
      Rat.pLocalSubring p := by
  obtain ⟨hr3_mem, hp3_mem, hp3_mod0⟩ := conj2_div_three_setup (p := p) (by omega) r
  have hterm : ∀ k ∈ Finset.range (m + 1),
      Rat.QModEq p
        (Hypergeometric.generalizedCoeff
          ![-(m : ℚ), -(n : ℚ), 0 + 0 + 0 + 1 - m - 2 * ((r : ℚ) / 3),
            0 + 0 + 0 + 1 + n - m - (r : ℚ) / 3]
          ![0 + 0 + 1 - m - (r : ℚ) / 3, 0 + 0 + 1 - m - (r : ℚ) / 3,
            0 + 0 + 1 - m - (r : ℚ) / 3] 1 k)
        ((ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
          ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)) ∧
      ((ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
        ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)) ∈
          Rat.pLocalSubring p := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmQ : (m : ℚ) = 1 - (r : ℚ) := by exact_mod_cast hm_eq
    have hnQ : (3 : ℚ) * (n : ℚ) = (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
    have h1k : (ascPochhammer ℚ k).eval 1 = (k.factorial : ℚ) := ascPochhammer_eval_one_eq_fac k
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three, one_pow,
      mul_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [show -(m : ℚ) = (r : ℚ) - 1 by linarith,
      show -(n : ℚ) = (r : ℚ) / 3 - (p : ℚ) / 3 by linarith,
      show (0 : ℚ) + 0 + 0 + 1 - (m : ℚ) - 2 * ((r : ℚ) / 3) = (r : ℚ) / 3 by linarith,
      show (0 : ℚ) + 0 + 0 + 1 + (n : ℚ) - (m : ℚ) - (r : ℚ) / 3 = (r : ℚ) / 3 + (p : ℚ) / 3
        by linarith,
      show (0 : ℚ) + 0 + 1 - (m : ℚ) - (r : ℚ) / 3 = 2 * (r : ℚ) / 3 by linarith,
      show (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3) *
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3) *
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3) =
          (ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) *
            ((ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3) *
              (ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3))) by ring,
      show (k.factorial : ℚ) * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3) *
            (ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3) *
            (ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) =
          (ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3 by
        rw [h1k]; ring]
    have hfac_k_unit : ∃ hmem : (ascPochhammer ℚ k).eval 1 ∈ Rat.pLocalSubring p,
        IsUnit (⟨(ascPochhammer ℚ k).eval 1, hmem⟩ : Rat.pLocalSubring p) := by
      have hU := factorial_isUnit_pLocalSubring (p := p) (lt_of_le_of_lt hkm hm_lt_p)
      refine ⟨by simp [h1k], ?_⟩
      convert hU using 1; exact Subtype.ext (by simp [h1k])
    have h2r3_k_unit := conj2_two_r3_isUnit (p := p) hp7 hcop hbound (by omega : (k : ℤ) ≤ 1 - r)
    have hden_k_mem : (ascPochhammer ℚ k).eval 1 *
        ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3 ∈ Rat.pLocalSubring p :=
      hfac_k_unit.1.mul (h2r3_k_unit.1.pow 3)
    have hden_k_unit : IsUnit (⟨_, hden_k_mem⟩ : Rat.pLocalSubring p) :=
      hfac_k_unit.2.mul (h2r3_k_unit.2.pow 3)
    have hrm1_mem := ascPochhammer_mem_pLocalSubring
      (Rat.mem_pLocalSubring_iff.mpr (by simp : Rat.IsModIntegral p ((r : ℚ) - 1))) k
    have hpair_p1 := (ascPochhammer_mul_sub_add_qModEq hr3_mem hp3_mem hp3_mod0 k).of_dvd
      (dvd_pow_self p (by omega))
    have hnum_k_mod : Rat.QModEq (p ^ 1) ((ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
        ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3 +
          (p : ℚ) / 3) * (ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3))))
        ((ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3) := by
      have h1 := hpair_p1.mul_left (Rat.mem_pLocalSubring_iff.mp
        (ascPochhammer_mem_pLocalSubring hr3_mem k))
      simpa [pow_one, pow_succ, mul_assoc] using h1.mul_left (Rat.mem_pLocalSubring_iff.mp hrm1_mem)
    have hnum_k_mem := hrm1_mem.mul ((ascPochhammer_mem_pLocalSubring hr3_mem k).mul
      ((ascPochhammer_mem_pLocalSubring (hr3_mem.add hp3_mem) k).mul
        (ascPochhammer_mem_pLocalSubring (hr3_mem.sub hp3_mem) k)))
    have hq_term : Rat.QModEq p
        ((ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3 + (p : ℚ) / 3) *
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3 - (p : ℚ) / 3))) /
          ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3))
        ((ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
          ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)) := by
      simpa [pow_one] using qModEq_div_of_isUnit hnum_k_mem hden_k_mem hden_k_mem
        hden_k_unit hden_k_unit hnum_k_mod (Rat.QModEq.refl _ _)
    have hrhs_mem : (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
        ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
        ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) ∈
          Rat.pLocalSubring p := by
      have hinv0 : ((ascPochhammer ℚ k).eval 1 *
          ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)⁻¹ ∈ Rat.pLocalSubring p := by
        rw [← eq_inv_of_mul_eq_one_right (congrArg Subtype.val hden_k_unit.mul_val_inv)]
        exact (hden_k_unit.unit⁻¹ : Units (Rat.pLocalSubring p)).val.2
      rw [div_eq_mul_inv]
      exact (hrm1_mem.mul ((ascPochhammer_mem_pLocalSubring hr3_mem k).pow 3)).mul hinv0
    exact ⟨hq_term, hrhs_mem⟩
  refine ⟨?_, Rat.mem_pLocalSubring_iff.mpr
    (Rat.isModIntegral_sum _ _ fun k hk ↦ Rat.mem_pLocalSubring_iff.mp (hterm k hk).2)⟩
  rw [Hypergeometric.terminatingGeneralized_def]
  exact Rat.QModEq.sum _ fun k hk ↦ (hterm k hk).1

private lemma conj2_gamma_norm_le_inv_p {r : ℤ} {p n : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hr1 : r ≤ 1) (hcop : Int.gcd r 3 = 1) (hdiv : (3 : ℤ) ∣ (p : ℤ) - r)
    (hbound : 3 - 2 * r ≤ (p : ℤ)) (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r) (hn_lt_p : n < p) :
    ‖8 * (((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3) : ℚ) : ℚ_[p]) ^ 3 /
        (((ascPochhammer ℚ n).eval 1 : ℚ) : ℚ_[p]) ^ 3 -
      ((-1 : ℚ_[p]) ^ r * 8 * (r : ℚ_[p]) / 3 *
        ((PadicInt.moritaGamma (p := p)
            (PadicInt.liftRat (1 + (r : ℚ) / 3)
              (not_dvd_den_of_eq_div_three hp.out (by omega : 3 < p) (n := 3 + r)
                (by push_cast; ring))) : ℚ_[p]) ^ 2 /
          ((PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three hp.out (by omega : 3 < p) (n := 3 + 2 * r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 3 *
            (PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 - (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three hp.out (by omega : 3 < p) (n := 3 - r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
      (p : ℝ) ^ (-1 : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp_ndvd_3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hp_ndvd_r : ¬ (p : ℤ) ∣ r := conj2_not_dvd_p_of_bounds hp7 hr1 hcop hbound
  have hden1 := not_dvd_den_of_eq_div_three hp.out (by omega) (q := 1 + (r : ℚ) / 3) (n := 3 + r)
    (by push_cast; ring)
  have hden2 := not_dvd_den_of_eq_div_three hp.out (by omega) (q := 1 + 2 * (r : ℚ) / 3)
    (n := 3 + 2 * r) (by push_cast; ring)
  have hden3 := not_dvd_den_of_eq_div_three hp.out (by omega) (q := 1 - (r : ℚ) / 3) (n := 3 - r)
    (by push_cast; ring)
  have hden1p := not_dvd_den_of_eq_div_three hp.out (by omega) (q := 1 + ((p : ℚ) + (r : ℚ)) / 3)
    (n := 3 + (p : ℤ) + r) (by push_cast; ring)
  have hden3p := not_dvd_den_of_eq_div_three hp.out (by omega) (q := 1 + ((p : ℚ) - (r : ℚ)) / 3)
    (n := 3 + (p : ℤ) - r) (by push_cast; ring)
  have hden1_1 : ¬ p ∣ (1 : ℚ).den := by simp [hp.out.ne_one]
  let g1 : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (1 + (r : ℚ) / 3) hden1)
  let g2 : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3) hden2)
  let g3 : ℤ_[p] := PadicInt.moritaGamma (PadicInt.liftRat (1 - (r : ℚ) / 3) hden3)
  let g1' : ℤ_[p] :=
    PadicInt.moritaGamma (PadicInt.liftRat (1 + ((p : ℚ) + (r : ℚ)) / 3) hden1p)
  let g3' : ℤ_[p] :=
    PadicInt.moritaGamma (PadicInt.liftRat (1 + ((p : ℚ) - (r : ℚ)) / 3) hden3p)
  let x1 : ℤ_[p] := PadicInt.liftRat ((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3))
    (PadicInt.not_dvd_den_ascPochhammer_eval hden2 n)
  let x2 : ℤ_[p] := PadicInt.liftRat ((ascPochhammer ℚ n).eval 1)
    (PadicInt.not_dvd_den_ascPochhammer_eval hden1_1 n)
  have h3nQ : (3 : ℚ) * (n : ℚ) = (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
  have hx1_poch : x1 * g2 = (-1 : ℤ_[p]) ^ n * g1' := by
    have hnd : ∀ j < n,
        ¬ (p : ℤ_[p]) ∣ PadicInt.liftRat (1 + 2 * (r : ℚ) / 3) hden2 + (j : ℤ_[p]) :=
      fun j hj ↦ not_dvd_padicInt_liftRat_add_nat 3 (by decide) hp_ndvd_3 hden2 (a := 3 + 2 * r)
        (by push_cast; ring) j
        (conj2_not_dvd_three_add_two_r_add_three_mul hp7 hr1 hcop hdiv hbound h3n hj)
    have hmul := PadicInt.ascPochhammer_eval_mul_moritaGamma hnd
    have harg : PadicInt.liftRat (1 + 2 * (r : ℚ) / 3) hden2 + (n : ℤ_[p]) =
        PadicInt.liftRat (1 + ((p : ℚ) + (r : ℚ)) / 3) hden1p := by
      apply PadicInt.ext
      rw [PadicInt.coe_add, PadicInt.coe_liftRat, PadicInt.coe_natCast, PadicInt.coe_liftRat]
      exact_mod_cast (by linarith : 1 + 2 * (r : ℚ) / 3 + n = 1 + (p + r) / 3)
    rw [PadicInt.ascPochhammer_eval_liftRat, harg] at hmul; exact hmul
  have hx2_poch : -x2 = (-1 : ℤ_[p]) ^ n * g3' := by
    have hnd : ∀ j < n, ¬ (p : ℤ_[p]) ∣ PadicInt.liftRat (1 : ℚ) hden1_1 + (j : ℤ_[p]) :=
      fun j hj ↦ not_dvd_padicInt_liftRat_add_nat 1 one_ne_zero hp.out.not_dvd_one hden1_1
        (a := 1) (by simp) j fun hd ↦ by
          have hNat : p ∣ 1 + j := Int.natCast_dvd.mp
            (by simpa [show ((1 : ℕ) : ℤ) = 1 from rfl, one_mul, ← Int.natCast_add] using hd)
          have := Nat.le_of_dvd (by omega) hNat; omega
    have hmul := PadicInt.ascPochhammer_eval_mul_moritaGamma hnd
    have harg : PadicInt.liftRat (1 : ℚ) hden1_1 + (n : ℤ_[p]) =
        PadicInt.liftRat (1 + ((p : ℚ) - (r : ℚ)) / 3) hden3p := by
      apply PadicInt.ext; rw [PadicInt.coe_add, PadicInt.coe_liftRat, PadicInt.coe_natCast,
        PadicInt.coe_liftRat]; exact_mod_cast (by linarith : (1 : ℚ) + n = 1 + (p - r) / 3)
    rw [PadicInt.ascPochhammer_eval_liftRat, harg, PadicInt.liftRat_one,
      PadicInt.moritaGamma_one] at hmul; simpa [x2, mul_neg, mul_one] using hmul
  have hx2_unit : IsUnit x2 := by
    rw [PadicInt.isUnit_liftRat_iff]; intro hd
    rw [ascPochhammer_eval_one_eq_fac] at hd
    exact prime_not_dvd_factorial_of_lt hp.out hn_lt_p (by simpa using hd)
  let r3 : ℤ_[p] :=
    PadicInt.liftRat ((r : ℚ) / 3) (not_dvd_den_of_eq_div_three hp.out (by omega) (n := r) rfl)
  let sgn : ℤ_[p] := if Even r then 1 else -1
  have hsgn_coe : (sgn : ℚ_[p]) = (-1 : ℚ_[p]) ^ r := by
    dsimp only [sgn]; rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte, PadicInt.coe_one]
      rw [show k + k = 2 * k by ring, zpow_mul]; norm_num
    · simp only [Int.not_even_two_mul_add_one k, ↓reduceIte, PadicInt.coe_neg, PadicInt.coe_one]
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
  have hr3_coe : (r3 : ℚ_[p]) = (r : ℚ_[p]) / 3 := by
    dsimp only [r3]; rw [PadicInt.coe_liftRat]; push_cast; rfl
  have hmain := padic_gamma_diff_norm_le g1 g1' g2 g3 g3' x1 x2 sgn r3 hx2_unit
    (PadicInt.isUnit_moritaGamma _) (PadicInt.isUnit_moritaGamma _) hx1_poch hx2_poch
    (dvd_moritaGamma_sub_of_div_three hp2 hp3 hden1p hden1 (k := 1) (by push_cast; ring))
    (dvd_moritaGamma_sub_of_div_three hp2 hp3 hden3p hden3 (k := 1) (by push_cast; ring))
    hsgn_coe hr3_coe (conj2_gamma_reflection_prod_coe hp2 (by omega) hp_ndvd_r hn_lt_p h3n)
  simpa [x1, x2, g1, g2, g3, PadicInt.coe_liftRat] using hmain

private lemma conj2_liu_rhs_pref_eq {r : ℤ} {p n m : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hr1 : r ≤ 1) (hcop : Int.gcd r 3 = 1) (hdiv : (3 : ℤ) ∣ (p : ℤ) - r)
    (hbound : 3 - 2 * r ≤ (p : ℤ)) (h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r)
    (hm_eq : (m : ℤ) = 1 - r) (ht2 : (ascPochhammer ℚ n).eval (((r : ℚ) / 3) / 2) ≠ 0) :
    (r : ℚ) * Hypergeometric.terminatingGeneralized n
        ![(r : ℚ) / 3, 1 + ((r : ℚ) / 3) / 2, -(n : ℚ), (r : ℚ) / 3 - 0, (r : ℚ) / 3 - 0,
          (r : ℚ) / 3 - 0, 1 - (r : ℚ) / 3 - m + n + 0 + 0 + 0]
        ![((r : ℚ) / 3) / 2, 1 + (r : ℚ) / 3 + n, 1 + 0, 1 + 0, 1 + 0,
          2 * ((r : ℚ) / 3) + m - n - 0 - 0 - 0] 1 =
      (p : ℚ) *
        ((((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ n).eval 1) ^ 3) *
          (((2 * (r : ℚ) / 3) ^ 3) / (((p : ℚ) + (r : ℚ)) / 3) ^ 3) *
          Hypergeometric.terminatingGeneralized m
            ![-(m : ℚ), -(n : ℚ), 0 + 0 + 0 + 1 - m - 2 * ((r : ℚ) / 3),
              0 + 0 + 0 + 1 + n - m - (r : ℚ) / 3]
            ![0 + 0 + 1 - m - (r : ℚ) / 3, 0 + 0 + 1 - m - (r : ℚ) / 3,
              0 + 0 + 1 - m - (r : ℚ) / 3] 1) := by
  have hp3 : 3 < p := by omega
  have hp_ndvd_3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) hp3
  have h3_ndvd_r : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hcop
  have hr_ne : (r : ℚ) ≠ 0 := fun h0 ↦ h3_ndvd_r ((by exact_mod_cast h0 : r = 0) ▸ dvd_zero _)
  have hpr_ne : (p : ℚ) + (r : ℚ) ≠ 0 := by
    have h0 : (0 : ℤ) < (p : ℤ) + r := by omega
    exact_mod_cast h0.ne'
  have hmQ : (m : ℚ) = 1 - (r : ℚ) := by exact_mod_cast hm_eq
  have hnQ : (3 : ℚ) * (n : ℚ) = (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
  let t : ℚ := (r : ℚ) / 3
  have htn : (ascPochhammer ℚ n).eval (1 + t + n) ≠ 0 := by
    rw [show 1 + t + (n : ℚ) = (((3 + (p : ℤ) : ℤ) : ℚ) / (3 : ℕ)) by
      dsimp [t]; push_cast; linarith]
    exact conj2_ascPochhammer_ne_zero_of_ne_zero 3 (by decide) fun j _ h ↦ by omega
  have h1_n : (ascPochhammer ℚ n).eval (1 + 0) ≠ 0 := by
    rw [add_zero, ascPochhammer_eval_one_eq_fac]
    exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2t : (ascPochhammer ℚ n).eval (2 * t + m - n - 0 - 0 - 0) ≠ 0 := by
    rw [show 2 * t + (m : ℚ) - (n : ℚ) - 0 - 0 - 0 = (((3 - (p : ℤ) : ℤ) : ℚ) / (3 : ℕ)) by
      dsimp [t]; push_cast; linarith]
    exact conj2_ascPochhammer_ne_zero_of_ne_zero 3 (by decide) fun j hj h ↦ by
      have hpd : p ∣ 3 * (j + 1) := by
        exact_mod_cast (show (p : ℤ) ∣ 3 * ((j : ℤ) + 1) from ⟨1, by push_cast at h; linarith⟩)
      rcases hp.out.dvd_mul.mp hpd with h3 | hj1
      · exact hp_ndvd_3 h3
      · have := Nat.le_of_dvd (by omega) hj1; omega
  have h2r3_m : (ascPochhammer ℚ m).eval (0 + 0 + 1 - m - t) ≠ 0 := by
    rw [show (0 : ℚ) + 0 + 1 - (m : ℚ) - t = ((2 * r : ℤ) : ℚ) / (3 : ℕ) by
      dsimp [t]; push_cast; linarith]
    exact conj2_ascPochhammer_ne_zero_of_ne_zero 3 (by decide) fun j _ h ↦ h3_ndvd_r (by omega)
  have h2r3_min : (ascPochhammer ℚ (min m n)).eval (0 + 0 + 1 - m - t) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le (min_le_left m n) h2r3_m
  have hpr3_ne : (0 : ℚ) + 0 + (n : ℚ) + 1 - (m : ℚ) - t ≠ 0 := by
    rw [show (0 : ℚ) + 0 + (n : ℚ) + 1 - (m : ℚ) - t = ((p : ℚ) + (r : ℚ)) / 3 by
      dsimp [t]; linarith]
    exact div_ne_zero hpr_ne (by norm_num)
  have hLiu := Hypergeometric.terminatingGeneralized_whipple_seven_six_liu n m t 0 0 0
    ht2 htn h1_n h1_n h1_n h2t h2r3_min h2r3_min h2r3_min hpr3_ne hpr3_ne hpr3_ne
  have hpref_cancel :
      (r : ℚ) * ((ascPochhammer ℚ n).eval (1 + t) /
          (ascPochhammer ℚ n).eval (0 + 0 + 0 + 1 - m - 2 * t)) = (p : ℚ) := by
    have h1t_eq : 1 + t = (3 + (r : ℚ)) / 3 := by dsimp [t]; ring
    have h1t_n : (ascPochhammer ℚ n).eval (1 + t) =
        (ascPochhammer ℚ (n - 1)).eval (1 + t) * ((p : ℚ) / 3) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, ascPochhammer_succ_eval]
      rw [show 1 + t + ((n - 1 : ℕ) : ℚ) = (p : ℚ) / 3 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; dsimp [t]; linarith]
    have hr3_n : (ascPochhammer ℚ n).eval (0 + 0 + 0 + 1 - m - 2 * t) =
        t * (ascPochhammer ℚ (n - 1)).eval (1 + t) := by
      rw [show (0 : ℚ) + 0 + 0 + 1 - (m : ℚ) - 2 * t = t by dsimp [t]; linarith]
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Hypergeometric.ascPochhammer_eval_succ_left]
      rw [add_comm t 1]
    have h1t_nm1_ne : (ascPochhammer ℚ (n - 1)).eval ((3 + (r : ℚ)) / 3) ≠ 0 := by
      rw [show (3 + (r : ℚ)) / 3 = (((3 + r : ℤ) : ℚ) / (3 : ℕ)) by push_cast; ring]
      exact conj2_ascPochhammer_ne_zero_of_ne_zero 3 (by decide) fun j _ h ↦
        h3_ndvd_r ⟨-(1 + (j : ℤ)), by push_cast at h ⊢; linarith⟩
    rw [h1t_n, hr3_n, h1t_eq]; dsimp [t]; field_simp [h1t_nm1_ne, hr_ne]
  rw [hLiu, show (0 : ℚ) + 0 + 2 - (m : ℚ) - t = 1 + 2 * (r : ℚ) / 3 by dsimp [t]; linarith,
    show (0 : ℚ) + 0 + 1 - (m : ℚ) - t = 2 * (r : ℚ) / 3 by dsimp [t]; linarith,
    show (0 : ℚ) + 0 + (n : ℚ) + 1 - (m : ℚ) - t = ((p : ℚ) + (r : ℚ)) / 3 by
      dsimp [t]; linarith, add_zero]
  let s4t : ℚ := Hypergeometric.terminatingGeneralized m
    ![-(m : ℚ), -(n : ℚ), 0 + 0 + 0 + 1 - m - 2 * t, 0 + 0 + 0 + 1 + n - m - t]
    ![2 * (r : ℚ) / 3, 2 * (r : ℚ) / 3, 2 * (r : ℚ) / 3] 1
  have hrearr :
      (r : ℚ) *
        ((((ascPochhammer ℚ n).eval (1 + t) * (ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3) *
              (ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3) *
              (ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3)) /
            ((ascPochhammer ℚ n).eval 1 * (ascPochhammer ℚ n).eval 1 *
              (ascPochhammer ℚ n).eval 1 *
              (ascPochhammer ℚ n).eval (0 + 0 + 0 + 1 - m - 2 * t))) *
          (((2 * (r : ℚ) / 3) * (2 * (r : ℚ) / 3) * (2 * (r : ℚ) / 3)) /
            ((((p : ℚ) + (r : ℚ)) / 3) * (((p : ℚ) + (r : ℚ)) / 3) *
              (((p : ℚ) + (r : ℚ)) / 3))) * s4t) =
        ((r : ℚ) * ((ascPochhammer ℚ n).eval (1 + t) /
            (ascPochhammer ℚ n).eval (0 + 0 + 0 + 1 - m - 2 * t))) *
          ((((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 /
              ((ascPochhammer ℚ n).eval 1) ^ 3) *
            (((2 * (r : ℚ) / 3) ^ 3) / (((p : ℚ) + (r : ℚ)) / 3) ^ 3) * s4t) := by ring
  rw [show Hypergeometric.terminatingGeneralized m
      ![-(m : ℚ), -(n : ℚ), 0 + 0 + 0 + 1 - m - 2 * t, 0 + 0 + 0 + 1 + n - m - t]
      ![2 * (r : ℚ) / 3, 2 * (r : ℚ) / 3, 2 * (r : ℚ) / 3] 1 = s4t from rfl,
    hrearr, hpref_cancel]

/-- **Congruence modulo $p^2$ for $p \equiv r \pmod 3$**:
for every integer $r \le 1$ coprime to $3$ and every prime $p \ge 7$ satisfying $p \equiv r \pmod 3$
and $p \ge 3 - 2r$,
$\sum_{k=0}^{p-1} (6k + r)\left(\frac{(r/3)_k}{k!}\right)^6 \equiv
\frac{(-1)^r 8 r p}{3}
\frac{\Gamma_p(1 + r/3)^2}{\Gamma_p(1 + 2r/3)^3 \Gamma_p(1 - r/3)^4}
\sum_{k=0}^{1-r} \frac{(r-1)_k (r/3)_k^3}{(1)_k (2r/3)_k^3} \pmod{p^2}$. -/
theorem conjectureTwo_mod_sq
    (r : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr1 : r ≤ 1)
    (hcop : Int.gcd r 3 = 1) (hdiv : (3 : ℤ) ∣ (p : ℤ) - r) (hbound : 3 - 2 * r ≤ (p : ℤ)) :
    ‖((∑ k ∈ Finset.range p,
        (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[p]) -
      ((((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 *
          ∑ k ∈ Finset.range ((1 - r).toNat + 1),
            (ascPochhammer ℚ k).eval ((r : ℚ) - 1) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ k).eval 1 *
              ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[p]) *
        ((PadicInt.moritaGamma (p := p)
            (PadicInt.liftRat (1 + (r : ℚ) / 3)
              (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + r)
                (by push_cast; ring))) : ℚ_[p]) ^ 2 /
          ((PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + 2 * r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 3 *
            (PadicInt.moritaGamma (p := p)
              (PadicInt.liftRat (1 - (r : ℚ) / 3)
                (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 - r)
                  (by push_cast; ring))) : ℚ_[p]) ^ 4)))‖ ≤
      (p : ℝ) ^ (-2 : ℤ) := by
  have hp3 : 3 < p := by omega
  have hp_ndvd_3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) hp3
  have h3_ndvd_r : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hcop
  let n : ℕ := ((p : ℤ) - r).toNat / 3
  let m : ℕ := (1 - r).toNat
  have h3n : (3 : ℤ) * (n : ℤ) = (p : ℤ) - r := by
    have hdivNat : 3 ∣ ((p : ℤ) - r).toNat := by
      obtain ⟨q, hq⟩ := hdiv; refine ⟨q.toNat, ?_⟩
      have : 0 ≤ q := by nlinarith
      omega
    have hmul : 3 * n = ((p : ℤ) - r).toNat := Nat.mul_div_cancel' hdivNat; omega
  have hn_lt_p : n < p := by omega
  have hm_eq : (m : ℤ) = 1 - r := by omega
  have hm_lt_p : m < p := by omega
  have hr_ne : (r : ℚ) ≠ 0 := fun h0 ↦ h3_ndvd_r ((by exact_mod_cast h0 : r = 0) ▸ dvd_zero _)
  let t : ℚ := (r : ℚ) / 3
  have ht2 : (ascPochhammer ℚ n).eval (t / 2) ≠ 0 := by
    rw [show t / 2 = ((r : ℚ) / (6 : ℕ)) by dsimp [t]; ring]
    exact conj2_ascPochhammer_ne_zero_of_ne_zero 6 (by decide) fun j _ h ↦ h3_ndvd_r (by omega)
  let lhsConj2 : ℚ := ∑ k ∈ Finset.range p,
    (6 * (k : ℚ) + (r : ℚ)) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6
  let S4 : ℚ := Hypergeometric.terminatingGeneralized m
    ![-(m : ℚ), -(n : ℚ), 0 + 0 + 0 + 1 - m - 2 * t, 0 + 0 + 0 + 1 + n - m - t]
    ![0 + 0 + 1 - m - t, 0 + 0 + 1 - m - t, 0 + 0 + 1 - m - t] 1
  let S4_0 : ℚ := ∑ k ∈ Finset.range (m + 1),
    (ascPochhammer ℚ k).eval ((r : ℚ) - 1) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
      ((ascPochhammer ℚ k).eval 1 * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3)
  let remLiu : ℚ :=
    (((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 / ((ascPochhammer ℚ n).eval 1) ^ 3) *
      (((2 * (r : ℚ) / 3) ^ 3) / (((p : ℚ) + (r : ℚ)) / 3) ^ 3) * S4
  have hlhs_p2 : Rat.QModEq (p ^ 2) lhsConj2 ((p : ℚ) * remLiu) :=
    (conj2_liu_rhs_pref_eq hp7 hr1 hcop hdiv hbound h3n hm_eq ht2) ▸
      conj2_lhs_qModEq_sq hp7 hr_ne h3n hn_lt_p hm_eq ht2
  obtain ⟨hS4_mod, hS4_0_mem⟩ := conj2_S4_qModEq hp7 hcop hbound h3n hm_eq hm_lt_p
  have hp_ndvd_r : ¬ (p : ℤ) ∣ r := conj2_not_dvd_p_of_bounds hp7 hr1 hcop hbound
  have hr3_unit := pLocalSubring_isUnit_of_eq_div (p := p) (b := 3) (by decide) hp_ndvd_3
    (q := (r : ℚ) / 3) (a := r) (by simp) hp_ndvd_r
  have h12r3_mem : 1 + 2 * (r : ℚ) / 3 ∈ Rat.pLocalSubring p := by
    simpa [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc] using
      div_three_mem_pLocalSubring hp.out hp3 (3 + 2 * r)
  have hpoch_ratio_mem :
      ((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 / ((ascPochhammer ℚ n).eval 1) ^ 3 ∈
        Rat.pLocalSubring p := by
    rw [show ((ascPochhammer ℚ n).eval 1) ^ 3 = ((n.factorial ^ 3 : ℕ) : ℚ) by
      rw [ascPochhammer_eval_one_eq_fac]; push_cast; ring]
    exact ((ascPochhammer_mem_pLocalSubring h12r3_mem n).pow 3).div_natCast
      (pow_ne_zero 3 n.factorial_ne_zero)
      ((hp.out.coprime_iff_not_dvd.mpr
        (prime_not_dvd_factorial_of_lt hp.out hn_lt_p)).symm.pow_left 3)
  have h2r3_mem : 2 * (r : ℚ) / 3 ∈ Rat.pLocalSubring p := by
    simpa [Int.cast_mul, mul_div_assoc] using div_three_mem_pLocalSubring hp.out hp3 (2 * r)
  have hpr3_mem : ((p : ℚ) + (r : ℚ)) / 3 ∈ Rat.pLocalSubring p := by
    simpa [Int.cast_add, add_div] using div_three_mem_pLocalSubring hp.out hp3 (p + r)
  have hpr3_mod_r3 : Rat.QModEq p (((p : ℚ) + (r : ℚ)) / 3) ((r : ℚ) / 3) := by
    rw [show ((p : ℚ) + (r : ℚ)) / 3 = (r : ℚ) / 3 + (p : ℚ) / 3 by ring]
    simpa using (Rat.QModEq.refl p ((r : ℚ) / 3)).add (div_three_p_qModEq_zero hp.out hp3)
  have hpr3_unit : IsUnit (⟨((p : ℚ) + (r : ℚ)) / 3, hpr3_mem⟩ : Rat.pLocalSubring p) := by
    refine Rat.pLocalSubring_isUnit_of_dvd_sub hr3_unit.2 ?_
    have h1 := (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 1)
      (x := ⟨_, hpr3_mem⟩) (y := ⟨_, hr3_unit.1⟩)).mpr (by simpa using hpr3_mod_r3)
    simpa [pow_one] using h1
  have hmid_mod : Rat.QModEq p (((2 * (r : ℚ) / 3) ^ 3) / (((p : ℚ) + (r : ℚ)) / 3) ^ 3) 8 := by
    rw [show (8 : ℚ) = (2 * (r : ℚ) / 3) ^ 3 / ((r : ℚ) / 3) ^ 3 by field_simp [hr_ne]; ring]
    have hden_mod : Rat.QModEq (p ^ 1) ((((p : ℚ) + (r : ℚ)) / 3) ^ 3) (((r : ℚ) / 3) ^ 3) := by
      simpa [pow_one] using hpr3_mod_r3.pow (Rat.mem_pLocalSubring_iff.mp hpr3_mem) 3
    simpa [pow_one] using qModEq_div_of_isUnit (h2r3_mem.pow 3) (hpr3_mem.pow 3)
      (hr3_unit.1.pow 3) (by simpa using hpr3_unit.pow 3) (by simpa using hr3_unit.2.pow 3)
      (Rat.QModEq.refl _ _) hden_mod
  let midTarget : ℚ := 8 * (((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 /
    ((ascPochhammer ℚ n).eval 1) ^ 3) * S4_0
  have hrem_mod : Rat.QModEq p remLiu midTarget := by
    have hleft_mem := hpoch_ratio_mem.mul (Rat.mem_pLocalSubring_iff.mp
      (hmid_mod.isModIntegral_left (Rat.isModIntegral_natCast p 8)))
    have h2 := (hmid_mod.mul_left (Rat.mem_pLocalSubring_iff.mp hpoch_ratio_mem)).mul
      (Rat.mem_pLocalSubring_iff.mp hleft_mem) (Rat.mem_pLocalSubring_iff.mp hS4_0_mem) hS4_mod
    rwa [show ((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3) ^ 3 /
        (ascPochhammer ℚ n).eval 1 ^ 3 * 8) * S4_0 = midTarget by
      dsimp only [midTarget]; ring] at h2
  have hp_rem_mod : Rat.QModEq (p ^ 2) ((p : ℚ) * remLiu) ((p : ℚ) * midTarget) := by
    rw [show p ^ 2 = p * p from sq p]
    exact hrem_mod.mul_natCast_modulus (Rat.mem_pLocalSubring_iff.mp hrem_mod.1)
  have hnorm1 : ‖(lhsConj2 : ℚ_[p]) - (((p : ℚ) * midTarget : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
    norm_sub_le_of_qModEq (e := 2) (by omega) (hlhs_p2.trans hp_rem_mod)
  have hnorm2_base := conj2_gamma_norm_le_inv_p hp7 hr1 hcop hdiv hbound h3n hn_lt_p
  have hS4_norm : ‖(S4_0 : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one (hp.out.coprime_iff_not_dvd.mp
    (Rat.isModIntegral_iff.mp (Rat.mem_pLocalSubring_iff.mp hS4_0_mem)).symm)
  let G : ℚ_[p] := (PadicInt.moritaGamma (p := p) (PadicInt.liftRat (1 + (r : ℚ) / 3)
      (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + r)
        (by push_cast; ring))) : ℚ_[p]) ^ 2 /
    ((PadicInt.moritaGamma (p := p) (PadicInt.liftRat (1 + 2 * (r : ℚ) / 3)
      (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 + 2 * r)
        (by push_cast; ring))) : ℚ_[p]) ^ 3 *
    (PadicInt.moritaGamma (p := p) (PadicInt.liftRat (1 - (r : ℚ) / 3)
      (not_dvd_den_of_eq_div_three Fact.out (by omega : 3 < p) (n := 3 - r)
        (by push_cast; ring))) : ℚ_[p]) ^ 4)
  have hnorm2 : ‖(((p : ℚ) * midTarget : ℚ) : ℚ_[p]) -
      ((((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 * S4_0 : ℚ) : ℚ_[p]) * G)‖ ≤
      (p : ℝ) ^ (-2 : ℤ) := by
    rw [show (((p : ℚ) * midTarget : ℚ) : ℚ_[p]) -
          ((((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 * S4_0 : ℚ) : ℚ_[p]) * G) =
        (p : ℚ_[p]) * (S4_0 : ℚ_[p]) *
          (8 * (((ascPochhammer ℚ n).eval (1 + 2 * (r : ℚ) / 3) : ℚ) : ℚ_[p]) ^ 3 /
              (((ascPochhammer ℚ n).eval 1 : ℚ) : ℚ_[p]) ^ 3 -
            (-1 : ℚ_[p]) ^ r * 8 * (r : ℚ_[p]) / 3 * G) by
        dsimp only [midTarget]; push_cast; ring, norm_mul, norm_mul,
      show ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) from by simp]
    calc (p : ℝ) ^ (-1 : ℤ) * ‖(S4_0 : ℚ_[p])‖ * ‖_‖
        = (p : ℝ) ^ (-1 : ℤ) * (‖(S4_0 : ℚ_[p])‖ * _) := by ring
      _ ≤ (p : ℝ) ^ (-1 : ℤ) * (1 * (p : ℝ) ^ (-1 : ℤ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hS4_norm hnorm2_base (norm_nonneg _) zero_le_one)
            (by positivity)
      _ = (p : ℝ) ^ (-2 : ℤ) := by
          rw [one_mul, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero : (p : ℝ) ≠ 0)]; norm_num
  change ‖(lhsConj2 : ℚ_[p]) - (((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 * S4_0 : ℚ) : ℚ_[p]) *
      G‖ ≤ (p : ℝ) ^ (-2 : ℤ)
  rw [show (lhsConj2 : ℚ_[p]) - (((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 * S4_0 : ℚ) : ℚ_[p]) *
        G = ((lhsConj2 : ℚ_[p]) - (((p : ℚ) * midTarget : ℚ) : ℚ_[p])) +
      ((((p : ℚ) * midTarget : ℚ) : ℚ_[p]) -
        (((-1 : ℚ) ^ r * 8 * (r : ℚ) * (p : ℚ) / 3 * S4_0 : ℚ) : ℚ_[p]) * G) by ring]
  exact (Padic.nonarchimedean _ _).trans (max_le hnorm1 hnorm2)

section Witnesses

/-- Local primality instance for concrete $7$-adic witnesses. -/
local instance instFactPrimeSevenConj2 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Local primality instance for concrete $11$-adic witnesses. -/
local instance instFactPrimeElevenConj2 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete intended-domain witness for `conjectureTwo_mod_sq` at `r = 1, p = 7`. -/
theorem conjectureTwo_mod_sq_witness_one_seven :
    ‖((∑ k ∈ Finset.range 7,
        (6 * (k : ℚ) + ((1 : ℤ) : ℚ)) *
          ((ascPochhammer ℚ k).eval (((1 : ℤ) : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[7]) -
      ((((-1 : ℚ) ^ (1 : ℤ) * 8 * ((1 : ℤ) : ℚ) * (7 : ℚ) / 3 *
          ∑ k ∈ Finset.range ((1 - (1 : ℤ)).toNat + 1),
            (ascPochhammer ℚ k).eval (((1 : ℤ) : ℚ) - 1) *
              ((ascPochhammer ℚ k).eval (((1 : ℤ) : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ k).eval 1 *
              ((ascPochhammer ℚ k).eval (2 * ((1 : ℤ) : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[7]) *
        ((PadicInt.moritaGamma (p := 7)
            (PadicInt.liftRat (1 + ((1 : ℤ) : ℚ) / 3)
              (not_dvd_den_of_eq_div_three (by decide) (by decide) (n := 3 + 1)
                (by push_cast; ring))) : ℚ_[7]) ^ 2 /
          ((PadicInt.moritaGamma (p := 7)
              (PadicInt.liftRat (1 + 2 * ((1 : ℤ) : ℚ) / 3)
                (not_dvd_den_of_eq_div_three (by decide) (by decide) (n := 3 + 2 * 1)
                  (by push_cast; ring))) : ℚ_[7]) ^ 3 *
            (PadicInt.moritaGamma (p := 7)
              (PadicInt.liftRat (1 - ((1 : ℤ) : ℚ) / 3)
                (not_dvd_den_of_eq_div_three (by decide) (by decide) (n := 3 - 1)
                  (by push_cast; ring))) : ℚ_[7]) ^ 4)))‖ ≤
      (7 : ℝ) ^ (-2 : ℤ) :=
  conjectureTwo_mod_sq 1 7 (by decide) le_rfl (by decide) ⟨2, by norm_num⟩ (by norm_num)

/-- Concrete intended-domain witness for `conjectureTwo_mod_sq` with negative $r = -1$ and
$p = 11$ (exercising $1 - r = 2$ terms in the terminating ${}_4F_3$ sum). -/
theorem conjectureTwo_mod_sq_witness_neg_one_eleven :
    ‖((∑ k ∈ Finset.range 11,
        (6 * (k : ℚ) + ((-1 : ℤ) : ℚ)) *
          ((ascPochhammer ℚ k).eval (((-1 : ℤ) : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 : ℚ) : ℚ_[11]) -
      ((((-1 : ℚ) ^ (-1 : ℤ) * 8 * ((-1 : ℤ) : ℚ) * (11 : ℚ) / 3 *
          ∑ k ∈ Finset.range ((1 - (-1 : ℤ)).toNat + 1),
            (ascPochhammer ℚ k).eval (((-1 : ℤ) : ℚ) - 1) *
              ((ascPochhammer ℚ k).eval (((-1 : ℤ) : ℚ) / 3)) ^ 3 /
            ((ascPochhammer ℚ k).eval 1 *
              ((ascPochhammer ℚ k).eval (2 * ((-1 : ℤ) : ℚ) / 3)) ^ 3) : ℚ) : ℚ_[11]) *
        ((PadicInt.moritaGamma (p := 11)
            (PadicInt.liftRat (1 + ((-1 : ℤ) : ℚ) / 3)
              (not_dvd_den_of_eq_div_three (by decide) (by decide) (n := 3 + (-1))
                (by push_cast; ring))) : ℚ_[11]) ^ 2 /
          ((PadicInt.moritaGamma (p := 11)
              (PadicInt.liftRat (1 + 2 * ((-1 : ℤ) : ℚ) / 3)
                (not_dvd_den_of_eq_div_three (by decide) (by decide) (n := 3 + 2 * (-1))
                  (by push_cast; ring))) : ℚ_[11]) ^ 3 *
            (PadicInt.moritaGamma (p := 11)
              (PadicInt.liftRat (1 - ((-1 : ℤ) : ℚ) / 3)
                (not_dvd_den_of_eq_div_three (by decide) (by decide) (n := 3 - (-1))
                  (by push_cast; ring))) : ℚ_[11]) ^ 4)))‖ ≤
      (11 : ℝ) ^ (-2 : ℤ) :=
  conjectureTwo_mod_sq (-1) 11 (by decide) (by decide) (by decide) ⟨4, by norm_num⟩ (by norm_num)

end Witnesses

end Papers.arxiv_2012_13672
