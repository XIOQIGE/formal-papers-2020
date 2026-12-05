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

public import Papers.arxiv_2012_13672.Theorem1Local

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KarlssonMinton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Supercongruence for Truncated Hypergeometric Series (`arXiv:2012.13672v1`)

Completes the formalization of Theorem 1 (, `\eqref{eq:thm1}`) and Section 2 of
Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of
Long and Ramakrishna* (`arXiv:2012.13672v1`):

1. **`₄F₃` divisibility by $p^2$ (`whipple_six_five_four_three_dvd_sq`)**: lifts the balanced
   `₄F₃` sum on the right-hand side of Whipple's transformation to $\mathbb{Z}_{(p)}[i]$ and proves
   divisibility by $p^2$ via `Hypergeometric.terminatingGeneralized_karlssonMinton_four_three`.
2. **Main modulo-$p^4$ supercongruence (`theorem1_supercongruence`)**: handles the boundary case
   $p = 2, r = 1$ directly and combines `whipple_six_five_lhs_mod_pow_four`,
   `whipple_six_five_prefactor_dvd_sq`, and `whipple_six_five_four_three_dvd_sq` with monic
   descent (`NumberTheory.monicAdjoin_pow_dvd_of_dvd`) for odd primes $p$.
3. **Witnesses and Section 2 erratum counterexample**:
   `theorem1_supercongruence_witness_seven` at $(r, p) = (1, 7)$,
   `theorem1_supercongruence_witness_neg_one_thirteen` at $(r, p) = (-1, 13)$, and
   `whipple_six_five_prefactor_intermediate_eq_counterexample`.

## Main declarations

- `Papers.arxiv_2012_13672.whipple_six_five_four_three_dvd_sq`
- `Papers.arxiv_2012_13672.theorem1_supercongruence`
- `Papers.arxiv_2012_13672.theorem1_supercongruence_witness_seven`
- `Papers.arxiv_2012_13672.theorem1_supercongruence_witness_neg_one_thirteen`
- `Papers.arxiv_2012_13672.whipple_six_five_prefactor_intermediate_eq_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{eq:thm1}`, , `\eqref{eq:modp2}`):
  `whipple_six_five_four_three_dvd_sq`, `theorem1_supercongruence`,
  `theorem1_supercongruence_witness_seven`, `theorem1_supercongruence_witness_neg_one_thirteen`,
  `whipple_six_five_prefactor_intermediate_eq_counterexample`.

## Formalization Notes

In `main.tex` (`arXiv:2012.13672v1`, Section 2, lines 314–321), the
intermediate prefactor equality $(1 - 3 i p / 5)_n (1 + 3 i p / 5)_n = (1 + 9 p^2 / 25)_n$ does not
hold for $n \ge 2$ (counterexample at $r = 1, p = 7$, $n = 4$ in
`whipple_six_five_prefactor_intermediate_eq_counterexample`). The subsequent congruence
$\equiv 0 \pmod{p^2}$ and Theorem 1 itself remain valid, proved in
`whipple_six_five_prefactor_dvd_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-- **`₄F₃` divisibility by $p^2$ via Karlsson–Minton**: if $r \le 1$ is odd with
$\gcd(r, 5) = 1$ and $p$ is an odd prime satisfying $5 \mid 2 p + r$ and $5 - r \le 2 p$, then the
balanced `₄F₃` sum on the right-hand side of the Whipple specialization lifts to
$\mathbb{Z}_{(p)}[i]$ and is divisible by $p^2$ in $\mathbb{Z}_{(p)}[i]$. -/
theorem whipple_six_five_four_three_dvd_sq {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_odd : Odd r) (hr_coprime : Int.gcd r 5 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r)
    (hp_ge : (5 - r : ℤ) ≤ 2 * (p : ℤ)) :
    let n : ℕ := ((3 * (p : ℤ) - r) / 5).toNat
    let K := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))
    let iK : K := AdjoinRoot.root _
    ∃ rhs : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p))),
      NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly rhs =
        Hypergeometric.terminatingGeneralized n
          ![(5 - (r : K) - 6 * (p : K)) / 10, ((r : K) + 3 * iK * (p : K)) / 5,
            ((r : K) - 3 * iK * (p : K)) / 5, ((r : K) - 3 * (p : K)) / 5]
          ![(2 * (r : K) - 3 * (p : K)) / 5, ((r : K) + 5) / 10, (5 - 3 * (p : K)) / 5] 1 ∧
      (p : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p)))) ^ 2 ∣
        rhs := by
  intro n K iK
  let R := Rat.pLocalSubring p
  let S := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom R))
  let : Fact p.Prime := ⟨hp⟩
  let emb : S →+* K := NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly
  let ofS : R →+* S := AdjoinRoot.of _
  let iS : S := AdjoinRoot.root _
  have hp5 : p ≠ 5 := prime_ne_five_of_dvd hr_coprime hp_mod
  have h5p : ¬ (5 : ℤ) ∣ (p : ℤ) := prime_not_dvd_five_of_dvd hr_coprime hp_mod
  have h5cop : (5 : ℕ).Coprime p := coprime_five_of_prime_ne_five hp hp5
  have h10cop : (10 : ℕ).Coprime p := coprime_ten_of_odd_prime_ne_five hp hp2 hp5
  have hn_pos_lt := n_pos_and_lt_prime hr_le hp hp_mod hp_ge
  have hn_lt : n < p := hn_pos_lt.2
  have hn_eq_Z : 5 * (n : ℤ) = 3 * (p : ℤ) - r := five_mul_n_eq hr_le hp hp_mod
  let m₁ : ℕ := ((1 - r) / 2).toNat
  let m₂ : ℕ := ((2 * (p : ℤ) + r - 5) / 10).toNat
  let m₃ : ℕ := ((2 * (p : ℤ) + r - 5) / 5).toNat
  have hm₁_eq : 2 * (m₁ : ℤ) = 1 - r := by
    obtain ⟨t, ht⟩ := hr_odd
    have hdiv : (1 - r) / 2 = -t := by omega
    dsimp only [m₁]
    rw [hdiv, Int.toNat_of_nonneg (by omega)]
    omega
  have hm₂_eq : 10 * (m₂ : ℤ) = 2 * (p : ℤ) + r - 5 := by
    obtain ⟨t, ht⟩ := hr_odd
    obtain ⟨u, hu⟩ := hp_mod
    have h10 : (10 : ℤ) ∣ 2 * (p : ℤ) + r - 5 := ⟨(u - 1) / 2, by omega⟩
    obtain ⟨v, hv⟩ := h10
    have hdiv : (2 * (p : ℤ) + r - 5) / 10 = v := by
      rw [hv]
      exact Int.mul_ediv_cancel_left v (by decide)
    dsimp only [m₂]
    rw [hdiv, Int.toNat_of_nonneg (by omega), hv]
  have hm₃_eq : 5 * (m₃ : ℤ) = 2 * (p : ℤ) + r - 5 := by
    obtain ⟨u, hu⟩ := hp_mod
    have h5 : (5 : ℤ) ∣ 2 * (p : ℤ) + r - 5 := ⟨u - 1, by omega⟩
    obtain ⟨v, hv⟩ := h5
    have hdiv : (2 * (p : ℤ) + r - 5) / 5 = v := by
      rw [hv]
      exact Int.mul_ediv_cancel_left v (by decide)
    dsimp only [m₃]
    rw [hdiv, Int.toNat_of_nonneg (by omega), hv]
  have hmsum : m₁ + m₂ + m₃ < n := by omega
  let b₁R : R := ⟨((2 * r - 3 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ),
    int_div_nat_mem_pLocalSubring (2 * r - 3 * (p : ℤ)) (by decide) h5cop⟩
  let b₂R : R := ⟨((r + 5 : ℤ) : ℚ) / (10 : ℕ),
    int_div_nat_mem_pLocalSubring (r + 5) (by decide) h10cop⟩
  let b₃R : R := ⟨((5 - 3 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ),
    int_div_nat_mem_pLocalSubring (5 - 3 * (p : ℤ)) (by decide) h5cop⟩
  let r5 : R := ⟨(r : ℚ) / 5, int_div_nat_mem_pLocalSubring r (by decide) h5cop⟩
  let c15 : R := ⟨(1 : ℚ) / 5, int_div_nat_mem_pLocalSubring 1 (by decide) h5cop⟩
  let c35 : R := ⟨(3 : ℚ) / 5, int_div_nat_mem_pLocalSubring 3 (by decide) h5cop⟩
  have hb₁_unit : IsUnit ((ascPochhammer R m₁).eval b₁R) := by
    refine isUnit_ascPochhammer_eval fun j hj ↦ ?_
    have hEq : b₁R + (j : R) =
        ⟨((2 * r - 3 * (p : ℤ) + 5 * (j : ℤ) : ℤ) : ℚ) / (5 : ℕ),
          int_div_nat_mem_pLocalSubring (2 * r - 3 * (p : ℤ) + 5 * (j : ℤ)) (by decide) h5cop⟩ := by
      apply Subtype.ext
      change ((2 * r - 3 * (p : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ) + (j : ℚ) =
        ((2 * r - 3 * (p : ℤ) + 5 * (j : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)
      push_cast; ring
    rw [hEq]
    refine int_div_nat_isUnit_pLocalSubring (by decide) h5cop fun hdvd ↦ ?_
    have hdvd' : (p : ℤ) ∣ 2 * r + 5 * (j : ℤ) := by
      have hadd := dvd_add hdvd (dvd_mul_left (p : ℤ) 3)
      simpa [show 2 * r - 3 * (p : ℤ) + 5 * (j : ℤ) + 3 * (p : ℤ) = 2 * r + 5 * (j : ℤ) by ring]
        using hadd
    obtain ⟨t, ht⟩ := hdvd'
    have h5tp : (5 : ℤ) ∣ (t - 1) * (p : ℤ) := by
      obtain ⟨u, hu⟩ := hp_mod
      refine ⟨2 * u + (j : ℤ) - (p : ℤ), ?_⟩
      linarith
    have h5t : (5 : ℤ) ∣ t - 1 := by
      have h5prime : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
      exact (h5prime.dvd_or_dvd h5tp).resolve_right h5p
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hlo : -4 < t := by
      have hmul : (-4 : ℤ) * (p : ℤ) < t * (p : ℤ) := by linarith
      nlinarith
    have hhi : t < 1 := by
      have hj_le : (j : ℤ) ≤ (m₁ : ℤ) - 1 := by omega
      have hmul : 2 * (t * (p : ℤ)) < 2 * (1 * (p : ℤ)) := by linarith
      nlinarith
    omega
  have hb₂_unit : ∀ k ≤ n, IsUnit ((ascPochhammer R k).eval b₂R) := fun k hkn ↦ by
    refine isUnit_ascPochhammer_eval fun j hj ↦ ?_
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hEq : b₂R + (j : R) =
        ⟨((r + 5 + 10 * (j : ℤ) : ℤ) : ℚ) / (10 : ℕ),
          int_div_nat_mem_pLocalSubring (r + 5 + 10 * (j : ℤ)) (by decide) h10cop⟩ := by
      apply Subtype.ext
      change ((r + 5 : ℤ) : ℚ) / ((10 : ℕ) : ℚ) + (j : ℚ) =
        ((r + 5 + 10 * (j : ℤ) : ℤ) : ℚ) / ((10 : ℕ) : ℚ)
      push_cast; ring
    rw [hEq]
    refine int_div_nat_isUnit_pLocalSubring (by decide) h10cop fun hdvd ↦ ?_
    obtain ⟨w, hw⟩ := hr_odd
    have heven : (2 : ℤ) ∣ r + 5 + 10 * (j : ℤ) := ⟨w + 3 + 5 * (j : ℤ), by omega⟩
    obtain ⟨s, hs⟩ := hdvd
    have hs_even : (2 : ℤ) ∣ s := by
      have h2ps : (2 : ℤ) ∣ (p : ℤ) * s := hs ▸ heven
      have h2prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      have h2np : ¬ (2 : ℤ) ∣ (p : ℤ) := fun hd ↦ by
        have hdN : 2 ∣ p := by exact_mod_cast hd
        exact hp2 ((hp.eq_one_or_self_of_dvd 2 hdN).resolve_left (by decide)).symm
      exact (h2prime.dvd_or_dvd h2ps).resolve_left h2np
    obtain ⟨t, ht⟩ := hs_even
    have h2tp : 2 * t * (p : ℤ) = r + 5 + 10 * (j : ℤ) := by
      rw [ht] at hs; linarith
    have h5tp : (5 : ℤ) ∣ 2 * (t + 1) * (p : ℤ) := by
      obtain ⟨u, hu⟩ := hp_mod
      refine ⟨u + 1 + 2 * (j : ℤ), ?_⟩
      linarith
    have h5prime : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
    have h5t1 : (5 : ℤ) ∣ t + 1 := by
      have h1 := (h5prime.dvd_or_dvd h5tp).resolve_right h5p
      exact (h5prime.dvd_or_dvd h1).resolve_left (by decide)
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hlo : -1 < t := by
      have : 2 * (-1 : ℤ) * (p : ℤ) < 2 * t * (p : ℤ) := by linarith
      nlinarith
    have hhi : t < 4 := by
      have hj5 : 5 * (j : ℤ) ≤ 3 * (p : ℤ) - r - 5 := by omega
      have : 2 * t * (p : ℤ) < 2 * (4 : ℤ) * (p : ℤ) := by linarith
      nlinarith
    omega
  have hb₃_unit : ∀ k ≤ n, IsUnit ((ascPochhammer R k).eval b₃R) := fun k hkn ↦ by
    refine isUnit_ascPochhammer_eval fun j hj ↦ ?_
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hEq : b₃R + (j : R) =
        ⟨((5 * ((j : ℤ) + 1) - 3 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ),
          int_div_nat_mem_pLocalSubring (5 * ((j : ℤ) + 1) - 3 * (p : ℤ)) (by decide) h5cop⟩ := by
      apply Subtype.ext
      change ((5 - 3 * (p : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ) + (j : ℚ) =
        ((5 * ((j : ℤ) + 1) - 3 * (p : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)
      push_cast; ring
    rw [hEq]
    refine int_div_nat_isUnit_pLocalSubring (by decide) h5cop fun hdvd ↦ ?_
    have h5j : (p : ℤ) ∣ 5 * ((j : ℤ) + 1) := by
      have hadd := dvd_add hdvd (dvd_mul_left (p : ℤ) 3)
      simpa [show 5 * ((j : ℤ) + 1) - 3 * (p : ℤ) + 3 * (p : ℤ) = 5 * ((j : ℤ) + 1) by ring]
        using hadd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h5j with hp5' | hpj
    · have hp5N : p ∣ 5 := by exact_mod_cast hp5'
      exact hp5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5N |>.resolve_left hp.ne_one)
    · have hpjN : p ∣ j + 1 := by exact_mod_cast hpj
      have := Nat.le_of_dvd (Nat.succ_pos j) hpjN
      omega
  let den43 : ℕ → S := fun k ↦
    ofS ((k.factorial : R) * (ascPochhammer R m₁).eval b₁R *
      (ascPochhammer R k).eval b₂R * (ascPochhammer R k).eval b₃R)
  have hden43_unit : ∀ k ∈ Finset.range (n + 1), IsUnit (den43 k) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkp : k < p := lt_of_le_of_lt hkn hn_lt
    have hR : IsUnit ((k.factorial : R) * (ascPochhammer R m₁).eval b₁R *
        (ascPochhammer R k).eval b₂R * (ascPochhammer R k).eval b₃R) :=
      (((factorial_isUnit_pLocalSubring hkp).mul hb₁_unit).mul (hb₂_unit k hkn)).mul
        (hb₃_unit k hkn)
    exact hR.map ofS
  let num43 : ℕ → S := fun k ↦
    ofS ((ascPochhammer R m₁).eval (b₁R + (k : R)) * (ascPochhammer R k).eval (-(n : R))) *
      ((ascPochhammer S k).eval (ofS r5 + ofS c35 * iS * (p : S)) *
        (ascPochhammer S k).eval (ofS r5 - ofS c35 * iS * (p : S)))
  let numKM : ℕ → S := fun k ↦
    ofS ((ascPochhammer R m₁).eval (b₁R + (k : R)) * (ascPochhammer R k).eval (-(n : R))) *
      ((ascPochhammer S k).eval (ofS r5 + ofS c15 * (p : S)) *
        (ascPochhammer S k).eval (ofS r5 - ofS c15 * (p : S)))
  let term43 : ℕ → S := fun k ↦
    if hk : k ∈ Finset.range (n + 1) then udiv (num43 k) (den43 k) (hden43_unit k hk) else 0
  let termKM : ℕ → S := fun k ↦
    if hk : k ∈ Finset.range (n + 1) then udiv (numKM k) (den43 k) (hden43_unit k hk) else 0
  let rhs : S := ∑ k ∈ Finset.range (n + 1), term43 k
  let kmS : S := ∑ k ∈ Finset.range (n + 1), termKM k
  have hb₁K_ne : (ascPochhammer K n).eval ((2 * (r : K) - 3 * (p : K)) / 5) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : ((2 * (r : ℚ) - 3 * (p : ℚ) + 5 * (j : ℚ) : ℚ) : K) = 0 := by
        push_cast
        linear_combination 5 * h0
      have hZ : 2 * r - 3 * (p : ℤ) + 5 * (j : ℤ) = 0 := by exact_mod_cast hQ
      obtain ⟨u, hu⟩ := hp_mod
      have h57p : (5 : ℤ) ∣ 7 * (p : ℤ) := ⟨2 * u + (j : ℤ), by linarith⟩
      exact h5p (by omega)
  have hb₁K_m₁_ne : (ascPochhammer K m₁).eval ((2 * (r : K) - 3 * (p : K)) / 5) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega) hb₁K_ne
  have hb₂K_ne : (ascPochhammer K n).eval (((r : K) + 5) / 10) ≠ 0 := by
    have hU := ((hb₂_unit n le_rfl).map ofS).map emb
    have hEq : emb (ofS ((ascPochhammer R n).eval b₂R)) =
        (ascPochhammer K n).eval (((r : K) + 5) / 10) := by
      rw [map_ascPochhammer_eval, map_ascPochhammer_eval, monicAdjoinToRat_gauss_of_eq_ratCast]
      change (ascPochhammer K n).eval ((((r + 5 : ℤ) : ℚ) / (10 : ℕ) : ℚ) : K) = _
      push_cast; rfl
    rw [← hEq]
    exact hU.ne_zero
  have hb₃K_ne : (ascPochhammer K n).eval ((5 - 3 * (p : K)) / 5) ≠ 0 := by
    have hU := ((hb₃_unit n le_rfl).map ofS).map emb
    have hEq : emb (ofS ((ascPochhammer R n).eval b₃R)) =
        (ascPochhammer K n).eval ((5 - 3 * (p : K)) / 5) := by
      rw [map_ascPochhammer_eval, map_ascPochhammer_eval, monicAdjoinToRat_gauss_of_eq_ratCast]
      change (ascPochhammer K n).eval ((((5 - 3 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ) : ℚ) : K) = _
      push_cast; rfl
    rw [← hEq]
    exact hU.ne_zero
  have hφb₁ : emb (ofS b₁R) = (2 * (r : K) - 3 * (p : K)) / 5 := by
    rw [monicAdjoinToRat_gauss_of_int_div_nat p 5 (2 * r - 3 * (p : ℤ)) (by decide) h5cop]
    push_cast; rfl
  have hφb₂ : emb (ofS b₂R) = ((r : K) + 5) / 10 := by
    rw [monicAdjoinToRat_gauss_of_int_div_nat p 10 (r + 5) (by decide) h10cop]
    push_cast; rfl
  have hφb₃ : emb (ofS b₃R) = (5 - 3 * (p : K)) / 5 := by
    rw [monicAdjoinToRat_gauss_of_int_div_nat p 5 (5 - 3 * (p : ℤ)) (by decide) h5cop]
    push_cast; rfl
  have hφr5 : emb (ofS r5) = (r : K) / 5 := by
    simpa only [Nat.cast_ofNat] using
      monicAdjoinToRat_gauss_of_int_div_nat p 5 r (by decide) h5cop
  have hφc15 : emb (ofS c15) = 1 / 5 := by
    simpa only [Int.cast_one, Nat.cast_ofNat] using
      monicAdjoinToRat_gauss_of_int_div_nat p 5 1 (by decide) h5cop
  have hφc35 : emb (ofS c35) = 3 / 5 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      monicAdjoinToRat_gauss_of_int_div_nat p 5 3 (by decide) h5cop
  have hn_K : -(n : K) = ((r : K) - 3 * (p : K)) / 5 := by
    have hK : (5 : K) * (n : K) = 3 * (p : K) - (r : K) := by exact_mod_cast hn_eq_Z
    linear_combination -hK / 5
  have hm₁_K : (2 * (r : K) - 3 * (p : K)) / 5 + (m₁ : K) =
      (5 - (r : K) - 6 * (p : K)) / 10 := by
    have hK : (2 : K) * (m₁ : K) = 1 - (r : K) := by exact_mod_cast hm₁_eq
    linear_combination hK / 2
  have hm₂_K : ((r : K) + 5) / 10 + (m₂ : K) = ((r : K) + (p : K)) / 5 := by
    have hK : (10 : K) * (m₂ : K) = 2 * (p : K) + (r : K) - 5 := by exact_mod_cast hm₂_eq
    linear_combination hK / 10
  have hm₃_K : (5 - 3 * (p : K)) / 5 + (m₃ : K) = ((r : K) - (p : K)) / 5 := by
    have hK : (5 : K) * (m₃ : K) = 2 * (p : K) + (r : K) - 5 := by exact_mod_cast hm₃_eq
    linear_combination hK / 5
  have hφ_term : ∀ (k : ℕ) (hk : k ∈ Finset.range (n + 1)) (w₁ w₂ : K) (W : S),
      emb W = (ascPochhammer K k).eval w₁ * (ascPochhammer K k).eval w₂ →
      emb (udiv
          (ofS ((ascPochhammer R m₁).eval (b₁R + (k : R)) *
            (ascPochhammer R k).eval (-(n : R))) * W)
          (den43 k) (hden43_unit k hk)) =
        Hypergeometric.generalizedCoeff
          ![(5 - (r : K) - 6 * (p : K)) / 10, w₁, w₂, ((r : K) - 3 * (p : K)) / 5]
          ![(2 * (r : K) - 3 * (p : K)) / 5, ((r : K) + 5) / 10, (5 - 3 * (p : K)) / 5] 1 k := by
    intro k hk w₁ w₂ W hW
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hb₁k_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hb₁K_ne
    have hshift := Hypergeometric.ascPochhammer_eval_add_div
      ((2 * (r : K) - 3 * (p : K)) / 5) m₁ k hb₁K_m₁_ne hb₁k_ne
    rw [hm₁_K] at hshift
    rw [map_udiv, map_mul, hW]
    dsimp only [den43]
    simp only [map_mul, map_add, map_neg, map_natCast, map_ascPochhammer_eval,
      hφb₁, hφb₂, hφb₃, hn_K]
    rw [Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, one_pow, mul_one]
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hb₂k_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hb₂K_ne
    have hb₃k_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hb₃K_ne
    have hEq_a₁ : (ascPochhammer K k).eval ((5 - (r : K) - 6 * (p : K)) / 10) =
        (ascPochhammer K m₁).eval ((2 * (r : K) - 3 * (p : K)) / 5 + (k : K)) /
          (ascPochhammer K m₁).eval ((2 * (r : K) - 3 * (p : K)) / 5) *
        (ascPochhammer K k).eval ((2 * (r : K) - 3 * (p : K)) / 5) :=
      (div_eq_iff hb₁k_ne).mp hshift
    rw [hEq_a₁]
    field_simp [hkf, hb₁K_m₁_ne, hb₁k_ne, hb₂k_ne, hb₃k_ne]
  have hφi : emb iS = iK := NumberTheory.monicAdjoinToRat_root p NumberTheory.gaussPoly
  refine ⟨rhs, ?_, ?_⟩
  · rw [Hypergeometric.terminatingGeneralized_def, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [term43, dite_eq_left_of_eq_true (eq_true hk)]
    refine hφ_term k hk (((r : K) + 3 * iK * (p : K)) / 5) (((r : K) - 3 * iK * (p : K)) / 5) _ ?_
    simp only [map_mul, map_add, map_sub, map_natCast, map_ascPochhammer_eval, hφr5, hφc35, hφi]
    congr 1
    · congr 1; ring
    · congr 1; ring
  · have hkm_zero : kmS = 0 := by
      apply NumberTheory.monicAdjoinToRat_injective NumberTheory.gaussPoly_monic
      rw [map_zero]
      have hφ_km : emb kmS =
          Hypergeometric.terminatingGeneralized n
            ![(2 * (r : K) - 3 * (p : K)) / 5 + (m₁ : K),
              ((r : K) + 5) / 10 + (m₂ : K),
              (5 - 3 * (p : K)) / 5 + (m₃ : K),
              -(n : K)]
            ![(2 * (r : K) - 3 * (p : K)) / 5, ((r : K) + 5) / 10, (5 - 3 * (p : K)) / 5] 1 := by
        rw [hm₁_K, hm₂_K, hm₃_K, hn_K, Hypergeometric.terminatingGeneralized_def, map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [termKM, dite_eq_left_of_eq_true (eq_true hk)]
        refine hφ_term k hk (((r : K) + (p : K)) / 5) (((r : K) - (p : K)) / 5) _ ?_
        simp only [map_mul, map_add, map_sub, map_natCast, map_ascPochhammer_eval, hφr5, hφc15]
        congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hφ_km]
      exact Hypergeometric.terminatingGeneralized_karlssonMinton_four_three n m₁ m₂ m₃
        ((2 * (r : K) - 3 * (p : K)) / 5) (((r : K) + 5) / 10) ((5 - 3 * (p : K)) / 5)
        hmsum hb₁K_ne hb₂K_ne hb₃K_ne
    rw [← sub_zero rhs, ← hkm_zero]
    dsimp only [rhs, kmS]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk ↦ ?_
    simp only [term43, termKM, dite_eq_left_of_eq_true (eq_true hk)]
    refine dvd_sub_udiv (hden43_unit k hk) (hden43_unit k hk) ?_
      (by rw [sub_self]; exact dvd_zero _)
    dsimp only [num43, numKM]
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have h_imag := NumberTheory.ascPochhammer_mul_imag_mod (ofS r5) (ofS c35) iS (p : S) k
    have h_real := NumberTheory.ascPochhammer_mul_sub_add_mod (ofS r5) (ofS c15) (p : S) k
    have hsub := dvd_sub h_imag h_real
    simpa [sub_sub_sub_cancel_right] using hsub

/-- **Truncated hypergeometric supercongruence modulo $p^4$**: if $r \le 1$ is an odd integer
coprime with $5$, and $p$ is a prime satisfying $5 \mid 2 p + r$ and $5 - r \le 2 p$, then
$\sum_{k = 0}^{p - 1} (10 k + r) \left(\frac{(r / 5)_k}{k!}\right)^5 \equiv 0 \pmod{p^4}$. -/
theorem theorem1_supercongruence {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_odd : Odd r) (hr_coprime : Int.gcd r 5 = 1)
    (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r)
    (hp_ge : (5 - r : ℤ) ≤ 2 * (p : ℤ)) :
    Rat.QModEq (p ^ 4) (theorem1Sum r p) 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hr1 : r = 1 := by omega
    subst hr1
    have hval : theorem1Sum 1 2 = 3136 / 3125 := by
      rw [theorem1Sum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        ascPochhammer_one, ascPochhammer_zero]
      norm_num
    rw [hval]
    norm_num [Rat.qModEq_iff]
  · let R := Rat.pLocalSubring p
    let S := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom R))
    have hp5 : p ≠ 5 := prime_ne_five_of_dvd hr_coprime hp_mod
    have hsum_mem : theorem1Sum r p ∈ R := theorem1Sum_mem_pLocalSubring hp hp5
    let sumR : R := ⟨theorem1Sum r p, hsum_mem⟩
    obtain ⟨lhs, hlhs_map, hlhs_mod⟩ :=
      whipple_six_five_lhs_mod_pow_four hr_le hr_odd hr_coprime hp hp_mod hp_ge
    obtain ⟨pref, hpref_map, hpref_dvd⟩ :=
      whipple_six_five_prefactor_dvd_sq hr_le hr_coprime hp hp_mod hp_ge
    obtain ⟨rhs, hrhs_map, hrhs_dvd⟩ :=
      whipple_six_five_four_three_dvd_sq hr_le hr_odd hr_coprime hp hp2 hp_mod hp_ge
    have hwhip := whipple_six_five_specialization hr_le hr_odd hr_coprime hp hp_mod
    have hlhs_eq : lhs = pref * rhs := by
      apply NumberTheory.monicAdjoinToRat_injective NumberTheory.gaussPoly_monic
      rw [map_mul, hlhs_map, hpref_map, hrhs_map]
      exact hwhip
    have hp4_lhs : (p : S) ^ 4 ∣ lhs := by
      rw [hlhs_eq, show (p : S) ^ 4 = (p : S) ^ 2 * (p : S) ^ 2 by ring]
      exact mul_dvd_mul hpref_dvd hrhs_dvd
    have hp4_r_lhs : (p : S) ^ 4 ∣ AdjoinRoot.of _ (r : R) * lhs :=
      dvd_mul_of_dvd_right hp4_lhs _
    have hp4_sumS : (p : S) ^ 4 ∣ AdjoinRoot.of _ sumR := by
      have hsub := dvd_sub hp4_r_lhs (hlhs_mod sumR rfl)
      simpa only [sub_sub_cancel] using hsub
    have hp4_sumR : (p : R) ^ 4 ∣ sumR :=
      NumberTheory.monicAdjoin_pow_dvd_of_dvd NumberTheory.gaussPoly_monic
        (by rw [NumberTheory.gaussPoly_natDegree]; omega) sumR 4 hp4_sumS
    have hq := (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 4) (x := sumR) (y := 0)).mp
      (by simpa only [sub_zero] using hp4_sumR)
    simpa only [sumR, Subring.coe_zero] using hq

/-- Concrete intended-domain witness for `theorem1_supercongruence` at the odd prime
$p = 7$ and $r = 1$. -/
theorem theorem1_supercongruence_witness_seven :
    Rat.QModEq (7 ^ 4) (theorem1Sum 1 7) 0 :=
  theorem1_supercongruence (r := 1) (p := 7) le_rfl odd_one (by decide) (by decide)
    ⟨3, by norm_num⟩ (by norm_num)

/-- Concrete intended-domain witness for `theorem1_supercongruence` with negative $r = -1$ and
$p = 13$ (exercising $m_1 = 1 > 0$, $m_2 = 2 > 0$, $m_3 = 4 > 0$, $n = 8$). -/
theorem theorem1_supercongruence_witness_neg_one_thirteen :
    Rat.QModEq (13 ^ 4) (theorem1Sum (-1) 13) 0 :=
  theorem1_supercongruence (r := -1) (p := 13) (by decide) odd_one.neg (by decide) (by decide)
    ⟨5, by norm_num⟩ (by norm_num)

/-- Counterexample in $\mathbb{Q}(i)$ at $r = 1$, $p = 7$ ($n = 4$): the Whipple prefactor
denominator $(1 - 3 i p / 5)_4 (1 + 3 i p / 5)_4$ differs from $(1 + 9 p^2 / 25)_4$, so the
corresponding prefactor quotients are unequal in $\mathbb{Q}(i)$. -/
theorem whipple_six_five_prefactor_intermediate_eq_counterexample :
    let K := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))
    let iK : K := AdjoinRoot.root _
    ((ascPochhammer K 4).eval (1 + (1 : K) / 5) * (ascPochhammer K 4).eval (1 - (1 : K) / 5)) /
      ((ascPochhammer K 4).eval (1 - 3 * iK * (7 : K) / 5) *
        (ascPochhammer K 4).eval (1 + 3 * iK * (7 : K) / 5)) ≠
    ((ascPochhammer K 4).eval (1 + (1 : K) / 5) * (ascPochhammer K 4).eval (1 - (1 : K) / 5)) /
      (ascPochhammer K 4).eval (1 + 9 * (7 : K) ^ 2 / 25) := by
  intro K iK hEq
  have hi2 : iK ^ 2 = -1 := NumberTheory.gaussPoly_root_sq ℚ
  have hconj : ∀ c : K, (c - 3 * iK * (7 : K) / 5) * (c + 3 * iK * (7 : K) / 5) =
      c ^ 2 + 441 / 25 := fun c ↦ by linear_combination -(441 / 25 : K) * hi2
  have hdenL : (ascPochhammer K 4).eval (1 - 3 * iK * (7 : K) / 5) *
      (ascPochhammer K 4).eval (1 + 3 * iK * (7 : K) / 5) =
      ((466 / 25 * (541 / 25) * (666 / 25) * (841 / 25) : ℚ) : K) := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one,
      Nat.cast_zero, Nat.cast_one, add_zero, Nat.cast_ofNat]
    let u : K := 3 * iK * 7 / 5
    have hp : (1 * (1 - u) * (1 - u + 1) * (1 - u + 2) * (1 - u + 3)) *
        (1 * (1 + u) * (1 + u + 1) * (1 + u + 2) * (1 + u + 3)) =
        ((1 - u) * (1 + u)) * ((2 - u) * (2 + u)) * ((3 - u) * (3 + u)) * ((4 - u) * (4 + u)) := by
      ring
    rw [hp, hconj 1, hconj 2, hconj 3, hconj 4]; push_cast; ring
  have hpochQ : ∀ q : ℚ,
      (ascPochhammer K 4).eval (q : K) = (((ascPochhammer ℚ 4).eval q : ℚ) : K) :=
    fun q ↦ (map_ascPochhammer_eval (Rat.castHom K) 4 q).symm
  rw [hdenL, show (1 + (1 : K) / 5) = ((6 / 5 : ℚ) : K) by push_cast; ring,
    show (1 - (1 : K) / 5) = ((4 / 5 : ℚ) : K) by push_cast; ring,
    show (1 + 9 * (7 : K) ^ 2 / 25) = ((466 / 25 : ℚ) : K) by push_cast; ring,
    hpochQ, hpochQ, hpochQ] at hEq
  have hQ : ((ascPochhammer ℚ 4).eval (6 / 5) * (ascPochhammer ℚ 4).eval (4 / 5)) /
      (466 / 25 * (541 / 25) * (666 / 25) * (841 / 25) : ℚ) =
      ((ascPochhammer ℚ 4).eval (6 / 5) * (ascPochhammer ℚ 4).eval (4 / 5)) /
      (ascPochhammer ℚ 4).eval (466 / 25) := by exact_mod_cast hEq
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at hQ
  norm_num at hQ

end Papers.arxiv_2012_13672
