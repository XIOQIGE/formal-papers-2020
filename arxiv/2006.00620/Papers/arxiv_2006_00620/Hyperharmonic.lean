module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.Harmonic.Defs

/-!
# Generalized Hyperharmonic and Conway--Guy Hyperharmonic Numbers

This module formalizes the recursive sequence definitions and fundamental combinatorial properties
from Section 1 of Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu, *"Euler sums of
generalized harmonic numbers and connected extensions"* (`arXiv:2006.00620v2`):
* integer-exponent specialization of `Harmonic.genHarmonic` (`genHarmonic_intCast`);
* generalized hyperharmonic numbers $H_n^{(p, q)}$ (`genHyperharmonic`) across all integer weights
  $p \in \mathbb{Z}$, integer orders $q \in \mathbb{Z}$, and indices $n \in \mathbb{N}$
  (Eq. `(8)`), satisfying $H_n^{(p, q + 1)} = \sum_{k=1}^n H_k^{(p, q)}$ and backward
  differences for $q < 0$;
* classical Conway--Guy hyperharmonic numbers $h_n^{(r)} = H_n^{(1, r)}$ (`hyperharmonic`) and
  their closed formula $\binom{n + q - 1}{q - 1}(H_{n + q - 1} - H_{q - 1})$;
* stars-and-bars summation, nonnegativity, strict positivity, and the binomial-harmonic upper bound
  $H_n^{(p, q + 1)} \le \binom{n + q}{q} H_n$.

## Main declarations

- `Papers.arxiv_2006_00620.genHarmonic_intCast`: integer-weight sum formula for
  `Harmonic.genHarmonic`.
- `Papers.arxiv_2006_00620.genHyperharmonic`, `genHyperharmonic_def`,
  `genHyperharmonic_add_one_mid`, `genHyperharmonic_sub_one_succ`, `genHyperharmonic_succ_right`,
  `genHyperharmonic_one_mid`: generalized hyperharmonic numbers and integer-order recurrences.
- `Papers.arxiv_2006_00620.hyperharmonic`, `hyperharmonic_def`, `hyperharmonic_succ_left`,
  `hyperharmonic_eq_choose_mul_sub`: Conway--Guy hyperharmonic numbers and closed formula.
- `Papers.arxiv_2006_00620.genHyperharmonic_natCast_succ_eq_sum_choose`,
  `genHyperharmonic_nonneg`, `genHyperharmonic_pos`, `genHyperharmonic_le_choose_mul_harmonic`:
  stars-and-bars representation, sign, and harmonic upper bound.

## Source correspondence

- `arXiv:2006.00620v2`, Section 1 (Eq. `(8)`, `main.tex` lines 157–163, 214–225):
  `genHarmonic_intCast`, `hyperharmonic`, `hyperharmonic_succ_left`,
  `hyperharmonic_eq_choose_mul_sub`, `genHyperharmonic`, `genHyperharmonic_add_one_mid`,
  `genHyperharmonic_one_mid`, `genHyperharmonic_one_left`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2006_00620

open Harmonic

/-- For any natural number $n \in \mathbb{N}$ and integer exponent $p \in \mathbb{Z}$, the
generalized harmonic number $H_{n, p}$ equals $\sum_{k=1}^n \frac{1}{k^p}$. -/
theorem genHarmonic_intCast (n : ℕ) (p : ℤ) :
    genHarmonic n (p : ℝ) = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ p := by
  rw [genHarmonic_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  rw [Real.rpow_neg hk_pos.le, Real.rpow_intCast, one_div]

private noncomputable def genHyperharmonicNat (p : ℤ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, n + 1 => 1 / ((n + 1 : ℕ) : ℝ) ^ p
  | r + 1, n => ∑ k ∈ Finset.Icc 1 n, genHyperharmonicNat p r k

private def backwardDiffStep (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => f (k + 1) - f k

private def backwardDiff : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | d + 1, f => backwardDiff d (backwardDiffStep f)

private lemma backwardDiff_zero_arg :
    ∀ (d : ℕ) {f : ℕ → ℝ}, f 0 = 0 → backwardDiff d f 0 = 0
  | 0, _, hf => hf
  | d + 1, _, _ => backwardDiff_zero_arg d rfl

private lemma backwardDiff_succ_right (d : ℕ) (f : ℕ → ℝ) :
    backwardDiff (d + 1) f = backwardDiffStep (backwardDiff d f) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact ih (backwardDiffStep f)

private lemma sum_Icc_backwardDiffStep {f : ℕ → ℝ} (hf : f 0 = 0) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, backwardDiffStep f k) = f n := by
  induction n with
  | zero => simpa using hf.symm
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, backwardDiffStep]
    ring

/-- The generalized hyperharmonic number $H_n^{(p, q)}$ for integer weight $p \in \mathbb{Z}$,
integer order $q \in \mathbb{Z}$, and index $n \in \mathbb{N}$. For nonnegative orders
$q = r \ge 0$, $H_0^{(p, 0)} = 0$, $H_{n+1}^{(p, 0)} = \frac{1}{(n + 1)^p}$, and
$H_n^{(p, r + 1)} = \sum_{k=1}^n H_k^{(p, r)}$; for negative orders $q = -(d + 1)$, it is defined
by iterated backward differences of $H_\bullet^{(p, 0)}$ so that the summation-difference
recurrence in $q$ holds across all $q \in \mathbb{Z}$. -/
noncomputable def genHyperharmonic (p : ℤ) : ℤ → ℕ → ℝ
  | .ofNat r, n => genHyperharmonicNat p r n
  | .negSucc d, n => backwardDiff (d + 1) (genHyperharmonicNat p 0) n

/-- At index $n = 0$, $H_0^{(p, q)} = 0$ for all $p, q \in \mathbb{Z}$. -/
@[simp, grind =]
theorem genHyperharmonic_zero_right (p q : ℤ) : genHyperharmonic p q 0 = 0 := by
  cases q with
  | ofNat r =>
    cases r <;> simp [genHyperharmonic, genHyperharmonicNat]
  | negSucc d =>
    exact backwardDiff_zero_arg (d + 1) (f := genHyperharmonicNat p 0) rfl

/-- At order $q = 0$ and positive index $n + 1$, $H_{n+1}^{(p, 0)} = \frac{1}{(n + 1)^p}$. -/
@[simp, grind =]
theorem genHyperharmonic_zero_mid (p : ℤ) (n : ℕ) :
    genHyperharmonic p 0 (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) ^ p := by rfl

/-- Partial-sum recurrence $H_n^{(p, q + 1)} = \sum_{k=1}^n H_k^{(p, q)}$ valid across all integer
weights $p \in \mathbb{Z}$, integer orders $q \in \mathbb{Z}$, and indices $n \in \mathbb{N}$. -/
theorem genHyperharmonic_add_one_mid (p q : ℤ) (n : ℕ) :
    genHyperharmonic p (q + 1) n = ∑ k ∈ Finset.Icc 1 n, genHyperharmonic p q k := by
  cases q with
  | ofNat r =>
    have hsucc : Int.ofNat r + 1 = Int.ofNat (r + 1) := rfl
    rw [hsucc]
    rfl
  | negSucc d =>
    cases d with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0]
      exact (sum_Icc_backwardDiffStep (f := genHyperharmonicNat p 0) rfl n).symm
    | succ d =>
      have hsucc : Int.negSucc (d + 1) + 1 = Int.negSucc d := rfl
      rw [hsucc]
      change backwardDiff (d + 1) (genHyperharmonicNat p 0) n =
        ∑ k ∈ Finset.Icc 1 n, backwardDiff (d + 2) (genHyperharmonicNat p 0) k
      rw [backwardDiff_succ_right (d + 1)]
      exact (sum_Icc_backwardDiffStep
        (backwardDiff_zero_arg (d + 1) (f := genHyperharmonicNat p 0) rfl) n).symm

/-- Backward-difference relation $H_{n+1}^{(p, q - 1)} = H_{n+1}^{(p, q)} - H_n^{(p, q)}$ valid for
all $p, q \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem genHyperharmonic_sub_one_succ (p q : ℤ) (n : ℕ) :
    genHyperharmonic p (q - 1) (n + 1) =
      genHyperharmonic p q (n + 1) - genHyperharmonic p q n := by
  have hq : q = (q - 1) + 1 := by ring
  conv_rhs => rw [hq, genHyperharmonic_add_one_mid, genHyperharmonic_add_one_mid]
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  ring

/-- Step recursion in $n$: $H_{n+1}^{(p, q + 1)} = H_n^{(p, q + 1)} + H_{n+1}^{(p, q)}$ for all
$p, q \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem genHyperharmonic_succ_right (p q : ℤ) (n : ℕ) :
    genHyperharmonic p (q + 1) (n + 1) =
      genHyperharmonic p (q + 1) n + genHyperharmonic p q (n + 1) := by
  rw [genHyperharmonic_add_one_mid, Finset.sum_Icc_succ_top (Nat.succ_pos n),
    ← genHyperharmonic_add_one_mid]

/-- Three-branch characterization of `genHyperharmonic` across $q = 0$, $q > 0$, and $q < 0$. -/
theorem genHyperharmonic_def (p q : ℤ) (n : ℕ) :
    genHyperharmonic p q n =
      if q = 0 then
        if n = 0 then 0 else 1 / (n : ℝ) ^ p
      else if 0 < q then
        ∑ k ∈ Finset.Icc 1 n, genHyperharmonic p (q - 1) k
      else
        if n = 0 then 0 else genHyperharmonic p (q + 1) n - genHyperharmonic p (q + 1) (n - 1) := by
  rcases lt_trichotomy q 0 with hlt | rfl | hgt
  · simp only [hlt.ne, not_lt.mpr hlt.le, ↓reduceIte]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simpa using genHyperharmonic_sub_one_succ p (q + 1) k
  · simp only [↓reduceIte]
    cases n <;> simp
  · simp only [hgt.ne', hgt, ↓reduceIte]
    simpa using genHyperharmonic_add_one_mid p (q - 1) n

/-- At order $q = 1$, $H_n^{(p, 1)}$ agrees with the generalized harmonic number $H_{n, p}$. -/
@[simp, grind =]
theorem genHyperharmonic_one_mid (p : ℤ) (n : ℕ) :
    genHyperharmonic p 1 n = genHarmonic n (p : ℝ) := by
  rw [show (1 : ℤ) = 0 + 1 by rfl, genHyperharmonic_add_one_mid, genHarmonic_intCast]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  simp

/-- At index $n = 1$, $H_1^{(p, q)} = 1$ for every nonnegative integer order $q \ge 0$ and every
integer weight $p \in \mathbb{Z}$. -/
@[simp]
theorem genHyperharmonic_one_right {q : ℤ} (hq : 0 ≤ q) (p : ℤ) :
    genHyperharmonic p q 1 = 1 := by
  lift q to ℕ using hq
  induction q with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, genHyperharmonic_add_one_mid, Finset.Icc_self, Finset.sum_singleton, ih]

/-- The Conway--Guy hyperharmonic number $h_n^{(r)} = H_n^{(1, r)}$ for $r, n \in \mathbb{N}$. -/
@[expose]
noncomputable def hyperharmonic (r n : ℕ) : ℝ := genHyperharmonic 1 (r : ℤ) n

/-- Unfolding identity for `hyperharmonic`. -/
theorem hyperharmonic_def (r n : ℕ) : hyperharmonic r n = genHyperharmonic 1 (r : ℤ) n := rfl

/-- At weight $p = 1$ and nonnegative integer order $r \in \mathbb{N}$,
$H_n^{(1, r)} = h_n^{(r)}$. -/
@[simp, grind =]
theorem genHyperharmonic_one_left (r n : ℕ) :
    genHyperharmonic 1 (r : ℤ) n = hyperharmonic r n := rfl

/-- At index $n = 0$, $h_0^{(r)} = 0$ for all $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem hyperharmonic_zero_right (r : ℕ) : hyperharmonic r 0 = 0 :=
  genHyperharmonic_zero_right 1 (r : ℤ)

/-- At order $r = 0$ and positive index $n + 1$, $h_{n+1}^{(0)} = \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem hyperharmonic_zero_left_succ (n : ℕ) :
    hyperharmonic 0 (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [hyperharmonic_def, Nat.cast_zero, genHyperharmonic_zero_mid, zpow_one]

/-- At order $r = 1$, $h_n^{(1)}$ equals the classical harmonic number $H_n$. -/
@[simp, grind =]
theorem hyperharmonic_one_left (n : ℕ) : hyperharmonic 1 n = (harmonic n : ℝ) := by
  rw [hyperharmonic_def, Nat.cast_one, genHyperharmonic_one_mid, Int.cast_one, genHarmonic_one]

/-- Nested partial-sum recurrence $h_n^{(r + 1)} = \sum_{k=1}^n h_k^{(r)}$ for Conway--Guy
hyperharmonic numbers. -/
theorem hyperharmonic_succ_left (r n : ℕ) :
    hyperharmonic (r + 1) n = ∑ k ∈ Finset.Icc 1 n, hyperharmonic r k := by
  rw [hyperharmonic_def, Nat.cast_add, Nat.cast_one, genHyperharmonic_add_one_mid]
  rfl

/-- Conway--Guy closed formula for hyperharmonic numbers of order $q \ge 1$:
$h_n^{(q)} = \binom{n + q - 1}{q - 1}(H_{n + q - 1} - H_{q - 1})$. -/
theorem hyperharmonic_eq_choose_mul_sub {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    hyperharmonic q n =
      ((n + q - 1).choose (q - 1) : ℝ) *
        ((harmonic (n + q - 1) : ℝ) - (harmonic (q - 1) : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  simp only [Nat.add_sub_cancel]
  have haux : ∀ (r n : ℕ),
      hyperharmonic (r + 1) n =
        ((n + r).choose r : ℝ) * ((harmonic (n + r) : ℝ) - (harmonic r : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro n
      simp
    | succ r ih_r =>
      intro n
      induction n with
      | zero => simp
      | succ n ih_n =>
        have hstep : hyperharmonic (r + 2) (n + 1) =
            hyperharmonic (r + 2) n + hyperharmonic (r + 1) (n + 1) := by
          have h := genHyperharmonic_succ_right 1 ((r : ℤ) + 1) n
          have hc1 : ((r + 2 : ℕ) : ℤ) = (r : ℤ) + 1 + 1 := by push_cast; ring
          have hc2 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
          rw [hyperharmonic_def, hyperharmonic_def, hyperharmonic_def, hc1, hc2, h]
        rw [hstep, ih_n, ih_r (n + 1)]
        have hnr : n + 1 + r = n + r + 1 := by omega
        have hnr2 : n + 1 + (r + 1) = n + r + 2 := by omega
        rw [hnr, hnr2]
        have hh1 : (harmonic (r + 1) : ℝ) = (harmonic r : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹ := by
          rw [harmonic_succ]; push_cast; rfl
        have hh2 : (harmonic (n + r + 2) : ℝ) =
            (harmonic (n + r + 1) : ℝ) + ((n + r + 2 : ℕ) : ℝ)⁻¹ := by
          rw [show n + r + 2 = (n + r + 1) + 1 by omega, harmonic_succ]; push_cast; rfl
        have hpascal :
            (((n + r + 2).choose (r + 1) : ℕ) : ℝ) =
              ((n + r + 1).choose (r + 1) : ℝ) + ((n + r + 1).choose r : ℝ) := by
          rw [show n + r + 2 = (n + r + 1) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
          ring
        have habs :
            ((n + r + 1).choose r : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹ =
              ((n + r + 2).choose (r + 1) : ℝ) * ((n + r + 2 : ℕ) : ℝ)⁻¹ := by
          have hnat : (n + r + 2) * (n + r + 1).choose r =
              (n + r + 2).choose (r + 1) * (r + 1) :=
            Nat.add_one_mul_choose_eq (n + r + 1) r
          have hreal : ((n + r + 2 : ℕ) : ℝ) * ((n + r + 1).choose r : ℝ) =
              ((n + r + 2).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hnr2_ne : ((n + r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hr1_ne, hnr2_ne]
          linarith
        rw [hh1, hh2]
        calc
          ((n + r + 1).choose (r + 1) : ℝ) *
              ((harmonic (n + r + 1) : ℝ) - ((harmonic r : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹)) +
            ((n + r + 1).choose r : ℝ) * ((harmonic (n + r + 1) : ℝ) - (harmonic r : ℝ))
              = (((n + r + 1).choose (r + 1) : ℝ) + ((n + r + 1).choose r : ℝ)) *
                  ((harmonic (n + r + 1) : ℝ) - ((harmonic r : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹)) +
                ((n + r + 1).choose r : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹ := by ring
          _ = ((n + r + 2).choose (r + 1) : ℝ) *
                ((harmonic (n + r + 1) : ℝ) - ((harmonic r : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹)) +
              ((n + r + 2).choose (r + 1) : ℝ) * ((n + r + 2 : ℕ) : ℝ)⁻¹ := by
            rw [← hpascal, habs]
          _ = ((n + r + 2).choose (r + 1) : ℝ) *
                ((harmonic (n + r + 1) : ℝ) + ((n + r + 2 : ℕ) : ℝ)⁻¹ -
                  ((harmonic r : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹)) := by ring
  simpa [show n + (r + 1) - 1 = n + r by omega] using haux r n

/-- Stars-and-bars summation formula for $H_n^{(p, q + 1)}$ ($q \in \mathbb{N}$):
$H_n^{(p, q + 1)} = \sum_{k=1}^n \binom{n - k + q}{q} \frac{1}{k^p}$. -/
theorem genHyperharmonic_natCast_succ_eq_sum_choose (p : ℤ) (q n : ℕ) :
    genHyperharmonic p ((q : ℤ) + 1) n =
      ∑ k ∈ Finset.Icc 1 n, ((n - k + q).choose q : ℝ) * (1 / (k : ℝ) ^ p) := by
  induction q generalizing n with
  | zero =>
    simp [genHarmonic_intCast]
  | succ q ih_q =>
    induction n with
    | zero => simp
    | succ n ih_n =>
      have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; rfl
      rw [hcast, genHyperharmonic_succ_right, ← hcast, ih_n, hcast, ih_q (n + 1),
        Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      have hdiag :
          ((n + 1 - (n + 1) + q).choose q : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ p) =
            ((n + 1 - (n + 1) + (q + 1)).choose (q + 1) : ℝ) *
              (1 / ((n + 1 : ℕ) : ℝ) ^ p) := by
        simp
      rw [hdiag, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have h1 : n - k + (q + 1) = n - k + q + 1 := by omega
      have h2 : n + 1 - k + q = n - k + q + 1 := by omega
      have h3 : n + 1 - k + (q + 1) = (n - k + q + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n - k + q + 1) q, Nat.cast_add]
      ring

/-- Nonnegativity of $H_n^{(p, q)}$ for every nonnegative integer order $q \ge 0$, integer weight
$p \in \mathbb{Z}$, and index $n \in \mathbb{N}$. -/
theorem genHyperharmonic_nonneg {q : ℤ} (hq : 0 ≤ q) (p : ℤ) (n : ℕ) :
    0 ≤ genHyperharmonic p q n := by
  lift q to ℕ using hq
  induction q generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_zero, genHyperharmonic_zero_mid]
      positivity
  | succ q ih =>
    rw [Nat.cast_succ, genHyperharmonic_add_one_mid]
    exact Finset.sum_nonneg fun k _ ↦ ih k

/-- Strict positivity of $H_n^{(p, q)}$ for every nonnegative integer order $q \ge 0$, integer
weight $p \in \mathbb{Z}$, and positive index $n \ge 1$. -/
theorem genHyperharmonic_pos {q : ℤ} (hq : 0 ≤ q) (p : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    0 < genHyperharmonic p q n := by
  lift q to ℕ using hq
  induction q generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.cast_zero, genHyperharmonic_zero_mid]
    positivity
  | succ q ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.cast_succ, genHyperharmonic_succ_right]
    exact add_pos_of_nonneg_of_pos
      (genHyperharmonic_nonneg (by positivity) p m)
      (ih (Nat.succ_pos m))

/-- Upper bound $H_n^{(p, q + 1)} \le \binom{n + q}{q} H_n$ for all integer weights $p \ge 1$ and
natural numbers $q, n \in \mathbb{N}$. -/
theorem genHyperharmonic_le_choose_mul_harmonic {p : ℤ} (hp : 1 ≤ p) (q n : ℕ) :
    genHyperharmonic p ((q : ℤ) + 1) n ≤ ((n + q).choose q : ℝ) * (harmonic n : ℝ) := by
  rw [genHyperharmonic_natCast_succ_eq_sum_choose, ← genHarmonic_one,
    show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, genHarmonic_intCast, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
  have hchoose : ((n - k + q).choose q : ℝ) ≤ ((n + q).choose q : ℝ) := by
    exact_mod_cast Nat.choose_le_choose q (by omega : n - k + q ≤ n + q)
  have hpow : 1 / (k : ℝ) ^ p ≤ 1 / (k : ℝ) ^ (1 : ℤ) :=
    one_div_le_one_div_of_le (by positivity) (zpow_le_zpow_right₀ hk1 hp)
  simpa using mul_le_mul hchoose hpow (by positivity) (by positivity)

end Papers.arxiv_2006_00620
