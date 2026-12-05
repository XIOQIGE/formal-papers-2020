module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato,
   "Cryptography using generalized Fibonacci matrices with Affine-Hill cipher", arXiv:2003.11936
   (v1), https://arxiv.org/abs/2003.11936v1, DOI: https://doi.org/10.1080/09720529.2020.1838744.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ZPow

/-!
# Definitions for Generalized Fibonacci Matrices and the Affine-Hill Cryptosystem

This module defines the core mathematical objects of Kalika Prasad and Hrishikesh Mahato,
*Cryptography using generalized Fibonacci matrices with Affine-Hill cipher* (`arXiv:2003.11936v1`),
connected to canonical `Mathlib` and `PaperLib` carriers:

* `Papers.arxiv_2003_11936.multinacci`: the bilateral integer generalized Fibonacci (multinacci)
  sequence of order `lam`, extending `Nat.kBonacci lam` (`PaperLib.NumberTheory.KBonacci.Basic`)
  to all `n : ℤ` via the backward recurrence and specializing at `lam = 2` to `Int.fib`.
* `Papers.arxiv_2003_11936.multinacciQ` and `Papers.arxiv_2003_11936.multinacciInvQ`: the
  `lam × lam` generalized Fibonacci companion matrix $Q_\lambda$ and its explicit one-step inverse
  matrix $Q_\lambda^{-1}$ over any commutative ring.
* `Papers.arxiv_2003_11936.multinacciEntryMatrix` and
  `Papers.arxiv_2003_11936.multinacciKeyMod`: the explicit `lam × lam` bilateral multinacci
  entry matrix associated with exponent `k : ℤ` and its ring-cast image.
* `Papers.arxiv_2003_11936.hillEncrypt`, `Papers.arxiv_2003_11936.hillDecrypt`,
  `Papers.arxiv_2003_11936.affineEncrypt`, `Papers.arxiv_2003_11936.affineDecrypt`,
  `Papers.arxiv_2003_11936.affineHillEncrypt`, `Papers.arxiv_2003_11936.affineHillDecrypt`:
  classical Hill, Affine, and Affine-Hill block encryption and decryption maps on row blocks.
* `Papers.arxiv_2003_11936.elGamalPublicSecond`, `Papers.arxiv_2003_11936.elGamalSignature`,
  `Papers.arxiv_2003_11936.elGamalSharedOrder`, `Papers.arxiv_2003_11936.elGamalRecoverOrder`,
  `Papers.arxiv_2003_11936.multinacciSchemeEncrypt`, and
  `Papers.arxiv_2003_11936.multinacciSchemeDecrypt`: ElGamal key-exchange operations and the
  proposed multinacci Affine-Hill encryption and decryption operations.

## Main declarations

* `Papers.arxiv_2003_11936.multinacci`
* `Papers.arxiv_2003_11936.multinacciQ`
* `Papers.arxiv_2003_11936.multinacciInvQ`
* `Papers.arxiv_2003_11936.multinacciEntryMatrix`
* `Papers.arxiv_2003_11936.multinacciKeyMod`
* `Papers.arxiv_2003_11936.hillEncrypt`, `Papers.arxiv_2003_11936.hillDecrypt`
* `Papers.arxiv_2003_11936.affineEncrypt`, `Papers.arxiv_2003_11936.affineDecrypt`
* `Papers.arxiv_2003_11936.affineHillEncrypt`, `Papers.arxiv_2003_11936.affineHillDecrypt`
* `Papers.arxiv_2003_11936.elGamalPublicSecond`, `Papers.arxiv_2003_11936.elGamalSignature`,
  `Papers.arxiv_2003_11936.elGamalSharedOrder`, `Papers.arxiv_2003_11936.elGamalRecoverOrder`
* `Papers.arxiv_2003_11936.multinacciSchemeEncrypt`,
  `Papers.arxiv_2003_11936.multinacciSchemeDecrypt`

## Source correspondence

* `KalikaFibonacciAffine.tex`, Section 2, eqs. (2.1)-(2.6): `hillEncrypt`, `hillDecrypt`,
  `affineEncrypt`, `affineDecrypt`, `affineHillEncrypt`, `affineHillDecrypt`,
  `elGamalPublicSecond`, `elGamalSignature`, `elGamalSharedOrder`, `elGamalRecoverOrder`.
* `KalikaFibonacciAffine.tex`, Section 3, eq. (3.1), eq. (3.7), eq. (3.8), eq. (3.10), and
  eq. (3.11): `multinacci`, `multinacci_neg_eq_sub_sum`, `multinacciQ`,
  `multinacciInvQ`, `multinacciEntryMatrix`, `multinacciKeyMod`.
* `KalikaFibonacciAffine.tex`, Section 4.1 and Section 4.2: `multinacciSchemeEncrypt`,
  `multinacciSchemeDecrypt`.

## Formalization Notes

* In `KalikaFibonacciAffine.tex`, Section 3.1, eq. (3.8) (, lines 235-266), the
  displayed intermediate column sums shift lower indices (for example writing
  $f_{k+\lambda-2} + \dots + f_{k-1}$ in column 2 of row 1 instead of
  $f_{k+\lambda-2} + \dots + f_k$). `multinacciEntryMatrix` uses the exact entry formula
  $\sum_{m=j}^{\lambda-1} f_{k - 1 - i + m}$; see `README.md#formalization-notes` and the
  counterexamples in `MultinacciMatrices.lean`.
* In `KalikaFibonacciAffine.tex`, Section 2, line 89, Hill decryption of $1 \times n$ row blocks
  encrypted on the right via $C_i \equiv P_i K \pmod p$ is written $K^{-1} C_i$ rather than
  $C_i K^{-1}$; `hillDecrypt` uses right multiplication `C ᵥ* K⁻¹` matching line 111.
-/

public section

namespace Papers.arxiv_2003_11936

open Matrix BigOperators PaperLib

/-! ### Bilateral generalized Fibonacci (multinacci) sequence -/

/-- Bilateral integer generalized Fibonacci (multinacci) sequence of order `lam`. For `lam ≥ 1`,
nonnegative indices agree with `(Nat.kBonacci lam n : ℤ)` (`f_0 = ... = f_{lam-2} = 0`,
`f_{lam-1} = 1`, and `f_{n+lam} = ∑_{m=0}^{lam-1} f_{n+m}`), while negative indices are determined
uniquely by the backward recurrence `f_n = f_{n+lam} - ∑_{m=1}^{lam-1} f_{n+m}`. For the degenerate
order `lam = 0`, all values are `0`. -/
def multinacci (lam : ℕ) (n : ℤ) : ℤ :=
  if hlam : lam = 0 then 0
  else if hn : 0 ≤ n then (Nat.kBonacci lam n.toNat : ℤ)
  else
    multinacci lam (n + lam) -
      ∑ m ∈ (Finset.Ico 1 lam).attach,
        have _ : (-(n + (m.1 : ℤ))).toNat < (-n).toNat := by
          have hm : 1 ≤ m.1 := (Finset.mem_Ico.mp m.2).1
          omega
        multinacci lam (n + m.1)
termination_by (-n).toNat
decreasing_by
  all_goals omega

theorem multinacci_def (lam : ℕ) (n : ℤ) :
    multinacci lam n =
      if lam = 0 then 0
      else if 0 ≤ n then (Nat.kBonacci lam n.toNat : ℤ)
      else multinacci lam (n + lam) - ∑ m ∈ Finset.Ico 1 lam, multinacci lam (n + m) := by
  rw [multinacci]
  split_ifs
  · rfl
  · rfl
  · congr 1
    exact Finset.sum_attach (Finset.Ico 1 lam) (fun m ↦ multinacci lam (n + (m : ℤ)))

@[simp]
theorem multinacci_zero_left (n : ℤ) : multinacci 0 n = 0 := by
  rw [multinacci_def]
  simp

theorem multinacci_of_nonneg {lam : ℕ} {n : ℤ} (hn : 0 ≤ n) :
    multinacci lam n = (Nat.kBonacci lam n.toNat : ℤ) := by
  rw [multinacci_def]
  split_ifs with h0
  · subst h0
    simp [Nat.kBonacci_zero_left]
  · rfl

/-- On nonnegative integer indices, `multinacci lam` agrees unconditionally with the canonical
upstream `Nat.kBonacci lam` sequence. -/
@[simp]
theorem multinacci_natCast (lam n : ℕ) :
    multinacci lam (n : ℤ) = (Nat.kBonacci lam n : ℤ) := by
  rw [multinacci_of_nonneg (Int.natCast_nonneg n), Int.toNat_natCast]

theorem multinacci_of_neg {lam : ℕ} (hlam : 0 < lam) {n : ℤ} (hn : n < 0) :
    multinacci lam n =
      multinacci lam (n + lam) - ∑ m ∈ Finset.Ico 1 lam, multinacci lam (n + m) := by
  rw [multinacci_def]
  have h0 : lam ≠ 0 := Nat.ne_of_gt hlam
  have hn' : ¬ 0 ≤ n := not_le.mpr hn
  simp [h0, hn']

/-- Initial values $f_0 = f_1 = \dots = f_{\lambda - 2} = 0$ of the $\lambda$-th order generalized
Fibonacci sequence. -/
theorem multinacci_eq_zero_of_lt {lam n : ℕ} (hn : n < lam - 1) :
    multinacci lam (n : ℤ) = 0 := by
  rw [multinacci_natCast, Nat.kBonacci_eq_zero_of_lt hn, Nat.cast_zero]

/-- Initial value $f_{\lambda - 1} = 1$ of the $\lambda$-th order generalized Fibonacci sequence
for $\lambda \ge 1$. -/
theorem multinacci_sub_one {lam : ℕ} (hlam : 0 < lam) :
    multinacci lam ((lam : ℤ) - 1) = 1 := by
  have hcast : ((lam : ℤ) - 1) = ((lam - 1 : ℕ) : ℤ) := by omega
  rw [hcast, multinacci_natCast, Nat.kBonacci_sub_one hlam, Nat.cast_one]

/-- Forward $\lambda$-th order generalized Fibonacci recurrence
$f_{n + \lambda} = \sum_{m = 0}^{\lambda - 1} f_{n + m}$ valid for all integers $n \in \mathbb{Z}$
and $\lambda \ge 1$. -/
theorem multinacci_add_eq_sum {lam : ℕ} (hlam : 0 < lam) (n : ℤ) :
    multinacci lam (n + lam) = ∑ m ∈ Finset.range lam, multinacci lam (n + m) := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hcast : (n : ℤ) + (lam : ℤ) = ((n + lam : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, multinacci_natCast, Nat.kBonacci_add_eq_sum hlam n, Nat.cast_sum]
    have hbij :
        ∑ k ∈ Finset.Ico n (n + lam), (Nat.kBonacci lam k : ℤ) =
          ∑ m ∈ Finset.range lam, (Nat.kBonacci lam (n + m) : ℤ) := by
      refine Finset.sum_bij (fun k _ ↦ k - n) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨n + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        congr 2
        omega
    rw [hbij]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmcast : (n : ℤ) + (m : ℤ) = ((n + m : ℕ) : ℤ) := by push_cast; rfl
    rw [hmcast, multinacci_natCast]
  · have hneg : n < 0 := not_le.mp hn
    have hstep := multinacci_of_neg hlam hneg
    have hrange : Finset.range lam = insert 0 (Finset.Ico 1 lam) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, add_zero]
    linarith

/-- Backward generalized Fibonacci recurrence
$f_n = f_{n + \lambda} - \sum_{m = 1}^{\lambda - 1} f_{n + m}$ valid for all $n \in \mathbb{Z}$ and
$\lambda \ge 1$. -/
theorem multinacci_eq_sub_sum {lam : ℕ} (hlam : 0 < lam) (n : ℤ) :
    multinacci lam n =
      multinacci lam (n + lam) - ∑ m ∈ Finset.Ico 1 lam, multinacci lam (n + m) := by
  have hfwd := multinacci_add_eq_sum hlam n
  have hrange : Finset.range lam = insert 0 (Finset.Ico 1 lam) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hfwd
  simp only [Nat.cast_zero, add_zero] at hfwd
  linarith

/-- Negative-index recurrence $f_{-k} = f_{-k + \lambda} - \sum_{m = 1}^{\lambda - 1} f_{-k + m}$
for all $k \in \mathbb{N}$ and $\lambda \ge 1$. -/
theorem multinacci_neg_eq_sub_sum {lam : ℕ} (hlam : 0 < lam) (k : ℕ) :
    multinacci lam (-(k : ℤ)) =
      multinacci lam (-(k : ℤ) + lam) - ∑ m ∈ Finset.Ico 1 lam, multinacci lam (-(k : ℤ) + m) :=
  multinacci_eq_sub_sum hlam (-(k : ℤ))

@[simp]
theorem multinacci_one_left (n : ℤ) : multinacci 1 n = 1 := by
  by_cases hn : 0 ≤ n
  · rw [multinacci_of_nonneg hn, Nat.kBonacci_one_left, Nat.cast_one]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    clear hn
    induction k with
    | zero =>
      rw [multinacci_eq_sub_sum Nat.one_pos]
      have h0 : -(((0 + 1 : ℕ) : ℤ)) + (1 : ℕ) = ((0 : ℕ) : ℤ) := by omega
      rw [h0, multinacci_natCast, Nat.kBonacci_one_left]
      simp
    | succ k ih =>
      rw [multinacci_eq_sub_sum Nat.one_pos]
      have hshift : -(((k + 1 + 1 : ℕ) : ℤ)) + (1 : ℕ) = -((k + 1 : ℕ) : ℤ) := by omega
      rw [hshift, ih]
      simp

/-- At order `lam = 2`, the bilateral multinacci sequence coincides for all `n : ℤ` with Mathlib's
bilateral integer Fibonacci sequence `Int.fib`. -/
theorem multinacci_two_eq_intFib (n : ℤ) : multinacci 2 n = Int.fib n := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [multinacci_natCast, Nat.kBonacci_two_eq_fib, Int.fib_natCast]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    clear hn
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hrec := multinacci_eq_sub_sum (by decide : 0 < 2) (-((k + 1 : ℕ) : ℤ))
      have hIco : Finset.Ico 1 2 = {1} := rfl
      rw [hIco, Finset.sum_singleton] at hrec
      rcases k with _ | k
      · have h1 : -(((0 + 1 : ℕ) : ℤ)) + (2 : ℕ) = ((1 : ℕ) : ℤ) := by omega
        have h0 : -(((0 + 1 : ℕ) : ℤ)) + (1 : ℕ) = ((0 : ℕ) : ℤ) := by omega
        rw [h1, h0, multinacci_natCast, multinacci_natCast, Nat.kBonacci_two_eq_fib,
          Nat.kBonacci_two_eq_fib] at hrec
        simpa using hrec
      · have h1 : -(((k + 1 + 1 : ℕ) : ℤ)) + (2 : ℕ) = -((k : ℕ) : ℤ) := by omega
        have h2 : -(((k + 1 + 1 : ℕ) : ℤ)) + (1 : ℕ) = -((k + 1 : ℕ) : ℤ) := by omega
        rw [h1, h2] at hrec
        have hk1 : multinacci 2 (-((k + 1 : ℕ) : ℤ)) = Int.fib (-((k + 1 : ℕ) : ℤ)) :=
          ih k (Nat.lt_succ_self k)
        have hk0 : multinacci 2 (-((k : ℕ) : ℤ)) = Int.fib (-((k : ℕ) : ℤ)) := by
          rcases k with _ | k'
          · simpa [Nat.kBonacci_two_eq_fib] using multinacci_natCast 2 0
          · exact ih k' (by omega)
        have hfib := Int.fib_add_two (-(((k + 1 + 1 : ℕ) : ℤ)))
        have hf1 : -(((k + 1 + 1 : ℕ) : ℤ)) + 2 = -((k : ℕ) : ℤ) := by omega
        have hf2 : -(((k + 1 + 1 : ℕ) : ℤ)) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
        rw [hf1, hf2] at hfib
        linarith

/-- At order `lam = 3` and nonnegative integer indices, `multinacci 3` agrees with
`Nat.tribonacci`. -/
theorem multinacci_three_natCast (n : ℕ) :
    multinacci 3 (n : ℤ) = (Nat.tribonacci n : ℤ) := by
  rw [multinacci_natCast, Nat.tribonacci_def]

/-- Bilateral tribonacci recurrence $f_{n+3} = f_n + f_{n+1} + f_{n+2}$ for all
$n \in \mathbb{Z}$. -/
theorem multinacci_three_add_three (n : ℤ) :
    multinacci 3 (n + 3) = multinacci 3 n + multinacci 3 (n + 1) + multinacci 3 (n + 2) := by
  have h := multinacci_add_eq_sum (by decide : 0 < 3) n
  have hr : Finset.range 3 = {0, 1, 2} := rfl
  rw [Nat.cast_ofNat] at h
  rw [h, hr]
  simp [add_assoc]

/-! ### Generalized Fibonacci (multinacci) matrices -/

/-- The $\lambda \times \lambda$ generalized Fibonacci (multinacci) matrix $Q_\lambda$ over a
commutative ring `R`, with `1`s across row `0`, `1`s on the subdiagonal `j + 1 = i`, and `0`s
elsewhere. -/
def multinacciQ (R : Type*) [CommRing R] (lam : ℕ) : Matrix (Fin lam) (Fin lam) R :=
  Matrix.of fun i j : Fin lam ↦
    if (i : ℕ) = 0 then 1 else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0

theorem multinacciQ_def (R : Type*) [CommRing R] (lam : ℕ) :
    multinacciQ R lam =
      Matrix.of fun i j : Fin lam ↦
        if (i : ℕ) = 0 then 1 else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  rfl

@[simp]
theorem multinacciQ_apply (R : Type*) [CommRing R] {lam : ℕ} (i j : Fin lam) :
    multinacciQ R lam i j =
      if (i : ℕ) = 0 then 1 else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  rfl

/-- The explicit one-step inverse matrix $Q_\lambda^{-1}$ of `multinacciQ R lam`, having `1` on
the superdiagonal `j = i + 1` for `i + 1 < lam` and `(1, -1, ..., -1)` along the bottom row
`i = lam - 1`. -/
def multinacciInvQ (R : Type*) [CommRing R] (lam : ℕ) : Matrix (Fin lam) (Fin lam) R :=
  Matrix.of fun i j : Fin lam ↦
    if (i : ℕ) + 1 < lam then
      if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
    else
      if (j : ℕ) = 0 then 1 else -1

theorem multinacciInvQ_def (R : Type*) [CommRing R] (lam : ℕ) :
    multinacciInvQ R lam =
      Matrix.of fun i j : Fin lam ↦
        if (i : ℕ) + 1 < lam then
          if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
        else
          if (j : ℕ) = 0 then 1 else -1 := by
  rfl

@[simp]
theorem multinacciInvQ_apply (R : Type*) [CommRing R] {lam : ℕ} (i j : Fin lam) :
    multinacciInvQ R lam i j =
      if (i : ℕ) + 1 < lam then
        if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
      else
        if (j : ℕ) = 0 then 1 else -1 := by
  rfl

/-- The $\lambda \times \lambda$ integer multinacci entry matrix at integer exponent
$k \in \mathbb{Z}$, whose $(i, j)$-entry is $\sum_{m = j}^{\lambda - 1} f_{k - 1 - i + m}$. At
$j = 0$ this sum reduces by the $\lambda$-th order recurrence to $f_{k + \lambda - 1 - i}$, and at
$j = \lambda - 1$ it reduces to the single term $f_{k + \lambda - 2 - i}$. -/
def multinacciEntryMatrix (lam : ℕ) (k : ℤ) : Matrix (Fin lam) (Fin lam) ℤ :=
  Matrix.of fun i j : Fin lam ↦
    ∑ m ∈ Finset.Ico (j : ℕ) lam, multinacci lam (k - 1 - (i : ℕ) + m)

theorem multinacciEntryMatrix_def (lam : ℕ) (k : ℤ) :
    multinacciEntryMatrix lam k =
      Matrix.of fun i j : Fin lam ↦
        ∑ m ∈ Finset.Ico (j : ℕ) lam, multinacci lam (k - 1 - (i : ℕ) + m) := by
  rfl

@[simp]
theorem multinacciEntryMatrix_apply {lam : ℕ} (k : ℤ) (i j : Fin lam) :
    multinacciEntryMatrix lam k i j =
      ∑ m ∈ Finset.Ico (j : ℕ) lam, multinacci lam (k - 1 - (i : ℕ) + m) := by
  rfl

theorem multinacciEntryMatrix_col_zero {lam : ℕ} (hlam : 0 < lam) (k : ℤ) (i : Fin lam) :
    multinacciEntryMatrix lam k i ⟨0, hlam⟩ = multinacci lam (k + lam - 1 - (i : ℕ)) := by
  rw [multinacciEntryMatrix_apply, Nat.Ico_zero_eq_range]
  have harg : k + (lam : ℤ) - 1 - (i : ℕ) = (k - 1 - (i : ℕ)) + lam := by ring
  rw [harg, multinacci_add_eq_sum hlam]

theorem multinacciEntryMatrix_col_last {lam : ℕ} (hlam : 0 < lam) (k : ℤ) (i : Fin lam) :
    multinacciEntryMatrix lam k i ⟨lam - 1, Nat.sub_lt hlam Nat.one_pos⟩ =
      multinacci lam (k + lam - 2 - (i : ℕ)) := by
  rw [multinacciEntryMatrix_apply]
  have hIco : Finset.Ico (lam - 1) lam = {lam - 1} := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton]
  congr 1
  omega

/-- Ring-cast image of `multinacciEntryMatrix lam k` in `Matrix (Fin lam) (Fin lam) R`. -/
def multinacciKeyMod (R : Type*) [CommRing R] (lam : ℕ) (k : ℤ) :
    Matrix (Fin lam) (Fin lam) R :=
  (multinacciEntryMatrix lam k).map (Int.castRingHom R)

theorem multinacciKeyMod_def (R : Type*) [CommRing R] (lam : ℕ) (k : ℤ) :
    multinacciKeyMod R lam k = (multinacciEntryMatrix lam k).map (Int.castRingHom R) := by
  rfl

@[simp]
theorem multinacciKeyMod_apply (R : Type*) [CommRing R] {lam : ℕ} (k : ℤ) (i j : Fin lam) :
    multinacciKeyMod R lam k i j = (multinacciEntryMatrix lam k i j : R) := by
  rfl

/-! ### Classical ciphers and proposed Multinacci-Affine-Hill key exchange -/

/-- Hill cipher encryption of a $1 \times n$ row block `P` by right multiplication `P ᵥ* K`. -/
def hillEncrypt {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (P : Fin n → R) : Fin n → R :=
  P ᵥ* K

theorem hillEncrypt_def {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (P : Fin n → R) :
    hillEncrypt K P = P ᵥ* K := by
  rfl

@[simp]
theorem hillEncrypt_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (P : Fin n → R) (j : Fin n) :
    hillEncrypt K P j = (P ᵥ* K) j := by
  rfl

/-- Hill cipher decryption of a $1 \times n$ row block `C` by right multiplication `C ᵥ* K⁻¹`. -/
noncomputable def hillDecrypt {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (C : Fin n → R) : Fin n → R :=
  C ᵥ* K⁻¹

theorem hillDecrypt_def {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (C : Fin n → R) :
    hillDecrypt K C = C ᵥ* K⁻¹ := by
  rfl

@[simp]
theorem hillDecrypt_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (C : Fin n → R) (j : Fin n) :
    hillDecrypt K C j = (C ᵥ* K⁻¹) j := by
  rfl

/-- Affine cipher encryption $y = a x + b$ in $\mathbb{Z}/m\mathbb{Z}$. -/
def affineEncrypt {m : ℕ} (a b x : ZMod m) : ZMod m :=
  a * x + b

@[simp]
theorem affineEncrypt_def {m : ℕ} (a b x : ZMod m) :
    affineEncrypt a b x = a * x + b := by
  rfl

/-- Affine cipher decryption $x = a^{-1}(y - b)$ in $\mathbb{Z}/m\mathbb{Z}$. -/
def affineDecrypt {m : ℕ} (a b y : ZMod m) : ZMod m :=
  a⁻¹ * (y - b)

@[simp]
theorem affineDecrypt_def {m : ℕ} (a b y : ZMod m) :
    affineDecrypt a b y = a⁻¹ * (y - b) := by
  rfl

/-- Affine-Hill cipher encryption $C_i = P_i K + B$ on $1 \times n$ row blocks. -/
def affineHillEncrypt {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B P : Fin n → R) : Fin n → R :=
  P ᵥ* K + B

theorem affineHillEncrypt_def {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B P : Fin n → R) :
    affineHillEncrypt K B P = P ᵥ* K + B := by
  rfl

@[simp]
theorem affineHillEncrypt_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B P : Fin n → R) (j : Fin n) :
    affineHillEncrypt K B P j = (P ᵥ* K) j + B j := by
  rfl

/-- Affine-Hill cipher decryption $P_i = (C_i - B) K^{-1}$ on $1 \times n$ row blocks. -/
noncomputable def affineHillDecrypt {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) : Fin n → R :=
  (C - B) ᵥ* K⁻¹

theorem affineHillDecrypt_def {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) :
    affineHillDecrypt K B C = (C - B) ᵥ* K⁻¹ := by
  rfl

@[simp]
theorem affineHillDecrypt_apply {n : ℕ} {R : Type*} [CommRing R]
    (K : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (j : Fin n) :
    affineHillDecrypt K B C j = ((C - B) ᵥ* K⁻¹) j := by
  rfl

/-- Second public-key component $E_2 \equiv E_1^D \pmod p$ in ElGamal key generation. -/
def elGamalPublicSecond {p : ℕ} (E₁ : ZMod p) (D : ℕ) : ZMod p :=
  E₁ ^ D

@[simp]
theorem elGamalPublicSecond_def {p : ℕ} (E₁ : ZMod p) (D : ℕ) :
    elGamalPublicSecond E₁ D = E₁ ^ D := by
  rfl

/-- Alice's ElGamal ephemeral signature $k = (E_1^e \bmod p) \in \mathbb{N}$. -/
def elGamalSignature {p : ℕ} (E₁ : ZMod p) (e : ℕ) : ℕ :=
  (E₁ ^ e).val

@[simp]
theorem elGamalSignature_def {p : ℕ} (E₁ : ZMod p) (e : ℕ) :
    elGamalSignature E₁ e = (E₁ ^ e).val := by
  rfl

/-- Alice's shared secret matrix order $\lambda = (E_2^e \bmod p) \in \mathbb{N}$. -/
def elGamalSharedOrder {p : ℕ} (E₂ : ZMod p) (e : ℕ) : ℕ :=
  (E₂ ^ e).val

@[simp]
theorem elGamalSharedOrder_def {p : ℕ} (E₂ : ZMod p) (e : ℕ) :
    elGamalSharedOrder E₂ e = (E₂ ^ e).val := by
  rfl

/-- Bob's recovery $\lambda = (k^D \bmod p) \in \mathbb{N}$ of the shared secret matrix order from
ephemeral signature `k` and private key `D`. -/
def elGamalRecoverOrder (p k D : ℕ) : ℕ :=
  ((k : ZMod p) ^ D).val

@[simp]
theorem elGamalRecoverOrder_def (p k D : ℕ) :
    elGamalRecoverOrder p k D = ((k : ZMod p) ^ D).val := by
  rfl

/-- Encryption of a $1 \times \lambda$ plaintext block `P` over `R` using the multinacci key matrix
`multinacciKeyMod R lam k` and shift vector `B`. -/
def multinacciSchemeEncrypt {R : Type*} [CommRing R] (lam : ℕ) (k : ℤ)
    (B P : Fin lam → R) : Fin lam → R :=
  P ᵥ* multinacciKeyMod R lam k + B

theorem multinacciSchemeEncrypt_def {R : Type*} [CommRing R] (lam : ℕ) (k : ℤ)
    (B P : Fin lam → R) :
    multinacciSchemeEncrypt lam k B P = P ᵥ* multinacciKeyMod R lam k + B := by
  rfl

@[simp]
theorem multinacciSchemeEncrypt_apply {R : Type*} [CommRing R] {lam : ℕ} (k : ℤ)
    (B P : Fin lam → R) (j : Fin lam) :
    multinacciSchemeEncrypt lam k B P j = (P ᵥ* multinacciKeyMod R lam k) j + B j := by
  rfl

/-- Decryption of a $1 \times \lambda$ ciphertext block `C` over `R` using the inverse multinacci
entry matrix `multinacciKeyMod R lam (-k)` and shift vector `B`. -/
def multinacciSchemeDecrypt {R : Type*} [CommRing R] (lam : ℕ) (k : ℤ)
    (B C : Fin lam → R) : Fin lam → R :=
  (C - B) ᵥ* multinacciKeyMod R lam (-k)

theorem multinacciSchemeDecrypt_def {R : Type*} [CommRing R] (lam : ℕ) (k : ℤ)
    (B C : Fin lam → R) :
    multinacciSchemeDecrypt lam k B C = (C - B) ᵥ* multinacciKeyMod R lam (-k) := by
  rfl

@[simp]
theorem multinacciSchemeDecrypt_apply {R : Type*} [CommRing R] {lam : ℕ} (k : ℤ)
    (B C : Fin lam → R) (j : Fin lam) :
    multinacciSchemeDecrypt lam k B C j = ((C - B) ᵥ* multinacciKeyMod R lam (-k)) j := by
  rfl

end Papers.arxiv_2003_11936
