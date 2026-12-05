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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Papers.arxiv_2003_11936.MultinacciMatrices

import Mathlib.Data.Fin.Rev
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Brute-Force Key-Space Cardinalities and Asymptotic Complexity Analysis

This module formalizes Section 5 of Kalika Prasad and Hrishikesh Mahato, *Cryptography using
generalized Fibonacci matrices with Affine-Hill cipher* (`arXiv:2003.11936v1`), establishing the
brute-force matrix key-space cardinalities, the general linear group key-space formulas and
$\mathbb{F}_{37}$ table values, the divergence of $|GL_\lambda(\mathbb{F}_p)|$ as $\lambda \to
\infty$, and the Big-$\mathcal{O}$ complexity comparison between standard matrix multiplication
and generalized Fibonacci matrix updates under standard Lean axioms.

## Main declarations

* Full matrix space and $GL_\lambda(R)$ multinacci units: `card_matrix_space_zmod`,
  `example3_matrix_space_card`, `multinacciGL`, `multinacciGL_def`, `coe_multinacciGL`,
  `coe_multinacciGL_inv`, `coe_multinacciGL_eq_keyMod`, `multinacciGL_zero`,
  `multinacciGL_inv`, `multinacciGL_mul_neg`, `multinacciGL_neg_mul`, `multinacciGL_add`,
  `multinacciGL_zpow`, `det_multinacciGL`.
* $GL_\lambda(\mathbb{F}_p)$ cardinalities, $\mathbb{F}_{37}$ strength table, and divergence:
  `card_GL_zmod`, `card_GL_zmod_rev`, `example4_key_coe`, `example4_GL50_zmod37`,
  `table_card_GL1_zmod37`, `table_card_GL2_zmod37`, `table_card_GL2_zmod37_ne_36`,
  `table_card_GL3_zmod37`, `table_card_GL4_zmod37`, `card_GL_zmod_lt_card_matrix_space`,
  `pow_sub_one_le_card_GL_zmod`, `sub_one_le_card_GL_zmod`, `tendsto_card_GL_zmod_atTop`.
* Big-$\mathcal{O}$ complexity and generalized Fibonacci matrix step operations: `paperBigO`,
  `paperBigO_def`, `mem_paperBigO_iff`, `mem_paperBigO_iff_pos_threshold`,
  `mem_paperBigO_imp_isBigO`, `paperBigO_iff_eventually_nonneg_and_isBigO`,
  `mem_paperBigO_iff_isBigO`, `cubic_mem_paperBigO`, `matMul_ops_mem_paperBigO_cubic`,
  `cubic_not_mem_paperBigO_linear`, `multinacciEntryMatrix_col_add_succ`,
  `multinacciEntryMatrix_succ_row_succ`, `multinacciEntryMatrix_succ_row_zero_last`,
  `multinacciEntryMatrix_succ_row_zero_add`, `multinacciKeyMod_succ_row_succ`,
  `multinacciKeyMod_succ_row_zero_add`, `multinacci_step_linear_bigO`, `linear_mem_paperBigO`,
  `linear_mem_paperBigO_cubic`, `multinacci_step_mem_paperBigO_cubic`, `linear_isBigO_cubic`,
  `multinacci_step_isBigO_cubic`.

## Source correspondence

* `KalikaFibonacciAffine.tex`, Section 5.1, lines 670-676 (Definition 5.1, Example 3):
  `card_matrix_space_zmod`, `example3_matrix_space_card`.
* `KalikaFibonacciAffine.tex`, Section 5.1, lines 677-729 (, Example 4, strength
  table over $\mathbb{F}_{37}$, and $|GL_\lambda(\mathbb{F}_p)| \to \infty$) and Section 5.3,
  lines 742-745 (invertibility of $Q_\lambda^k$ over commutative rings $\mathbb{Z}_n$):
  `multinacciGL`, `card_GL_zmod`, `card_GL_zmod_rev`, `example4_key_coe`,
  `example4_GL50_zmod37`, `table_card_GL1_zmod37`, `table_card_GL2_zmod37`,
  `table_card_GL2_zmod37_ne_36`, `table_card_GL3_zmod37`, `table_card_GL4_zmod37`,
  `pow_sub_one_le_card_GL_zmod`, `sub_one_le_card_GL_zmod`, `tendsto_card_GL_zmod_atTop`.
* `KalikaFibonacciAffine.tex`, Section 5.2, lines 731-740 (Big-$\mathcal{O}$ set definition and
  $\mathcal{O}(\lambda)$ vs. $\mathcal{O}(n^3)$ matrix step complexity referencing
  ): `paperBigO`, `mem_paperBigO_iff_isBigO`, `cubic_mem_paperBigO`,
  `cubic_not_mem_paperBigO_linear`, `multinacciEntryMatrix_succ_row_succ`,
  `multinacciEntryMatrix_succ_row_zero_last`, `multinacciEntryMatrix_succ_row_zero_add`,
  `multinacci_step_linear_bigO`, `linear_isBigO_cubic`, `multinacci_step_isBigO_cubic`.

## Formalization Notes

* In `KalikaFibonacciAffine.tex`, Section 5.1, lines 698-701, the $\lambda = 1$ rows of the
  $\mathbb{F}_{37}$ table print $Q_1^k \to |GL_2(F_{37})| = 36$ with subscript $2$ instead of
  $|GL_1(F_{37})| = 36$; `table_card_GL1_zmod37` proves $|GL_1(\mathbb{F}_{37})| = 36$, while
  `table_card_GL2_zmod37` and `table_card_GL2_zmod37_ne_36` prove
  $|GL_2(\mathbb{F}_{37})| = 1822176 \ne 36$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2003_11936

open Matrix BigOperators Asymptotics Filter

/-! ### Full matrix key space and generalized Fibonacci units in $GL_\lambda(R)$ -/

/-- Cardinality of the ambient space of $\lambda \times \lambda$ matrices over `ZMod p` for any
nonzero modulus `p`. -/
theorem card_matrix_space_zmod (p lam : ℕ) [NeZero p] :
    Nat.card (Matrix (Fin lam) (Fin lam) (ZMod p)) = p ^ (lam ^ 2) := by
  rw [Matrix.card_matrix, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, Nat.card_fin, ← sq]

/-- At $p = 37$ and $\lambda = 50$, the ambient space of $50 \times 50$ matrices over
$\mathbb{Z}/37\mathbb{Z}$ has cardinality $37^{50^2} = 37^{2500}$. -/
theorem example3_matrix_space_card :
    Nat.card (Matrix (Fin 50) (Fin 50) (ZMod 37)) = 37 ^ (50 ^ 2) ∧
      Nat.card (Matrix (Fin 50) (Fin 50) (ZMod 37)) = 37 ^ 2500 := by
  have h1 := card_matrix_space_zmod 37 50
  have hexp : 50 ^ 2 = 2500 := by norm_num
  exact ⟨h1, hexp ▸ h1⟩

/-- The bilateral generalized Fibonacci power $Q_\lambda^k$ packaged as an element of the
general linear group `Matrix.GeneralLinearGroup (Fin lam) R` over any commutative ring `R` for
$\lambda \ge 1$, with explicit inverse $Q_\lambda^{-k}$. -/
noncomputable def multinacciGL (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    Matrix.GeneralLinearGroup (Fin lam) R where
  val := multinacciQ R lam ^ k
  inv := multinacciQ R lam ^ (-k)
  val_inv := by
    rw [multinacciQ_zpow R hlam k, multinacciQ_zpow R hlam (-k)]
    exact multinacciKeyMod_mul_neg R hlam k
  inv_val := by
    rw [multinacciQ_zpow R hlam (-k), multinacciQ_zpow R hlam k]
    exact multinacciKeyMod_neg_mul R hlam k

theorem multinacciGL_def (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciGL R hlam k =
      ⟨multinacciQ R lam ^ k, multinacciQ R lam ^ (-k),
        by rw [multinacciQ_zpow R hlam k, multinacciQ_zpow R hlam (-k)]
           exact multinacciKeyMod_mul_neg R hlam k,
        by rw [multinacciQ_zpow R hlam (-k), multinacciQ_zpow R hlam k]
           exact multinacciKeyMod_neg_mul R hlam k⟩ := by rfl

@[simp]
theorem coe_multinacciGL (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciGL R hlam k : Matrix (Fin lam) (Fin lam) R) = multinacciQ R lam ^ k := by rfl

/-- Underlying matrix of the inverse `(multinacciGL R hlam k)⁻¹` in $GL_\lambda(R)$. -/
theorem coe_multinacciGL_inv (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (((multinacciGL R hlam k)⁻¹ : Matrix.GeneralLinearGroup (Fin lam) R) :
        Matrix (Fin lam) (Fin lam) R) = multinacciQ R lam ^ (-k) := by rfl

/-- The underlying matrix of `multinacciGL R hlam k` coincides with the explicit multinacci
entry matrix `multinacciKeyMod R lam k` over any commutative ring `R`. -/
theorem coe_multinacciGL_eq_keyMod (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciGL R hlam k : Matrix (Fin lam) (Fin lam) R) = multinacciKeyMod R lam k := by
  rw [coe_multinacciGL, multinacciQ_zpow R hlam k]

/-- At exponent $k = 0$, `multinacciGL R hlam 0` is the identity element of $GL_\lambda(R)$. -/
@[simp]
theorem multinacciGL_zero (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) :
    multinacciGL R hlam 0 = 1 := by ext i j; simp

/-- Inversion in $GL_\lambda(R)$ negates the integer exponent of `multinacciGL`. -/
@[simp]
theorem multinacciGL_inv (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciGL R hlam k)⁻¹ = multinacciGL R hlam (-k) := Units.ext rfl

/-- Right inverse identity `multinacciGL R hlam k * multinacciGL R hlam (-k) = 1` in
$GL_\lambda(R)$ over any commutative ring `R` (including `ZMod n` for arbitrary
$n \in \mathbb{N}$). -/
theorem multinacciGL_mul_neg (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciGL R hlam k * multinacciGL R hlam (-k) = 1 := by
  rw [← multinacciGL_inv, mul_inv_cancel]

/-- Left inverse identity `multinacciGL R hlam (-k) * multinacciGL R hlam k = 1` in
$GL_\lambda(R)$ over any commutative ring `R`. -/
theorem multinacciGL_neg_mul (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciGL R hlam (-k) * multinacciGL R hlam k = 1 := by
  rw [← multinacciGL_inv, inv_mul_cancel]

/-- Group multiplication of `multinacciGL` elements adds their integer exponents. -/
theorem multinacciGL_add (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k₁ k₂ : ℤ) :
    multinacciGL R hlam (k₁ + k₂) = multinacciGL R hlam k₁ * multinacciGL R hlam k₂ := by
  apply Units.ext; rw [Units.val_mul, coe_multinacciGL, coe_multinacciGL, coe_multinacciGL]
  exact Matrix.zpow_add (isUnit_det_multinacciQ R hlam) k₁ k₂

/-- Integer group powers of the generator `multinacciGL R hlam 1` recover
`multinacciGL R hlam k`. -/
theorem multinacciGL_zpow (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    (multinacciGL R hlam 1) ^ k = multinacciGL R hlam k := by
  induction k with
  | zero => simp
  | succ m ih => rw [_root_.zpow_add, zpow_one, ih, ← multinacciGL_add]
  | pred m ih => rw [_root_.zpow_sub, zpow_one, ih, multinacciGL_inv, ← multinacciGL_add]; rfl

/-- Unit determinant of `multinacciGL R hlam k` in $R^\times$ as a sign power
$((-1)^{\lambda - 1})^k$. -/
theorem det_multinacciGL (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    ((Matrix.GeneralLinearGroup.det (multinacciGL R hlam k) : Rˣ) : R) =
      ((((-1 : Rˣ) ^ (lam - 1)) ^ k : Rˣ) : R) := (det_multinacciQ_zpow R hlam k).1

/-! ### Cardinality of $GL_\lambda(\mathbb{F}_p)$, $\mathbb{F}_{37}$ table, and divergence -/

/-- Order of the general linear group $GL_\lambda(\mathbb{F}_p)$ over the prime field `ZMod p`
in ascending-exponent product form $\prod_{i=0}^{\lambda-1} (p^\lambda - p^i)$. -/
theorem card_GL_zmod (p lam : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin lam) (ZMod p)) =
      ∏ i : Fin lam, (p ^ lam - p ^ (i : ℕ)) := by
  simpa [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod p) lam

/-- Order of the general linear group $GL_\lambda(\mathbb{F}_p)$ in descending-exponent product
form $(p^\lambda - p^{\lambda-1})(p^\lambda - p^{\lambda-2}) \cdots (p^\lambda - 1)$. -/
theorem card_GL_zmod_rev (p lam : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin lam) (ZMod p)) =
      ∏ i : Fin lam, (p ^ lam - p ^ (lam - 1 - (i : ℕ))) := by
  rw [card_GL_zmod, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hrev : ((Fin.revPerm i : Fin lam) : ℕ) = lam - 1 - (i : ℕ) := by
    change (i.rev : ℕ) = lam - 1 - (i : ℕ); rw [Fin.val_rev]; omega
  rw [hrev]

private theorem fact_prime_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- The $50 \times 50$ key matrix $K = Q_{50}^{19}$ over $\mathbb{F}_{37}$ defines the invertible
group element `multinacciGL (ZMod 37) _ 19` in $GL_{50}(\mathbb{F}_{37})$. -/
theorem example4_key_coe :
    (multinacciGL (ZMod 37) (by decide : 0 < 50) 19 : Matrix (Fin 50) (Fin 50) (ZMod 37)) =
      multinacciQ (ZMod 37) 50 ^ (19 : ℤ) :=
  coe_multinacciGL (ZMod 37) (by decide : 0 < 50) 19

/-- Order of $GL_{50}(\mathbb{F}_{37})$ in descending-factor product form
$\prod_{i=0}^{49} (37^{50} - 37^{49 - i})$. -/
theorem example4_GL50_zmod37 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 50) (ZMod 37)) =
      ∏ i : Fin 50, (37 ^ 50 - 37 ^ (50 - 1 - (i : ℕ))) := @card_GL_zmod_rev 37 50 fact_prime_37

/-- Exact order $|GL_1(\mathbb{F}_{37})| = 36$. -/
theorem table_card_GL1_zmod37 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod 37)) = 36 := by
  rw [@card_GL_zmod 37 1 fact_prime_37, Fin.prod_univ_one]; norm_num

/-- Exact order $|GL_2(\mathbb{F}_{37})| = (37^2 - 37)(37^2 - 1) = 1822176$. -/
theorem table_card_GL2_zmod37 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 37)) = 1822176 := by
  rw [@card_GL_zmod 37 2 fact_prime_37, Fin.prod_univ_two]; norm_num

/-- Non-equality $|GL_2(\mathbb{F}_{37})| \ne 36$, distinguishing $|GL_2(\mathbb{F}_{37})|$ from
$|GL_1(\mathbb{F}_{37})| = 36$. -/
theorem table_card_GL2_zmod37_ne_36 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 37)) ≠ 36 := by
  rw [table_card_GL2_zmod37]; norm_num

/-- Exact order $|GL_3(\mathbb{F}_{37})| = (37^3 - 37^2)(37^3 - 37)(37^3 - 1) =
126354399631488$. -/
theorem table_card_GL3_zmod37 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 37)) = 126354399631488 := by
  rw [@card_GL_zmod 37 3 fact_prime_37, Fin.prod_univ_three]; norm_num

/-- Exact order $|GL_4(\mathbb{F}_{37})| = \prod_{i=0}^3 (37^4 - 37^i) =
11995053940800994760202240$. -/
theorem table_card_GL4_zmod37 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 4) (ZMod 37)) = 11995053940800994760202240 := by
  rw [@card_GL_zmod 37 4 fact_prime_37, Fin.prod_univ_four]; norm_num

/-- For every prime $p$ and $\lambda \ge 1$, the invertible matrix group $GL_\lambda(\mathbb{F}_p)$
has strictly fewer elements than the full matrix space $M_\lambda(\mathbb{F}_p)$ of size
$p^{\lambda^2}$. -/
theorem card_GL_zmod_lt_card_matrix_space (p : ℕ) [Fact p.Prime] {lam : ℕ} (hlam : 0 < lam) :
    Nat.card (Matrix.GeneralLinearGroup (Fin lam) (ZMod p)) <
      Nat.card (Matrix (Fin lam) (Fin lam) (ZMod p)) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  rw [card_GL_zmod, card_matrix_space_zmod]; have : Nonempty (Fin lam) := ⟨⟨0, hlam⟩⟩
  have hlt : ∏ i : Fin lam, (p ^ lam - p ^ (i : ℕ)) < ∏ _i : Fin lam, p ^ lam :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt i.isLt))
      (fun i _ ↦ Nat.sub_lt (pow_pos hp.pos lam) (pow_pos hp.pos (i : ℕ))) Finset.univ_nonempty
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq] using hlt

/-- Lower bound $p^\lambda - 1 \le |GL_\lambda(\mathbb{F}_p)|$ for every prime $p$ and matrix
order $\lambda \ge 1$. -/
theorem pow_sub_one_le_card_GL_zmod (p : ℕ) [Fact p.Prime] {lam : ℕ} (hlam : 0 < lam) :
    p ^ lam - 1 ≤ Nat.card (Matrix.GeneralLinearGroup (Fin lam) (ZMod p)) := by
  have hp : p.Prime := Fact.out; rw [card_GL_zmod]; let i₀ : Fin lam := ⟨0, hlam⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    show p ^ lam - p ^ (i₀ : ℕ) = p ^ lam - 1 by simp [i₀]]
  have hprod : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (p ^ lam - p ^ (i : ℕ)) :=
    Finset.one_le_prod fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt i.isLt)
  simpa using Nat.mul_le_mul_left (p ^ lam - 1) hprod

/-- Lower bound $p - 1 \le |GL_\lambda(\mathbb{F}_p)|$ for every prime $p$ and $\lambda \ge 1$,
showing that $|GL_\lambda(\mathbb{F}_p)|$ grows without bound as the prime modulus $p$ grows. -/
theorem sub_one_le_card_GL_zmod (p : ℕ) [Fact p.Prime] {lam : ℕ} (hlam : 0 < lam) :
    p - 1 ≤ Nat.card (Matrix.GeneralLinearGroup (Fin lam) (ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hpow : p ≤ p ^ lam := by simpa using Nat.pow_le_pow_right hp.pos hlam
  exact (Nat.sub_le_sub_right hpow 1).trans (pow_sub_one_le_card_GL_zmod p hlam)

/-- For any fixed prime $p$, the key-space size $|GL_\lambda(\mathbb{F}_p)|$ diverges to
$\infty$ as the matrix order $\lambda \to \infty$. -/
theorem tendsto_card_GL_zmod_atTop (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun lam : ℕ ↦ Nat.card (Matrix.GeneralLinearGroup (Fin lam) (ZMod p)))
      Filter.atTop Filter.atTop := by
  have hp : p.Prime := Fact.out
  rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨max b 1, fun lam hlam ↦ ?_⟩
  have hpos : 0 < lam := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hlam)
  have hblam : b ≤ lam := le_of_max_le_left hlam
  have hlt : lam < p ^ lam :=
    lt_of_lt_of_le lam.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le lam)
  exact (show b ≤ p ^ lam - 1 by omega).trans (pow_sub_one_le_card_GL_zmod p hpos)

/-! ### Big-$\mathcal{O}$ complexity and generalized Fibonacci matrix step operations -/

/-- Set of nonnegative real-valued complexity functions $\mathcal{O}(g)$ bounded above for all
sufficiently large $n \in \mathbb{N}$ by a positive constant multiple of $g(n)$. -/
def paperBigO (g : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {f | ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ f n ∧ f n ≤ a * g n}

theorem paperBigO_def (g : ℕ → ℝ) :
    paperBigO g =
      {f | ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ f n ∧ f n ≤ a * g n} := by rfl

@[simp]
theorem mem_paperBigO_iff {f g : ℕ → ℝ} :
    f ∈ paperBigO g ↔
      ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ f n ∧ f n ≤ a * g n := Iff.rfl

/-- Requiring a strictly positive integer threshold $n_0 > 0$ defines the exact same set
`paperBigO g`. -/
theorem mem_paperBigO_iff_pos_threshold {f g : ℕ → ℝ} :
    f ∈ paperBigO g ↔
      ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → 0 ≤ f n ∧ f n ≤ a * g n := by
  rw [mem_paperBigO_iff]
  exact ⟨fun ⟨a, ha, n₀, hn₀⟩ ↦
      ⟨a, ha, max n₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right n₀ 1),
        fun n hn ↦ hn₀ n ((le_max_left n₀ 1).trans hn)⟩,
    fun ⟨a, ha, n₀, _, hn₀⟩ ↦ ⟨a, ha, n₀, hn₀⟩⟩

/-- Every function in `paperBigO g` satisfies Mathlib's asymptotic relation
`f =O[Filter.atTop] g`. -/
theorem mem_paperBigO_imp_isBigO {f g : ℕ → ℝ} (h : f ∈ paperBigO g) :
    f =O[Filter.atTop] g := by
  rcases h with ⟨a, ha, n₀, hn₀⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨a, Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩⟩
  obtain ⟨hf, hfg⟩ := hn₀ n hn
  have hg : 0 ≤ g n := by by_contra hneg; linarith [mul_neg_of_pos_of_neg ha (not_le.mp hneg)]
  rwa [Real.norm_of_nonneg hf, Real.norm_of_nonneg hg]

/-- Exact characterization of `paperBigO g` in terms of eventual nonnegativity and Mathlib's
`Asymptotics.IsBigO` over `Filter.atTop`. -/
theorem paperBigO_iff_eventually_nonneg_and_isBigO {f g : ℕ → ℝ} :
    f ∈ paperBigO g ↔
      (∀ᶠ n in Filter.atTop, 0 ≤ f n) ∧
        (∀ᶠ n in Filter.atTop, 0 ≤ g n) ∧ f =O[Filter.atTop] g := by
  constructor
  · intro h
    have hO : f =O[Filter.atTop] g := mem_paperBigO_imp_isBigO h
    rcases h with ⟨a, ha, n₀, hn₀⟩
    refine ⟨Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hn₀ n hn).1⟩,
      Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩, hO⟩
    obtain ⟨hf, hfg⟩ := hn₀ n hn
    by_contra hneg; linarith [mul_neg_of_pos_of_neg ha (not_le.mp hneg)]
  · rintro ⟨hf_ev, hg_ev, hO⟩
    rcases Asymptotics.isBigO_iff'.mp hO with ⟨c, hc, hc_ev⟩
    rcases Filter.eventually_atTop.mp (hf_ev.and (hg_ev.and hc_ev)) with ⟨n₀, hn₀⟩
    refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
    obtain ⟨hf, hg, hnorm⟩ := hn₀ n hn
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg hg] at hnorm
    exact ⟨hf, hnorm⟩

/-- For nonnegative functions `f, g : ℕ → ℝ`, membership in `paperBigO g` is equivalent to
`f =O[Filter.atTop] g`. -/
theorem mem_paperBigO_iff_isBigO {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    f ∈ paperBigO g ↔ f =O[Filter.atTop] g := by
  rw [paperBigO_iff_eventually_nonneg_and_isBigO]
  exact ⟨fun h ↦ h.2.2,
    fun hO ↦ ⟨Filter.Eventually.of_forall hf, Filter.Eventually.of_forall hg, hO⟩⟩

/-- Reflexivity of the cubic growth bound $n^3 \in \mathcal{O}(n^3)$ for standard $n \times n$
matrix multiplication scalar multiplications. -/
theorem cubic_mem_paperBigO :
    (fun n : ℕ ↦ (n : ℝ) ^ 3) ∈ paperBigO (fun n : ℕ ↦ (n : ℝ) ^ 3) :=
  ⟨1, zero_lt_one, 0, fun n _ ↦ ⟨by positivity, by dsimp only; linarith⟩⟩

/-- Total ring operations $n^3 + n^2 (n - 1)$ of naive $n \times n$ matrix multiplication lie
in $\mathcal{O}(n^3)$. -/
theorem matMul_ops_mem_paperBigO_cubic :
    (fun n : ℕ ↦ ((n ^ 3 + n ^ 2 * (n - 1) : ℕ) : ℝ)) ∈
      paperBigO (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine ⟨2, by norm_num, 0, fun n _ ↦ ⟨by positivity, ?_⟩⟩
  dsimp only
  have hnat : n ^ 3 + n ^ 2 * (n - 1) ≤ 2 * n ^ 3 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left (n ^ 2) (Nat.sub_le n 1)) (n ^ 3)).trans_eq
      (by ring)
  exact_mod_cast hnat

/-- Strict asymptotic separation: the cubic complexity function $n^3$ does not belong to the
linear complexity class $\mathcal{O}(n)$. -/
theorem cubic_not_mem_paperBigO_linear :
    (fun n : ℕ ↦ (n : ℝ) ^ 3) ∉ paperBigO (fun n : ℕ ↦ (n : ℝ)) := by
  rintro ⟨a, ha, n₀, hn₀⟩
  obtain ⟨m, hm⟩ := exists_nat_gt a
  let N : ℕ := max n₀ (max m 1)
  have hbound : (N : ℝ) ^ 3 ≤ a * (N : ℝ) := (hn₀ N (le_max_left _ _)).2
  have ha_lt_N : a < (N : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast (le_max_left m 1).trans (le_max_right n₀ _))
  have h1_le_N : (1 : ℝ) ≤ (N : ℝ) :=
    by exact_mod_cast (le_max_right m 1).trans (le_max_right n₀ _)
  have hsq : a < (N : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Backward suffix-sum recurrence across columns of `multinacciEntryMatrix`: each column
$j < \lambda - 1$ adds a single multinacci term to column $j + 1$. -/
theorem multinacciEntryMatrix_col_add_succ {lam : ℕ} (k : ℤ) (i j : Fin lam)
    (hj : (j : ℕ) + 1 < lam) :
    multinacciEntryMatrix lam k i j =
      multinacci lam (k - 1 - (i : ℕ) + (j : ℕ)) +
        multinacciEntryMatrix lam k i ⟨(j : ℕ) + 1, hj⟩ := by
  rw [multinacciEntryMatrix_apply, multinacciEntryMatrix_apply]
  have hsplit : Finset.Ico (j : ℕ) lam = insert (j : ℕ) (Finset.Ico ((j : ℕ) + 1) lam) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]

/-- In the matrix step $Q_\lambda^k \mapsto Q_\lambda^{k+1}$, every row $i + 1 > 0$ of
`multinacciEntryMatrix lam (k + 1)` copies row $i$ of `multinacciEntryMatrix lam k` with zero
ring operations. -/
theorem multinacciEntryMatrix_succ_row_succ {lam : ℕ} (k : ℤ) (i j : Fin lam)
    (hi : (i : ℕ) + 1 < lam) :
    multinacciEntryMatrix lam (k + 1) ⟨(i : ℕ) + 1, hi⟩ j =
      multinacciEntryMatrix lam k i j := by
  rw [multinacciEntryMatrix_apply, multinacciEntryMatrix_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by congr 1; dsimp; omega

/-- In the matrix step $Q_\lambda^k \mapsto Q_\lambda^{k+1}$, entry $(0, \lambda - 1)$ of
`multinacciEntryMatrix lam (k + 1)` copies entry $(0, 0)$ of `multinacciEntryMatrix lam k` with
zero ring operations. -/
theorem multinacciEntryMatrix_succ_row_zero_last {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciEntryMatrix lam (k + 1) ⟨0, hlam⟩ ⟨lam - 1, Nat.sub_lt hlam Nat.one_pos⟩ =
      multinacciEntryMatrix lam k ⟨0, hlam⟩ ⟨0, hlam⟩ := by
  rw [multinacciEntryMatrix_col_last hlam (k + 1), multinacciEntryMatrix_col_zero hlam k]
  congr 1; ring

/-- In the matrix step $Q_\lambda^k \mapsto Q_\lambda^{k+1}$, each entry $(0, j)$ for
$0 \le j < \lambda - 1$ of `multinacciEntryMatrix lam (k + 1)` is computed by a single addition
of entries $(0, 0)$ and $(0, j + 1)$ of `multinacciEntryMatrix lam k`, giving $\lambda - 1$
total additions across the entire $\lambda \times \lambda$ matrix step. -/
theorem multinacciEntryMatrix_succ_row_zero_add {lam : ℕ} (hlam : 0 < lam) (k : ℤ)
    (j : Fin lam) (hj : (j : ℕ) + 1 < lam) :
    multinacciEntryMatrix lam (k + 1) ⟨0, hlam⟩ j =
      multinacciEntryMatrix lam k ⟨0, hlam⟩ ⟨0, hlam⟩ +
        multinacciEntryMatrix lam k ⟨0, hlam⟩ ⟨(j : ℕ) + 1, hj⟩ := by
  rw [← multinacciEntryMatrix_mul_Q hlam k, Matrix.mul_apply]
  let x0 : Fin lam := ⟨0, hlam⟩
  let x1 : Fin lam := ⟨(j : ℕ) + 1, hj⟩
  have hx1_mem : x1 ∈ Finset.univ.erase x0 :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [x1, x0] at hv; omega,
      Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0), Finset.sum_eq_single_of_mem x1 hx1_mem]
  · simp [multinacciQ_apply, x0, x1]
  · intro x hx hxx1
    have hx0 : (x : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    simp [multinacciQ_apply, hx0, show (j : ℕ) + 1 ≠ (x : ℕ) from fun h ↦ hxx1 (Fin.ext h.symm)]

/-- Row-shift identity for `multinacciKeyMod R lam (k + 1)` over any commutative ring `R`. -/
theorem multinacciKeyMod_succ_row_succ (R : Type*) [CommRing R] {lam : ℕ} (k : ℤ)
    (i j : Fin lam) (hi : (i : ℕ) + 1 < lam) :
    multinacciKeyMod R lam (k + 1) ⟨(i : ℕ) + 1, hi⟩ j = multinacciKeyMod R lam k i j := by
  simp only [multinacciKeyMod_apply, multinacciEntryMatrix_succ_row_succ]

/-- Top-row single-addition update for `multinacciKeyMod R lam (k + 1)` over any commutative
ring `R`. -/
theorem multinacciKeyMod_succ_row_zero_add (R : Type*) [CommRing R] {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) (j : Fin lam) (hj : (j : ℕ) + 1 < lam) :
    multinacciKeyMod R lam (k + 1) ⟨0, hlam⟩ j =
      multinacciKeyMod R lam k ⟨0, hlam⟩ ⟨0, hlam⟩ +
        multinacciKeyMod R lam k ⟨0, hlam⟩ ⟨(j : ℕ) + 1, hj⟩ := by
  simp only [multinacciKeyMod_apply, multinacciEntryMatrix_succ_row_zero_add hlam k j hj,
    Int.cast_add]

/-- The $\lambda - 1$ addition count of a generalized Fibonacci matrix step (and of advancing
one term of the $\lambda$-th order recurrence) belongs to the linear class
$\mathcal{O}(\lambda)$. -/
theorem multinacci_step_linear_bigO :
    (fun lam : ℕ ↦ ((lam - 1 : ℕ) : ℝ)) ∈ paperBigO (fun lam : ℕ ↦ (lam : ℝ)) := by
  refine ⟨1, zero_lt_one, 0, fun lam _ ↦ ⟨by positivity, ?_⟩⟩
  dsimp only; rw [one_mul]; exact_mod_cast Nat.sub_le lam 1

/-- Linear complexity function $\lambda \in \mathcal{O}(\lambda)$. -/
theorem linear_mem_paperBigO :
    (fun lam : ℕ ↦ (lam : ℝ)) ∈ paperBigO (fun lam : ℕ ↦ (lam : ℝ)) :=
  ⟨1, zero_lt_one, 0, fun lam _ ↦ ⟨by positivity, by dsimp only; linarith⟩⟩

private theorem self_le_cube {lam : ℕ} (hlam : 1 ≤ lam) : lam ≤ lam ^ 3 :=
  calc
    lam = lam * 1 := (mul_one lam).symm
    _ ≤ lam * lam ^ 2 := Nat.mul_le_mul_left lam (Nat.one_le_pow 2 lam hlam)
    _ = lam ^ 3 := by ring

/-- Linear complexity is contained in cubic complexity: $\lambda \in \mathcal{O}(\lambda^3)$. -/
theorem linear_mem_paperBigO_cubic :
    (fun lam : ℕ ↦ (lam : ℝ)) ∈ paperBigO (fun lam : ℕ ↦ (lam : ℝ) ^ 3) := by
  refine ⟨1, zero_lt_one, 1, fun lam hlam ↦ ⟨by positivity, ?_⟩⟩
  dsimp only; rw [one_mul]; exact_mod_cast self_le_cube hlam

/-- The $\lambda - 1$ step addition count belongs to $\mathcal{O}(\lambda^3)$. -/
theorem multinacci_step_mem_paperBigO_cubic :
    (fun lam : ℕ ↦ ((lam - 1 : ℕ) : ℝ)) ∈ paperBigO (fun lam : ℕ ↦ (lam : ℝ) ^ 3) := by
  refine ⟨1, zero_lt_one, 1, fun lam hlam ↦ ⟨by positivity, ?_⟩⟩
  dsimp only; rw [one_mul]; exact_mod_cast (Nat.sub_le lam 1).trans (self_le_cube hlam)

/-- Mathlib `Asymptotics.IsBigO` form of $\lambda = \mathcal{O}(\lambda^3)$ as
$\lambda \to \infty$. -/
theorem linear_isBigO_cubic :
    (fun lam : ℕ ↦ (lam : ℝ)) =O[Filter.atTop] (fun lam : ℕ ↦ (lam : ℝ) ^ 3) :=
  mem_paperBigO_imp_isBigO linear_mem_paperBigO_cubic

/-- Mathlib `Asymptotics.IsBigO` form of $\lambda - 1 = \mathcal{O}(\lambda^3)$ as
$\lambda \to \infty$. -/
theorem multinacci_step_isBigO_cubic :
    (fun lam : ℕ ↦ ((lam - 1 : ℕ) : ℝ)) =O[Filter.atTop] (fun lam : ℕ ↦ (lam : ℝ) ^ 3) :=
  mem_paperBigO_imp_isBigO multinacci_step_mem_paperBigO_cubic

end Papers.arxiv_2003_11936
