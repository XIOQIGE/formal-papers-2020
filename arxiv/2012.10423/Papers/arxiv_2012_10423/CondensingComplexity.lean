module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Order.Lemmas
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Computational Complexity of QR-MPC and Standard MPC Condensing

Lean 4 formalization of the flop complexity analysis in Section 5.1 (`\label{eq:QRimpl}`,
`\label{eq:qr_sparsity}`, Lemma `\label{lem:qrcomplexity}`, and Theorem
`\label{thr:cond_complexity}`) of Alberto Bemporad and Gionata Cimini, *"Reduction of the Number
of Variables in Parametric Constrained Least-Squares Problems"*, `arXiv:2012.10423v1`.

## Main declarations

- **QR-MPC factorization complexity (`\label{lem:qrcomplexity}`)**: `chiR_sum`,
  `chiR_no_underflow`, `chiR_sum_cast_rat`, `chiR_sum_cast_real`, `chiQ_sum`, `chiQ_no_underflow`,
  `chiQ_sum_cast_rat`, `chiQ_sum_cast_real`, `chiQR_sum`, `chiQR_exact_eq`,
  `chiQR_exact_eq_real`, `chiQRS_sum`, `chiQRS_no_underflow`, `chiQRS_sum_cast_rat`,
  `chiQRS_sum_cast_real`, `chiQRS_sub_chiQR_eq`, `chiQRS_sub_chiQR_eq_real`, `chiQR_le_chiQRS`,
  `chiQRS_printed_poly`, `chiQRS_printed_erratum_witness`.
- **Standard vs. QR condensing (`\label{thr:cond_complexity}`)**: `chiS1`, `chiS2`, `chiS3`,
  `chiS4`, `chiS_sum`, `chiS_sum_eq`, `nnzQ1`, `two_mul_nnzQ1_cast_rat`, `nnzQ2`,
  `two_mul_nnzQ2_cast_rat`, `trueDenseAQ2Flops`, `trueDenseAQ2Flops_eq`, `chiQ1`, `chiQ2`,
  `chiQ3`, `chiQ4`, `chiQ_literal`, `chiQ_literal_eq`, `chiQ_t2_coeff_literal`,
  `chiQ_t2_coeff_printed`, `chiQ_printed_erratum_witness`, `chiQ4_negative_witness`.

## Source correspondence

In `input_parameterization_arxiv.tex` (`arXiv:2012.10423v1`),
Section 5.1 maps to:
- `\label{eq:qr_sparsity}` (L854–875): `nnzQ1`, `two_mul_nnzQ1_cast_rat`, `nnzQ2`,
  `two_mul_nnzQ2_cast_rat`.
- `\label{lem:qrcomplexity}` (L877–930), `\label{eq:chir_pre}`–`\label{eq:chi_QRS}` (L895–928):
  `chiR_sum`, `chiQ_sum`, `chiQR_sum`, `chiQR_exact_eq`, `chiQRS_sum`, `chiQRS_sub_chiQR_eq`.
- `\label{thr:cond_complexity}` (L934–1015), `\label{eq:chi_sf}`–`\label{eq:chi_qf}` (L945–952,
  L980–1013): `chiS1`–`chiS4`, `chiS_sum_eq`, `chiQ1`–`chiQ4`, `chiQ_literal_eq`.

## Formalization Notes

1. **Standard Givens QR formula `\eqref{eq:chi_QRS}` (`arXiv:2012.10423v1`, L926)**: evaluating
   `\eqref{eq:stdQR}` at `m = T(n_x + n_u)` and `n = T n_x` gives
   `T^3(5 n_x^3 + 12 n_x^2 n_u + 6 n_x n_u^2) - 3 T^2 n_x^2 - 2 T n_x`, while L926 prints
   `- 6 T^2(n_x^2 + n_u n_x)` (`chiQRS_printed_erratum_witness`: at `T = 1, n_x = 1, n_u = 1`,
   `chiQRS_sum = 18 ≠ 11`).
2. **`T^2` coefficient in `\eqref{eq:chi_qf}` (`arXiv:2012.10423v1`, L950)**: summing
   `\chi_{\mathrm{QR}}` (`\eqref{eq:chi_QR}`) and L998–1011 gives `+ 4 n_u n_x` in the `T^2`
   coefficient rather than `+ 2 n_u n_x` (`chiQ_printed_erratum_witness`).
3. **Omitted `n_u` factor in `\chi_4^q` (`arXiv:2012.10423v1`, L1011)**: `Q_2` has `T n_u` columns
   (`n_u` per block `Q_{2,i}`), so dense `A(\theta) Q_2` costs `O(T^2 n_u (n_x^2 + n_u^2))`
   (`trueDenseAQ2Flops_eq`); L1011 omits `n_u` and gives `-4 < 0` at `T = 2, n_x = 1, n_u = 1`
   (`chiQ4_negative_witness`).
4. **Block height in `\eqref{eq:q_sparsity}` (`arXiv:2012.10423v1`, L874)**: `\tilde{Q}_{2,i}` has
   `n_x + (n_x + n_u)(T - i)` rows (printed with `n_u` for `n_x`), giving total height
   `T(n_x + n_u)` and `2 \mathrm{nnz}(Q_2) = T^2(n_u^2 + n_u n_x) + T(n_u n_x + n_u)`.
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

/-! ### 1. Finite-Sum and Euclidean Division Utilities -/

section SumUtilities

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ r ∈ Finset.range n, f (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih]

private lemma sum_Icc_shift_eq_sum_range {α : Type*} [AddCommMonoid α] (a m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc (a + 1) (a + m), f i = ∑ r ∈ Finset.range m, f (a + 1 + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    congr 1; ring_nf

private lemma sum_range_mul_eq_sum_range_sum_range {α : Type*} [AddCommMonoid α]
    (a b : ℕ) (f : ℕ → α) :
    ∑ x ∈ Finset.range (a * b), f x =
      ∑ k ∈ Finset.range a, ∑ r ∈ Finset.range b, f (k * b + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_range_id_rat (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_rat (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℚ) + 1)) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_mul_succ_rat (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ) * ((i : ℚ) + 1)) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) + 1) / 3 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_rat (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_rev_rat (n : ℕ) :
    (∑ i ∈ Finset.range n, ((n : ℚ) - 1 - (i : ℚ))) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sum_range_id_rat]
  ring

private lemma two_mul_tri_rat (n : ℕ) :
    2 * ((n * (n + 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have hk2 : n * (n + 1) = 2 * k := by omega
  rw [hk2, Nat.mul_div_cancel_left k (by decide)]
  have hkq : (n : ℚ) * ((n : ℚ) + 1) = 2 * (k : ℚ) := by exact_mod_cast hk2
  linarith

private lemma div_block_index {k nx r : ℕ} (hr : r < nx) :
    (k * nx + r + 1 - 1) / nx = k := by
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, add_zero]

private lemma div_inner_block_index {j h nu m : ℕ} (hm : m < nu) :
    (j + 1 + (h * nu + m) - j - 1) / nu = h := by
  have hsub : j + 1 + (h * nu + m) - j - 1 = h * nu + m := by omega
  rw [hsub, Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hm), Nat.div_eq_of_lt hm, add_zero]

private lemma rat_cast_eq_real {a : ℕ} {q : ℚ} (h : (a : ℚ) = q) : (a : ℝ) = (q : ℝ) := by
  have h' := congrArg (Rat.cast : ℚ → ℝ) h
  simpa only [Rat.cast_natCast] using h'

private lemma rat_cast_nat_pow (n k : ℕ) : (((n : ℚ) ^ k : ℚ) : ℝ) = (n : ℝ) ^ k := by
  rw [← Nat.cast_pow, Rat.cast_natCast, Nat.cast_pow]

end SumUtilities

/-! ### 2. QR-MPC Factorization Complexity (`\label{lem:qrcomplexity}`) -/

section QRComplexity

/-- Exact serial flop count `\chi(R)` for updating the upper-triangular factor `R` in `QR-MPC`
(`\eqref{eq:chir_pre}`, `arXiv:2012.10423v1`, L895). -/
def chiR_sum (T nx nu : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (T * nx),
    ∑ _i ∈ Finset.Icc (j + 1) (j + nu * ((j - 1) / nx + 1)),
      6 * (nx * min ((j - 1) / nx + 2) T - j + 1)

/-- No `ℕ` subtraction underflow occurs in `chiR_sum`: for `0 < nx` and `1 ≤ j ≤ T * nx`,
column index `j` never exceeds `nx * min ((j - 1) / nx + 2) T`. -/
theorem chiR_no_underflow {T nx j : ℕ} (hnx : 0 < nx) (hj : j ∈ Finset.Icc 1 (T * nx)) :
    j ≤ nx * min ((j - 1) / nx + 2) T := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjT⟩
  have hmod : (j - 1) % nx < nx := Nat.mod_lt (j - 1) hnx
  have hjdecomp : j - 1 = (j - 1) / nx * nx + (j - 1) % nx :=
    (Nat.div_add_mod' (j - 1) nx).symm
  have hkT : (j - 1) / nx + 1 ≤ T := by
    have : (j - 1) / nx * nx < T * nx := by omega
    have hlt : (j - 1) / nx < T := Nat.lt_of_mul_lt_mul_right this
    omega
  have hmin : (j - 1) / nx + 1 ≤ min ((j - 1) / nx + 2) T := le_min (by omega) hkT
  have hjle : j ≤ nx * ((j - 1) / nx + 1) := by
    have h1 : j ≤ ((j - 1) / nx + 1) * nx := by
      have : ((j - 1) / nx + 1) * nx = (j - 1) / nx * nx + nx := by ring
      omega
    linarith [Nat.mul_comm nx ((j - 1) / nx + 1)]
  exact le_trans hjle (Nat.mul_le_mul_left nx hmin)

private lemma chiR_sum_nat_reduced (T nx nu : ℕ) :
    chiR_sum T nx nu =
      ∑ k ∈ Finset.range T, ∑ r ∈ Finset.range nx,
        6 * (nu * (k + 1)) * (nx * min (k + 2) T - (k * nx + r + 1) + 1) := by
  unfold chiR_sum
  rw [sum_Icc_one_eq_sum_range, sum_range_mul_eq_sum_range_sum_range T nx]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  rw [div_block_index (Finset.mem_range.mp hr), sum_Icc_shift_eq_sum_range, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  ring

private lemma chiR_inner_r_sum_lt {T nx k : ℕ} (hk : k < T - 1) :
    (∑ r ∈ Finset.range nx, ((nx * min (k + 2) T - (k * nx + r + 1) + 1 : ℕ) : ℚ)) =
      (nx : ℚ) * (3 * (nx : ℚ) + 1) / 2 := by
  have hmin : min (k + 2) T = k + 2 := Nat.min_eq_left (by omega)
  have hcast : ∀ r ∈ Finset.range nx,
      ((nx * min (k + 2) T - (k * nx + r + 1) + 1 : ℕ) : ℚ) = 2 * (nx : ℚ) - (r : ℚ) := by
    intro r hr
    have hr' : r < nx := Finset.mem_range.mp hr
    rw [hmin]
    have hsub : nx * (k + 2) - (k * nx + r + 1) + 1 = 2 * nx - r := by
      have : nx * (k + 2) = k * nx + 2 * nx := by ring
      omega
    rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id_rat]
  ring

private lemma chiR_inner_r_sum_last {T nx : ℕ} (hT : 1 ≤ T) :
    (∑ r ∈ Finset.range nx,
      ((nx * min ((T - 1) + 2) T - ((T - 1) * nx + r + 1) + 1 : ℕ) : ℚ)) =
      (nx : ℚ) * ((nx : ℚ) + 1) / 2 := by
  have hmin : min ((T - 1) + 2) T = T := Nat.min_eq_right (by omega)
  have hcast : ∀ r ∈ Finset.range nx,
      ((nx * min ((T - 1) + 2) T - ((T - 1) * nx + r + 1) + 1 : ℕ) : ℚ) =
        (nx : ℚ) - (r : ℚ) := by
    intro r hr
    have hr' : r < nx := Finset.mem_range.mp hr
    rw [hmin]
    have hsub : nx * T - ((T - 1) * nx + r + 1) + 1 = nx - r := by
      have hTnx : T * nx = (T - 1) * nx + nx := by
        calc T * nx = (T - 1 + 1) * nx := by congr 1; omega
          _ = (T - 1) * nx + nx := by ring
      have hmul : nx * T = T * nx := Nat.mul_comm nx T
      omega
    rw [hsub, Nat.cast_sub (Nat.le_of_lt hr')]
  rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id_rat]
  ring

/-- Exact closed-form rational polynomial for `\chi(R)` (`\eqref{eq:Rflops}`, L902),
retaining all lower-order `T^2 n_x n_u` and `O(T)` terms dropped by the integral approximation. -/
theorem chiR_sum_cast_rat (T nx nu : ℕ) :
    (chiR_sum T nx nu : ℚ) =
      (9 / 2 : ℚ) * (T : ℚ) ^ 2 * (nx : ℚ) ^ 2 * (nu : ℚ) +
      (3 / 2 : ℚ) * (T : ℚ) ^ 2 * (nx : ℚ) * (nu : ℚ) -
      (3 / 2 : ℚ) * (T : ℚ) * (nx : ℚ) ^ 2 * (nu : ℚ) +
      (3 / 2 : ℚ) * (T : ℚ) * (nx : ℚ) * (nu : ℚ) := by
  rw [chiR_sum_nat_reduced]
  cases T with
  | zero => simp
  | succ T' =>
    rw [Nat.cast_sum, Finset.sum_range_succ]
    have hpre :
        (∑ x ∈ Finset.range T',
          ((∑ r ∈ Finset.range nx,
            6 * (nu * (x + 1)) * (nx * min (x + 2) (T' + 1) - (x * nx + r + 1) + 1) : ℕ) : ℚ)) =
        ∑ x ∈ Finset.range T',
          (6 * (nu : ℚ) * ((nx : ℚ) * (3 * (nx : ℚ) + 1) / 2)) * ((x : ℚ) + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Nat.cast_sum]
      have hterm : ∀ r ∈ Finset.range nx,
          ((6 * (nu * (x + 1)) * (nx * min (x + 2) (T' + 1) - (x * nx + r + 1) + 1) : ℕ) : ℚ) =
            6 * ((nu : ℚ) * ((x : ℚ) + 1)) *
              ((nx * min (x + 2) (T' + 1) - (x * nx + r + 1) + 1 : ℕ) : ℚ) := by
        intro r _; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        chiR_inner_r_sum_lt (by have := Finset.mem_range.mp hx; omega)]
      ring
    rw [hpre, ← Finset.mul_sum, sum_range_succ_rat, Nat.cast_sum]
    have hlast : ∀ r ∈ Finset.range nx,
        ((6 * (nu * (T' + 1)) *
          (nx * min (T' + 2) (T' + 1) - (T' * nx + r + 1) + 1) : ℕ) : ℚ) =
          6 * ((nu : ℚ) * ((T' : ℚ) + 1)) *
            ((nx * min ((T' + 1 - 1) + 2) (T' + 1) -
              ((T' + 1 - 1) * nx + r + 1) + 1 : ℕ) : ℚ) := by
      intro r _; simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [Finset.sum_congr rfl hlast, ← Finset.mul_sum, chiR_inner_r_sum_last (by omega)]
    push_cast; ring

/-- Exact closed-form real polynomial for `\chi(R)` (`\eqref{eq:Rflops}`). -/
theorem chiR_sum_cast_real (T nx nu : ℕ) :
    (chiR_sum T nx nu : ℝ) =
      (9 / 2 : ℝ) * (T : ℝ) ^ 2 * (nx : ℝ) ^ 2 * (nu : ℝ) +
      (3 / 2 : ℝ) * (T : ℝ) ^ 2 * (nx : ℝ) * (nu : ℝ) -
      (3 / 2 : ℝ) * (T : ℝ) * (nx : ℝ) ^ 2 * (nu : ℝ) +
      (3 / 2 : ℝ) * (T : ℝ) * (nx : ℝ) * (nu : ℝ) := by
  rw [rat_cast_eq_real (chiR_sum_cast_rat T nx nu)]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, rat_cast_nat_pow, Rat.cast_natCast,
    Rat.cast_div, Rat.cast_ofNat]

/-- Exact serial flop count `\chi(Q)` for accumulating the orthogonal factor `Q` in `QR-MPC`
(`\eqref{eq:Qflops_init}`, `arXiv:2012.10423v1`, L907). -/
def chiQ_sum (T nx nu : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (T * nx),
    ∑ i ∈ Finset.Icc (j + 1) (j + nu * ((j - 1) / nx + 1)),
      6 * (j + nu * (1 + (j - 1) / nx) - (nx + nu) * ((i - j - 1) / nu))

/-- No `ℕ` subtraction underflow occurs in `chiQ_sum`: for `0 < nx`, `0 < nu`,
`1 ≤ j ≤ T * nx`, and `j + 1 ≤ i ≤ j + nu * ((j - 1) / nx + 1)`, the subtracted offset
`(nx + nu) * ((i - j - 1) / nu)` is strictly smaller than `j + nu * (1 + (j - 1) / nx)`. -/
theorem chiQ_no_underflow {T nx nu j i : ℕ} (hnx : 0 < nx) (hnu : 0 < nu)
    (hj : j ∈ Finset.Icc 1 (T * nx))
    (hi : i ∈ Finset.Icc (j + 1) (j + nu * ((j - 1) / nx + 1))) :
    (nx + nu) * ((i - j - 1) / nu) + nu + 1 ≤ j + nu * (1 + (j - 1) / nx) := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
  have hdivj : (j - 1) / nx * nx ≤ j - 1 := Nat.div_mul_le_self (j - 1) nx
  have hlt : i - j - 1 < nu * ((j - 1) / nx).succ := by
    change i - j - 1 < nu * ((j - 1) / nx + 1); omega
  have hh : (i - j - 1) / nu ≤ (j - 1) / nx := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
  have hmul : (nx + nu) * ((i - j - 1) / nu) ≤ (nx + nu) * ((j - 1) / nx) :=
    Nat.mul_le_mul_left (nx + nu) hh
  have hexp : (nx + nu) * ((j - 1) / nx) + nu + 1 =
      ((j - 1) / nx * nx + 1) + nu * (1 + (j - 1) / nx) := by ring
  have _ := hnx; have _ := hnu
  omega

private lemma chiQ_sum_nat_reduced (T nx nu : ℕ) :
    chiQ_sum T nx nu =
      ∑ k ∈ Finset.range T, ∑ r ∈ Finset.range nx,
        ∑ h ∈ Finset.range (k + 1), ∑ _m ∈ Finset.range nu,
          6 * ((k - h) * (nx + nu) + nu + r + 1) := by
  unfold chiQ_sum
  rw [sum_Icc_one_eq_sum_range, sum_range_mul_eq_sum_range_sum_range T nx]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  rw [div_block_index (Finset.mem_range.mp hr), sum_Icc_shift_eq_sum_range, Nat.mul_comm nu (k + 1),
    sum_range_mul_eq_sum_range_sum_range (k + 1) nu]
  refine Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hh' : h ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  rw [div_inner_block_index (Finset.mem_range.mp hm)]
  have hsub : k * nx + r + 1 + nu * (1 + k) - (nx + nu) * h =
      (k - h) * (nx + nu) + nu + r + 1 := by
    have hk : k * (nx + nu) = (k - h) * (nx + nu) + h * (nx + nu) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hh']
    have h1 : k * nx + r + 1 + nu * (1 + k) = k * (nx + nu) + nu + r + 1 := by ring
    have h2 : (nx + nu) * h = h * (nx + nu) := by ring
    omega
  rw [hsub]

/-- Exact closed-form rational polynomial for `\chi(Q)` (`\eqref{eq:Qflops}`, L914). -/
theorem chiQ_sum_cast_rat (T nx nu : ℕ) :
    (chiQ_sum T nx nu : ℚ) =
      (T : ℚ) ^ 3 * ((nx : ℚ) ^ 2 * (nu : ℚ) + (nx : ℚ) * (nu : ℚ) ^ 2) +
      (T : ℚ) ^ 2 * (3 * (nx : ℚ) * (nu : ℚ) ^ 2 +
        (3 / 2 : ℚ) * (nx : ℚ) ^ 2 * (nu : ℚ) +
        (3 / 2 : ℚ) * (nx : ℚ) * (nu : ℚ)) +
      (T : ℚ) * (2 * (nx : ℚ) * (nu : ℚ) ^ 2 +
        (1 / 2 : ℚ) * (nx : ℚ) ^ 2 * (nu : ℚ) +
        (3 / 2 : ℚ) * (nx : ℚ) * (nu : ℚ)) := by
  rw [chiQ_sum_nat_reduced]
  have hinner : ∀ k ∈ Finset.range T,
      ((∑ r ∈ Finset.range nx, ∑ h ∈ Finset.range (k + 1), ∑ _m ∈ Finset.range nu,
        6 * ((k - h) * (nx + nu) + nu + r + 1) : ℕ) : ℚ) =
      (3 * (nu : ℚ) * (nx : ℚ) * ((nx : ℚ) + (nu : ℚ))) * ((k : ℚ) * ((k : ℚ) + 1)) +
      (3 * (nu : ℚ) * (nx : ℚ) * (2 * (nu : ℚ) + (nx : ℚ) + 1)) * ((k : ℚ) + 1) := by
    intro k _
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Nat.cast_sum]
    have h1 : (∑ r ∈ Finset.range nx,
        ((∑ h ∈ Finset.range (k + 1), nu * (6 * ((k - h) * (nx + nu) + nu + r + 1)) : ℕ) : ℚ)) =
        (nu : ℚ) * ∑ r ∈ Finset.range nx, ∑ h ∈ Finset.range (k + 1),
          6 * (((k : ℚ) - (h : ℚ)) * ((nx : ℚ) + (nu : ℚ)) + (nu : ℚ) + (r : ℚ) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh' : h ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hh']
      push_cast; ring
    rw [h1]
    have hsumh : ∀ r : ℚ, (∑ h ∈ Finset.range (k + 1),
        6 * (((k : ℚ) - (h : ℚ)) * ((nx : ℚ) + (nu : ℚ)) + (nu : ℚ) + r + 1)) =
        3 * ((nx : ℚ) + (nu : ℚ)) * (k : ℚ) * ((k : ℚ) + 1) +
        6 * ((k : ℚ) + 1) * ((nu : ℚ) + r + 1) := by
      intro r
      have hsplit : ∀ h ∈ Finset.range (k + 1),
          6 * (((k : ℚ) - (h : ℚ)) * ((nx : ℚ) + (nu : ℚ)) + (nu : ℚ) + r + 1) =
            6 * ((nx : ℚ) + (nu : ℚ)) * (((k + 1 : ℕ) : ℚ) - 1 - (h : ℚ)) +
            6 * ((nu : ℚ) + r + 1) := by intro h _; push_cast; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_range_rev_rat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    simp_rw [hsumh]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsumr : (∑ r ∈ Finset.range nx, 6 * ((k : ℚ) + 1) * ((nu : ℚ) + (r : ℚ) + 1)) =
        6 * ((k : ℚ) + 1) * ((nx : ℚ) * (nu : ℚ) + (nx : ℚ) * ((nx : ℚ) + 1) / 2) := by
      have hlin : ∀ r ∈ Finset.range nx,
          6 * ((k : ℚ) + 1) * ((nu : ℚ) + (r : ℚ) + 1) =
            6 * ((k : ℚ) + 1) * (nu : ℚ) + (6 * ((k : ℚ) + 1)) * ((r : ℚ) + 1) := by
        intro r _; ring
      rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ_rat]
      ring
    rw [hsumr]; ring
  rw [Nat.cast_sum, Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_range_mul_succ_rat, sum_range_succ_rat]
  ring

/-- Exact closed-form real polynomial for `\chi(Q)` (`\eqref{eq:Qflops}`). -/
theorem chiQ_sum_cast_real (T nx nu : ℕ) :
    (chiQ_sum T nx nu : ℝ) =
      (T : ℝ) ^ 3 * ((nx : ℝ) ^ 2 * (nu : ℝ) + (nx : ℝ) * (nu : ℝ) ^ 2) +
      (T : ℝ) ^ 2 * (3 * (nx : ℝ) * (nu : ℝ) ^ 2 +
        (3 / 2 : ℝ) * (nx : ℝ) ^ 2 * (nu : ℝ) +
        (3 / 2 : ℝ) * (nx : ℝ) * (nu : ℝ)) +
      (T : ℝ) * (2 * (nx : ℝ) * (nu : ℝ) ^ 2 +
        (1 / 2 : ℝ) * (nx : ℝ) ^ 2 * (nu : ℝ) +
        (3 / 2 : ℝ) * (nx : ℝ) * (nu : ℝ)) := by
  rw [rat_cast_eq_real (chiQ_sum_cast_rat T nx nu)]
  simp only [Rat.cast_add, Rat.cast_mul, rat_cast_nat_pow, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]

/-- Total serial flop count `\chi_{\mathrm{QR}} = \chi(R) + \chi(Q)` of `QR-MPC`
(`\eqref{eq:chi_QR}`, `arXiv:2012.10423v1`, L881). -/
def chiQR_sum (T nx nu : ℕ) : ℕ :=
  chiR_sum T nx nu + chiQ_sum T nx nu

/-- Exact polynomial identity for `\chi_{\mathrm{QR}} = \chi(R) + \chi(Q)` in `ℚ`
(`\eqref{eq:chi_QR}`, L881), showing exact agreement of both the `T^3` and `T^2` terms. -/
theorem chiQR_exact_eq (T nx nu : ℕ) :
    (chiR_sum T nx nu : ℚ) + (chiQ_sum T nx nu : ℚ) =
      (T : ℚ) ^ 3 * ((nx : ℚ) ^ 2 * (nu : ℚ) + (nx : ℚ) * (nu : ℚ) ^ 2) +
      3 * (T : ℚ) ^ 2 * (nx : ℚ) * (nu : ℚ) * (2 * (nx : ℚ) + (nu : ℚ) + 1) +
      (T : ℚ) * (2 * (nx : ℚ) * (nu : ℚ) ^ 2 - (nx : ℚ) ^ 2 * (nu : ℚ) +
        3 * (nx : ℚ) * (nu : ℚ)) := by
  rw [chiR_sum_cast_rat, chiQ_sum_cast_rat]; ring

/-- Exact polynomial identity for `\chi_{\mathrm{QR}}` in `ℝ` (`\eqref{eq:chi_QR}`). -/
theorem chiQR_exact_eq_real (T nx nu : ℕ) :
    (chiQR_sum T nx nu : ℝ) =
      (T : ℝ) ^ 3 * ((nx : ℝ) ^ 2 * (nu : ℝ) + (nx : ℝ) * (nu : ℝ) ^ 2) +
      3 * (T : ℝ) ^ 2 * (nx : ℝ) * (nu : ℝ) * (2 * (nx : ℝ) + (nu : ℝ) + 1) +
      (T : ℝ) * (2 * (nx : ℝ) * (nu : ℝ) ^ 2 - (nx : ℝ) ^ 2 * (nu : ℝ) +
        3 * (nx : ℝ) * (nu : ℝ)) := by
  have h : ((chiQR_sum T nx nu : ℕ) : ℚ) = (chiR_sum T nx nu : ℚ) + (chiQ_sum T nx nu : ℚ) := by
    unfold chiQR_sum; push_cast; ring
  rw [rat_cast_eq_real (h.trans (chiQR_exact_eq T nx nu))]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, rat_cast_nat_pow, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat]

/-- Exact serial flop count `\chi_{\mathrm{QRS}}` of standard non-economy Givens QR on
`C(\theta)' \in \mathbb{R}^{m \times n}` with `m = T(n_x + n_u)` and `n = T n_x`
(`\eqref{eq:stdQR}`, `arXiv:2012.10423v1`, L921). -/
def chiQRS_sum (T nx nu : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (T * nx),
    ∑ _i ∈ Finset.Icc (j + 1) (T * (nx + nu)),
      6 * (T * (nx + nu) + T * nx - j + 1)

/-- No `ℕ` subtraction underflow occurs in `chiQRS_sum`. -/
theorem chiQRS_no_underflow {T nx nu j : ℕ} (hj : j ∈ Finset.Icc 1 (T * nx)) :
    j ≤ T * (nx + nu) + T * nx := by
  have hjT : j ≤ T * nx := (Finset.mem_Icc.mp hj).2
  omega

/-- Exact closed-form rational polynomial for `\chi_{\mathrm{QRS}}` (`\eqref{eq:stdQR}`, L921). -/
theorem chiQRS_sum_cast_rat (T nx nu : ℕ) :
    (chiQRS_sum T nx nu : ℚ) =
      (T : ℚ) ^ 3 * (5 * (nx : ℚ) ^ 3 +
        12 * (nx : ℚ) ^ 2 * (nu : ℚ) + 6 * (nx : ℚ) * (nu : ℚ) ^ 2) -
      3 * (T : ℚ) ^ 2 * (nx : ℚ) ^ 2 - 2 * (T : ℚ) * (nx : ℚ) := by
  unfold chiQRS_sum
  rw [sum_Icc_one_eq_sum_range]
  set M := T * (nx + nu)
  set N := T * nx
  have hNM : N ≤ M := Nat.mul_le_mul_left T (Nat.le_add_right nx nu)
  have hterm : ∀ r ∈ Finset.range N,
      ((∑ _i ∈ Finset.Icc (r + 1 + 1) M, 6 * (M + N - (r + 1) + 1) : ℕ) : ℚ) =
        6 * ((M : ℚ) - 1 - (r : ℚ)) * ((M : ℚ) + (N : ℚ) - (r : ℚ)) := by
    intro r hr
    have hr' : r < N := Finset.mem_range.mp hr
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hcard : M + 1 - (r + 1 + 1) = M - 1 - r := by omega
    have hval : M + N - (r + 1) + 1 = M + N - r := by omega
    rw [hcard, hval, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Nat.cast_sum, Finset.sum_congr rfl hterm]
  have hexpand : ∀ r ∈ Finset.range N,
      6 * ((M : ℚ) - 1 - (r : ℚ)) * ((M : ℚ) + (N : ℚ) - (r : ℚ)) =
        6 * ((M : ℚ) - 1) * ((M : ℚ) + (N : ℚ)) -
        (6 * (2 * (M : ℚ) + (N : ℚ) - 1)) * (r : ℚ) + 6 * (r : ℚ) ^ 2 := by
    intro r _; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_id_rat, sum_range_sq_rat]
  have hM : (M : ℚ) = (T : ℚ) * ((nx : ℚ) + (nu : ℚ)) := by dsimp [M]; push_cast; ring
  have hN : (N : ℚ) = (T : ℚ) * (nx : ℚ) := by dsimp [N]; push_cast; ring
  rw [hM, hN]; ring

/-- Exact closed-form real polynomial for `\chi_{\mathrm{QRS}}` (`\eqref{eq:stdQR}`). -/
theorem chiQRS_sum_cast_real (T nx nu : ℕ) :
    (chiQRS_sum T nx nu : ℝ) =
      (T : ℝ) ^ 3 * (5 * (nx : ℝ) ^ 3 +
        12 * (nx : ℝ) ^ 2 * (nu : ℝ) + 6 * (nx : ℝ) * (nu : ℝ) ^ 2) -
      3 * (T : ℝ) ^ 2 * (nx : ℝ) ^ 2 - 2 * (T : ℝ) * (nx : ℝ) := by
  rw [rat_cast_eq_real (chiQRS_sum_cast_rat T nx nu)]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, rat_cast_nat_pow, Rat.cast_natCast,
    Rat.cast_ofNat]

/-- Printed formula for `\chi_{\mathrm{QRS}}` in `\eqref{eq:chi_QRS}` (`arXiv:2012.10423v1`,
L926), which writes `- 6 T^2 (n_x^2 + n_u n_x)` instead of `- 3 T^2 n_x^2 - 2 T n_x`. -/
def chiQRS_printed_poly (T nx nu : ℚ) : ℚ :=
  T ^ 3 * (5 * nx ^ 3 + 6 * nx * nu ^ 2 + 12 * nx ^ 2 * nu) - 6 * T ^ 2 * (nx ^ 2 + nu * nx)

/-- Counterexample witnessing the algebra discrepancy in `\eqref{eq:chi_QRS}` (L926):
at `T = 1, n_x = 1, n_u = 1`, `chiQRS_sum 1 1 1 = 18` whereas `chiQRS_printed_poly 1 1 1 = 11`. -/
theorem chiQRS_printed_erratum_witness :
    chiQRS_sum 1 1 1 = 18 ∧
    chiQRS_printed_poly 1 1 1 = 11 ∧
    (chiQRS_sum 1 1 1 : ℚ) ≠ chiQRS_printed_poly 1 1 1 := by
  have h1 : (chiQRS_sum 1 1 1 : ℚ) = 18 := by rw [chiQRS_sum_cast_rat]; norm_num
  have h2 : chiQRS_printed_poly 1 1 1 = 11 := by unfold chiQRS_printed_poly; norm_num
  refine ⟨by exact_mod_cast h1, h2, ?_⟩
  rw [h1, h2]; norm_num

/-- Exact flop savings `\chi_{\mathrm{QRS}} - \chi_{\mathrm{QR}}` in `ℚ`
(`\eqref{eq:chi_QRS-chi_QR}`, `arXiv:2012.10423v1`, L886). -/
theorem chiQRS_sub_chiQR_eq (T nx nu : ℕ) :
    (chiQRS_sum T nx nu : ℚ) - (chiQR_sum T nx nu : ℚ) =
      (T : ℚ) ^ 3 * (5 * (nx : ℚ) ^ 3 +
        11 * (nx : ℚ) ^ 2 * (nu : ℚ) + 5 * (nx : ℚ) * (nu : ℚ) ^ 2) -
      3 * (T : ℚ) ^ 2 * ((nx : ℚ) ^ 2 + 2 * (nx : ℚ) ^ 2 * (nu : ℚ) +
        (nx : ℚ) * (nu : ℚ) ^ 2 + (nx : ℚ) * (nu : ℚ)) +
      (T : ℚ) * ((nx : ℚ) ^ 2 * (nu : ℚ) - 2 * (nx : ℚ) * (nu : ℚ) ^ 2 -
        3 * (nx : ℚ) * (nu : ℚ) - 2 * (nx : ℚ)) := by
  unfold chiQR_sum; push_cast; rw [chiQRS_sum_cast_rat, chiQR_exact_eq]; ring

/-- Exact flop savings `\chi_{\mathrm{QRS}} - \chi_{\mathrm{QR}}` in `ℝ`
(`\eqref{eq:chi_QRS-chi_QR}`). -/
theorem chiQRS_sub_chiQR_eq_real (T nx nu : ℕ) :
    (chiQRS_sum T nx nu : ℝ) - (chiQR_sum T nx nu : ℝ) =
      (T : ℝ) ^ 3 * (5 * (nx : ℝ) ^ 3 +
        11 * (nx : ℝ) ^ 2 * (nu : ℝ) + 5 * (nx : ℝ) * (nu : ℝ) ^ 2) -
      3 * (T : ℝ) ^ 2 * ((nx : ℝ) ^ 2 + 2 * (nx : ℝ) ^ 2 * (nu : ℝ) +
        (nx : ℝ) * (nu : ℝ) ^ 2 + (nx : ℝ) * (nu : ℝ)) +
      (T : ℝ) * ((nx : ℝ) ^ 2 * (nu : ℝ) - 2 * (nx : ℝ) * (nu : ℝ) ^ 2 -
        3 * (nx : ℝ) * (nu : ℝ) - 2 * (nx : ℝ)) := by
  rw [chiQRS_sum_cast_real, chiQR_exact_eq_real]; ring

/-- For all `T, n_x, n_u : ℕ`, `QR-MPC` requires no more flops than standard non-economy
Givens QR: `chiQR_sum T nx nu ≤ chiQRS_sum T nx nu`. -/
theorem chiQR_le_chiQRS (T nx nu : ℕ) : chiQR_sum T nx nu ≤ chiQRS_sum T nx nu := by
  cases T with
  | zero => unfold chiQR_sum chiR_sum chiQ_sum chiQRS_sum; simp
  | succ T' =>
    cases nx with
    | zero => unfold chiQR_sum chiR_sum chiQ_sum chiQRS_sum; simp
    | succ nx' =>
      suffices h : (chiQR_sum (T' + 1) (nx' + 1) nu : ℚ) ≤
          (chiQRS_sum (T' + 1) (nx' + 1) nu : ℚ) by exact_mod_cast h
      have hdiff := chiQRS_sub_chiQR_eq (T' + 1) (nx' + 1) nu
      set t : ℚ := ((T' + 1 : ℕ) : ℚ)
      set x : ℚ := ((nx' + 1 : ℕ) : ℚ)
      set u : ℚ := (nu : ℚ)
      have ht1 : 1 ≤ t := by dsimp [t]; push_cast; linarith
      have hx1 : 1 ≤ x := by dsimp [x]; push_cast; linarith
      have hu0 : 0 ≤ u := Nat.cast_nonneg nu
      have ht0 : 0 ≤ t - 1 := by linarith
      have hx0 : 0 ≤ x - 1 := by linarith
      have htx : 0 ≤ t * x - 1 := by nlinarith
      have hquad : 0 ≤ 11 * t ^ 2 - 6 * t + 1 := by
        have : 11 * t ^ 2 - 6 * t + 1 = 11 * (t - 1) ^ 2 + 16 * (t - 1) + 6 := by ring
        rw [this]; positivity
      have hid : (chiQRS_sum (T' + 1) (nx' + 1) nu : ℚ) -
          (chiQR_sum (T' + 1) (nx' + 1) nu : ℚ) =
          t * (x * (5 * (t * x - 1) * (t * x + 2 / 5)) +
            x * u * ((t - 1) * (11 * t + 2) + (11 * t ^ 2 - 6 * t + 1) * (x - 1)) +
            u ^ 2 * (x * (t - 1) * (5 * t + 2))) := by rw [hdiff]; ring
      have hnonneg : 0 ≤ (chiQRS_sum (T' + 1) (nx' + 1) nu : ℚ) -
          (chiQR_sum (T' + 1) (nx' + 1) nu : ℚ) := by rw [hid]; positivity
      linarith

end QRComplexity

/-! ### 3. Standard vs. QR Condensing Complexity (`\label{thr:cond_complexity}`) -/

section CondensingComplexity

/-- Standard condensing flop count `\chi_1^s = T n_x (2 n_x - 1)` for forming `f`
(`arXiv:2012.10423v1`, L980). -/
def chiS1 (T nx : ℚ) : ℚ := T * nx * (2 * nx - 1)

/-- Standard condensing flop count `\chi_2^s = (T - 1) n_x n_u (2 n_x - 1)` for forming `F`
(`arXiv:2012.10423v1`, L984). -/
def chiS2 (T nx nu : ℚ) : ℚ := (T - 1) * nx * nu * (2 * nx - 1)

/-- Standard condensing flop count `\chi_3^s = \frac{T(T+1)}{2} n_x n_u (2 n_x - 1)` for
computing `A(\theta) F` (`arXiv:2012.10423v1`, L988). -/
def chiS3 (T nx nu : ℚ) : ℚ := (T * (T + 1) / 2) * nx * nu * (2 * nx - 1)

/-- Standard condensing flop count `\chi_4^s = T n_x (2 n_x - 1) + T(n_x + n_u)` for
computing `b(\theta) - A(\theta) f` (`arXiv:2012.10423v1`, L992). -/
def chiS4 (T nx nu : ℚ) : ℚ := T * nx * (2 * nx - 1) + T * (nx + nu)

/-- Total serial flop count `\chi_s = \sum_{i=1}^4 \chi_i^s` for standard condensing
(`\eqref{eq:chi_sf}`, `arXiv:2012.10423v1`, L945, L994). -/
def chiS_sum (T nx nu : ℚ) : ℚ :=
  chiS1 T nx + chiS2 T nx nu + chiS3 T nx nu + chiS4 T nx nu

/-- Exact closed-form polynomial for standard condensing complexity `\chi_s`
(`\eqref{eq:chi_sf}`, L945), confirming the leading `T^2 (n_x^2 n_u - \frac{1}{2} n_x n_u)`
term and all lower-order terms. -/
theorem chiS_sum_eq (T nx nu : ℚ) :
    chiS_sum T nx nu =
      T ^ 2 * (nx ^ 2 * nu - (1 / 2 : ℚ) * nx * nu) +
      T * (4 * nx ^ 2 + 3 * nx ^ 2 * nu - (3 / 2 : ℚ) * nx * nu - nx + nu) -
      nx * nu * (2 * nx - 1) := by
  unfold chiS_sum chiS1 chiS2 chiS3 chiS4; ring

/-- Structural nonzero count `\mathrm{nnz}(Q_1)` from the block sparsity pattern
`\eqref{eq:q_sparsity}` (`arXiv:2012.10423v1`, L871–875), where block `Q_{1,i}` has a dense
`(n_u i + n_x (i - 1)) \times n_x` top block and an upper-triangular `n_x \times n_x` block. -/
def nnzQ1 (T nx nu : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 T, ((nu * i + nx * (i - 1)) * nx + nx * (nx + 1) / 2)

/-- Twice the structural nonzero count `2 \mathrm{nnz}(Q_1)` equals
`T^2(n_u n_x + n_x^2) + T(n_u n_x + n_x)`. -/
theorem two_mul_nnzQ1_cast_rat (T nx nu : ℕ) :
    2 * (nnzQ1 T nx nu : ℚ) =
      (T : ℚ) ^ 2 * ((nu : ℚ) * (nx : ℚ) + (nx : ℚ) ^ 2) +
      (T : ℚ) * ((nu : ℚ) * (nx : ℚ) + (nx : ℚ)) := by
  unfold nnzQ1
  rw [sum_Icc_one_eq_sum_range, Nat.cast_sum, Finset.mul_sum]
  have hcast : ∀ r ∈ Finset.range T,
      2 * (((nu * (r + 1) + nx * (r + 1 - 1)) * nx + nx * (nx + 1) / 2 : ℕ) : ℚ) =
        (2 * (nu : ℚ) * (nx : ℚ)) * ((r : ℚ) + 1) + (2 * (nx : ℚ) ^ 2) * (r : ℚ) +
        (nx : ℚ) * ((nx : ℚ) + 1) := by
    intro r _
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul]
    have htri := two_mul_tri_rat nx
    push_cast
    linarith [show 2 * (((nu * (r + 1) + nx * r) * nx : ℕ) : ℚ) =
      (2 * (nu : ℚ) * (nx : ℚ)) * ((r : ℚ) + 1) + (2 * (nx : ℚ) ^ 2) * (r : ℚ) by
      push_cast; ring]
  rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_range_succ_rat, sum_range_id_rat,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Structural nonzero count `\mathrm{nnz}(Q_2)` from `\eqref{eq:q_sparsity}`
(`arXiv:2012.10423v1`, L873–875), where block `Q_{2,i}` has a lower-triangular
`n_u \times n_u` block `L_i` and a dense `(n_x + (n_x + n_u)(T - i)) \times n_u` tail block. -/
def nnzQ2 (T nx nu : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 T, ((nx + (nx + nu) * (T - i)) * nu + nu * (nu + 1) / 2)

/-- Twice the structural nonzero count `2 \mathrm{nnz}(Q_2)` equals
`T^2(n_u^2 + n_u n_x) + T(n_u n_x + n_u)`. -/
theorem two_mul_nnzQ2_cast_rat (T nx nu : ℕ) :
    2 * (nnzQ2 T nx nu : ℚ) =
      (T : ℚ) ^ 2 * ((nu : ℚ) ^ 2 + (nu : ℚ) * (nx : ℚ)) +
      (T : ℚ) * ((nu : ℚ) * (nx : ℚ) + (nu : ℚ)) := by
  unfold nnzQ2
  rw [sum_Icc_one_eq_sum_range, Nat.cast_sum, Finset.mul_sum]
  have hcast : ∀ r ∈ Finset.range T,
      2 * (((nx + (nx + nu) * (T - (r + 1))) * nu + nu * (nu + 1) / 2 : ℕ) : ℚ) =
        (2 * ((nx : ℚ) + (nu : ℚ)) * (nu : ℚ)) * ((T : ℚ) - 1 - (r : ℚ)) +
        (2 * (nx : ℚ) * (nu : ℚ) + (nu : ℚ) * ((nu : ℚ) + 1)) := by
    intro r hr
    have hr' : r + 1 ≤ T := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    rw [Nat.cast_add, mul_add, two_mul_tri_rat nu, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_sub hr']
    push_cast; ring
  rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_range_rev_rat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- True serial flop count for forming `A(\theta) Q_2` with dense diagonal blocks
`R_{u_k} \in \mathbb{R}^{n_u \times n_u}`, `R_{x_k} \in \mathbb{R}^{n_x \times n_x}` and
block-triangular `Q_2 \in \mathbb{R}^{\ell \times T n_u}`: summing over the `T` column blocks of
`n_u` columns each gives `\frac{T(T+1)}{2} n_u (n_x(2 n_x - 1) + n_u(2 n_u - 1))`. -/
def trueDenseAQ2Flops (T nx nu : ℚ) : ℚ :=
  (T * (T + 1) / 2) * nu * (nx * (2 * nx - 1) + nu * (2 * nu - 1))

/-- Expansion of `trueDenseAQ2Flops` showing leading `O(T^2 n_u (n_x^2 + n_u^2))` scaling. -/
theorem trueDenseAQ2Flops_eq (T nx nu : ℚ) :
    trueDenseAQ2Flops T nx nu =
      T ^ 2 * (nu * (nx ^ 2 + nu ^ 2) - (1 / 2 : ℚ) * nu * (nx + nu)) +
      T * (nu * (nx ^ 2 + nu ^ 2) - (1 / 2 : ℚ) * nu * (nx + nu)) := by
  unfold trueDenseAQ2Flops; ring

/-- QR condensing forward-substitution flop count `\chi_1^q = n_x^2(3T - 2) + T n_x`
(`arXiv:2012.10423v1`, L998). -/
def chiQ1 (T nx : ℚ) : ℚ := nx ^ 2 * (3 * T - 2) + T * nx

/-- QR condensing sparse product `\bar{z} = Q_1 \bar{s}` flop count
`\chi_2^q = n_x^2(T^2 + 2T - 1) + n_x(n_u(T^2 - 1) - 2T)` (`arXiv:2012.10423v1`, L1003). -/
def chiQ2 (T nx nu : ℚ) : ℚ := nx ^ 2 * (T ^ 2 + 2 * T - 1) + nx * (nu * (T ^ 2 - 1) - 2 * T)

/-- QR condensing residual `b(\theta) - A(\theta) \bar{z}` flop count
`\chi_3^q = 2(n_u^2 + n_x^2)T + T(n_x + n_u)` (`arXiv:2012.10423v1`, L1007). -/
def chiQ3 (T nx nu : ℚ) : ℚ := 2 * (nu ^ 2 + nx ^ 2) * T + T * (nx + nu)

/-- Printed QR condensing product `A(\theta) Q_2` flop formula `\chi_4^q`
(`arXiv:2012.10423v1`, L1011), which omits the `n_u` column-count factor. -/
def chiQ4 (T nx nu : ℚ) : ℚ :=
  T ^ 2 * (nx ^ 2 + nu ^ 2 - 2 * (nx + nu)) + T * (2 * (nu ^ 2 + nx ^ 2) - nu - nx)

/-- Literal sum `\chi_{\mathrm{QR}} + \sum_{i=1}^4 \chi_i^q` of the exact `QR-MPC` factorization
flops and the four printed post-factorization sub-costs (`arXiv:2012.10423v1`, L998–1013). -/
def chiQ_literal (T nx nu : ℕ) : ℚ :=
  (chiQR_sum T nx nu : ℚ) + chiQ1 T nx + chiQ2 T nx nu + chiQ3 T nx nu + chiQ4 T nx nu

/-- Exact closed-form expansion of `chiQ_literal`, whose `T^2` coefficient has `+ 4 n_u n_x`. -/
theorem chiQ_literal_eq (T nx nu : ℕ) :
    chiQ_literal T nx nu =
      (T : ℚ) ^ 3 * ((nx : ℚ) ^ 2 * (nu : ℚ) + (nx : ℚ) * (nu : ℚ) ^ 2) +
      (T : ℚ) ^ 2 * ((nx : ℚ) ^ 2 * (6 * (nu : ℚ) + 2) +
        (nu : ℚ) ^ 2 * (3 * (nx : ℚ) + 1) +
        4 * (nu : ℚ) * (nx : ℚ) - 2 * ((nx : ℚ) + (nu : ℚ))) +
      (T : ℚ) * (9 * (nx : ℚ) ^ 2 + 4 * (nu : ℚ) ^ 2 -
        (nx : ℚ) ^ 2 * (nu : ℚ) + 2 * (nx : ℚ) * (nu : ℚ) ^ 2 +
        3 * (nx : ℚ) * (nu : ℚ) - (nx : ℚ)) -
      (3 * (nx : ℚ) ^ 2 + (nx : ℚ) * (nu : ℚ)) := by
  unfold chiQ_literal chiQR_sum chiQ1 chiQ2 chiQ3 chiQ4
  push_cast; rw [chiQR_exact_eq]; ring

/-- The `T^2` coefficient of `chiQ_literal` (`+ 4 n_u n_x`). -/
def chiQ_t2_coeff_literal (nx nu : ℚ) : ℚ :=
  nx ^ 2 * (6 * nu + 2) + nu ^ 2 * (3 * nx + 1) + 4 * nu * nx - 2 * (nx + nu)

/-- The `T^2` coefficient printed in `\eqref{eq:chi_qf}` (`arXiv:2012.10423v1`, L950),
which writes `+ 2 n_u n_x` instead of `+ 4 n_u n_x`. -/
def chiQ_t2_coeff_printed (nx nu : ℚ) : ℚ :=
  nx ^ 2 * (6 * nu + 2) + nu ^ 2 * (3 * nx + 1) + 2 * nu * nx - 2 * (nx + nu)

/-- Erratum witness for `\eqref{eq:chi_qf}` (L950): the literal sum `chiQ_literal` has `T^2`
coefficient `chiQ_t2_coeff_literal`, exceeding `chiQ_t2_coeff_printed` by `2 n_u n_x`
(at `n_x = 1, n_u = 1`, `12 ≠ 10`). -/
theorem chiQ_printed_erratum_witness :
    (∀ nx nu : ℚ, chiQ_t2_coeff_literal nx nu - chiQ_t2_coeff_printed nx nu = 2 * nu * nx) ∧
    chiQ_t2_coeff_literal 1 1 = 12 ∧
    chiQ_t2_coeff_printed 1 1 = 10 ∧
    chiQ_t2_coeff_literal 1 1 ≠ chiQ_t2_coeff_printed 1 1 := by
  refine ⟨fun nx nu ↦ by unfold chiQ_t2_coeff_literal chiQ_t2_coeff_printed; ring, ?_, ?_, ?_⟩
  · unfold chiQ_t2_coeff_literal; norm_num
  · unfold chiQ_t2_coeff_printed; norm_num
  · unfold chiQ_t2_coeff_literal chiQ_t2_coeff_printed; norm_num

/-- Erratum witness for `\chi_4^q` (L1011): omitting the `n_u` factor causes `chiQ4 2 1 1 = -4 < 0`
at `T = 2, n_x = 1, n_u = 1`. -/
theorem chiQ4_negative_witness :
    chiQ4 2 1 1 = -4 ∧ chiQ4 2 1 1 < 0 := by
  have h : chiQ4 2 1 1 = -4 := by unfold chiQ4; norm_num
  exact ⟨h, by linarith⟩

end CondensingComplexity

end Papers.arxiv_2012_10423
