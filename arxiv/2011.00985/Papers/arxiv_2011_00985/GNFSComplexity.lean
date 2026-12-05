module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Dasso, Ana Funes, Daniel Riesco,
   Germán Montejano, "Computing Power, Key Length and Cryptanalysis. An Unending Battle?",
   arXiv:2011.00985, https://arxiv.org/abs/2011.00985. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Foundations.Data.Nat.Subexponential
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GNFS `L`-Notation Complexity Function and Asymptotic Classification

Formalizes Section 3.2, Equation (4) of
Aristides Dasso, Ana Funes, Daniel Riesco, and Germán Montejano,
"Computing Power, Key Length and Cryptanalysis. An Unending Battle?" (`arXiv:2011.00985`).

## Main definitions

* `Papers.arxiv_2011_00985.lNotation`:
  subexponential `L`-notation `L[n, u, c] = exp (c * (ln n)^u * (ln ln n)^(1 - u))`.
* `Papers.arxiv_2011_00985.gnfsExponent`, `gnfsConstant`, `gnfsEffort`:
  the General Number Field Sieve (GNFS) parameters `u = 1/3`, `c = (64/9)^(1/3)`, and `L[n]`.
* `Papers.arxiv_2011_00985.lNotationBitLength`, `gnfsEffortBitLength`, `gnfsEffortNat`:
  bit-length parameterizations `b ↦ L[2^b, u, c]` and `b ↦ ⌈L[2^b]⌉`.

## Main results

* `gnfsConstant_bounds`: `(64/9)^(1/3) ∈ (1.922999, 1.923)` (Section 3.2).
* `lNotation_zero`, `lNotation_one`: boundary laws `L[n, 0, c] = (ln n)^c` (polynomial in bit
  length) and `L[n, 1, c] = n^c` (exponential in bit length).
* `lNotation_strictMono_n`, `lNotationBitLength_strictMono`, `lNotation_strictMono_u`:
  strict monotonicity in modulus, bit length, and exponent `u`.
* `isLittleO_rpow_lNotationBitLength`, `isLittleO_lNotationBitLength_two_rpow`:
  for `0 < u < 1` and `c > 0`, `L[2^b, u, c]` is super-polynomial and sub-exponential in bit
  length `b` (Section 3.2).
* `not_polynomiallyBounded_gnfsEffortNat`, `subexponentiallyBounded_gnfsEffortNat`:
  GNFS effort is neither `Cslib.PolynomiallyBounded` nor exponential, and satisfies
  `Cslib.SubexponentiallyBounded`.
* `isLittleO_lNotation_of_lt_u`, `gnfs_isLittleO_mpqs`:
  asymptotic superiority of GNFS (`u = 1/3`) over MPQS (`u = 1/2`) (Section 3.2).
-/

public section

namespace Papers.arxiv_2011_00985

open Filter Asymptotics
open scoped Topology

/-! ### Core Definitions (Section 3.2, Equation (4)) -/

/-- The heuristic factoring complexity `L`-notation function
`L[n, u, c] = exp (c * (ln n)^u * (ln ln n)^(1 - u))` (Section 3.2, Eq. (4)). -/
@[expose] noncomputable def lNotation (n u c : ℝ) : ℝ :=
  Real.exp (c * (Real.log n) ^ u * (Real.log (Real.log n)) ^ (1 - u))

/-- The GNFS exponent `u = 1 / 3` (Section 3.2). -/
@[expose] noncomputable def gnfsExponent : ℝ := (1 : ℝ) / 3

/-- The GNFS leading constant `c = (64 / 9)^(1 / 3) ≈ 1.923` (Section 3.2). -/
@[expose] noncomputable def gnfsConstant : ℝ := ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3)

/-- The heuristic GNFS factoring effort `L[n] = L[n, 1/3, (64/9)^(1/3)]`
(Section 3.2, Eq. (4)). -/
@[expose] noncomputable def gnfsEffort (n : ℝ) : ℝ :=
  lNotation n gnfsExponent gnfsConstant

/-- The `L`-notation evaluated at a `b`-bit modulus scale `n = 2^b`. -/
@[expose] noncomputable def lNotationBitLength (b u c : ℝ) : ℝ :=
  lNotation ((2 : ℝ) ^ b) u c

/-- The GNFS effort evaluated at bit length `b`, i.e. `L[2^b]`. -/
@[expose] noncomputable def gnfsEffortBitLength (b : ℝ) : ℝ :=
  gnfsEffort ((2 : ℝ) ^ b)

/-- The integer-valued GNFS effort ceiling `b ↦ ⌈L[2^b]⌉` for comparing against `Cslib`
complexity growth classes (`Cslib.PolynomiallyBounded`, `Cslib.SubexponentiallyBounded`). -/
@[expose] noncomputable def gnfsEffortNat (b : ℕ) : ℕ :=
  Nat.ceil (gnfsEffortBitLength (b : ℝ))

/-! ### Basic Properties, Bounds, and Boundary Regimes -/

/-- `L[n, u, c]` is strictly positive for all real arguments. -/
theorem lNotation_pos (n u c : ℝ) : 0 < lNotation n u c :=
  Real.exp_pos _

/-- `L[2^b, u, c]` is strictly positive for all real arguments. -/
theorem lNotationBitLength_pos (b u c : ℝ) : 0 < lNotationBitLength b u c :=
  lNotation_pos _ _ _

/-- The GNFS effort `L[n]` is strictly positive. -/
theorem gnfsEffort_pos (n : ℝ) : 0 < gnfsEffort n :=
  lNotation_pos n gnfsExponent gnfsConstant

/-- The bit-length GNFS effort `L[2^b]` is strictly positive. -/
theorem gnfsEffortBitLength_pos (b : ℝ) : 0 < gnfsEffortBitLength b :=
  gnfsEffort_pos _

/-- The GNFS constant `c = (64 / 9)^(1 / 3)` is strictly positive. -/
theorem gnfsConstant_pos : 0 < gnfsConstant := by
  unfold gnfsConstant
  positivity

/-- Sharp rational enclosure `1.922999 < (64 / 9)^(1 / 3) < 1.923`, justifying the approximation
`c ≈ 1.923` (Section 3.2). -/
theorem gnfsConstant_bounds :
    (1922999 : ℝ) / 1000000 < gnfsConstant ∧ gnfsConstant < 1923 / 1000 := by
  unfold gnfsConstant
  constructor
  · have h1 : ((1922999 : ℝ) / 1000000) ^ (3 : ℝ) < (64 : ℝ) / 9 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (show (0 : ℝ) < 1 / 3 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h2
  · have h1 : (64 : ℝ) / 9 < ((1923 : ℝ) / 1000) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h2 := Real.rpow_lt_rpow (by positivity) h1 (show (0 : ℝ) < 1 / 3 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h2

/-- At the boundary `u = 0`, `L[n, 0, c] = (ln n)^c` (polynomial in the bit length `log₂ n`). -/
theorem lNotation_zero {n : ℝ} (hn : Real.exp 1 < n) (c : ℝ) :
    lNotation n 0 c = (Real.log n) ^ c := by
  have hlog : 1 < Real.log n := by
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    simpa only [Real.log_exp] using Real.log_lt_log hpos hn
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one hlog
  unfold lNotation
  rw [Real.rpow_zero, mul_one, sub_zero, Real.rpow_one, Real.rpow_def_of_pos hlog_pos, mul_comm]

/-- At the boundary `u = 1`, `L[n, 1, c] = n^c` (exponential in the bit length `log₂ n`). -/
theorem lNotation_one {n : ℝ} (hn : Real.exp 1 < n) (c : ℝ) :
    lNotation n 1 c = n ^ c := by
  have hn_pos : 0 < n := lt_trans (Real.exp_pos 1) hn
  unfold lNotation
  rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, Real.rpow_def_of_pos hn_pos, mul_comm]

/-- For `n > e`, `L[n, u, c]` is strictly increasing in `n` whenever `0 ≤ u ≤ 1` and `c > 0`. -/
theorem lNotation_strictMono_n {u c n₁ n₂ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hc : 0 < c)
    (hn₁ : Real.exp 1 < n₁) (h12 : n₁ < n₂) :
    lNotation n₁ u c < lNotation n₂ u c := by
  have hn₁_pos : 0 < n₁ := lt_trans (Real.exp_pos 1) hn₁
  have hlog1 : 1 < Real.log n₁ := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn₁
  have hlog12 : Real.log n₁ < Real.log n₂ := Real.log_lt_log hn₁_pos h12
  have hlog1_pos : 0 < Real.log n₁ := lt_trans zero_lt_one hlog1
  have hlog2_pos : 0 < Real.log n₂ := lt_trans hlog1_pos hlog12
  have hll1_pos : 0 < Real.log (Real.log n₁) := Real.log_pos hlog1
  have hll12 : Real.log (Real.log n₁) < Real.log (Real.log n₂) := Real.log_lt_log hlog1_pos hlog12
  unfold lNotation
  apply Real.exp_lt_exp.mpr
  rw [mul_assoc, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hc
  rcases eq_or_lt_of_le hu0 with rfl | hu0_pos
  · simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
    exact hll12
  · have hpow1 : (Real.log n₁) ^ u < (Real.log n₂) ^ u :=
      Real.rpow_lt_rpow hlog1_pos.le hlog12 hu0_pos
    have hpow2 : (Real.log (Real.log n₁)) ^ (1 - u) ≤ (Real.log (Real.log n₂)) ^ (1 - u) :=
      Real.rpow_le_rpow hll1_pos.le hll12.le (sub_nonneg.mpr hu1)
    calc (Real.log n₁) ^ u * (Real.log (Real.log n₁)) ^ (1 - u)
        < (Real.log n₂) ^ u * (Real.log (Real.log n₁)) ^ (1 - u) :=
          mul_lt_mul_of_pos_right hpow1 (Real.rpow_pos_of_pos hll1_pos _)
      _ ≤ (Real.log n₂) ^ u * (Real.log (Real.log n₂)) ^ (1 - u) :=
          mul_le_mul_of_nonneg_left hpow2 (Real.rpow_pos_of_pos hlog2_pos _).le

/-- For bit lengths `2 ≤ b₁ < b₂`, `L[2^b, u, c]` is strictly increasing whenever `0 ≤ u ≤ 1`
and `c > 0`. -/
theorem lNotationBitLength_strictMono {u c b₁ b₂ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hc : 0 < c)
    (hb₁ : 2 ≤ b₁) (h12 : b₁ < b₂) :
    lNotationBitLength b₁ u c < lNotationBitLength b₂ u c := by
  have he1 : Real.exp 1 < (2 : ℝ) ^ b₁ := by
    calc Real.exp 1 < 3 := Real.exp_one_lt_three
      _ < (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ b₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb₁
  have hpow : (2 : ℝ) ^ b₁ < (2 : ℝ) ^ b₂ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h12
  exact lNotation_strictMono_n hu0 hu1 hc he1 hpow

/-- For `n > e` and `c > 0`, `L[n, u, c]` is strictly increasing in the exponent `u`. -/
theorem lNotation_strictMono_u {n c u₁ u₂ : ℝ} (hn : Real.exp 1 < n) (hc : 0 < c)
    (hu : u₁ < u₂) : lNotation n u₁ c < lNotation n u₂ c := by
  have hlog : 1 < Real.log n := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one hlog
  have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog
  have hll_lt : Real.log (Real.log n) < Real.log n := by
    have := Real.log_le_sub_one_of_pos hlog_pos
    linarith
  have hratio : 1 < Real.log n / Real.log (Real.log n) := (one_lt_div hll_pos).mpr hll_lt
  have rewrite_exp (u : ℝ) :
      (Real.log n) ^ u * (Real.log (Real.log n)) ^ (1 - u) =
        Real.log (Real.log n) * (Real.log n / Real.log (Real.log n)) ^ u := by
    rw [Real.div_rpow hlog_pos.le hll_pos.le, Real.rpow_sub hll_pos, Real.rpow_one]
    ring
  unfold lNotation
  apply Real.exp_lt_exp.mpr
  rw [mul_assoc, mul_assoc, rewrite_exp u₁, rewrite_exp u₂]
  apply mul_lt_mul_of_pos_left _ hc
  apply mul_lt_mul_of_pos_left _ hll_pos
  exact Real.rpow_lt_rpow_of_exponent_lt hratio hu

/-- For `n > e`, `L[n, u, c]` is strictly increasing in the constant `c`. -/
theorem lNotation_strictMono_c {n u c₁ c₂ : ℝ} (hn : Real.exp 1 < n) (hc : c₁ < c₂) :
    lNotation n u c₁ < lNotation n u c₂ := by
  have hlog : 1 < Real.log n := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one hlog
  have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog
  unfold lNotation
  apply Real.exp_lt_exp.mpr
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_right hc
    (mul_pos (Real.rpow_pos_of_pos hlog_pos _) (Real.rpow_pos_of_pos hll_pos _))

/-- Explicit exponential formula for the GNFS effort `L[n]`:
`gnfsEffort n = exp (gnfsConstant * (ln n)^(1/3) * (ln ln n)^(2/3))`. -/
theorem gnfsEffort_eq_exp (n : ℝ) :
    gnfsEffort n =
      Real.exp (gnfsConstant * (Real.log n) ^ ((1 : ℝ) / 3) *
        (Real.log (Real.log n)) ^ ((2 : ℝ) / 3)) := by
  unfold gnfsEffort lNotation gnfsExponent
  norm_num

/-- Logarithm of the GNFS effort:
`ln (gnfsEffort n) = gnfsConstant * (ln n)^(1/3) * (ln ln n)^(2/3)`. -/
theorem log_gnfsEffort (n : ℝ) :
    Real.log (gnfsEffort n) =
      gnfsConstant * (Real.log n) ^ ((1 : ℝ) / 3) * (Real.log (Real.log n)) ^ ((2 : ℝ) / 3) := by
  rw [gnfsEffort_eq_exp, Real.log_exp]

/-- The GNFS effort `L[n]` is strictly increasing on `(e, ∞)`. -/
theorem gnfsEffort_strictMono {n₁ n₂ : ℝ} (hn₁ : Real.exp 1 < n₁) (h12 : n₁ < n₂) :
    gnfsEffort n₁ < gnfsEffort n₂ :=
  lNotation_strictMono_n (by unfold gnfsExponent; norm_num)
    (by unfold gnfsExponent; norm_num) gnfsConstant_pos hn₁ h12

/-- The GNFS effort `L[n]` is monotone on `(e, ∞)`. -/
theorem gnfsEffort_mono {n₁ n₂ : ℝ} (hn₁ : Real.exp 1 < n₁) (h12 : n₁ ≤ n₂) :
    gnfsEffort n₁ ≤ gnfsEffort n₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (gnfsEffort_strictMono hn₁ hlt).le

/-! ### Asymptotic Classification: Super-Polynomial and Sub-Exponential (Section 3.2) -/

private theorem tendsto_mul_log_two :
    Tendsto (fun b : ℝ ↦ b * Real.log 2) atTop atTop :=
  Tendsto.atTop_mul_const (Real.log_pos (by norm_num)) tendsto_id

private theorem isLittleO_lNotation_exponent_bitLength {u c : ℝ} (hu1 : u < 1) :
    (fun b : ℝ ↦ c * (Real.log ((2 : ℝ) ^ b)) ^ u *
      (Real.log (Real.log ((2 : ℝ) ^ b))) ^ (1 - u)) =o[atTop] (fun b : ℝ ↦ b) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mu : 0 < (1 - u) / 2 := by linarith
  have hlog_o : (fun x : ℝ ↦ (Real.log x) ^ (1 - u)) =o[atTop] (fun x : ℝ ↦ x ^ ((1 - u) / 2)) :=
    isLittleO_log_rpow_rpow_atTop (1 - u) h1mu
  have hprod_o : (fun x : ℝ ↦ x ^ u * (Real.log x) ^ (1 - u)) =o[atTop]
      (fun x : ℝ ↦ x ^ u * x ^ ((1 - u) / 2)) :=
    (isBigO_refl (fun x : ℝ ↦ x ^ u) atTop).mul_isLittleO hlog_o
  have hpow_o : (fun x : ℝ ↦ x ^ u * x ^ ((1 - u) / 2)) =o[atTop] (fun x : ℝ ↦ x) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have htend : Tendsto (fun x : ℝ ↦ x ^ (-((1 - u) / 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop h1mu
      refine htend.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx,
        show x ^ (u + (1 - u) / 2) / x = x ^ (u + (1 - u) / 2) * x ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one, div_eq_mul_inv],
        ← Real.rpow_add hx]
      congr 1
      ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 hx.ne'
  have hx_o : (fun x : ℝ ↦ c * x ^ u * (Real.log x) ^ (1 - u)) =o[atTop] (fun x : ℝ ↦ x) := by
    have h := (hprod_o.trans hpow_o).const_mul_left c
    simpa only [mul_assoc] using h
  have hcomp := hx_o.comp_tendsto tendsto_mul_log_two
  have hconst : (fun b : ℝ ↦ b * Real.log 2) =O[atTop] (fun b : ℝ ↦ b) :=
    IsBigO.of_bound (Real.log 2) (Eventually.of_forall fun b ↦ by
      rw [norm_mul, Real.norm_of_nonneg hlog2.le, mul_comm])
  refine (hcomp.trans_isBigO hconst).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b _
  simp only [Function.comp_apply, Real.log_rpow (show (0 : ℝ) < 2 by norm_num), mul_assoc]

/-- **Super-polynomial growth in bit length (Section 3.2)**:
for any `0 < u < 1`, `c > 0`, and any real degree `k`, `b^k = o(L[2^b, u, c])` as `b → ∞`. -/
theorem isLittleO_rpow_lNotationBitLength {u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c)
    (k : ℝ) :
    (fun b : ℝ ↦ b ^ k) =o[atTop] (fun b : ℝ ↦ lNotationBitLength b u c) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := c * (Real.log 2) ^ u
  have hA : 0 < A := mul_pos hc (Real.rpow_pos_of_pos hlog2 u)
  have hcore : (fun x : ℝ ↦ x ^ (k / u)) =o[atTop] (fun x : ℝ ↦ Real.exp (A * x)) :=
    isLittleO_rpow_exp_pos_mul_atTop (k / u) hA
  have hcomp := hcore.comp_tendsto (tendsto_rpow_atTop hu0)
  have hstep1 : (fun b : ℝ ↦ b ^ k) =o[atTop] (fun b : ℝ ↦ Real.exp (A * b ^ u)) := by
    refine hcomp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hb.le, mul_div_cancel₀ k hu0.ne']
  have hle : (fun b : ℝ ↦ Real.exp (A * b ^ u)) =O[atTop]
      (fun b : ℝ ↦ lNotationBitLength b u c) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop ((Real.exp 1) / Real.log 2)] with b hb
    have hb_pos : 0 < b := lt_of_lt_of_le (div_pos (Real.exp_pos 1) hlog2) hb
    have hblog : Real.exp 1 ≤ b * Real.log 2 := (div_le_iff₀ hlog2).mp hb
    have hll_ge : 1 ≤ Real.log (b * Real.log 2) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hblog
    have hll_pow : 1 ≤ (Real.log (b * Real.log 2)) ^ (1 - u) :=
      Real.one_le_rpow hll_ge (by linarith)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (lNotationBitLength_pos _ _ _).le, one_mul]
    unfold lNotationBitLength lNotation
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow (show (0 : ℝ) < 2 by norm_num), Real.mul_rpow hb_pos.le hlog2.le]
    have hbase : 0 ≤ A * b ^ u := by positivity
    calc A * b ^ u = A * b ^ u * 1 := (mul_one _).symm
      _ ≤ A * b ^ u * (Real.log (b * Real.log 2)) ^ (1 - u) :=
        mul_le_mul_of_nonneg_left hll_pow hbase
      _ = c * (b ^ u * (Real.log 2) ^ u) * (Real.log (b * Real.log 2)) ^ (1 - u) := by
        simp only [A]; ring
  exact hstep1.trans_isBigO hle

/-- **Sub-exponential growth in bit length (Section 3.2)**:
for any `0 < u < 1`, `c > 0`, and `ε > 0`, `L[2^b, u, c] = o(2^(ε * b))` as `b → ∞`. -/
theorem isLittleO_lNotationBitLength_two_rpow {u c ε : ℝ} (hu1 : u < 1) (hε : 0 < ε) :
    (fun b : ℝ ↦ lNotationBitLength b u c) =o[atTop] (fun b : ℝ ↦ (2 : ℝ) ^ (ε * b)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := ε * Real.log 2
  have hα : 0 < α := mul_pos hε hlog2
  have hexp_o := isLittleO_lNotation_exponent_bitLength (c := c) hu1
  have hbound := hexp_o.bound (show (0 : ℝ) < α / 2 by linarith)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have htend : Tendsto (fun b : ℝ ↦ Real.exp (-(α / 2) * b)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    refine squeeze_zero' (Eventually.of_forall fun b ↦ ?_) ?_ htend
    · exact div_nonneg (lNotation_pos _ _ _).le (Real.rpow_pos_of_pos (by norm_num) _).le
    · filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with b hb hb_pos
      have hnorm : c * (Real.log ((2 : ℝ) ^ b)) ^ u *
          (Real.log (Real.log ((2 : ℝ) ^ b))) ^ (1 - u) ≤ (α / 2) * b := by
        have := le_trans (le_abs_self _) hb
        simpa only [Real.norm_eq_abs, abs_of_pos hb_pos] using this
      have h2exp : (2 : ℝ) ^ (ε * b) = Real.exp (α * b) := by
        rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
        congr 1
        simp only [α]
        ring
      unfold lNotationBitLength lNotation
      rw [h2exp, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      linarith
  · filter_upwards with b
    exact fun h ↦ absurd h (Real.rpow_pos_of_pos (by norm_num) _).ne'

/-- Specialization to GNFS: `L[2^b]` grows strictly faster than every polynomial `b^k`. -/
theorem gnfsEffortBitLength_superpolynomial (k : ℝ) :
    (fun b : ℝ ↦ b ^ k) =o[atTop] gnfsEffortBitLength :=
  isLittleO_rpow_lNotationBitLength (by unfold gnfsExponent; norm_num)
    (by unfold gnfsExponent; norm_num) gnfsConstant_pos k

/-- Specialization to GNFS: `L[2^b]` grows strictly slower than every exponential `2^(ε * b)`. -/
theorem gnfsEffortBitLength_subexponential {ε : ℝ} (hε : 0 < ε) :
    gnfsEffortBitLength =o[atTop] (fun b : ℝ ↦ (2 : ℝ) ^ (ε * b)) :=
  isLittleO_lNotationBitLength_two_rpow (by unfold gnfsExponent; norm_num) hε

/-- GNFS effort `b ↦ ⌈L[2^b]⌉` is **not** polynomially bounded (`Cslib.PolynomiallyBounded`),
formalizing "It is not a polynomial time ... it's considered super-polynomial"
(Section 3.2). -/
theorem not_polynomiallyBounded_gnfsEffortNat : ¬ Cslib.PolynomiallyBounded gnfsEffortNat := by
  rw [Cslib.polynomiallyBounded_iff_isBigO]
  rintro ⟨d, hO⟩
  have hsuper : (fun b : ℕ ↦ ((b : ℝ) ^ d)) =o[atTop]
      (fun b : ℕ ↦ gnfsEffortBitLength (b : ℝ)) := by
    have h := (gnfsEffortBitLength_superpolynomial (d : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop
    exact h.congr (fun b ↦ by simp only [Function.comp_apply, Real.rpow_natCast])
      (fun _ ↦ rfl)
  have hle : (fun b : ℕ ↦ gnfsEffortBitLength (b : ℝ)) =O[atTop]
      (fun b : ℕ ↦ (gnfsEffortNat b : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_of_nonneg (gnfsEffortBitLength_pos _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact Nat.le_ceil _
  have h1 : (fun b : ℕ ↦ (b : ℝ) ^ d) =o[atTop] (fun b : ℕ ↦ (b : ℝ) ^ d) :=
    (hsuper.trans_isBigO hle).trans_isBigO hO
  have h2 := (h1.bound (show (0 : ℝ) < 1 / 2 by norm_num)).and (eventually_gt_atTop (0 : ℕ))
  rcases h2.exists with ⟨b, hb, hb_pos⟩
  have hpos : (0 : ℝ) < (b : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hb_pos) d
  rw [Real.norm_of_nonneg hpos.le] at hb
  linarith

/-- GNFS effort `b ↦ ⌈L[2^b]⌉` is sub-exponentially bounded in the sense of `Cslib`
(`Cslib.SubexponentiallyBounded`), formalizing "and is not either an exponential one"
(Section 3.2). -/
theorem subexponentiallyBounded_gnfsEffortNat : Cslib.SubexponentiallyBounded gnfsEffortNat := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · filter_upwards with b; simp
  have hε : (0 : ℝ) < 1 / (2 * (c : ℝ)) := by positivity
  have hsub := gnfsEffortBitLength_subexponential hε
  have hbd := hsub.bound (show (0 : ℝ) < 1 by norm_num)
  have hnat := tendsto_natCast_atTop_atTop.eventually hbd
  filter_upwards [hnat, eventually_ge_atTop (4 * c)] with b hb hbc
  simp only [Real.norm_of_nonneg (gnfsEffortBitLength_pos _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) _).le, one_mul] at hb
  have hceil : (gnfsEffortNat b + 1 : ℕ) ≤ 2 ^ (b / c) := by
    have hnat_cast : ((gnfsEffortNat b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b / c : ℕ) := by
      have h1 : (gnfsEffortNat b : ℝ) < gnfsEffortBitLength b + 1 :=
        Nat.ceil_lt_add_one (gnfsEffort_pos _).le
      have h2 : (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (b : ℝ)) + 2 ≤
          (2 : ℝ) ^ ((b / c : ℕ) : ℝ) := by
        have hdiv : (1 : ℝ) / (2 * (c : ℝ)) * (b : ℝ) + 1 ≤ ((b / c : ℕ) : ℝ) := by
          have hbc_nat : b = c * (b / c) + b % c := (Nat.div_add_mod b c).symm
          have hrem : b % c < c := Nat.mod_lt b (Nat.pos_of_ne_zero hc)
          have hbc_real : (b : ℝ) = (c : ℝ) * ((b / c : ℕ) : ℝ) + ((b % c : ℕ) : ℝ) := by
            exact_mod_cast hbc_nat
          have hrem_real : ((b % c : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hrem
          have hbc4 : (4 : ℝ) * (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbc
          have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
          have hgoal : (b : ℝ) + 2 * (c : ℝ) ≤ 2 * (c : ℝ) * ((b / c : ℕ) : ℝ) := by nlinarith
          have hdiv_step : ((b : ℝ) + 2 * (c : ℝ)) / (2 * (c : ℝ)) ≤ ((b / c : ℕ) : ℝ) :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          calc (1 : ℝ) / (2 * (c : ℝ)) * (b : ℝ) + 1
              = ((b : ℝ) + 2 * (c : ℝ)) / (2 * (c : ℝ)) := by field_simp
            _ ≤ ((b / c : ℕ) : ℝ) := hdiv_step
        have hpow_ge : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((b / c : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : 4 ≤ b / c := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mpr (by omega)
          exact_mod_cast le_trans (by decide : 2 ≤ 4) this
        have hpow_half : (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (b : ℝ)) * 2 ≤
            (2 : ℝ) ^ ((b / c : ℕ) : ℝ) := by
          rw [← Real.rpow_add_one (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
        have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (b : ℝ)) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (b : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
              have hbc4 : (4 : ℝ) * (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbc
              rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
              linarith
        linarith
      rw [← Real.rpow_natCast]
      push_cast
      linarith
    exact_mod_cast hnat_cast
  have hclog : Nat.clog 2 (gnfsEffortNat b + 1) ≤ b / c :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hceil
  calc c * Nat.clog 2 (gnfsEffortNat b + 1) ≤ c * (b / c) := Nat.mul_le_mul_left c hclog
    _ ≤ b := Nat.mul_div_le b c

/-- **Comparison of `L`-notation exponents (Section 3.2)**:
whenever `0 ≤ u₁ < u₂ ≤ 1` and `c₁, c₂ > 0`, `L[n, u₁, c₁] = o(L[n, u₂, c₂])` as `n → ∞`. -/
theorem isLittleO_lNotation_of_lt_u {u₁ u₂ c₁ c₂ : ℝ} (hu₁ : 0 ≤ u₁) (h12 : u₁ < u₂)
    (hu₂ : u₂ ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (fun n : ℝ ↦ lNotation n u₁ c₁) =o[atTop] (fun n : ℝ ↦ lNotation n u₂ c₂) := by
  have hdu : 0 < u₂ - u₁ := sub_pos.mpr h12
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₁ h12
  have hratio_o : (fun x : ℝ ↦ (Real.log x) ^ (u₂ - u₁)) =o[atTop]
      (fun x : ℝ ↦ x ^ (u₂ - u₁)) :=
    isLittleO_log_rpow_rpow_atTop (u₂ - u₁) hdu
  have hratio_bd := Real.tendsto_log_atTop.eventually
    (hratio_o.bound (show (0 : ℝ) < c₂ / (2 * c₁) by positivity))
  have he2_top : Tendsto
      (fun n : ℝ ↦ c₂ * (Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂)) atTop atTop := by
    have h1 : Tendsto (fun n : ℝ ↦ c₂ * (Real.log n) ^ u₂) atTop atTop :=
      Tendsto.const_mul_atTop hc₂ ((tendsto_rpow_atTop hu₂_pos).comp Real.tendsto_log_atTop)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with n hn
    have hlog_ge : Real.exp 1 ≤ Real.log n := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hn
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
    have hll_ge : 1 ≤ Real.log (Real.log n) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlog_ge
    have hll_pow : 1 ≤ (Real.log (Real.log n)) ^ (1 - u₂) :=
      Real.one_le_rpow hll_ge (sub_nonneg.mpr hu₂)
    calc c₂ * (Real.log n) ^ u₂
        = c₂ * (Real.log n) ^ u₂ * 1 := (mul_one _).symm
      _ ≤ c₂ * (Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂) :=
        mul_le_mul_of_nonneg_left hll_pow
          (mul_pos hc₂ (Real.rpow_pos_of_pos hlog_pos _)).le
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have htend : Tendsto (fun n : ℝ ↦ Real.exp (-(1 / 2) *
        (c₂ * (Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) he2_top)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ htend
    · exact div_nonneg (lNotation_pos _ _ _).le (lNotation_pos _ _ _).le
    · filter_upwards [hratio_bd, eventually_gt_atTop (Real.exp (Real.exp 1))] with n hbd hn
      have hlog_gt : Real.exp 1 < Real.log n := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn
      have hlog_pos : 0 < Real.log n := lt_trans (Real.exp_pos 1) hlog_gt
      have hll_gt : 1 < Real.log (Real.log n) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlog_gt
      have hll_pos : 0 < Real.log (Real.log n) := lt_trans zero_lt_one hll_gt
      simp only [Real.norm_of_nonneg (Real.rpow_pos_of_pos hll_pos _).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hlog_pos _).le] at hbd
      have hcompare :
          c₁ * (Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₁) ≤
            (1 / 2) * (c₂ * (Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂)) := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbd
            (mul_pos (Real.rpow_pos_of_pos hlog_pos u₁)
              (Real.rpow_pos_of_pos hll_pos (1 - u₂))).le) hc₁.le
        have hlhs : c₁ * ((Real.log (Real.log n)) ^ (u₂ - u₁) *
            ((Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₂))) =
            c₁ * (Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₁) := by
          calc c₁ * ((Real.log (Real.log n)) ^ (u₂ - u₁) *
                ((Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₂)))
              = c₁ * (Real.log n) ^ u₁ *
                ((Real.log (Real.log n)) ^ (u₂ - u₁) * (Real.log (Real.log n)) ^ (1 - u₂)) := by
                ring
            _ = c₁ * (Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₁) := by
                rw [← Real.rpow_add hll_pos, show (u₂ - u₁) + (1 - u₂) = 1 - u₁ by ring]
        have hrhs : c₁ * (c₂ / (2 * c₁) * (Real.log n) ^ (u₂ - u₁) *
            ((Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₂))) =
            (1 / 2) * (c₂ * (Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂)) := by
          have hx : (Real.log n) ^ (u₂ - u₁) * (Real.log n) ^ u₁ = (Real.log n) ^ u₂ := by
            rw [← Real.rpow_add hlog_pos, sub_add_cancel]
          calc c₁ * (c₂ / (2 * c₁) * (Real.log n) ^ (u₂ - u₁) *
                ((Real.log n) ^ u₁ * (Real.log (Real.log n)) ^ (1 - u₂)))
              = (c₁ * (c₂ / (2 * c₁))) *
                (((Real.log n) ^ (u₂ - u₁) * (Real.log n) ^ u₁) *
                  (Real.log (Real.log n)) ^ (1 - u₂)) := by ring
            _ = (c₂ / 2) * ((Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂)) := by
                rw [hx]; field_simp
            _ = (1 / 2) * (c₂ * (Real.log n) ^ u₂ * (Real.log (Real.log n)) ^ (1 - u₂)) := by
                ring
        linarith
      unfold lNotation
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      linarith
  · filter_upwards with n
    exact fun h ↦ absurd h (lNotation_pos _ _ _).ne'

/-- GNFS (`u = 1/3`, `c = (64/9)^(1/3)`) is asymptotically strictly faster than MPQS
(`u = 1/2`, `c = 1`) (Section 3.2). -/
theorem gnfs_isLittleO_mpqs :
    gnfsEffort =o[atTop] (fun n : ℝ ↦ lNotation n (1 / 2) 1) :=
  isLittleO_lNotation_of_lt_u (by unfold gnfsExponent; norm_num)
    (by unfold gnfsExponent; norm_num) (by norm_num) gnfsConstant_pos zero_lt_one

end Papers.arxiv_2011_00985
