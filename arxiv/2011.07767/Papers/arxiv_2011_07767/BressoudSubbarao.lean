module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.RamanujanEntries
public import Papers.arxiv_2011_07767.MultiplicityQSeries

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Bressoud--Subbarao Partition Identities via Operators $D$ and $I$

This module formalizes Section 5 together with Equations `(1.8)`--`(1.9)`, Theorem 2.4 (`(2.5)`),
and Corollary 2.5 (`(2.6)`) from `arXiv:2011.07767` under standard Lean axioms:

- **Definition 1 (`opD`, `opI`) and analytic bridges**:
  Defines the Euler differential operator `opD` ($D[f(a)] = a f'(a)$) and its inverse integral
  operator `opI` ($I[f(a)] = \int_0^a f(t)/t\,dt$ for $f(0) = 0$) as `ℂ`-linear endomorphisms of
  `Polynomial ℂ`, together with `opD_eval_eq_mul_deriv` and `opI_eval_eq_intervalIntegral`.
- **Lemma 5.1 (`part_imp_entry_4_poly`, `part_imp_entry_4`, `part_imp_entry_4_div`)**:
  Derives the weighted partition implication `(5.1)` of Entry 4 by reindexing `entry_4` along
  `compactTupleEquiv` and conjugation, extracting $q$-coefficients on $(0, 1/3)$ for
  $\lVert a \rVert \le 1/2$, and lifting to a polynomial identity via
  `Polynomial.eq_of_infinite_eval_eq`.
- **Lemmas 5.2 and 5.3 (`iter_opD_F0`, `iter_opI_F0`)**:
  Evaluates $D^m$ (`(5.2)`) and $I^m$ (`(5.3)`) on $\sum_{j=1}^k a^{r+j}$.
- **Theorem 2.4 (`theorem_2_4`), Bressoud--Subbarao (`(1.8)`--`(1.9)`), and Corollary 2.5**:
  Applies $D^m$ and $I^u$ to `part_imp_entry_4_poly` to obtain `theorem_2_4` for all
  $m \in \mathbb{Z}$, then specializes $a = 1$ (`bressoud_subbarao_general`, `bressoud_subbarao`)
  and $a = -1$ (`corollary_2_5`).

## Main declarations

- `Papers.«arxiv-2011.07767».opD`, `Papers.«arxiv-2011.07767».opI`
- `Papers.«arxiv-2011.07767».opD_eval_eq_mul_deriv`,
  `Papers.«arxiv-2011.07767».opI_eval_eq_intervalIntegral`
- `Papers.«arxiv-2011.07767».part_imp_entry_4_poly`,
  `Papers.«arxiv-2011.07767».part_imp_entry_4`,
  `Papers.«arxiv-2011.07767».part_imp_entry_4_div`
- `Papers.«arxiv-2011.07767».iter_opD_F0`, `Papers.«arxiv-2011.07767».iter_opI_F0`
- `Papers.«arxiv-2011.07767».theorem_2_4`
- `Papers.«arxiv-2011.07767».bressoud_subbarao_general`,
  `Papers.«arxiv-2011.07767».bressoud_subbarao`
- `Papers.«arxiv-2011.07767».corollary_2_5`

## Source correspondence

Source file: `main.tex`:
- Section 1 (`L218–227`): Bressoud--Subbarao identities `(1.8)` and `(1.9)`.
- Section 2 (`L388–413`): Theorem 2.4 (`(2.5)`) and Corollary 2.5 (`(2.6)`).
- Section 5 (`L897–1067`, `L1088–1101`): Definition 1, Lemmas 5.1--5.3, and proof of Theorem 2.4.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Definition 1: Operators `opD` and `opI` on `Polynomial ℂ` -/

/-- The Euler differential operator `D[f(a)] = a * f'(a)` on `Polynomial ℂ`. -/
noncomputable def opD : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun f := Polynomial.X * Polynomial.derivative f
  map_add' f g := by simp [Polynomial.derivative_add, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul]
    ring

theorem opD_def :
    (opD : Polynomial ℂ → Polynomial ℂ) = fun f ↦ Polynomial.X * Polynomial.derivative f := by
  rfl

@[simp]
theorem opD_apply (f : Polynomial ℂ) :
    opD f = Polynomial.X * Polynomial.derivative f := by
  rfl

theorem opD_add (f g : Polynomial ℂ) : opD (f + g) = opD f + opD g :=
  map_add opD f g

theorem opD_smul (c : ℂ) (f : Polynomial ℂ) : opD (c • f) = c • opD f :=
  map_smul opD c f

theorem opD_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    opD (∑ i ∈ s, f i) = ∑ i ∈ s, opD (f i) :=
  map_sum opD f s

theorem opD_monomial (k : ℕ) (c : ℂ) :
    opD (Polynomial.monomial k c) = Polynomial.monomial k ((k : ℂ) * c) := by
  rw [opD_apply, Polynomial.derivative_monomial]
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Polynomial.X_mul_monomial]
    simp [mul_comm]

theorem opD_X_pow (k : ℕ) :
    opD (Polynomial.X ^ k) = (k : ℂ) • Polynomial.X ^ k := by
  rw [Polynomial.X_pow_eq_monomial, opD_monomial, mul_one,
    Polynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Analytic correspondence for `opD`: `(opD f).eval a = a * deriv (fun t ↦ f.eval t) a`. -/
theorem opD_eval_eq_mul_deriv (f : Polynomial ℂ) (a : ℂ) :
    (opD f).eval a = a * deriv (fun t : ℂ ↦ f.eval t) a := by
  rw [opD_apply, Polynomial.eval_mul, Polynomial.eval_X, (Polynomial.hasDerivAt f a).deriv]

/-- The Euler integral operator `I[f(a)] = ∑_{k ≥ 1} (coeff k f / k) X^k` on `Polynomial ℂ`,
matching `∫_0^a (f(t)/t) dt` when `f.coeff 0 = 0`. -/
noncomputable def opI : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun f := ∑ k ∈ f.support.erase 0, Polynomial.monomial k (f.coeff k / (k : ℂ))
  map_add' f g := by
    let S : Finset ℕ := (f.support ∪ g.support).erase 0
    have hsum (h : Polynomial ℂ) (hs : h.support.erase 0 ⊆ S) :
        (∑ k ∈ h.support.erase 0, Polynomial.monomial k (h.coeff k / (k : ℂ))) =
          ∑ k ∈ S, Polynomial.monomial k (h.coeff k / (k : ℂ)) :=
      Finset.sum_subset hs fun k hk hkn ↦ by
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hmem : k ∉ h.support := fun hm ↦ hkn (Finset.mem_erase.mpr ⟨hk0, hm⟩)
        simp [Polynomial.notMem_support_iff.mp hmem]
    rw [hsum (f + g) (Finset.erase_subset_erase 0 Polynomial.support_add),
      hsum f (Finset.erase_subset_erase 0 Finset.subset_union_left),
      hsum g (Finset.erase_subset_erase 0 Finset.subset_union_right), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_add, add_div, map_add (Polynomial.monomial k)]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    have hsub := Finset.erase_subset_erase 0 (Polynomial.support_smul c f)
    have hsum :
        (∑ k ∈ (c • f).support.erase 0, Polynomial.monomial k ((c • f).coeff k / (k : ℂ))) =
          ∑ k ∈ f.support.erase 0, Polynomial.monomial k ((c • f).coeff k / (k : ℂ)) :=
      Finset.sum_subset hsub fun k hk hkn ↦ by
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hmem : k ∉ (c • f).support := fun hm ↦ hkn (Finset.mem_erase.mpr ⟨hk0, hm⟩)
        rw [Polynomial.notMem_support_iff.mp hmem]
        simp
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : (c • f).coeff k = c * f.coeff k := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    rw [hc, mul_div_assoc, Polynomial.smul_monomial, smul_eq_mul]

theorem opI_def :
    (opI : Polynomial ℂ → Polynomial ℂ) =
      fun f ↦ ∑ k ∈ f.support.erase 0, Polynomial.monomial k (f.coeff k / (k : ℂ)) := by
  rfl

@[simp]
theorem opI_apply (f : Polynomial ℂ) :
    opI f = ∑ k ∈ f.support.erase 0, Polynomial.monomial k (f.coeff k / (k : ℂ)) := by
  rfl

theorem opI_add (f g : Polynomial ℂ) : opI (f + g) = opI f + opI g :=
  map_add opI f g

theorem opI_smul (c : ℂ) (f : Polynomial ℂ) : opI (c • f) = c • opI f :=
  map_smul opI c f

theorem opI_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    opI (∑ i ∈ s, f i) = ∑ i ∈ s, opI (f i) :=
  map_sum opI f s

theorem opI_monomial {k : ℕ} (hk : 0 < k) (c : ℂ) :
    opI (Polynomial.monomial k c) = Polynomial.monomial k (c / (k : ℂ)) := by
  rw [opI_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.support_monomial k hc, Finset.erase_eq_of_notMem (by simp [hk.ne'.symm]),
      Finset.sum_singleton, Polynomial.coeff_monomial_same]

theorem opI_X_pow {k : ℕ} (hk : 0 < k) :
    opI (Polynomial.X ^ k) = ((k : ℂ)⁻¹) • Polynomial.X ^ k := by
  rw [Polynomial.X_pow_eq_monomial, opI_monomial hk, one_div,
    Polynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Analytic correspondence for `opI`: when `f.coeff 0 = 0`,
`∫ t in 0..a, f.eval t / t = (opI f).eval a`. -/
theorem opI_eval_eq_intervalIntegral {f : Polynomial ℂ} (hf0 : f.coeff 0 = 0) (a : ℝ) :
    ∫ t in (0 : ℝ)..a, f.eval (t : ℂ) / (t : ℂ) = (opI f).eval (a : ℂ) := by
  have h0 : 0 ∉ f.support := Polynomial.notMem_support_iff.mpr hf0
  have herase : f.support.erase 0 = f.support := Finset.erase_eq_of_notMem h0
  have h_ae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.uIoc 0 a →
      f.eval (t : ℂ) / (t : ℂ) =
        ∑ k ∈ f.support, f.coeff k * ((t ^ (k - 1) : ℝ) : ℂ) := by
    have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne0] with t ht _
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hf_eval : f.eval (t : ℂ) = ∑ k ∈ f.support, f.coeff k * (t : ℂ) ^ k := by
      conv_lhs => rw [f.as_sum_support]
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ Polynomial.eval_monomial
    rw [hf_eval, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ h0 (hk0 ▸ hk)
    have hpow : (t : ℂ) ^ k = (t : ℂ) ^ (k - 1) * (t : ℂ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ htC, ← Complex.ofReal_pow]
  rw [intervalIntegral.integral_congr_ae h_ae]
  have hint : ∀ k ∈ f.support, IntervalIntegrable
      (fun t : ℝ ↦ f.coeff k * ((t ^ (k - 1) : ℝ) : ℂ)) MeasureTheory.volume 0 a := fun k _ ↦
    (Continuous.intervalIntegrable (by fun_prop) 0 a)
  rw [intervalIntegral.integral_finsetSum hint, opI_apply, herase, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ h0 (hk0 ▸ hk)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_pow, zero_pow (by omega), sub_zero, show k - 1 + 1 = k by omega,
    Polynomial.eval_monomial]
  push_cast
  rw [show ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) by exact_mod_cast Nat.sub_add_cancel hk_pos]
  ring

/-! ### Lemma 5.1: Partition Implication of Entry 4 -/

private def e4Term (a q : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then (∑ v ∈ Finset.range (k + 1), a ^ v) * q ^ ((L + 1) * (k + 1))
  else a ^ k * q ^ ((i.1 + 1) * (k + 1))

private def e4G (a q : ℂ) (s : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  ((-1 : ℂ) ^ s.1 * a ^ (s.1 + 1)) * ∏ i : Fin (s.1 + 1), e4Term a q s.1 i (s.2 i)

private lemma sum_range_norm_le_two {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) (k : ℕ) :
    (∑ v ∈ Finset.range (k + 1), ‖a‖ ^ v) ≤ 2 := by
  have h1 : (∑ v ∈ Finset.range (k + 1), ‖a‖ ^ v) ≤ ∑ v ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ v :=
    Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (norm_nonneg a) ha v
  have hg := geom_sum_mul_neg (1 / 2 : ℝ) (k + 1)
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
  linarith

private lemma e4Term_summable_norm {a q : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) : Summable fun k : ℕ ↦ ‖e4Term a q L i k‖ := by
  have hqi : ‖q‖ ^ (i.1 + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  dsimp only [e4Term]; split_ifs with hi
  · subst hi; simp only [Fin.val_last] at hqi ⊢
    have hS : Summable fun k : ℕ ↦ 2 * ‖q‖ ^ (L + 1) * (‖q‖ ^ (L + 1)) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hqi).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hS
    rw [norm_mul, norm_pow, mul_add, mul_one, pow_add, pow_mul]
    have hsum := (norm_sum_le (Finset.range (k + 1)) (fun v ↦ a ^ v)).trans <| by
      simpa only [norm_pow] using sum_range_norm_le_two ha k
    exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)
  · have haqi : ‖a‖ * ‖q‖ ^ (i.1 + 1) < 1 := by
      calc ‖a‖ * ‖q‖ ^ (i.1 + 1) ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul ha hqi.le (by positivity) (by norm_num)
        _ < 1 := by norm_num
    have hS : Summable fun k : ℕ ↦ ‖q‖ ^ (i.1 + 1) * (‖a‖ * ‖q‖ ^ (i.1 + 1)) ^ k :=
      (summable_geometric_of_lt_one (by positivity) haqi).mul_left _
    refine hS.of_norm_bounded_eventually ?_ |>.congr fun _ ↦ rfl
    filter_upwards with k
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_pow, mul_add, mul_one,
      pow_add, pow_mul, mul_pow]
    exact le_of_eq (by ring)

private lemma e4Term_tsum {a q : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, e4Term a q L i k) =
      if i = Fin.last L then q ^ (L + 1) / ((1 - a * q ^ (L + 1)) * (1 - q ^ (L + 1)))
      else q ^ (i.1 + 1) / (1 - a * q ^ (i.1 + 1)) := by
  have haq_lt : ‖a * q ^ (i.1 + 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖ ^ (i.1 + 1) ≤ (1 / 2 : ℝ) * 1 :=
          mul_le_mul ha (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity) (by norm_num)
      _ < 1 := by norm_num
  dsimp only [e4Term]; split_ifs with hi
  · subst hi; simp only [Fin.val_last] at haq_lt ⊢
    have hqL : ‖q ^ (L + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hS1 : Summable fun r : ℕ ↦ ‖(a * q ^ (L + 1)) ^ r‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) haq_lt
    have hS2 : Summable fun s : ℕ ↦ ‖q ^ ((L + 1) * (s + 1))‖ := by
      have : (fun s : ℕ ↦ ‖q ^ ((L + 1) * (s + 1))‖) =
          fun s ↦ ‖q ^ (L + 1)‖ * ‖q ^ (L + 1)‖ ^ s := by
        ext s; rw [pow_mul, norm_pow, pow_succ']
      rw [this]; exact (summable_geometric_of_lt_one (norm_nonneg _) hqL).mul_left _
    have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hS1 hS2
    have hts1 : (∑' r : ℕ, (a * q ^ (L + 1)) ^ r) = (1 - a * q ^ (L + 1))⁻¹ :=
      tsum_geometric_of_norm_lt_one haq_lt
    have hts2 : (∑' s : ℕ, q ^ ((L + 1) * (s + 1))) = q ^ (L + 1) * (1 - q ^ (L + 1))⁻¹ := by
      rw [show (fun s : ℕ ↦ q ^ ((L + 1) * (s + 1))) =
          fun s ↦ q ^ (L + 1) * (q ^ (L + 1)) ^ s by
        ext s; rw [pow_mul, pow_succ'], tsum_mul_left, tsum_geometric_of_norm_lt_one hqL]
    rw [hts1, hts2] at hmul
    rw [show q ^ (L + 1) / ((1 - a * q ^ (L + 1)) * (1 - q ^ (L + 1))) =
        (1 - a * q ^ (L + 1))⁻¹ * (q ^ (L + 1) * (1 - q ^ (L + 1))⁻¹) by
      rw [div_eq_mul_inv, mul_inv]; ring, hmul]
    refine tsum_congr fun k ↦ ?_
    calc (∑ r ∈ Finset.range (k + 1), a ^ r) * q ^ ((L + 1) * (k + 1))
        = ∑ r ∈ Finset.range (k + 1), a ^ r * q ^ ((L + 1) * (k + 1)) := Finset.sum_mul ..
      _ = ∑ r ∈ Finset.range (k + 1),
            (a * q ^ (L + 1)) ^ r * q ^ ((L + 1) * (k - r + 1)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [mul_pow, mul_assoc]; congr 1
          rw [← pow_mul, ← pow_add, ← mul_add, show r + (k - r + 1) = k + 1 by omega]
  · rw [show (fun k : ℕ ↦ a ^ k * q ^ ((i.1 + 1) * (k + 1))) =
        fun k ↦ q ^ (i.1 + 1) * (a * q ^ (i.1 + 1)) ^ k by
      ext k; rw [mul_pow, pow_mul, pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one haq_lt, div_eq_mul_inv]

private lemma e4_L_eq {a q : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ < 1) (L : ℕ) :
    (-1 : ℂ) ^ L * a ^ (L + 1) * q ^ ((L + 1) * (L + 2) / 2) /
        ((1 - q ^ (L + 1)) * TauCeti.qPochhammer (a * q) q (L + 1)) =
      ∑' k : Fin (L + 1) → ℕ, e4G a q ⟨L, k⟩ := by
  simp only [e4G]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (e4Term_summable_norm ha hq L)]
  have hprod :
      (∏ i : Fin (L + 1), ∑' k : ℕ, e4Term a q L i k) =
        q ^ ((L + 1) * (L + 2) / 2) /
          ((1 - q ^ (L + 1)) * TauCeti.qPochhammer (a * q) q (L + 1)) := by
    rw [Finset.prod_congr rfl fun i _ ↦ e4Term_tsum ha hq L i, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
    have hq_prod :
        (∏ i : Fin L, q ^ (i.1 + 1) / (1 - a * q ^ (i.1 + 1))) *
            (q ^ (L + 1) / ((1 - a * q ^ (L + 1)) * (1 - q ^ (L + 1)))) =
          (∏ i : Fin (L + 1), q ^ (i.1 + 1)) /
            ((1 - q ^ (L + 1)) * ∏ i : Fin (L + 1), (1 - a * q ^ (i.1 + 1))) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Finset.prod_div_distrib, div_mul_div_comm]
      ring
    rw [hq_prod, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq_tri L,
      TauCeti.qPochhammer_def, Fin.prod_univ_eq_prod_range (fun k ↦ 1 - a * q ^ (k + 1)) (L + 1)]
    congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [mul_assoc, ← pow_succ']
  rw [hprod]; ring

private lemma e4G_summable {a q : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1 / 3) :
    Summable (e4G a q) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  refine summable_sigma_prod (fun L ↦ (-1 : ℂ) ^ L * a ^ (L + 1)) (e4Term a q) 1 (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (fun L ↦ ?_) (e4Term_summable_norm ha hq1) fun L ↦ ?_
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg a) (ha.trans (by norm_num))
  · have hi_le : ∀ i : Fin (L + 1), (∑' k : ℕ, ‖e4Term a q L i k‖) ≤
        if i = Fin.last L then (1 / 3 : ℝ) ^ L else 1 := fun i ↦ by
      have hqi : ‖q‖ ^ (i.1 + 1) ≤ 1 / 3 := by
        rw [pow_succ]
        exact (mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans hq
      have hqi_lt : ‖q‖ ^ (i.1 + 1) < 1 := hqi.trans_lt (by norm_num)
      have hqiR : ‖‖q‖ ^ (i.1 + 1)‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity)]; exact hqi_lt
      split_ifs with hi
      · subst hi; simp only [Fin.val_last] at hqi hqi_lt hqiR ⊢
        have hS : Summable fun k : ℕ ↦ 2 * ‖q‖ ^ (L + 1) * (‖q‖ ^ (L + 1)) ^ k :=
          (summable_geometric_of_lt_one (by positivity) hqi_lt).mul_left _
        refine ((e4Term_summable_norm ha hq1 L (Fin.last L)).tsum_le_tsum (fun k ↦ ?_) hS).trans
          ?_
        · simp only [e4Term, ↓reduceIte, norm_mul, norm_pow, mul_add, mul_one, pow_add, pow_mul]
          have hsum := (norm_sum_le (Finset.range (k + 1)) (fun v ↦ a ^ v)).trans <| by
            simpa only [norm_pow] using sum_range_norm_le_two ha k
          exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)
        · rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqiR]
          have hinv : (1 - ‖q‖ ^ (L + 1))⁻¹ ≤ (3 / 2 : ℝ) := by
            simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) (by linarith)
          calc 2 * ‖q‖ ^ (L + 1) * (1 - ‖q‖ ^ (L + 1))⁻¹
              ≤ 2 * (1 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg q) hq (L + 1)) (by norm_num))
                  hinv (by positivity) (by positivity)
            _ = (1 / 3 : ℝ) ^ L := by rw [pow_succ']; ring
      · have haqi : ‖a‖ * ‖q‖ ^ (i.1 + 1) < 1 := by
          calc ‖a‖ * ‖q‖ ^ (i.1 + 1) ≤ (1 / 2 : ℝ) * 1 :=
                mul_le_mul ha hqi_lt.le (by positivity) (by norm_num)
            _ < 1 := by norm_num
        have haqiR : ‖‖a‖ * ‖q‖ ^ (i.1 + 1)‖ < 1 := by
          rw [Real.norm_of_nonneg (by positivity)]; exact haqi
        have hS : Summable fun k : ℕ ↦ ‖q‖ ^ (i.1 + 1) * (‖a‖ * ‖q‖ ^ (i.1 + 1)) ^ k :=
          (summable_geometric_of_lt_one (by positivity) haqi).mul_left _
        have heq : (fun k : ℕ ↦ ‖e4Term a q L i k‖) =
            fun k ↦ ‖q‖ ^ (i.1 + 1) * (‖a‖ * ‖q‖ ^ (i.1 + 1)) ^ k := by
          ext k; simp only [e4Term, hi, ↓reduceIte, norm_mul, norm_pow, mul_add, mul_one,
            pow_add, pow_mul, mul_pow]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one haqiR]
        rw [← div_eq_mul_inv, div_le_one (sub_pos.mpr haqi)]
        nlinarith [norm_nonneg a]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      fun i _ ↦ hi_le i).trans_eq ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const_one, one_mul]

private lemma e4G_compact_term (a q : ℂ) {m : ℕ} (p : (m + 1).Partition)
    (hp : p ∈ compactPartitions (m + 1)) :
    e4G a q (compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) =
      ((-1 : ℂ) ^ (p.largestPart - 1) *
        ∑ j ∈ Finset.Icc 1 (partMult p p.largestPart),
          a ^ (p.parts.card - partMult p p.largestPart + j)) * q ^ (m + 1) := by
  have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
  set L := p.largestPart - 1
  have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
  have hmult_pos : ∀ i : Fin (L + 1), 1 ≤ partMult p (i.1 + 1) := fun i ↦
    partMult_pos_iff.mpr ((isCompactPartition_iff.mp (mem_compactPartitions.mp hp)).2
      (i.1 + 1) (by omega) (by omega))
  rw [compactTupleEquiv_symm_apply]
  dsimp only [e4G]
  change ((-1 : ℂ) ^ L * a ^ (L + 1)) *
      ∏ i : Fin (L + 1), e4Term a q L i (partMult p (i.1 + 1) - 1) = _
  have hsplit : ∀ i : Fin (L + 1),
      e4Term a q L i (partMult p (i.1 + 1) - 1) =
        (if i = Fin.last L then ∑ v ∈ Finset.range (partMult p p.largestPart), a ^ v
         else a ^ (partMult p (i.1 + 1) - 1)) *
          q ^ ((i.1 + 1) * partMult p (i.1 + 1)) := fun i ↦ by
    have hpos := hmult_pos i
    dsimp only [e4Term]; split_ifs with hi
    · subst hi; simp only [Fin.val_last] at hpos ⊢; rw [Nat.sub_add_cancel hpos, hL]
    · rw [Nat.sub_add_cancel hpos]
  rw [Finset.prod_congr rfl fun i _ ↦ hsplit i, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte]
  rw [Finset.prod_pow_eq_pow_sum]
  have hIcc_sum : (∑ i : Fin (L + 1), (i.1 + 1) * partMult p (i.1 + 1)) = m + 1 :=
    sum_fin_mul_partMult p (by omega)
  have hIcc_card :
      L + 1 + (∑ i : Fin L, (partMult p (i.1 + 1) - 1)) =
        p.parts.card - partMult p p.largestPart + 1 := by
    have h1 : (∑ i : Fin (L + 1), ((partMult p (i.1 + 1) - 1) + 1)) = p.parts.card := by
      rw [← sum_fin_partMult (L := L) p (by omega)]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmult_pos i)
    rw [Fin.sum_univ_castSucc] at h1
    simp only [Fin.val_castSucc, Fin.val_last] at h1
    have hlast : 1 ≤ partMult p (L + 1) := by simpa using hmult_pos (Fin.last L)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.sub_add_cancel hlast, ← hL] at h1
    omega
  rw [hIcc_sum]
  have hmul_pow :
      a ^ (L + 1) * (a ^ (∑ i : Fin L, (partMult p (i.1 + 1) - 1)) *
          ∑ v ∈ Finset.range (partMult p p.largestPart), a ^ v) =
        ∑ j ∈ Finset.Icc 1 (partMult p p.largestPart),
          a ^ (p.parts.card - partMult p p.largestPart + j) := by
    rw [← mul_assoc, ← pow_add, hIcc_card, Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← pow_add, show p.parts.card - partMult p p.largestPart + 1 + v =
      p.parts.card - partMult p p.largestPart + (1 + v) by omega]
  calc ((-1 : ℂ) ^ L * a ^ (L + 1)) *
          (a ^ (∑ i : Fin L, (partMult p (i.1 + 1) - 1)) *
            (∑ v ∈ Finset.range (partMult p p.largestPart), a ^ v) * q ^ (m + 1))
      = ((-1 : ℂ) ^ L * (a ^ (L + 1) * (a ^ (∑ i : Fin L, (partMult p (i.1 + 1) - 1)) *
          ∑ v ∈ Finset.range (partMult p p.largestPart), a ^ v))) * q ^ (m + 1) := by ring
    _ = ((-1 : ℂ) ^ L * ∑ j ∈ Finset.Icc 1 (partMult p p.largestPart),
          a ^ (p.parts.card - partMult p p.largestPart + j)) * q ^ (m + 1) := by rw [hmul_pow]

private lemma e4_rhs_tsum {a q : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (a * q) ^ (n + 1) / (1 - q ^ (n + 1))) =
      ∑' m : ℕ, (∑ d ∈ (m + 1).divisors, a ^ d) * q ^ (m + 1) := by
  have hs : Summable fun p : ℕ+ × ℕ+ ↦ a ^ (p.1 : ℕ) * q ^ ((p.1 : ℕ) * p.2) :=
    TauCeti.summable_mul_pow_mul hq (C := 1) fun p ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg a) (ha.trans (by norm_num))
  have h1 : (∑' p : ℕ+ × ℕ+, a ^ (p.1 : ℕ) * q ^ ((p.1 : ℕ) * p.2)) =
      ∑' n : ℕ, (a * q) ^ (n + 1) / (1 - q ^ (n + 1)) := by
    rw [hs.tsum_prod]; dsimp only
    rw [tsum_pnat_eq_tsum_succ (f := fun c : ℕ ↦ ∑' k : ℕ+, a ^ c * q ^ (c * (k : ℕ)))]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ a ^ (n + 1) * q ^ ((n + 1) * k))]
    have hqn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hstep : (fun k : ℕ ↦ a ^ (n + 1) * q ^ ((n + 1) * (k + 1))) =
        fun k ↦ (a * q) ^ (n + 1) * (q ^ (n + 1)) ^ k := by
      ext k; rw [mul_pow, pow_mul, pow_succ']; ring
    rw [hstep, tsum_mul_left, tsum_geometric_of_norm_lt_one hqn, div_eq_mul_inv]
  have hhas := hs.hasSum.sum_divisorsAntidiagonal (f := fun d k ↦ a ^ d * q ^ (d * k))
  rw [h1] at hhas
  have hhas' := (hasSum_pnat_iff_hasSum_succ (f := fun k : ℕ ↦
    ∑ x ∈ k.divisorsAntidiagonal, a ^ x.1 * q ^ (x.1 * x.2))).mp hhas
  rw [← hhas'.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Nat.sum_divisorsAntidiagonal (f := fun d k ↦ a ^ d * q ^ (d * k)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

private lemma part_imp_entry_4_small {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart, a ^ (p.largestPart - p.smallestPart + j) =
      ∑ d ∈ n.divisors, a ^ d := by
  let C : ∀ m, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)} → ℂ :=
    fun _ p ↦ (-1 : ℂ) ^ (p.1.largestPart - 1) *
      ∑ j ∈ Finset.Icc 1 (partMult p.1 p.1.largestPart),
        a ^ (p.1.parts.card - partMult p.1 p.1.largestPart + j)
  let A : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
    ∑ p ∈ compactPartitions m, (-1 : ℂ) ^ (p.largestPart - 1) *
      ∑ j ∈ Finset.Icc 1 (partMult p p.largestPart),
        a ^ (p.parts.card - partMult p p.largestPart + j)
  let B : ℕ → ℂ := fun m ↦ if m = 0 then 0 else ∑ d ∈ m.divisors, a ^ d
  have hCA : ∀ m : ℕ, (∑ p : {p // p ∈ compactPartitions (m + 1)}, C m p) = A (m + 1) :=
    fun m ↦ by
      dsimp only [A, C]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
      exact Finset.sum_coe_sort (compactPartitions (m + 1)) fun p ↦
        (-1 : ℂ) ^ (p.largestPart - 1) *
          ∑ j ∈ Finset.Icc 1 (partMult p p.largestPart),
            a ^ (p.parts.card - partMult p p.largestPart + j)
  have hA := reindexed_coeff_summable compactTupleEquiv C A
    (e4G_summable ha (by norm_num : ‖(1 / 3 : ℂ)‖ ≤ 1 / 3))
    (fun m p ↦ e4G_compact_term a (1 / 3 : ℂ) p.1 p.2) (fun m ↦ (hCA m).symm)
  have hB : Summable fun m : ℕ ↦ ‖B m‖ * (1 / 3 : ℝ) ^ m := by
    rw [← summable_nat_add_iff 1]
    have hS : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * (1 / 3 : ℝ) ^ (m + 1) :=
      ((summable_succ_mul_pow_norm (𝕜 := ℝ) (x := 1 / 3) (by norm_num)).of_norm.mul_right
        (1 / 3 : ℝ)).congr fun m ↦ by rw [pow_succ']; ring
    refine hS.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    simp only [B, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hnorm_le : ‖∑ d ∈ (m + 1).divisors, a ^ d‖ ≤ (m : ℝ) + 1 := by
      have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.succ_pos m) (Nat.dvd_of_mem_divisors hd)⟩
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∑ d ∈ (m + 1).divisors, ‖a ^ d‖ ≤ ∑ _ ∈ (m + 1).divisors, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg a) (ha.trans (by norm_num))
      refine hterm.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact mul_le_mul_of_nonneg_right hnorm_le (by positivity)
  have hcoef := eq_of_tsum_succ_eq_on_Ioo (A := A) (B := B) rfl rfl hA hB
    (fun q hq_norm hq_lt1 ↦ by
      have haq : ‖a * (q : ℂ)‖ < 1 := by
        rw [norm_mul]
        calc ‖a‖ * ‖(q : ℂ)‖ ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul ha hq_lt1.le (norm_nonneg _) (by norm_num)
          _ < 1 := by norm_num
      have hL := reindexed_tsum_eq compactTupleEquiv C
        (e4G_summable ha hq_norm) (e4_L_eq ha hq_lt1)
        (fun m p ↦ e4G_compact_term a (q : ℂ) p.1 p.2)
      simp_rw [hCA] at hL
      have hB' : ∀ m : ℕ, (∑ d ∈ (m + 1).divisors, a ^ d) = B (m + 1) := fun m ↦ by
        dsimp only [B]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)).symm
      simp_rw [← hB']
      rw [← hL, ← e4_rhs_tsum ha hq_lt1]
      exact entry_4 hq_lt1 haq) n
  simp only [A, B, hn.ne', ↓reduceIte] at hcoef
  rw [← hcoef, sum_compactPartitions_eq_sum_distincts hn]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [partMult_conjugate_largestPart, Nat.Partition.largestPart_conjugate,
    Nat.Partition.card_conjugate_parts]

/-- **Lemma 5.1 (`(5.1)`, polynomial form)**: weighted partition implication of Entry 4 in
`Polynomial ℂ`. -/
theorem part_imp_entry_4_poly {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : Polynomial ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart,
          Polynomial.X ^ (p.largestPart - p.smallestPart + j) =
      ∑ d ∈ n.divisors, Polynomial.X ^ d := by
  let P : Polynomial ℂ :=
    ∑ p ∈ Nat.Partition.distincts n, (-1 : Polynomial ℂ) ^ (p.parts.card - 1) *
      ∑ j ∈ Finset.Icc 1 p.smallestPart,
        Polynomial.X ^ (p.largestPart - p.smallestPart + j)
  let Q : Polynomial ℂ := ∑ d ∈ n.divisors, Polynomial.X ^ d
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  let f : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h' := Complex.ofReal_injective h
    rw [one_div, one_div, inv_inj] at h'
    exact_mod_cast add_right_cancel h'
  have hf_mem : ∀ k : ℕ, f k ∈ {x : ℂ | P.eval x = Q.eval x} := fun k ↦ by
    have hnorm : ‖f k‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    change P.eval (f k) = Q.eval (f k)
    have hP : P.eval (f k) = ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart, (f k) ^ (p.largestPart - p.smallestPart + j) := by
      dsimp only [P]
      simp [Polynomial.eval_finsetSum]
    have hQ : Q.eval (f k) = ∑ d ∈ n.divisors, (f k) ^ d := by
      dsimp only [Q]
      simp [Polynomial.eval_finsetSum]
    rw [hP, hQ]
    exact part_imp_entry_4_small hn hnorm
  exact Set.infinite_range_of_injective hf_inj |>.mono (Set.range_subset_iff.mpr hf_mem)

/-- **Lemma 5.1 (`(5.1)`, evaluation form)**: valid for every `a : ℂ`. -/
theorem part_imp_entry_4 {n : ℕ} (hn : 0 < n) (a : ℂ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart, a ^ (p.largestPart - p.smallestPart + j) =
      ∑ d ∈ n.divisors, a ^ d := by
  have hev := congrArg (Polynomial.eval a) (part_imp_entry_4_poly hn)
  simpa [Polynomial.eval_finsetSum] using hev

/-- **Lemma 5.1 (`(5.1)`, rational form)**: for `a ≠ 1`, equals Dixit--Maji Corollary 2.6. -/
theorem part_imp_entry_4_div {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 1) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
        a ^ (p.largestPart - p.smallestPart + 1) *
        ((a ^ p.smallestPart - 1) / (a - 1)) =
      ∑ d ∈ n.divisors, a ^ d := by
  rw [← part_imp_entry_4 hn a]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc]; congr 1
  rw [← geom_sum_eq ha p.smallestPart, Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_add, show p.largestPart - p.smallestPart + 1 + k =
    p.largestPart - p.smallestPart + (1 + k) by omega]

/-! ### Lemmas 5.2 and 5.3: Iterated Operators `opD^[m]` and `opI^[m]` -/

private lemma linear_iterate_smul (T : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (m : ℕ) (c : ℂ)
    (f : Polynomial ℂ) : (T^[m]) (c • f) = c • (T^[m]) f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply']; rw [ih, map_smul]

private lemma linear_iterate_sum {ι : Type*} (T : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (m : ℕ)
    (s : Finset ι) (f : ι → Polynomial ℂ) :
    (T^[m]) (∑ i ∈ s, f i) = ∑ i ∈ s, (T^[m]) (f i) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply']; rw [ih, map_sum]

private lemma opD_iterate_X_pow (k m : ℕ) :
    (opD^[m]) (Polynomial.X ^ k) = ((k : ℂ) ^ m) • Polynomial.X ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, opD_smul, opD_X_pow, smul_smul, pow_succ]

/-- **Lemma 5.2 (`(5.2)`)**: action of `opD^[m]` on `∑ j ∈ Finset.Icc 1 k, X ^ (r + j)`. -/
theorem iter_opD_F0 (k r m : ℕ) :
    (opD^[m]) (∑ j ∈ Finset.Icc 1 k, Polynomial.X ^ (r + j)) =
      ∑ j ∈ Finset.Icc 1 k, ((r + j : ℂ) ^ m) • Polynomial.X ^ (r + j) := by
  rw [linear_iterate_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [opD_iterate_X_pow]; push_cast; rfl

private lemma opI_iterate_X_pow {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (opI^[m]) (Polynomial.X ^ k) = ((k : ℂ)⁻¹ ^ m) • Polynomial.X ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, opI_smul, opI_X_pow hk, smul_smul, pow_succ]

/-- **Lemma 5.3 (`(5.3)`)**: action of `opI^[m]` on `∑ j ∈ Finset.Icc 1 k, X ^ (r + j)`. -/
theorem iter_opI_F0 (k r m : ℕ) :
    (opI^[m]) (∑ j ∈ Finset.Icc 1 k, Polynomial.X ^ (r + j)) =
      ∑ j ∈ Finset.Icc 1 k, ((r + j : ℂ)⁻¹ ^ m) • Polynomial.X ^ (r + j) := by
  rw [linear_iterate_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [opI_iterate_X_pow (by omega)]; push_cast; rfl

/-! ### Theorem 2.4, Bressoud--Subbarao `(1.8)`--`(1.9)`, and Corollary 2.5 -/

/-- **Theorem 2.4 (`(2.5)`)**: one-variable generalization of Bressoud--Subbarao's identity
for every `0 < n`, `m : ℤ`, and `a : ℂ`. -/
theorem theorem_2_4 {n : ℕ} (hn : 0 < n) (m : ℤ) (a : ℂ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart,
          ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ m *
            a ^ (p.largestPart - p.smallestPart + j) =
      ∑ d ∈ n.divisors, (d : ℂ) ^ m * a ^ d := by
  have hsmul (p : n.Partition) :
      (-1 : Polynomial ℂ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            Polynomial.X ^ (p.largestPart - p.smallestPart + j) =
        ((-1 : ℂ) ^ (p.parts.card - 1)) •
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            Polynomial.X ^ (p.largestPart - p.smallestPart + j) := by
    rw [Polynomial.smul_eq_C_mul]; simp
  rcases m with (k | u)
  · cases k with
    | zero => simpa using part_imp_entry_4 hn a
    | succ k =>
      simp only [Int.ofNat_eq_natCast]
      have hpoly := congrArg (fun P : Polynomial ℂ ↦ P.eval a)
        (congrArg (opD^[k + 1]) (part_imp_entry_4_poly hn))
      have hL :
          ((opD^[k + 1]) (∑ p ∈ Nat.Partition.distincts n,
              (-1 : Polynomial ℂ) ^ (p.parts.card - 1) *
                ∑ j ∈ Finset.Icc 1 p.smallestPart,
                  Polynomial.X ^ (p.largestPart - p.smallestPart + j))).eval a =
            ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
              ∑ j ∈ Finset.Icc 1 p.smallestPart,
                ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ ((k + 1 : ℕ) : ℤ) *
                  a ^ (p.largestPart - p.smallestPart + j) := by
        rw [linear_iterate_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hsmul p, linear_iterate_smul, iter_opD_F0, Polynomial.eval_smul, smul_eq_mul,
          Polynomial.eval_finsetSum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zpow_natCast]
        push_cast; rfl
      have hR :
          ((opD^[k + 1]) (∑ d ∈ n.divisors, Polynomial.X ^ d)).eval a =
            ∑ d ∈ n.divisors, (d : ℂ) ^ ((k + 1 : ℕ) : ℤ) * a ^ d := by
        rw [linear_iterate_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [opD_iterate_X_pow, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
          Polynomial.eval_X, zpow_natCast]
      rw [← hL, ← hR]; exact hpoly
  · have hpoly := congrArg (fun P : Polynomial ℂ ↦ P.eval a)
      (congrArg (opI^[u + 1]) (part_imp_entry_4_poly hn))
    have hL :
        ((opI^[u + 1]) (∑ p ∈ Nat.Partition.distincts n,
            (-1 : Polynomial ℂ) ^ (p.parts.card - 1) *
              ∑ j ∈ Finset.Icc 1 p.smallestPart,
                Polynomial.X ^ (p.largestPart - p.smallestPart + j))).eval a =
          ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
            ∑ j ∈ Finset.Icc 1 p.smallestPart,
              ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ (Int.negSucc u) *
                a ^ (p.largestPart - p.smallestPart + j) := by
      rw [linear_iterate_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hsmul p, linear_iterate_smul, iter_opI_F0, Polynomial.eval_smul, smul_eq_mul,
        Polynomial.eval_finsetSum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zpow_negSucc, inv_pow]
      push_cast; rfl
    have hR :
        ((opI^[u + 1]) (∑ d ∈ n.divisors, Polynomial.X ^ d)).eval a =
          ∑ d ∈ n.divisors, (d : ℂ) ^ (Int.negSucc u) * a ^ d := by
      rw [linear_iterate_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      rw [opI_iterate_X_pow hd_pos, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
        Polynomial.eval_X, zpow_negSucc, inv_pow]
    rw [← hL, ← hR]; exact hpoly

/-- **Bressoud--Subbarao identity (`(1.9)`, generalized to all `m : ℤ`)**: obtained from
`theorem_2_4` at `a = 1`. -/
theorem bressoud_subbarao_general {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart, ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ m =
      ∑ d ∈ n.divisors, (d : ℂ) ^ m := by
  simpa using theorem_2_4 hn m 1

/-- **Bressoud--Subbarao identity (`(1.9)`, integer form for `m : ℕ`)**. -/
theorem bressoud_subbarao_general_nat {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart, ((p.largestPart - p.smallestPart + j : ℕ) : ℤ) ^ m =
      ∑ d ∈ n.divisors, (d : ℤ) ^ m := by
  have h := bressoud_subbarao_general hn (m : ℤ)
  simp only [zpow_natCast] at h
  exact Int.cast_injective (α := ℂ) (by push_cast at h ⊢; exact h)

/-- **Bressoud--Subbarao identity (`(1.8)`)**:
`∑_{π ∈ D(n)} (-1)^{#(π) - 1} s(π) = d(n)` for `0 < n`. -/
theorem bressoud_subbarao {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ)) =
      n.divisors.card := by
  have h := bressoud_subbarao_general hn 0
  simp only [zpow_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h
  have hIcc : ∀ k : ℕ, k + 1 - 1 = k := fun k ↦ by omega
  simp_rw [hIcc] at h
  exact Int.cast_injective (α := ℂ) (by push_cast; exact h)

/-- **Corollary 2.5 (`(2.6)`)**: specialization `a = -1` of `theorem_2_4`. -/
theorem corollary_2_5 {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (partitionRank p + (p.smallestPart : ℤ) - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart,
          (-1 : ℂ) ^ j * ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ m =
      ∑ d ∈ n.divisors, (-1 : ℂ) ^ d * (d : ℂ) ^ m := by
  have h := theorem_2_4 hn m (-1)
  have hL :
      (∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart,
            ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ m *
              (-1 : ℂ) ^ (p.largestPart - p.smallestPart + j)) =
        ∑ p ∈ Nat.Partition.distincts n,
          (-1 : ℂ) ^ (partitionRank p + (p.smallestPart : ℤ) - 1) *
            ∑ j ∈ Finset.Icc 1 p.smallestPart,
              (-1 : ℂ) ^ j * ((p.largestPart - p.smallestPart + j : ℕ) : ℂ) ^ m := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard : 1 ≤ p.parts.card := Multiset.card_pos_iff_exists_mem.mpr
      ⟨p.largestPart, Nat.Partition.largestPart_mem_parts hn p⟩
    have hsl : p.smallestPart ≤ p.largestPart := Nat.Partition.smallestPart_le_largestPart p
    have hpow_eq :
        (-1 : ℂ) ^ (p.parts.card - 1) * (-1 : ℂ) ^ (p.largestPart - p.smallestPart + j) =
          (-1 : ℂ) ^ (partitionRank p + (p.smallestPart : ℤ) - 1) * (-1 : ℂ) ^ j := by
      have hne : (-1 : ℂ) ≠ 0 := by norm_num
      rw [← zpow_natCast (-1 : ℂ) (p.parts.card - 1),
        ← zpow_natCast (-1 : ℂ) (p.largestPart - p.smallestPart + j),
        ← zpow_natCast (-1 : ℂ) j, ← zpow_add₀ hne, ← zpow_add₀ hne]
      have hexp :
          (((p.parts.card - 1 : ℕ) : ℤ) + ((p.largestPart - p.smallestPart + j : ℕ) : ℤ)) =
            (partitionRank p + (p.smallestPart : ℤ) - 1 + (j : ℤ)) +
              2 * ((p.parts.card : ℤ) - (p.smallestPart : ℤ)) := by
        rw [partitionRank_apply]; omega
      rw [hexp, zpow_add₀ hne, zpow_mul]; norm_num
    rw [mul_left_comm, hpow_eq]; ring
  rw [← hL, h]
  exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

end Papers.arxiv_2011_07767
