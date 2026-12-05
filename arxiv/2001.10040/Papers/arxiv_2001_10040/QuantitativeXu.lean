module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto,
   "Quantitative results on a Halpern-type proximal point algorithm", arXiv:2001.10040 (v4),
   https://arxiv.org/abs/2001.10040, DOI: https://doi.org/10.1007/s10589-021-00263-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2001_10040.Basic

import PaperLib.Analysis.FormalizedPaper.XuRecurrence
import PaperLib.Analysis.QuantitativeRates.XuLemma
import Mathlib.Analysis.PSeries

/-!
# Quantitative Versions of Xu's Lemma and Strong Convergence of the HPPA

Formalization of Section 3 and Theorem 1.1 of Lauren\c{t}iu Leu\c{s}tean and Pedro Pinto,
*Quantitative results on a Halpern-type proximal point algorithm* (`arXiv:2001.10040v4`):

- **Qualitative equivalences and implications**: equivalence between `(C1)` and `(C2)` on
  $[0, 1)$ (`condC1_iff_condC2`), and implication from `(C0)` and `(C3)` on $(0, 1]$ to `(C1)`
  (`condC1_of_condC0_of_condC3`).
- **Xu's lemma (Lemma 3.1)**: convergence to $0$ of nonnegative sequences satisfying
  $s_{n+1} \le (1 - a_n) s_n + a_n b_n + c_n$ under `(C1)` (`xu02_tendsto_zero_of_condC1`) or
  `(C2)` (`xu02_tendsto_zero_of_condC2`).
- **Quantitative versions of Xu's lemma**: finite-step and tail bounds (`quant_xu02_step_le`,
  `xuDelta`, `quant_xu02_tail_le`), explicit convergence rates under divergence rate `(C1_q)`
  (`xuSigma`, `isRateOfConvergence_xu02_div`) and product convergence rate `(C2_q)`
  (`xuSigmaTilde`, `isRateOfConvergence_xu02_prod`), and zero-error specializations
  (`xuDeltaStar`, `xuSigmaStar`, `xuSigmaStarTilde`, `isRateOfConvergence_xu02_zero_err_div`,
  `isRateOfConvergence_xu02_zero_err_prod`).
- **Strong convergence of the HPPA (Theorem 1.1)**: Boikanyo--Moro\c{s}anu strong convergence of
  `hppaSeq` to `Metric.nearestPointProj (MonotoneOperator.zeroSet A) u`
  (`tendsto_hppaSeq_nearestPointProj`).

## Main declarations

- `condC1_iff_condC2`, `condC1_of_condC0_of_condC3`
- `xu02_tendsto_zero_of_condC1`, `xu02_tendsto_zero_of_condC2`
- `quant_xu02_step_le`, `xuDelta`, `one_le_xuDelta`, `quant_xu02_tail_le`
- `xuSigma`, `isRateOfConvergence_xu02_div`, `xuSigmaTilde`, `isRateOfConvergence_xu02_prod`
- `xuDeltaStar`, `xuSigmaStar`, `xuSigmaStarTilde`, `isRateOfConvergence_xu02_zero_err_div`,
  `isRateOfConvergence_xu02_zero_err_prod`
- `tendsto_hppaSeq_nearestPointProj`

## Source correspondence

- `main.tex` (`arXiv:2001.10040v4`):
  - Section 1, Theorem 1.1: `tendsto_hppaSeq_nearestPointProj`.
  - Section 3:
    - `(C1) ↔ (C2)` and `(C0)+(C3) ⇒ (C1)`: `condC1_iff_condC2`, `condC1_of_condC0_of_condC3`.
    - Lemma 3.1: `xu02_tendsto_zero_of_condC1`, `xu02_tendsto_zero_of_condC2`.
    - Lemma 3.2 (Eq. (16)): `quant_xu02_step_le`.
    - Eq. (17), Lemma 3.3: `xuDelta`, `one_le_xuDelta`, `quant_xu02_tail_le`.
    - Proposition 3.4 (Eq. (18)): `xuSigma`, `isRateOfConvergence_xu02_div`.
    - Proposition 3.5 (Eq. (19)): `xuSigmaTilde`, `isRateOfConvergence_xu02_prod`.
    - Proposition 3.6 (Eq. (20)): `xuDeltaStar`, `xuSigmaStar`, `xuSigmaStarTilde`,
      `isRateOfConvergence_xu02_zero_err_div`, `isRateOfConvergence_xu02_zero_err_prod`.
-/

@[expose] public section

open Filter Finset Set Topology

namespace Papers.arxiv_2001_10040

/-! ### Qualitative Conditions and Xu's Convergence Lemma -/

section QualitativeXu

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - f m := sub_nonneg.mpr (hf₁ m)
    have h2 : 0 ≤ ∑ i ∈ Finset.range m, f i := Finset.sum_nonneg fun i _ ↦ hf₀ i
    have h3 : (1 - ∑ i ∈ Finset.range m, f i) * (1 - f m) ≤
        (∏ i ∈ Finset.range m, (1 - f i)) * (1 - f m) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg h2 (hf₀ m)]

/-- For a sequence $a_n \in [0, 1)$, divergence of the series $\sum_{n=0}^\infty a_n$ is
equivalent to convergence of the infinite product $\prod_{n=0}^\infty (1 - a_n)$ to $0$. -/
theorem condC1_iff_condC2 {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Ico (0 : ℝ) 1) :
    CondC1 a ↔ CondC2 a := by
  constructor
  · intro hC1
    have h1a_nn : ∀ n, 0 ≤ 1 - a n := fun n ↦ sub_nonneg.mpr (ha n).2.le
    have hprod_nn : ∀ n, 0 ≤ ∏ j ∈ Finset.range (n + 1), (1 - a j) := fun n ↦
      Finset.prod_nonneg fun j _ ↦ h1a_nn j
    have hprod_le : ∀ n, ∏ j ∈ Finset.range (n + 1), (1 - a j) ≤
        Real.exp (-∑ j ∈ Finset.range (n + 1), a j) := fun n ↦ by
      have hexp : ∏ j ∈ Finset.range (n + 1), (1 - a j) ≤
          ∏ j ∈ Finset.range (n + 1), Real.exp (-a j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ h1a_nn j) fun j _ ↦ by
          linarith [Real.add_one_le_exp (-a j)]
      refine hexp.trans_eq ?_
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hsum_div : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), a j) atTop atTop :=
      (condC1_iff.mp hC1).comp (tendsto_add_atTop_nat 1)
    have hexp_zero : Tendsto (fun n ↦ Real.exp (-∑ j ∈ Finset.range (n + 1), a j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_div)
    exact condC2_iff.mpr (squeeze_zero hprod_nn hprod_le hexp_zero)
  · intro hC2
    rw [condC1_iff, ← not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ (ha n).1]
    intro hsum
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (1 / 2) (by norm_num)
    have hN' : |∑ i ∈ Finset.range N, a i - ∑' i, a i| < 1 / 2 := hN N le_rfl
    have htail_le : ∀ m : ℕ, ∑ i ∈ Finset.range m, a (N + i) ≤ 1 / 2 := fun m ↦ by
      have htsum : ∑ i ∈ Finset.range (N + m), a i ≤ ∑' i, a i :=
        hsum.sum_le_tsum (Finset.range (N + m)) (fun i _ ↦ (ha i).1)
      have hsplit : ∑ i ∈ Finset.range (N + m), a i =
          ∑ i ∈ Finset.range N, a i + ∑ i ∈ Finset.range m, a (N + i) :=
        Finset.sum_range_add a N m
      linarith [(abs_lt.mp hN').1]
    have hprod_tail : ∀ m : ℕ, 1 / 2 ≤ ∏ i ∈ Finset.range m, (1 - a (N + i)) := fun m ↦ by
      have hbern := one_sub_sum_le_prod_one_sub (f := fun i ↦ a (N + i))
        (fun i ↦ (ha (N + i)).1) (fun i ↦ (ha (N + i)).2.le) m
      linarith [htail_le m]
    set P : ℝ := ∏ j ∈ Finset.range N, (1 - a j)
    have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ sub_pos.mpr (ha j).2
    have hprod_ge : ∀ᶠ n in atTop, P * (1 / 2) ≤ ∏ j ∈ Finset.range (n + 1), (1 - a j) := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hadd : n + 1 = N + (n + 1 - N) := by omega
      rw [hadd, Finset.prod_range_add]
      exact mul_le_mul_of_nonneg_left (hprod_tail (n + 1 - N)) hP_pos.le
    have hle0 : P * (1 / 2) ≤ 0 := ge_of_tendsto (condC2_iff.mp hC2) hprod_ge
    linarith

/-- If $\alpha_n \in (0, 1]$ satisfies $\lim_{n \to \infty} \alpha_n = 0$ and
$\lim_{n \to \infty} |\alpha_{n+1} - \alpha_n| / \alpha_n^2 = 0$, then
$\sum_{n=0}^\infty \alpha_n = \infty$. -/
theorem condC1_of_condC0_of_condC3 {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hC0 : CondC0 α) (hC3 : CondC3 α) : CondC1 α := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp (condC0_iff.mp hC0)).2 (1 / 2)
    (by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp (condC3_iff.mp hC3)).2 1 zero_lt_one)
  set N : ℕ := max N₀ N₁
  have hstep : ∀ n ≥ N, 1 / α (n + 1) - 1 / α n ≤ 2 := fun n hn ↦ by
    have hα_half : α n ≤ 1 / 2 := (hN₀ n ((le_max_left N₀ N₁).trans hn)).le
    have hrat : |α (n + 1) - α n| / (α n) ^ 2 ≤ 1 :=
      (hN₁ n ((le_max_right N₀ N₁).trans hn)).le
    have hα_pos : 0 < α n := (hα n).1
    have hα1_pos : 0 < α (n + 1) := (hα (n + 1)).1
    have hdiff_le : α n - α (n + 1) ≤ (α n) ^ 2 := by
      have h1 : |α (n + 1) - α n| ≤ (α n) ^ 2 := (div_le_one (sq_pos_of_pos hα_pos)).mp hrat
      linarith [neg_le_abs (α (n + 1) - α n)]
    have hlower : (1 / 2) * α n ≤ α (n + 1) := by
      have hsq : (α n) ^ 2 ≤ (1 / 2) * α n := by nlinarith
      linarith
    have hsub : 1 / α (n + 1) - 1 / α n = (α n - α (n + 1)) / (α (n + 1) * α n) := by
      field_simp
    rw [hsub, div_le_iff₀ (mul_pos hα1_pos hα_pos)]
    nlinarith
  have hinv_bound : ∀ m : ℕ, 1 / α (N + m) ≤ 1 / α N + 2 * (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hstep (N + m) (Nat.le_add_right N m)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / α N)
  have hlower_seq : ∀ m : ℕ, (1 / 2 : ℝ) * (((m + K + 1 : ℕ) : ℝ)⁻¹) ≤ α (m + N) := fun m ↦ by
    have hinv_le : 1 / α (m + N) ≤ 2 * (((m + K + 1 : ℕ) : ℝ)) := by
      rw [Nat.add_comm m N]
      have hm := hinv_bound m
      push_cast at hm ⊢
      linarith
    have hm_pos : (0 : ℝ) < α (m + N) := (hα (m + N)).1
    rw [one_div] at hinv_le
    have h1 : (2 * ((m + K + 1 : ℕ) : ℝ))⁻¹ ≤ α (m + N) :=
      inv_le_of_inv_le₀ hm_pos hinv_le
    refine h1.trans_eq' ?_
    rw [mul_inv, one_div]
  rw [condC1_iff, ← not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ (hα n).1.le]
  intro hsum
  have hsum_shift : Summable (fun m ↦ α (m + N)) := (summable_nat_add_iff N).mpr hsum
  have hsum_half : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * (((m + (K + 1) : ℕ) : ℝ)⁻¹)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ by simpa only [Nat.add_assoc] using hlower_seq m) hsum_shift
  have hsum_tail : Summable (fun m : ℕ ↦ (((m + (K + 1) : ℕ) : ℝ)⁻¹)) := by
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using
      hsum_half.mul_left 2
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (K + 1)).mp hsum_tail)

/-- Convergence criterion of Xu: if $a_n \in [0, 1]$, $c_n \ge 0$, $s_n \ge 0$,
$s_{n+1} \le (1 - a_n) s_n + a_n b_n + c_n$, $\sum_{n=0}^\infty a_n = \infty$,
$\limsup_{n \to \infty} b_n \le 0$ (with $(b_n)$ bounded above), and $\sum_{n=0}^\infty c_n$
converges, then $\lim_{n \to \infty} s_n = 0$. -/
theorem xu02_tendsto_zero_of_condC1 {a b c s : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n) (hs : ∀ n, 0 ≤ s n)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n)
    (ha_div : CondC1 a) (hb_bdd : IsBoundedUnder (· ≤ ·) atTop b)
    (hb_ls : limsup b atTop ≤ 0) (hc_sum : Summable c) :
    Tendsto s atTop (𝓝 0) :=
  xu_tendsto_zero_of_summable_add
    (Eventually.of_forall hs) (Eventually.of_forall fun n ↦ (ha n).1)
    (Eventually.of_forall fun n ↦ (ha n).2) (Eventually.of_forall hrec)
    (condC1_iff.mp ha_div)
    (fun _ hδ ↦ (eventually_lt_of_limsup_lt (hb_ls.trans_lt hδ) hb_bdd).mono fun _ h ↦ h.le)
    (Eventually.of_forall hc) hc_sum

/-- Product-form convergence criterion of Xu: if $a_n \in [0, 1)$, $c_n \ge 0$, $s_n \ge 0$,
$s_{n+1} \le (1 - a_n) s_n + a_n b_n + c_n$, $\prod_{n=0}^\infty (1 - a_n) = 0$,
$\limsup_{n \to \infty} b_n \le 0$ (with $(b_n)$ bounded above), and $\sum_{n=0}^\infty c_n$
converges, then $\lim_{n \to \infty} s_n = 0$. -/
theorem xu02_tendsto_zero_of_condC2 {a b c s : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Set.Ico (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n) (hs : ∀ n, 0 ≤ s n)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n)
    (ha_prod : CondC2 a) (hb_bdd : IsBoundedUnder (· ≤ ·) atTop b)
    (hb_ls : limsup b atTop ≤ 0) (hc_sum : Summable c) :
    Tendsto s atTop (𝓝 0) :=
  xu02_tendsto_zero_of_condC1 (fun n ↦ ⟨(ha n).1, (ha n).2.le⟩) hc hs hrec
    ((condC1_iff_condC2 ha).mpr ha_prod) hb_bdd hb_ls hc_sum

end QualitativeXu

/-! ### Quantitative Bounds for Xu's Recurrence -/

section QuantitativeXuBounds

/-- Iterated step bound for the recurrence $s_{n+1} \le (1 - a_n) s_n + a_n b_n + c_n$ when
$b_k \le (p + 1)^{-1}$ for all $k \ge N$. -/
theorem quant_xu02_step_le {a b c s : ℕ → ℝ} {N p n : ℕ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n)
    (hb : ∀ n ≥ N, b n ≤ 1 / ((p : ℝ) + 1)) (hn : N ≤ n) (m : ℕ) :
    s (n + m + 1) ≤
      (∏ i ∈ Finset.Icc n (n + m), (1 - a i)) * s n +
        (1 - ∏ i ∈ Finset.Icc n (n + m), (1 - a i)) * (1 / ((p : ℝ) + 1)) +
        ∑ i ∈ Finset.Icc n (n + m), c i := by
  induction m with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton]
    have hbn := mul_le_mul_of_nonneg_left (hb n hn) (ha n).1
    linarith [hrec n]
  | succ m ih =>
    have hIcc : Finset.Icc n (n + (m + 1)) = insert (n + m + 1) (Finset.Icc n (n + m)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + m + 1 ∉ Finset.Icc n (n + m) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot, Finset.sum_insert hnot]
    set A : ℝ := ∏ i ∈ Finset.Icc n (n + m), (1 - a i)
    have h1a_nn : 0 ≤ 1 - a (n + m + 1) := sub_nonneg.mpr (ha (n + m + 1)).2
    have h1a_le : 1 - a (n + m + 1) ≤ 1 := sub_le_self _ (ha (n + m + 1)).1
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc n (n + m), c i :=
      Finset.sum_nonneg fun i _ ↦ hc i
    have hstep1 : s (n + (m + 1) + 1) ≤
        (1 - a (n + m + 1)) * s (n + m + 1) +
          a (n + m + 1) * b (n + m + 1) + c (n + m + 1) := by
      simpa only [Nat.add_assoc] using hrec (n + m + 1)
    have hstep2 : (1 - a (n + m + 1)) * s (n + m + 1) ≤
        (1 - a (n + m + 1)) *
          (A * s n + (1 - A) * (1 / ((p : ℝ) + 1)) + ∑ i ∈ Finset.Icc n (n + m), c i) :=
      mul_le_mul_of_nonneg_left ih h1a_nn
    have hstep3 : a (n + m + 1) * b (n + m + 1) ≤ a (n + m + 1) * (1 / ((p : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hb (n + m + 1) (by omega)) (ha (n + m + 1)).1
    have hsum_mul : (1 - a (n + m + 1)) * ∑ i ∈ Finset.Icc n (n + m), c i ≤
        ∑ i ∈ Finset.Icc n (n + m), c i :=
      mul_le_of_le_one_left hsum_nn h1a_le
    have hid : (1 - a (n + m + 1)) * (A * s n + (1 - A) * (1 / ((p : ℝ) + 1))) +
          a (n + m + 1) * (1 / ((p : ℝ) + 1)) =
        (1 - a (n + m + 1)) * A * s n +
          (1 - (1 - a (n + m + 1)) * A) * (1 / ((p : ℝ) + 1)) := by ring
    linarith

/-- Threshold index $\delta(k) = \max\{\psi(3k + 2), \chi(3k + 2) + 1\}$ used in the
quantitative tail estimate for Xu's recurrence. -/
def xuDelta (ψ χ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (ψ (3 * k + 2)) (χ (3 * k + 2) + 1)

/-- Definitional equality for `xuDelta`. -/
theorem xuDelta_def (ψ χ : ℕ → ℕ) :
    xuDelta ψ χ = fun k ↦ max (ψ (3 * k + 2)) (χ (3 * k + 2) + 1) :=
  rfl

/-- Pointwise evaluation formula for `xuDelta`. -/
@[simp, grind =]
theorem xuDelta_apply (ψ χ : ℕ → ℕ) (k : ℕ) :
    xuDelta ψ χ k = max (ψ (3 * k + 2)) (χ (3 * k + 2) + 1) :=
  rfl

/-- `xuDelta ψ χ k` is always at least `1`. -/
theorem one_le_xuDelta (ψ χ : ℕ → ℕ) (k : ℕ) : 1 ≤ xuDelta ψ χ k :=
  le_max_of_le_right (Nat.le_add_left 1 _)

/-- Quantitative tail estimate for Xu's recurrence: for every $k, m \in \mathbb{N}$ and
$n \ge \delta(k)$,
$s_{n+m+1} \le M \prod_{i=n}^{n+m} (1 - a_i) + \frac{2}{3(k + 1)}$. -/
theorem quant_xu02_tail_le {a b c s : ℕ → ℝ} {M : ℕ} {ψ χ : ℕ → ℕ} {k n : ℕ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n)
    (hsM : ∀ n, s n ≤ (M : ℝ)) (hψ : ∀ k n, ψ k ≤ n → b n ≤ 1 / ((k : ℝ) + 1))
    (hχ : IsSeriesCauchyModulus c χ) (hn : xuDelta ψ χ k ≤ n) (m : ℕ) :
    s (n + m + 1) ≤
      (M : ℝ) * (∏ i ∈ Finset.Icc n (n + m), (1 - a i)) + 2 / (3 * ((k : ℝ) + 1)) := by
  have hstep := quant_xu02_step_le ha hc hrec (hψ (3 * k + 2))
    (le_trans (le_max_left _ _) hn) m
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc n (n + m), (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hterm1 : (∏ i ∈ Finset.Icc n (n + m), (1 - a i)) * s n ≤
      (M : ℝ) * (∏ i ∈ Finset.Icc n (n + m), (1 - a i)) := by
    rw [mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left (hsM n) hprod_nn
  have h1prod_le : 1 - ∏ i ∈ Finset.Icc n (n + m), (1 - a i) ≤ 1 := by linarith
  have hterm2 : (1 - ∏ i ∈ Finset.Icc n (n + m), (1 - a i)) * (1 / (((3 * k + 2 : ℕ) : ℝ) + 1)) ≤
      1 / (3 * ((k : ℝ) + 1)) := by
    have hcast : 1 / (((3 * k + 2 : ℕ) : ℝ) + 1) = 1 / (3 * ((k : ℝ) + 1)) := by
      push_cast; ring
    rw [hcast]
    exact mul_le_of_le_one_left (by positivity) h1prod_le
  have htail_c : ∑ i ∈ Finset.Icc n (n + m), c i ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have hχ_le : χ (3 * k + 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
    set r : ℕ := n + m - χ (3 * k + 2)
    have hsub : Finset.Icc n (n + m) ⊆
        Finset.Icc (χ (3 * k + 2) + 1) (χ (3 * k + 2) + r) := by
      intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    have hsum_le : ∑ i ∈ Finset.Icc n (n + m), c i ≤
        ∑ i ∈ Finset.Icc (χ (3 * k + 2) + 1) (χ (3 * k + 2) + r), c i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hc i
    have hmod := sum_Icc_le_of_isSeriesCauchyModulus hc hχ (k := 3 * k + 2)
      (n := χ (3 * k + 2)) le_rfl r
    have hcast : 1 / (((3 * k + 2 : ℕ) : ℝ) + 1) = 1 / (3 * ((k : ℝ) + 1)) := by
      push_cast; ring
    exact hsum_le.trans (hmod.trans_eq hcast)
  have hsum2 : 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) = 2 / (3 * ((k : ℝ) + 1)) := by
    ring
  linarith

/-- Explicit convergence rate
$\Sigma(k) = \theta(\delta(k) + \lceil \ln(3 M (k + 1)) \rceil) + 1$
for Xu's recurrence under divergence rate $\theta$ of $\sum a_n$. -/
noncomputable def xuSigma (M : ℕ) (θ ψ χ : ℕ → ℕ) (k : ℕ) : ℕ :=
  θ (xuDelta ψ χ k + Nat.ceil (Real.log (3 * (M : ℝ) * ((k : ℝ) + 1)))) + 1

/-- Definitional equality for `xuSigma`. -/
theorem xuSigma_def (M : ℕ) (θ ψ χ : ℕ → ℕ) :
    xuSigma M θ ψ χ =
      fun k ↦ θ (xuDelta ψ χ k + Nat.ceil (Real.log (3 * (M : ℝ) * ((k : ℝ) + 1)))) + 1 :=
  rfl

/-- Pointwise evaluation formula for `xuSigma`. -/
@[simp, grind =]
theorem xuSigma_apply (M : ℕ) (θ ψ χ : ℕ → ℕ) (k : ℕ) :
    xuSigma M θ ψ χ k =
      θ (xuDelta ψ χ k + Nat.ceil (Real.log (3 * (M : ℝ) * ((k : ℝ) + 1)))) + 1 :=
  rfl

/-- Quantitative convergence rate `xuSigma M θ ψ χ` for `s_n → 0` under a rate of divergence
$\theta$ of $\sum_{n=0}^\infty a_n$. -/
theorem isRateOfConvergence_xu02_div {a b c s : ℕ → ℝ} {M : ℕ} {θ ψ χ : ℕ → ℕ}
    (hM : 1 ≤ M) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n)
    (hs₀ : ∀ n, 0 ≤ s n) (hsM : ∀ n, s n ≤ (M : ℝ))
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n)
    (hψ : ∀ k n, ψ k ≤ n → b n ≤ 1 / ((k : ℝ) + 1))
    (hχ : IsSeriesCauchyModulus c χ) (hθ : IsRateOfDivergence a θ) :
    IsRateOfConvergence s 0 (xuSigma M θ ψ χ) := by
  intro k n hn
  rw [xuSigma_apply] at hn
  set N : ℕ := xuDelta ψ χ k
  set C : ℕ := Nat.ceil (Real.log (3 * (M : ℝ) * ((k : ℝ) + 1)))
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have harg : (1 : ℝ) < 3 * (M : ℝ) * ((k : ℝ) + 1) := by nlinarith
  have hC_pos : 1 ≤ C := Nat.one_le_ceil_iff.mpr (Real.log_pos harg)
  have hθ_ge : N + C - 1 ≤ θ (N + C) := hθ.sub_one_le ha (N + C)
  have hN1_le_n : N + 1 ≤ n := by omega
  set m : ℕ := n - N - 1
  have hn_eq : N + m + 1 = n := by omega
  have htail := quant_xu02_tail_le ha hc hrec hsM hψ hχ (le_rfl : xuDelta ψ χ k ≤ N) m
  rw [hn_eq] at htail
  have hprod_exp : ∏ i ∈ Finset.Icc N (N + m), (1 - a i) ≤
      Real.exp (-∑ i ∈ Finset.Icc N (N + m), a i) := by
    have hexp : ∏ i ∈ Finset.Icc N (N + m), (1 - a i) ≤
        ∏ i ∈ Finset.Icc N (N + m), Real.exp (-a i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (ha i).2) fun i _ ↦ by
        linarith [Real.add_one_le_exp (-a i)]
    refine hexp.trans_eq ?_
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hIcc_eq : Finset.Icc N (N + m) = Finset.Ico N n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hprefix_le : ∑ i ∈ Finset.range N, a i ≤ (N : ℝ) := by
    calc ∑ i ∈ Finset.range N, a i ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (ha i).2
      _ = (N : ℝ) := by simp
  have hsplit : ∑ i ∈ Finset.range N, a i + ∑ i ∈ Finset.Ico N n, a i =
      ∑ i ∈ Finset.range n, a i :=
    Finset.sum_range_add_sum_Ico a (by omega : N ≤ n)
  have hsum_θ : (N : ℝ) + (C : ℝ) ≤ ∑ i ∈ Finset.range n, a i := by
    have h1 := hθ (N + C)
    rw [Nat.cast_add] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      fun i _ _ ↦ (ha i).1)
  have hlog_le : Real.log (3 * (M : ℝ) * ((k : ℝ) + 1)) ≤ ∑ i ∈ Finset.Icc N (N + m), a i := by
    rw [hIcc_eq]
    have hC_ge : Real.log (3 * (M : ℝ) * ((k : ℝ) + 1)) ≤ (C : ℝ) := Nat.le_ceil _
    linarith
  have hexp_le : Real.exp (-∑ i ∈ Finset.Icc N (N + m), a i) ≤
      1 / (3 * (M : ℝ) * ((k : ℝ) + 1)) := by
    calc Real.exp (-∑ i ∈ Finset.Icc N (N + m), a i)
        ≤ Real.exp (-Real.log (3 * (M : ℝ) * ((k : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = 1 / (3 * (M : ℝ) * ((k : ℝ) + 1)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hM_mul : (M : ℝ) * (∏ i ∈ Finset.Icc N (N + m), (1 - a i)) ≤
      1 / (3 * ((k : ℝ) + 1)) := by
    calc (M : ℝ) * (∏ i ∈ Finset.Icc N (N + m), (1 - a i))
        ≤ (M : ℝ) * (1 / (3 * (M : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hprod_exp.trans hexp_le) (Nat.cast_nonneg M)
      _ = 1 / (3 * ((k : ℝ) + 1)) := by
          have hM_ne : (M : ℝ) ≠ 0 := by positivity
          field_simp
  have hsn : s n ≤ 1 / ((k : ℝ) + 1) := by
    have hsum : 1 / (3 * ((k : ℝ) + 1)) + 2 / (3 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  exact hsn

/-- Explicit convergence rate
$\widetilde{\Sigma}(k) = \max\{\theta(3 M \delta_0(k)(k + 1) - 1), \delta(k)\} + 1$
for Xu's recurrence under product convergence rate $\theta$ of $\prod (1 - a_n)$. -/
def xuSigmaTilde (M : ℕ) (θ ψ χ δ₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (θ (3 * M * δ₀ k * (k + 1) - 1)) (xuDelta ψ χ k) + 1

/-- Definitional equality for `xuSigmaTilde`. -/
theorem xuSigmaTilde_def (M : ℕ) (θ ψ χ δ₀ : ℕ → ℕ) :
    xuSigmaTilde M θ ψ χ δ₀ =
      fun k ↦ max (θ (3 * M * δ₀ k * (k + 1) - 1)) (xuDelta ψ χ k) + 1 :=
  rfl

/-- Pointwise evaluation formula for `xuSigmaTilde`. -/
@[simp, grind =]
theorem xuSigmaTilde_apply (M : ℕ) (θ ψ χ δ₀ : ℕ → ℕ) (k : ℕ) :
    xuSigmaTilde M θ ψ χ δ₀ k =
      max (θ (3 * M * δ₀ k * (k + 1) - 1)) (xuDelta ψ χ k) + 1 :=
  rfl

/-- Quantitative convergence rate `xuSigmaTilde M θ ψ χ δ₀` for `s_n → 0` under a rate of
convergence to $0$ of $\prod_{j=0}^n (1 - a_j)$ and positive lower bounds
$(\delta_0(k))^{-1} \le \prod_{j < \delta(k)} (1 - a_j)$. -/
theorem isRateOfConvergence_xu02_prod {a b c s : ℕ → ℝ} {M : ℕ} {θ ψ χ δ₀ : ℕ → ℕ}
    (hM : 1 ≤ M) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ n, 0 ≤ c n)
    (hs₀ : ∀ n, 0 ≤ s n) (hsM : ∀ n, s n ≤ (M : ℝ))
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n + c n)
    (hψ : ∀ k n, ψ k ≤ n → b n ≤ 1 / ((k : ℝ) + 1))
    (hχ : IsSeriesCauchyModulus c χ) (hθ : IsRateOfProdZero a θ)
    (hδ₀_pos : ∀ k, 1 ≤ δ₀ k)
    (hδ₀ : ∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (xuDelta ψ χ k), (1 - a j)) :
    IsRateOfConvergence s 0 (xuSigmaTilde M θ ψ χ δ₀) := by
  intro k n hn
  rw [xuSigmaTilde_apply] at hn
  set N : ℕ := xuDelta ψ χ k
  have hN1_le_n : N + 1 ≤ n := le_trans (Nat.add_le_add_right (le_max_right _ _) 1) hn
  have hθ_le : θ (3 * M * δ₀ k * (k + 1) - 1) ≤ n - 1 := by omega
  set m : ℕ := n - N - 1
  have hn_eq : N + m + 1 = n := by omega
  have htail := quant_xu02_tail_le ha hc hrec hsM hψ hχ (le_rfl : xuDelta ψ χ k ≤ N) m
  rw [hn_eq] at htail
  have hIcc_eq : Finset.Icc N (N + m) = Finset.Ico N n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hprod_split : ∏ j ∈ Finset.range n, (1 - a j) =
      (∏ j ∈ Finset.range N, (1 - a j)) * (∏ i ∈ Finset.Ico N n, (1 - a i)) :=
    (Finset.prod_range_mul_prod_Ico (fun j ↦ 1 - a j) (by omega : N ≤ n)).symm
  have hprod_Ico_nn : 0 ≤ ∏ i ∈ Finset.Ico N n, (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hδ_pos : (0 : ℝ) < (δ₀ k : ℝ) := by exact_mod_cast hδ₀_pos k
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hprod_n : ∏ j ∈ Finset.range n, (1 - a j) ≤
      1 / (3 * (M : ℝ) * (δ₀ k : ℝ) * ((k : ℝ) + 1)) := by
    have hn_succ : (n - 1) + 1 = n := by omega
    have hP := hθ.prod_le_of_le_one (fun j ↦ (ha j).2) hθ_le
    rw [hn_succ] at hP
    have hpos_idx : 1 ≤ 3 * M * δ₀ k * (k + 1) :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hM) (hδ₀_pos k))
        (Nat.succ_pos k))
    have hcast : (((3 * M * δ₀ k * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        3 * (M : ℝ) * (δ₀ k : ℝ) * ((k : ℝ) + 1) := by
      have heq : 3 * M * δ₀ k * (k + 1) - 1 + 1 = 3 * M * δ₀ k * (k + 1) :=
        Nat.sub_add_cancel hpos_idx
      exact_mod_cast heq
    rwa [hcast] at hP
  have hmul_tail : (1 / (δ₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, (1 - a i)) ≤
      1 / (3 * (M : ℝ) * (δ₀ k : ℝ) * ((k : ℝ) + 1)) := by
    calc (1 / (δ₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, (1 - a i))
        ≤ (∏ j ∈ Finset.range N, (1 - a j)) * (∏ i ∈ Finset.Ico N n, (1 - a i)) :=
          mul_le_mul_of_nonneg_right (hδ₀ k) hprod_Ico_nn
      _ = ∏ j ∈ Finset.range n, (1 - a j) := hprod_split.symm
      _ ≤ 1 / (3 * (M : ℝ) * (δ₀ k : ℝ) * ((k : ℝ) + 1)) := hprod_n
  have hM_mul : (M : ℝ) * (∏ i ∈ Finset.Icc N (N + m), (1 - a i)) ≤
      1 / (3 * ((k : ℝ) + 1)) := by
    rw [hIcc_eq]
    have h1 := mul_le_mul_of_nonneg_left hmul_tail (mul_pos hM_pos hδ_pos).le
    have hlhs : (M : ℝ) * (δ₀ k : ℝ) * ((1 / (δ₀ k : ℝ)) *
        (∏ i ∈ Finset.Ico N n, (1 - a i))) =
        (M : ℝ) * (∏ i ∈ Finset.Ico N n, (1 - a i)) := by
      field_simp
    have hrhs : (M : ℝ) * (δ₀ k : ℝ) * (1 / (3 * (M : ℝ) * (δ₀ k : ℝ) * ((k : ℝ) + 1))) =
        1 / (3 * ((k : ℝ) + 1)) := by
      field_simp
    linarith
  have hsn : s n ≤ 1 / ((k : ℝ) + 1) := by
    have hsum : 1 / (3 * ((k : ℝ) + 1)) + 2 / (3 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  exact hsn

/-- Threshold index $\delta^*(k) = \psi^*(2k + 1)$ for the zero-error Xu recurrence
$s_{n+1} \le (1 - a_n) s_n + a_n b_n$. -/
def xuDeltaStar (ψStar : ℕ → ℕ) (k : ℕ) : ℕ :=
  ψStar (2 * k + 1)

/-- Definitional equality for `xuDeltaStar`. -/
theorem xuDeltaStar_def (ψStar : ℕ → ℕ) :
    xuDeltaStar ψStar = fun k ↦ ψStar (2 * k + 1) :=
  rfl

/-- Pointwise evaluation formula for `xuDeltaStar`. -/
@[simp, grind =]
theorem xuDeltaStar_apply (ψStar : ℕ → ℕ) (k : ℕ) :
    xuDeltaStar ψStar k = ψStar (2 * k + 1) :=
  rfl

/-- Explicit convergence rate
$\Sigma^*(k) = \theta(\delta^*(k) + \lceil \ln(2 M (k + 1)) \rceil) + 1$
for the zero-error Xu recurrence under divergence rate $\theta$ of $\sum a_n$. -/
noncomputable def xuSigmaStar (M : ℕ) (θ ψStar : ℕ → ℕ) (k : ℕ) : ℕ :=
  θ (xuDeltaStar ψStar k + Nat.ceil (Real.log (2 * (M : ℝ) * ((k : ℝ) + 1)))) + 1

/-- Definitional equality for `xuSigmaStar`. -/
theorem xuSigmaStar_def (M : ℕ) (θ ψStar : ℕ → ℕ) :
    xuSigmaStar M θ ψStar =
      fun k ↦ θ (xuDeltaStar ψStar k + Nat.ceil (Real.log (2 * (M : ℝ) * ((k : ℝ) + 1)))) + 1 :=
  rfl

/-- Pointwise evaluation formula for `xuSigmaStar`. -/
@[simp, grind =]
theorem xuSigmaStar_apply (M : ℕ) (θ ψStar : ℕ → ℕ) (k : ℕ) :
    xuSigmaStar M θ ψStar k =
      θ (xuDeltaStar ψStar k + Nat.ceil (Real.log (2 * (M : ℝ) * ((k : ℝ) + 1)))) + 1 :=
  rfl

/-- Explicit convergence rate
$\widetilde{\Sigma^*}(k) = \max\{\theta(2 M \delta^*_0(k)(k + 1) - 1), \delta^*(k)\} + 1$
for the zero-error Xu recurrence under product convergence rate $\theta$ of $\prod (1 - a_n)$. -/
def xuSigmaStarTilde (M : ℕ) (θ ψStar δStar₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (θ (2 * M * δStar₀ k * (k + 1) - 1)) (xuDeltaStar ψStar k) + 1

/-- Definitional equality for `xuSigmaStarTilde`. -/
theorem xuSigmaStarTilde_def (M : ℕ) (θ ψStar δStar₀ : ℕ → ℕ) :
    xuSigmaStarTilde M θ ψStar δStar₀ =
      fun k ↦ max (θ (2 * M * δStar₀ k * (k + 1) - 1)) (xuDeltaStar ψStar k) + 1 :=
  rfl

/-- Pointwise evaluation formula for `xuSigmaStarTilde`. -/
@[simp, grind =]
theorem xuSigmaStarTilde_apply (M : ℕ) (θ ψStar δStar₀ : ℕ → ℕ) (k : ℕ) :
    xuSigmaStarTilde M θ ψStar δStar₀ k =
      max (θ (2 * M * δStar₀ k * (k + 1) - 1)) (xuDeltaStar ψStar k) + 1 :=
  rfl

/-- Quantitative convergence rate `xuSigmaStar M θ ψStar` for the zero-error Xu recurrence
$s_{n+1} \le (1 - a_n) s_n + a_n b_n$ under divergence rate $\theta$ of $\sum_{n=0}^\infty a_n$.
-/
theorem isRateOfConvergence_xu02_zero_err_div {a b s : ℕ → ℝ} {M : ℕ} {θ ψStar : ℕ → ℕ}
    (hM : 1 ≤ M) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hs₀ : ∀ n, 0 ≤ s n)
    (hsM : ∀ n, s n ≤ (M : ℝ)) (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n)
    (hψ : ∀ p n, ψStar p ≤ n → b n ≤ 1 / ((p : ℝ) + 1))
    (hθ : IsRateOfDivergence a θ) :
    IsRateOfConvergence s 0 (xuSigmaStar M θ ψStar) :=
  isRateOfConvergence_xu_mul hM ha hs₀ hsM hθ hrec hψ

/-- Quantitative convergence rate `xuSigmaStarTilde M θ ψStar δStar₀` for the zero-error Xu
recurrence $s_{n+1} \le (1 - a_n) s_n + a_n b_n$ under product convergence rate $\theta$ of
$\prod_{j=0}^n (1 - a_j)$ and positive lower bounds
$(\delta^*_0(k))^{-1} \le \prod_{j < \delta^*(k)} (1 - a_j)$. -/
theorem isRateOfConvergence_xu02_zero_err_prod {a b s : ℕ → ℝ} {M : ℕ}
    {θ ψStar δStar₀ : ℕ → ℕ}
    (hM : 1 ≤ M) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hs₀ : ∀ n, 0 ≤ s n)
    (hsM : ∀ n, s n ≤ (M : ℝ)) (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + a n * b n)
    (hψ : ∀ p n, ψStar p ≤ n → b n ≤ 1 / ((p : ℝ) + 1))
    (hθ : IsRateOfProdZero a θ) (hδ₀_pos : ∀ k, 1 ≤ δStar₀ k)
    (hδ₀ : ∀ k, 1 / (δStar₀ k : ℝ) ≤ ∏ j ∈ Finset.range (xuDeltaStar ψStar k), (1 - a j)) :
    IsRateOfConvergence s 0 (xuSigmaStarTilde M θ ψStar δStar₀) := by
  intro k n hn
  rw [xuSigmaStarTilde_apply] at hn
  set N : ℕ := xuDeltaStar ψStar k
  have hN1_le_n : N + 1 ≤ n := le_trans (Nat.add_le_add_right (le_max_right _ _) 1) hn
  have hθ_le : θ (2 * M * δStar₀ k * (k + 1) - 1) ≤ n - 1 := by omega
  set m : ℕ := n - N - 1
  have hn_eq : N + m + 1 = n := by omega
  have hstep := quant_xu02_step_le (c := fun _ ↦ 0) (p := 2 * k + 1) (N := N) (n := N)
    ha (fun _ ↦ le_rfl) (fun l ↦ by simpa only [add_zero] using hrec l)
    (hψ (2 * k + 1)) le_rfl m
  rw [hn_eq, Finset.sum_const_zero, add_zero] at hstep
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc N (N + m), (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hterm1 : (∏ i ∈ Finset.Icc N (N + m), (1 - a i)) * s N ≤
      (M : ℝ) * (∏ i ∈ Finset.Icc N (N + m), (1 - a i)) := by
    rw [mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left (hsM N) hprod_nn
  have h1prod_le : 1 - ∏ i ∈ Finset.Icc N (N + m), (1 - a i) ≤ 1 := by linarith
  have hterm2 : (1 - ∏ i ∈ Finset.Icc N (N + m), (1 - a i)) * (1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) ≤
      1 / (2 * ((k : ℝ) + 1)) := by
    have hcast : 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) = 1 / (2 * ((k : ℝ) + 1)) := by
      push_cast; ring
    rw [hcast]
    exact mul_le_of_le_one_left (by positivity) h1prod_le
  have hIcc_eq : Finset.Icc N (N + m) = Finset.Ico N n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hprod_split : ∏ j ∈ Finset.range n, (1 - a j) =
      (∏ j ∈ Finset.range N, (1 - a j)) * (∏ i ∈ Finset.Ico N n, (1 - a i)) :=
    (Finset.prod_range_mul_prod_Ico (fun j ↦ 1 - a j) (by omega : N ≤ n)).symm
  have hprod_Ico_nn : 0 ≤ ∏ i ∈ Finset.Ico N n, (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hδ_pos : (0 : ℝ) < (δStar₀ k : ℝ) := by exact_mod_cast hδ₀_pos k
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hprod_n : ∏ j ∈ Finset.range n, (1 - a j) ≤
      1 / (2 * (M : ℝ) * (δStar₀ k : ℝ) * ((k : ℝ) + 1)) := by
    have hn_succ : (n - 1) + 1 = n := by omega
    have hP := hθ.prod_le_of_le_one (fun j ↦ (ha j).2) hθ_le
    rw [hn_succ] at hP
    have hpos_idx : 1 ≤ 2 * M * δStar₀ k * (k + 1) :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hM) (hδ₀_pos k))
        (Nat.succ_pos k))
    have hcast : (((2 * M * δStar₀ k * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        2 * (M : ℝ) * (δStar₀ k : ℝ) * ((k : ℝ) + 1) := by
      have heq : 2 * M * δStar₀ k * (k + 1) - 1 + 1 = 2 * M * δStar₀ k * (k + 1) :=
        Nat.sub_add_cancel hpos_idx
      exact_mod_cast heq
    rwa [hcast] at hP
  have hmul_tail : (1 / (δStar₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, (1 - a i)) ≤
      1 / (2 * (M : ℝ) * (δStar₀ k : ℝ) * ((k : ℝ) + 1)) := by
    calc (1 / (δStar₀ k : ℝ)) * (∏ i ∈ Finset.Ico N n, (1 - a i))
        ≤ (∏ j ∈ Finset.range N, (1 - a j)) * (∏ i ∈ Finset.Ico N n, (1 - a i)) :=
          mul_le_mul_of_nonneg_right (hδ₀ k) hprod_Ico_nn
      _ = ∏ j ∈ Finset.range n, (1 - a j) := hprod_split.symm
      _ ≤ 1 / (2 * (M : ℝ) * (δStar₀ k : ℝ) * ((k : ℝ) + 1)) := hprod_n
  have hM_mul : (M : ℝ) * (∏ i ∈ Finset.Icc N (N + m), (1 - a i)) ≤
      1 / (2 * ((k : ℝ) + 1)) := by
    rw [hIcc_eq]
    have h1 := mul_le_mul_of_nonneg_left hmul_tail (mul_pos hM_pos hδ_pos).le
    have hlhs : (M : ℝ) * (δStar₀ k : ℝ) * ((1 / (δStar₀ k : ℝ)) *
        (∏ i ∈ Finset.Ico N n, (1 - a i))) =
        (M : ℝ) * (∏ i ∈ Finset.Ico N n, (1 - a i)) := by
      field_simp
    have hrhs : (M : ℝ) * (δStar₀ k : ℝ) *
        (1 / (2 * (M : ℝ) * (δStar₀ k : ℝ) * ((k : ℝ) + 1))) =
        1 / (2 * ((k : ℝ) + 1)) := by
      field_simp
    linarith
  have hsn : s n ≤ 1 / ((k : ℝ) + 1) := by
    have hsum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  exact hsn

end QuantitativeXuBounds

/-! ### Strong Convergence of the HPPA -/

section MainTheorem

/-- Strong convergence of the Halpern-type proximal point algorithm (Boikanyo--Moro\c{s}anu):
under `(C0)`, `(C3)`, `(C4)`, `(C1)` or `(C2)`, and `(C5)` or `(C6)`, the sequence `hppaSeq`
converges strongly to $P_{\mathrm{zer}(A)}(u)$. -/
theorem tendsto_hppaSeq_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hC0 : CondC0 α)
    (hC3 : CondC3 α) (hC4 : CondC4 β β₀) (hC12 : CondC1 α ∨ CondC2 α)
    (hC56 : CondC5 e ∨ CondC6 e α) :
    Tendsto (hppaSeq A u x₀ α β e) atTop
      (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet A) u)) := by
  have hC1 : CondC1 α := by
    rcases hC12 with hC1 | _hC2
    · exact hC1
    · exact condC1_of_condC0_of_condC3 hα hC0 hC3
  have ⟨p, hp⟩ := hzer
  have hβ₀ : 0 < β₀ := (condC4_iff.mp hC4).1
  have hβ_lim : Tendsto β atTop (𝓝 β₀) := (condC4_iff.mp hC4).2
  set x : ℕ → H := hppaSeq A u x₀ α β e
  set z : ℕ → H := zSeq A u β₀ α
  set C : ℝ := 3 * ‖u - p‖
  let b₀ : ℕ → ℝ := fun n ↦ C * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2)
  have hb₀_lim : Tendsto b₀ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |β₀ - β n| / β₀) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ β₀ - β n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := β₀)).sub hβ_lim
      have habs : Tendsto (fun n ↦ |β₀ - β n|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hsub.abs
      simpa only [zero_div] using habs.div_const β₀
    have h2 : Tendsto (fun n ↦ |α (n + 1) - α n| / (α n) ^ 2) atTop (𝓝 0) :=
      condC3_iff.mp hC3
    simpa only [b₀, add_zero, mul_zero] using (h1.add h2).const_mul C
  have hstep_base : ∀ n : ℕ,
      ‖x (n + 1) - z (n + 1)‖ ≤ (1 - α n) * ‖x n - z n‖ + α n * b₀ n + ‖e n‖ := fun n ↦ by
    have h1 := norm_hppaSeq_succ_sub_zSeq_le hA u x₀ e hβ₀ (hβ n) (hα n)
    have h2 := norm_zSeq_sub_zSeq_succ_le hA u hβ₀ (hα n) (hα (n + 1))
    have hj1 : ‖u - MonotoneOperator.resolvent A β₀ (z n)‖ ≤ C := by
      rw [norm_sub_rev]
      exact norm_resolvent_zSeq_sub_anchor_le hA u hβ₀ (hα n) hp
    have hj2 : ‖u - MonotoneOperator.resolvent A β₀ (z (n + 1))‖ ≤ C := by
      rw [norm_sub_rev]
      exact norm_resolvent_zSeq_sub_anchor_le hA u hβ₀ (hα (n + 1)) hp
    have htri : ‖x (n + 1) - z (n + 1)‖ ≤ ‖x (n + 1) - z n‖ + ‖z n - z (n + 1)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (z n) _
    have hterm1 : α n * |β₀ - β n| / β₀ * ‖u - MonotoneOperator.resolvent A β₀ (z n)‖ ≤
        α n * (C * (|β₀ - β n| / β₀)) := by
      have hm := mul_le_mul_of_nonneg_left hj1
        (div_nonneg (mul_nonneg (hα n).1.le (abs_nonneg (β₀ - β n))) hβ₀.le)
      exact hm.trans_eq (by ring)
    have hterm2 : |α n - α (n + 1)| / α n * ‖u - MonotoneOperator.resolvent A β₀ (z (n + 1))‖ ≤
        α n * (C * (|α (n + 1) - α n| / (α n) ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_left hj2
        (div_nonneg (abs_nonneg (α n - α (n + 1))) (hα n).1.le)
      have heq : |α n - α (n + 1)| / α n * C = α n * (C * (|α (n + 1) - α n| / (α n) ^ 2)) := by
        have hα_ne : α n ≠ 0 := (hα n).1.ne'
        rw [abs_sub_comm]
        field_simp
      linarith
    have hcomb : α n * (C * (|β₀ - β n| / β₀)) + α n * (C * (|α (n + 1) - α n| / (α n) ^ 2)) =
        α n * b₀ n := by
      dsimp only [b₀]
      ring
    linarith
  have hxz_lim : Tendsto (fun n ↦ ‖x n - z n‖) atTop (𝓝 0) := by
    have ha_icc : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(hα n).1.le, (hα n).2⟩
    rcases hC56 with hC5 | hC6
    · exact xu02_tendsto_zero_of_condC1 ha_icc (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        hstep_base hC1 hb₀_lim.isBoundedUnder_le hb₀_lim.limsup_eq.le (condC5_iff.mp hC5)
    · have hb_lim : Tendsto (fun n ↦ b₀ n + ‖e n‖ / α n) atTop (𝓝 0) := by
        simpa only [add_zero] using hb₀_lim.add (condC6_iff.mp hC6)
      have hrec_c0 : ∀ n, ‖x (n + 1) - z (n + 1)‖ ≤
          (1 - α n) * ‖x n - z n‖ + α n * (b₀ n + ‖e n‖ / α n) + 0 := fun n ↦ by
        have hmul : α n * (‖e n‖ / α n) = ‖e n‖ := mul_div_cancel₀ _ (hα n).1.ne'
        linarith [hstep_base n]
      exact xu02_tendsto_zero_of_condC1 ha_icc (fun _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)
        hrec_c0 hC1 hb_lim.isBoundedUnder_le hb_lim.limsup_eq.le summable_zero
  have hz_lim : Tendsto z atTop (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet A) u)) :=
    tendsto_zSeq_nearestPointProj hA u hzer hβ₀ hα hC0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sub_le_norm_sub_add_norm_sub (x n) (z n) _) ?_
  have hz_norm : Tendsto (fun n ↦ ‖z n - Metric.nearestPointProj (MonotoneOperator.zeroSet A) u‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hz_lim
  simpa only [add_zero] using hxz_lim.add hz_norm

end MainTheorem

end Papers.arxiv_2001_10040
