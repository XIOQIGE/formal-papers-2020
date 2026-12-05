module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.Commutativity
public import Papers.arxiv_2012_03135.WronskiCoefficient

/-!
# Wronski-Type Recurrence Formula and Membership in the Ruijsenaars Algebra

This module proves Theorem 1.2 / Theorem 2.1 and
Theorem 1.1 / Theorem 2.2 of Noumi and Sano (`arXiv:2012.03135`), together
with the explicit low-order recurrences (1.18) and polynomial formulas (1.19) for $H_1, H_2, H_3$.

## Main declarations

* `Papers.arxiv_2012_03135.wronski_recurrence` and
  `Papers.arxiv_2012_03135.wronski_recurrence_antidiagonal`: **Theorem 1.2 / Theorem 2.1**,
  $\sum_{r + s = l} (-1)^r [r\kappa + s\delta] D_r H_s = 0$ for $l \ge 1$.
* `Papers.arxiv_2012_03135.higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra`,
  `Papers.arxiv_2012_03135.ruijsenaarsOp_mul_higherRuijsenaarsOp_comm`, and
  `higherRuijsenaarsOp_mul_comm`: **Theorem 1.1 / Theorem 2.2**, proving $H_l \in \mathcal{R} =
  \mathbb{C}[D_1, \ldots, D_n]$,
  $D_r H_s = H_s D_r$, and $H_r H_s = H_s H_r$.
* `Papers.arxiv_2012_03135.wronski_recurrence_one`,
  `Papers.arxiv_2012_03135.wronski_recurrence_two`,
  `Papers.arxiv_2012_03135.wronski_recurrence_three`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_one`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_two`, and
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_three`: low-order recurrences (1.18) and explicit
  formulas (1.19) for $H_1, H_2, H_3$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 170--178: Theorem 1.1.
* Lines 247--314: Theorem 1.2 and low-order
  formulas (1.18)--(1.19).
* Lines 403--422: Theorems 2.1--2.2.

## Formalization Notes

* Line 287 (equation (1.18), $l = 3$ recurrence): sign typo `+[3\kappa]D_3 = 0`; the $r = 3$ term
  of $\sum_{r+s=3} (-1)^r [r\kappa + s\delta] D_r H_s = 0$ has $(-1)^3 = -1$, so the last term is
  `-[3\kappa]D_3 = 0` (matching `+\frac{[3\kappa]}{[3\delta]}D_3` in equation (1.19) line 310).
* Line 302 (equation (1.19), $H_3$ expansion): numerator typo `[\kappa + \delta]` in
  `-\frac{[2\kappa][\kappa + \delta]}{[2\delta][3\delta]} D_2 D_1`; expanding
  $[\kappa + 2\delta] D_1 H_2$ (and matching Proposition 1.4 at composition $(2, 1)$) gives
  `-\frac{[2\kappa][\kappa + 2\delta]}{[2\delta][3\delta]} D_2 D_1`.

## Domain assumptions

* In equation (1.7), the $i = j$ factor of the denominator of $H_\mu(x)$ is
  $[\delta]_{\mu_i} = \prod_{m=1}^{\mu_i} [m\delta]$, so $H_l$ requires
  `∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0`.
-/

public section

namespace Papers.arxiv_2012_03135

open Finset RuijsenaarsMacdonald
open scoped BigOperators

private lemma sum_single_finset {f : ℂ → ℂ} {n : ℕ} {δ : ℂ} {α : Type*}
    (S : Finset α) (m : Fin n → ℕ) (g : α → Complex.RegularShiftLocus f n δ → ℂ) :
    (∑ a ∈ S, (ShiftDiffOp.single m (g a) : DiffOp f n δ)) =
      ShiftDiffOp.single m (fun x ↦ ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    change (0 : DiffOp f n δ) = ShiftDiffOp.single m (0 : Complex.RegularShiftLocus f n δ → ℂ)
    rw [ShiftDiffOp.single_zero]
  | cons a S hnot ih =>
    rw [Finset.sum_cons, ih, ← ShiftDiffOp.single_add]
    congr 1; ext x; exact (Finset.sum_cons (f := fun b ↦ g b x) hnot).symm

/-! ### 1. Theorems 1.2 / 2.1 (Wronski recurrence) and Theorems 1.1 / 2.2 (Commutativity) -/

/-- **Theorem 1.2 and Theorem 2.1** of Noumi--Sano (`arXiv:2012.03135`): for any entire
Hirota function `f`, any $l \ge 1$, and parameters $\delta, \kappa \in \mathbb{C}$ with
$f(m\delta) \ne 0$ for $1 \le m \le l$,
$$\sum_{r=0}^l (-1)^r [r\kappa + (l - r)\delta]\, D_r\, H_{l - r} = 0.$$ -/
theorem wronski_recurrence {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    ∑ r ∈ Finset.range (l + 1),
      (-1 : ℂ) ^ r •
        (f ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) •
          (ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ (l - r))) = 0 := by
  classical
  have hterm : ∀ r ∈ Finset.range (l + 1),
      (-1 : ℂ) ^ r •
        (f ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) •
          (ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ (l - r))) =
      ∑ lam ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        ShiftDiffOp.single lam (fun x ↦
          ∑ I ∈ (suppVec lam).powersetCard r,
            (-1 : ℂ) ^ I.card *
              f ((I.card : ℂ) * κ + ((l - I.card : ℕ) : ℂ) * δ) *
              (ruijsenaarsCoeff f δ κ I x *
                higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I)))) := by
    intro r hr
    have hr_le : r ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [ruijsenaarsOp_mul_higherRuijsenaarsOp_eq f n δ κ (Nat.add_sub_of_le hr_le),
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [smul_smul, ShiftDiffOp.smul_single]
    congr 1; ext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(Finset.mem_powersetCard.mp hI).2, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  have hlam_sum : ∑ i : Fin n, lam i = l := (Finset.mem_piAntidiag.mp hlam).1
  rw [sum_single_finset]
  have hzero_coeff :
      (fun x : Complex.RegularShiftLocus f n δ ↦
        ∑ r ∈ Finset.range (l + 1),
          ∑ I ∈ (suppVec lam).powersetCard r,
            (-1 : ℂ) ^ I.card *
              f ((I.card : ℂ) * κ + ((l - I.card : ℕ) : ℂ) * δ) *
              (ruijsenaarsCoeff f δ κ I x *
                higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I)))) = 0 := by
    ext x; simp only [Pi.zero_apply]
    have hpart :
        (∑ r ∈ Finset.range (l + 1),
          ∑ I ∈ (suppVec lam).powersetCard r,
            (-1 : ℂ) ^ I.card *
              f ((I.card : ℂ) * κ + ((l - I.card : ℕ) : ℂ) * δ) *
              (ruijsenaarsCoeff f δ κ I x *
                higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I)))) =
        ∑ I ∈ (suppVec lam).powerset,
          (-1 : ℂ) ^ I.card *
            f ((I.card : ℂ) * κ + (((∑ i, lam i) - I.card : ℕ) : ℂ) * δ) *
            (ruijsenaarsCoeff f δ κ I x *
              higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I))) := by
      simp_rw [hlam_sum]
      have hmaps : ∀ I ∈ (suppVec lam).powerset, I.card ∈ Finset.range (l + 1) := fun I hI ↦ by
        rw [Finset.mem_range]
        have hle :=
          (Finset.card_le_card (Finset.mem_powerset.mp hI)).trans (card_suppVec_le_sum lam)
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; ext I
      simp [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    rw [hpart]
    exact sum_subset_ruijsenaarsCoeff_mul_higherCoeff_eq_zero hf δ κ
      (by omega) (by rwa [hlam_sum]) x
  rw [hzero_coeff, ShiftDiffOp.single_zero]

/-- Antidiagonal formulation of Theorem 1.2 / Theorem 2.1 matching
$\sum_{r + s = l} (-1)^r [r\kappa + s\delta] D_r H_s = 0$ verbatim. -/
theorem wronski_recurrence_antidiagonal {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    ∑ rs ∈ Finset.antidiagonal l,
      (-1 : ℂ) ^ rs.1 •
        (f ((rs.1 : ℂ) * κ + (rs.2 : ℂ) * δ) •
          (ruijsenaarsOp f n δ κ rs.1 * higherRuijsenaarsOp f n δ κ rs.2)) = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s ↦ (-1 : ℂ) ^ r •
      (f ((r : ℂ) * κ + (s : ℂ) * δ) •
        (ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ s)))]
  exact wronski_recurrence hf δ κ hl hδ

/-- **Theorem 1.1 (, part 1) and Theorem 2.2 (part 1)** of Noumi--Sano
(`arXiv:2012.03135`): for every $l \in \mathbb{N}$ with $f(m\delta) \ne 0$ ($1 \le m \le l$),
the higher-order difference operator $H_l$ belongs to the commutative Ruijsenaars subalgebra
$\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$. -/
theorem higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l ∈ ruijsenaarsSubalgebra f n δ κ := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · rw [higherRuijsenaarsOp_zero]; exact Subalgebra.one_mem _
    · have hrec := wronski_recurrence hf (n := n) δ κ (l := m + 1) (Nat.succ_pos m) hδ
      rw [Finset.sum_range_succ'] at hrec
      simp only [Nat.sub_zero, pow_zero, one_smul, ruijsenaarsOp_zero, one_mul, Nat.cast_zero,
        zero_mul, zero_add] at hrec
      have hc0 : f (((m + 1 : ℕ) : ℂ) * δ) ≠ 0 := hδ (m + 1) (Nat.succ_pos m) le_rfl
      have hsolve : higherRuijsenaarsOp f n δ κ (m + 1) =
          -(f (((m + 1 : ℕ) : ℂ) * δ))⁻¹ •
            ∑ r ∈ Finset.range (m + 1),
              (-1 : ℂ) ^ (r + 1) •
                (f (((r + 1 : ℕ) : ℂ) * κ + ((m + 1 - (r + 1) : ℕ) : ℂ) * δ) •
                  (ruijsenaarsOp f n δ κ (r + 1) *
                    higherRuijsenaarsOp f n δ κ (m + 1 - (r + 1)))) := by
        have hneg := eq_neg_of_add_eq_zero_right hrec
        rw [neg_smul, ← smul_neg, ← hneg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hsolve]
      refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun r hr ↦ ?_) _
      refine Subalgebra.smul_mem _ (Subalgebra.smul_mem _ ?_ _) _
      refine Subalgebra.mul_mem _ (ruijsenaarsOp_mem_ruijsenaarsSubalgebra f n δ κ (r + 1)) ?_
      have hm_lt : m + 1 - (r + 1) < m + 1 := by omega
      exact ih _ hm_lt fun k hk1 hk2 ↦ hδ k hk1 (by omega)

/-- **Theorem 1.1 (, eq. (1.11) left) and Theorem 2.2 (eq. (2.2) left)**:
$D_r H_s = H_s D_r$ for all $r, s \in \mathbb{N}$ (when $f(m\delta) \ne 0$ for $1 \le m \le s$). -/
theorem ruijsenaarsOp_mul_higherRuijsenaarsOp_comm {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (r s : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ s → f ((m : ℂ) * δ) ≠ 0) :
    ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ s =
      higherRuijsenaarsOp f n δ κ s * ruijsenaarsOp f n δ κ r :=
  ruijsenaarsSubalgebra_mul_comm hf δ κ
    (ruijsenaarsOp_mem_ruijsenaarsSubalgebra f n δ κ r)
    (higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra hf δ κ s hδ)

/-- **Theorem 1.1 (, eq. (1.11) right) and Theorem 2.2 (eq. (2.2) right)**:
$H_r H_s = H_s H_r$ for all $r, s \in \mathbb{N}$ (when $f(m\delta) \ne 0$ for
$1 \le m \le \max(r, s)$). -/
theorem higherRuijsenaarsOp_mul_comm {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (r s : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ max r s → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ s =
      higherRuijsenaarsOp f n δ κ s * higherRuijsenaarsOp f n δ κ r :=
  ruijsenaarsSubalgebra_mul_comm hf δ κ
    (higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra hf δ κ r
      fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans (le_max_left r s)))
    (higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra hf δ κ s
      fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans (le_max_right r s)))

/-! ### 2. Explicit low-order recurrences (1.16) and formulas (1.17) for $H_1, H_2, H_3$ -/

/-- Order $l = 1$ Wronski recurrence: $[\delta] H_1 - [\kappa] D_1 = 0$. -/
theorem wronski_recurrence_one {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (hδ1 : f δ ≠ 0) :
    f δ • higherRuijsenaarsOp f n δ κ 1 - f κ • ruijsenaarsOp f n δ κ 1 = 0 := by
  have h := wronski_recurrence hf δ κ (n := n) (l := 1) le_rfl fun m hm1 hm2 ↦ by
    have : m = 1 := by omega
    subst this; simpa using hδ1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, pow_zero,
    one_smul, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, ruijsenaarsOp_zero, one_mul,
    Nat.sub_self, pow_one, neg_one_smul, higherRuijsenaarsOp_zero, mul_one, add_zero] at h
  rwa [← sub_eq_add_neg] at h

/-- Order $l = 2$ Wronski recurrence (equation (1.16), line 2):
$[2\delta] H_2 - [\kappa + \delta] D_1 H_1 + [2\kappa] D_2 = 0$. -/
theorem wronski_recurrence_two {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (hδ1 : f δ ≠ 0) (hδ2 : f (2 * δ) ≠ 0) :
    f (2 * δ) • higherRuijsenaarsOp f n δ κ 2 -
      f (κ + δ) • (ruijsenaarsOp f n δ κ 1 * higherRuijsenaarsOp f n δ κ 1) +
      f (2 * κ) • ruijsenaarsOp f n δ κ 2 = 0 := by
  have h := wronski_recurrence hf δ κ (n := n) (l := 2) (by decide) fun m hm1 hm2 ↦ by
    interval_cases m
    · simpa using hδ1
    · simpa using hδ2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num [ruijsenaarsOp_zero, higherRuijsenaarsOp_zero] at h
  rw [← h]; module

/-- Order $l = 3$ Wronski recurrence (equation (1.16), line 3, with the $(-1)^3 = -1$ sign on
$[3\kappa] D_3$ repaired):
$[3\delta] H_3 - [\kappa + 2\delta] D_1 H_2 + [2\kappa + \delta] D_2 H_1 - [3\kappa] D_3 = 0$. -/
theorem wronski_recurrence_three {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (hδ1 : f δ ≠ 0) (hδ2 : f (2 * δ) ≠ 0) (hδ3 : f (3 * δ) ≠ 0) :
    f (3 * δ) • higherRuijsenaarsOp f n δ κ 3 -
      f (κ + 2 * δ) • (ruijsenaarsOp f n δ κ 1 * higherRuijsenaarsOp f n δ κ 2) +
      f (2 * κ + δ) • (ruijsenaarsOp f n δ κ 2 * higherRuijsenaarsOp f n δ κ 1) -
      f (3 * κ) • ruijsenaarsOp f n δ κ 3 = 0 := by
  have h := wronski_recurrence hf δ κ (n := n) (l := 3) (by decide) fun m hm1 hm2 ↦ by
    interval_cases m
    · simpa using hδ1
    · simpa using hδ2
    · simpa using hδ3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num [ruijsenaarsOp_zero, higherRuijsenaarsOp_zero] at h
  rw [← h]; module

/-- Explicit formula for $H_1$ (equation (1.17), line 1):
$H_1 = \frac{[\kappa]}{[\delta]} D_1$. -/
theorem higherRuijsenaarsOp_one {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (hδ1 : f δ ≠ 0) :
    higherRuijsenaarsOp f n δ κ 1 = (f κ / f δ) • ruijsenaarsOp f n δ κ 1 := by
  have h := sub_eq_zero.mp (wronski_recurrence_one hf (n := n) δ κ hδ1)
  calc
    higherRuijsenaarsOp f n δ κ 1 = (f δ)⁻¹ • (f δ • higherRuijsenaarsOp f n δ κ 1) := by
      rw [smul_smul, inv_mul_cancel₀ hδ1, one_smul]
    _ = (f δ)⁻¹ • (f κ • ruijsenaarsOp f n δ κ 1) := by rw [h]
    _ = (f κ / f δ) • ruijsenaarsOp f n δ κ 1 := by rw [smul_smul, div_eq_inv_mul]

/-- Explicit formula for $H_2$ (equation (1.17), line 2):
$$H_2 = \frac{[\kappa][\kappa + \delta]}{[\delta][2\delta]} D_1^2
  - \frac{[2\kappa]}{[2\delta]} D_2.$$ -/
theorem higherRuijsenaarsOp_two {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (hδ1 : f δ ≠ 0) (hδ2 : f (2 * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ 2 =
      ((f κ * f (κ + δ)) / (f δ * f (2 * δ))) • (ruijsenaarsOp f n δ κ 1 ^ 2) -
        (f (2 * κ) / f (2 * δ)) • ruijsenaarsOp f n δ κ 2 := by
  have hrec := wronski_recurrence_two hf (n := n) δ κ hδ1 hδ2
  rw [higherRuijsenaarsOp_one hf δ κ hδ1, mul_smul_comm, ← sq] at hrec
  have hsolve : f (2 * δ) • higherRuijsenaarsOp f n δ κ 2 =
      f (κ + δ) • ((f κ / f δ) • (ruijsenaarsOp f n δ κ 1 ^ 2)) -
        f (2 * κ) • ruijsenaarsOp f n δ κ 2 := by
    rw [← sub_eq_zero]
    rw [← hrec]; module
  calc
    higherRuijsenaarsOp f n δ κ 2 =
        (f (2 * δ))⁻¹ • (f (2 * δ) • higherRuijsenaarsOp f n δ κ 2) := by
      rw [smul_smul, inv_mul_cancel₀ hδ2, one_smul]
    _ = (f (2 * δ))⁻¹ • (f (κ + δ) • ((f κ / f δ) • (ruijsenaarsOp f n δ κ 1 ^ 2)) -
          f (2 * κ) • ruijsenaarsOp f n δ κ 2) := by rw [hsolve]
    _ = _ := by
      rw [smul_sub, smul_smul, smul_smul, smul_smul]
      congr 2
      · field_simp [hδ1, hδ2]
      · rw [div_eq_inv_mul]

/-- Explicit formula for $H_3$ (equation (1.17), line 3, with the $[\kappa + 2\delta]$ numerator
factor on $D_2 D_1$ repaired):
$$H_3 = \frac{[\kappa][\kappa + \delta][\kappa + 2\delta]}{[\delta][2\delta][3\delta]} D_1^3
  - \frac{[2\kappa][\kappa + 2\delta]}{[2\delta][3\delta]} D_2 D_1
  - \frac{[\kappa][2\kappa + \delta]}{[\delta][3\delta]} D_1 D_2
  + \frac{[3\kappa]}{[3\delta]} D_3.$$ -/
theorem higherRuijsenaarsOp_three {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (hδ1 : f δ ≠ 0) (hδ2 : f (2 * δ) ≠ 0) (hδ3 : f (3 * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ 3 =
      ((f κ * f (κ + δ) * f (κ + 2 * δ)) / (f δ * f (2 * δ) * f (3 * δ))) •
          (ruijsenaarsOp f n δ κ 1 ^ 3) -
        ((f (2 * κ) * f (κ + 2 * δ)) / (f (2 * δ) * f (3 * δ))) •
          (ruijsenaarsOp f n δ κ 2 * ruijsenaarsOp f n δ κ 1) -
        ((f κ * f (2 * κ + δ)) / (f δ * f (3 * δ))) •
          (ruijsenaarsOp f n δ κ 1 * ruijsenaarsOp f n δ κ 2) +
        (f (3 * κ) / f (3 * δ)) • ruijsenaarsOp f n δ κ 3 := by
  have hrec := wronski_recurrence_three hf (n := n) δ κ hδ1 hδ2 hδ3
  rw [higherRuijsenaarsOp_two hf δ κ hδ1 hδ2, higherRuijsenaarsOp_one hf δ κ hδ1] at hrec
  have hcomm12 : ruijsenaarsOp f n δ κ 1 * ruijsenaarsOp f n δ κ 2 =
      ruijsenaarsOp f n δ κ 2 * ruijsenaarsOp f n δ κ 1 :=
    ruijsenaarsOp_mul_comm hf δ κ 1 2
  have hpow3 : ruijsenaarsOp f n δ κ 1 * (ruijsenaarsOp f n δ κ 1 ^ 2) =
      ruijsenaarsOp f n δ κ 1 ^ 3 := by rw [← pow_succ']
  rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, hpow3] at hrec
  rw [hcomm12] at hrec ⊢
  have hsolve : f (3 * δ) • higherRuijsenaarsOp f n δ κ 3 =
      f (κ + 2 * δ) •
          (((f κ * f (κ + δ)) / (f δ * f (2 * δ))) • (ruijsenaarsOp f n δ κ 1 ^ 3) -
            (f (2 * κ) / f (2 * δ)) • (ruijsenaarsOp f n δ κ 2 * ruijsenaarsOp f n δ κ 1)) -
        f (2 * κ + δ) •
          ((f κ / f δ) • (ruijsenaarsOp f n δ κ 2 * ruijsenaarsOp f n δ κ 1)) +
        f (3 * κ) • ruijsenaarsOp f n δ κ 3 := by
    rw [← sub_eq_zero, ← hrec]; module
  calc
    higherRuijsenaarsOp f n δ κ 3 =
        (f (3 * δ))⁻¹ • (f (3 * δ) • higherRuijsenaarsOp f n δ κ 3) := by
      rw [smul_smul, inv_mul_cancel₀ hδ3, one_smul]
    _ = (f (3 * δ))⁻¹ • (f (κ + 2 * δ) •
          (((f κ * f (κ + δ)) / (f δ * f (2 * δ))) • (ruijsenaarsOp f n δ κ 1 ^ 3) -
            (f (2 * κ) / f (2 * δ)) • (ruijsenaarsOp f n δ κ 2 * ruijsenaarsOp f n δ κ 1)) -
        f (2 * κ + δ) •
          ((f κ / f δ) • (ruijsenaarsOp f n δ κ 2 * ruijsenaarsOp f n δ κ 1)) +
        f (3 * κ) • ruijsenaarsOp f n δ κ 3) := by rw [hsolve]
    _ = _ := by
      simp only [smul_add, smul_sub, smul_smul]
      have c1 : (f (3 * δ))⁻¹ * (f (κ + 2 * δ) * (f κ * f (κ + δ) / (f δ * f (2 * δ)))) =
          (f κ * f (κ + δ) * f (κ + 2 * δ)) / (f δ * f (2 * δ) * f (3 * δ)) := by
        field_simp [hδ1, hδ2, hδ3]
      have c2 : (f (3 * δ))⁻¹ * (f (κ + 2 * δ) * (f (2 * κ) / f (2 * δ))) =
          (f (2 * κ) * f (κ + 2 * δ)) / (f (2 * δ) * f (3 * δ)) := by
        field_simp [hδ2, hδ3]
      have c3 : (f (3 * δ))⁻¹ * (f (2 * κ + δ) * (f κ / f δ)) =
          (f κ * f (2 * κ + δ)) / (f δ * f (3 * δ)) := by
        field_simp [hδ1, hδ3]
      have c4 : (f (3 * δ))⁻¹ * f (3 * κ) = f (3 * κ) / f (3 * δ) :=
        (div_eq_inv_mul _ _).symm
      rw [c1, c2, c3, c4]

end Papers.arxiv_2012_03135
