module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Ilyuta, "The generalized
   Gassert-Shor formula as combinatorial Stokes theorem", arXiv:2012.11505 (v1),
   https://arxiv.org/abs/2012.11505. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11505.Defs
public import PaperLib.Analysis.QCalculus.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Generalized Apostol–Bernoulli Specialization and Multiplicative Canonical-Path Identities

This file formalizes Section 3.7 (Luo–Srivastava generalized Apostol–Bernoulli polynomials,
generating function, difference relation Equation (9), and floor-shifted Gassert–Shor
specialization) and Section 4 (multiplicative canonical-path telescoping and Proposition 6 with its
specializations) of Gennadiy Ilyuta, *"The generalized Gassert-Shor formula as combinatorial Stokes
theorem"* (`arXiv:2012.11505v1`, `main.tex` lines 287–354).
-/

public section

open scoped BigOperators
open QCalculus

namespace Papers.arxiv_2012_11505

/-! ## Section 3.7: Luo–Srivastava Generalized Apostol–Bernoulli Specialization & Equation (9) -/

/-- The $q$-bracket `[x]_q = (q^x - 1) / (q - 1)` for `q x : ℝ` (`main.tex` line 287), expressed via
the canonical `QCalculus.qBracket` carrier. -/
theorem qBracket_eq_sub_div (q x : ℝ) :
    qBracket q x = (q ^ x - 1) / (q - 1) := by
  rw [QCalculus.qBracket_def]
  have h1 : 1 - q ^ x = -(q ^ x - 1) := by ring
  have h2 : 1 - q = -(q - 1) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Shift identity `[x + 1]_q = 1 + q [x]_q` for `0 < q` and `q ≠ 1`. -/
theorem qBracket_add_one {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1) (x : ℝ) :
    qBracket q (x + 1) = 1 + q * qBracket q x := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [qBracket_eq_sub_div, qBracket_eq_sub_div, Real.rpow_add_one hq_pos.ne' x]
  field_simp [hq1]
  ring

/-- The $q$-bracket identity `q^{\alpha - 1} [k]_q - [\alpha + k - 1]_q = -[\alpha - 1]_q`
underlying the recurrence for the Luo–Srivastava generating function (`main.tex` lines 293–297). -/
theorem rpow_mul_qBracket_sub {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1) (α k : ℝ) :
    q ^ (α - 1) * qBracket q k - qBracket q (α + k - 1) = -qBracket q (α - 1) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hpow : q ^ (α + k - 1) = q ^ (α - 1) * q ^ k := by
    rw [← Real.rpow_add hq_pos]
    ring_nf
  rw [qBracket_eq_sub_div, qBracket_eq_sub_div, qBracket_eq_sub_div, hpow]
  field_simp [hq1]
  ring

private lemma qBracket_nat_add_one_ne_zero {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1) (m : ℕ) :
    qBracket q ((m : ℝ) + 1) ≠ 0 := by
  rw [qBracket_eq_sub_div]
  have h1 : q ^ ((m : ℝ) + 1) ≠ 1 := by
    intro hpow
    have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · have : q ^ ((m : ℝ) + 1) < 1 := Real.rpow_lt_one hq_pos.le hlt h0
      linarith
    · have : 1 < q ^ ((m : ℝ) + 1) := Real.one_lt_rpow hgt h0
      linarith
  exact div_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr hq)

/-- The $m$-th series term of the Luo–Srivastava generalized Apostol–Bernoulli generating function
for degree `k` (`main.tex` line 293):
`(-1)^\alpha (k)_{(\alpha)} (\prod_{j=0}^{m-1} [\alpha + j]_q / [j + 1]_q) \lambda^m q^{m + t}
[m + t]_q^{k - \alpha}`. -/
noncomputable def luoBernoulliTerm (k : ℕ) (q : ℝ) (α : ℕ) (t lam : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ α * (k.descFactorial α : ℝ) *
    (∏ j ∈ Finset.range m, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
    lam ^ m * q ^ ((m : ℝ) + t) * (qBracket q ((m : ℝ) + t)) ^ (k - α)

theorem luoBernoulliTerm_def (k : ℕ) (q : ℝ) (α : ℕ) (t lam : ℝ) (m : ℕ) :
    luoBernoulliTerm k q α t lam m =
      (-1 : ℝ) ^ α * (k.descFactorial α : ℝ) *
        (∏ j ∈ Finset.range m, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
        lam ^ m * q ^ ((m : ℝ) + t) * (qBracket q ((m : ℝ) + t)) ^ (k - α) := by rfl

/-- The base Luo–Srivastava generalized Apostol–Bernoulli function `B_{k; q}^{(\alpha)}(t; \lambda)`
defined by the generating-function series over `m : ℕ` (`main.tex` line 293). -/
noncomputable def luoBernoulliBase (k : ℕ) (q : ℝ) (α : ℕ) (t lam : ℝ) : ℝ :=
  ∑' m : ℕ, luoBernoulliTerm k q α t lam m

theorem luoBernoulliBase_def (k : ℕ) (q : ℝ) (α : ℕ) (t lam : ℝ) :
    luoBernoulliBase k q α t lam = ∑' m : ℕ, luoBernoulliTerm k q α t lam m := by rfl

/-- The full Luo–Srivastava generalized Apostol–Bernoulli polynomial
`B_{n; q^l; y}^{(\alpha)}(t; \lambda)` defined so that `B_{n; q^l; y}^{(\alpha)}(t + 1; \lambda)`
satisfies `main.tex` line 289 verbatim. -/
noncomputable def luoBernoulli (n : ℕ) (q : ℝ) (l : ℕ) (y : ℝ) (α : ℕ) (t lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
      (qBracket q l) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α (t - 1) lam

theorem luoBernoulli_def (n : ℕ) (q : ℝ) (l : ℕ) (y : ℝ) (α : ℕ) (t lam : ℝ) :
    luoBernoulli n q l y α t lam =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
          (qBracket q l) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α (t - 1) lam := by rfl

/-- Verbatim evaluation of `B_{n; q^l; y}^{(\alpha)}(t + 1; \lambda)` (`main.tex` line 289):
`\sum_{k=0}^n \binom{n}{k} q^{l (k - \alpha + 1) y} [l]_q^k B_{k; q^l}^{(\alpha)}(t; \lambda)`. -/
theorem luoBernoulli_add_one (n : ℕ) (q : ℝ) (l : ℕ) (y : ℝ) (α : ℕ) (t lam : ℝ) :
    luoBernoulli n q l y α (t + 1) lam =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
          (qBracket q l) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α t lam := by
  rw [luoBernoulli_def, add_sub_cancel_right]

private lemma descFactorial_cast_eq_mul_pred (k : ℕ) {α : ℕ} (hα : 1 ≤ α) :
    (k.descFactorial α : ℝ) = (k : ℝ) * ((k - 1).descFactorial (α - 1) : ℝ) := by
  rcases α with _ | α
  · omega
  rcases k with _ | k
  · simp
  rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.cast_mul]

private lemma luoBernoulliTerm_of_lt {k α : ℕ} (h : k < α) (q : ℝ) (t lam : ℝ) (m : ℕ) :
    luoBernoulliTerm k q α t lam m = 0 := by
  rw [luoBernoulliTerm_def, Nat.descFactorial_of_lt h]
  simp

/-- At `m = 0`, `-luoBernoulliTerm k q α t lam 0 = k * luoBernoulliTerm (k - 1) q (α - 1) t lam 0`
for `1 ≤ α`. -/
theorem neg_luoBernoulliTerm_zero (k : ℕ) (q : ℝ) {α : ℕ} (hα : 1 ≤ α) (t lam : ℝ) :
    -luoBernoulliTerm k q α t lam 0 =
      (k : ℝ) * luoBernoulliTerm (k - 1) q (α - 1) t lam 0 := by
  by_cases hlt : k < α
  · rcases k with _ | k
    · rw [luoBernoulliTerm_of_lt hlt]
      simp
    · simp only [Nat.add_sub_cancel]
      rw [luoBernoulliTerm_of_lt hlt, luoBernoulliTerm_of_lt (by omega : k < α - 1)]
      simp
  · push Not at hlt
    have hpow_neg : (-1 : ℝ) ^ α = -(-1 : ℝ) ^ (α - 1) := by
      rcases α with _ | α
      · omega
      simp [pow_succ']
    have hsub : k - α = k - 1 - (α - 1) := by omega
    rw [luoBernoulliTerm_def, luoBernoulliTerm_def, descFactorial_cast_eq_mul_pred k hα,
      hpow_neg, hsub]
    simp
    ring

/-- Term-by-term recurrence connecting `luoBernoulliTerm` at `(t + 1, m)` and `(t, m + 1)` to
order `(k - 1, α - 1)` at `(t, m + 1)` (`main.tex` lines 293–297). -/
theorem luoBernoulliTerm_shift_sub (k : ℕ) {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1)
    {α : ℕ} (hα : 1 ≤ α) (t lam : ℝ) (m : ℕ) :
    lam * q ^ ((α : ℝ) - 1) * luoBernoulliTerm k q α (t + 1) lam m -
        luoBernoulliTerm k q α t lam (m + 1) =
      (k : ℝ) * luoBernoulliTerm (k - 1) q (α - 1) t lam (m + 1) := by
  have hqm1 : qBracket q ((m : ℝ) + 1) ≠ 0 := qBracket_nat_add_one_ne_zero hq_pos hq m
  by_cases hlt : k < α
  · rcases k with _ | k
    · rw [luoBernoulliTerm_of_lt hlt, luoBernoulliTerm_of_lt hlt]
      simp
    · simp only [Nat.add_sub_cancel]
      rw [luoBernoulliTerm_of_lt hlt, luoBernoulliTerm_of_lt hlt,
        luoBernoulliTerm_of_lt (by omega : k < α - 1)]
      simp
  · push Not at hlt
    have hpow_neg : (-1 : ℝ) ^ α = -(-1 : ℝ) ^ (α - 1) := by
      rcases α with _ | α
      · omega
      simp [pow_succ']
    have hsub : k - α = k - 1 - (α - 1) := by omega
    have hcast_α : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by
      rw [Nat.cast_sub hα, Nat.cast_one]
    have hcast_m : (m : ℝ) + (t + 1) = ((m + 1 : ℕ) : ℝ) + t := by
      push_cast
      ring
    have hprod_shift :
        ∏ j ∈ Finset.range (m + 1),
            (qBracket q (((α - 1 : ℕ) : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1)) =
          (qBracket q ((α : ℝ) - 1) / qBracket q ((m : ℝ) + 1)) *
            ∏ j ∈ Finset.range m,
              (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1)) := by
      rw [hcast_α, Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hnum :
          ∏ j ∈ Finset.range (m + 1), qBracket q ((α : ℝ) - 1 + (j : ℝ)) =
            qBracket q ((α : ℝ) - 1) *
              ∏ j ∈ Finset.range m, qBracket q ((α : ℝ) + (j : ℝ)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring_nf
      have hden :
          ∏ j ∈ Finset.range (m + 1), qBracket q ((j : ℝ) + 1) =
            (∏ j ∈ Finset.range m, qBracket q ((j : ℝ) + 1)) * qBracket q ((m : ℝ) + 1) :=
        Finset.prod_range_succ (fun j : ℕ ↦ qBracket q ((j : ℝ) + 1)) m
      rw [hnum, hden]
      ring
    have hprod_succ :
        ∏ j ∈ Finset.range (m + 1),
            (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1)) =
          (∏ j ∈ Finset.range m,
            (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
            (qBracket q ((α : ℝ) + (m : ℝ)) / qBracket q ((m : ℝ) + 1)) :=
      Finset.prod_range_succ _ m
    have hq_sub :
        q ^ ((α : ℝ) - 1) -
            qBracket q ((α : ℝ) + (m : ℝ)) / qBracket q ((m : ℝ) + 1) =
          -(qBracket q ((α : ℝ) - 1) / qBracket q ((m : ℝ) + 1)) := by
      have hr := rpow_mul_qBracket_sub hq_pos hq (α : ℝ) ((m : ℝ) + 1)
      have hαm : (α : ℝ) + ((m : ℝ) + 1) - 1 = (α : ℝ) + (m : ℝ) := by ring
      rw [hαm] at hr
      field_simp [hqm1]
      linarith
    rw [luoBernoulliTerm_def, luoBernoulliTerm_def, luoBernoulliTerm_def,
      descFactorial_cast_eq_mul_pred k hα, hpow_neg, hsub, hcast_m, hprod_succ, hprod_shift,
      pow_succ' lam m]
    calc
      lam * q ^ ((α : ℝ) - 1) *
            (-(-1 : ℝ) ^ (α - 1) * ((k : ℝ) * ↑((k - 1).descFactorial (α - 1))) *
              (∏ j ∈ Finset.range m, (qBracket q (↑α + ↑j) / qBracket q (↑j + 1))) *
              lam ^ m * q ^ (↑(m + 1) + t) * qBracket q (↑(m + 1) + t) ^ (k - 1 - (α - 1))) -
          (-(-1 : ℝ) ^ (α - 1) * ((k : ℝ) * ↑((k - 1).descFactorial (α - 1))) *
            ((∏ j ∈ Finset.range m, (qBracket q (↑α + ↑j) / qBracket q (↑j + 1))) *
              (qBracket q (↑α + ↑m) / qBracket q (↑m + 1))) *
            (lam * lam ^ m) * q ^ (↑(m + 1) + t) *
            qBracket q (↑(m + 1) + t) ^ (k - 1 - (α - 1)))
        = -((q ^ ((α : ℝ) - 1) - qBracket q (↑α + ↑m) / qBracket q (↑m + 1)) *
            ((k : ℝ) * ((-1 : ℝ) ^ (α - 1) * ↑((k - 1).descFactorial (α - 1)) *
              (∏ j ∈ Finset.range m, (qBracket q (↑α + ↑j) / qBracket q (↑j + 1))) *
              (lam * lam ^ m) * q ^ (↑(m + 1) + t) *
              qBracket q (↑(m + 1) + t) ^ (k - 1 - (α - 1))))) := by ring
      _ = (k : ℝ) *
            ((-1 : ℝ) ^ (α - 1) * ↑((k - 1).descFactorial (α - 1)) *
              (qBracket q (↑α - 1) / qBracket q (↑m + 1) *
                ∏ j ∈ Finset.range m, (qBracket q (↑α + ↑j) / qBracket q (↑j + 1))) *
              (lam * lam ^ m) * q ^ (↑(m + 1) + t) *
              qBracket q (↑(m + 1) + t) ^ (k - 1 - (α - 1))) := by
        rw [hq_sub]
        ring

/-- Non-vacuity witness for the generating series: for `k = 1` and `α = 1`, `luoBernoulliTerm 1 Q 1`
is a geometric series in `lam * Q` and is summable whenever `0 < Q`, `Q ≠ 1`, and
`|lam * Q| < 1`. -/
theorem summable_luoBernoulliTerm_one_one {Q : ℝ} (hQ_pos : 0 < Q) (hQ : Q ≠ 1) (t lam : ℝ)
    (hlam : |lam * Q| < 1) :
    Summable (luoBernoulliTerm 1 Q 1 t lam) := by
  have hgeom : Summable (fun m : ℕ ↦ (lam * Q) ^ m) :=
    summable_geometric_of_abs_lt_one hlam
  refine (hgeom.mul_left (-(Q ^ t))).congr fun m ↦ ?_
  rw [luoBernoulliTerm_def]
  have hprod :
      ∏ j ∈ Finset.range m, (qBracket Q ((1 : ℕ) + (j : ℝ)) / qBracket Q ((j : ℝ) + 1)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Nat.cast_one, add_comm (1 : ℝ) (j : ℝ)]
    exact div_self (qBracket_nat_add_one_ne_zero hQ_pos hQ j)
  rw [hprod, Real.rpow_add hQ_pos (m : ℝ) t, Real.rpow_natCast, mul_pow]
  simp
  ring

private lemma prod_qBracket_div_eq_qPochhammer_div {Q : ℝ} (hQ : Q ≠ 1) (α m : ℕ) :
    (∏ j ∈ Finset.range m, (qBracket Q ((α : ℝ) + (j : ℝ)) / qBracket Q ((j : ℝ) + 1))) =
      TauCeti.qPochhammer (Q ^ α) Q m / TauCeti.qPochhammer Q Q m := by
  have hQ1 : 1 - Q ≠ 0 := sub_ne_zero.mpr hQ.symm
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    ← Finset.prod_div_distrib (s := Finset.range m)
      (f := fun j ↦ 1 - Q ^ α * Q ^ j) (g := fun j ↦ 1 - Q * Q ^ j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [QCalculus.qBracket_def, QCalculus.qBracket_def,
    show (α : ℝ) + (j : ℝ) = ((α + j : ℕ) : ℝ) by push_cast; ring,
    show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast, pow_add, pow_succ']
  field_simp [hQ1]

private lemma norm_qBracket_le_inv_one_sub {Q : ℝ} (hQ_pos : 0 < Q) (hQ_lt : Q < 1) (x : ℝ) :
    |qBracket Q x| ≤ (1 + Q ^ x) / (1 - Q) := by
  rw [QCalculus.qBracket_def, abs_div, abs_of_pos (sub_pos.mpr hQ_lt)]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hQ_lt).le
  exact (abs_sub (1 : ℝ) (Q ^ x)).trans (by simp [abs_of_pos (Real.rpow_pos_of_pos hQ_pos x)])

private lemma norm_qBracket_nat_add_le {Q : ℝ} (hQ_pos : 0 < Q) (hQ_lt : Q < 1) (t : ℝ) (m : ℕ) :
    |qBracket Q ((m : ℝ) + t)| ≤ (1 + Q ^ t) / (1 - Q) := by
  refine (norm_qBracket_le_inv_one_sub hQ_pos hQ_lt ((m : ℝ) + t)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hQ_lt).le
  rw [Real.rpow_add hQ_pos (m : ℝ) t, Real.rpow_natCast]
  have hqm : Q ^ m ≤ 1 := pow_le_one₀ hQ_pos.le hQ_lt.le
  nlinarith [Real.rpow_pos_of_pos hQ_pos t]

private lemma abs_qPochhammer_pow_le_exp {Q : ℝ} (hQ_pos : 0 < Q) (hQ_lt : Q < 1) (α m : ℕ) :
    |TauCeti.qPochhammer (Q ^ α) Q m| ≤ Real.exp (1 / (1 - Q)) := by
  have hbnd : |TauCeti.qPochhammer (Q ^ α) Q m| ≤ ∏ j ∈ Finset.range m, (1 + Q ^ j) := by
    rw [TauCeti.qPochhammer_def, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
    refine (abs_sub (1 : ℝ) (Q ^ α * Q ^ j)).trans ?_
    rw [abs_one, abs_of_nonneg (mul_nonneg (pow_nonneg hQ_pos.le α) (pow_nonneg hQ_pos.le j))]
    nlinarith [pow_le_one₀ hQ_pos.le hQ_lt.le (n := α), pow_nonneg hQ_pos.le j]
  refine hbnd.trans ((Real.prod_one_add_le_exp_sum _ fun j ↦ pow_nonneg hQ_pos.le j).trans
    (Real.exp_le_exp.mpr ?_))
  have hgeom := summable_geometric_of_lt_one hQ_pos.le hQ_lt
  calc ∑ j ∈ Finset.range m, Q ^ j
      ≤ ∑' j : ℕ, Q ^ j := hgeom.sum_le_tsum (Finset.range m) (fun _ _ ↦ pow_nonneg hQ_pos.le _)
    _ = 1 / (1 - Q) := by rw [tsum_geometric_of_lt_one hQ_pos.le hQ_lt, one_div]

private lemma exists_lower_qPochhammer_self {Q : ℝ} (hQ_pos : 0 < Q) (hQ_lt : Q < 1) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ‖TauCeti.qPochhammerInf Q Q‖ / 2 ≤ |TauCeti.qPochhammer Q Q m| := by
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hQ_pos]; exact hQ_lt
  have hden_ne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_norm hQ_norm
  have hL : Filter.Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer Q Q m‖)
      Filter.atTop (nhds ‖TauCeti.qPochhammerInf Q Q‖) :=
    (TauCeti.tendsto_qPochhammer hQ_norm Q).norm
  have hlow : ∀ᶠ m : ℕ in Filter.atTop,
      ‖TauCeti.qPochhammerInf Q Q‖ / 2 ≤ ‖TauCeti.qPochhammer Q Q m‖ :=
    hL.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hden_ne)))
  simpa only [Filter.eventually_atTop, Real.norm_eq_abs] using hlow

private lemma abs_prod_qBracket_div_le {Q : ℝ} (hQ_pos : 0 < Q) (hQ_lt : Q < 1) (α : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
      |∏ j ∈ Finset.range m, (qBracket Q ((α : ℝ) + (j : ℝ)) / qBracket Q ((j : ℝ) + 1))| ≤ D := by
  obtain ⟨M₀, hM₀⟩ := exists_lower_qPochhammer_self hQ_pos hQ_lt
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hQ_pos]; exact hQ_lt
  have hden_ne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_norm hQ_norm
  set S₀ : ℝ := ∑ m ∈ Finset.range M₀,
      |TauCeti.qPochhammer (Q ^ α) Q m / TauCeti.qPochhammer Q Q m|
  have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨S₀ + Real.exp (1 / (1 - Q)) * (‖TauCeti.qPochhammerInf Q Q‖ / 2)⁻¹, by positivity,
    fun m ↦ ?_⟩
  rw [prod_qBracket_div_eq_qPochhammer_div hQ_lt.ne α m]
  by_cases hm : m < M₀
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact Finset.single_le_sum (f := fun j ↦
      |TauCeti.qPochhammer (Q ^ α) Q j / TauCeti.qPochhammer Q Q j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hm)
  · push Not at hm
    refine le_trans ?_ (le_add_of_nonneg_left hS₀_nonneg)
    rw [abs_div, div_eq_mul_inv]
    exact mul_le_mul (abs_qPochhammer_pow_le_exp hQ_pos hQ_lt α m)
      (inv_anti₀ (half_pos (norm_pos_iff.mpr hden_ne)) (hM₀ m hm))
      (inv_nonneg.mpr (abs_nonneg _)) (Real.exp_pos _).le

/-- Full summability of `luoBernoulliTerm k Q α t lam` for all `k α : ℕ`, `0 < Q < 1`,
`|lam * Q| < 1`, and `t : ℝ` (`main.tex` line 293). -/
theorem summable_luoBernoulliTerm (k : ℕ) {Q : ℝ} (hQ_pos : 0 < Q) (hQ_lt : Q < 1)
    (α : ℕ) (t lam : ℝ) (hlam : |lam * Q| < 1) :
    Summable (luoBernoulliTerm k Q α t lam) := by
  obtain ⟨D, hD_pos, hD⟩ := abs_prod_qBracket_div_le hQ_pos hQ_lt α
  set C : ℝ := (k.descFactorial α : ℝ) * D * Q ^ t * ((1 + Q ^ t) / (1 - Q)) ^ (k - α)
  have hgeom : Summable (fun m : ℕ ↦ C * |lam * Q| ^ m) :=
    (summable_geometric_of_lt_one (abs_nonneg _) hlam).mul_left C
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [Real.norm_eq_abs, luoBernoulliTerm_def, Real.rpow_add hQ_pos (m : ℝ) t, Real.rpow_natCast]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [abs_of_pos (Real.rpow_pos_of_pos hQ_pos t), abs_of_pos hQ_pos, mul_pow]
  have hbr : |qBracket Q ((m : ℝ) + t)| ^ (k - α) ≤ ((1 + Q ^ t) / (1 - Q)) ^ (k - α) :=
    pow_le_pow_left₀ (abs_nonneg _) (norm_qBracket_nat_add_le hQ_pos hQ_lt t m) (k - α)
  calc (k.descFactorial α : ℝ) *
        |∏ j ∈ Finset.range m, (qBracket Q ((α : ℝ) + (j : ℝ)) / qBracket Q ((j : ℝ) + 1))| *
        |lam| ^ m * (Q ^ m * Q ^ t) * |qBracket Q ((m : ℝ) + t)| ^ (k - α)
      = ((k.descFactorial α : ℝ) *
          |∏ j ∈ Finset.range m, (qBracket Q ((α : ℝ) + (j : ℝ)) / qBracket Q ((j : ℝ) + 1))|) *
          Q ^ t * |qBracket Q ((m : ℝ) + t)| ^ (k - α) * (|lam| ^ m * Q ^ m) := by ring
    _ ≤ ((k.descFactorial α : ℝ) * D) * Q ^ t * ((1 + Q ^ t) / (1 - Q)) ^ (k - α) *
          (|lam| ^ m * Q ^ m) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ hbr (pow_nonneg (abs_nonneg _) _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD m) (Nat.cast_nonneg _))
          (Real.rpow_pos_of_pos hQ_pos t).le
    _ = C * (|lam| ^ m * Q ^ m) := by simp only [C]

private lemma summable_double_luoGen {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1)
    (α : ℕ) (t lam z : ℝ) (hlam : |lam * q| < 1) :
    Summable fun p : ℕ × ℕ ↦
      |(∏ j ∈ Finset.range p.1, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
        lam ^ p.1 * q ^ ((p.1 : ℝ) + t) *
        ((qBracket q ((p.1 : ℝ) + t) * z) ^ p.2 / (p.2.factorial : ℝ))| := by
  obtain ⟨D, hD_pos, hD⟩ := abs_prod_qBracket_div_le hq_pos hq_lt α
  set B : ℝ := ((1 + q ^ t) / (1 - q)) * |z|
  have h1 : Summable fun m : ℕ ↦ D * q ^ t * |lam * q| ^ m :=
    (summable_geometric_of_lt_one (abs_nonneg _) hlam).mul_left (D * q ^ t)
  have h2 : Summable fun n : ℕ ↦ B ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial B
  have hprod_sum : Summable fun p : ℕ × ℕ ↦
      (D * q ^ t * |lam * q| ^ p.1) * (B ^ p.2 / (p.2.factorial : ℝ)) :=
    h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) hprod_sum
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos hq_pos ((p.1 : ℝ) + t)),
    abs_of_pos (show (0 : ℝ) < (p.2.factorial : ℝ) by positivity),
    Real.rpow_add hq_pos (p.1 : ℝ) t, Real.rpow_natCast]
  have hlamQ : |lam| ^ p.1 * q ^ p.1 = |lam * q| ^ p.1 := by
    rw [← mul_pow, abs_mul, abs_of_pos hq_pos]
  have hB : |qBracket q ((p.1 : ℝ) + t) * z| ≤ B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (norm_qBracket_nat_add_le hq_pos hq_lt t p.1) (abs_nonneg z)
  calc |∏ j ∈ Finset.range p.1, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))| *
        |lam| ^ p.1 * (q ^ p.1 * q ^ t) * (|qBracket q ((p.1 : ℝ) + t) * z| ^ p.2 /
          (p.2.factorial : ℝ))
      = |∏ j ∈ Finset.range p.1, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))| *
          q ^ t * |lam * q| ^ p.1 * (|qBracket q ((p.1 : ℝ) + t) * z| ^ p.2 /
          (p.2.factorial : ℝ)) := by
        rw [← hlamQ]; ring
    _ ≤ (D * q ^ t * |lam * q| ^ p.1) * (B ^ p.2 / (p.2.factorial : ℝ)) := by
        refine mul_le_mul ?_ (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hB p.2) (by positivity))
          (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD p.1)
          (Real.rpow_pos_of_pos hq_pos t).le) (pow_nonneg (abs_nonneg _) _)

/-- **Generating function of `luoBernoulliBase`** (`main.tex` line 293): for `0 < q < 1`,
`|lam * q| < 1`, `α : ℕ`, and `t z : ℝ`,
`\sum_{k=0}^\infty B_{k; q}^{(\alpha)}(t; \lambda) z^k / k! =
(-z)^\alpha \sum_{m=0}^\infty (\prod_{j=0}^{m-1} [\alpha + j]_q / [j + 1]_q)
\lambda^m q^{m + t} \exp([m + t]_q z)`. -/
theorem luoBernoulliBase_hasSum_exp {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1)
    (α : ℕ) (t lam z : ℝ) (hlam : |lam * q| < 1) :
    HasSum (fun k : ℕ ↦ luoBernoulliBase k q α t lam * (z ^ k / (k.factorial : ℝ)))
      ((-z) ^ α * ∑' m : ℕ,
        (∏ j ∈ Finset.range m, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
          lam ^ m * q ^ ((m : ℝ) + t) * Real.exp (qBracket q ((m : ℝ) + t) * z)) := by
  let g : ℕ → ℕ → ℝ := fun m j ↦
    (∏ i ∈ Finset.range m, (qBracket q ((α : ℝ) + (i : ℝ)) / qBracket q ((i : ℝ) + 1))) *
      lam ^ m * q ^ ((m : ℝ) + t) * ((qBracket q ((m : ℝ) + t) * z) ^ j / (j.factorial : ℝ))
  have hg_abs : Summable (fun p : ℕ × ℕ ↦ ‖g p.1 p.2‖) := by
    simpa only [Real.norm_eq_abs] using summable_double_luoGen hq_pos hq_lt α t lam z hlam
  have hg_sum : Summable (Function.uncurry g) := hg_abs.of_norm
  have hcomm : ∑' j : ℕ, ∑' m : ℕ, g m j = ∑' m : ℕ, ∑' j : ℕ, g m j :=
    hg_sum.tsum_comm
  have hrow_hasSum : ∀ m : ℕ, HasSum (g m)
      ((∏ i ∈ Finset.range m, (qBracket q ((α : ℝ) + (i : ℝ)) / qBracket q ((i : ℝ) + 1))) *
        lam ^ m * q ^ ((m : ℝ) + t) * Real.exp (qBracket q ((m : ℝ) + t) * z)) := by
    intro m
    have hexp : HasSum (fun j : ℕ ↦ (qBracket q ((m : ℝ) + t) * z) ^ j / (j.factorial : ℝ))
        (Real.exp (qBracket q ((m : ℝ) + t) * z)) := by
      simpa only [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (qBracket q ((m : ℝ) + t) * z)
    exact hexp.mul_left _
  have hrow_tsum : ∀ m : ℕ, (∑' j : ℕ, g m j) =
      (∏ i ∈ Finset.range m, (qBracket q ((α : ℝ) + (i : ℝ)) / qBracket q ((i : ℝ) + 1))) *
        lam ^ m * q ^ ((m : ℝ) + t) * Real.exp (qBracket q ((m : ℝ) + t) * z) :=
    fun m ↦ (hrow_hasSum m).tsum_eq
  have hcol_sum : Summable fun j : ℕ ↦ ∑' m : ℕ, g m j := hg_sum.prod_symm.prod
  have hcol_hasSum : HasSum (fun j : ℕ ↦ (-z) ^ α * ∑' m : ℕ, g m j)
      ((-z) ^ α * ∑' m : ℕ,
        (∏ i ∈ Finset.range m, (qBracket q ((α : ℝ) + (i : ℝ)) / qBracket q ((i : ℝ) + 1))) *
          lam ^ m * q ^ ((m : ℝ) + t) * Real.exp (qBracket q ((m : ℝ) + t) * z)) := by
    have hsum_jm := hcol_sum.hasSum
    rw [hcomm] at hsum_jm
    simp_rw [hrow_tsum] at hsum_jm
    exact hsum_jm.mul_left ((-z) ^ α)
  have heq : (fun k : ℕ ↦ luoBernoulliBase k q α t lam * (z ^ k / (k.factorial : ℝ))) =
      fun k : ℕ ↦ if k < α then 0 else (-z) ^ α * ∑' m : ℕ, g m (k - α) := by
    ext k
    split_ifs with hlt
    · rw [luoBernoulliBase_def]
      have h0 : ∀ m : ℕ, luoBernoulliTerm k q α t lam m = 0 :=
        fun m ↦ luoBernoulliTerm_of_lt hlt q t lam m
      simp [h0]
    · push Not at hlt
      have hsub_add : (k - α) + α = k := Nat.sub_add_cancel hlt
      have hfac : (k.descFactorial α : ℝ) / (k.factorial : ℝ) =
          1 / ((k - α).factorial : ℝ) := by
        have hnat := Nat.factorial_mul_descFactorial hlt
        have hpos_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hpos_sub : (0 : ℝ) < ((k - α).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (k - α))
        have hcast : ((k - α).factorial : ℝ) * (k.descFactorial α : ℝ) = (k.factorial : ℝ) := by
          exact_mod_cast hnat
        field_simp [hpos_k.ne', hpos_sub.ne']
        linarith
      have hpow_z : (-z) ^ α * z ^ (k - α) = (-1 : ℝ) ^ α * z ^ k := by
        rw [show (-z) = (-1 : ℝ) * z by ring, mul_pow, mul_assoc, ← pow_add,
          add_comm α (k - α), hsub_add]
      rw [luoBernoulliBase_def, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      simp only [g, luoBernoulliTerm_def]
      rw [mul_pow]
      calc (-1 : ℝ) ^ α * (k.descFactorial α : ℝ) *
            (∏ j ∈ Finset.range m, (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
            lam ^ m * q ^ ((m : ℝ) + t) * qBracket q ((m : ℝ) + t) ^ (k - α) *
            (z ^ k / (k.factorial : ℝ))
          = ((-1 : ℝ) ^ α * z ^ k) * ((k.descFactorial α : ℝ) / (k.factorial : ℝ)) *
              ((∏ j ∈ Finset.range m,
                  (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
                lam ^ m * q ^ ((m : ℝ) + t) * qBracket q ((m : ℝ) + t) ^ (k - α)) := by ring
        _ = ((-z) ^ α * z ^ (k - α)) * (1 / ((k - α).factorial : ℝ)) *
              ((∏ j ∈ Finset.range m,
                  (qBracket q ((α : ℝ) + (j : ℝ)) / qBracket q ((j : ℝ) + 1))) *
                lam ^ m * q ^ ((m : ℝ) + t) * qBracket q ((m : ℝ) + t) ^ (k - α)) := by
            rw [hpow_z, hfac]
        _ = (-z) ^ α *
              ((∏ i ∈ Finset.range m,
                  (qBracket q ((α : ℝ) + (i : ℝ)) / qBracket q ((i : ℝ) + 1))) *
                lam ^ m * q ^ ((m : ℝ) + t) *
                (qBracket q ((m : ℝ) + t) ^ (k - α) * z ^ (k - α) / ((k - α).factorial : ℝ))) := by
            ring
  rw [heq]
  let e : ℕ ↪ ℕ := ⟨fun j ↦ j + α, fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hcomp := (hasSum_extend_zero (e.injective)).mpr hcol_hasSum
  refine hcomp.congr_fun fun k ↦ ?_
  split_ifs with hlt
  · rw [Function.extend_apply' _ _ k ?_]
    · rfl
    · rintro ⟨j, hj⟩
      change j + α = k at hj
      omega
  · push Not at hlt
    have hk : e (k - α) = k := Nat.sub_add_cancel hlt
    conv_rhs => rw [← hk]
    rw [e.injective.extend_apply]

/-- Difference recurrence for the base series `luoBernoulliBase` (`main.tex` lines 293–297):
`\lambda Q^{\alpha - 1} B_{k; Q}^{(\alpha)}(t + 1; \lambda) - B_{k; Q}^{(\alpha)}(t; \lambda) =
k B_{k - 1; Q}^{(\alpha - 1)}(t; \lambda)`. -/
theorem luoBernoulliBase_diff_eq (k : ℕ) {Q : ℝ} (hQ_pos : 0 < Q) (hQ : Q ≠ 1)
    {α : ℕ} (hα : 1 ≤ α) (t lam : ℝ)
    (hsum1 : Summable (luoBernoulliTerm k Q α (t + 1) lam))
    (hsum0 : Summable (luoBernoulliTerm k Q α t lam)) :
    lam * Q ^ ((α : ℝ) - 1) * luoBernoulliBase k Q α (t + 1) lam -
        luoBernoulliBase k Q α t lam =
      (k : ℝ) * luoBernoulliBase (k - 1) Q (α - 1) t lam := by
  rcases k with _ | k
  · simp [luoBernoulliBase_def, luoBernoulliTerm_of_lt hα]
  simp only [Nat.add_sub_cancel]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [luoBernoulliBase_def, luoBernoulliBase_def, luoBernoulliBase_def]
  have hsum0_shift : Summable (fun m : ℕ ↦ luoBernoulliTerm (k + 1) Q α t lam (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum0
  have hsum_diff :
      Summable (fun m : ℕ ↦
        lam * Q ^ ((α : ℝ) - 1) * luoBernoulliTerm (k + 1) Q α (t + 1) lam m -
          luoBernoulliTerm (k + 1) Q α t lam (m + 1)) :=
    (hsum1.mul_left (lam * Q ^ ((α : ℝ) - 1))).sub hsum0_shift
  have hsum_rhs_shift :
      Summable (fun m : ℕ ↦ luoBernoulliTerm k Q (α - 1) t lam (m + 1)) := by
    have hmul :
        Summable (fun m : ℕ ↦
          ((k + 1 : ℕ) : ℝ) * luoBernoulliTerm k Q (α - 1) t lam (m + 1)) := by
      refine hsum_diff.congr fun m ↦ ?_
      exact luoBernoulliTerm_shift_sub (k + 1) hQ_pos hQ hα t lam m
    refine (hmul.mul_left ((k + 1 : ℕ) : ℝ)⁻¹).congr fun m ↦ ?_
    exact inv_mul_cancel_left₀ hk_ne _
  have hsum_rhs : Summable (luoBernoulliTerm k Q (α - 1) t lam) :=
    (summable_nat_add_iff 1).mp hsum_rhs_shift
  have hsub_tsum := (hsum1.mul_left (lam * Q ^ ((α : ℝ) - 1))).tsum_sub hsum0_shift
  rw [tsum_mul_left] at hsub_tsum
  have h0_split := hsum0.tsum_eq_zero_add
  have hrhs_split := hsum_rhs.tsum_eq_zero_add
  have htsum_eq :
      (∑' m : ℕ,
          (lam * Q ^ ((α : ℝ) - 1) * luoBernoulliTerm (k + 1) Q α (t + 1) lam m -
            luoBernoulliTerm (k + 1) Q α t lam (m + 1))) =
        ((k + 1 : ℕ) : ℝ) * ∑' m : ℕ, luoBernoulliTerm k Q (α - 1) t lam (m + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    exact luoBernoulliTerm_shift_sub (k + 1) hQ_pos hQ hα t lam m
  have hzero := neg_luoBernoulliTerm_zero (k + 1) Q hα t lam
  simp only [Nat.add_sub_cancel] at hzero
  rw [h0_split, hrhs_split, mul_add]
  linarith

/-- **Equation (9)** (`main.tex` line 297): the difference relation for the generalized
Apostol–Bernoulli functions `B_{n; q^l; y}^{(\alpha)}(t; \lambda)`:
`\lambda q^{l (\alpha - 1)} B_{n; q^l; y}^{(\alpha)}(t + 1; \lambda) -
B_{n; q^l; y}^{(\alpha)}(t; \lambda) = n [l]_q B_{n - 1; q^l; y}^{(\alpha - 1)}(t; \lambda)`. -/
theorem luoBernoulli_diff_eq {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1)
    {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) (t lam : ℝ)
    (hsum1 : ∀ k ≤ n, Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α t lam))
    (hsum0 : ∀ k ≤ n, Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α (t - 1) lam)) :
    lam * q ^ ((l : ℝ) * ((α : ℝ) - 1)) * luoBernoulli n q l y α (t + 1) lam -
        luoBernoulli n q l y α t lam =
      (n : ℝ) * qBracket q l * luoBernoulli (n - 1) q l y (α - 1) t lam := by
  have hQ_pos : 0 < q ^ (l : ℝ) := Real.rpow_pos_of_pos hq_pos (l : ℝ)
  have hQ_ne : q ^ (l : ℝ) ≠ 1 := by
    intro hpow
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · have : q ^ (l : ℝ) < 1 := Real.rpow_lt_one hq_pos.le hlt hl_pos
      linarith
    · have : 1 < q ^ (l : ℝ) := Real.one_lt_rpow hgt hl_pos
      linarith
  have hQ_pow : q ^ ((l : ℝ) * ((α : ℝ) - 1)) = (q ^ (l : ℝ)) ^ ((α : ℝ) - 1) :=
    Real.rpow_mul hq_pos.le (l : ℝ) ((α : ℝ) - 1)
  rw [luoBernoulli_add_one, luoBernoulli_def, luoBernoulli_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm :
      ∀ k ∈ Finset.range (n + 1),
        lam * q ^ ((l : ℝ) * ((α : ℝ) - 1)) *
            ((n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
              qBracket q (l : ℝ) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α t lam) -
          (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
            qBracket q (l : ℝ) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α (t - 1) lam =
        (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
          qBracket q (l : ℝ) ^ k *
          ((k : ℝ) * luoBernoulliBase (k - 1) (q ^ (l : ℝ)) (α - 1) (t - 1) lam) := by
    intro k hk
    rw [Finset.mem_range_succ_iff] at hk
    have hsum1' : Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α ((t - 1) + 1) lam) := by
      simpa only [sub_add_cancel] using hsum1 k hk
    have hbase := luoBernoulliBase_diff_eq k hQ_pos hQ_ne hα (t - 1) lam hsum1' (hsum0 k hk)
    rw [sub_add_cancel] at hbase
    rw [hQ_pow]
    calc
      lam * (q ^ (l : ℝ)) ^ ((α : ℝ) - 1) *
            ((n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
              qBracket q (l : ℝ) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α t lam) -
          (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
            qBracket q (l : ℝ) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) α (t - 1) lam
        = (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
            qBracket q (l : ℝ) ^ k *
            (lam * (q ^ (l : ℝ)) ^ ((α : ℝ) - 1) *
              luoBernoulliBase k (q ^ (l : ℝ)) α t lam -
              luoBernoulliBase k (q ^ (l : ℝ)) α (t - 1) lam) := by ring
      _ = (n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - (α : ℝ) + 1) * y) *
            qBracket q (l : ℝ) ^ k *
            ((k : ℝ) * luoBernoulliBase (k - 1) (q ^ (l : ℝ)) (α - 1) (t - 1) lam) := by
        rw [hbase]
  rw [Finset.sum_congr rfl hterm]
  rcases n with _ | n
  · omega
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hchoose :
      ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have hcast_exp :
      ((k + 1 : ℕ) : ℝ) - (α : ℝ) + 1 = (k : ℝ) - ((α - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hα]
    push_cast
    ring
  rw [hcast_exp, pow_succ (qBracket q (l : ℝ)) k]
  calc
    ((n + 1).choose (k + 1) : ℝ) *
        q ^ ((l : ℝ) * ((k : ℝ) - ((α - 1 : ℕ) : ℝ) + 1) * y) *
        (qBracket q (l : ℝ) ^ k * qBracket q (l : ℝ)) *
        (((k + 1 : ℕ) : ℝ) * luoBernoulliBase k (q ^ (l : ℝ)) (α - 1) (t - 1) lam)
      = (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * qBracket q (l : ℝ) *
          (q ^ ((l : ℝ) * ((k : ℝ) - ((α - 1 : ℕ) : ℝ) + 1) * y) *
            qBracket q (l : ℝ) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) (α - 1) (t - 1) lam) := by
          ring
    _ = ((n + 1 : ℕ) : ℝ) * qBracket q (l : ℝ) *
          ((n.choose k : ℝ) * q ^ ((l : ℝ) * ((k : ℝ) - ((α - 1 : ℕ) : ℝ) + 1) * y) *
            qBracket q (l : ℝ) ^ k * luoBernoulliBase k (q ^ (l : ℝ)) (α - 1) (t - 1) lam) := by
      rw [hchoose]
      ring

/-- **Equation (9)** (`main.tex` line 297) in the convergent regime `0 < q < 1` and
`|\lambda q^l| < 1`, without external `Summable` hypotheses. -/
theorem luoBernoulli_diff_eq_of_lt_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q)
    (hq_lt : q < 1) {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) (t lam : ℝ)
    (hlam : |lam * q ^ l| < 1) :
    lam * q ^ ((l : ℝ) * ((α : ℝ) - 1)) * luoBernoulli n q l y α (t + 1) lam -
        luoBernoulli n q l y α t lam =
      (n : ℝ) * qBracket q l * luoBernoulli (n - 1) q l y (α - 1) t lam := by
  have hQ_pos : 0 < q ^ (l : ℝ) := Real.rpow_pos_of_pos hq_pos (l : ℝ)
  have hQ_lt : q ^ (l : ℝ) < 1 :=
    Real.rpow_lt_one hq_pos.le hq_lt (Nat.cast_pos.mpr (by omega))
  have hlamQ : |lam * q ^ (l : ℝ)| < 1 := by
    rwa [Real.rpow_natCast]
  exact luoBernoulli_diff_eq hn hq_pos hq_lt.ne hl y hα t lam
    (fun k _ ↦ summable_luoBernoulliTerm k hQ_pos hQ_lt α t lam hlamQ)
    (fun k _ ↦ summable_luoBernoulliTerm k hQ_pos hQ_lt α (t - 1) lam hlamQ)

/-- The floor-shifted test function `f(i) = c^{\lfloor (x + i) / m \rfloor} B(i / m)` of Section 3
(`main.tex` line 301). -/
noncomputable def bernoulliFloorShift (B : ℝ → ℝ) (c x : ℝ) (m i : ℕ) : ℝ :=
  c ^ ⌊(x + (i : ℝ)) / (m : ℝ)⌋ * B ((i : ℝ) / (m : ℝ))

theorem bernoulliFloorShift_def (B : ℝ → ℝ) (c x : ℝ) (m i : ℕ) :
    bernoulliFloorShift B c x m i =
      c ^ ⌊(x + (i : ℝ)) / (m : ℝ)⌋ * B ((i : ℝ) / (m : ℝ)) := by rfl

/-- Step difference identity for `bernoulliFloorShift` (`main.tex` line 305):
`f(i + m) - f(i) = c^{\lfloor (x + i) / m \rfloor} (c B(i / m + 1) - B(i / m))`. -/
theorem bernoulliFloorShift_add_sub (B : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ)
    {m : ℕ} (hm_pos : 0 < m) (i : ℕ) :
    bernoulliFloorShift B c x m (i + m) - bernoulliFloorShift B c x m i =
      c ^ ⌊(x + (i : ℝ)) / (m : ℝ)⌋ *
        (c * B ((i : ℝ) / (m : ℝ) + 1) - B ((i : ℝ) / (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hdiv1 : (x + ((i + m : ℕ) : ℝ)) / (m : ℝ) = (x + (i : ℝ)) / (m : ℝ) + 1 := by
    push_cast
    field_simp [hm_ne]
    ring
  have hdiv2 : ((i + m : ℕ) : ℝ) / (m : ℝ) = (i : ℝ) / (m : ℝ) + 1 := by
    push_cast
    field_simp [hm_ne]
  rw [bernoulliFloorShift_def, bernoulliFloorShift_def, hdiv1, hdiv2, Int.floor_add_one,
    zpow_add_one₀ hc]
  ring

/-- Equation (305) of `main.tex`: applying `bernoulliFloorShift_add_sub` with
`c = \lambda q^{l (\alpha - 1)}` and `B(t) = B_{n; q^l; y}^{(\alpha)}(t; \lambda)` via Equation (9)
yields `f(i + m) - f(i) = (\lambda q^{l (\alpha - 1)})^{\lfloor (x + i) / m \rfloor}
n [l]_q B_{n - 1; q^l; y}^{(\alpha - 1)}(i / m; \lambda)`. -/
theorem luoBernoulli_floorShift_sub {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1)
    {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) {lam : ℝ} (hlam : lam ≠ 0)
    (x : ℝ) {m : ℕ} (hm_pos : 0 < m) (i : ℕ)
    (hsum1 : ∀ k ≤ n,
      Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α ((i : ℝ) / (m : ℝ)) lam))
    (hsum0 : ∀ k ≤ n,
      Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α ((i : ℝ) / (m : ℝ) - 1) lam)) :
    bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
        (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m (i + m) -
      bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
        (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m i =
      (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ ⌊(x + (i : ℝ)) / (m : ℝ)⌋ *
        ((n : ℝ) * qBracket q l *
          luoBernoulli (n - 1) q l y (α - 1) ((i : ℝ) / (m : ℝ)) lam) := by
  have hc : lam * q ^ ((l : ℝ) * ((α : ℝ) - 1)) ≠ 0 :=
    mul_ne_zero hlam (Real.rpow_pos_of_pos hq_pos _).ne'
  rw [bernoulliFloorShift_add_sub _ hc x hm_pos i,
    luoBernoulli_diff_eq hn hq_pos hq hl y hα ((i : ℝ) / (m : ℝ)) lam hsum1 hsum0]

/-- The generalized Apostol–Bernoulli specialization of the Gassert–Shor formula (3)
(`main.tex` lines 309–312). -/
theorem gassert_shor_luoBernoulli {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q) (hq : q ≠ 1)
    {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ)
    (hsum1 : ∀ c ∈ gapFinset S, ∀ k ≤ n,
      Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α ((c : ℝ) / (m : ℝ)) lam))
    (hsum0 : ∀ c ∈ gapFinset S, ∀ k ≤ n,
      Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α ((c : ℝ) / (m : ℝ) - 1) lam)) :
    (n : ℝ) * qBracket q l *
        ∑ c ∈ gapFinset S,
          (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ ⌊(x + (c : ℝ)) / (m : ℝ)⌋ *
            luoBernoulli (n - 1) q l y (α - 1) ((c : ℝ) / (m : ℝ)) lam =
      ∑ i ∈ residueRange m,
        (bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
            (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m (aperyMin S m i) -
          bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
            (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m i) := by
  let f := bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
    (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m
  rw [← gassert_shor_formula hS hm hm_pos f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  dsimp only [f]
  rw [luoBernoulli_floorShift_sub hn hq_pos hq hl y hα hlam x hm_pos c
    (hsum1 c hc) (hsum0 c hc)]
  ring

/-- The generalized Apostol–Bernoulli specialization of the Gassert–Shor formula (3)
(`main.tex` lines 309–312) in the convergent regime `0 < q < 1` and `|\lambda q^l| < 1`,
requiring no external `Summable` hypotheses. -/
theorem gassert_shor_luoBernoulli_of_lt_one {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1)
    {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) {lam : ℝ} (hlam0 : lam ≠ 0)
    (hlam : |lam * q ^ l| < 1) (x : ℝ) :
    (n : ℝ) * qBracket q l *
        ∑ c ∈ gapFinset S,
          (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ ⌊(x + (c : ℝ)) / (m : ℝ)⌋ *
            luoBernoulli (n - 1) q l y (α - 1) ((c : ℝ) / (m : ℝ)) lam =
      ∑ i ∈ residueRange m,
        (bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
            (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m (aperyMin S m i) -
          bernoulliFloorShift (fun t ↦ luoBernoulli n q l y α t lam)
            (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) x m i) := by
  have hQ_pos : 0 < q ^ (l : ℝ) := Real.rpow_pos_of_pos hq_pos (l : ℝ)
  have hQ_lt : q ^ (l : ℝ) < 1 :=
    Real.rpow_lt_one hq_pos.le hq_lt (Nat.cast_pos.mpr (by omega))
  have hlamQ : |lam * q ^ (l : ℝ)| < 1 := by
    rwa [Real.rpow_natCast]
  exact gassert_shor_luoBernoulli hS hm hm_pos hn hq_pos hq_lt.ne hl y hα hlam0 x
    (fun c _ k _ ↦ summable_luoBernoulliTerm k hQ_pos hQ_lt α ((c : ℝ) / (m : ℝ)) lam hlamQ)
    (fun c _ k _ ↦ summable_luoBernoulliTerm k hQ_pos hQ_lt α ((c : ℝ) / (m : ℝ) - 1) lam hlamQ)

/-! ## Section 4: Multiplicative Canonical-Path Identity and Proposition 6 -/

/-- Multiplicative variant of Equation (5) along the canonical path (`main.tex` line 338):
`\prod_{i=1}^n H(S_i) / H(S_{i-1}) = H(S) / H(\mathbb{Z}_{\ge 0})`. -/
theorem prod_Icc_canonicalPath_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {K : Type*} [Field K] (H : AddSubmonoid ℕ → K)
    (hH : ∀ i ≤ S.numericalGenus, H (canonicalPath S i) ≠ 0) :
    ∏ i ∈ Finset.Icc 1 S.numericalGenus,
        (H (canonicalPath S i) / H (canonicalPath S (i - 1))) =
      H S / H ⊤ := by
  have hrange := prod_path_div (canonicalPath S) H S.numericalGenus hH
  rw [canonicalPath_genus, canonicalPath_zero hS] at hrange
  rw [← hrange]
  refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Nat.sub_add_cancel hi.1]

/-- For any numerical semigroup `V` and positive `m`, `0 ∈ V^{(m)}`. -/
theorem zero_mem_aperyFinset {V : AddSubmonoid ℕ} (hV : V.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) :
    0 ∈ aperyFinset V m := by
  rw [mem_aperyFinset_iff hV, AddSubmonoid.mem_aperySet_iff_sub_notMem]
  refine ⟨V.zero_mem, fun hle _ ↦ by omega⟩

/-- For `1 ≤ i ≤ S.numericalGenus`, the gap `c_i = F(S_i)` is positive (`c_i ≠ 0`). -/
theorem canonicalGap_ne_zero {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalGap S i ≠ 0 := by
  intro h0
  have hSi := isNumericalSemigroup_canonicalPath hS i
  have hne := canonicalPath_ne_top hS hi_pos hi
  have hnot := AddSubmonoid.numericalFrobenius_toNat_notMem hSi hne
  rw [← canonicalGap_def, h0] at hnot
  exact hnot (canonicalPath S i).zero_mem

theorem canonicalGap_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    0 < canonicalGap S i :=
  Nat.pos_of_ne_zero (canonicalGap_ne_zero hS hi_pos hi)

/-- For `1 ≤ i ≤ S.numericalGenus` and `0 < m`, `0 ∈ T_i = canonicalSharedApery S m i`. -/
theorem zero_mem_canonicalSharedApery {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) {i : ℕ} :
    0 ∈ canonicalSharedApery S m i := by
  rw [canonicalSharedApery_def, Finset.mem_erase]
  exact ⟨by omega, zero_mem_aperyFinset (isNumericalSemigroup_canonicalPath hS i) hm_pos⟩

theorem aperyFinset_canonicalPath_erase_zero {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    (aperyFinset (canonicalPath S i) m).erase 0 =
      insert (canonicalGap S i + m) ((canonicalSharedApery S m i).erase 0) := by
  rw [aperyFinset_canonicalPath_eq_insert hS hm_pos hi_pos hi,
    Finset.erase_insert_of_ne (by omega)]

theorem aperyFinset_canonicalPath_sub_one_erase_zero {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    (aperyFinset (canonicalPath S (i - 1)) m).erase 0 =
      insert (canonicalGap S i) ((canonicalSharedApery S m i).erase 0) := by
  have hc0 : canonicalGap S i ≠ 0 := canonicalGap_ne_zero hS hi_pos hi
  rw [aperyFinset_canonicalPath_sub_one_eq_insert hS hm hm_pos hi_pos hi,
    Finset.erase_insert_of_ne (by omega)]

private lemma sum_pow_pos_of_mem_powersetCard_erase_zero {A : Finset ℕ} {p : ℕ} (hp : 1 ≤ p)
    {I : Finset ℕ} (hI : I ∈ (A.erase 0).powersetCard p) (k : ℕ) :
    0 < ∑ a ∈ I, (a : ℝ) ^ k := by
  rw [Finset.mem_powersetCard] at hI
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  refine Finset.sum_pos (fun a ha ↦ ?_) hne
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp (hI.1 ha)).1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
  exact pow_pos ha_pos k

private lemma prod_powersetCard_insert_sum_pow {A : Finset ℕ} {x : ℕ} (hx : x ∉ A)
    {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (∏ I ∈ (insert x A).powersetCard p, ∑ a ∈ I, (a : ℝ) ^ k) =
      (∏ I ∈ A.powersetCard p, ∑ a ∈ I, (a : ℝ) ^ k) *
        ∏ J ∈ A.powersetCard (p - 1), ((∑ a ∈ J, (a : ℝ) ^ k) + (x : ℝ) ^ k) := by
  rcases p with _ | p
  · omega
  have hdisj : Disjoint (A.powersetCard (p + 1)) ((A.powersetCard p).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    rw [Finset.mem_powersetCard] at hI₁
    rw [Finset.mem_image] at hI₂
    rcases hI₂ with ⟨J, _, rfl⟩
    exact hx (hI₁.1 (Finset.mem_insert_self x J))
  rw [Finset.powersetCard_succ_insert hx, Finset.prod_union hdisj]
  simp only [Nat.add_sub_cancel]
  congr 1
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun J hJ ↦ ?_
    rw [Finset.mem_powersetCard] at hJ
    have hxJ : x ∉ J := fun h ↦ hx (hJ.1 h)
    rw [Finset.sum_insert hxJ, add_comm]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hJ₁ hJ₂
    have hx₁ : x ∉ J₁ := fun h ↦ hx (hJ₁.1 h)
    have hx₂ : x ∉ J₂ := fun h ↦ hx (hJ₂.1 h)
    have herase := congrArg (fun S : Finset ℕ ↦ S.erase x) heq
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using herase

private lemma add_pow_sub_left_eq_sum_Icc (c m : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (c + m) ^ k = c ^ k + ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * c ^ (k - j) * m ^ j := by
  rw [add_comm c m, add_pow]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 ((k - 1) + 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Nat.sub_add_cancel hk] at hrange
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Proposition 6** (`main.tex` lines 320–323): for a numerical semigroup `S`, `m ∈ S`,
`k ≥ 1`, and `1 ≤ p < m`,
`\prod_{i=1}^n \prod_{J \subset T_i \setminus \{0\}, |J| = p - 1}
(1 + (\sum_{j=1}^k \binom{k}{j} c_i^{k - j} m^j) / (\sum_{a \in J} a^k + c_i^k))
= (\prod_{I \subset S^{(m)} \setminus \{0\}, |I| = p} \sum_{a \in I} a^k) /
(\prod_{I \subset I_m \setminus \{0\}, |I| = p} \sum_{a \in I} a^k)`. -/
theorem prop6_prod_pow_sum {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (hpm : p < m) :
    ∏ i ∈ Finset.Icc 1 S.numericalGenus,
        ∏ J ∈ ((canonicalSharedApery S m i).erase 0).powersetCard (p - 1),
          (1 + (∑ j ∈ Finset.Icc 1 k,
              (k.choose j : ℝ) * (canonicalGap S i : ℝ) ^ (k - j) * (m : ℝ) ^ j) /
            ((∑ a ∈ J, (a : ℝ) ^ k) + (canonicalGap S i : ℝ) ^ k)) =
      (∏ I ∈ ((aperyFinset S m).erase 0).powersetCard p, ∑ a ∈ I, (a : ℝ) ^ k) /
        ∏ I ∈ ((residueRange m).erase 0).powersetCard p, ∑ a ∈ I, (a : ℝ) ^ k := by
  have hm_pos : 0 < m := by omega
  let H : AddSubmonoid ℕ → ℝ :=
    fun V ↦ ∏ I ∈ ((aperyFinset V m).erase 0).powersetCard p, ∑ a ∈ I, (a : ℝ) ^ k
  have hH_ne : ∀ i ≤ S.numericalGenus, H (canonicalPath S i) ≠ 0 := by
    intro i _
    refine Finset.prod_ne_zero_iff.mpr fun I hI ↦ ?_
    exact (sum_pow_pos_of_mem_powersetCard_erase_zero hp hI k).ne'
  have hpath := prod_Icc_canonicalPath_div hS H hH_ne
  dsimp only [H] at hpath
  rw [aperyFinset_top] at hpath
  rw [← hpath]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  let A := (canonicalSharedApery S m i).erase 0
  have hcm_notMem : canonicalGap S i + m ∉ A := fun h ↦
    canonicalGap_add_notMem_canonicalSharedApery S m i (Finset.mem_of_mem_erase h)
  have hc_notMem : canonicalGap S i ∉ A := fun h ↦
    canonicalGap_notMem_canonicalSharedApery hS hm hm_pos hi.1 hi.2 (Finset.mem_of_mem_erase h)
  have hA_ne : (∏ I ∈ A.powersetCard p, ∑ a ∈ I, (a : ℝ) ^ k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun I hI ↦ ?_
    exact (sum_pow_pos_of_mem_powersetCard_erase_zero hp hI k).ne'
  rw [aperyFinset_canonicalPath_erase_zero hS hm_pos hi.1 hi.2,
    aperyFinset_canonicalPath_sub_one_erase_zero hS hm hm_pos hi.1 hi.2,
    prod_powersetCard_insert_sum_pow hcm_notMem hp k,
    prod_powersetCard_insert_sum_pow hc_notMem hp k,
    mul_div_mul_left _ _ hA_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun J _ ↦ ?_
  have hc_pos : (0 : ℝ) < (canonicalGap S i : ℝ) :=
    Nat.cast_pos.mpr (canonicalGap_pos hS hi.1 hi.2)
  have hJ_nonneg : 0 ≤ ∑ a ∈ J, (a : ℝ) ^ k :=
    Finset.sum_nonneg fun a _ ↦ by positivity
  have hden_ne : (∑ a ∈ J, (a : ℝ) ^ k) + (canonicalGap S i : ℝ) ^ k ≠ 0 :=
    (add_pos_of_nonneg_of_pos hJ_nonneg (pow_pos hc_pos k)).ne'
  push_cast
  rw [add_pow_sub_left_eq_sum_Icc (canonicalGap S i : ℝ) (m : ℝ) hk, ← add_assoc,
    add_div_eq_mul_add_div _ _ hden_ne, one_mul]

/-- **Specialization of Proposition 6 at `p = m - 1`** (`main.tex` lines 324–328):
for `m ≥ 2` and `k ≥ 1`,
`\prod_{i=1}^n (1 + (\sum_{j=1}^k \binom{k}{j} c_i^{k - j} m^j) / (\sum_{a \in T_i} a^k + c_i^k))
= (\sum_{a \in S^{(m)}} a^k) / (\sum_{a \in I_m} a^k)`. -/
theorem prop6_prod_pow_sum_sub_one {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm2 : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Icc 1 S.numericalGenus,
        (1 + (∑ j ∈ Finset.Icc 1 k,
            (k.choose j : ℝ) * (canonicalGap S i : ℝ) ^ (k - j) * (m : ℝ) ^ j) /
          ((∑ a ∈ canonicalSharedApery S m i, (a : ℝ) ^ k) + (canonicalGap S i : ℝ) ^ k)) =
      (∑ a ∈ aperyFinset S m, (a : ℝ) ^ k) / ∑ a ∈ residueRange m, (a : ℝ) ^ k := by
  have hm_pos : 0 < m := by omega
  have hp : 1 ≤ m - 1 := by omega
  have hpm : m - 1 < m := by omega
  have h0k : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  have hmain := prop6_prod_pow_sum hS hm hk hp hpm
  have hcard_S : ((aperyFinset S m).erase 0).card = m - 1 := by
    rw [Finset.card_erase_of_mem (zero_mem_aperyFinset hS hm_pos), card_aperyFinset hS hm]
  have hcard_I : ((residueRange m).erase 0).card = m - 1 := by
    rw [Finset.card_erase_of_mem (mem_residueRange_iff.mpr hm_pos), card_residueRange]
  have hsum_erase : ∀ A : Finset ℕ, ∑ a ∈ A.erase 0, (a : ℝ) ^ k = ∑ a ∈ A, (a : ℝ) ^ k := by
    intro A
    by_cases h0 : 0 ∈ A
    · rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 A),
        Finset.erase_insert (Finset.notMem_erase 0 A)]
      simp [h0k]
    · rw [Finset.erase_eq_of_notMem h0]
  have hrhs_S :
      (∏ I ∈ ((aperyFinset S m).erase 0).powersetCard (m - 1), ∑ a ∈ I, (a : ℝ) ^ k) =
        ∑ a ∈ aperyFinset S m, (a : ℝ) ^ k := by
    rw [← hcard_S, Finset.powersetCard_self, Finset.prod_singleton, hsum_erase]
  have hrhs_I :
      (∏ I ∈ ((residueRange m).erase 0).powersetCard (m - 1), ∑ a ∈ I, (a : ℝ) ^ k) =
        ∑ a ∈ residueRange m, (a : ℝ) ^ k := by
    rw [← hcard_I, Finset.powersetCard_self, Finset.prod_singleton, hsum_erase]
  rw [hrhs_S, hrhs_I] at hmain
  rw [← hmain]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hcard_T : ((canonicalSharedApery S m i).erase 0).card = m - 1 - 1 := by
    rw [Finset.card_erase_of_mem (zero_mem_canonicalSharedApery hS hm_pos),
      card_canonicalSharedApery hS hm hm_pos hi.1 hi.2]
  rw [← hcard_T, Finset.powersetCard_self, Finset.prod_singleton,
    hsum_erase (canonicalSharedApery S m i)]

private lemma prod_residueRange_erase_zero (m : ℕ) :
    (∏ a ∈ (residueRange m).erase 0, (a : ℝ)) = ((m - 1).factorial : ℝ) := by
  have hset : (residueRange m).erase 0 = Finset.Icc 1 (m - 1) := by
    ext a
    simp only [Finset.mem_erase, mem_residueRange_iff, Finset.mem_Icc]
    omega
  rw [hset]
  have hnat : ∏ a ∈ Finset.Icc 1 (m - 1), a = (m - 1).factorial := by
    generalize m - 1 = r
    induction r with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
  rw [← Nat.cast_prod, hnat]

/-- **Specialization of Proposition 6 at `p = 1`, general `k ≥ 1`** (`main.tex` lines 320–333):
for `m ≥ 2` and `k ≥ 1`,
`\prod_{i=1}^n (1 + (\sum_{j=1}^k \binom{k}{j} c_i^{k - j} m^j) / c_i^k) =
(\prod_{a \in S^{(m)} \setminus \{0\}} a^k) / ((m - 1)!)^k`. -/
theorem prop6_prod_one_add_pow_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm2 : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Icc 1 S.numericalGenus,
        (1 + (∑ j ∈ Finset.Icc 1 k,
            (k.choose j : ℝ) * (canonicalGap S i : ℝ) ^ (k - j) * (m : ℝ) ^ j) /
          (canonicalGap S i : ℝ) ^ k) =
      (∏ a ∈ (aperyFinset S m).erase 0, (a : ℝ) ^ k) / ((m - 1).factorial : ℝ) ^ k := by
  have hmain := prop6_prod_pow_sum hS hm hk le_rfl (by omega : 1 < m)
  have hpowk : ∀ A : Finset ℕ,
      (∏ I ∈ A.powersetCard 1, ∑ a ∈ I, (a : ℝ) ^ k) = ∏ a ∈ A, (a : ℝ) ^ k := by
    intro A
    rw [Finset.powersetCard_one, Finset.prod_map]
    simp
  rw [hpowk ((aperyFinset S m).erase 0), hpowk ((residueRange m).erase 0)] at hmain
  have hden : ∏ a ∈ (residueRange m).erase 0, (a : ℝ) ^ k = ((m - 1).factorial : ℝ) ^ k := by
    rw [Finset.prod_pow, prod_residueRange_erase_zero m]
  rw [hden] at hmain
  rw [← hmain]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Nat.sub_self, Finset.powersetCard_zero, Finset.prod_singleton,
    Finset.sum_empty, zero_add]

/-- **Specialization of Proposition 6 at `p = 1, k = 1`** (`main.tex` lines 329–333):
for `m ≥ 2`,
`\prod_{i=1}^n (1 + m / c_i) = (\prod_{a \in S^{(m)} \setminus \{0\}} a) / (m - 1)!`. -/
theorem prop6_prod_one_add_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm2 : 2 ≤ m) :
    ∏ i ∈ Finset.Icc 1 S.numericalGenus, (1 + (m : ℝ) / (canonicalGap S i : ℝ)) =
      (∏ a ∈ (aperyFinset S m).erase 0, (a : ℝ)) / ((m - 1).factorial : ℝ) := by
  have h := prop6_prod_one_add_pow_div hS hm hm2 le_rfl
  simpa using h

end Papers.arxiv_2012_11505
