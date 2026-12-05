module

public import Papers.arxiv_2012_06797.Examples
public import Papers.arxiv_2012_06797.DiscreteShadowing

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexamples for Source Discrepancies (`arXiv:2012.06797v1`)

Explicit counterexamples on canonical Banach spaces (`ℝ` and `EuclideanSpace ℝ (Fin 2)`) for
statement adjustments relative to `main.tex`:

1. **Example 4.2 (`main.tex`, lines 658 & 662)**: omitting `1 / 2` in `cos t / (2 √(1 + t))`
   causes `t ↦ example2Evol t 0 1` to fail `x'(t) = A(t) x(t)` on `[0, ∞)` at `t = 0`.
2. **Example 4.3 (`main.tex`, lines 699 & 714)**: `b = 0` (allowed by `a < 0 ≤ b`) yields
   `min (-a) b = 0`, violating `0 < λ`; moreover `example3Evol a 0 d` has no dichotomy for `λ > d`.
3. **Section 6, Theorem 6.2 (`main.tex`, lines 890–916) — `ν_n^d` shift**: using `ν_n^d`
   instead of `ν_{n+1}^d` in the pseudo-orbit weight breaks linear shadowing on `X = ℝ` even when
   every `A_n` is invertible and `P^2 = P^3 = 0`.
4. **Section 6, Theorem 6.2 (`main.tex`, line 910) — `Im P^3_n` index**: the quasi-shadowing
   residual `x_{n+1} - A_n x_n - f_n(x_n)` lies in `Im P^3_{n+1}` rather than `Im P^3_n`.

## Main declarations

- `Papers.arxiv_2012_06797.example2_uncorrected_pointwise_fails`
- `Papers.arxiv_2012_06797.example3_b_zero_min_eq_zero`,
  `Papers.arxiv_2012_06797.example3_b_zero_no_dichotomy_of_gt`
- `Papers.arxiv_2012_06797.powTwoMu`, `Papers.arxiv_2012_06797.powTwoMu_def`,
  `Papers.arxiv_2012_06797.powTwoMu_apply`
- `Papers.arxiv_2012_06797.nuShiftOp`, `Papers.arxiv_2012_06797.nuShiftOp_def`,
  `Papers.arxiv_2012_06797.nuShiftOp_apply`, `Papers.arxiv_2012_06797.nuShiftNu`,
  `Papers.arxiv_2012_06797.nuShiftNu_def`, `Papers.arxiv_2012_06797.nuShiftNu_apply`,
  `Papers.arxiv_2012_06797.discrete_thm2_nu_shift_counterexample`
- `Papers.arxiv_2012_06797.p3ShiftOp`, `Papers.arxiv_2012_06797.p3ShiftOp_zero`,
  `Papers.arxiv_2012_06797.p3ShiftOp_succ`, `Papers.arxiv_2012_06797.p3ShiftP₂`,
  `Papers.arxiv_2012_06797.p3ShiftP₂_zero`, `Papers.arxiv_2012_06797.p3ShiftP₂_succ`,
  `Papers.arxiv_2012_06797.p3ShiftP₃`, `Papers.arxiv_2012_06797.p3ShiftP₃_zero`,
  `Papers.arxiv_2012_06797.p3ShiftP₃_succ`,
  `Papers.arxiv_2012_06797.discrete_thm2_P3_index_counterexample`

## Source correspondence

`main.tex` (`arXiv:2012.06797v1`): Example 4.2 (lines 655–683),
Example 4.3 (lines 698–723), and Section 6, Theorem 6.2 (lines 890–916).

## Formalization notes

Four statement adjustments relative to `arXiv:2012.06797v1` (`main.tex`, lines 658, 699/714,
890–916, and 910) are witnessed on canonical Banach spaces below.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06797

/-! ### 1. Continuous-time examples (Examples 4.2 and 4.3) -/

section ContinuousErrata

/-- Counterexample for Example 4.2 (`main.tex`, lines 658 and 662): omitting the `1 / 2` factor in
`A(t) = -1 + cos t / √(1 + t) - √(1 + t) sin t` causes `t ↦ example2Evol t 0 1` to fail the
pointwise linear ODE `x'(t) = A(t) x(t)` on `[0, ∞)` at `t = 0`. -/
theorem example2_uncorrected_pointwise_fails :
    ¬ ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ example2Evol τ 0 1)
      ((-1 + Real.cos t / Real.sqrt (1 + t) - Real.sqrt (1 + t) * Real.sin t) *
        example2Evol t 0 1) (Ici 0) t := by
  intro h
  have hd1 := (h 0 le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hd2 :=
    (isHalfLineODEEvol_example2.hasDerivWithinAt_apply le_rfl le_rfl (1 : ℝ)).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)
  have heq := hd1.symm.trans hd2
  rw [isHalfLineODEEvol_example2.diag_apply le_rfl 1, example2Op_apply] at heq
  simp only [add_zero, Real.cos_zero, Real.sin_zero, Real.sqrt_one, div_one, mul_zero,
    sub_zero, mul_one] at heq
  norm_num at heq

/-- Counterexample for Example 4.3 (`main.tex`, lines 699 and 714): when `a < 0` and `b = 0`
(allowed by `a < 0 ≤ b`), `min (-a) 0 = 0`, so `λ = min (-a) 0` fails positivity `0 < λ` and
`HasHalfLineTrichotomyWith` fails. -/
theorem example3_b_zero_min_eq_zero {a d : ℝ} (ha : a < 0) :
    min (-a) 0 = 0 ∧ ¬ 0 < min (-a) 0 ∧
      ¬ HasHalfLineTrichotomyWith (example3Evol a 0 d) (fun _ ↦ example3P₁)
        (fun _ ↦ example3P₂) 0 (fun t ↦ 1 + t) (fun t ↦ 1 + t) 1 (min (-a) 0) d := by
  have h0 : min (-a) 0 = 0 := min_eq_right (neg_pos.mpr ha).le
  refine ⟨h0, ?_, example3_not_hasHalfLineTrichotomyWith_of_b_eq_zero ha⟩
  rw [h0]
  exact lt_irrefl 0

/-- Sharpness counterexample for Example 4.3 when `b = 0` (`main.tex`, lines 699 and 714):
for any `a, d, D, lam : ℝ` with `d < lam` (in particular for any `a < 0`, `0 < d`, `0 < D`, and
`lam = -a` when `d < -a`), `example3Evol a 0 d` admits no nonuniform polynomial dichotomy with
exponent `lam`. -/
theorem example3_b_zero_no_dichotomy_of_gt {a d D lam : ℝ} (hlam : d < lam) :
    ¬ HasHalfLineTrichotomyWith (example3Evol a 0 d) (fun _ ↦ example3P₁)
      (fun _ ↦ example3P₂) 0 (fun t ↦ 1 + t) (fun t ↦ 1 + t) D lam d := by
  intro h
  set t : ℝ := Real.pi
  have ht : 0 ≤ t := Real.pi_pos.le
  have h1t : 0 < 1 + t := by positivity
  let s : ℕ → ℝ := fun k ↦ 2 * Real.pi * ((k : ℝ) + 1)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have he₁_apply :
      ∀ k : ℕ, ((example3Evol a 0 d t (s k)).comp example3P₂) e₁ =
        Real.exp (d * Real.log (1 + t)) • e₁ := by
    intro k
    have hphi_t : example3PhiB 0 d t = d * Real.log (1 + t) := by
      rw [example3PhiB_def, zero_mul, zero_sub, Real.cos_pi]; ring
    have hphi_s : example3PhiB 0 d (s k) = 0 := by
      have hcos : Real.cos (s k) = 1 := by
        dsimp only [s]
        rw [show 2 * Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring]
        exact Real.cos_nat_mul_two_pi (k + 1)
      rw [example3PhiB_def, zero_mul, zero_sub, hcos, sub_self, mul_zero, neg_zero]
    have hs1 : example3P₁ e₁ = 0 := by rw [example3P₁_apply]; ext i; fin_cases i <;> simp [e₁]
    have hs2 : example3P₂ e₁ = e₁ := by rw [example3P₂_apply]; ext i; fin_cases i <;> simp [e₁]
    rw [ContinuousLinearMap.comp_apply, hs2, example3Evol_apply, hs1, smul_zero, zero_add,
      hs2, hphi_t, hphi_s, sub_zero]
  have hlb : ∀ k : ℕ, (1 : ℝ) ≤ ‖(example3Evol a 0 d t (s k)).comp example3P₂‖ := by
    intro k
    have hexp_ge : 1 ≤ Real.exp (d * Real.log (1 + t)) :=
      Real.one_le_exp (mul_nonneg h.d_nonneg (Real.log_nonneg (by linarith)))
    calc (1 : ℝ) ≤ Real.exp (d * Real.log (1 + t)) := hexp_ge
      _ = ‖Real.exp (d * Real.log (1 + t)) • e₁‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), he₁_norm, mul_one]
      _ = ‖((example3Evol a 0 d t (s k)).comp example3P₂) e₁‖ := by rw [he₁_apply k]
      _ ≤ ‖(example3Evol a 0 d t (s k)).comp example3P₂‖ * ‖e₁‖ :=
          ContinuousLinearMap.le_opNorm _ e₁
      _ = ‖(example3Evol a 0 d t (s k)).comp example3P₂‖ := by rw [he₁_norm, mul_one]
  have hbd : ∀ k : ℕ, (1 : ℝ) ≤ D * (1 + t) ^ lam * (1 + s k) ^ (-(lam - d)) := by
    intro k
    have hsk : 0 ≤ s k := by dsimp only [s]; positivity
    have hts : t ≤ s k := by dsimp only [t, s]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
    have h1s : 0 < 1 + s k := by linarith
    refine ((hlb k).trans (h.bound₂ ht hsk hts)).trans_eq ?_
    rw [Real.rpow_neg (div_nonneg h1s.le h1t.le), Real.div_rpow h1s.le h1t.le, inv_div,
      div_eq_mul_inv, ← Real.rpow_neg h1s.le]
    calc D * ((1 + t) ^ lam * (1 + s k) ^ (-lam)) * (1 + s k) ^ d
        = D * (1 + t) ^ lam * ((1 + s k) ^ (-lam) * (1 + s k) ^ d) := by ring
      _ = D * (1 + t) ^ lam * (1 + s k) ^ (-(lam - d)) := by
          rw [← Real.rpow_add h1s, show -lam + d = -(lam - d) by ring]
  have htend_s : Tendsto (fun k : ℕ ↦ 1 + s k) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : 0 < 2 * Real.pi))
  have htend_rhs :
      Tendsto (fun k : ℕ ↦ D * (1 + t) ^ lam * (1 + s k) ^ (-(lam - d))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hlam)).comp htend_s).const_mul (D * (1 + t) ^ lam)
  linarith [ge_of_tendsto htend_rhs (Eventually.of_forall hbd)]

end ContinuousErrata

/-! ### 2. Discrete-time `ν_n^d` denominator shift counterexample (Section 6) -/

section DiscreteNuShift

/-- Exponential discrete growth rate `μ_n = 2 ^ n` used in the Section 6 counterexamples. -/
@[expose] def powTwoMu (n : ℕ) : ℝ := (2 : ℝ) ^ n

lemma powTwoMu_def : powTwoMu = fun n : ℕ ↦ (2 : ℝ) ^ n := rfl

@[simp, grind =] lemma powTwoMu_apply (n : ℕ) : powTwoMu n = (2 : ℝ) ^ n := rfl

private lemma isDiscreteMuRate_powTwoMu : IsDiscreteMuRate powTwoMu := by
  rw [isDiscreteMuRate_iff]
  exact ⟨pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2), by norm_num,
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)⟩

private lemma powTwoMu_weight_eq (n : ℕ) {w : ℝ} (hw : w ≠ 0) :
    (powTwoMu (n + 1) ^ (1 : ℝ) - powTwoMu n ^ (1 : ℝ)) /
      (powTwoMu (n + 1) ^ (1 : ℝ) * w) = 1 / (2 * w) := by
  rw [Real.rpow_one, Real.rpow_one, powTwoMu_apply, powTwoMu_apply, pow_succ']
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2n, hw]; ring

private lemma powTwoMu_rpow_neg_one {m n : ℕ} (hnm : n ≤ m) :
    (powTwoMu m / powTwoMu n) ^ (-1 : ℝ) = (1 / 2 : ℝ) ^ (m - n) := by
  rw [Real.rpow_neg_one, inv_div, powTwoMu_apply, powTwoMu_apply, one_div, inv_pow,
    div_eq_iff (pow_ne_zero m two_ne_zero), eq_comm,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero (m - n) two_ne_zero), mul_comm, ← pow_add,
    Nat.add_sub_of_le hnm]

private lemma isRangeEquiv_zero_proj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] X) : IsRangeEquiv L 0 0 := by
  rw [isRangeEquiv_iff]
  refine ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩
  obtain ⟨u, hu⟩ := v.2
  have hv : (v : X) = 0 := by simpa using hu.symm
  simp [hv]

/-- Linear operator `A_n` on `ℝ` for the `ν_n^d` shift counterexample (`main.tex`, lines
890–916), acting as multiplication by `1 / (4 * (n / 2 + 1))` for even `n` and `n / 2 + 1` for
odd `n`. -/
@[expose] noncomputable def nuShiftOp (n : ℕ) : ℝ →L[ℝ] ℝ :=
  (if Even n then 1 / (4 * ((n / 2 : ℕ) + 1 : ℝ)) else ((n / 2 : ℕ) + 1 : ℝ)) •
    ContinuousLinearMap.id ℝ ℝ

lemma nuShiftOp_def (n : ℕ) :
    nuShiftOp n =
      (if Even n then 1 / (4 * ((n / 2 : ℕ) + 1 : ℝ)) else ((n / 2 : ℕ) + 1 : ℝ)) •
        ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma nuShiftOp_apply (n : ℕ) (x : ℝ) :
    nuShiftOp n x =
      (if Even n then 1 / (4 * ((n / 2 : ℕ) + 1 : ℝ)) else ((n / 2 : ℕ) + 1 : ℝ)) * x := rfl

/-- Weight sequence `ν_n` for the `ν_n^d` shift counterexample (`main.tex`, lines 890–916),
taking `1` for even `n` and `2 * (n / 2 + 1)` for odd `n`. -/
@[expose] def nuShiftNu (n : ℕ) : ℝ :=
  if Even n then 1 else 2 * ((n / 2 : ℕ) + 1 : ℝ)

lemma nuShiftNu_def : nuShiftNu = fun n : ℕ ↦ if Even n then 1 else 2 * ((n / 2 : ℕ) + 1 : ℝ) :=
  rfl

@[simp, grind =]
lemma nuShiftNu_apply (n : ℕ) :
    nuShiftNu n = if Even n then 1 else 2 * ((n / 2 : ℕ) + 1 : ℝ) := rfl

private lemma nuShiftOp_coeff_pos (n : ℕ) :
    0 < if Even n then 1 / (4 * ((n / 2 : ℕ) + 1 : ℝ)) else ((n / 2 : ℕ) + 1 : ℝ) := by
  split_ifs <;> positivity

private lemma isUnit_smul_id (c : ℝ) (hc : c ≠ 0) :
    IsUnit (c • ContinuousLinearMap.id ℝ ℝ) :=
  ⟨⟨c • ContinuousLinearMap.id ℝ ℝ, c⁻¹ • ContinuousLinearMap.id ℝ ℝ,
    ContinuousLinearMap.ext fun x ↦ by
      change c * (c⁻¹ * x) = x; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul],
    ContinuousLinearMap.ext fun x ↦ by
      change c⁻¹ * (c * x) = x; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩, rfl⟩

private lemma nuShiftNu_one_le (n : ℕ) : 1 ≤ nuShiftNu n := by
  rw [nuShiftNu_apply]
  split_ifs
  · exact le_rfl
  · linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]

private lemma opNorm_discreteEvol_nuShiftOp_aux {m n : ℕ} (hnm : n ≤ m) :
    ‖Dynamics.discreteEvol nuShiftOp m n‖ ≤
      (1 / 2 : ℝ) ^ (m - n) * (if Even m then nuShiftNu n else nuShiftNu n / nuShiftNu m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero =>
    rw [add_zero, Dynamics.discreteEvol_self, Nat.sub_self, pow_zero, one_mul]
    refine ContinuousLinearMap.norm_id_le.trans ?_
    by_cases hn : Even n
    · simp [hn]
    · have hne : nuShiftNu n ≠ 0 := (zero_lt_one.trans_le (nuShiftNu_one_le n)).ne'
      simp only [hn, ite_false, div_self hne, le_rfl]
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    specialize ih hnd
    rw [show n + d - n = d by omega] at ih
    rw [← Nat.add_assoc, Dynamics.discreteEvol_succ_left nuShiftOp hnd,
      show n + d + 1 - n = d + 1 by omega, pow_succ]
    have hcoeff_nn := (nuShiftOp_coeff_pos (n + d)).le
    have hop : ‖nuShiftOp (n + d)‖ ≤
        if Even (n + d) then 1 / (4 * (((n + d) / 2 : ℕ) + 1 : ℝ))
        else (((n + d) / 2 : ℕ) + 1 : ℝ) := by
      rw [nuShiftOp_def, norm_smul, Real.norm_of_nonneg hcoeff_nn]
      exact mul_le_of_le_one_right hcoeff_nn ContinuousLinearMap.norm_id_le
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    by_cases hm : Even (n + d)
    · have hm1 : ¬ Even (n + d + 1) := fun h ↦ (Nat.even_add_one.mp h) hm
      have hdiv : (n + d + 1) / 2 = (n + d) / 2 := by have := Nat.even_iff.mp hm; omega
      have hnu1 : nuShiftNu (n + d + 1) = 2 * (((n + d) / 2 : ℕ) + 1 : ℝ) := by simp [hm1, hdiv]
      have ha : ‖nuShiftOp (n + d)‖ ≤ (1 / 2 : ℝ) / nuShiftNu (n + d + 1) := by
        have hpos : (0 : ℝ) < ((n + d) / 2 : ℕ) + 1 := by positivity
        refine hop.trans_eq ?_
        simp only [hm, ite_true, hnu1]; field_simp [hpos.ne']; norm_num
      simp only [hm, ite_true, hm1, ite_false] at ih ⊢
      calc ‖nuShiftOp (n + d)‖ * ‖Dynamics.discreteEvol nuShiftOp (n + d) n‖
          ≤ ((1 / 2 : ℝ) / nuShiftNu (n + d + 1)) * ((1 / 2 : ℝ) ^ d * nuShiftNu n) :=
            mul_le_mul ha ih (norm_nonneg _)
              (div_nonneg (by positivity) (zero_le_one.trans (nuShiftNu_one_le _)))
        _ = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) * (nuShiftNu n / nuShiftNu (n + d + 1)) := by ring
    · have hm1 : Even (n + d + 1) := Nat.even_add_one.mpr hm
      have hnu : nuShiftNu (n + d) = 2 * (((n + d) / 2 : ℕ) + 1 : ℝ) := by simp [hm]
      have hnu_ne : nuShiftNu (n + d) ≠ 0 := (zero_lt_one.trans_le (nuShiftNu_one_le (n + d))).ne'
      have ha : ‖nuShiftOp (n + d)‖ ≤ (1 / 2 : ℝ) * nuShiftNu (n + d) := by
        refine hop.trans_eq ?_; simp only [hm, ite_false, hnu]; ring
      simp only [hm, ite_false, hm1, ite_true] at ih ⊢
      calc ‖nuShiftOp (n + d)‖ * ‖Dynamics.discreteEvol nuShiftOp (n + d) n‖
          ≤ ((1 / 2 : ℝ) * nuShiftNu (n + d)) *
              ((1 / 2 : ℝ) ^ d * (nuShiftNu n / nuShiftNu (n + d))) :=
            mul_le_mul ha ih (norm_nonneg _)
              (mul_nonneg (by positivity) (zero_le_one.trans (nuShiftNu_one_le (n + d))))
        _ = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) * nuShiftNu n := by field_simp [hnu_ne]

/-- Counterexample showing that replacing `ν_{n+1}^d` by `ν_n^d` in the Section 6 pseudo-orbit
hypothesis (`main.tex`, lines 890–916) breaks discrete linear shadowing even on `X = ℝ` with every
`A_n` invertible (`P^2 = P^3 = 0`, `μ_n = 2^n`, `D = λ = d = 1`, `c = 0`). -/
theorem discrete_thm2_nu_shift_counterexample :
    IsDiscreteMuRate powTwoMu ∧
      (∀ n : ℕ, IsUnit (nuShiftOp n)) ∧
      HasDiscreteTrichotomyWith nuShiftOp (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0 0
        powTwoMu nuShiftNu 1 1 1 ∧
      ¬ (∃ C > 0, ∀ δ > 0, ∀ y : ℕ → ℝ,
        (∀ n : ℕ, ‖y (n + 1) - nuShiftOp n (y n)‖ ≤
          δ * ((powTwoMu (n + 1) ^ (1 : ℝ) - powTwoMu n ^ (1 : ℝ)) /
            (powTwoMu (n + 1) ^ (1 : ℝ) * nuShiftNu n ^ (1 : ℝ)))) →
        ∃ x : ℕ → ℝ, (∀ n : ℕ, x (n + 1) = nuShiftOp n (x n)) ∧
          (∀ n : ℕ, ‖x n - y n‖ ≤ C * δ)) := by
  refine ⟨isDiscreteMuRate_powTwoMu,
    fun n ↦ nuShiftOp_def n ▸ isUnit_smul_id _ (nuShiftOp_coeff_pos n).ne', ?_, ?_⟩
  · rw [hasDiscreteTrichotomyWith_iff]
    refine ⟨zero_lt_one, zero_lt_one, zero_le_one, nuShiftNu_one_le,
      fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
      fun n ↦ isRangeEquiv_zero_proj (nuShiftOp n), fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩
    · rw [ContinuousLinearMap.comp_id, one_mul, powTwoMu_rpow_neg_one hnm, Real.rpow_one]
      refine (opNorm_discreteEvol_nuShiftOp_aux hnm).trans
        (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _))
      split_ifs
      · exact le_rfl
      · exact div_le_self (zero_le_one.trans (nuShiftNu_one_le n)) (nuShiftNu_one_le m)
    · have hback : discreteTrichotomyBack nuShiftOp 0 m n = 0 := by
        symm
        exact eq_discreteTrichotomyBack_of_comp hmn
          (isRangeEquiv_zero_proj (Dynamics.discreteEvol nuShiftOp n m))
          (fun _ ↦ ⟨0, rfl⟩) (by simp)
      rw [hback, norm_zero]
      have hpos1 := isDiscreteMuRate_powTwoMu.pos m
      have hpos2 := isDiscreteMuRate_powTwoMu.pos n
      have hnu := zero_le_one.trans (nuShiftNu_one_le n)
      positivity
  · rintro ⟨C, hC_pos, hshad⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (3 * C)
    let y : ℕ → ℝ := fun n ↦
      if n = 2 * k + 1 then (1 / 2 : ℝ)
      else if n = 2 * k + 2 then ((k : ℝ) + 1) / 2
      else 0
    have h2k_even : Even (2 * k) := even_two_mul k
    have h2k1_odd : ¬ Even (2 * k + 1) := fun h ↦ (Nat.even_add_one.mp h) h2k_even
    have h2k2_even : Even (2 * k + 2) := Nat.even_add_one.mpr h2k1_odd
    have hy0 : ∀ m : ℕ, m ≠ 2 * k + 1 → m ≠ 2 * k + 2 → y m = 0 := fun m h1 h2 ↦ by
      simp [y, h1, h2]
    have hy1 : y (2 * k + 1) = 1 / 2 := by simp [y]
    have hy2 : y (2 * k + 2) = ((k : ℝ) + 1) / 2 := by simp [y]
    have hy_pseudo : ∀ n : ℕ, ‖y (n + 1) - nuShiftOp n (y n)‖ ≤
        1 * ((powTwoMu (n + 1) ^ (1 : ℝ) - powTwoMu n ^ (1 : ℝ)) /
          (powTwoMu (n + 1) ^ (1 : ℝ) * nuShiftNu n ^ (1 : ℝ))) := fun n ↦ by
      have hnu_ne : nuShiftNu n ^ (1 : ℝ) ≠ 0 := by
        rw [Real.rpow_one]; exact (zero_lt_one.trans_le (nuShiftNu_one_le n)).ne'
      rw [one_mul, powTwoMu_weight_eq n hnu_ne, Real.rpow_one]
      rcases (by omega :
          n = 2 * k ∨ n = 2 * k + 1 ∨ n = 2 * k + 2 ∨
            (n ≠ 2 * k ∧ n ≠ 2 * k + 1 ∧ n ≠ 2 * k + 2)) with
          rfl | rfl | rfl | ⟨_, hn1, hn2⟩
      · simp [hy0 (2 * k) (by omega) (by omega), hy1, h2k_even]
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hy1, hy2, nuShiftOp_apply]
        simp only [h2k1_odd, ite_false, show (2 * k + 1) / 2 = k by omega,
          show ((k : ℝ) + 1) / 2 - ((k : ℝ) + 1) * (1 / 2) = 0 by ring, norm_zero]
        exact one_div_nonneg.mpr (mul_nonneg (by norm_num) (zero_le_one.trans (nuShiftNu_one_le _)))
      · rw [hy2, hy0 (2 * k + 2 + 1) (by omega) (by omega), nuShiftOp_apply, nuShiftNu_apply]
        simp only [h2k2_even, ite_true, show (2 * k + 2) / 2 = k + 1 by omega, mul_one, zero_sub,
          norm_neg, one_div_mul_eq_div]
        rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [hy0 n hn1 hn2, hy0 (n + 1) (by omega) (by omega), map_zero, sub_zero, norm_zero]
        exact one_div_nonneg.mpr (mul_nonneg (by norm_num) (zero_le_one.trans (nuShiftNu_one_le n)))
    obtain ⟨x, hx_sol, hx_bd⟩ := hshad 1 zero_lt_one y hy_pseudo
    have hx2k : |x (2 * k)| ≤ C := by
      simpa [hy0 (2 * k) (by omega) (by omega), Real.norm_eq_abs, mul_one] using hx_bd (2 * k)
    have hx2k2_eq : x (2 * k + 2) = (1 / 4 : ℝ) * x (2 * k) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, hx_sol (2 * k + 1), hx_sol (2 * k),
        nuShiftOp_apply, nuShiftOp_apply]
      simp only [h2k1_odd, ite_false, h2k_even, ite_true, show (2 * k + 1) / 2 = k by omega,
        show (2 * k) / 2 = k by omega]
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1_ne]
    have hx2k2_abs : |x (2 * k + 2)| ≤ C / 4 := by
      rw [hx2k2_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]; linarith
    have hdiff : |x (2 * k + 2) - y (2 * k + 2)| ≤ C := by
      simpa [Real.norm_eq_abs, mul_one] using hx_bd (2 * k + 2)
    rw [hy2] at hdiff
    linarith [(abs_le.mp hx2k2_abs).2, (abs_le.mp hdiff).1]

end DiscreteNuShift

/-! ### 3. Discrete-time `Im P^3_n` vs `Im P^3_{n+1}` counterexample (Section 6) -/

section DiscreteP3Shift

/-- Linear operator `A_n` on `EuclideanSpace ℝ (Fin 2)` for the `Im P^3_n` index
counterexample (`main.tex`, line 910): `(u₀, u₁) ↦ (u₁, 2 u₀)` at `n = 0`, and
`(u₀, u₁) ↦ (u₀, 2 u₁)` for `n ≥ 1`. -/
@[expose] noncomputable def p3ShiftOp : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (2 : ℝ) • ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ)))
  | _ + 1 => example3P₁ + (2 : ℝ) • example3P₂

@[simp, grind =]
lemma p3ShiftOp_zero :
    p3ShiftOp 0 =
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
        (2 : ℝ) • ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))) :=
  rfl

@[simp, grind =]
lemma p3ShiftOp_succ (n : ℕ) : p3ShiftOp (n + 1) = example3P₁ + (2 : ℝ) • example3P₂ := rfl

/-- Unstable projection `P^2_n` on `EuclideanSpace ℝ (Fin 2)` for the `Im P^3_n` index
counterexample (`P^2_0 = example3P₁`, `P^2_{n+1} = example3P₂`). -/
@[expose] noncomputable def p3ShiftP₂ : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => example3P₁
  | _ + 1 => example3P₂

@[simp, grind =] lemma p3ShiftP₂_zero : p3ShiftP₂ 0 = example3P₁ := rfl
@[simp, grind =] lemma p3ShiftP₂_succ (n : ℕ) : p3ShiftP₂ (n + 1) = example3P₂ := rfl

/-- Central projection `P^3_n` on `EuclideanSpace ℝ (Fin 2)` for the `Im P^3_n` index
counterexample (`P^3_0 = example3P₂`, `P^3_{n+1} = example3P₁`). -/
@[expose] noncomputable def p3ShiftP₃ : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => example3P₂
  | _ + 1 => example3P₁

@[simp, grind =] lemma p3ShiftP₃_zero : p3ShiftP₃ 0 = example3P₂ := rfl
@[simp, grind =] lemma p3ShiftP₃_succ (n : ℕ) : p3ShiftP₃ (n + 1) = example3P₁ := rfl

private lemma p3ShiftOp_zero_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    p3ShiftOp 0 x i = if i = 0 then x 1 else 2 * x 0 := by
  rw [p3ShiftOp_zero]; fin_cases i <;> simp [PiLp.smul_apply, EuclideanSpace.proj]

private lemma opNorm_smul_single_proj_le (c : ℝ) (hc : 0 ≤ c) (i j : Fin 2) :
    ‖c • ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)))‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg hc, PiLp.norm_single, norm_one, mul_one]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) hc

private lemma range_coord_zero {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {k : Fin 2} (hk : ∀ u, P u k = 0)
    (v : LinearMap.range (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :
    (v : EuclideanSpace ℝ (Fin 2)) k = 0 := by
  obtain ⟨u, hu⟩ := v.2
  rw [← congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) hu]
  exact hk u

private lemma isRangeEquiv_p3ShiftOp (n : ℕ) :
    IsRangeEquiv (p3ShiftOp n) (p3ShiftP₂ n) (p3ShiftP₂ (n + 1)) := by
  rw [isRangeEquiv_iff]
  cases n with
  | zero =>
    let R₁ := LinearMap.range (example3P₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    let R₂ := LinearMap.range (example3P₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    let inv₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)))
    let fwd : R₁ →L[ℝ] R₂ := ((p3ShiftOp 0).comp R₁.subtypeL).codRestrict R₂ fun v ↦ by
      obtain ⟨u, hu⟩ := v.2; refine ⟨p3ShiftOp 0 u, ?_⟩
      change example3P₂ (p3ShiftOp 0 u) = p3ShiftOp 0 (v : EuclideanSpace ℝ (Fin 2))
      rw [← hu]; ext i; fin_cases i <;> simp
    let bwd : R₂ →L[ℝ] R₁ := (inv₀.comp R₂.subtypeL).codRestrict R₁ fun w ↦ by
      obtain ⟨u, hu⟩ := w.2; refine ⟨inv₀ u, ?_⟩
      change example3P₁ (inv₀ u) = inv₀ (w : EuclideanSpace ℝ (Fin 2))
      rw [← hu]; ext i; fin_cases i <;> simp [inv₀, PiLp.smul_apply, EuclideanSpace.proj]
    refine ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd ?_ ?_, fun _ ↦ rfl⟩
    · intro (v : R₁)
      have hv1 := range_coord_zero (k := 1) (P := example3P₁) (fun u ↦ by simp) v
      apply Subtype.ext
      change inv₀ (p3ShiftOp 0 (v : EuclideanSpace ℝ (Fin 2))) = (v : EuclideanSpace ℝ (Fin 2))
      ext i; fin_cases i <;> simp [inv₀, PiLp.smul_apply, EuclideanSpace.proj, hv1]; ring
    · intro (w : R₂)
      have hw0 := range_coord_zero (k := 0) (P := example3P₂) (fun u ↦ by simp) w
      apply Subtype.ext
      change p3ShiftOp 0 (inv₀ (w : EuclideanSpace ℝ (Fin 2))) = (w : EuclideanSpace ℝ (Fin 2))
      ext i; fin_cases i <;> simp [inv₀, PiLp.smul_apply, EuclideanSpace.proj, hw0]; ring
  | succ k =>
    let R₂ := LinearMap.range (example3P₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    let inv₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      example3P₁ + (1 / 2 : ℝ) • example3P₂
    let fwd : R₂ →L[ℝ] R₂ := ((p3ShiftOp (k + 1)).comp R₂.subtypeL).codRestrict R₂ fun w ↦ by
      obtain ⟨u, hu⟩ := w.2; refine ⟨p3ShiftOp (k + 1) u, ?_⟩
      change example3P₂ (p3ShiftOp (k + 1) u) = p3ShiftOp (k + 1) (w : EuclideanSpace ℝ (Fin 2))
      rw [← hu]; ext i; fin_cases i <;> simp
    let bwd : R₂ →L[ℝ] R₂ := (inv₁.comp R₂.subtypeL).codRestrict R₂ fun w ↦ by
      obtain ⟨u, hu⟩ := w.2; refine ⟨inv₁ u, ?_⟩
      change example3P₂ (inv₁ u) = inv₁ (w : EuclideanSpace ℝ (Fin 2))
      rw [← hu]; ext i; fin_cases i <;> simp [inv₁]
    refine ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd ?_ ?_, fun _ ↦ rfl⟩
    · intro (w : R₂)
      have hw0 := range_coord_zero (k := 0) (P := example3P₂) (fun u ↦ by simp) w
      apply Subtype.ext
      change inv₁ (p3ShiftOp (k + 1) (w : EuclideanSpace ℝ (Fin 2))) =
        (w : EuclideanSpace ℝ (Fin 2))
      ext i; fin_cases i <;> simp [inv₁, hw0]
    · intro (w : R₂)
      have hw0 := range_coord_zero (k := 0) (P := example3P₂) (fun u ↦ by simp) w
      apply Subtype.ext
      change p3ShiftOp (k + 1) (inv₁ (w : EuclideanSpace ℝ (Fin 2))) =
        (w : EuclideanSpace ℝ (Fin 2))
      ext i; fin_cases i <;> simp [inv₁, hw0]

private lemma discreteEvol_p3ShiftOp_ge_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Dynamics.discreteEvol p3ShiftOp n m = example3P₁ + ((2 : ℝ) ^ (n - m)) • example3P₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    rw [add_zero, Dynamics.discreteEvol_self, Nat.sub_self, pow_zero, one_smul]
    ext x i; fin_cases i <;> simp
  | succ d ih =>
    have hmd : m ≤ m + d := Nat.le_add_right m d
    specialize ih hmd
    rw [show m + d - m = d by omega] at ih
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m + d ≠ 0)
    rw [← Nat.add_assoc, Dynamics.discreteEvol_succ_left p3ShiftOp hmd, ih, hr,
      p3ShiftOp_succ, ← hr, show m + d + 1 - m = d + 1 by omega, pow_succ']
    ext x i; fin_cases i <;> simp; ring

private lemma opNorm_discreteTrichotomyBack_p3Shift {m n : ℕ} (hmn : m ≤ n) :
    ‖discreteTrichotomyBack p3ShiftOp p3ShiftP₂ m n‖ ≤ (1 / 2 : ℝ) ^ (n - m) := by
  have hiso : IsRangeEquiv (Dynamics.discreteEvol p3ShiftOp n m) (p3ShiftP₂ m) (p3ShiftP₂ n) :=
    discreteEvol_isRangeEquiv p3ShiftOp p3ShiftP₂ isRangeEquiv_p3ShiftOp hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [discreteTrichotomyBack_self, Nat.sub_self, pow_zero]
    cases m with
    | zero =>
      rw [p3ShiftP₂_zero, example3P₁_def, ← one_smul ℝ ((EuclideanSpace.proj (0 : Fin 2)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)))]
      exact opNorm_smul_single_proj_le 1 zero_le_one 0 0
    | succ k =>
      rw [p3ShiftP₂_succ, example3P₂_def, ← one_smul ℝ ((EuclideanSpace.proj (1 : Fin 2)).smulRight
        (EuclideanSpace.single 1 (1 : ℝ)))]
      exact opNorm_smul_single_proj_le 1 zero_le_one 1 1
  · cases m with
    | zero =>
      have hn1 : 1 ≤ n := hlt
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ((1 / 2 : ℝ) ^ n) •
          ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)))
      have hback : discreteTrichotomyBack p3ShiftOp p3ShiftP₂ 0 n = B := by
        symm; refine eq_discreteTrichotomyBack_of_comp hmn hiso ?_ ?_
        · intro x; refine ⟨B x, ?_⟩; change example3P₁ (B x) = B x
          ext i; fin_cases i <;> simp [B, PiLp.smul_apply, EuclideanSpace.proj]
        · rw [← Dynamics.discreteEvol_succ_right p3ShiftOp hn1, ContinuousLinearMap.comp_assoc,
            discreteEvol_p3ShiftOp_ge_one le_rfl hn1]
          have hp2 : p3ShiftP₂ n = example3P₂ := by rw [hk, p3ShiftP₂_succ]
          rw [hp2]
          ext x i; fin_cases i
          · simp [B, PiLp.smul_apply, EuclideanSpace.proj]
          · have hcalc : ((2 : ℝ) ^ n)⁻¹ * (2 * ((2 : ℝ) ^ (n - 1) * x 1)) = x 1 := by
              rw [hk, Nat.succ_sub_one, pow_succ]; field_simp [pow_ne_zero k two_ne_zero]
            simpa [B, PiLp.smul_apply, EuclideanSpace.proj] using hcalc
      rw [hback, Nat.sub_zero]
      exact opNorm_smul_single_proj_le ((1 / 2 : ℝ) ^ n) (pow_nonneg (by positivity) n) 0 1
    | succ m' =>
      let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ((1 / 2 : ℝ) ^ (n - (m' + 1))) • example3P₂
      have hback : discreteTrichotomyBack p3ShiftOp p3ShiftP₂ (m' + 1) n = B := by
        symm; refine eq_discreteTrichotomyBack_of_comp hmn hiso ?_ ?_
        · intro x; refine ⟨((1 / 2 : ℝ) ^ (n - (m' + 1))) • x, ?_⟩
          change example3P₂ (((1 / 2 : ℝ) ^ (n - (m' + 1))) • x) = B x; rw [map_smul]; rfl
        · rw [discreteEvol_p3ShiftOp_ge_one (Nat.succ_pos m') hmn]
          have hp2 : p3ShiftP₂ n = example3P₂ := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            rw [hk, p3ShiftP₂_succ]
          rw [hp2]
          ext x i; fin_cases i
          · simp [B]
          · simp [B, Nat.succ_eq_add_one]
      rw [hback]; dsimp only [B]; rw [example3P₂_def]
      exact opNorm_smul_single_proj_le ((1 / 2 : ℝ) ^ (n - (m' + 1)))
        (pow_nonneg (by positivity) _) 1 1

/-- Counterexample showing that the unshifted central-residual condition `∈ Im P^3_n`
(`main.tex`, line 910) fails in general even for a nonautonomous linear trichotomy (`P^1 = 0`,
`μ_n = 2^n`, `ν_n = 1`, `D = λ = 1`, `d = c = 0`). -/
theorem discrete_thm2_P3_index_counterexample :
    HasDiscreteTrichotomyWith p3ShiftOp 0 p3ShiftP₂ p3ShiftP₃ powTwoMu (fun _ ↦ 1) 1 1 0 ∧
      ∃ y : ℕ → EuclideanSpace ℝ (Fin 2),
        (∀ n : ℕ, ‖y (n + 1) - p3ShiftOp n (y n)‖ ≤
          1 * ((powTwoMu (n + 1) ^ (1 : ℝ) - powTwoMu n ^ (1 : ℝ)) /
            (powTwoMu (n + 1) ^ (1 : ℝ) * (1 : ℝ) ^ (0 : ℝ)))) ∧
        ¬ ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ n : ℕ, p3ShiftP₃ n (x n - y n) = 0) ∧
          (∀ n : ℕ, x (n + 1) - p3ShiftOp n (x n) ∈
            LinearMap.range (p3ShiftP₃ n :
              EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_⟩
  · rw [hasDiscreteTrichotomyWith_iff]
    refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun _ ↦ le_rfl, fun n ↦ ?_, fun n ↦ ?_,
      fun n ↦ ?_, isRangeEquiv_p3ShiftOp, fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩
    · cases n <;> ext x i <;> fin_cases i <;> simp
    · cases n <;> refine ⟨by simp, by simp, by simp, ?_, by simp, ?_⟩ <;> ext x i <;>
        fin_cases i <;> simp
    · refine ⟨by simp, ?_, ?_⟩ <;> cases n <;> ext x i <;> fin_cases i <;> simp
    · simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero]
      have hpos1 := isDiscreteMuRate_powTwoMu.pos m
      have hpos2 := isDiscreteMuRate_powTwoMu.pos n
      positivity
    · rw [one_mul, powTwoMu_rpow_neg_one hmn, Real.rpow_zero, mul_one]
      exact opNorm_discreteTrichotomyBack_p3Shift hmn
  · let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      match n with
      | 0 => 0
      | _ + 1 => EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ)
    refine ⟨y, fun n ↦ ?_, ?_⟩
    · rw [one_mul, powTwoMu_weight_eq n (by norm_num), Real.rpow_zero, mul_one]
      cases n with
      | zero =>
        change ‖EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ) - p3ShiftOp 0 0‖ ≤ 1 / 2
        rw [map_zero, sub_zero, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
        norm_num
      | succ k =>
        have hstep : p3ShiftOp (k + 1) (EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ)) =
            EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ) := by
          ext i; fin_cases i <;> simp
        change ‖EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ) -
            p3ShiftOp (k + 1) (EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ))‖ ≤ 1 / 2
        rw [hstep, sub_self, norm_zero]; norm_num
    · rintro ⟨x, hP, hR⟩
      have hx0 : x 0 1 = 0 := by
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (hP 0)
        simpa [y] using h
      have hx1 : x 1 0 = 1 / 4 := by
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hP 1)
        simp only [p3ShiftP₃_succ, example3P₁_apply, PiLp.sub_apply, PiLp.zero_apply, y,
          PiLp.single_apply, ite_true] at h
        linarith
      obtain ⟨u, hu⟩ := hR 0
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hu
      change (p3ShiftP₃ 0 u) 0 = (x 1 - p3ShiftOp 0 (x 0)) 0 at h0
      simp only [p3ShiftP₃_zero, example3P₂_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
        PiLp.sub_apply, p3ShiftOp_zero_apply, hx1, hx0] at h0
      norm_num at h0

end DiscreteP3Shift

end Papers.arxiv_2012_06797
