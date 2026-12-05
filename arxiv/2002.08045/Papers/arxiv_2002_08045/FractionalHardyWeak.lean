module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, Ferit
   Gürbüz, "Sharp Weak Bounds for p-adic Hardy operators on p-adic Linear Spaces",
   arXiv:2002.08045v1, https://arxiv.org/abs/2002.08045v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_08045.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sharp Weak Endpoint Estimates for the $p$-adic Fractional Hardy Operator (`arXiv:2002.08045v1`)

Formalizes Section 2 (Theorem 2.1, lines 109–197) of Amjad Hussain, Naqash Sarfraz,
and Ferit Gürbüz, *Sharp Weak Bounds for $p$-adic Hardy operators on $p$-adic Linear Spaces*
(`arXiv:2002.08045v1`):

1. **Pointwise radial bound** (`norm_padicFractionalHardyOp_le`, equation (2.1)): for every
   $f \in L^1(\mathbb{Q}_p^n)$ and $\mathbf{x} \ne \mathbf{0}$,
   $|(H_\alpha^p f)(\mathbf{x})| \le |\mathbf{x}|_p^{-(n - \alpha)} \|f\|_{L^1(\mathbb{Q}_p^n)}$.
2. **Weighted weak endpoint estimate** (`padicFractionalHardyOp_weak_bound`, equation (2.2)): for
   $0 < \alpha < n$ and $n + \gamma > 0$,
   $\|H_\alpha^p f\|_{L^{(n+\gamma)/(n-\alpha),\infty}(|\mathbf{x}|_p^\gamma;\mathbb{Q}_p^n)}$
   is bounded by $\bigl(\frac{1 - p^{-n}}{1 - p^{-(n+\gamma)}}\bigr)^{(n-\alpha)/(n+\gamma)}
   \|f\|_{L^1(\mathbb{Q}_p^n)}$.
3. **Extremal evaluation and sharp constant** (`padicFractionalHardyOp_unitBallIndicator_eq`,
   `padicFractionalHardyOp_unitBallIndicator_weak_eq`, equation (2.3),
   `padicFractionalHardyOp_weak_optimal_const`, `padicFractionalHardyOp_sharp_weak_bound`,
   Theorem 2.1): evaluation of $H_\alpha^p f_0$ on $f_0 = \chi_{B_0}$ and proof that
   $C = \bigl(\frac{1 - p^{-n}}{1 - p^{-(n+\gamma)}}\bigr)^{(n-\alpha)/(n+\gamma)}$ is sharp.

## Main declarations

- `Papers.arxiv_2002_08045.padicPowerWeight`: power weight
  $w(\mathbf{x}) = |\mathbf{x}|_p^\gamma$.
- `Papers.arxiv_2002_08045.norm_padicFractionalHardyOp_le`: pointwise bound (2.1).
- `Papers.arxiv_2002_08045.padicFractionalHardyOp_weak_bound`: weighted weak endpoint inequality
  (2.2).
- `Papers.arxiv_2002_08045.padicFractionalHardyOp_unitBallIndicator_eq`,
  `Papers.arxiv_2002_08045.padicFractionalHardyOp_unitBallIndicator_weak_eq`: exact action and
  weighted weak quasinorm (2.3) on $f_0 = \chi_{B_0}$.
- `Papers.arxiv_2002_08045.padicFractionalHardyOp_weak_optimal_const`,
  `Papers.arxiv_2002_08045.padicFractionalHardyOp_sharp_weak_bound`: Theorem 2.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2002.08045v1`, Section 2, lines 109–197):
- Line 113: `padicPowerWeight`.
- Equations (2.1) (lines 120–124) and (2.2) (lines 130–142):
  `norm_padicFractionalHardyOp_le`, `padicFractionalHardyOp_weak_bound`.
- Equation (2.3) (lines 148–193): `padicFractionalHardyOp_unitBallIndicator_eq`,
  `padicFractionalHardyOp_unitBallIndicator_weak_eq`.
- Theorem 2.1 (lines 112–117, 194–197): `padicFractionalHardyOp_weak_optimal_const`,
  `padicFractionalHardyOp_sharp_weak_bound`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2002_08045

section FractionalHardyWeak

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]

/-- The radial power weight $w(\mathbf{x}) = |\mathbf{x}|_p^\gamma$ on $\mathbb{Q}_p^n$
(`main.tex:113`). -/
noncomputable def padicPowerWeight (γ : ℝ) (x : Fin n → ℚ_[p]) : ℝ :=
  ‖x‖ ^ γ

@[simp]
theorem padicPowerWeight_apply (γ : ℝ) (x : Fin n → ℚ_[p]) :
    padicPowerWeight p n γ x = ‖x‖ ^ γ := by
  rfl

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (prime_one_lt_real p)

private lemma prime_ne_zero_real : (p : ℝ) ≠ 0 :=
  (prime_pos_real p).ne'

private lemma one_sub_prime_rpow_neg_pos {s : ℝ} (hs : 0 < s) :
    0 < 1 - (p : ℝ) ^ (-s) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (prime_one_lt_real p) (neg_lt_zero.mpr hs))

/-- Existence of the unique integer shell threshold $J_0 \in \mathbb{Z}$ satisfying
$p^{J_0} < R \le p^{J_0 + 1}$ for any real $R > 0$. -/
private lemma exists_zpow_bracket {R : ℝ} (hR : 0 < R) :
    ∃ J₀ : ℤ, (p : ℝ) ^ J₀ < R ∧ R ≤ (p : ℝ) ^ (J₀ + 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt R hp1
  obtain ⟨m₂, hm₂⟩ := pow_unbounded_of_one_lt R⁻¹ hp1
  have hlow : (p : ℝ) ^ (-(m₂ : ℤ)) < R := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_of_inv_lt₀ hR hm₂
  have hhigh : R < (p : ℝ) ^ (m₁ : ℤ) := by simpa using hm₁
  let S : Finset ℤ := (Finset.Icc (-(m₂ : ℤ)) (m₁ : ℤ)).filter fun j ↦ (p : ℝ) ^ j < R
  have hS_ne : S.Nonempty := by
    refine ⟨-(m₂ : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hlow⟩⟩
    omega
  refine ⟨S.max' hS_ne, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  · by_contra hlt
    rw [not_le] at hlt
    have hle_m₁ : S.max' hS_ne + 1 ≤ (m₁ : ℤ) := by
      by_contra hgt
      rw [not_le] at hgt
      have hm₁_le : (m₁ : ℤ) ≤ S.max' hS_ne := by omega
      have hpow_le : (p : ℝ) ^ (m₁ : ℤ) ≤ (p : ℝ) ^ (S.max' hS_ne) :=
        (zpow_le_zpow_iff_right₀ hp1).mpr hm₁_le
      linarith [(Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2]
    have hlow_le : -(m₂ : ℤ) ≤ S.max' hS_ne + 1 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1).1
      omega
    have hmem : S.max' hS_ne + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow_le, hle_m₁⟩, hlt⟩
    have hle := Finset.le_max' S (S.max' hS_ne + 1) hmem
    omega

variable [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])]

/-- Exact weighted measure of a sphere $S_j(0)$ under $w(\mathbf{x}) = |\mathbf{x}|_p^\gamma$:
$w(S_j(0)) = (1 - p^{-n}) p^{j(n + \gamma)}$ (`main.tex:137-138`). -/
private lemma weightedPadicMeasure_powerWeight_sphere (γ : ℝ) (j : ℤ) :
    weightedPadicMeasure p n (padicPowerWeight p n γ)
        (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) *
        (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) + γ))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  change ((Padic.padicHaarMeasure p n).withDensity
      (fun x ↦ ENNReal.ofReal (padicPowerWeight p n γ x)))
      (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) =
    ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) *
      (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) + γ)))
  rw [withDensity_apply _ isClosed_sphere.measurableSet]
  have hcongr : ∀ x ∈ sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j),
      ENNReal.ofReal (padicPowerWeight p n γ x) =
        ENNReal.ofReal ((p : ℝ) ^ ((j : ℝ) * γ)) := by
    intro x hx
    simp only [mem_sphere, dist_zero_right] at hx
    rw [padicPowerWeight_apply, hx, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le]
  rw [setLIntegral_congr_fun isClosed_sphere.measurableSet hcongr,
    setLIntegral_const, Padic.padicHaarMeasure_sphere_zpow,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _)]
  congr 1
  have hcast_n : (p : ℝ) ^ (-(n : ℤ)) = (p : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]; simp
  have hcast_nj : (p : ℝ) ^ ((n : ℤ) * j) = (p : ℝ) ^ ((n : ℝ) * (j : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  rw [hcast_n, hcast_nj, ← mul_assoc, ← Real.rpow_add hp0, mul_comm]
  congr 1
  ring_nf

/-- Pointwise bound (2.1) (`main.tex:120-124`): for $f \in L^1(\mathbb{Q}_p^n)$ and
$\mathbf{x} \ne \mathbf{0}$,
$|(H_\alpha^p f)(\mathbf{x})| \le |\mathbf{x}|_p^{-(n - \alpha)} \|f\|_{L^1(\mathbb{Q}_p^n)}$. -/
theorem norm_padicFractionalHardyOp_le (α : ℝ) {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : MemLp f 1 (Padic.padicHaarMeasure p n)) {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    ‖padicFractionalHardyOp p n α f x‖ ≤
      ‖x‖ ^ (-((n : ℝ) - α)) * (eLpNorm f 1 (Padic.padicHaarMeasure p n)).toReal := by
  rw [padicFractionalHardyOp_of_ne_zero p n α f hx, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg x) _)
  have hint_int : Integrable f (Padic.padicHaarMeasure p n) := memLp_one_iff_integrable.mp hf
  calc ‖∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, f y ∂(Padic.padicHaarMeasure p n)‖
      ≤ ∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, ‖f y‖ ∂(Padic.padicHaarMeasure p n) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ ∂(Padic.padicHaarMeasure p n) :=
        setIntegral_le_integral hint_int.norm
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ = (eLpNorm f 1 (Padic.padicHaarMeasure p n)).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hint_int.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hint_int.aestronglyMeasurable]

/-- Weighted weak endpoint bound (2.2) (`main.tex:112-116, 130-142`): for
$0 < \alpha < n$, $n + \gamma > 0$, and $f \in L^1(\mathbb{Q}_p^n)$,
$$\|H_\alpha^p f\|_{L^{(n+\gamma)/(n-\alpha),\infty}(|\mathbf{x}|_p^\gamma;\mathbb{Q}_p^n)}
\le \left(\frac{1 - p^{-n}}{1 - p^{-(n+\gamma)}}\right)^{(n-\alpha)/(n+\gamma)}
\|f\|_{L^1(\mathbb{Q}_p^n)}.$$ -/
theorem padicFractionalHardyOp_weak_bound [NeZero n] {α γ : ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hnγ : 0 < (n : ℝ) + γ) {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : MemLp f 1 (Padic.padicHaarMeasure p n)) :
    weightedWeakLpENorm p n (padicFractionalHardyOp p n α f)
        (((n : ℝ) + γ) / ((n : ℝ) - α)) (padicPowerWeight p n γ) ≤
      ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
        (((n : ℝ) - α) / ((n : ℝ) + γ))) *
        eLpNorm f 1 (Padic.padicHaarMeasure p n) := by
  have _ := hα0
  have hnα : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  let q : ℝ := ((n : ℝ) + γ) / ((n : ℝ) - α)
  have hq : 0 < q := div_pos hnγ hnα
  have h1q : 1 / q = ((n : ℝ) - α) / ((n : ℝ) + γ) := one_div_div _ _
  let C : ℝ := ((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
    (((n : ℝ) - α) / ((n : ℝ) + γ))
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnum_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) := one_sub_prime_rpow_neg_pos p hn_pos
  have hden_pos : 0 < 1 - (p : ℝ) ^ (-((n : ℝ) + γ)) := one_sub_prime_rpow_neg_pos p hnγ
  have hC_nonneg : 0 ≤ C := Real.rpow_nonneg (div_nonneg hnum_pos.le hden_pos.le) _
  let C₁ : ℝ := (eLpNorm f 1 (Padic.padicHaarMeasure p n)).toReal
  have hC₁_ofReal : ENNReal.ofReal C₁ = eLpNorm f 1 (Padic.padicHaarMeasure p n) :=
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top
  rw [weightedWeakLpENorm_eq_iSup p n _ hq _]
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have ht_pos : 0 < t := ht
  by_cases hC₁ : C₁ = 0
  · have hemp : {x : Fin n → ℚ_[p] | t < ‖padicFractionalHardyOp p n α f x‖} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      by_cases hx : x = 0
      · subst hx; simp [ht_pos.le]
      · exact (norm_padicFractionalHardyOp_le p n α hf hx).trans (by simp [C₁, hC₁, ht_pos.le])
    rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), mul_zero]
    exact bot_le
  · have hC₁_pos : 0 < C₁ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hC₁)
    let R : ℝ := (C₁ / t) ^ (1 / ((n : ℝ) - α))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC₁_pos ht_pos) _
    obtain ⟨J₀, hJ₀_lt, hJ₀_ge⟩ := exists_zpow_bracket p hR_pos
    have hsub : {x : Fin n → ℚ_[p] | t < ‖padicFractionalHardyOp p n α f x‖} ⊆
        ⋃ k : ℕ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (J₀ - (k : ℤ))) := by
      intro x hx
      simp only [mem_ofPred_eq] at hx
      have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        simp at hx
        linarith
      have hpt : t < ‖x‖ ^ (-((n : ℝ) - α)) * C₁ :=
        hx.trans_le (norm_padicFractionalHardyOp_le p n α hf hx0)
      obtain ⟨j, hj, _⟩ := Padic.existsUnique_zpow_eq_norm_of_ne_zero (p := p) hx0
      rw [hj] at hpt
      have hpow_lt : (p : ℝ) ^ j < R := by
        have h1 : (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) < C₁ / t := by
          have hpos : 0 < (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) := Real.rpow_pos_of_pos hp0 _
          rw [lt_div_iff₀ ht_pos, mul_comm]
          have heq : ((p : ℝ) ^ j) ^ (-((n : ℝ) - α)) =
              ((p : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)))⁻¹ := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg hp0.le]
            congr 1; ring
          rw [heq] at hpt
          have hmul := mul_lt_mul_of_pos_left hpt hpos
          rwa [mul_inv_cancel_left₀ hpos.ne' C₁, mul_comm] at hmul
        have h2 : ((p : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α))) ^ (1 / ((n : ℝ) - α)) < R :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hp0.le _) h1 (one_div_pos.mpr hnα)
        rwa [← Real.rpow_mul hp0.le, mul_assoc, mul_one_div_cancel hnα.ne', mul_one,
          Real.rpow_intCast] at h2
      have hj_le : j ≤ J₀ := by
        by_contra hgt
        rw [not_le] at hgt
        have hJ₀_le : (p : ℝ) ^ (J₀ + 1) ≤ (p : ℝ) ^ j :=
          (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
        linarith
      refine mem_iUnion.mpr ⟨(J₀ - j).toNat, ?_⟩
      simp only [mem_sphere, dist_zero_right]
      have hk_eq : J₀ - ((J₀ - j).toNat : ℤ) = j := by omega
      rw [hk_eq, hj]
    let r : ℝ := (p : ℝ) ^ (-((n : ℝ) + γ))
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hp0.le _
    have hr_lt_one : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hnγ)
    have hgeom_sum : ∑' k : ℕ,
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) *
          (p : ℝ) ^ (((J₀ - (k : ℤ) : ℤ) : ℝ) * ((n : ℝ) + γ))) =
        ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
          (p : ℝ) ^ ((J₀ : ℝ) * ((n : ℝ) + γ))) := by
      have hterm : ∀ k : ℕ,
          ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) *
            (p : ℝ) ^ (((J₀ - (k : ℤ) : ℤ) : ℝ) * ((n : ℝ) + γ))) =
          ENNReal.ofReal ((1 - (p : ℝ) ^ (-(n : ℝ))) *
            (p : ℝ) ^ ((J₀ : ℝ) * ((n : ℝ) + γ))) * (ENNReal.ofReal r) ^ k := by
        intro k
        rw [← ENNReal.ofReal_pow hr_nonneg,
          ← ENNReal.ofReal_mul (mul_nonneg hnum_pos.le (Real.rpow_nonneg hp0.le _))]
        congr 1
        dsimp only [r]
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-((n : ℝ) + γ))), ← Real.rpow_mul hp0.le,
          mul_assoc, ← Real.rpow_add hp0]
        congr 1
        push_cast
        ring_nf
      simp_rw [hterm, ENNReal.tsum_mul_left]
      have hhas := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).tsum_eq
      simp_rw [← ENNReal.ofReal_pow hr_nonneg]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr_nonneg k)
        (summable_geometric_of_lt_one hr_nonneg hr_lt_one), hhas,
        ← ENNReal.ofReal_mul (mul_nonneg hnum_pos.le (Real.rpow_nonneg hp0.le _))]
      congr 1
      dsimp only [r]
      ring
    have hmeas_le : weightedPadicMeasure p n (padicPowerWeight p n γ)
        {x | t < ‖padicFractionalHardyOp p n α f x‖} ≤
        ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
          (C₁ / t) ^ q) := by
      calc weightedPadicMeasure p n (padicPowerWeight p n γ)
              {x | t < ‖padicFractionalHardyOp p n α f x‖}
          ≤ weightedPadicMeasure p n (padicPowerWeight p n γ)
              (⋃ k : ℕ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (J₀ - (k : ℤ)))) :=
            measure_mono hsub
        _ ≤ ∑' k : ℕ, weightedPadicMeasure p n (padicPowerWeight p n γ)
              (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (J₀ - (k : ℤ)))) :=
            measure_iUnion_le _
        _ = ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
              (p : ℝ) ^ ((J₀ : ℝ) * ((n : ℝ) + γ))) := by
            simp_rw [weightedPadicMeasure_powerWeight_sphere p n γ]
            exact hgeom_sum
        _ ≤ ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
              (C₁ / t) ^ q) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
              (div_nonneg hnum_pos.le hden_pos.le))
            have hJ₀_pow : (p : ℝ) ^ ((J₀ : ℝ) * ((n : ℝ) - α)) ≤ C₁ / t := by
              have h1 := Real.rpow_lt_rpow (zpow_nonneg hp0.le J₀) hJ₀_lt hnα
              dsimp only [R] at h1
              rw [← Real.rpow_mul (div_nonneg hC₁_pos.le ht_pos.le),
                one_div_mul_cancel hnα.ne', Real.rpow_one, ← Real.rpow_intCast,
                ← Real.rpow_mul hp0.le] at h1
              exact h1.le
            have hq_exp : (p : ℝ) ^ ((J₀ : ℝ) * ((n : ℝ) + γ)) =
                ((p : ℝ) ^ ((J₀ : ℝ) * ((n : ℝ) - α))) ^ q := by
              rw [← Real.rpow_mul hp0.le]
              congr 1
              dsimp only [q]
              field_simp [hnα.ne']
            rw [hq_exp]
            exact Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hJ₀_pow hq.le
    calc ENNReal.ofReal t *
          (weightedPadicMeasure p n (padicPowerWeight p n γ)
            {x | t < ‖padicFractionalHardyOp p n α f x‖}) ^ (1 / q)
        ≤ ENNReal.ofReal t *
            (ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) /
              (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) * (C₁ / t) ^ q)) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hmeas_le
            (one_div_nonneg.mpr hq.le)) zero_le
      _ = ENNReal.ofReal C * eLpNorm f 1 (Padic.padicHaarMeasure p n) := by
          rw [← hC₁_ofReal,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (div_nonneg hnum_pos.le hden_pos.le)
              (Real.rpow_nonneg (div_nonneg hC₁_pos.le ht_pos.le) _))
              (one_div_nonneg.mpr hq.le),
            ← ENNReal.ofReal_mul ht_pos.le,
            ← ENNReal.ofReal_mul hC_nonneg]
          congr 1
          rw [Real.mul_rpow (div_nonneg hnum_pos.le hden_pos.le)
            (Real.rpow_nonneg (div_nonneg hC₁_pos.le ht_pos.le) _),
            ← Real.rpow_mul (div_nonneg hC₁_pos.le ht_pos.le),
            mul_one_div_cancel hq.ne', Real.rpow_one, h1q]
          dsimp only [C]
          field_simp [ht_pos.ne']

/-- Exact evaluation of $H_\alpha^p f_0$ on the extremal unit-ball indicator
$f_0 = \chi_{B_0}$ (`main.tex:154-166`):
$(H_\alpha^p f_0)(\mathbf{x}) = |\mathbf{x}|_p^\alpha$ for $0 < |\mathbf{x}|_p \le 1$, and
$(H_\alpha^p f_0)(\mathbf{x}) = |\mathbf{x}|_p^{\alpha - n}$ for $|\mathbf{x}|_p > 1$. -/
theorem padicFractionalHardyOp_unitBallIndicator_eq [NeZero n] (α : ℝ)
    {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    padicFractionalHardyOp p n α (unitBallIndicator p n) x =
      if ‖x‖ ≤ 1 then ((‖x‖ ^ α : ℝ) : ℂ)
      else ((‖x‖ ^ (α - (n : ℝ)) : ℝ) : ℂ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  rw [padicFractionalHardyOp_of_ne_zero p n α (unitBallIndicator p n) hx]
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
    have hsub : closedBall (0 : Fin n → ℚ_[p]) ‖x‖ ⊆ closedBall (0 : Fin n → ℚ_[p]) 1 :=
      closedBall_subset_closedBall hx1
    have hcongr : EqOn (unitBallIndicator p n) (fun _ ↦ (1 : ℂ))
        (closedBall (0 : Fin n → ℚ_[p]) ‖x‖) :=
      fun y hy ↦ unitBallIndicator_apply_of_mem p n (hsub hy)
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr, setIntegral_const]
    obtain ⟨k, hk, _⟩ := Padic.existsUnique_zpow_eq_norm_of_ne_zero (p := p) hx
    simp only [Measure.real, hk, Padic.padicHaarMeasure_closedBall_zpow,
      ENNReal.toReal_ofReal (zpow_nonneg hp0.le _), Complex.real_smul, mul_one,
      ← Complex.ofReal_mul]
    congr 1
    have hcast : (p : ℝ) ^ ((n : ℤ) * k) = (p : ℝ) ^ ((n : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [hcast, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    congr 1
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
    have hx1_lt : 1 < ‖x‖ := lt_of_not_ge hx1
    have hsub : closedBall (0 : Fin n → ℚ_[p]) 1 ⊆ closedBall (0 : Fin n → ℚ_[p]) ‖x‖ :=
      closedBall_subset_closedBall hx1_lt.le
    have hint_eq : ∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, unitBallIndicator p n y
        ∂(Padic.padicHaarMeasure p n) = 1 := by
      have hfun : unitBallIndicator p n =
          (closedBall (0 : Fin n → ℚ_[p]) 1).indicator (fun _ ↦ (1 : ℂ)) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : Fin n → ℚ_[p]) 1 <;> simp [hy]
      rw [hfun, integral_indicator measurableSet_closedBall, setIntegral_const]
      simp only [Measure.real, Measure.restrict_apply measurableSet_closedBall,
        inter_eq_left.mpr hsub, Padic.padicHaarMeasure_closedBall_zero_one,
        ENNReal.toReal_one, Complex.real_smul, Complex.ofReal_one, mul_one]
    rw [hint_eq, mul_one]
    congr 2
    ring

/-- Exact weak-type norm (2.3) (`main.tex:179-193`) on the extremal function
$f_0 = \chi_{B_0}$ for $0 < \alpha < n$ and $n + \gamma > 0$:
$$\|H_\alpha^p f_0\|_{L^{(n+\gamma)/(n-\alpha),\infty}(|\mathbf{x}|_p^\gamma;\mathbb{Q}_p^n)}
= \left(\frac{1 - p^{-n}}{1 - p^{-(n+\gamma)}}\right)^{(n-\alpha)/(n+\gamma)}.$$ -/
theorem padicFractionalHardyOp_unitBallIndicator_weak_eq [NeZero n] {α γ : ℝ} (hα0 : 0 < α)
    (hαn : α < n) (hnγ : 0 < (n : ℝ) + γ) :
    weightedWeakLpENorm p n (padicFractionalHardyOp p n α (unitBallIndicator p n))
        (((n : ℝ) + γ) / ((n : ℝ) - α)) (padicPowerWeight p n γ) =
      ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
        (((n : ℝ) - α) / ((n : ℝ) + γ))) := by
  have hnα : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  let q : ℝ := ((n : ℝ) + γ) / ((n : ℝ) - α)
  have hq : 0 < q := div_pos hnγ hnα
  have h1q : 1 / q = ((n : ℝ) - α) / ((n : ℝ) + γ) := one_div_div _ _
  let C : ℝ := ((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
    (((n : ℝ) - α) / ((n : ℝ) + γ))
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnum_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) := one_sub_prime_rpow_neg_pos p hn_pos
  have hden_pos : 0 < 1 - (p : ℝ) ^ (-((n : ℝ) + γ)) := one_sub_prime_rpow_neg_pos p hnγ
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  refine le_antisymm ?_ ?_
  · have hupp := padicFractionalHardyOp_weak_bound p n hα0 hαn hnγ
      (memLp_unitBallIndicator_one p n)
    simpa only [eLpNorm_unitBallIndicator_one, mul_one] using hupp
  · refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hlt ↦ ?_
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
    have hrC : (r : ℝ) < C := by
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hlt
    let δ : ℝ := (1 - (r : ℝ) / C) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr ((div_lt_one hC_pos).mpr hrC))
    have hδ_lt_one : δ < 1 := by
      have h1 : (1 - (r : ℝ) / C) / 2 < 1 / 2 :=
        div_lt_div_of_pos_right (sub_lt_self 1 (div_pos hr_pos hC_pos)) two_pos
      have h2 : (1 / 2 : ℝ) < 1 := by norm_num
      exact lt_trans h1 h2
    have h1mδ_pos : 0 < 1 - δ := by linarith
    let base : ℝ := (p : ℝ) ^ (-((n : ℝ) + γ))
    have hbase_nonneg : 0 ≤ base := Real.rpow_nonneg hp0.le _
    have hbase_lt_one : base < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hnγ)
    have hlim : Tendsto (fun m : ℕ ↦ (1 - δ) * C * (1 - base ^ (m + 1)) ^ (1 / q))
        atTop (𝓝 ((1 - δ) * C)) := by
      have hp0' : Tendsto (fun m : ℕ ↦ base ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt_one).comp
          (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun m : ℕ ↦ (1 - base ^ (m + 1)) ^ (1 / q)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hp0').rpow_const (Or.inl (sub_ne_zero.mpr one_ne_zero))
      simpa using h1.const_mul ((1 - δ) * C)
    have hr_lt_lim : (r : ℝ) < (1 - δ) * C := by
      have h1 : (1 - δ) * C = ((r : ℝ) + C) / 2 := by
        dsimp only [δ]
        field_simp [hC_pos.ne']
        ring
      linarith
    obtain ⟨m₀, hm₀⟩ := (Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hr_lt_lim)))
    let m : ℕ := max m₀ 1
    have hm_ge : m₀ ≤ m := le_max_left _ _
    have hm_pos : 1 ≤ m := le_max_right _ _
    let t : ℝ := (1 - δ) * (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α)))
    have ht_pos : 0 < t := mul_pos h1mδ_pos (Real.rpow_pos_of_pos hp0 _)
    let K : ℕ := Int.toNat ⌊(((n : ℝ) - α) / α) * (m : ℝ)⌋
    have hK_le : (K : ℝ) ≤ (((n : ℝ) - α) / α) * (m : ℝ) := by
      have hnonneg : 0 ≤ (((n : ℝ) - α) / α) * (m : ℝ) :=
        mul_nonneg (div_nonneg hnα.le hα0.le) (Nat.cast_nonneg m)
      have hfl_nonneg : (0 : ℤ) ≤ ⌊(((n : ℝ) - α) / α) * (m : ℝ)⌋ := Int.floor_nonneg.mpr hnonneg
      calc (K : ℝ) = ((⌊(((n : ℝ) - α) / α) * (m : ℝ)⌋ : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
        _ ≤ (((n : ℝ) - α) / α) * (m : ℝ) := Int.floor_le _
    let finsetJ : Finset ℤ := Finset.Icc (-(K : ℤ)) (m : ℤ)
    have hdisj : (finsetJ : Set ℤ).PairwiseDisjoint
        (fun j ↦ sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro x hxi hxj
      simp only [mem_sphere, dist_zero_right] at hxi hxj
      exact hij ((zpow_right_strictMono₀ hp1).injective (hxi.symm.trans hxj))
    have hsub_spheres : (⋃ j ∈ finsetJ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) ⊆
        {x : Fin n → ℚ_[p] | t < ‖padicFractionalHardyOp p n α (unitBallIndicator p n) x‖} := by
      intro x hx
      rw [mem_iUnion₂] at hx
      obtain ⟨j, hj_mem, hj_norm⟩ := hx
      dsimp only [finsetJ] at hj_mem
      rw [Finset.mem_Icc] at hj_mem
      obtain ⟨hj_lo, hj_hi⟩ := hj_mem
      simp only [mem_sphere, dist_zero_right] at hj_norm
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hj_norm
        exact (zpow_pos hp0 j).ne' hj_norm.symm
      simp only [mem_ofPred_eq]
      rw [padicFractionalHardyOp_unitBallIndicator_eq p n α hx0]
      by_cases hj0 : j ≤ 0
      · have hx1 : ‖x‖ ≤ 1 := by
          rw [hj_norm]
          exact zpow_le_one_of_nonpos₀ hp1.le hj0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), hj_norm,
          ← Real.rpow_intCast, ← Real.rpow_mul hp0.le]
        have hexp : -((m : ℝ) * ((n : ℝ) - α)) ≤ (j : ℝ) * α := by
          have hj_real : -(K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_lo
          have h1 : -(((n : ℝ) - α) / α * (m : ℝ)) ≤ (j : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hα0.le
          have hα_ne : α ≠ 0 := hα0.ne'
          field_simp [hα_ne] at h2 ⊢
          linarith
        have hpow_le : (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) ≤ (p : ℝ) ^ ((j : ℝ) * α) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le hexp
        calc t = (1 - δ) * (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) := rfl
          _ < 1 * (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) :=
              mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hp0 _)
          _ = (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) := one_mul _
          _ ≤ (p : ℝ) ^ ((j : ℝ) * α) := hpow_le
      · rw [not_le] at hj0
        have hx1 : ¬‖x‖ ≤ 1 := by
          rw [not_le, hj_norm]
          exact one_lt_zpow₀ hp1 hj0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), hj_norm,
          ← Real.rpow_intCast, ← Real.rpow_mul hp0.le]
        have hj_real : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_hi
        have hexp : -((m : ℝ) * ((n : ℝ) - α)) ≤ (j : ℝ) * (α - (n : ℝ)) := by nlinarith
        have hpow_le : (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) ≤
            (p : ℝ) ^ ((j : ℝ) * (α - (n : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le hexp
        calc t = (1 - δ) * (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) := rfl
          _ < 1 * (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) :=
              mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hp0 _)
          _ = (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) := one_mul _
          _ ≤ (p : ℝ) ^ ((j : ℝ) * (α - (n : ℝ))) := hpow_le
    have hsum_eq : ∑ j ∈ finsetJ,
        weightedPadicMeasure p n (padicPowerWeight p n γ)
          (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) =
        ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
          (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) + γ)) * (1 - base ^ (m + K + 1))) := by
      simp_rw [weightedPadicMeasure_powerWeight_sphere p n γ]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
        mul_nonneg hnum_pos.le (Real.rpow_nonneg hp0.le _))]
      congr 1
      have hreindex : ∑ j ∈ finsetJ, (1 - (p : ℝ) ^ (-(n : ℝ))) *
          (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) + γ)) =
          ∑ k ∈ Finset.range (m + K + 1), (1 - (p : ℝ) ^ (-(n : ℝ))) *
            (p : ℝ) ^ ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ((n : ℝ) + γ)) := by
        refine Finset.sum_nbij (fun j ↦ (m - j).toNat) ?_ ?_ ?_ ?_
        · intro j hj
          dsimp only [finsetJ] at hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        · intro a ha b hb hab
          dsimp only [finsetJ, m, K] at ha hb hab ⊢
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
          omega
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨(m : ℤ) - (k : ℤ), ?_, ?_⟩
          · dsimp only [finsetJ, m, K] at hk ⊢; rw [Finset.mem_coe, Finset.mem_Icc]; omega
          · dsimp only [m, K] at hk ⊢; omega
        · intro j hj
          dsimp only [finsetJ] at hj
          rw [Finset.mem_Icc] at hj
          have hjeq : (m : ℤ) - (((m : ℤ) - j).toNat : ℤ) = j := by omega
          rw [hjeq]
      rw [hreindex]
      have hterm_k : ∀ k : ℕ, (1 - (p : ℝ) ^ (-(n : ℝ))) *
          (p : ℝ) ^ ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ((n : ℝ) + γ)) =
          ((1 - (p : ℝ) ^ (-(n : ℝ))) * (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) + γ))) * base ^ k := by
        intro k
        dsimp only [base]
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-((n : ℝ) + γ))), ← Real.rpow_mul hp0.le,
          mul_assoc, ← Real.rpow_add hp0]
        congr 1
        push_cast
        ring_nf
      simp_rw [hterm_k, ← Finset.mul_sum, geom_sum_eq hbase_lt_one.ne]
      have hneg : base - 1 = -(1 - (p : ℝ) ^ (-((n : ℝ) + γ))) := by
        dsimp only [base]; ring
      rw [hneg]
      field_simp [hden_pos.ne']
      ring
    have hmeas_ge : ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) /
        (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
        (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) + γ)) * (1 - base ^ (m + K + 1))) ≤
        weightedPadicMeasure p n (padicPowerWeight p n γ)
          {x | t < ‖padicFractionalHardyOp p n α (unitBallIndicator p n) x‖} := by
      calc ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) /
              (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) *
              (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) + γ)) * (1 - base ^ (m + K + 1)))
          = ∑ j ∈ finsetJ, weightedPadicMeasure p n (padicPowerWeight p n γ)
              (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) := hsum_eq.symm
        _ = weightedPadicMeasure p n (padicPowerWeight p n γ)
              (⋃ j ∈ finsetJ, sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ j)) :=
            (measure_biUnion_finset hdisj (fun _ _ ↦ isClosed_sphere.measurableSet)).symm
        _ ≤ weightedPadicMeasure p n (padicPowerWeight p n γ)
              {x | t < ‖padicFractionalHardyOp p n α (unitBallIndicator p n) x‖} :=
            measure_mono hsub_spheres
    have hprod_ge : ENNReal.ofReal ((1 - δ) * C * (1 - base ^ (m + K + 1)) ^ (1 / q)) ≤
        weightedWeakLpENorm p n (padicFractionalHardyOp p n α (unitBallIndicator p n))
          q (padicPowerWeight p n γ) := by
      rw [weightedWeakLpENorm_eq_iSup p n _ hq _]
      refine le_trans ?_ (le_iSup (fun t' : ℝ ↦ ⨆ (_ : t' ∈ Ioi (0 : ℝ)),
        ENNReal.ofReal t' * (weightedPadicMeasure p n (padicPowerWeight p n γ)
          {x | t' < ‖padicFractionalHardyOp p n α (unitBallIndicator p n) x‖}) ^ (1 / q)) t)
      have ht' : t ∈ Ioi (0 : ℝ) := ht_pos
      refine le_trans ?_ (le_iSup (fun (_ : t ∈ Ioi (0 : ℝ)) ↦
        ENNReal.ofReal t * (weightedPadicMeasure p n (padicPowerWeight p n γ)
          {x | t < ‖padicFractionalHardyOp p n α (unitBallIndicator p n) x‖}) ^ (1 / q)) ht')
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hmeas_ge (one_div_nonneg.mpr hq.le)) zero_le)
      have h1mbase_pow : 0 ≤ 1 - base ^ (m + K + 1) :=
        sub_nonneg.mpr (pow_le_one₀ hbase_nonneg hbase_lt_one.le)
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg hnum_pos.le hden_pos.le) (Real.rpow_nonneg hp0.le _)) h1mbase_pow)
        (one_div_nonneg.mpr hq.le), ← ENNReal.ofReal_mul ht_pos.le]
      refine ENNReal.ofReal_le_ofReal (Eq.ge ?_)
      have hexp_cancel : ((p : ℝ) ^ ((m : ℝ) * ((n : ℝ) + γ))) ^ (1 / q) =
          (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) - α)) := by
        rw [← Real.rpow_mul hp0.le, h1q]
        congr 1
        field_simp [hnγ.ne']
      rw [Real.mul_rpow (mul_nonneg (div_nonneg hnum_pos.le hden_pos.le)
        (Real.rpow_nonneg hp0.le _)) h1mbase_pow,
        Real.mul_rpow (div_nonneg hnum_pos.le hden_pos.le) (Real.rpow_nonneg hp0.le _),
        hexp_cancel]
      dsimp only [t, C]
      calc (1 - δ) * (p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) *
            (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^ (1 / q) *
              (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) - α)) *
              (1 - base ^ (m + K + 1)) ^ (1 / q))
          = (1 - δ) *
              (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^ (1 / q)) *
              (1 - base ^ (m + K + 1)) ^ (1 / q) *
              ((p : ℝ) ^ (-((m : ℝ) * ((n : ℝ) - α))) * (p : ℝ) ^ ((m : ℝ) * ((n : ℝ) - α))) := by
            ring
        _ = (1 - δ) *
              (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
                (((n : ℝ) - α) / ((n : ℝ) + γ))) *
              (1 - base ^ (m + K + 1)) ^ (1 / q) := by
            rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero, mul_one, h1q]
    have hmon_m : (r : ℝ) < (1 - δ) * C * (1 - base ^ (m + K + 1)) ^ (1 / q) := by
      refine (hm₀ m hm_ge).trans_le ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h1mδ_pos.le hC_pos.le)
      refine Real.rpow_le_rpow (sub_nonneg.mpr (pow_le_one₀ hbase_nonneg hbase_lt_one.le))
        ?_ (one_div_nonneg.mpr hq.le)
      refine sub_le_sub_left (pow_le_pow_of_le_one hbase_nonneg hbase_lt_one.le ?_) 1
      omega
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_of_lt (((ENNReal.ofReal_lt_ofReal_iff (lt_trans hr_pos hmon_m)).mpr hmon_m).trans_le
      hprod_ge)

/-- Optimality of the constant in Theorem 2.1 (`main.tex:116, 194-197`): any
constant $C'$ satisfying
$\|H_\alpha^p f\|_{L^{(n+\gamma)/(n-\alpha),\infty}(|\mathbf{x}|_p^\gamma;\mathbb{Q}_p^n)}
\le C' \|f\|_{L^1(\mathbb{Q}_p^n)}$ for all $f \in L^1(\mathbb{Q}_p^n)$ must satisfy
$C \le C'$. -/
theorem padicFractionalHardyOp_weak_optimal_const [NeZero n] {α γ C' : ℝ} (hα0 : 0 < α)
    (hαn : α < n) (hnγ : 0 < (n : ℝ) + γ)
    (hbound : ∀ f : (Fin n → ℚ_[p]) → ℂ, MemLp f 1 (Padic.padicHaarMeasure p n) →
      weightedWeakLpENorm p n (padicFractionalHardyOp p n α f)
        (((n : ℝ) + γ) / ((n : ℝ) - α)) (padicPowerWeight p n γ) ≤
      ENNReal.ofReal C' * eLpNorm f 1 (Padic.padicHaarMeasure p n)) :
    ((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
      (((n : ℝ) - α) / ((n : ℝ) + γ)) ≤ C' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnum_pos : 0 < 1 - (p : ℝ) ^ (-(n : ℝ)) := one_sub_prime_rpow_neg_pos p hn_pos
  have hden_pos : 0 < 1 - (p : ℝ) ^ (-((n : ℝ) + γ)) := one_sub_prime_rpow_neg_pos p hnγ
  have hC_pos : 0 < ((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
      (((n : ℝ) - α) / ((n : ℝ) + γ)) :=
    Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  have h0 := hbound (unitBallIndicator p n) (memLp_unitBallIndicator_one p n)
  rw [padicFractionalHardyOp_unitBallIndicator_weak_eq p n hα0 hαn hnγ,
    eLpNorm_unitBallIndicator_one, mul_one] at h0
  by_contra hlt
  rw [not_le] at hlt
  have hC'0 : ENNReal.ofReal C' < ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) /
      (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^ (((n : ℝ) - α) / ((n : ℝ) + γ))) :=
    (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr hlt
  exact not_lt.mpr h0 hC'0

/-- Theorem 2.1 (`main.tex:112-117`): sharp weak endpoint estimate for the $p$-adic
fractional Hardy operator $H_\alpha^p$ on $L^1(\mathbb{Q}_p^n)$ for $0 < \alpha < n$ and
$n + \gamma > 0$. -/
theorem padicFractionalHardyOp_sharp_weak_bound [NeZero n] {α γ : ℝ} (hα0 : 0 < α)
    (hαn : α < n) (hnγ : 0 < (n : ℝ) + γ) :
    (∀ f : (Fin n → ℚ_[p]) → ℂ, MemLp f 1 (Padic.padicHaarMeasure p n) →
      weightedWeakLpENorm p n (padicFractionalHardyOp p n α f)
        (((n : ℝ) + γ) / ((n : ℝ) - α)) (padicPowerWeight p n γ) ≤
      ENNReal.ofReal (((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
        (((n : ℝ) - α) / ((n : ℝ) + γ))) *
        eLpNorm f 1 (Padic.padicHaarMeasure p n)) ∧
    (∀ C' : ℝ,
      (∀ f : (Fin n → ℚ_[p]) → ℂ, MemLp f 1 (Padic.padicHaarMeasure p n) →
        weightedWeakLpENorm p n (padicFractionalHardyOp p n α f)
          (((n : ℝ) + γ) / ((n : ℝ) - α)) (padicPowerWeight p n γ) ≤
        ENNReal.ofReal C' * eLpNorm f 1 (Padic.padicHaarMeasure p n)) →
      ((1 - (p : ℝ) ^ (-(n : ℝ))) / (1 - (p : ℝ) ^ (-((n : ℝ) + γ)))) ^
        (((n : ℝ) - α) / ((n : ℝ) + γ)) ≤ C') :=
  ⟨fun _ hf ↦ padicFractionalHardyOp_weak_bound p n hα0 hαn hnγ hf,
   fun _ hbound ↦ padicFractionalHardyOp_weak_optimal_const p n hα0 hαn hnγ hbound⟩

end FractionalHardyWeak

end Papers.arxiv_2002_08045
