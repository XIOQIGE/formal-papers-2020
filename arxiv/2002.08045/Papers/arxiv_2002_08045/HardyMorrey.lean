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

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sharp Weak Bounds for the $p$-adic Hardy Operator on Central Morrey Spaces (`arXiv:2002.08045v1`)

Formalizes Section 3 (Theorem 3.1, lines 201–276) of Amjad Hussain, Naqash Sarfraz,
and Ferit Gürbüz, *Sharp Weak Bounds for $p$-adic Hardy operators on $p$-adic Linear Spaces*
(`arXiv:2002.08045v1`):

1. **Pointwise radial central Morrey bound** (`norm_padicHardyOp_le_centralMorrey`,
   `main.tex:209-212`): for $1 \le q < \infty$, $-1/q \le \lambda < 0$, and
   $f \in \dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$,
   $|(H^p f)(\mathbf{x})| \le |\mathbf{x}|_p^{n\lambda} \|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)}$
   for all $\mathbf{x} \ne \mathbf{0}$.
2. **Weak central Morrey boundedness** (`padicHardyOp_weakCentralMorrey_le`, equation (3.1),
   `main.tex:213-227`):
   $\|H^p f\|_{W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} \le
   \|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)}$.
3. **Extremal evaluation and sharp constant $1$** (`padicCentralMorreyENorm_unitBallIndicator`,
   `padicHardyOp_unitBallIndicator_eq`, `padicHardyOp_unitBallIndicator_weakCentralMorrey_eq`,
   equation (3.2), `padicHardyOp_weakCentralMorrey_optimal_const`,
   `padicHardyOp_sharp_weakCentralMorrey_bound`, Theorem 3.1): exact norm calculations
   for $f_0 = \chi_{B_0}$ showing $\|f_0\|_{\dot{B}^{q,\lambda}} = 1 =
   \|H^p f_0\|_{W\dot{B}^{q,\lambda}}$ and proving that the operator norm bound $1$ is optimal.

## Main declarations

- `Papers.arxiv_2002_08045.norm_padicHardyOp_le_centralMorrey`: pointwise central Morrey bound
  (`main.tex:209-212`).
- `Papers.arxiv_2002_08045.padicHardyOp_weakCentralMorrey_le`: weak central Morrey inequality
  (3.1).
- `Papers.arxiv_2002_08045.padicCentralMorreyENorm_unitBallIndicator`,
  `Papers.arxiv_2002_08045.padicHardyOp_unitBallIndicator_eq`,
  `Papers.arxiv_2002_08045.padicHardyOp_unitBallIndicator_weakCentralMorrey_eq`: exact norms
  (3.2) on $f_0 = \chi_{B_0}$.
- `Papers.arxiv_2002_08045.padicHardyOp_weakCentralMorrey_optimal_const`,
  `Papers.arxiv_2002_08045.padicHardyOp_sharp_weakCentralMorrey_bound`: Theorem 3.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2002.08045v1`, Section 3, lines 201–276):
- Lines 209–212: `norm_padicHardyOp_le_centralMorrey`.
- Equation (3.1) (lines 213–227): `padicHardyOp_weakCentralMorrey_le`.
- Lines 230–247: `padicCentralMorreyENorm_unitBallIndicator`,
  `memPadicCentralMorrey_unitBallIndicator`, `padicHardyOp_unitBallIndicator_eq`.
- Equation (3.2) (lines 249–273):
  `padicWeakCentralMorreyBallTerm_padicHardyOp_unitBallIndicator_of_nonpos`,
  `padicHardyOp_unitBallIndicator_weakCentralMorrey_eq`.
- Theorem 3.1 (lines 203–207, 274–276): `padicHardyOp_weakCentralMorrey_optimal_const`,
  `padicHardyOp_sharp_weakCentralMorrey_bound`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2002_08045

section HardyMorrey

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (prime_one_lt_real p)

private lemma exists_zpow_bracket {R : ℝ} (hR : 0 < R) :
    ∃ J₀ : ℤ, (p : ℝ) ^ J₀ < R ∧ R ≤ (p : ℝ) ^ (J₀ + 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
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

/-- Pointwise radial bound via Hölder's inequality (`main.tex:209-212`): for $1 \le q < \infty$,
$-1/q \le \lambda < 0$, $f \in \dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$, and
$\mathbf{x} \ne \mathbf{0}$,
$|(H^p f)(\mathbf{x})| \le
|\mathbf{x}|_p^{n\lambda} \|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)}$. -/
theorem norm_padicHardyOp_le_centralMorrey [NeZero n]
    {f : (Fin n → ℚ_[p]) → ℂ} {q lam : ℝ}
    (hq : 1 ≤ q) (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0)
    (hf : MemPadicCentralMorrey p n f q lam) {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    ‖padicHardyOp p n f x‖ ≤
      ‖x‖ ^ ((n : ℝ) * lam) * (padicCentralMorreyENorm p n f q lam).toReal := by
  have _ := hlam_lo
  have _ := hlam_hi
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  rw [padicHardyOp_of_ne_zero p n f hx, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  obtain ⟨k, hk, _⟩ := Padic.existsUnique_zpow_eq_norm_of_ne_zero (p := p) hx
  let Bk : Set (Fin n → ℚ_[p]) := closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k)
  let ν : Measure (Fin n → ℚ_[p]) := (Padic.padicHaarMeasure p n).restrict Bk
  have hν_univ : ν univ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * k)) := by
    simp [ν, Bk, Padic.padicHaarMeasure_closedBall_zpow]
  have hν_top : ν univ ≠ ∞ := by
    rw [hν_univ]
    exact ENNReal.ofReal_ne_top
  have hlp : MemLp f (ENNReal.ofReal q) ν :=
    MemPadicCentralMorrey.memLp_closedBall p n hq_pos hf k
  have hholder : eLpNorm f 1 ν ≤
      eLpNorm f (ENNReal.ofReal q) ν * ν univ ^ (1 - 1 / q) := by
    have hpq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hq
    have : IsFiniteMeasure ν := ⟨hν_top.lt_top⟩
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hlp.aestronglyMeasurable
    simpa [ENNReal.toReal_ofReal hq_pos.le, one_div] using h1
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_term : eLpNorm f (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1 / q))) *
        padicCentralMorreyENorm p n f q lam := by
    have hterm := padicCentralMorreyBallTerm_le p n f q lam k
    rw [padicCentralMorreyBallTerm_def] at hterm
    have hscale_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1 / q))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp0 _)
    have hmul := mul_le_mul_of_nonneg_left hterm hscale_pos.le
    have hpref : ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1 / q))) =
        (ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (1 + lam * q)))) ^ (1 / q) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _), ← Real.rpow_mul hp0.le]
      congr 2
      field_simp [hq_pos.ne']
      ring
    have hcancel : ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1 / q))) *
        (ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (k : ℝ) * (1 + lam * q)))) *
          ∫⁻ y in Bk, ‖f y‖ₑ ^ q ∂(Padic.padicHaarMeasure p n)) ^ (1 / q) =
        eLpNorm f (ENNReal.ofReal q) ν := by
      rw [hpref, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _), ← Real.rpow_add hp0,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hlp.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le]
    rwa [hcancel] at hmul
  have heLp1_le : eLpNorm f 1 ν ≤
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1))) *
        padicCentralMorreyENorm p n f q lam := by
    calc eLpNorm f 1 ν
        ≤ eLpNorm f (ENNReal.ofReal q) ν * ν univ ^ (1 - 1 / q) := hholder
      _ ≤ (ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1 / q))) *
            padicCentralMorreyENorm p n f q lam) *
            (ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * k))) ^ (1 - 1 / q) := by
          rw [hν_univ]
          exact mul_le_mul_of_nonneg_right hq_term zero_le
      _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1))) *
            padicCentralMorreyENorm p n f q lam := by
          rw [ENNReal.ofReal_rpow_of_pos (zpow_pos hp0 _), ← Real.rpow_intCast,
            ← Real.rpow_mul hp0.le, mul_right_comm,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _), ← Real.rpow_add hp0]
          congr 3
          push_cast
          ring
  have hint_le : ‖∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, f y ∂(Padic.padicHaarMeasure p n)‖ ≤
      (p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1)) *
        (padicCentralMorreyENorm p n f q lam).toReal := by
    have hball_eq : closedBall (0 : Fin n → ℚ_[p]) ‖x‖ = Bk := by simp [Bk, hk]
    rw [hball_eq]
    calc ‖∫ y in Bk, f y ∂(Padic.padicHaarMeasure p n)‖
        ≤ ∫ y in Bk, ‖f y‖ ∂(Padic.padicHaarMeasure p n) :=
          norm_integral_le_integral_norm _
      _ = (eLpNorm f 1 ν).toReal := by
          rw [integral_norm_eq_lintegral_eNorm hlp.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_eNorm hlp.aestronglyMeasurable]
      _ ≤ (ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1))) *
            padicCentralMorreyENorm p n f q lam).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne) heLp1_le
      _ = (p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1)) *
            (padicCentralMorreyENorm p n f q lam).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hp0.le _)]
  calc ‖x‖ ^ (-(n : ℝ)) *
        ‖∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, f y ∂(Padic.padicHaarMeasure p n)‖
      ≤ ‖x‖ ^ (-(n : ℝ)) *
          ((p : ℝ) ^ ((n : ℝ) * (k : ℝ) * (lam + 1)) *
            (padicCentralMorreyENorm p n f q lam).toReal) :=
        mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (norm_nonneg x) _)
    _ = ‖x‖ ^ ((n : ℝ) * lam) * (padicCentralMorreyENorm p n f q lam).toReal := by
        rw [hk, ← Real.rpow_intCast, ← mul_assoc, ← Real.rpow_mul hp0.le,
          ← Real.rpow_add hp0, ← Real.rpow_mul hp0.le]
        congr 2
        ring

/-- Weak central Morrey bound (3.1) (`main.tex:203-205, 213-227`): for $1 \le q < \infty$,
$-1/q \le \lambda < 0$, and $f \in \dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$,
$$\|H^p f\|_{W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} \le
\|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)}.$$ -/
theorem padicHardyOp_weakCentralMorrey_le [NeZero n] {f : (Fin n → ℚ_[p]) → ℂ} {q lam : ℝ}
    (hq : 1 ≤ q) (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0)
    (hf : MemPadicCentralMorrey p n f q lam) :
    padicWeakCentralMorreyENorm p n (padicHardyOp p n f) q lam ≤
      padicCentralMorreyENorm p n f q lam := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  let C₂ : ℝ := (padicCentralMorreyENorm p n f q lam).toReal
  have hC₂_ofReal : ENNReal.ofReal C₂ = padicCentralMorreyENorm p n f q lam :=
    ENNReal.ofReal_toReal hf.2.ne
  rw [← hC₂_ofReal]
  refine iSup_le fun γ ↦ ?_
  rw [padicWeakCentralMorreyBallTerm_def,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hq_pos.le, ← one_div]
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ht ↦ ?_
  have ht_pos : 0 < t := ht
  by_cases hC₂ : C₂ = 0
  · have hemp : {x : Fin n → ℚ_[p] | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, ← ofReal_norm]
      rw [ENNReal.ofReal_le_ofReal_iff ht_pos.le]
      by_cases hx : x = 0
      · subst hx; simp [ht_pos.le]
      · exact (norm_padicHardyOp_le_centralMorrey p n hq hlam_lo hlam_hi hf hx).trans
          (by simp [C₂, hC₂, ht_pos.le])
    rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos), mul_zero,
      mul_zero]
    exact bot_le
  · have hC₂_pos : 0 < C₂ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hC₂)
    have hnlam_pos : 0 < (n : ℝ) * (-lam) := mul_pos hn_pos (neg_pos.mpr hlam_hi)
    let R : ℝ := (C₂ / t) ^ (1 / ((n : ℝ) * (-lam)))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC₂_pos ht_pos) _
    obtain ⟨J₀, hJ₀_lt, hJ₀_ge⟩ := exists_zpow_bracket p hR_pos
    have hsub_J₀ : {x : Fin n → ℚ_[p] | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ} ⊆
        closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ J₀) := by
      intro x hx
      simp only [mem_ofPred_eq, ← ofReal_norm] at hx
      have hxt : t < ‖padicHardyOp p n f x‖ :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_pos.le).mp hx
      have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        simp at hxt
        linarith
      have hpt : t < ‖x‖ ^ ((n : ℝ) * lam) * C₂ :=
        hxt.trans_le (norm_padicHardyOp_le_centralMorrey p n hq hlam_lo hlam_hi hf hx0)
      obtain ⟨j, hj, _⟩ := Padic.existsUnique_zpow_eq_norm_of_ne_zero (p := p) hx0
      rw [hj] at hpt
      have hpow_lt : (p : ℝ) ^ j < R := by
        have h1 : (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) * (-lam))) < C₂ / t := by
          have hpos : 0 < (p : ℝ) ^ ((j : ℝ) * ((n : ℝ) * (-lam))) := Real.rpow_pos_of_pos hp0 _
          rw [lt_div_iff₀ ht_pos, mul_comm]
          have heq : ((p : ℝ) ^ j) ^ ((n : ℝ) * lam) =
              ((p : ℝ) ^ ((j : ℝ) * ((n : ℝ) * (-lam))))⁻¹ := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg hp0.le]
            congr 1; ring
          rw [heq] at hpt
          have hmul := mul_lt_mul_of_pos_left hpt hpos
          rwa [mul_inv_cancel_left₀ hpos.ne' C₂, mul_comm] at hmul
        have h2 : ((p : ℝ) ^ ((j : ℝ) * ((n : ℝ) * (-lam)))) ^ (1 / ((n : ℝ) * (-lam))) < R :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hp0.le _) h1 (one_div_pos.mpr hnlam_pos)
        rwa [← Real.rpow_mul hp0.le, mul_assoc, mul_one_div_cancel hnlam_pos.ne', mul_one,
          Real.rpow_intCast] at h2
      have hj_le : j ≤ J₀ := by
        by_contra hgt
        rw [not_le] at hgt
        have hJ₀_le : (p : ℝ) ^ (J₀ + 1) ≤ (p : ℝ) ^ j :=
          (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
        linarith
      simp only [mem_closedBall, dist_zero_right, hj]
      exact (zpow_le_zpow_iff_right₀ hp1).mpr hj_le
    have hJ₀_bound : t * (p : ℝ) ^ (-((n : ℝ) * (J₀ : ℝ) * lam)) ≤ C₂ := by
      have h1 := Real.rpow_lt_rpow (zpow_nonneg hp0.le J₀) hJ₀_lt hnlam_pos
      dsimp only [R] at h1
      rw [← Real.rpow_mul (div_nonneg hC₂_pos.le ht_pos.le),
        one_div_mul_cancel hnlam_pos.ne', Real.rpow_one, ← Real.rpow_intCast,
        ← Real.rpow_mul hp0.le, lt_div_iff₀ ht_pos, mul_comm] at h1
      have hexp : (J₀ : ℝ) * ((n : ℝ) * (-lam)) = -((n : ℝ) * (J₀ : ℝ) * lam) := by ring
      rw [hexp] at h1
      exact h1.le
    by_cases hγJ₀ : γ ≤ J₀
    · have hmeas_le : (Padic.padicHaarMeasure p n).restrict
          (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
          {x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ} ≤
          ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ))) := by
        rw [Measure.restrict_apply' measurableSet_closedBall]
        calc Padic.padicHaarMeasure p n
                ({x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ} ∩
                  closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
            ≤ Padic.padicHaarMeasure p n
                (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)) :=
              measure_mono inter_subset_right
          _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ))) := by
              rw [Padic.padicHaarMeasure_closedBall_zpow, ← Real.rpow_intCast]
              push_cast; rfl
      calc ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) *
            (ENNReal.ofReal t * ((Padic.padicHaarMeasure p n).restrict
              (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
              {x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ}) ^ (1 / q))
          ≤ ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) *
              (ENNReal.ofReal t *
                (ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ)))) ^ (1 / q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ENNReal.rpow_le_rpow hmeas_le (one_div_nonneg.mpr hq_pos.le)) zero_le) zero_le
        _ ≤ ENNReal.ofReal C₂ := by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
              ← ENNReal.ofReal_mul ht_pos.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.rpow_mul hp0.le, mul_left_comm, ← Real.rpow_add hp0]
            have hexp : -((n : ℝ) * (γ : ℝ) * (lam + 1 / q)) + (n : ℝ) * (γ : ℝ) * (1 / q) =
                -((n : ℝ) * (γ : ℝ) * lam) := by ring
            rw [hexp]
            have hγ_le_J₀ : -((n : ℝ) * (γ : ℝ) * lam) ≤ -((n : ℝ) * (J₀ : ℝ) * lam) := by
              have hγ_real : (γ : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hγJ₀
              nlinarith
            calc t * (p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * lam))
                ≤ t * (p : ℝ) ^ (-((n : ℝ) * (J₀ : ℝ) * lam)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hp1.le hγ_le_J₀) ht_pos.le
              _ ≤ C₂ := hJ₀_bound
    · rw [not_le] at hγJ₀
      have hmeas_le : (Padic.padicHaarMeasure p n).restrict
          (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
          {x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ} ≤
          ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (J₀ : ℝ))) := by
        calc (Padic.padicHaarMeasure p n).restrict
                (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
                {x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ}
            ≤ Padic.padicHaarMeasure p n
                {x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ} :=
              Measure.restrict_apply_le _ _
          _ ≤ Padic.padicHaarMeasure p n
                (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ J₀)) :=
              measure_mono hsub_J₀
          _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (J₀ : ℝ))) := by
              rw [Padic.padicHaarMeasure_closedBall_zpow, ← Real.rpow_intCast]
              push_cast; rfl
      calc ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) *
            (ENNReal.ofReal t * ((Padic.padicHaarMeasure p n).restrict
              (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
              {x | ENNReal.ofReal t < ‖padicHardyOp p n f x‖ₑ}) ^ (1 / q))
          ≤ ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) *
              (ENNReal.ofReal t *
                (ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (J₀ : ℝ)))) ^ (1 / q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ENNReal.rpow_le_rpow hmeas_le (one_div_nonneg.mpr hq_pos.le)) zero_le) zero_le
        _ ≤ ENNReal.ofReal C₂ := by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
              ← ENNReal.ofReal_mul ht_pos.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.rpow_mul hp0.le]
            have hγ_ge_J₀ : -((n : ℝ) * (γ : ℝ) * (lam + 1 / q)) ≤
                -((n : ℝ) * (J₀ : ℝ) * (lam + 1 / q)) := by
              have hγ_real : (J₀ : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγJ₀.le
              have hnonneg : 0 ≤ lam + 1 / q := by linarith
              have h1 : (n : ℝ) * (J₀ : ℝ) ≤ (n : ℝ) * (γ : ℝ) :=
                mul_le_mul_of_nonneg_left hγ_real hn_pos.le
              have h2 : (n : ℝ) * (J₀ : ℝ) * (lam + 1 / q) ≤
                  (n : ℝ) * (γ : ℝ) * (lam + 1 / q) :=
                mul_le_mul_of_nonneg_right h1 hnonneg
              linarith
            calc (p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q))) *
                  (t * (p : ℝ) ^ ((n : ℝ) * (J₀ : ℝ) * (1 / q)))
                ≤ (p : ℝ) ^ (-((n : ℝ) * (J₀ : ℝ) * (lam + 1 / q))) *
                    (t * (p : ℝ) ^ ((n : ℝ) * (J₀ : ℝ) * (1 / q))) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le hp1.le hγ_ge_J₀)
                    (mul_nonneg ht_pos.le (Real.rpow_nonneg hp0.le _))
              _ = t * (p : ℝ) ^ (-((n : ℝ) * (J₀ : ℝ) * lam)) := by
                  rw [mul_left_comm, ← Real.rpow_add hp0]
                  congr 2
                  ring
              _ ≤ C₂ := hJ₀_bound

/-- Exact central Morrey norm of $f_0 = \chi_{B_0}$ (`main.tex:231-240`): for $0 < q < \infty$ and
$-1/q \le \lambda < 0$, $\|f_0\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} = 1$. -/
theorem padicCentralMorreyENorm_unitBallIndicator {q lam : ℝ} (hq : 0 < q)
    (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0) :
    padicCentralMorreyENorm p n (unitBallIndicator p n) q lam = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  refine le_antisymm ?_ ?_
  · refine iSup_le fun γ ↦ ?_
    rw [padicCentralMorreyBallTerm_def]
    by_cases hγ0 : γ ≤ 0
    · have hsub : closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ) ⊆
          closedBall (0 : Fin n → ℚ_[p]) 1 :=
        closedBall_subset_closedBall (zpow_le_one_of_nonpos₀ hp1.le hγ0)
      have hint : ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ),
          ‖unitBallIndicator p n x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n) =
          ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ))) := by
        have hcongr : EqOn (fun x ↦ ‖unitBallIndicator p n x‖ₑ ^ q) (fun _ ↦ (1 : ℝ≥0∞))
            (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)) := by
          intro x hx
          dsimp only
          rw [unitBallIndicator_apply_of_mem p n (hsub hx)]
          simp
        rw [setLIntegral_congr_fun measurableSet_closedBall hcongr, setLIntegral_const,
          Padic.padicHaarMeasure_closedBall_zpow, one_mul, ← Real.rpow_intCast]
        push_cast; rfl
      rw [hint, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _),
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hp0 _)
          (Real.rpow_pos_of_pos hp0 _)),
        ← Real.rpow_add hp0, ← Real.rpow_mul hp0.le]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hp1.le ?_)
      have hγ_real : (γ : ℝ) ≤ 0 := by exact_mod_cast hγ0
      have hexp : (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)) + (n : ℝ) * (γ : ℝ)) * (1 / q) =
          -((n : ℝ) * (γ : ℝ) * lam) := by
        field_simp [hq.ne']
        ring
      rw [hexp]
      have h1 : 0 ≤ (γ : ℝ) * lam := mul_nonneg_of_nonpos_of_nonpos hγ_real hlam_hi.le
      have h2 : 0 ≤ (n : ℝ) * ((γ : ℝ) * lam) := mul_nonneg (Nat.cast_nonneg n) h1
      linarith
    · rw [not_le] at hγ0
      have hsub : closedBall (0 : Fin n → ℚ_[p]) 1 ⊆
          closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ) :=
        closedBall_subset_closedBall (one_le_zpow₀ hp1.le hγ0.le)
      have hint : ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ),
          ‖unitBallIndicator p n x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n) = 1 := by
        have hfun : (fun x ↦ ‖unitBallIndicator p n x‖ₑ ^ q) =
            (closedBall (0 : Fin n → ℚ_[p]) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext x
          by_cases hx : x ∈ closedBall (0 : Fin n → ℚ_[p]) 1
          · simp [hx]
          · simp [hx, ENNReal.zero_rpow_of_pos hq]
        rw [hfun, setLIntegral_indicator measurableSet_closedBall, inter_eq_left.mpr hsub,
          setLIntegral_const, Padic.padicHaarMeasure_closedBall_zero_one, one_mul]
      rw [hint, mul_one, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
        ← Real.rpow_mul hp0.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hp1.le ?_)
      have hγ_real : (0 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ0.le
      have hnonneg : 0 ≤ 1 + lam * q := by
        have h1 : -(1 / q) * q ≤ lam * q := mul_le_mul_of_nonneg_right hlam_lo hq.le
        have h2 : (1 / q) * q = 1 := one_div_mul_cancel hq.ne'
        linarith
      have h1q_nonneg : 0 ≤ 1 / q := one_div_nonneg.mpr hq.le
      have h1 : 0 ≤ (n : ℝ) * (γ : ℝ) * (1 + lam * q) * (1 / q) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hγ_real) hnonneg) h1q_nonneg
      linarith
  · refine le_trans ?_ (padicCentralMorreyBallTerm_le p n (unitBallIndicator p n) q lam 0)
    rw [padicCentralMorreyBallTerm_def]
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, zpow_zero]
    have hcongr : EqOn (fun x ↦ ‖unitBallIndicator p n x‖ₑ ^ q) (fun _ ↦ (1 : ℝ≥0∞))
        (closedBall (0 : Fin n → ℚ_[p]) 1) := by
      intro x hx
      dsimp only
      rw [unitBallIndicator_apply_of_mem p n hx]
      simp
    rw [setLIntegral_congr_fun measurableSet_closedBall hcongr, setLIntegral_const,
      Padic.padicHaarMeasure_closedBall_zero_one, one_mul, ENNReal.one_rpow]

theorem memPadicCentralMorrey_unitBallIndicator {q lam : ℝ} (hq : 0 < q)
    (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0) :
    MemPadicCentralMorrey p n (unitBallIndicator p n) q lam := by
  refine ⟨aestronglyMeasurable_unitBallIndicator p n, ?_⟩
  rw [padicCentralMorreyENorm_unitBallIndicator p n hq hlam_lo hlam_hi]
  exact ENNReal.one_lt_top

/-- Exact evaluation of $H^p f_0$ on $f_0 = \chi_{B_0}$ (`main.tex:242-247`):
$(H^p f_0)(\mathbf{x}) = 1$ for $0 < |\mathbf{x}|_p \le 1$, and
$(H^p f_0)(\mathbf{x}) = |\mathbf{x}|_p^{-n}$ for $|\mathbf{x}|_p > 1$. -/
theorem padicHardyOp_unitBallIndicator_eq [NeZero n] {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    padicHardyOp p n (unitBallIndicator p n) x =
      if ‖x‖ ≤ 1 then 1 else ((‖x‖ ^ (-(n : ℝ)) : ℝ) : ℂ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  rw [padicHardyOp_of_ne_zero p n (unitBallIndicator p n) hx]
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
    have hcast : (p : ℝ) ^ ((n : ℤ) * k) = (p : ℝ) ^ ((n : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [hcast, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
    have hexp : (k : ℝ) * -(n : ℝ) + (n : ℝ) * (k : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one]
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

/-- Case 1 (`main.tex:250-256`): for $\gamma \le 0$, the local weak-$L^q(B_\gamma)$ ball term of
$H^p f_0$ equals $p^{-n\gamma\lambda}$. -/
theorem padicWeakCentralMorreyBallTerm_padicHardyOp_unitBallIndicator_of_nonpos [NeZero n]
    {q lam : ℝ} (hq : 0 < q) {γ : ℤ} (hγ : γ ≤ 0) :
    padicWeakCentralMorreyBallTerm p n (padicHardyOp p n (unitBallIndicator p n)) q lam γ =
      ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * lam))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real p
  have hp0 : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [padicWeakCentralMorreyBallTerm_def,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hq.le, ← one_div]
  have hsub1 : closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ) ⊆
      closedBall (0 : Fin n → ℚ_[p]) 1 :=
    closedBall_subset_closedBall (zpow_le_one_of_nonpos₀ hp1.le hγ)
  have hsup_eq : (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t *
      ((Padic.padicHaarMeasure p n).restrict
        (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))
        {x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ^ (1 / q)) =
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ) * (1 / q))) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
      have ht_pos : 0 < t := ht
      by_cases ht1 : t < 1
      · have hmeas_le : (Padic.padicHaarMeasure p n).restrict
            (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
            {x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ≤
            ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ))) := by
          rw [Measure.restrict_apply' measurableSet_closedBall]
          calc Padic.padicHaarMeasure p n
                  ({x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ∩
                    closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
              ≤ Padic.padicHaarMeasure p n
                  (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)) :=
                measure_mono inter_subset_right
            _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ))) := by
                rw [Padic.padicHaarMeasure_closedBall_zpow, ← Real.rpow_intCast]
                push_cast; rfl
        calc ENNReal.ofReal t *
              ((Padic.padicHaarMeasure p n).restrict
                (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
                {x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ}) ^ (1 / q)
            ≤ ENNReal.ofReal 1 *
                (ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ)))) ^ (1 / q) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal ht1.le)
                (ENNReal.rpow_le_rpow hmeas_le (one_div_nonneg.mpr hq.le))
          _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ) * (1 / q))) := by
              rw [ENNReal.ofReal_one, one_mul,
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
                ← Real.rpow_mul hp0.le]
      · rw [not_lt] at ht1
        have hemp : {x : Fin n → ℚ_[p] |
            ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ∩
            closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ) = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
            ← ofReal_norm]
          intro htx _hxb
          have hxt : t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ :=
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_pos.le).mp htx
          have hle : ‖padicHardyOp p n (unitBallIndicator p n) x‖ ≤ t := by
            by_cases hx : x = 0
            · subst hx; simp only [padicHardyOp_zero, norm_zero]; exact zero_le_one.trans ht1
            · rw [padicHardyOp_unitBallIndicator_eq p n hx]
              by_cases hx1 : ‖x‖ ≤ 1
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, norm_one]; exact ht1
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
                have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                have hle1 : ‖x‖ ^ (-(n : ℝ)) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hx1) (neg_nonpos.mpr hn_nonneg)
                exact hle1.trans ht1
          exact not_lt.mpr hle hxt
        rw [Measure.restrict_apply' measurableSet_closedBall, hemp, measure_empty,
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), mul_zero]
        exact bot_le
    · refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hlt ↦ ?_
      have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      have hr_lt : (r : ℝ) < (p : ℝ) ^ ((n : ℝ) * (γ : ℝ) * (1 / q)) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hp0 _)).mp hlt
      let t : ℝ := (r : ℝ) / (p : ℝ) ^ ((n : ℝ) * (γ : ℝ) * (1 / q))
      have ht_pos : 0 < t := div_pos hr_pos (Real.rpow_pos_of_pos hp0 _)
      have ht_lt_one : t < 1 := (div_lt_one (Real.rpow_pos_of_pos hp0 _)).mpr hr_lt
      have hmeas_eq : (Padic.padicHaarMeasure p n).restrict
          (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
          {x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} =
          ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * (γ : ℝ))) := by
        rw [Measure.restrict_apply' measurableSet_closedBall]
        have hset_eq : {x : Fin n → ℚ_[p] |
            ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ∩
            closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ) =
            closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ) \ {0} := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, ← ofReal_norm]
          constructor
          · rintro ⟨htx, hxb⟩
            refine ⟨hxb, ?_⟩
            intro h0
            subst h0
            simp at htx
          · rintro ⟨hxb, hx0⟩
            rw [mem_singleton_iff] at hx0
            refine ⟨?_, hxb⟩
            have hx1 : ‖x‖ ≤ 1 := by
              have := hsub1 hxb
              simpa [mem_closedBall] using this
            rw [padicHardyOp_unitBallIndicator_eq p n hx0,
              ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, norm_one]
            exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht_lt_one
        have h0_meas : Padic.padicHaarMeasure p n ({0} : Set (Fin n → ℚ_[p])) = 0 := by
          refine le_antisymm ?_ zero_le
          refine ENNReal.le_of_forall_pos_nnreal_lt fun ε hε hlt ↦ ?_
          obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ε : ℝ)⁻¹ hp1
          have hsub0 : ({0} : Set (Fin n → ℚ_[p])) ⊆ closedBall 0 ((p : ℝ) ^ (-(m : ℤ))) :=
            singleton_subset_iff.mpr (mem_closedBall_self (zpow_nonneg hp0.le _))
          have hlt_eps : Padic.padicHaarMeasure p n ({0} : Set (Fin n → ℚ_[p])) < (ε : ℝ≥0∞) := by
            calc Padic.padicHaarMeasure p n ({0} : Set (Fin n → ℚ_[p]))
                ≤ Padic.padicHaarMeasure p n (closedBall 0 ((p : ℝ) ^ (-(m : ℤ)))) :=
                  measure_mono hsub0
              _ = ENNReal.ofReal ((p : ℝ) ^ ((n : ℤ) * -(m : ℤ))) :=
                  Padic.padicHaarMeasure_closedBall_zpow 0 (-(m : ℤ))
              _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-(m : ℤ))) := by
                  apply ENNReal.ofReal_le_ofReal
                  exact (zpow_le_zpow_iff_right₀ hp1).mpr (by
                    have hn1 : (1 : ℤ) ≤ n :=
                      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
                    nlinarith)
              _ < (ε : ℝ≥0∞) := by
                  rw [← ENNReal.ofReal_coe_nnreal]
                  refine (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hε)).mpr ?_
                  rw [zpow_neg, zpow_natCast]
                  exact inv_lt_of_inv_lt₀ (NNReal.coe_pos.mpr hε) hm
          exact absurd (hlt.trans hlt_eps) (lt_irrefl _)
        rw [hset_eq, measure_sdiff (singleton_subset_iff.mpr (mem_closedBall_self
          (zpow_nonneg hp0.le _))) (measurableSet_singleton 0).nullMeasurableSet
          (h0_meas ▸ ENNReal.zero_ne_top), h0_meas, tsub_zero,
          Padic.padicHaarMeasure_closedBall_zpow, ← Real.rpow_intCast]
        push_cast; rfl
      have hle_sup : ENNReal.ofReal t * ((Padic.padicHaarMeasure p n).restrict
          (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))
          {x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ^ (1 / q) ≤
          ⨆ t' ∈ Ioi (0 : ℝ), ENNReal.ofReal t' * ((Padic.padicHaarMeasure p n).restrict
            (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))
            {x | ENNReal.ofReal t' < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ^ (1 / q) := by
        have ht' : t ∈ Ioi (0 : ℝ) := ht_pos
        exact le_iSup₂ (f := fun t' (_ : t' ∈ Ioi (0 : ℝ)) ↦
          ENNReal.ofReal t' * ((Padic.padicHaarMeasure p n).restrict
            (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))
            {x | ENNReal.ofReal t' < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ^ (1 / q))
          t ht'
      have heq_lhs : (r : ℝ≥0∞) = ENNReal.ofReal t * ((Padic.padicHaarMeasure p n).restrict
          (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))
          {x | ENNReal.ofReal t < ‖padicHardyOp p n (unitBallIndicator p n) x‖ₑ} ^ (1 / q) := by
        rw [hmeas_eq, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 _),
          ← ENNReal.ofReal_mul ht_pos.le, ← Real.rpow_mul hp0.le]
        dsimp only [t]
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp0 _).ne', ENNReal.ofReal_coe_nnreal]
      exact heq_lhs.trans_le hle_sup
  rw [hsup_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _), ← Real.rpow_add hp0]
  congr 2
  ring

/-- Exact weak central Morrey norm (3.2) (`main.tex:254-273`) on $f_0 = \chi_{B_0}$:
$\|H^p f_0\|_{W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} = 1$. -/
theorem padicHardyOp_unitBallIndicator_weakCentralMorrey_eq [NeZero n] {q lam : ℝ}
    (hq : 1 ≤ q) (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0) :
    padicWeakCentralMorreyENorm p n (padicHardyOp p n (unitBallIndicator p n)) q lam = 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  refine le_antisymm ?_ ?_
  · have hupp := padicHardyOp_weakCentralMorrey_le p n hq hlam_lo hlam_hi
      (memPadicCentralMorrey_unitBallIndicator p n hq_pos hlam_lo hlam_hi)
    rwa [padicCentralMorreyENorm_unitBallIndicator p n hq_pos hlam_lo hlam_hi] at hupp
  · refine le_trans ?_
      (padicWeakCentralMorreyBallTerm_le p n (padicHardyOp p n (unitBallIndicator p n)) q lam 0)
    rw [padicWeakCentralMorreyBallTerm_padicHardyOp_unitBallIndicator_of_nonpos p n hq_pos le_rfl]
    simp

/-- Optimality of the constant $1$ in Theorem 3.1 (`main.tex:206, 274-276`): any
constant $C'$ satisfying
$\|H^p f\|_{W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} \le
C' \|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)}$
for all $f \in \dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ must satisfy $1 \le C'$. -/
theorem padicHardyOp_weakCentralMorrey_optimal_const [NeZero n] {q lam C' : ℝ}
    (hq : 1 ≤ q) (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0)
    (hbound : ∀ f : (Fin n → ℚ_[p]) → ℂ, MemPadicCentralMorrey p n f q lam →
      padicWeakCentralMorreyENorm p n (padicHardyOp p n f) q lam ≤
        ENNReal.ofReal C' * padicCentralMorreyENorm p n f q lam) :
    1 ≤ C' := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h0 := hbound (unitBallIndicator p n)
    (memPadicCentralMorrey_unitBallIndicator p n hq_pos hlam_lo hlam_hi)
  rw [padicHardyOp_unitBallIndicator_weakCentralMorrey_eq p n hq hlam_lo hlam_hi,
    padicCentralMorreyENorm_unitBallIndicator p n hq_pos hlam_lo hlam_hi, mul_one,
    ← ENNReal.ofReal_one] at h0
  by_contra hlt
  rw [not_le] at hlt
  exact not_lt.mpr h0 ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt)

/-- Theorem 3.1 (`main.tex:203-207`): sharp weak central Morrey bound for the $p$-adic
Hardy operator $H^p$ for $1 \le q < \infty$ and $-1/q \le \lambda < 0$. -/
theorem padicHardyOp_sharp_weakCentralMorrey_bound [NeZero n] {q lam : ℝ}
    (hq : 1 ≤ q) (hlam_lo : -(1 / q) ≤ lam) (hlam_hi : lam < 0) :
    (∀ f : (Fin n → ℚ_[p]) → ℂ, MemPadicCentralMorrey p n f q lam →
      padicWeakCentralMorreyENorm p n (padicHardyOp p n f) q lam ≤
        padicCentralMorreyENorm p n f q lam) ∧
    (∀ C' : ℝ,
      (∀ f : (Fin n → ℚ_[p]) → ℂ, MemPadicCentralMorrey p n f q lam →
        padicWeakCentralMorreyENorm p n (padicHardyOp p n f) q lam ≤
          ENNReal.ofReal C' * padicCentralMorreyENorm p n f q lam) →
      1 ≤ C') :=
  ⟨fun _ hf ↦ padicHardyOp_weakCentralMorrey_le p n hq hlam_lo hlam_hi hf,
   fun _ hbound ↦ padicHardyOp_weakCentralMorrey_optimal_const p n hq hlam_lo hlam_hi hbound⟩

end HardyMorrey

end Papers.arxiv_2002_08045
