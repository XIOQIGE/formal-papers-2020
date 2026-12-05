module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_08966.Defs

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Fourth-Moment Concentration for the Renewal Denominator Statistic (`arXiv:2012.08966`)

Fourth-moment martingale and Hoeffding-type concentration bounds for centered exponential
inter-arrival sums, yielding the `O(1 / N^2)` fourth-moment concentration bound
`integral_pow_four_denomStat_sub_le_renewal` (`E[(D_N - E[D_N])^4] ≤ C / N^2`) for the renewal
denominator statistic (`IsRenewalIncrements`), proved under standard Lean axioms.

## Source correspondence

`RandomTimes-ARXIV.tex` (`arXiv:2012.08966v1`, 2020-12-16):
- Section 3 (`Proposition 1`, `\label{pp1}`) and Appendix (`\label{eqn1}`, `\label{eqn2}`):
  strong law of large numbers for `D_N` under renewal sampling via fourth-moment concentration
  and Borel–Cantelli.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ}

private lemma memLp_finset_sum_fun {ι : Type*}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_pow_of_memLp
    {f : Ω → ℝ} {k p : ℕ} (hk : k ≠ 0) (hp : p ≠ 0) (hf : MemLp f ((p * k : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω ↦ f ω ^ k) p P := by
  have hpk : ((p * k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp hk)
  rw [MemLp, ← Pi.pow_def, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top _) (hf.aestronglyMeasurable.pow k)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω ↦ ?_))
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpk
      (ENNReal.natCast_ne_top _) hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top)
  simp only [Pi.pow_apply, Real.eNorm_eq_ofReal_abs, abs_pow, ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, mul_comm (k : ℝ)]

private lemma memLp_mul_of_memLp_two_mul
    {f g : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) P)
    (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) P) : MemLp (fun ω ↦ f ω * g ω) p P := by
  refine ((memLp_pow_of_memLp (k := 2) two_ne_zero hp (by simpa [mul_comm] using hf)).add
    (memLp_pow_of_memLp (k := 2) two_ne_zero hp (by simpa [mul_comm] using hg))).of_le
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (add_nonneg (sq_nonneg (f ω)) (sq_nonneg (g ω)))]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]

private lemma integrable_pow_of_memLp
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k P) : Integrable (fun ω ↦ f ω ^ k) P :=
  memLp_one_iff_integrable.mp (by simpa using memLp_pow_of_memLp hk one_ne_zero (by simpa using hf))

private lemma integrable_pow_mul_pow_of_memLp
    {f g : Ω → ℝ} {k₁ k₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hf : MemLp f ((2 * k₁ : ℕ) : ℝ≥0∞) P) (hg : MemLp g ((2 * k₂ : ℕ) : ℝ≥0∞) P) :
    Integrable (fun ω ↦ f ω ^ k₁ * g ω ^ k₂) P :=
  memLp_one_iff_integrable.mp (by
    simpa using memLp_mul_of_memLp_two_mul one_ne_zero
      (memLp_pow_of_memLp hk₁ two_ne_zero (by simpa [mul_comm] using hf))
      (memLp_pow_of_memLp hk₂ two_ne_zero (by simpa [mul_comm] using hg)))

private lemma integral_add3_const_mul
    {f₁ f₂ f₃ : Ω → ℝ} (c₁ c₂ c₃ : ℝ)
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) ∂P =
      c₁ * (∫ ω, f₁ ω ∂P) + c₂ * (∫ ω, f₂ ω ∂P) + c₃ * (∫ ω, f₃ ω ∂P) := by
  rw [integral_add (f := fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω) (g := fun ω ↦ c₃ * f₃ ω)
      ((h₁.const_mul c₁).add (h₂.const_mul c₂)) (h₃.const_mul c₃),
    integral_add (f := fun ω ↦ c₁ * f₁ ω) (g := fun ω ↦ c₂ * f₂ ω)
      (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integral_add5_const_mul
    {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (c₁ c₂ c₃ c₄ c₅ : ℝ)
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) :
    ∫ ω, (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω) ∂P =
      c₁ * (∫ ω, f₁ ω ∂P) + c₂ * (∫ ω, f₂ ω ∂P) + c₃ * (∫ ω, f₃ ω ∂P) +
        c₄ * (∫ ω, f₄ ω ∂P) + c₅ * (∫ ω, f₅ ω ∂P) := by
  have h123 : Integrable (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) P :=
    ((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)
  rw [show (fun ω ↦ c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω) =
        fun ω ↦ 1 * (c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) + c₄ * f₄ ω + c₅ * f₅ ω by ext ω; ring,
      integral_add3_const_mul 1 c₄ c₅ h123 h₄ h₅, integral_add3_const_mul c₁ c₂ c₃ h₁ h₂ h₃,
      one_mul]

private lemma indepFun_finset_sum_of_disjoint
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X P) (hX_aem : ∀ r, AEMeasurable (X r) P)
    {A B : Finset ℕ} (hdisj : Disjoint A B) :
    IndepFun (fun ω ↦ ∑ r ∈ A, X r ω) (fun ω ↦ ∑ r ∈ B, X r ω) P := by
  rw [show (fun ω ↦ ∑ r ∈ A, X r ω) = (fun v : A → ℝ ↦ ∑ r, v r) ∘ fun ω (r : A) ↦ X r.1 ω from
      funext fun ω ↦ (Finset.sum_coe_sort A (fun r ↦ X r ω)).symm,
    show (fun ω ↦ ∑ r ∈ B, X r ω) = (fun w : B → ℝ ↦ ∑ r, w r) ∘ fun ω (r : B) ↦ X r.1 ω from
      funext fun ω ↦ (Finset.sum_coe_sort B (fun r ↦ X r ω)).symm]
  exact (hX.indepFun_finset₀ A B hdisj hX_aem).comp
    (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)
    (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)

private lemma indepFun_integral_mul_eq
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
  hXY.integral_fun_comp_mul_comp (f := fun x ↦ x) (g := fun y ↦ y)
    hX hY aemeasurable_id.aestronglyMeasurable aemeasurable_id.aestronglyMeasurable

private lemma integral_sq_sub_const_eq
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX : Integrable X P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P - c ^ 2) - 2 * c * (∫ ω, X ω ∂P - c) := by
  rw [show (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ 1 * X ω ^ 2 + (-2 * c) * X ω + 1 * c ^ 2 by
      ext ω; ring,
    integral_add3_const_mul 1 (-2 * c) 1 hX2 hX (integrable_const _), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring

private lemma integral_sq_mul_sq_le_weighted
    {X Y : Ω → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) {c : ℝ} (hc : 0 < c) :
    ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P ≤ (1 / c) * (∫ ω, X ω ^ 4 ∂P) + (c / 4) * (∫ ω, Y ω ^ 4 ∂P) := by
  have hX4i := integrable_pow_of_memLp (by norm_num : 4 ≠ 0) hX4
  have hY4i := integrable_pow_of_memLp (by norm_num : 4 ≠ 0) hY4
  refine (integral_mono (integrable_pow_mul_pow_of_memLp (by norm_num) (by norm_num) hX4 hY4)
    ((hX4i.const_mul (1 / c)).add (hY4i.const_mul (c / 4))) fun ω ↦ by
      simp only [Pi.add_apply]
      have hpos : 0 ≤ (1 / c) * (X ω ^ 2 - (c / 2) * Y ω ^ 2) ^ 2 := by positivity
      linarith [show (1 / c) * X ω ^ 4 + (c / 4) * Y ω ^ 4 - X ω ^ 2 * Y ω ^ 2 =
        (1 / c) * (X ω ^ 2 - (c / 2) * Y ω ^ 2) ^ 2 by field_simp; ring]).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (f := fun ω ↦ (1 / c) * X ω ^ 4) (g := fun ω ↦ (c / 4) * Y ω ^ 4)
    (hX4i.const_mul (1 / c)) (hY4i.const_mul (c / 4)), integral_const_mul, integral_const_mul]

private lemma four_mul_abs_integral_mul_cube_le
    {X Y : Ω → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) {c : ℝ} (hc : 1 ≤ c) :
    4 * |∫ ω, X ω * Y ω ^ 3 ∂P| ≤
      (1 / c) * (∫ ω, X ω ^ 4 ∂P) + (3 * c) * (∫ ω, Y ω ^ 4 ∂P) := by
  have hcpos : 0 < c := by linarith
  have hX4i := integrable_pow_of_memLp (by norm_num : 4 ≠ 0) hX4
  have hY4i := integrable_pow_of_memLp (by norm_num : 4 ≠ 0) hY4
  have hXY3 : Integrable (fun ω ↦ X ω * Y ω ^ 3) P :=
    (memLp_one_iff_integrable.mp (by
      simpa using memLp_mul_of_memLp_two_mul one_ne_zero
        (memLp_mul_of_memLp_two_mul two_ne_zero hX4 hY4)
        (memLp_pow_of_memLp (k := 2) two_ne_zero two_ne_zero hY4))).congr
      (ae_of_all _ fun ω ↦ by ring)
  have habs_int : Integrable (fun ω ↦ |X ω| * |Y ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using hXY3.norm
  have hmono : ∫ ω, 4 * (|X ω| * |Y ω| ^ 3) ∂P ≤
      (1 / c) * (∫ ω, X ω ^ 4 ∂P) + (3 * c) * (∫ ω, Y ω ^ 4 ∂P) := by
    refine (integral_mono (habs_int.const_mul 4)
      ((hX4i.const_mul (1 / c)).add (hY4i.const_mul (3 * c))) fun ω ↦ by
        simp only [Pi.add_apply]
        rw [← mul_le_mul_iff_of_pos_left hcpos,
          show c * ((1 / c) * X ω ^ 4 + 3 * c * Y ω ^ 4) = X ω ^ 4 + 3 * c ^ 2 * Y ω ^ 4 by
            field_simp [hcpos.ne']]
        have hc2 : 0 ≤ c ^ 2 - c := by nlinarith
        have hnonneg : 0 ≤ (X ω ^ 2 - c * Y ω ^ 2) ^ 2 +
            2 * c * Y ω ^ 2 * (|X ω| - |Y ω|) ^ 2 + 2 * (c ^ 2 - c) * Y ω ^ 4 := by positivity
        linarith [show X ω ^ 4 + 3 * c ^ 2 * Y ω ^ 4 - c * (4 * (|X ω| * |Y ω| ^ 3)) =
          (X ω ^ 2 - c * Y ω ^ 2) ^ 2 + 2 * c * Y ω ^ 2 * (|X ω| - |Y ω|) ^ 2 +
            2 * (c ^ 2 - c) * Y ω ^ 4 by
          rw [show |Y ω| ^ 3 = Y ω ^ 2 * |Y ω| by
                rw [show |Y ω| ^ 3 = |Y ω| ^ 2 * |Y ω| by ring, sq_abs],
              show (|X ω| - |Y ω|) ^ 2 = |X ω| ^ 2 - 2 * |X ω| * |Y ω| + |Y ω| ^ 2 by ring,
              sq_abs, sq_abs]; ring]).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (f := fun ω ↦ (1 / c) * X ω ^ 4) (g := fun ω ↦ (3 * c) * Y ω ^ 4)
      (hX4i.const_mul (1 / c)) (hY4i.const_mul (3 * c)), integral_const_mul, integral_const_mul]
  rw [integral_const_mul] at hmono
  exact (mul_le_mul_of_nonneg_left
    (((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq
      (integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])))
    (by norm_num)).trans hmono

private lemma one_add_two_div_pow_le_eight {N s : ℕ} (hN : 1 ≤ N) (hs : s ≤ N) :
    (1 + 2 / (N : ℝ)) ^ s ≤ 8 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsN : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hs
  have h3 : (s : ℝ) * (2 / (N : ℝ)) ≤ 2 := by rw [← mul_div_assoc, div_le_iff₀ hNpos]; linarith
  have h4 : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
  refine ((pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (2 / (N : ℝ))]) s).trans_eq
    (Real.exp_nat_mul _ s).symm).trans ((Real.exp_le_exp.mpr h3).trans ?_)
  rw [show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]; nlinarith [Real.exp_pos 1]

private lemma integral_pow_four_add_mul_indep_mean_zero
    [IsProbabilityMeasure P] {A B C : Ω → ℝ}
    (hA4 : MemLp A 4 P) (hB4 : MemLp B 4 P) (hC4 : MemLp C 4 P)
    (hind : IndepFun (fun ω ↦ (A ω, B ω)) C P) (hC0 : ∫ ω, C ω ∂P = 0) :
    ∫ ω, (A ω + B ω * C ω) ^ 4 ∂P =
      (∫ ω, A ω ^ 4 ∂P) + 6 * (∫ ω, A ω ^ 2 * B ω ^ 2 ∂P) * (∫ ω, C ω ^ 2 ∂P) +
        4 * (∫ ω, A ω * B ω ^ 3 ∂P) * (∫ ω, C ω ^ 3 ∂P) +
        (∫ ω, B ω ^ 4 ∂P) * (∫ ω, C ω ^ 4 ∂P) := by
  have hA2 : MemLp (fun ω ↦ A ω ^ 2) ((2 * 1 : ℕ) : ℝ≥0∞) P := by
    simpa using memLp_pow_of_memLp (k := 2) two_ne_zero two_ne_zero hA4
  have hB2 : MemLp (fun ω ↦ B ω ^ 2) ((2 * 1 : ℕ) : ℝ≥0∞) P := by
    simpa using memLp_pow_of_memLp (k := 2) two_ne_zero two_ne_zero hB4
  have hAB := memLp_mul_of_memLp_two_mul two_ne_zero hA4 hB4
  have hi1 : IndepFun (fun ω ↦ A ω ^ 3 * B ω) C P :=
    hind.comp ((measurable_fst.pow_const 3).mul measurable_snd) measurable_id
  have hi2 : IndepFun (fun ω ↦ A ω ^ 2 * B ω ^ 2) (fun ω ↦ C ω ^ 2) P :=
    hind.comp ((measurable_fst.pow_const 2).mul (measurable_snd.pow_const 2))
      (measurable_id.pow_const 2)
  have hi3 : IndepFun (fun ω ↦ A ω * B ω ^ 3) (fun ω ↦ C ω ^ 3) P :=
    hind.comp (measurable_fst.mul (measurable_snd.pow_const 3)) (measurable_id.pow_const 3)
  have hi4 : IndepFun (fun ω ↦ B ω ^ 4) (fun ω ↦ C ω ^ 4) P :=
    hind.comp (measurable_snd.pow_const 4) (measurable_id.pow_const 4)
  rw [show (fun ω ↦ (A ω + B ω * C ω) ^ 4) = fun ω ↦ 1 * A ω ^ 4 +
        4 * ((A ω ^ 3 * B ω) * C ω) + 6 * ((A ω ^ 2 * B ω ^ 2) * C ω ^ 2) +
        4 * ((A ω * B ω ^ 3) * C ω ^ 3) + 1 * (B ω ^ 4 * C ω ^ 4) by ext ω; ring,
    integral_add5_const_mul (f₁ := fun ω ↦ A ω ^ 4) (f₂ := fun ω ↦ (A ω ^ 3 * B ω) * C ω)
      (f₃ := fun ω ↦ (A ω ^ 2 * B ω ^ 2) * C ω ^ 2) (f₄ := fun ω ↦ (A ω * B ω ^ 3) * C ω ^ 3)
      (f₅ := fun ω ↦ B ω ^ 4 * C ω ^ 4) 1 4 6 4 1 (integrable_pow_of_memLp (by norm_num) hA4)
      (hi1.integrable_mul ((memLp_one_iff_integrable.mp (by
          simpa using memLp_mul_of_memLp_two_mul one_ne_zero hA2 hAB)).congr
        (ae_of_all _ fun ω ↦ by ring)) (hC4.integrable (by norm_num)))
      (hi2.integrable_mul (integrable_pow_mul_pow_of_memLp (by norm_num) (by norm_num) hA4 hB4)
        (integrable_pow_of_memLp (by norm_num) (hC4.mono_exponent (by norm_num))))
      (hi3.integrable_mul ((memLp_one_iff_integrable.mp (by
          simpa using memLp_mul_of_memLp_two_mul one_ne_zero hAB hB2)).congr
        (ae_of_all _ fun ω ↦ by ring))
        (integrable_pow_of_memLp (by norm_num) (hC4.mono_exponent (by norm_num))))
      (hi4.integrable_mul
        (integrable_pow_of_memLp (by norm_num) hB4) (integrable_pow_of_memLp (by norm_num) hC4)),
    indepFun_integral_mul_eq hi1 ((hA4.aemeasurable.pow_const 3).mul hB4.aemeasurable)
      hC4.aemeasurable,
    indepFun_integral_mul_eq hi2 ((hA4.aemeasurable.pow_const 2).mul
      (hB4.aemeasurable.pow_const 2)) (hC4.aemeasurable.pow_const 2),
    indepFun_integral_mul_eq hi3 (hA4.aemeasurable.mul (hB4.aemeasurable.pow_const 3))
      (hC4.aemeasurable.pow_const 3),
    indepFun_integral_mul_eq hi4 (hB4.aemeasurable.pow_const 4) (hC4.aemeasurable.pow_const 4),
    hC0]
  ring

private lemma fourth_moment_sum_indep_mean_zero
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hX4 : ∀ r, MemLp (X r) 4 P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    {C₂ C₄ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hvar : ∀ r, ∫ ω, X r ω ^ 2 ∂P ≤ C₂) (hfourth : ∀ r, ∫ ω, X r ω ^ 4 ∂P ≤ C₄) :
    ∀ m : ℕ,
      MemLp (fun ω ↦ ∑ r ∈ Finset.range m, X r ω) 4 P ∧
      ∫ ω, ∑ r ∈ Finset.range m, X r ω ∂P = 0 ∧
      ∫ ω, (∑ r ∈ Finset.range m, X r ω) ^ 2 ∂P ≤ (m : ℝ) * C₂ ∧
      ∫ ω, (∑ r ∈ Finset.range m, X r ω) ^ 4 ∂P ≤ (m : ℝ) * C₄ + 6 * (m : ℝ) ^ 2 * C₂ ^ 2
  | 0 => ⟨by simp, by simp, by simp, by simp⟩
  | m + 1 => by
      obtain ⟨hS4, hS0, hS2_bd, _⟩ :=
        fourth_moment_sum_indep_mean_zero hind hX4 hX0 hC₂0 hvar hfourth m
      let S : Ω → ℝ := fun ω ↦ ∑ r ∈ Finset.range m, X r ω
      have hind_SY : IndepFun S (X m) P := by
        simpa [S] using indepFun_finset_sum_of_disjoint hind (fun r ↦ (hX4 r).aemeasurable)
          (Finset.disjoint_singleton_right.mpr (Finset.notMem_range_self (n := m)))
      refine ⟨by simp_rw [Finset.sum_range_succ]; exact hS4.add (hX4 m),
        by simp_rw [Finset.sum_range_succ]
           rw [integral_add (hS4.integrable (by norm_num)) ((hX4 m).integrable (by norm_num)),
             hS0, hX0 m, add_zero], ?_, ?_⟩
      · rw [show (fun ω ↦ (∑ r ∈ Finset.range (m + 1), X r ω) ^ 2) =
            fun ω ↦ 1 * S ω ^ 2 + 2 * (S ω * X m ω) + 1 * X m ω ^ 2 by
              ext ω; simp only [S, Finset.sum_range_succ]; ring,
          integral_add3_const_mul (f₁ := fun ω ↦ S ω ^ 2) (f₂ := fun ω ↦ S ω * X m ω)
            (f₃ := fun ω ↦ X m ω ^ 2) 1 2 1
            (integrable_pow_of_memLp (k := 2) (by norm_num) (hS4.mono_exponent (by norm_num)))
            (hind_SY.integrable_mul
              (hS4.integrable (by norm_num)) ((hX4 m).integrable (by norm_num)))
            (integrable_pow_of_memLp (k := 2) (by norm_num)
              ((hX4 m).mono_exponent (by norm_num))),
          indepFun_integral_mul_eq hind_SY hS4.aemeasurable (hX4 m).aemeasurable, hS0, zero_mul]
        have hY2_bd := hvar m; push_cast; linarith
      · have h4 := integral_pow_four_add_mul_indep_mean_zero hS4 (memLp_const (1 : ℝ)) (hX4 m)
          (hind_SY.comp (measurable_id.prodMk measurable_const) measurable_id) (hX0 m)
        simp only [Finset.sum_range_succ, one_mul, one_pow, mul_one, integral_const,
          Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul] at h4 ⊢
        rw [h4, hS0]
        have hprod_bd : (∫ ω, S ω ^ 2 ∂P) * (∫ ω, X m ω ^ 2 ∂P) ≤ ((m : ℝ) * C₂) * C₂ :=
          mul_le_mul hS2_bd (hvar m) (integral_nonneg fun _ ↦ sq_nonneg _)
            (mul_nonneg (Nat.cast_nonneg m) hC₂0)
        have hY4_bd := hfourth m; push_cast; nlinarith [sq_nonneg C₂]

private lemma fourth_moment_weighted_sum_indep_le
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {B C₂ C₄ : ℝ} (_hB0 : 0 ≤ B)
    (hC₂0 : 0 ≤ C₂) (ha : ∀ r, |a r| ≤ B) (hind : iIndepFun X P)
    (hX4 : ∀ r, MemLp (X r) 4 P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hvar : ∀ r, ∫ ω, X r ω ^ 2 ∂P ≤ C₂) (hfourth : ∀ r, ∫ ω, X r ω ^ 4 ∂P ≤ C₄) (m : ℕ) :
    MemLp (fun ω ↦ ∑ r ∈ Finset.range m, a r * X r ω) 4 P ∧
    ∫ ω, ∑ r ∈ Finset.range m, a r * X r ω ∂P = 0 ∧
    ∫ ω, (∑ r ∈ Finset.range m, a r * X r ω) ^ 4 ∂P ≤
      (m : ℝ) * (B ^ 4 * C₄) + 6 * (m : ℝ) ^ 2 * (B ^ 2 * C₂) ^ 2 := by
  have ha2 (r : ℕ) : a r ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha r) 2
  have h := fourth_moment_sum_indep_mean_zero (X := fun r ω ↦ a r * X r ω)
    (hind.comp (fun r x ↦ a r * x) (fun _ ↦ measurable_const.mul measurable_id))
    (fun r ↦ (hX4 r).const_mul (a r)) (fun r ↦ by rw [integral_const_mul, hX0 r, mul_zero])
    (C₂ := B ^ 2 * C₂) (C₄ := B ^ 4 * C₄) (mul_nonneg (sq_nonneg B) hC₂0)
    (fun r ↦ by
      simp_rw [mul_pow, integral_const_mul]
      exact mul_le_mul (ha2 r) (hvar r) (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg B))
    (fun r ↦ by
      simp_rw [mul_pow, integral_const_mul]
      exact mul_le_mul (by
        rw [show a r ^ 4 = (a r ^ 2) ^ 2 by ring, show B ^ 4 = (B ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (ha2 r) 2)
        (hfourth r) (integral_nonneg fun _ ↦ by positivity) (by positivity)) m
  exact ⟨h.1, h.2.1, h.2.2.2⟩

private lemma fourth_moment_martingale_sum_le
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {c : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hξ_ind : iIndepFun ξ P) (hξ_memLp : ∀ r (p : ℝ≥0), MemLp (ξ r) p P)
    (hξ_zero : ∀ r, ∫ ω, ξ r ω ∂P = 0)
    (hξ_var : ∀ r, ∫ ω, ξ r ω ^ 2 ∂P ≤ 12 / (N : ℝ) ^ 2)
    (hξ_cube : ∀ r, |∫ ω, ξ r ω ^ 3 ∂P| ≤ 56 / (N : ℝ) ^ 3)
    (hξ_four : ∀ r, ∫ ω, ξ r ω ^ 4 ∂P ≤ 400 / (N : ℝ) ^ 4)
    (hc_bounds : ∀ r, 0 ≤ c r ∧ c r ≤ 1) :
    let M : ℕ → Ω → ℝ := fun s ω ↦ ∑ r ∈ Finset.range s, c s * ξ r ω
    let T : ℕ → Ω → ℝ := fun s ω ↦ ∑ u ∈ Finset.range s, M u ω * ξ u ω
    ∀ s : ℕ, s ≤ N →
      MemLp (T s) 4 P ∧
      ∫ ω, T s ω ∂P = 0 ∧
      ∫ ω, T s ω ^ 4 ∂P ≤ (s : ℝ) * (1 + 2 / (N : ℝ)) ^ s * (15000000 / (N : ℝ) ^ 4) := by
  intro M T
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hM_bd (s : ℕ) := fourth_moment_weighted_sum_indep_le zero_le_one (by positivity)
    (fun _ ↦ abs_le.mpr ⟨by linarith [(hc_bounds s).1], (hc_bounds s).2⟩)
    hξ_ind (fun r ↦ hξ_memLp r 4) hξ_zero hξ_var hξ_four s
  have hM_four (s : ℕ) (hs : s ≤ N) : ∫ ω, M s ω ^ 4 ∂P ≤ 1300 / (N : ℝ) ^ 2 := by
    have hsN : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hs
    have hs2 : (s : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
    have hs1 : (s : ℝ) ≤ (N : ℝ) ^ 2 := hsN.trans (le_self_pow₀ hNge1 (by norm_num))
    exact (hM_bd s).2.2.trans ((by gcongr :
      (s : ℝ) * (1 ^ 4 * (400 / (N : ℝ) ^ 4)) +
        6 * (s : ℝ) ^ 2 * (1 ^ 2 * (12 / (N : ℝ) ^ 2)) ^ 2 ≤
      (N : ℝ) ^ 2 * (1 ^ 4 * (400 / (N : ℝ) ^ 4)) +
        6 * (N : ℝ) ^ 2 * (1 ^ 2 * (12 / (N : ℝ) ^ 2)) ^ 2).trans
      ((by field_simp [hNpos.ne']; ring :
        (N : ℝ) ^ 2 * (1 ^ 4 * (400 / (N : ℝ) ^ 4)) +
          6 * (N : ℝ) ^ 2 * (1 ^ 2 * (12 / (N : ℝ) ^ 2)) ^ 2 = 1264 / (N : ℝ) ^ 2).trans_le
        (by gcongr; norm_num)))
  intro s
  induction s with
  | zero => intro _; refine ⟨by simp [T], by simp [T], by simp [T]⟩
  | succ s ih =>
    intro hs1
    have hs : s ≤ N := Nat.le_of_succ_le hs1
    obtain ⟨hTs4, hTs0, hTs4_bd⟩ := ih hs
    have hMs4 : MemLp (M s) 4 P := (hM_bd s).1
    have hUs4 : MemLp (fun ω ↦ M s ω * ξ s ω) 4 P :=
      memLp_mul_of_memLp_two_mul (by norm_num)
        (memLp_finset_sum_fun _ fun r _ ↦ (hξ_memLp r 8).const_mul (c s)) (hξ_memLp s 8)
    have hTs1_eq : T (s + 1) = fun ω ↦ T s ω + M s ω * ξ s ω := by
      ext ω; simp [T, Finset.sum_range_succ]
    have hind_TM_ξ : IndepFun (fun ω ↦ (T s ω, M s ω)) (ξ s) P := by
      have hi := hξ_ind.indepFun_finset₀ (Finset.range s) {s}
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_range_self (n := s)))
        fun r ↦ (hξ_memLp r 4).aemeasurable
      let mapTM : (Finset.range s → ℝ) → ℝ × ℝ := fun v ↦
        (∑ u : Finset.range s, (∑ r ∈ (Finset.range u.1).attach,
            c u.1 * v ⟨r.1, Finset.mem_range.mpr
              ((Finset.mem_range.mp r.2).trans (Finset.mem_range.mp u.2))⟩) * v u,
         ∑ r : Finset.range s, c s * v r)
      have hmapTM_meas : Measurable mapTM :=
        (Finset.measurable_sum _ fun u _ ↦
          (Finset.measurable_sum _ fun (r : Finset.range u.1) _ ↦
            measurable_const.mul (measurable_pi_apply (⟨r.1, Finset.mem_range.mpr
              ((Finset.mem_range.mp r.2).trans (Finset.mem_range.mp u.2))⟩ :
              Finset.range s))).mul (measurable_pi_apply u)).prodMk
          (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (measurable_pi_apply r))
      have h1 : (fun ω ↦ (T s ω, M s ω)) = mapTM ∘ fun ω (r : Finset.range s) ↦ ξ r.1 ω := by
        refine funext fun ω ↦ Prod.ext ?_ ?_
        · simp only [Function.comp_apply, mapTM, T, M]
          rw [← Finset.sum_coe_sort (Finset.range s)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1; exact (Finset.sum_attach (Finset.range u.1) (fun r ↦ c u.1 * ξ r ω)).symm
        · exact (Finset.sum_coe_sort (Finset.range s) (fun r ↦ c s * ξ r ω)).symm
      have h2 : ξ s = (fun w : ({s} : Finset ℕ) → ℝ ↦ w ⟨s, Finset.mem_singleton_self s⟩) ∘
          fun ω (r : ({s} : Finset ℕ)) ↦ ξ r.1 ω := rfl
      rw [h1, h2]; exact hi.comp hmapTM_meas (measurable_pi_apply _)
    have hT4_nn : 0 ≤ ∫ ω, T s ω ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
    have hM4_nn : 0 ≤ ∫ ω, M s ω ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
    have hN12 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hNge1 (by norm_num)
    have hN13 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hNge1 (by norm_num)
    have hN46 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hNge1 (by norm_num)
    have hb_quad : 6 * (∫ ω, T s ω ^ 2 * M s ω ^ 2 ∂P) * (∫ ω, ξ s ω ^ 2 ∂P) ≤
        (1 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) + (1300 / (N : ℝ) ^ 2) * (∫ ω, M s ω ^ 4 ∂P) := by
      have h1 := integral_sq_mul_sq_le_weighted hTs4 hMs4 (by norm_num : (0 : ℝ) < 72)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) (hξ_var s)
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      exact h2.trans ((by field_simp [hNpos.ne']; ring :
        6 * ((1 / 72 : ℝ) * (∫ ω, T s ω ^ 4 ∂P) + (72 / 4 : ℝ) * (∫ ω, M s ω ^ 4 ∂P)) *
          (12 / (N : ℝ) ^ 2) =
        (1 / (N : ℝ) ^ 2) * (∫ ω, T s ω ^ 4 ∂P) +
          (1296 / (N : ℝ) ^ 2) * (∫ ω, M s ω ^ 4 ∂P)).trans_le (by gcongr; norm_num))
    have hb_cube : 4 * (∫ ω, T s ω * M s ω ^ 3 ∂P) * (∫ ω, ξ s ω ^ 3 ∂P) ≤
        (1 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) + (9500 / (N : ℝ) ^ 2) * (∫ ω, M s ω ^ 4 ∂P) := by
      have h1 := four_mul_abs_integral_mul_cube_le hTs4 hMs4 (by norm_num : (1 : ℝ) ≤ 56)
      have h13 : (1 : ℝ) / (N : ℝ) ^ 3 ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos hN13
      have h94 : (9408 : ℝ) / (N : ℝ) ^ 3 ≤ 9500 / (N : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hNpos 2]
      have habs : 4 * (∫ ω, T s ω * M s ω ^ 3 ∂P) * (∫ ω, ξ s ω ^ 3 ∂P) ≤
          (4 * |∫ ω, T s ω * M s ω ^ 3 ∂P|) * |∫ ω, ξ s ω ^ 3 ∂P| :=
        (le_abs_self _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
      have h2 : 4 * (∫ ω, T s ω * M s ω ^ 3 ∂P) * (∫ ω, ξ s ω ^ 3 ∂P) ≤
          ((1 / 56 : ℝ) * (∫ ω, T s ω ^ 4 ∂P) + (3 * 56 : ℝ) * (∫ ω, M s ω ^ 4 ∂P)) *
            (56 / (N : ℝ) ^ 3) :=
        habs.trans (mul_le_mul h1 (hξ_cube s) (abs_nonneg _) (by positivity))
      have hsimp : ((1 / 56 : ℝ) * (∫ ω, T s ω ^ 4 ∂P) +
            (3 * 56 : ℝ) * (∫ ω, M s ω ^ 4 ∂P)) * (56 / (N : ℝ) ^ 3) =
          (1 / (N : ℝ) ^ 3) * (∫ ω, T s ω ^ 4 ∂P) +
            (9408 / (N : ℝ) ^ 3) * (∫ ω, M s ω ^ 4 ∂P) := by
        field_simp [hNpos.ne']; ring
      exact h2.trans (hsimp.trans_le (by gcongr))
    have hb_four : (∫ ω, M s ω ^ 4 ∂P) * (∫ ω, ξ s ω ^ 4 ∂P) ≤ 600000 / (N : ℝ) ^ 4 :=
      (mul_le_mul (hM_four s hs) (hξ_four s) (integral_nonneg fun _ ↦ by positivity)
        (by positivity)).trans ((by field_simp [hNpos.ne']; ring :
        (1300 / (N : ℝ) ^ 2) * (400 / (N : ℝ) ^ 4) = 520000 / (N : ℝ) ^ 6).trans_le
        (by gcongr; norm_num))
    have hM_comb : (1300 / (N : ℝ) ^ 2) * (∫ ω, M s ω ^ 4 ∂P) +
        (9500 / (N : ℝ) ^ 2) * (∫ ω, M s ω ^ 4 ∂P) ≤ 14400000 / (N : ℝ) ^ 4 :=
      (add_le_add (mul_le_mul_of_nonneg_left (hM_four s hs) (by positivity))
        (mul_le_mul_of_nonneg_left (hM_four s hs) (by positivity))).trans
        ((by field_simp [hNpos.ne']; ring :
          (1300 / (N : ℝ) ^ 2) * (1300 / (N : ℝ) ^ 2) +
            (9500 / (N : ℝ) ^ 2) * (1300 / (N : ℝ) ^ 2) = 14040000 / (N : ℝ) ^ 4).trans_le
          (by gcongr; norm_num))
    have hrec : ∫ ω, T (s + 1) ω ^ 4 ∂P ≤
        (1 + 2 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) + 15000000 / (N : ℝ) ^ 4 := by
      have heq := integral_pow_four_add_mul_indep_mean_zero hTs4 hMs4
        (hξ_memLp s 4) hind_TM_ξ (hξ_zero s)
      rw [hTs1_eq]
      linarith [heq, hb_quad, hb_cube, hb_four, hM_comb,
        show (1 + 2 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) = (∫ ω, T s ω ^ 4 ∂P) +
          (1 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) + (1 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) by ring,
        show (14400000 : ℝ) / (N : ℝ) ^ 4 + 600000 / (N : ℝ) ^ 4 = 15000000 / (N : ℝ) ^ 4 by ring]
    have hone_le_pow : (1 : ℝ) ≤ (1 + 2 / (N : ℝ)) ^ (s + 1) :=
      one_le_pow₀ (by linarith [show 0 ≤ 2 / (N : ℝ) by positivity])
    refine ⟨by rw [hTs1_eq]; exact hTs4.add hUs4, ?_, ?_⟩
    · rw [hTs1_eq, integral_add (hTs4.integrable (by norm_num)) (hUs4.integrable (by norm_num)),
        hTs0, zero_add]
      have h := indepFun_integral_mul_eq (hind_TM_ξ.comp measurable_snd measurable_id)
        hMs4.aemeasurable (hξ_memLp s 4).aemeasurable
      dsimp only [Function.comp_apply, id_eq] at h; rw [h, hξ_zero s, mul_zero]
    · have hstep_bd :
          (1 + 2 / (N : ℝ)) * (∫ ω, T s ω ^ 4 ∂P) + 15000000 / (N : ℝ) ^ 4 ≤
            (1 + 2 / (N : ℝ)) * ((s : ℝ) * (1 + 2 / (N : ℝ)) ^ s *
              (15000000 / (N : ℝ) ^ 4)) + 15000000 / (N : ℝ) ^ 4 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hTs4_bd (by positivity : 0 ≤ 1 + 2 / (N : ℝ))) _
      refine (hrec.trans hstep_bd).trans ?_
      rw [show (1 + 2 / (N : ℝ)) * ((s : ℝ) * (1 + 2 / (N : ℝ)) ^ s *
              (15000000 / (N : ℝ) ^ 4)) =
            (s : ℝ) * (1 + 2 / (N : ℝ)) ^ (s + 1) * (15000000 / (N : ℝ) ^ 4) by
          rw [pow_succ']; ring,
        Nat.cast_add, Nat.cast_one, add_mul, add_mul]
      rw [one_mul]
      exact add_le_add_right
        (le_mul_of_one_le_left (by positivity : 0 ≤ 15000000 / (N : ℝ) ^ 4) hone_le_pow) _

private lemma memLp_exp_increment (ht : IsRenewalIncrements P t) {N : ℕ} (hN : 1 ≤ N)
    (r : ℕ) (p : ℝ≥0) : MemLp (t N (r + 1)) p P := by
  have hlaw := ht.hasLaw hN (Nat.succ_pos r); rw [expMeasure] at hlaw
  exact hlaw.memLp (memLp_of_mem_interior_integrableExpSet
    (by rw [integrableExpSet_id_gammaMeasure one_pos (Nat.cast_pos.mpr hN), interior_Iio]
        exact Nat.cast_pos.mpr hN) p)

private lemma integral_abs_pow_centered_exp_le (ht : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) (r k : ℕ) :
    ∫ ω, |t N (r + 1) ω - (N : ℝ)⁻¹| ^ k ∂P ≤
      (2 ^ k * ((Nat.factorial k : ℝ) + 1)) / (N : ℝ) ^ k := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlaw := ht.hasLaw hN (Nat.succ_pos r)
  have hint_pow : Integrable (fun ω ↦ t N (r + 1) ω ^ k) P :=
    (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
      hlaw.aemeasurable).mp (hlaw.map_eq ▸ integrable_pow_expMeasure hNpos k)
  refine (integral_mono_ae
    (((memLp_exp_increment ht hN r k).sub (memLp_const ((N : ℝ)⁻¹))).integrable_norm_pow')
    ((hint_pow.add (integrable_const _)).const_mul (2 ^ k)) (by
      filter_upwards [ht.ae_pos_increment hN (Nat.succ_pos r)] with ω hω
      simp only [Pi.add_apply]
      have hbase : |t N (r + 1) ω - (N : ℝ)⁻¹| ≤ 2 * max (t N (r + 1) ω) ((N : ℝ)⁻¹) := by
        rcases le_total (t N (r + 1) ω) ((N : ℝ)⁻¹) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; linarith [inv_pos.mpr hNpos]
      have hmax : max (t N (r + 1) ω) ((N : ℝ)⁻¹) ^ k ≤ t N (r + 1) ω ^ k + ((N : ℝ)⁻¹) ^ k := by
        rcases le_total (t N (r + 1) ω) ((N : ℝ)⁻¹) with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg hω.le k]
        · rw [max_eq_left h]; linarith [pow_nonneg (inv_nonneg.mpr hNpos.le) k]
      exact (pow_le_pow_left₀ (abs_nonneg _) hbase k).trans
        (by rw [mul_pow]; gcongr))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hint_pow (integrable_const _), integral_const,
    ← integral_map (f := fun x : ℝ ↦ x ^ k) hlaw.aemeasurable
      (measurable_id.pow_const k).aestronglyMeasurable,
    hlaw.map_eq, integral_pow_expMeasure hNpos k, inv_pow]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; field_simp

private lemma centered_exp_moment_bounds (ht : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) (r : ℕ) :
    ∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ∂P = 0 ∧
    ∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ^ 2 ∂P ≤ 12 / (N : ℝ) ^ 2 ∧
    |∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ^ 3 ∂P| ≤ 56 / (N : ℝ) ^ 3 ∧
    ∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ^ 4 ∂P ≤ 400 / (N : ℝ) ^ 4 ∧
    ∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ^ 8 ∂P ≤ 11000000 / (N : ℝ) ^ 8 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlaw := ht.hasLaw hN (Nat.succ_pos r)
  have heven (m : ℕ) : ∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ^ (2 * m) ∂P ≤
      (2 ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ) + 1)) / (N : ℝ) ^ (2 * m) := by
    simpa only [pow_mul, sq_abs] using integral_abs_pow_centered_exp_le ht hN r (2 * m)
  refine ⟨?_, by simpa [Nat.factorial] using (heven 1).trans_eq (by ring), ?_,
    by simpa [Nat.factorial] using (heven 2).trans_eq (by ring),
    (by simpa [Nat.factorial] using (heven 4).trans_eq (by ring) :
      ∫ ω, (t N (r + 1) ω - (N : ℝ)⁻¹) ^ 8 ∂P ≤ 10322176 / (N : ℝ) ^ 8).trans
      (by gcongr; norm_num)⟩
  · rw [integral_sub ((memLp_exp_increment ht hN r 1).integrable le_rfl) (integrable_const _),
      ← integral_map (f := fun x : ℝ ↦ x) hlaw.aemeasurable measurable_id.aestronglyMeasurable,
      hlaw.map_eq, integral_id_expMeasure hNpos, integral_const]
    simp [Measure.real, measure_univ]
  · have h3 := integral_abs_pow_centered_exp_le ht hN r 3; simp only [Nat.factorial] at h3
    exact (((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq
      (integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs]))).trans
      (h3.trans_eq (by ring))

private lemma sum_range_mul_sum_range_succ (a b : ℕ → ℝ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, a i * ∑ r ∈ Finset.range (i + 1), b r =
      ∑ r ∈ Finset.range m, (∑ i ∈ Finset.Ico r m, a i) * b r
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_mul_sum_range_succ a b m,
        Finset.sum_range_succ (f := fun r ↦ (∑ i ∈ Finset.Ico r (m + 1), a i) * b r),
        Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_range_succ, mul_add, ← add_assoc]
      congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hmr := Finset.mem_range.mp hr
      rw [show Finset.Ico r (m + 1) = insert m (Finset.Ico r m) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert Finset.right_notMem_Ico]; ring

private lemma sq_sum_range_eq_diag_add_two_mul_offdiag (a : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, a j) ^ 2 =
      (∑ j ∈ Finset.range m, a j ^ 2) +
        2 * ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, a j * a k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_assoc 2, Finset.sum_mul]; ring

private lemma sum_range_sq_sum_range_succ (b : ℕ → ℝ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, (∑ r ∈ Finset.range (i + 1), b r) ^ 2 =
      (∑ r ∈ Finset.range m, ((Finset.Ico r m).card : ℝ) * b r ^ 2) +
        2 * ∑ s ∈ Finset.range m, ∑ r ∈ Finset.range s,
          ((Finset.Ico s m).card : ℝ) * (b r * b s)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_sq_sum_range_succ b m,
        sq_sum_range_eq_diag_add_two_mul_offdiag]
      simp only [Finset.sum_range_succ, Nat.card_Ico, Nat.add_sub_cancel_left,
        Nat.cast_one, one_mul]
      have hstep (k : ℕ) (hk : k < m) (x : ℝ) :
          ((m - k : ℕ) : ℝ) * x + x = ((m + 1 - k : ℕ) : ℝ) * x := by
        rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
      rw [show ∀ a₁ a₂ a₃ o₁ o₂ o₃ : ℝ,
          a₁ + 2 * o₁ + (a₂ + a₃ + 2 * (o₂ + o₃)) = (a₁ + a₂) + a₃ + 2 * ((o₁ + o₂) + o₃) by
            intros; ring]; congr 1
      · congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r hr ↦ hstep r (Finset.mem_range.mp hr) _
      · congr 1; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ hstep s (Finset.mem_range.mp hs) _

private lemma add_pow_four_le_eight (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have hpos : 0 ≤ (x - y) ^ 2 * ((x + y) ^ 2 + 2 * (x ^ 2 + y ^ 2)) +
      4 * (x ^ 2 - y ^ 2) ^ 2 := by positivity
  linarith [show 8 * (x ^ 4 + y ^ 4) - (x + y) ^ 4 =
    (x - y) ^ 2 * ((x + y) ^ 2 + 2 * (x ^ 2 + y ^ 2)) + 4 * (x ^ 2 - y ^ 2) ^ 2 by ring]

/-- `L^4` concentration rate `O(1 / N^2)` for the centered renewal denominator statistic:
`E[(D_N - E[D_N])^4] ≤ C / N^2` for all `N ≥ 1` and `0 < α ≤ 1`. -/
theorem integral_pow_four_denomStat_sub_le_renewal (ht : IsRenewalIncrements P t) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      Integrable (fun ω ↦
        (denomStat N (obsCount α N) (renewalTime N · t) ω -
          ∫ ω', denomStat N (obsCount α N) (renewalTime N · t) ω' ∂P) ^ 4) P ∧
      ∫ ω,
        (denomStat N (obsCount α N) (renewalTime N · t) ω -
          ∫ ω', denomStat N (obsCount α N) (renewalTime N · t) ω' ∂P) ^ 4 ∂P ≤
        C / (N : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  refine ⟨30000000000, by norm_num, fun N hN ↦ ?_⟩
  let m := obsCount α N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hm_le_N : (m : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (mul_nonneg hα0.le hNpos.le)).trans (by nlinarith)
  have hm_le_N_nat : m ≤ N := Nat.cast_le.mp hm_le_N
  let ξ : ℕ → Ω → ℝ := fun r ω ↦ t N (r + 1) ω - (N : ℝ)⁻¹
  have hξ_ind : iIndepFun ξ P := (ht.iIndepFun hN).comp (fun _ x ↦ x - (N : ℝ)⁻¹)
    (fun _ ↦ measurable_id.sub measurable_const)
  have hξ_memLp (r : ℕ) (p : ℝ≥0) : MemLp (ξ r) p P :=
    (memLp_exp_increment ht hN r p).sub (memLp_const _)
  have hξ_mom (r : ℕ) := centered_exp_moment_bounds ht hN r
  let w : ℕ → ℝ := fun r ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Ico r m, 2 * (((i : ℝ) + 1) / (N : ℝ))
  let c : ℕ → ℝ := fun r ↦ (N : ℝ)⁻¹ * ((Finset.Ico r m).card : ℝ)
  have hcard_le (r : ℕ) : ((Finset.Ico r m).card : ℝ) ≤ (N : ℝ) :=
    (Nat.cast_le.mpr (by simp only [Nat.card_Ico]; omega)).trans hm_le_N
  have hw_bounds (r : ℕ) : 0 ≤ w r ∧ w r ≤ 2 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦ by positivity), ?_⟩
    have hw_sum : ∑ i ∈ Finset.Ico r m, 2 * (((i : ℝ) + 1) / (N : ℝ)) ≤ 2 * (N : ℝ) := by
      have hterm : ∀ i ∈ Finset.Ico r m, 2 * (((i : ℝ) + 1) / (N : ℝ)) ≤ (2 : ℝ) := fun i hi ↦ by
        have hcast : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
          (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)).trans hm_le_N
        push_cast at hcast; rw [← mul_div_assoc, div_le_iff₀ hNpos]; linarith
      exact (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [hcard_le r])
    exact (mul_le_mul_of_nonneg_left hw_sum (inv_nonneg.mpr hNpos.le)).trans_eq
      (by field_simp [hNpos.ne'])
  have hc_bounds (r : ℕ) : 0 ≤ c r ∧ c r ≤ 1 :=
    ⟨mul_nonneg (inv_nonneg.mpr hNpos.le) (Nat.cast_nonneg _),
     (mul_le_mul_of_nonneg_left (hcard_le r) (inv_nonneg.mpr hNpos.le)).trans_eq
       (inv_mul_cancel₀ hNpos.ne')⟩
  let L : Ω → ℝ := fun ω ↦ ∑ r ∈ Finset.range m, w r * ξ r ω
  have hL_bd := fourth_moment_weighted_sum_indep_le (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
    (fun r ↦ abs_le.mpr ⟨by linarith [(hw_bounds r).1], (hw_bounds r).2⟩)
    hξ_ind (fun r ↦ hξ_memLp r 4) (fun r ↦ (hξ_mom r).1) (fun r ↦ (hξ_mom r).2.1)
    (fun r ↦ (hξ_mom r).2.2.2.1) m
  let ζ : ℕ → Ω → ℝ := fun r ω ↦ ξ r ω ^ 2 - ∫ ω', ξ r ω' ^ 2 ∂P
  let Q_diag : Ω → ℝ := fun ω ↦ ∑ r ∈ Finset.range m, c r * ζ r ω
  have hζ_memLp (r : ℕ) : MemLp (ζ r) 4 P :=
    (memLp_pow_of_memLp (k := 2) two_ne_zero (by norm_num) (hξ_memLp r 8)).sub (memLp_const _)
  have hζ_zero (r : ℕ) : ∫ ω, ζ r ω ∂P = 0 := by
    dsimp only [ζ]; rw [integral_sub (integrable_pow_of_memLp (by norm_num) (hξ_memLp r 2))
      (integrable_const _), integral_const]; simp [Measure.real, measure_univ]
  have hQ_diag_bd : MemLp Q_diag 4 P ∧ ∫ ω, Q_diag ω ∂P = 0 ∧
      ∫ ω, Q_diag ω ^ 4 ∂P ≤
        (m : ℝ) * (1 ^ 4 * (176000000 / (N : ℝ) ^ 8)) +
          6 * (m : ℝ) ^ 2 * (1 ^ 2 * (400 / (N : ℝ) ^ 4)) ^ 2 :=
    fourth_moment_weighted_sum_indep_le zero_le_one (by positivity : 0 ≤ 400 / (N : ℝ) ^ 4)
      (fun r ↦ abs_le.mpr ⟨by linarith [(hc_bounds r).1], (hc_bounds r).2⟩)
      (hξ_ind.comp (fun r x ↦ x ^ 2 - ∫ ω', ξ r ω' ^ 2 ∂P)
        (fun _ ↦ (measurable_id.pow_const 2).sub measurable_const))
      hζ_memLp hζ_zero (C₄ := 176000000 / (N : ℝ) ^ 8)
      (fun r ↦ by
        change ∫ ω, ζ r ω ^ 2 ∂P ≤ _
        have h4_int : Integrable (fun ω ↦ (ξ r ω ^ 2) ^ 2) P :=
          (integrable_pow_of_memLp (by norm_num) (hξ_memLp r 4)).congr
            (ae_of_all _ fun ω ↦ by ring)
        have heq := integral_sq_sub_const_eq h4_int
          (integrable_pow_of_memLp (by norm_num) (hξ_memLp r 2)) (∫ ω', ξ r ω' ^ 2 ∂P)
        simp only [← pow_mul] at heq; change ∫ ω, (ξ r ω ^ 2 - ∫ ω', ξ r ω' ^ 2 ∂P) ^ 2 ∂P ≤ _
        rw [heq]; nlinarith [(hξ_mom r).2.2.2.1, sq_nonneg (∫ ω', ξ r ω' ^ 2 ∂P)])
      (fun r ↦ by
        change ∫ ω, ζ r ω ^ 4 ∂P ≤ _
        have h8_int := integrable_pow_of_memLp (by norm_num) (hξ_memLp r 8)
        have hmono :
            ∫ ω, ζ r ω ^ 4 ∂P ≤ 8 * ((∫ ω, ξ r ω ^ 8 ∂P) + (∫ ω', ξ r ω' ^ 2 ∂P) ^ 4) := by
          refine (integral_mono (integrable_pow_of_memLp (by norm_num) (hζ_memLp r))
            ((h8_int.add (integrable_const ((∫ ω', ξ r ω' ^ 2 ∂P) ^ 4))).const_mul 8)
            fun ω ↦ ?_).trans_eq ?_
          · simp only [Pi.add_apply]
            have h1 := add_pow_four_le_eight (ξ r ω ^ 2) (-(∫ ω', ξ r ω' ^ 2 ∂P))
            simpa only [ζ, ← sub_eq_add_neg, show (-(∫ ω', ξ r ω' ^ 2 ∂P)) ^ 4 =
              (∫ ω', ξ r ω' ^ 2 ∂P) ^ 4 by ring, show (ξ r ω ^ 2) ^ 4 = ξ r ω ^ 8 by ring]
              using h1
          · rw [integral_const_mul]; simp only [Pi.add_apply]
            rw [integral_add h8_int (integrable_const _), integral_const]
            simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        have h4 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) (hξ_mom r).2.1 4
        refine hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add (hξ_mom r).2.2.2.2 h4)
          (by norm_num)).trans ?_)
        rw [div_pow, show ((N : ℝ) ^ 2) ^ 4 = (N : ℝ) ^ 8 by ring, ← add_div, ← mul_div_assoc]
        gcongr; norm_num) m
  have hT_ind := fourth_moment_martingale_sum_le hN hξ_ind hξ_memLp (fun r ↦ (hξ_mom r).1)
    (fun r ↦ (hξ_mom r).2.1) (fun r ↦ (hξ_mom r).2.2.1) (fun r ↦ (hξ_mom r).2.2.2.1) hc_bounds
  let Q_off : Ω → ℝ :=
    fun ω ↦ 2 * ∑ u ∈ Finset.range m, (∑ r ∈ Finset.range u, c u * ξ r ω) * ξ u ω
  let μ_D : ℝ := (N : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (((i : ℝ) + 1) / (N : ℝ)) ^ 2 +
    ∑ r ∈ Finset.range m, c r * ∫ ω', ξ r ω' ^ 2 ∂P
  let D_stat : Ω → ℝ := fun ω ↦ denomStat N m (renewalTime N · t) ω
  have hae_D : D_stat =ᵐ[P] fun ω ↦ μ_D + L ω + Q_diag ω + Q_off ω := by
    filter_upwards [ht.ae_forall_renewalTime_coe hN] with ω hω
    have hterm (i : ℕ) : (renewalTime N (i + 1) t ω : ℝ) ^ 2 =
        (((i : ℝ) + 1) / (N : ℝ)) ^ 2 +
          2 * (((i : ℝ) + 1) / (N : ℝ)) * (∑ r ∈ Finset.range (i + 1), ξ r ω) +
          (∑ r ∈ Finset.range (i + 1), ξ r ω) ^ 2 := by
      have h1 : (renewalTime N (i + 1) t ω : ℝ) =
          ((i : ℝ) + 1) / (N : ℝ) + ∑ r ∈ Finset.range (i + 1), ξ r ω := by
        rw [hω (i + 1)]; dsimp only [ξ]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; field_simp [hNpos.ne']; ring
      rw [h1]; ring
    dsimp only [D_stat, μ_D]; simp_rw [denomStat_def, hterm, Finset.sum_add_distrib]
    rw [mul_add, mul_add, sum_range_mul_sum_range_succ,
      show (N : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
          (∑ i ∈ Finset.Ico r m, 2 * (((i : ℝ) + 1) / (N : ℝ))) * ξ r ω = L ω by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [L, w]; ring,
      sum_range_sq_sum_range_succ, mul_add, Finset.mul_sum, mul_left_comm, Finset.mul_sum,
      show (∑ r ∈ Finset.range m, (N : ℝ)⁻¹ * (((Finset.Ico r m).card : ℝ) * ξ r ω ^ 2)) =
        (∑ r ∈ Finset.range m, c r * ∫ ω', ξ r ω' ^ 2 ∂P) + Q_diag ω by
          dsimp only [Q_diag]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [ζ, c]; ring,
      show 2 * ((N : ℝ)⁻¹ * ∑ s ∈ Finset.range m,
        ∑ r ∈ Finset.range s, ((Finset.Ico s m).card : ℝ) * (ξ r ω * ξ s ω)) = Q_off ω by
          dsimp only [Q_off, c]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring]
    ring
  have hQo_memLp : MemLp Q_off 4 P := (hT_ind m hm_le_N_nat).1.const_mul 2
  have hED_eq : ∫ ω', D_stat ω' ∂P = μ_D := by
    have hL1 := hL_bd.1.integrable (by norm_num)
    have hQd1 := hQ_diag_bd.1.integrable (by norm_num)
    have hQo1 := hQo_memLp.integrable (by norm_num)
    rw [integral_congr_ae hae_D,
      integral_add (f := fun ω ↦ μ_D + L ω + Q_diag ω) (g := Q_off)
        (((integrable_const μ_D).add hL1).add hQd1) hQo1,
      integral_add (f := fun ω ↦ μ_D + L ω) (g := Q_diag)
        ((integrable_const μ_D).add hL1) hQd1,
      integral_add (f := fun _ ↦ μ_D) (g := L) (integrable_const μ_D) hL1,
      integral_const, hL_bd.2.1, hQ_diag_bd.2.1,
      show ∫ ω', Q_off ω' ∂P = 0 by
        dsimp only [Q_off]; rw [integral_const_mul, (hT_ind m hm_le_N_nat).2.1, mul_zero]]
    simp [Measure.real, measure_univ]
  have hae_cent : (fun ω ↦ (D_stat ω - ∫ ω', D_stat ω' ∂P) ^ 4) =ᵐ[P]
      fun ω ↦ ((L ω + Q_diag ω) + Q_off ω) ^ 4 := by
    filter_upwards [hae_D] with ω hω; rw [hED_eq, hω]; ring
  have hint_rhs : Integrable (fun ω ↦ ((L ω + Q_diag ω) + Q_off ω) ^ 4) P :=
    integrable_pow_of_memLp (by norm_num) ((hL_bd.1.add hQ_diag_bd.1).add hQo_memLp)
  have hL4_int := integrable_pow_of_memLp (by norm_num) hL_bd.1
  have hQd4_int := integrable_pow_of_memLp (by norm_num) hQ_diag_bd.1
  have hQo4_int := integrable_pow_of_memLp (by norm_num) hQo_memLp
  have hm_N2 : (m : ℝ) ≤ (N : ℝ) ^ 2 := hm_le_N.trans (le_self_pow₀ hNge1 (by norm_num))
  have hm_N6 : (m : ℝ) ≤ (N : ℝ) ^ 6 := hm_le_N.trans (le_self_pow₀ hNge1 (by norm_num))
  have hm2_N6 : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 :=
    ((by gcongr : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2)).trans (pow_le_pow_right₀ hNge1 (by norm_num))
  have hL_four : ∫ ω, L ω ^ 4 ∂P ≤ 20224 / (N : ℝ) ^ 2 :=
    hL_bd.2.2.trans ((by gcongr :
      (m : ℝ) * (2 ^ 4 * (400 / (N : ℝ) ^ 4)) +
        6 * (m : ℝ) ^ 2 * (2 ^ 2 * (12 / (N : ℝ) ^ 2)) ^ 2 ≤
      (N : ℝ) ^ 2 * (2 ^ 4 * (400 / (N : ℝ) ^ 4)) +
        6 * (N : ℝ) ^ 2 * (2 ^ 2 * (12 / (N : ℝ) ^ 2)) ^ 2).trans_eq
      (by field_simp [hNpos.ne']; ring))
  have hQ_diag_four : ∫ ω, Q_diag ω ^ 4 ∂P ≤ 176960000 / (N : ℝ) ^ 2 :=
    hQ_diag_bd.2.2.trans ((by gcongr :
      (m : ℝ) * (1 ^ 4 * (176000000 / (N : ℝ) ^ 8)) +
        6 * (m : ℝ) ^ 2 * (1 ^ 2 * (400 / (N : ℝ) ^ 4)) ^ 2 ≤
      (N : ℝ) ^ 6 * (1 ^ 4 * (176000000 / (N : ℝ) ^ 8)) +
        6 * (N : ℝ) ^ 6 * (1 ^ 2 * (400 / (N : ℝ) ^ 4)) ^ 2).trans_eq
      (by field_simp [hNpos.ne']; ring))
  have hQ_off_four : ∫ ω, Q_off ω ^ 4 ∂P ≤ 1920000000 / (N : ℝ) ^ 2 := by
    have hTm := (hT_ind m hm_le_N_nat).2.2
    have hpow_le := one_add_two_div_pow_le_eight hN hm_le_N_nat
    rw [show (fun ω ↦ Q_off ω ^ 4) = fun ω ↦
        16 * (∑ u ∈ Finset.range m, (∑ r ∈ Finset.range u, c u * ξ r ω) * ξ u ω) ^ 4 by
          ext ω; dsimp only [Q_off]; ring, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hTm (by norm_num)).trans ((by gcongr :
      16 * ((m : ℝ) * (1 + 2 / (N : ℝ)) ^ m * (15000000 / (N : ℝ) ^ 4)) ≤
      16 * ((N : ℝ) ^ 2 * 8 * (15000000 / (N : ℝ) ^ 4))).trans_eq
      (by field_simp [hNpos.ne']; ring))
  refine ⟨hint_rhs.congr hae_cent.symm, ?_⟩
  rw [integral_congr_ae hae_cent]
  have hfun : ∫ ω, ((L ω + Q_diag ω) + Q_off ω) ^ 4 ∂P ≤
      ∫ ω, (64 * L ω ^ 4 + 64 * Q_diag ω ^ 4 + 8 * Q_off ω ^ 4) ∂P :=
    integral_mono hint_rhs
      (((hL4_int.const_mul 64).add (hQd4_int.const_mul 64)).add (hQo4_int.const_mul 8))
      fun ω ↦ by linarith [add_pow_four_le_eight (L ω + Q_diag ω) (Q_off ω),
        add_pow_four_le_eight (L ω) (Q_diag ω)]
  refine (hfun.trans_eq (integral_add3_const_mul 64 64 8 hL4_int hQd4_int hQo4_int)).trans ?_
  calc 64 * (∫ ω, L ω ^ 4 ∂P) + 64 * (∫ ω, Q_diag ω ^ 4 ∂P) + 8 * (∫ ω, Q_off ω ^ 4 ∂P)
      ≤ 64 * (20224 / (N : ℝ) ^ 2) + 64 * (176960000 / (N : ℝ) ^ 2) +
          8 * (1920000000 / (N : ℝ) ^ 2) := by gcongr
    _ = (64 * 20224 + 64 * 176960000 + 8 * 1920000000 : ℝ) / (N : ℝ) ^ 2 := by
        field_simp [hNpos.ne']
    _ ≤ 30000000000 / (N : ℝ) ^ 2 := by gcongr; norm_num

end Papers.arxiv_2012_08966

end
