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

public import Papers.arxiv_2012_03135.TrigonometricKernels
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Trigonometric Dual Cauchy Kernel Identity `(HD)` and Unequal-Rank Witnesses

This module proves the convergence and full trigonometric dual Cauchy kernel identity `(HD)` on
the open unit disk $\|u\| < 1$:
$$(u; q)_\infty\,\mathcal{H}^z(u)\,\Psi(z; w) =
(t^m q^n u; q)_\infty\,\widehat{\mathcal{D}}^w(u)\,\Psi(z; w),$$
by specializing Kajihara's Euler transformation (`kajihara_euler_transformation_degree`) on a
dense $q$-nonresonant generic $w'$-locus, extending continuously to all regular points
$(z, w) \in \mathrm{MultRegularShiftLocus}\,m\,q \times \mathrm{MultRegularShiftLocus}\,n\,t$,
and continuing analytically across $\|u\| < 1$. It also proves unequal-rank and $q$-resonant
non-vacuity witnesses for `(DD)`, `(HH)`, and `(HD)`.

## Main declarations

* `Papers.arxiv_2012_03135.summable_trigHigherOp_trigDualCauchyKernel`: absolute convergence of
  $\mathcal{H}^z(u)\,\Psi(z; w)$ for all $\|q\| < 1$, $\|u\| < 1$, and $w \in \mathbb{C}^n$.
* `Papers.arxiv_2012_03135.trigDualCauchyKernel_HD_eq`: dual Cauchy kernel identity `(HD)` on
  the full regular loci and full unit disk $\|u\| < 1$.
* `Papers.arxiv_2012_03135.trigKernel_unequal_rank_witness`: explicit unequal-rank witness at
  $m = 2$, $n = 1$, $q = 1/4$, $t = 1/3$, $u = 1/5$.
* `Papers.arxiv_2012_03135.trigDualCauchyKernel_HD_resonance_witness`: witnesses for `(HD)` at
  both a $q$-resonant colliding point ($w_1 / w_2 = q$, $z_1 = w_1$) and outside
  $\|t^m q^n u\| < 1$ ($\|t^m q^n u\| = 3/2$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`, Section 5,
lines 1144--1203):
* Lines 1144--1157: dual Cauchy kernel $\Psi(z; w)$ and `(HD)` identity.
* Lines 1191--1202: specialization $a_j = t$, $b_l = q^{-1}$ of Kajihara's Euler transformation.
-/

public section

namespace Papers.arxiv_2012_03135

open Filter Finset RuijsenaarsMacdonald
open scoped BigOperators Topology

/-! ### 1. Uniform bounds and convergence of $\mathcal{H}^z(u)\,\Psi(z; w)$ -/

private lemma exists_norm_qPochhammer_div_le {q : ℂ} (hq1 : ‖q‖ < 1) (c : ℂ) {d : ℂ}
    (hd : ∀ s : ℕ, 1 - d * q ^ s ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      ‖TauCeti.qPochhammer c q k / TauCeti.qPochhammer d q k‖ ≤ B := by
  have hd' : ∀ s : ℕ, d * q ^ s ≠ 1 := fun s h ↦ hd s (by rw [h, sub_self])
  obtain ⟨B, hB⟩ := (((TauCeti.tendsto_qPochhammer hq1 c).div
    (TauCeti.tendsto_qPochhammer hq1 d)
    (TauCeti.qPochhammerInf_ne_zero hq1 hd')).norm).bddAbove_range
  exact ⟨max B 0, le_max_right _ _, fun k ↦ (hB ⟨k, rfl⟩).trans (le_max_left _ _)⟩

private lemma exists_norm_finsetProd_le {ι α : Type*} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖f i a‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖∏ i ∈ s, f i a‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_le_one, fun _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨B₁, hB₁0, hB₁⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨B₂, hB₂0, hB₂⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨B₁ * B₂, mul_nonneg hB₁0 hB₂0, fun a ↦ ?_⟩
    rw [Finset.prod_insert hi, norm_mul]; exact mul_le_mul (hB₁ a) (hB₂ a) (norm_nonneg _) hB₁0

private lemma summable_pow_sum_fin (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun μ : Fin m → ℕ ↦ r ^ (∑ i : Fin m, μ i)) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun μ ↦ (μ 0, Fin.tail μ)
        left_inv := fun p ↦ by simp, right_inv := fun μ ↦ Fin.cons_self_tail μ }
    rw [← e.summable_iff]
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_of_nonneg ih
      (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)).congr fun p ↦ ?_
    change r ^ p.1 * r ^ (∑ i : Fin m, p.2 i) = r ^ (∑ i : Fin (m + 1), Fin.cons p.1 p.2 i)
    rw [Fin.sum_univ_succ, Fin.cons_zero, pow_add]; simp

private lemma hasSum_piAntidiag_of_summable {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {f : (Fin m → ℕ) → E} (hf : Summable f) :
    HasSum (fun l : ℕ ↦ ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, f μ)
      (∑' μ : Fin m → ℕ, f μ) := by
  let σ : ((l : ℕ) × {μ : Fin m → ℕ // μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l}) ≃
      (Fin m → ℕ) :=
    { toFun := fun s ↦ s.2.1
      invFun := fun μ ↦ ⟨∑ i, μ i, ⟨μ, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ mem_univ _⟩⟩⟩
      left_inv := fun ⟨l, ⟨μ, hμ⟩⟩ ↦ by
        have hl : ∑ i, μ i = l := (Finset.mem_piAntidiag.mp hμ).1; subst hl; rfl
      right_inv := fun _ ↦ rfl }
  refine (σ.hasSum_iff.mpr hf.hasSum).sigma fun l ↦ ?_
  change HasSum (fun c : {μ // μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l} ↦ f c.1) _
  simpa only [Finset.sum_coe_sort] using
    (hasSum_fintype fun c : {μ // μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l} ↦ f c.1)

private lemma exists_norm_trigHigherCoeff_le {n : ℕ} {q : ℂ} (hq1 : ‖q‖ < 1) (t : ℂ)
    (z : MultRegularShiftLocus n q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : Fin n → ℕ, ‖trigHigherCoeff q t μ z‖ ≤ M := by
  have hpow : ∀ (c : ℂ) (k : ℕ), ‖q ^ k * c‖ ≤ ‖c‖ := fun c k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1.le)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_finsetProd_le (Finset.univ : Finset (Fin n))
    (fun i (μ : Fin n → ℕ) ↦ ∏ j ∈ Finset.Ioi i,
      (q ^ (μ i) * z.1 i - q ^ (μ j) * z.1 j) / (z.1 i - z.1 j)) fun i _ ↦
    exists_norm_finsetProd_le (Finset.Ioi i) _ fun j _ ↦
      ⟨(‖z.1 i‖ + ‖z.1 j‖) / ‖z.1 i - z.1 j‖, by positivity, fun μ ↦ by
        rw [norm_div]; exact div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (hpow (z.1 i) (μ i)) (hpow (z.1 j) (μ j))))
          (norm_nonneg _)⟩
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_finsetProd_le (Finset.univ : Finset (Fin n))
    (fun i (μ : Fin n → ℕ) ↦ ∏ j : Fin n,
      TauCeti.qPochhammer (t * z.1 i / z.1 j) q (μ i) /
        TauCeti.qPochhammer (q * z.1 i / z.1 j) q (μ i)) fun i _ ↦
    exists_norm_finsetProd_le Finset.univ _ fun j _ ↦ by
      obtain ⟨C, hC0, hC⟩ := exists_norm_qPochhammer_div_le hq1 (t * z.1 i / z.1 j)
        (multRegularShiftLocus_q_div_ne_zero hq1 z i j)
      exact ⟨C, hC0, fun μ ↦ hC (μ i)⟩
  refine ⟨B₁ * B₂, mul_nonneg hB₁0 hB₂0, fun μ ↦ ?_⟩
  rw [trigHigherCoeff_apply, norm_mul]
  exact mul_le_mul (hB₁ μ) (hB₂ μ) (norm_nonneg _) hB₁0

private lemma exists_norm_trigHigher_dualKernel_le {m n : ℕ} {q : ℂ} (hq1 : ‖q‖ < 1) (t : ℂ)
    (z : MultRegularShiftLocus m q) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin n → ℂ), (∀ k, ‖w k‖ ≤ R) → ∀ μ : Fin m → ℕ,
      ‖trigHigherCoeff q t μ z * trigDualCauchyKernel (multQShiftPoint z μ).1 w‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_trigHigherCoeff_le hq1 t z
  let P : ℝ := ∏ i : Fin m, (‖z.1 i‖ + R) ^ n
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ pow_nonneg (by positivity) n
  refine ⟨M * P, mul_nonneg hM0 hP0, fun w hw μ ↦ ?_⟩
  have hker : ‖trigDualCauchyKernel (multQShiftPoint z μ).1 w‖ ≤ P := by
    have hprod_le : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
        (∀ a ∈ s, 0 ≤ f a) → (∀ a ∈ s, f a ≤ g a) → ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
      intro ι s f g hf0 hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
          (ih (fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
            (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)))
          (Finset.prod_nonneg fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
          ((hf0 a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))
    rw [trigDualCauchyKernel_apply, norm_prod]
    refine hprod_le (Finset.univ : Finset (Fin m)) _ _ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [norm_prod, ← show (∏ _k : Fin n, (‖z.1 i‖ + R)) = (‖z.1 i‖ + R) ^ n by simp]
    refine hprod_le (Finset.univ : Finset (Fin n)) _ _ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    rw [coe_multQShiftPoint_apply]
    have hqμ : ‖q ^ (μ i) * z.1 i‖ ≤ ‖z.1 i‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1.le)
    exact (norm_sub_le _ _).trans (add_le_add hqμ (hw k))
  rw [norm_mul]
  exact mul_le_mul (hM μ) hker (norm_nonneg _) hM0

private lemma summable_norm_degree_trigHigher_dualKernel {m n : ℕ} {q : ℂ} (hq1 : ‖q‖ < 1)
    (t : ℂ) (z : MultRegularShiftLocus m q) (R : ℝ) (hR : 0 ≤ R) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∃ A : ℕ → ℝ, (∀ l, 0 ≤ A l) ∧ Summable A ∧
      ∀ (w : Fin n → ℂ), (∀ k, ‖w k‖ ≤ R) → ∀ l : ℕ,
        r ^ l * ‖ShiftDiffOp.evalHom (trigHigherOp m q t l)
          (fun z' ↦ trigDualCauchyKernel z'.1 w) z‖ ≤ A l := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_trigHigher_dualKernel_le (n := n) hq1 t z R hR
  let A (l : ℕ) : ℝ := r ^ l * ∑ _μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, C
  refine ⟨A, fun l ↦ by positivity, ?_, fun w hw l ↦ ?_⟩
  · have hsum :=
      (hasSum_piAntidiag_of_summable ((summable_pow_sum_fin m hr0 hr1).mul_right C)).summable
    refine hsum.congr fun l ↦ ?_
    dsimp only [A]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_piAntidiag.mp hμ).1]
  · rw [evalHom_trigHigherOp_apply]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ hC w hw μ)) (pow_nonneg hr0 l)

/-- Unconditional convergence of the higher-order operator generating series on the dual Cauchy
kernel $\mathcal{H}^z(u)\,\Psi(z; w)$ for $\|q\| < 1$, $\|u\| < 1$, and arbitrary
$w \in \mathbb{C}^n$. -/
theorem summable_trigHigherOp_trigDualCauchyKernel {m n : ℕ} {q t u : ℂ} (hq1 : ‖q‖ < 1)
    (hu1 : ‖u‖ < 1) (z : MultRegularShiftLocus m q) (w : Fin n → ℂ) :
    Summable fun l : ℕ ↦
      u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
        (fun z' ↦ trigDualCauchyKernel z'.1 w) z := by
  let R : ℝ := ∑ k : Fin n, ‖w k‖
  obtain ⟨A, _, hA_sum, hA_bound⟩ :=
    summable_norm_degree_trigHigher_dualKernel hq1 t z R (by positivity) (norm_nonneg u) hu1
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    hA_sum
  rw [norm_mul, norm_pow]
  exact hA_bound w (fun k ↦ Finset.single_le_sum (f := fun j ↦ ‖w j‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) l

private lemma continuousAt_tsum_trigHigherOp_trigDualCauchyKernel {m n : ℕ} {q t u : ℂ}
    (hq1 : ‖q‖ < 1) (hu1 : ‖u‖ < 1) (z : MultRegularShiftLocus m q) (w₀ : Fin n → ℂ) :
    ContinuousAt (fun w' : Fin n → ℂ ↦
      ∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
        (fun z' ↦ trigDualCauchyKernel z'.1 w') z) w₀ := by
  let R : ℝ := 1 + ∑ k : Fin n, ‖w₀ k‖
  obtain ⟨A, _, hA_sum, hA_bound⟩ :=
    summable_norm_degree_trigHigher_dualKernel hq1 t z R (by positivity) (norm_nonneg u) hu1
  let f (l : ℕ) (w' : Fin n → ℂ) : ℂ :=
    u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l) (fun z' ↦ trigDualCauchyKernel z'.1 w') z
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (w' : Fin n → ℂ) ↦ ∑ l ∈ s, f l w')
      (fun w' : Fin n → ℂ ↦ ∑' l : ℕ, f l w') atTop (Metric.ball w₀ 1) := by
    refine tendstoUniformlyOn_tsum hA_sum fun l w' hw' ↦ ?_
    have hw'_ball : ‖w' - w₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw'
    have hwk : ∀ k : Fin n, ‖w' k‖ ≤ R := fun k ↦ by
      have hsub : ‖w' k‖ ≤ ‖w' k - w₀ k‖ + ‖w₀ k‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w' k - w₀ k) (w₀ k)
      have hcoord : ‖w' k - w₀ k‖ ≤ ‖w' - w₀‖ := norm_le_pi_norm (w' - w₀) k
      have hsum : ‖w₀ k‖ ≤ ∑ j : Fin n, ‖w₀ j‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖w₀ j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
      dsimp only [R]; linarith
    simpa only [f, norm_mul, norm_pow] using hA_bound w' hwk l
  have hpart : ∀ s : Finset ℕ, ContinuousOn (fun w' : Fin n → ℂ ↦ ∑ l ∈ s, f l w')
      (Metric.ball w₀ 1) := fun s ↦ by
    refine Continuous.continuousOn <| continuous_finsetSum s fun l _ ↦ ?_
    simp only [f, evalHom_trigHigherOp_apply]
    refine continuous_const.mul (continuous_finsetSum _ fun μ _ ↦ continuous_const.mul ?_)
    rw [funext (trigDualCauchyKernel_apply (multQShiftPoint z μ).1)]
    exact continuous_finsetProd Finset.univ fun _ _ ↦
      continuous_finsetProd Finset.univ fun k _ ↦ continuous_const.sub (continuous_apply k)
  exact (hunif.continuousOn (Eventually.of_forall hpart).frequently).continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-! ### 2. Generic `(HD)` identity and density / analytic continuation extension -/

private lemma trigHigherOp_trigDualCauchyKernel_term_eq {m n : ℕ} {q t : ℂ}
    (z : MultRegularShiftLocus m q) (w : Fin n → ℂ) (hw0 : ∀ k, w k ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * (w k)⁻¹ * q ^ s ≠ 1) (μ : Fin m → ℕ) :
    trigHigherCoeff q t μ z * trigDualCauchyKernel (multQShiftPoint z μ).1 w =
      kajiharaTrigTerm q z.1 (fun _ ↦ t) (fun k ↦ (w k)⁻¹) (fun _ ↦ q⁻¹) μ *
        trigDualCauchyKernel z.1 w := by
  rw [trigDualCauchyKernel_multQShiftPoint_left z w μ hw0 (fun i k s _ ↦ hzw_q i k s),
    trigHigherCoeff_apply, kajiharaTrigTerm_def]
  have hprod : (∏ i : Fin m, ∏ k : Fin n,
        TauCeti.qPochhammer (z.1 i * (w k)⁻¹ / q⁻¹) q (μ i) /
          TauCeti.qPochhammer (z.1 i * (w k)⁻¹) q (μ i)) =
      ∏ i : Fin m, ∏ k : Fin n,
        TauCeti.qPochhammer (q * z.1 i * (w k)⁻¹) q (μ i) /
          TauCeti.qPochhammer (z.1 i * (w k)⁻¹) q (μ i) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ by
      rw [div_inv_eq_mul]; ring_nf
  rw [hprod]; ring

private lemma trigDualCauchyKernel_shift_right_indicator {m n : ℕ} (t : ℂ) (z : Fin m → ℂ)
    (w : Fin n → ℂ) (K : Finset (Fin n)) (hzw : ∀ i k, z i ≠ w k) :
    trigDualCauchyKernel z (fun k ↦ t ^ (indicatorVec K k) * w k) =
      (∏ k ∈ K, ∏ i : Fin m, (z i - t * w k) / (z i - w k)) * trigDualCauchyKernel z w := by
  classical
  simp only [trigDualCauchyKernel_def]
  let g : Fin n → ℂ := fun k ↦ ∏ i : Fin m, (z i - t * w k) / (z i - w k)
  have hite : (∏ k ∈ K, g k) = ∏ k : Fin n, if k ∈ K then g k else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i k ↦ z i - w k), hite,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ K
  · simp only [hk, ↓reduceIte, indicatorVec_apply_of_mem, pow_one, g, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (div_mul_cancel₀ _ (sub_ne_zero.mpr (hzw i k))).symm
  · simp only [hk, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [indicatorVec_apply_of_notMem hk, pow_zero, one_mul]

private lemma trigDualCauchyKernel_HD_eq_generic {m n : ℕ} {q t u : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (ht0 : t ≠ 0) (hu1 : ‖u‖ < 1) (hum : ‖t ^ m * q ^ n * u‖ < 1)
    (z : MultRegularShiftLocus m q) {w' : Fin n → ℂ} (hw0 : ∀ k, w' k ≠ 0)
    (hw_inj : ∀ k l, k ≠ l → w' k ≠ w' l)
    (hzw_q : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * (w' k)⁻¹ * q ^ s ≠ 1)
    (hw_q : ∀ k l : Fin n, ∀ s : ℕ, 1 - q * (w' k)⁻¹ / (w' l)⁻¹ * q ^ s ≠ 0) :
    TauCeti.qPochhammerInf u q *
        (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
          (fun z' ↦ trigDualCauchyKernel z'.1 w') z) =
      TauCeti.qPochhammerInf (t ^ m * q ^ n * u) q *
        ∑ r ∈ Finset.range (n + 1), (-u) ^ r *
          ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (q ^ K.card.choose 2 *
              ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (q * w' k - w' l) / (w' k - w' l)) *
              trigDualCauchyKernel z.1 (fun k ↦ t ^ (indicatorVec K k) * w' k) := by
  let zK : Fin m → ℂ := z.1
  let wK : Fin n → ℂ := fun k ↦ (w' k)⁻¹
  let aK : Fin m → ℂ := fun _ ↦ t
  let bK : Fin n → ℂ := fun _ ↦ q⁻¹
  let uK : ℂ := t ^ m * u
  have hz0 : ∀ i, zK i ≠ 0 := fun i ↦ MultRegularShiftLocus.coord_ne_zero z i
  have hwK0 : ∀ k, wK k ≠ 0 := fun k ↦ inv_ne_zero (hw0 k)
  have hz_inj : ∀ i j, i ≠ j → zK i ≠ zK j := fun i j hij ↦
    sub_ne_zero.mp (MultRegularShiftLocus.sub_ne_zero z hij)
  have hwK_inj : ∀ k l, k ≠ l → wK k ≠ wK l := fun k l hkl h ↦
    hw_inj k l hkl (inv_injective h)
  have hz_q := multRegularShiftLocus_q_div_ne_zero hq1 z
  have hzw_q' : ∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, 1 - zK i * wK k * q ^ s ≠ 0 :=
    fun i k s h0 ↦ hzw_q i k s (sub_eq_zero.mp h0).symm
  have huα : uK / ∏ j : Fin m, aK j = u := by
    dsimp only [uK, aK]
    rw [Finset.prod_const, Finset.card_fin, mul_div_cancel_left₀ _ (pow_ne_zero m ht0)]
  have huβ : uK / ∏ l : Fin n, bK l = t ^ m * q ^ n * u := by
    dsimp only [uK, bK]
    rw [Finset.prod_const, Finset.card_fin, inv_pow, div_inv_eq_mul]; ring
  have huα_lt : ‖uK / ∏ j : Fin m, aK j‖ < 1 := by rwa [huα]
  have huβ_lt : ‖uK / ∏ l : Fin n, bK l‖ < 1 := by rwa [huβ]
  have hkaj := kajihara_euler_transformation_degree hq0 hq1 hz0 (fun _ ↦ ht0) hwK0
    (fun _ ↦ inv_ne_zero hq0) hz_inj hz_q hwK_inj hw_q hzw_q' huα_lt huβ_lt
  rw [huα, huβ] at hkaj
  have hL_eq : (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
        (fun z' ↦ trigDualCauchyKernel z'.1 w') z) =
      (∑' l : ℕ, u ^ l * ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l,
        kajiharaTrigTerm q zK aK wK bK μ) * trigDualCauchyKernel z.1 w' := by
    rw [← tsum_mul_right]; refine tsum_congr fun l ↦ ?_
    rw [evalHom_trigHigherOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [trigHigherOp_trigDualCauchyKernel_term_eq z w' hw0 hzw_q μ]; ring
  have hR_sum : (∑' l : ℕ, (t ^ m * q ^ n * u) ^ l *
        ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag l, kajiharaTrigTerm q wK bK zK aK ν) =
      ∑ r ∈ Finset.range (n + 1), (t ^ m * q ^ n * u) ^ r *
        ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r, kajiharaTrigTerm q wK bK zK aK ν :=
    tsum_eq_sum fun l hl ↦ by
      rw [Finset.mem_range, not_lt] at hl
      rw [kajihara_inv_vanish_two_le hq0 hwK0 zK aK l hl, mul_zero]
  have hR_term : ∀ r ∈ Finset.range (n + 1),
      ((t ^ m * q ^ n * u) ^ r *
        ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag r, kajiharaTrigTerm q wK bK zK aK ν) *
        trigDualCauchyKernel z.1 w' =
      (-u) ^ r * ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (q ^ K.card.choose 2 *
          ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (q * w' k - w' l) / (w' k - w' l)) *
          trigDualCauchyKernel z.1 (fun k ↦ t ^ (indicatorVec K k) * w' k) := fun r _ ↦ by
    have hvan : ∀ ν : Fin n → ℕ, (∃ k : Fin n, 2 ≤ ν k) →
        kajiharaTrigTerm q wK bK zK aK ν = 0 := by
      rintro ν ⟨k₀, hk₀⟩
      rw [kajiharaTrigTerm_def, mul_eq_zero, mul_eq_zero]; left; right
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
      dsimp only [bK]
      rw [mul_div_cancel_right₀ _ (hwK0 k₀), qPochhammer_inv_eq_zero_of_two_le hq0 hk₀, zero_div]
    rw [sum_piAntidiag_eq_sum_powersetCard_of_vanish _ hvan, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hcard : K.card = r := (Finset.mem_powersetCard.mp hK).2
    have hzw_ne : ∀ i k, z.1 i ≠ w' k := fun i k h0 ↦ hzw_q i k 0 (by
      rw [pow_zero, mul_one, h0, mul_inv_cancel₀ (hw0 k)])
    have hshift := trigDualCauchyKernel_shift_right_indicator t z.1 w' K hzw_ne
    have h1 := kajihara_inv_subset_factor hq0 hw0 hw_inj (fun k l ↦ by simpa using hw_q k l 0) hK
    have h2 : (∏ k : Fin n, ∏ i : Fin m,
          TauCeti.qPochhammer (wK k * zK i / t) q (indicatorVec K k) /
            TauCeti.qPochhammer (wK k * zK i) q (indicatorVec K k)) =
        (t ^ (m * r))⁻¹ * ∏ k ∈ K, ∏ i : Fin m, (z.1 i - t * w' k) / (z.1 i - w' k) := by
      have hstep : ∀ k : Fin n, (∏ i : Fin m,
            TauCeti.qPochhammer (wK k * zK i / t) q (indicatorVec K k) /
              TauCeti.qPochhammer (wK k * zK i) q (indicatorVec K k)) =
          if k ∈ K then (t⁻¹) ^ m * ∏ i : Fin m, (z.1 i - t * w' k) / (z.1 i - w' k)
          else 1 := fun k ↦ by
        by_cases hk : k ∈ K
        · simp only [hk, ↓reduceIte, indicatorVec_apply_of_mem, TauCeti.qPochhammer_one]
          have hfac : ∀ i : Fin m,
              (1 - wK k * zK i / t) / (1 - wK k * zK i) =
                t⁻¹ * ((z.1 i - t * w' k) / (z.1 i - w' k)) := fun i ↦ by
            have hzi := hz0 i; have hwk := hw0 k
            have hne1 : z.1 i - w' k ≠ 0 := sub_ne_zero.mpr (hzw_ne i k)
            have hne2 : 1 - (w' k)⁻¹ * z.1 i ≠ 0 := fun h0 ↦ hne1 (by
              field_simp [hwk] at h0; exact sub_eq_zero.mpr (by linear_combination -h0))
            dsimp only [wK, zK]
            rw [mul_div_assoc']; refine (div_eq_div_iff hne2 hne1).mpr ?_
            field_simp [ht0, hzi, hwk]; ring
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        · simp only [hk, ↓reduceIte, indicatorVec_apply_of_notMem hk, TauCeti.qPochhammer_zero,
            div_one, Finset.prod_const_one]
      simp_rw [hstep, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
        Finset.prod_const, hcard, ← pow_mul, mul_comm m r, inv_pow]
    rw [kajiharaTrigTerm_def]; dsimp only [wK, bK, zK, aK] at h2 ⊢
    rw [h1, h2, hcard, hshift]
    have ht_pow : (t ^ m) ^ r * (t ^ (m * r))⁻¹ = 1 := by
      rw [← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ ht0)]
    have hq_pow : (q ^ n) ^ r * (q ^ (n * r))⁻¹ = 1 := by
      rw [← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
    have hneg : (-1 : ℂ) ^ r * u ^ r = (-u) ^ r := by rw [← mul_pow, neg_one_mul]
    rw [mul_pow, mul_pow]
    calc (t ^ m) ^ r * (q ^ n) ^ r * u ^ r *
          (((-1) ^ r * q ^ r.choose 2 * (q ^ (n * r))⁻¹ *
              ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (q * w' k - w' l) / (w' k - w' l)) *
            ((t ^ (m * r))⁻¹ * ∏ k ∈ K, ∏ i : Fin m, (z.1 i - t * w' k) / (z.1 i - w' k))) *
          trigDualCauchyKernel z.1 w'
        = ((-1 : ℂ) ^ r * u ^ r) * ((t ^ m) ^ r * (t ^ (m * r))⁻¹) *
            ((q ^ n) ^ r * (q ^ (n * r))⁻¹) *
            (q ^ r.choose 2 * ∏ k ∈ K, ∏ l ∈ Finset.univ \ K,
              (q * w' k - w' l) / (w' k - w' l)) *
            ((∏ k ∈ K, ∏ i : Fin m, (z.1 i - t * w' k) / (z.1 i - w' k)) *
              trigDualCauchyKernel z.1 w') := by ring
      _ = _ := by rw [ht_pow, hq_pow, hneg, mul_one, mul_one]; ring
  rw [hL_eq, ← mul_assoc, congrArg (· * trigDualCauchyKernel z.1 w') hkaj, hR_sum, mul_assoc,
    Finset.sum_mul]
  exact congrArg (TauCeti.qPochhammerInf (t ^ m * q ^ n * u) q * ·) (Finset.sum_congr rfl hR_term)

private lemma isOpen_dense_coord_ne {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (hf_cont : Continuous f)
    (hf_indep : ∀ (p : Fin n → ℂ) (c : ℂ),
      f (p + c • Function.update (0 : Fin n → ℂ) i 1) = f p) :
    IsOpen {z : Fin n → ℂ | z i ≠ f z} ∧ Dense {z : Fin n → ℂ | z i ≠ f z} := by
  let L : (Fin n → ℂ) → ℂ := fun z ↦ z i - f z
  rw [show {z : Fin n → ℂ | z i ≠ f z} = {z : Fin n → ℂ | L z ≠ 0} by ext z; simp [L, sub_ne_zero]]
  refine ⟨isOpen_compl_singleton.preimage ((continuous_apply i).sub hf_cont), fun p ↦ ?_⟩
  by_cases hp : L p ≠ 0
  · exact subset_closure hp
  · push Not at hp
    let v : Fin n → ℂ := Function.update 0 i 1
    have hev : ∀ᶠ c : ℂ in nhdsWithin 0 {0}ᶜ, p + c • v ∈ {z : Fin n → ℂ | L z ≠ 0} :=
      eventually_nhdsWithin_of_forall fun c hc ↦ by
        change (p + c • v) i - f (p + c • v) ≠ 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Function.update_self, mul_one,
          hf_indep p c]
        rw [show p i + c - f p = L p + c by dsimp [L]; ring, hp, zero_add]; exact hc
    have htend : Filter.Tendsto (fun c : ℂ ↦ p + c • v) (nhdsWithin 0 {0}ᶜ) (nhds p) := by
      conv_rhs => rw [← show p + (0 : ℂ) • v = p by simp]
      exact ((continuous_const.add
        (continuous_id.smul continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend hev

private lemma dense_trigDualCauchy_generic_w {m n : ℕ} {q : ℂ} (hq1 : ‖q‖ < 1)
    (z : MultRegularShiftLocus m q) :
    Dense {w' : Fin n → ℂ |
      (∀ k, w' k ≠ 0) ∧
      (∀ k l, k ≠ l → w' k ≠ w' l) ∧
      (∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * (w' k)⁻¹ * q ^ s ≠ 1) ∧
      (∀ k l : Fin n, ∀ s : ℕ, 1 - q * (w' k)⁻¹ / (w' l)⁻¹ * q ^ s ≠ 0)} := by
  let ι := Fin n ⊕ (Fin n × Fin n) ⊕ (Fin m × Fin n × ℕ) ⊕ (Fin n × Fin n × ℕ)
  let V : ι → Set (Fin n → ℂ)
    | .inl k => {w' | w' k ≠ 0}
    | .inr (.inl p) => if p.1 ≠ p.2 then {w' | w' p.1 ≠ w' p.2} else Set.univ
    | .inr (.inr (.inl p)) => {w' | w' p.2.1 ≠ z.1 p.1 * q ^ p.2.2}
    | .inr (.inr (.inr p)) =>
        if p.1 ≠ p.2.1 then {w' | w' p.1 ≠ q ^ (p.2.2 + 1) * w' p.2.1} else Set.univ
  have hopen_dense : ∀ x : ι, IsOpen (V x) ∧ Dense (V x) := by
    rintro (k | p | p | p)
    · exact isOpen_dense_coord_ne k (fun _ ↦ 0) continuous_const (fun _ _ ↦ rfl)
    · dsimp only [V]; split_ifs with h
      · exact isOpen_dense_coord_ne p.1 (fun w' ↦ w' p.2) (continuous_apply p.2)
          (fun _ _ ↦ by simp [Function.update_of_ne h.symm])
      · exact ⟨isOpen_univ, dense_univ⟩
    · exact isOpen_dense_coord_ne p.2.1 (fun _ ↦ z.1 p.1 * q ^ p.2.2) continuous_const
        (fun _ _ ↦ rfl)
    · dsimp only [V]; split_ifs with h
      · exact isOpen_dense_coord_ne p.1 (fun w' ↦ q ^ (p.2.2 + 1) * w' p.2.1)
          (continuous_const.mul (continuous_apply p.2.1))
          (fun _ _ ↦ by simp [Function.update_of_ne h.symm])
      · exact ⟨isOpen_univ, dense_univ⟩
  refine (dense_iInter_of_isOpen (fun x ↦ (hopen_dense x).1)
    (fun x ↦ (hopen_dense x).2)).mono ?_
  intro w' hw'
  rw [Set.mem_iInter] at hw'
  have hw0 : ∀ k : Fin n, w' k ≠ 0 := fun k ↦ hw' (.inl k)
  refine ⟨hw0, fun k l hkl ↦ ?_, fun i k s h1 ↦ ?_, fun k l s h0 ↦ ?_⟩
  · have hk := hw' (.inr (.inl (k, l)))
    change w' ∈ (if k ≠ l then {w' | w' k ≠ w' l} else Set.univ) at hk
    simpa [hkl] using hk
  · have hik := hw' (.inr (.inr (.inl (i, k, s))))
    apply hik
    have hwk := hw0 k
    field_simp [hwk] at h1; exact h1.symm
  · rcases eq_or_ne k l with rfl | hkl
    · rw [mul_div_assoc, div_self (inv_ne_zero (hw0 k)), mul_one, ← pow_succ'] at h0
      have hp := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero s)
      rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one] at hp; exact lt_irrefl _ hp
    · have hkl' := hw' (.inr (.inr (.inr (k, l, s))))
      change w' ∈ (if k ≠ l then {w' | w' k ≠ q ^ (s + 1) * w' l} else Set.univ) at hkl'
      rw [ite_eq_left hkl] at hkl'
      apply hkl'
      have hwk := hw0 k; have hwl := hw0 l
      rw [sub_eq_zero] at h0; field_simp [hwk, hwl] at h0
      rw [pow_succ']; linear_combination h0

private lemma trigDualCauchyKernel_HD_eq_of_small_u {m n : ℕ} {q t u : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (ht0 : t ≠ 0) (hu1 : ‖u‖ < 1) (hum : ‖t ^ m * q ^ n * u‖ < 1)
    (z : MultRegularShiftLocus m q) (w : MultRegularShiftLocus n t) :
    TauCeti.qPochhammerInf u q *
        (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
          (fun z' ↦ trigDualCauchyKernel z'.1 w.1) z) =
      TauCeti.qPochhammerInf (t ^ m * q ^ n * u) q *
        ∑ r ∈ Finset.range (n + 1), (-u) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp n t q r)
          (fun w' ↦ trigDualCauchyKernel z.1 w'.1) w := by
  let U : Set (Fin n → ℂ) := {w' | (∀ k, w' k ≠ 0) ∧ (∀ k l, k ≠ l → w' k ≠ w' l) ∧
    (∀ i : Fin m, ∀ k : Fin n, ∀ s : ℕ, z.1 i * (w' k)⁻¹ * q ^ s ≠ 1) ∧
    (∀ k l : Fin n, ∀ s : ℕ, 1 - q * (w' k)⁻¹ / (w' l)⁻¹ * q ^ s ≠ 0)}
  let lhsFn (w' : Fin n → ℂ) : ℂ := TauCeti.qPochhammerInf u q *
    ∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
      (fun z' ↦ trigDualCauchyKernel z'.1 w') z
  let rhsFn (w' : Fin n → ℂ) : ℂ := TauCeti.qPochhammerInf (t ^ m * q ^ n * u) q *
    ∑ r ∈ Finset.range (n + 1), (-u) ^ r *
      ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (q ^ K.card.choose 2 *
          ∏ k ∈ K, ∏ l ∈ Finset.univ \ K, (q * w' k - w' l) / (w' k - w' l)) *
          trigDualCauchyKernel z.1 (fun k ↦ t ^ (indicatorVec K k) * w' k)
  have hrhs_eq : rhsFn w.1 = TauCeti.qPochhammerInf (t ^ m * q ^ n * u) q *
      ∑ r ∈ Finset.range (n + 1), (-u) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp n t q r)
        (fun w' ↦ trigDualCauchyKernel z.1 w'.1) w := by
    simp only [rhsFn, evalHom_trigRuijsenaarsOp_apply, trigRuijsenaarsCoeff_apply,
      trigDualCauchyKernel_apply, coe_multQShiftPoint_apply]
  rw [← hrhs_eq]
  change lhsFn w.1 = rhsFn w.1
  have hcont_L : ContinuousAt lhsFn w.1 :=
    continuousAt_const.mul (continuousAt_tsum_trigHigherOp_trigDualCauchyKernel hq1 hu1 z w.1)
  have hcont_R : ContinuousAt rhsFn w.1 := by
    refine continuousAt_const.mul (tendsto_finsetSum _ fun r _ ↦
      continuousAt_const.mul (tendsto_finsetSum _ fun K _ ↦ ContinuousAt.mul ?_ ?_))
    · refine continuousAt_const.mul (tendsto_finsetProd K fun k hk ↦
        tendsto_finsetProd (Finset.univ \ K) fun l hl ↦ ContinuousAt.div
          (((continuous_const.mul (continuous_apply k)).sub (continuous_apply l)).continuousAt)
          (((continuous_apply k).sub (continuous_apply l)).continuousAt)
          (MultRegularShiftLocus.sub_ne_zero w fun heq ↦ (Finset.mem_sdiff.mp hl).2 (heq ▸ hk)))
    · simp_rw [trigDualCauchyKernel_apply]
      exact tendsto_finsetProd Finset.univ fun _ _ ↦ tendsto_finsetProd Finset.univ fun k _ ↦
        (continuous_const.sub (continuous_const.mul (continuous_apply k))).continuousAt
  have hEqOn : ∀ w' ∈ U, lhsFn w' = rhsFn w' := fun w' ⟨hw0, hw_inj, hzw_q, hw_q⟩ ↦
    trigDualCauchyKernel_HD_eq_generic hq0 hq1 ht0 hu1 hum z hw0 hw_inj hzw_q hw_q
  have hnebot : (nhdsWithin w.1 U).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_trigDualCauchy_generic_w hq1 z w.1)
  exact tendsto_nhds_unique (hcont_L.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_R.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.Eventually.mono (eventually_nhdsWithin_of_forall hEqOn) fun _ h ↦ h.symm))

/-- **Trigonometric dual Cauchy kernel identity `(HD)`**: for all $q \ne 0$ with $\|q\| < 1$,
$t \ne 0$, $\|u\| < 1$, $z \in \mathrm{MultRegularShiftLocus}\,m\,q$, and
$w \in \mathrm{MultRegularShiftLocus}\,n\,t$,
$$(u; q)_\infty\,\mathcal{H}^z(u)\,\Psi(z; w) =
(t^m q^n u; q)_\infty\,\widehat{\mathcal{D}}^w(u)\,\Psi(z; w).$$ -/
theorem trigDualCauchyKernel_HD_eq {m n : ℕ} {q t u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ht0 : t ≠ 0) (hu1 : ‖u‖ < 1)
    (z : MultRegularShiftLocus m q) (w : MultRegularShiftLocus n t) :
    TauCeti.qPochhammerInf u q *
        (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp m q t l)
          (fun z' ↦ trigDualCauchyKernel z'.1 w.1) z) =
      TauCeti.qPochhammerInf (t ^ m * q ^ n * u) q *
        ∑ r ∈ Finset.range (n + 1), (-u) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp n t q r)
          (fun w' ↦ trigDualCauchyKernel z.1 w'.1) w := by
  let C (l : ℕ) : ℂ := ShiftDiffOp.evalHom (trigHigherOp m q t l)
    (fun z' ↦ trigDualCauchyKernel z'.1 w.1) z
  let S_R (r : ℕ) : ℂ := ShiftDiffOp.evalHom (trigRuijsenaarsOp n t q r)
    (fun w' ↦ trigDualCauchyKernel z.1 w'.1) w
  let F_L (u' : ℂ) : ℂ := TauCeti.qPochhammerInf u' q * ∑' l : ℕ, u' ^ l * C l
  let F_R (u' : ℂ) : ℂ := TauCeti.qPochhammerInf (t ^ m * q ^ n * u') q *
    ∑ r ∈ Finset.range (n + 1), (-u') ^ r * S_R r
  change F_L u = F_R u
  have hdiff_series : DifferentiableOn ℂ (fun u' : ℂ ↦ ∑' l : ℕ, u' ^ l * C l)
      (Metric.ball (0 : ℂ) 1) := by
    intro u₀ hu₀
    have hu₀_lt : ‖u₀‖ < 1 := by simpa using Metric.mem_ball.mp hu₀
    let ρ : ℝ := (‖u₀‖ + 1) / 2
    have hρ_gt : ‖u₀‖ < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := (norm_nonneg u₀).trans_lt hρ_gt
    let Rw : ℝ := ∑ k : Fin n, ‖w.1 k‖
    obtain ⟨A, _, hA_sum, hA_bound⟩ := summable_norm_degree_trigHigher_dualKernel hq1 t z Rw
      (by positivity) hρ_pos.le hρ_lt
    have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (u' : ℂ) ↦ ∑ l ∈ s, u' ^ l * C l)
        (fun u' : ℂ ↦ ∑' l : ℕ, u' ^ l * C l) atTop (Metric.ball 0 ρ) :=
      tendstoUniformlyOn_tsum hA_sum fun l u' hu' ↦ by
        have hu'_le : ‖u'‖ ≤ ρ := (by simpa using Metric.mem_ball.mp hu' : ‖u'‖ < ρ).le
        have h1 : ‖u' ^ l * C l‖ ≤ ρ ^ l * ‖C l‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu'_le l)
            (norm_nonneg _)
        exact h1.trans (hA_bound w.1 (fun k ↦ Finset.single_le_sum (f := fun j ↦ ‖w.1 j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) l)
    have hdiff_ρ := hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun s _ _ ↦ (DifferentiableAt.fun_sum fun l _ ↦
        (differentiableAt_id.pow l).mul (differentiableAt_const (C l))).differentiableWithinAt)
      Metric.isOpen_ball
    exact (hdiff_ρ.differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hρ_gt))).differentiableWithinAt
  have hdiff_L : DifferentiableOn ℂ F_L (Metric.ball (0 : ℂ) 1) :=
    ((TauCeti.differentiable_qPochhammerInf_left hq1).differentiableOn).mul hdiff_series
  have hdiff_R : DifferentiableOn ℂ F_R (Metric.ball (0 : ℂ) 1) :=
    (((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.const_mul (t ^ m * q ^ n))).mul
        (Differentiable.fun_sum fun r _ ↦
          (differentiable_id.neg.pow r).mul_const (S_R r))).differentiableOn
  have han : AnalyticOnNhd ℂ (fun u' ↦ F_L u' - F_R u') (Metric.ball (0 : ℂ) 1) :=
    (hdiff_L.sub hdiff_R).analyticOnNhd Metric.isOpen_ball
  let R₀ : ℝ := min 1 ((‖t ^ m * q ^ n‖ + 1)⁻¹)
  have hR₀_pos : 0 < R₀ := lt_min zero_lt_one (by positivity)
  have hev0 : (fun u' ↦ F_L u' - F_R u') =ᶠ[nhds 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₀_pos] with u' hu'
    have hu'_lt : ‖u'‖ < R₀ := by simpa using Metric.mem_ball.mp hu'
    have hu'_1 : ‖u'‖ < 1 := hu'_lt.trans_le (min_le_left _ _)
    have hum' : ‖t ^ m * q ^ n * u'‖ < 1 := by
      have hu'_inv : ‖u'‖ < (‖t ^ m * q ^ n‖ + 1)⁻¹ := hu'_lt.trans_le (min_le_right _ _)
      rw [norm_mul]
      calc ‖t ^ m * q ^ n‖ * ‖u'‖
          ≤ (‖t ^ m * q ^ n‖ + 1) * ‖u'‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖t ^ m * q ^ n‖ + 1) * (‖t ^ m * q ^ n‖ + 1)⁻¹ :=
            mul_lt_mul_of_pos_left hu'_inv (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    exact sub_eq_zero.mpr (trigDualCauchyKernel_HD_eq_of_small_u hq0 hq1 ht0 hu'_1 hum' z w)
  have hu_mem : u ∈ Metric.ball (0 : ℂ) 1 := by simpa using hu1
  exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev0 hu_mem)

/-! ### 3. Unequal-rank and resonant non-vacuity witnesses -/

/-- Concrete unequal-rank non-vacuity witness at $m = 2$, $n = 1$, $q = 1/4$, $t = 1/3$,
$u = 1/5$, simultaneously instantiating `(DD)`, `(HH)`, and `(HD)` with nonvanishing kernels and
convergent generating series. -/
theorem trigKernel_unequal_rank_witness :
    ∃ (z : MultRegularShiftLocus 2 (1 / 4 : ℂ)) (w : MultRegularShiftLocus 1 (1 / 4 : ℂ))
      (w' : MultRegularShiftLocus 1 (1 / 3 : ℂ)),
      w.1 = w'.1 ∧
      trigCauchyKernel (1 / 4) (1 / 3) z.1 w.1 ≠ 0 ∧
      trigDualCauchyKernel z.1 w.1 ≠ 0 ∧
      ((∑ r ∈ Finset.range 3,
          (-(1 / 5 : ℂ)) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp 2 (1 / 4) (1 / 3) r)
            (fun z' ↦ trigCauchyKernel (1 / 4) (1 / 3) z'.1 w.1) z) =
        TauCeti.qPochhammer (1 / 5) (1 / 3) 1 *
          ∑ r ∈ Finset.range 2,
            (-(1 / 3 * (1 / 5) : ℂ)) ^ r *
              ShiftDiffOp.evalHom (trigRuijsenaarsOp 1 (1 / 4) (1 / 3) r)
                (fun w'' ↦ trigCauchyKernel (1 / 4) (1 / 3) z.1 w''.1) w) ∧
      ((∑' l : ℕ, (1 / 5 : ℂ) ^ l *
          ShiftDiffOp.evalHom (trigHigherOp 2 (1 / 4) (1 / 3) l)
            (fun z' ↦ trigCauchyKernel (1 / 4) (1 / 3) z'.1 w.1) z) =
        (TauCeti.qPochhammerInf (1 / 3 * (1 / 5)) (1 / 4) /
          TauCeti.qPochhammerInf (1 / 5) (1 / 4)) *
          ∑' l : ℕ, (1 / 3 * (1 / 5) : ℂ) ^ l *
            ShiftDiffOp.evalHom (trigHigherOp 1 (1 / 4) (1 / 3) l)
              (fun w'' ↦ trigCauchyKernel (1 / 4) (1 / 3) z.1 w''.1) w) ∧
      (TauCeti.qPochhammerInf (1 / 5) (1 / 4) *
          (∑' l : ℕ, (1 / 5 : ℂ) ^ l *
            ShiftDiffOp.evalHom (trigHigherOp 2 (1 / 4) (1 / 3) l)
              (fun z' ↦ trigDualCauchyKernel z'.1 w'.1) z) =
        TauCeti.qPochhammerInf ((1 / 3 : ℂ) ^ 2 * (1 / 4 : ℂ) ^ 1 * (1 / 5)) (1 / 4) *
          ∑ r ∈ Finset.range 2,
            (-(1 / 5 : ℂ)) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp 1 (1 / 3) (1 / 4) r)
              (fun w'' ↦ trigDualCauchyKernel z.1 w''.1) w') := by
  let zvec : Fin 2 → ℂ := ![1 / 2, 1 / 3]
  let wvec : Fin 1 → ℂ := ![1 / 5]
  have hz_mem : zvec ∈ MultRegularShiftLocus 2 (1 / 4) := by
    refine (mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)).mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [zvec], ?_⟩
    intro i j hij k h
    have h01 : ∀ k' : ℤ, (1 / 2 : ℂ) ≠ (1 / 4 : ℂ) ^ k' * (1 / 3) := fun k' h' ↦ by
      have hnorm : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ k' * (1 / 3) := by
        simpa [norm_zpow, norm_div, norm_one] using congrArg (‖·‖) h'
      rcases lt_or_ge k' 0 with hk0 | hk0
      · have hk1 : (4 : ℝ) ≤ (1 / 4 : ℝ) ^ k' := by
          simpa [zpow_neg] using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 4)
            (by norm_num : (1 / 4 : ℝ) ≤ 1) (by omega : k' ≤ -1)
        nlinarith
      · have hk1 : (1 / 4 : ℝ) ^ k' ≤ 1 := by
          simpa using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 4)
            (by norm_num : (1 / 4 : ℝ) ≤ 1) hk0
        nlinarith
    have h10 : ∀ k' : ℤ, (1 / 3 : ℂ) ≠ (1 / 4 : ℂ) ^ k' * (1 / 2) := fun k' h' ↦ by
      have hnorm : (1 / 3 : ℝ) = (1 / 4 : ℝ) ^ k' * (1 / 2) := by
        simpa [norm_zpow, norm_div, norm_one] using congrArg (‖·‖) h'
      rcases le_or_gt k' 0 with hk0 | hk0
      · have hk1 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ k' := by
          simpa using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 4)
            (by norm_num : (1 / 4 : ℝ) ≤ 1) hk0
        nlinarith
      · have hk1 : (1 / 4 : ℝ) ^ k' ≤ 1 / 4 := by
          simpa using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 4)
            (by norm_num : (1 / 4 : ℝ) ≤ 1) (hk0 : 1 ≤ k')
        nlinarith
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 k h | exact h10 k h
  have hw_mem : wvec ∈ MultRegularShiftLocus 1 (1 / 4) :=
    (mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)).mpr
      ⟨fun k ↦ by fin_cases k; norm_num [wvec], fun k l hkl _ ↦ absurd (Subsingleton.elim k l) hkl⟩
  have hw'_mem : wvec ∈ MultRegularShiftLocus 1 (1 / 3) :=
    (mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)).mpr
      ⟨fun k ↦ by fin_cases k; norm_num [wvec], fun k l hkl _ ↦ absurd (Subsingleton.elim k l) hkl⟩
  let z : MultRegularShiftLocus 2 (1 / 4) := ⟨zvec, hz_mem⟩
  let w : MultRegularShiftLocus 1 (1 / 4) := ⟨wvec, hw_mem⟩
  let w' : MultRegularShiftLocus 1 (1 / 3) := ⟨wvec, hw'_mem⟩
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hq1 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have ht0 : (1 / 3 : ℂ) ≠ 0 := by norm_num
  have hu1 : ‖(1 / 5 : ℂ)‖ < 1 := by norm_num
  have hum1 : ‖(1 / 3 : ℂ) ^ (2 - 1) * (1 / 5)‖ < 1 := by norm_num
  have hzw_norm : ∀ i : Fin 2, ∀ k : Fin 1, ∀ s : ℕ, ‖z.1 i * w.1 k * (1 / 4 : ℂ) ^ s‖ < 1 := by
    intro i k s; fin_cases k; rw [norm_mul, norm_mul, norm_pow]
    have hpow : ‖(1 / 4 : ℂ)‖ ^ s ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
    fin_cases i <;> simp only [z, w, zvec, wvec] <;> norm_num at hpow ⊢ <;> nlinarith
  have hzw : ∀ i : Fin 2, ∀ k : Fin 1, ∀ s : ℕ, z.1 i * w.1 k * (1 / 4 : ℂ) ^ s ≠ 1 :=
    fun i k s h1 ↦ by have hn := hzw_norm i k s; rw [h1, norm_one] at hn; exact lt_irrefl _ hn
  have htzw : ∀ i : Fin 2, ∀ k : Fin 1, ∀ s : ℕ,
      (1 / 3 : ℂ) * z.1 i * w.1 k * (1 / 4 : ℂ) ^ s ≠ 1 := fun i k s h1 ↦ by
    have hn : ‖(1 / 3 : ℂ) * z.1 i * w.1 k * (1 / 4 : ℂ) ^ s‖ < 1 := by
      rw [mul_assoc (1 / 3 : ℂ), mul_assoc (1 / 3 : ℂ), norm_mul]
      have hn0 := hzw_norm i k s
      norm_num at hn0 ⊢; nlinarith [norm_nonneg (z.1 i * w.1 k * (1 / 4 : ℂ) ^ s)]
    rw [h1, norm_one] at hn; exact lt_irrefl _ hn
  have htzw0 : ∀ i : Fin 2, ∀ k : Fin 1, 1 - (1 / 3 : ℂ) * z.1 i * w.1 k ≠ 0 :=
    fun i k h0 ↦ htzw i k 0 (by simpa using (sub_eq_zero.mp h0).symm)
  refine ⟨z, w, w', rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trigCauchyKernel_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦
      div_ne_zero (TauCeti.qPochhammerInf_ne_zero hq1 (htzw i k))
        (TauCeti.qPochhammerInf_ne_zero hq1 (hzw i k))
  · rw [trigDualCauchyKernel_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      fin_cases i <;> fin_cases k <;> norm_num [z, w, zvec, wvec]
  · simpa using trigCauchyKernel_DD_eq (by omega : 1 ≤ 2) (u := (1 / 5 : ℂ)) hq1 z w hzw htzw0
  · simpa using trigCauchyKernel_HH_eq (by omega : 1 ≤ 2) hq0 hq1 ht0 hu1 hum1 z w hzw htzw
  · simpa using trigDualCauchyKernel_HD_eq hq0 hq1 ht0 hu1 z w'

/-- Non-vacuity witness demonstrating that `trigDualCauchyKernel_HD_eq` applies simultaneously at
$q$-resonant colliding points ($w_0 / w_1 = q$ and $z_0 = w_0$, with $(m, n) = (1, 2)$,
$q = 1/2$, $t = 1/3$, $u = 1/5$) and in the regime $\|t^m q^n u\| \ge 1$ ($m = n = 1$, $q = 1/2$,
$t = 6$, $u = 1/2$, where $\|t q u\| = 3/2$). -/
theorem trigDualCauchyKernel_HD_resonance_witness :
    (∃ (z : MultRegularShiftLocus 1 (1 / 2 : ℂ)) (w : MultRegularShiftLocus 2 (1 / 3 : ℂ)),
      z.1 = ![1] ∧ w.1 = ![1, 2] ∧
      TauCeti.qPochhammerInf (1 / 5 : ℂ) (1 / 2) *
          (∑' l : ℕ, (1 / 5 : ℂ) ^ l *
            ShiftDiffOp.evalHom (trigHigherOp 1 (1 / 2) (1 / 3) l)
              (fun z' ↦ trigDualCauchyKernel z'.1 w.1) z) =
        TauCeti.qPochhammerInf ((1 / 3 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 2 * (1 / 5)) (1 / 2) *
          ∑ r ∈ Finset.range 3,
            (-(1 / 5 : ℂ)) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp 2 (1 / 3) (1 / 2) r)
              (fun w' ↦ trigDualCauchyKernel z.1 w'.1) w) ∧
    (∃ (z : MultRegularShiftLocus 1 (1 / 2 : ℂ)) (w : MultRegularShiftLocus 1 (6 : ℂ)),
      z.1 = ![1] ∧ w.1 = ![1] ∧
      (1 : ℝ) ≤ ‖(6 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1 * (1 / 2)‖ ∧
      TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) *
          (∑' l : ℕ, (1 / 2 : ℂ) ^ l *
            ShiftDiffOp.evalHom (trigHigherOp 1 (1 / 2) 6 l)
              (fun z' ↦ trigDualCauchyKernel z'.1 w.1) z) =
        TauCeti.qPochhammerInf ((6 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1 * (1 / 2)) (1 / 2) *
          ∑ r ∈ Finset.range 2,
            (-(1 / 2 : ℂ)) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp 1 6 (1 / 2) r)
              (fun w' ↦ trigDualCauchyKernel z.1 w'.1) w) := by
  have hz_mem : (![1] : Fin 1 → ℂ) ∈ MultRegularShiftLocus 1 (1 / 2) :=
    (mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)).mpr
      ⟨fun i ↦ by fin_cases i; norm_num, fun i j hij _ ↦ absurd (Subsingleton.elim i j) hij⟩
  have hw_mem : (![1, 2] : Fin 2 → ℂ) ∈ MultRegularShiftLocus 2 (1 / 3) := by
    refine (mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)).mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    intro i j hij k h
    have h01 : ∀ k' : ℤ, (1 : ℂ) ≠ (1 / 3 : ℂ) ^ k' * 2 := fun k' h' ↦ by
      have hnorm : (1 : ℝ) = (1 / 3 : ℝ) ^ k' * 2 := by
        simpa [norm_zpow, norm_div, norm_one] using congrArg (‖·‖) h'
      rcases lt_or_ge k' 0 with hk0 | hk0
      · have hk1 : (3 : ℝ) ≤ (1 / 3 : ℝ) ^ k' := by
          simpa [zpow_neg] using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 3)
            (by norm_num : (1 / 3 : ℝ) ≤ 1) (by omega : k' ≤ -1)
        nlinarith
      · rcases eq_or_lt_of_le hk0 with rfl | hkpos
        · norm_num at hnorm
        · have hk1 : (1 / 3 : ℝ) ^ k' ≤ 1 / 3 := by
            simpa using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 3)
              (by norm_num : (1 / 3 : ℝ) ≤ 1) (hkpos : 1 ≤ k')
          nlinarith
    have h10 : ∀ k' : ℤ, (2 : ℂ) ≠ (1 / 3 : ℂ) ^ k' * 1 := fun k' h' ↦ by
      have hnorm : (2 : ℝ) = (1 / 3 : ℝ) ^ k' * 1 := by
        simpa [norm_zpow, norm_div, norm_one] using congrArg (‖·‖) h'
      rcases lt_or_ge k' 0 with hk0 | hk0
      · have hk1 : (3 : ℝ) ≤ (1 / 3 : ℝ) ^ k' := by
          simpa [zpow_neg] using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 3)
            (by norm_num : (1 / 3 : ℝ) ≤ 1) (by omega : k' ≤ -1)
        nlinarith
      · have hk1 : (1 / 3 : ℝ) ^ k' ≤ 1 := by
          simpa using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1 / 3)
            (by norm_num : (1 / 3 : ℝ) ≤ 1) hk0
        nlinarith
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 k h | exact h10 k h
  have hw6_mem : (![1] : Fin 1 → ℂ) ∈ MultRegularShiftLocus 1 6 :=
    (mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)).mpr
      ⟨fun i ↦ by fin_cases i; norm_num, fun i j hij _ ↦ absurd (Subsingleton.elim i j) hij⟩
  let z₁ : MultRegularShiftLocus 1 (1 / 2) := ⟨![1], hz_mem⟩
  let w₁ : MultRegularShiftLocus 2 (1 / 3) := ⟨![1, 2], hw_mem⟩
  let w₂ : MultRegularShiftLocus 1 6 := ⟨![1], hw6_mem⟩
  refine ⟨⟨z₁, w₁, rfl, rfl, ?_⟩, ⟨z₁, w₂, rfl, rfl, by norm_num, ?_⟩⟩
  · simpa using trigDualCauchyKernel_HD_eq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : ‖(1 / 5 : ℂ)‖ < 1) z₁ w₁
  · simpa using trigDualCauchyKernel_HD_eq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) z₁ w₂

end Papers.arxiv_2012_03135
