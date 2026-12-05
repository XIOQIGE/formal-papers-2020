/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.DualAveraging
public import Papers.arxiv_2006_06782.GrowthConvergence

/-!
# Accelerated Dual Averaging (DAM+): Robustness and Growth-Condition Convergence

Stochastic gap recursion (`Theorem 4.1`), expected initial gap bound, deterministic accelerated
rate, and growth-condition convergence (`Corollary 4.1`) for Accelerated Dual Averaging (DAM+) on
real Hilbert spaces.

## Source correspondence (`main.tex`, arXiv:2006.06782v4)

- Section 4.1, `Theorem 4.1` (`\label{thm:ADA-robust}`): `adaMargin`, `adaNoiseSens`,
  `integral_sub_le_adaStochGap`, `ada_expected_gap_one_le`, `ada_expected_gap_step_le`,
  `ada_hasRobustConvergence`, `ada_deterministic_accelerated_rate`.
- Section 4.1, `Corollary 4.1` (`\label{cor:1}`): `adaGrowthRate`,
  `ada_coupled_margin_and_noise`, `ada_growth_step_coupled`, `ada_cor_growth_rate`,
  `exists_nontrivial_ada_robust`.
-/
public section
noncomputable section
open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2006_06782
section AdaParameters

/-- Gradient-norm margin `m_k = η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * A_k ^ 2 * m)` in ADA. -/
def adaMargin (L m : ℝ) (a η : ℕ → ℝ) (k : ℕ) : ℝ :=
  η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m)
theorem adaMargin_def (L m : ℝ) (a η : ℕ → ℝ) : adaMargin L m a η = fun k ↦
    η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m) := by rfl
@[simp, grind =] theorem adaMargin_apply (L m : ℝ) (a η : ℕ → ℝ) (k : ℕ) : adaMargin L m a η k =
    η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m) := by rfl

/-- Noise sensitivity `n_k = L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * A_k ^ 2 * m)` in ADA. -/
def adaNoiseSens (L m : ℝ) (a η : ℕ → ℝ) (k : ℕ) : ℝ :=
  L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m)
theorem adaNoiseSens_def (L m : ℝ) (a η : ℕ → ℝ) : adaNoiseSens L m a η = fun k ↦
    L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m) := by rfl
@[simp, grind =] theorem adaNoiseSens_apply (L m : ℝ) (a η : ℕ → ℝ) (k : ℕ) :
    adaNoiseSens L m a η k =
      L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m) := by rfl

/-- Contraction rate `√(m / (L * (1 + δ) ^ 2))` of ADA under the growth condition. -/
def adaGrowthRate (m L δ : ℝ) : ℝ := Real.sqrt (m / (L * (1 + δ) ^ 2))
theorem adaGrowthRate_def : adaGrowthRate = fun m L δ ↦ Real.sqrt (m / (L * (1 + δ) ^ 2)) := by rfl
@[simp, grind =] theorem adaGrowthRate_apply (m L δ : ℝ) :
    adaGrowthRate m L δ = Real.sqrt (m / (L * (1 + δ) ^ 2)) := by rfl

private lemma ada_weights_pos_aux {m m0 : ℝ} {a : ℕ → ℝ} {k : ℕ} (hm : 0 < m) (hm0 : 0 ≤ m0)
    (ha1 : 0 < a 1) (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    (∀ j ∈ Finset.Icc 1 k, 0 < adaWeightSum a j) ∧ (∀ j ∈ Finset.Icc 1 k, 0 < adaModulus m m0 a j) ∧
      (∀ j ∈ Finset.Icc 2 k, 0 < adaWeightSum a j * adaModulus m m0 a j - (a j) ^ 2 * m) := by
  have hsub : ∀ j ∈ Finset.Icc 1 k, ∀ i ∈ Finset.Icc 1 j, 0 ≤ a i := fun j hj i hi ↦
    ha i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (Finset.mem_Icc.mp hj).2⟩)
  have hA : ∀ j ∈ Finset.Icc 1 k, 0 < adaWeightSum a j := fun j hj ↦
    adaWeightSum_pos (Finset.mem_Icc.mp hj).1 ha1 (hsub j hj)
  have hM : ∀ j ∈ Finset.Icc 1 k, 0 < adaModulus m m0 a j := fun j hj ↦ by
    rw [adaModulus_apply]; linarith [mul_pos (hA j hj) hm]
  refine ⟨hA, hM, fun j hj ↦ (adaImplicitDenom_eq_and_pos m m0 a j).2.1 (Finset.mem_Icc.mp hj).1
    ha1 (hsub j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
      (Finset.mem_Icc.mp hj).2⟩)) hm hm0⟩

private lemma adaSchedule_const_props {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let a := adaScheduleWeight (fun _ ↦ r)
    0 < a 1 ∧ (∀ n, 0 < a (n + 2)) ∧ (∀ k, ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) ∧
      (∀ n, a (n + 2) / adaWeightSum a (n + 2) = r) := by
  intro a; have ha1 : 0 < a 1 := by simp [a]
  have hap : ∀ n, 0 < a (n + 2) := fun _ ↦ adaScheduleWeight_pos fun _ _ ↦ ⟨hr0, hr1⟩
  refine ⟨ha1, hap, fun _ i hi ↦ ?_, fun _ ↦ adaScheduleWeight_div_adaWeightSum fun _ _ ↦ hr1.ne⟩
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with h1 | _
  · exact h1 ▸ ha1.le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [Nat.add_comm 2 j]; exact (hap j).le

/-- Expected primal suboptimality domination `0 ≤ ∫ (f (y k s) - f x_star) ≤ ∫ G_k` (`1 ≤ k`). -/
theorem integral_sub_le_adaStochGap {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E}
    {a η : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {k : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (hm0 : 0 ≤ m0) (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    (hx_step : ∀ j ∈ Finset.Icc 2 k, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ∈ Finset.Icc 1 k, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    Integrable (fun s ↦ f (y k s) - f x_star) μ ∧ 0 ≤ ∫ s, (f (y k s) - f x_star) ∂μ ∧
      ∫ s, (f (y k s) - f x_star) ∂μ ≤ ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ ∧
      0 ≤ ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ := by
  obtain ⟨hA, hM, hD⟩ := ada_weights_pos_aux hm hm0 ha1 ha
  obtain ⟨hall, -, hgap_int⟩ := ada_memLp_and_gap_integrable (x_star := x_star) hk hm.le hf hsmooth
    hnoise hx1_mem hx_step hy_step (fun j hj ↦ (hA j hj).ne') hM (fun j hj ↦ (hD j hj).ne')
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  obtain ⟨-, -, hyk_meas, hyk_mem, -, -⟩ := hall k hk_mem
  have hsub_int : Integrable (fun s ↦ f (y k s) - f x_star) μ :=
    (integrable_obj_of_memLp (𝒢.le k) (strongConvexOn_convexOn hf hm.le)
      hsmooth hyk_meas hyk_mem).2.sub (integrable_const _)
  have hpwise : ∀ s, 0 ≤ f (y k s) - f x_star ∧
      f (y k s) - f x_star ≤ adaStochGap m m0 f g a x_star x0 x y ε k s := fun s ↦ by
    rw [adaStochGap_apply]
    exact sub_le_adaGap_of_isMinOn x0 (fun i ↦ x i s) (fun i ↦ y i s) (fun i ↦ ε i (x i s) s)
      hf hsmooth.hasFDerivAt hmin ha (hA k hk_mem) (hM k hk_mem)
  have hsub_nn : 0 ≤ ∫ s, (f (y k s) - f x_star) ∂μ := integral_nonneg fun s ↦ (hpwise s).1
  have hle := integral_mono hsub_int hgap_int fun s ↦ (hpwise s).2
  exact ⟨hsub_int, hsub_nn, hle, hsub_nn.trans hle⟩

end AdaParameters

section AdaRobustness
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ada_expected_rhs_eq [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (j : ℕ) (c_ω c_ξ a_k : ℝ) {gx ξ v : Ω → E}
    (hg_meas : StronglyMeasurable[𝒢 j] gx) (hg_mem : MemLp gx 2 μ)
    (hv_meas : StronglyMeasurable[𝒢 j] v) (hv_mem : MemLp v 2 μ)
    (hξ_mem : MemLp ξ 2 μ) (hξ_ce : μ[ξ | 𝒢 j] =ᵐ[μ] 0) :
    Integrable (fun s ↦ c_ω * ‖gx s + ξ s‖ ^ 2 + c_ξ * ⟪ξ s, gx s + ξ s⟫_ℝ + a_k * ⟪ξ s, v s⟫_ℝ)
        μ ∧
      ∫ s, (c_ω * ‖gx s + ξ s‖ ^ 2 + c_ξ * ⟪ξ s, gx s + ξ s⟫_ℝ + a_k * ⟪ξ s, v s⟫_ℝ) ∂μ =
        c_ω * ∫ s, ‖gx s‖ ^ 2 ∂μ + (c_ω + c_ξ) * ∫ s, ‖ξ s‖ ^ 2 ∂μ := by
  obtain ⟨hξv_int', hξv_zero'⟩ :=
    integral_inner_eq_zero_of_condExp_eq_zero (𝒢.le j) hv_meas hv_mem hξ_mem hξ_ce
  have hcomm : (fun s ↦ ⟪ξ s, v s⟫_ℝ) = fun s ↦ ⟪v s, ξ s⟫_ℝ :=
    funext fun s ↦ real_inner_comm (v s) (ξ s)
  obtain ⟨hp, hξω⟩ := integral_norm_add_sq_of_condExp_eq_zero (𝒢.le j) hg_meas hg_mem hξ_mem hξ_ce
  have hω_mem : MemLp (fun s ↦ gx s + ξ s) 2 μ := hg_mem.add hξ_mem
  have h1 := (hω_mem.integrable_norm_pow two_ne_zero).const_mul c_ω
  have h2 := (integrable_inner_memLp_two hξ_mem hω_mem).const_mul c_ξ
  have h3 : Integrable (fun s ↦ a_k * ⟪ξ s, v s⟫_ℝ) μ := (hcomm ▸ hξv_int').const_mul a_k
  have h12 : Integrable (fun s ↦ c_ω * ‖gx s + ξ s‖ ^ 2 + c_ξ * ⟪ξ s, gx s + ξ s⟫_ℝ) μ := h1.add h2
  refine ⟨h12.add h3, ?_⟩
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, (show ∫ s, ⟪ξ s, v s⟫_ℝ ∂μ = 0 from hcomm ▸ hξv_zero'), hp, hξω]; ring

omit mΩ [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma ada_modulus_relax_le {m L m0 : ℝ} {a η : ℕ → ℝ} {k : ℕ} {B Ig Iξ : ℝ}
    (hm : 0 < m) (hm0 : 0 ≤ m0) (hAk : 0 < adaWeightSum a k) (hIg : 0 ≤ Ig) (hIξ : 0 ≤ Iξ) :
    B - (η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * adaWeightSum a k * adaModulus m m0 a k)) * Ig +
        (L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * adaWeightSum a k * adaModulus m m0 a k)) * Iξ ≤
      B - adaMargin L m a η k * Ig + adaNoiseSens L m a η k * Iξ := by
  rw [adaMargin_apply, adaNoiseSens_apply]
  have hmod : 2 * (adaWeightSum a k) ^ 2 * m ≤ 2 * adaWeightSum a k * adaModulus m m0 a k := by
    rw [adaModulus_apply]; nlinarith
  nlinarith [div_le_div_of_nonneg_left (sq_nonneg (a k)) (by positivity) hmod]

omit mΩ in private lemma lift_hx_step {m m0 : ℝ} {g : E → E} {x0 : E} {a : ℕ → ℝ}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} (hx_step : ∀ n s,
      x (n + 2) s = (adaWeightSum a (n + 1) / adaWeightSum a (n + 2)) • y (n + 1) s +
        (a (n + 2) / adaWeightSum a (n + 2)) • adaConjGrad m m0 a x0 (fun i ↦ x i s) (n + 2)
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (n + 1)))
    (k : ℕ) : ∀ j ∈ Finset.Icc 2 k, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)) := fun j hj s ↦ by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hj).1
  simpa only [Nat.add_comm 2 l, show l + 2 - 1 = l + 1 by omega] using hx_step l s

omit mΩ in private lemma lift_hy_step {g : E → E} {η : ℕ → ℝ} {x y : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} (hy_step : ∀ n s,
      y (n + 1) s = x (n + 1) s - η (n + 1) • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s))
    (k : ℕ) : ∀ j ∈ Finset.Icc 1 k, ∀ s,
      y j s = x j s - η j • (g (x j s) + ε j (x j s) s) := fun j hj s ↦ by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hj).1
  simpa only [Nat.add_comm 1 l] using hy_step l s

/-- Expected finiteness and upper bound for the initial gap `G_1` (`main.tex` line 1004). -/
theorem ada_expected_gap_one_le [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E} (x_star x0 : E)
    {a η : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} (hm : 0 < m) (hm0 : 0 ≤ m0)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1)
    (hx1 : ∀ s, x 1 s = (adaWeightSum a 0 / adaWeightSum a 1) • y 0 s +
      (a 1 / adaWeightSum a 1) • adaConjGrad m m0 a x0 (fun i ↦ x i s) 1
        (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) 0))
    (hy1 : ∀ s, y 1 s = x 1 s - η 1 • (g (x 1 s) + ε 1 (x 1 s) s)) :
    Integrable (adaStochGap m m0 f g a x_star x0 x y ε 1) μ ∧
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ ≤
        (a 1)⁻¹ * ((m0 / 2) * ‖x_star - x0‖ ^ 2) -
          (η 1 - L * (η 1) ^ 2 / 2 - a 1 / (2 * adaModulus m m0 a 1)) * ∫ s, ‖g (x 1 s)‖ ^ 2 ∂μ +
          (L * (η 1) ^ 2 / 2 + a 1 / (2 * adaModulus m m0 a 1)) * ∫ s, ‖ε 1 (x 1 s) s‖ ^ 2 ∂μ ∧
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ ≤
        (a 1)⁻¹ * ((m0 / 2) * ‖x_star - x0‖ ^ 2) -
          adaMargin L m a η 1 * ∫ s, ‖g (x 1 s)‖ ^ 2 ∂μ +
          adaNoiseSens L m a η 1 * ∫ s, ‖ε 1 (x 1 s) s‖ ^ 2 ∂μ := by
  have hM1 : 0 < adaModulus m m0 a 1 := by
    rw [adaModulus_apply, adaWeightSum_one]; linarith [mul_pos ha1 hm]
  have hIcc1 : ∀ {j}, j ∈ Finset.Icc 1 1 → j = 1 := fun hj ↦
    le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
  obtain ⟨-, -, hG1_int⟩ := ada_memLp_and_gap_integrable (x_star := x_star) (x0 := x0)
    (a := a) (η := η) (k := 1) le_rfl hm.le hf hsmooth hnoise hx1_mem
    (fun _ hj ↦ absurd (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega))
    (fun _ hj s ↦ hIcc1 hj ▸ hy1 s)
    (fun _ hj ↦ by rw [hIcc1 hj, adaWeightSum_one]; exact ha1.ne') (fun _ hj ↦ hIcc1 hj ▸ hM1)
    (fun _ hj ↦ absurd (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega))
  obtain ⟨hx1_meas, _, hξ1_mem, hξ1_ce⟩ := (isFilteredZeroMeanNoise_iff.mp hnoise) 0
  obtain ⟨hg1_meas, hg1_mem⟩ := memLp_grad_of_memLp (𝒢.le 0) hsmooth hx1_meas hx1_mem
  let v0 : Ω → E := fun s ↦ x_star - adaConjGrad m m0 a x0 (fun i ↦ x i s) 1 0
  have hv0_eq : v0 = fun s ↦ x_star - (a 1 * m + m0)⁻¹ • ((a 1 * m) • x 1 s + m0 • x0) := by
    ext s; simp only [v0, adaConjGrad_apply, adaWeightSum_one, zero_add, Finset.Icc_self,
      Finset.sum_singleton]
  have hv0_meas : StronglyMeasurable[𝒢 0] v0 := hv0_eq ▸ stronglyMeasurable_const.sub
    (((hx1_meas.const_smul _).add stronglyMeasurable_const).const_smul _)
  have hv0_mem : MemLp v0 2 μ := hv0_eq ▸
    (memLp_const x_star).sub (((hx1_mem.const_smul _).add (memLp_const _)).const_smul _)
  set c_ω : ℝ := -a 1 * η 1 * (1 - L * η 1 / 2) + (a 1) ^ 2 / (2 * adaModulus m m0 a 1)
  set C0 : ℝ := (m0 / 2) * ‖x_star - x0‖ ^ 2
  obtain ⟨hsum_int, hsum_eq⟩ := ada_expected_rhs_eq 𝒢 0 c_ω (a 1 * η 1) (a 1)
    hg1_meas hg1_mem hv0_meas hv0_mem hξ1_mem hξ1_ce
  have hrhs_int : Integrable (fun s ↦ C0 + (c_ω * ‖g (x 1 s) + ε 1 (x 1 s) s‖ ^ 2 +
      (a 1 * η 1) * ⟪ε 1 (x 1 s) s, g (x 1 s) + ε 1 (x 1 s) s⟫_ℝ +
      a 1 * ⟪ε 1 (x 1 s) s, v0 s⟫_ℝ)) μ := (integrable_const C0).add hsum_int
  have hint := integral_mono (hG1_int.const_mul (a 1)) hrhs_int fun s ↦ by
    have h := adaGap_one_le (x := fun i ↦ x i s) (y := fun i ↦ y i s)
      (ξ := fun i ↦ ε i (x i s) s) (η := η) x_star x0 hm.le hm0 hf hsmooth ha1 hM1 (hx1 s) (hy1 s)
    rw [adaWeightSum_one] at h; rw [adaStochGap_apply]; dsimp only [C0, c_ω, v0]; linarith
  rw [integral_const_mul, integral_add (integrable_const C0) hsum_int, integral_const,
    probReal_univ, one_smul] at hint
  change a 1 * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ ≤
    C0 + ∫ s, (c_ω * ‖g (x (0 + 1) s) + ε (0 + 1) (x (0 + 1) s) s‖ ^ 2 +
      (a 1 * η 1) * ⟪ε (0 + 1) (x (0 + 1) s) s, g (x (0 + 1) s) + ε (0 + 1) (x (0 + 1) s) s⟫_ℝ +
      a 1 * ⟪ε (0 + 1) (x (0 + 1) s) s, v0 s⟫_ℝ) ∂μ at hint
  rw [hsum_eq] at hint; have hscale := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr ha1.le)
  rw [inv_mul_cancel_left₀ ha1.ne'] at hscale
  have hsharp : ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ ≤
      (a 1)⁻¹ * C0 - (η 1 - L * (η 1) ^ 2 / 2 - a 1 / (2 * adaModulus m m0 a 1)) *
        ∫ s, ‖g (x 1 s)‖ ^ 2 ∂μ +
      (L * (η 1) ^ 2 / 2 + a 1 / (2 * adaModulus m m0 a 1)) * ∫ s, ‖ε 1 (x 1 s) s‖ ^ 2 ∂μ := by
    change _ ≤ _ at hscale
    have hrew : (a 1)⁻¹ * (C0 + (c_ω * ∫ s, ‖g (x 1 s)‖ ^ 2 ∂μ +
        (c_ω + a 1 * η 1) * ∫ s, ‖ε 1 (x 1 s) s‖ ^ 2 ∂μ)) =
        (a 1)⁻¹ * C0 - (η 1 - L * (η 1) ^ 2 / 2 - a 1 / (2 * adaModulus m m0 a 1)) *
          ∫ s, ‖g (x 1 s)‖ ^ 2 ∂μ +
        (L * (η 1) ^ 2 / 2 + a 1 / (2 * adaModulus m m0 a 1)) * ∫ s, ‖ε 1 (x 1 s) s‖ ^ 2 ∂μ := by
      dsimp only [c_ω]; field_simp [ha1.ne', hM1.ne']; ring
    linarith
  refine ⟨hG1_int, hsharp, hsharp.trans ?_⟩
  rw [show a 1 / (2 * adaModulus m m0 a 1) = (a 1) ^ 2 / (2 * adaWeightSum a 1 *
    adaModulus m m0 a 1) by rw [adaWeightSum_one]; field_simp [ha1.ne', hM1.ne']]
  exact ada_modulus_relax_le hm hm0 (by simpa using ha1)
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Expected one-step ADA gap contraction for `2 ≤ k` (`main.tex` lines 1066–1075). -/
theorem ada_expected_gap_step_le [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E} (x_star x0 : E)
    {a η : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hm0 : 0 ≤ m0) (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    (hx_step : ∀ j ∈ Finset.Icc 2 k, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ∈ Finset.Icc 1 k, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ ≤
        (1 - a k / adaWeightSum a k) * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s ∂μ -
          (η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * adaWeightSum a k * adaModulus m m0 a k)) *
            ∫ s, ‖g (x k s)‖ ^ 2 ∂μ +
          (L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * adaWeightSum a k * adaModulus m m0 a k)) *
            ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ ∧
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ ≤
        (1 - a k / adaWeightSum a k) * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s ∂μ -
          adaMargin L m a η k * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ +
          adaNoiseSens L m a η k * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
  obtain ⟨hA, hM, hD⟩ := ada_weights_pos_aux hm hm0 ha1 ha
  have hsub1 : ∀ {j}, j ∈ Finset.Icc 1 (k - 1) → j ∈ Finset.Icc 1 k := fun hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
  have hsub2 : ∀ {j}, j ∈ Finset.Icc 2 (k - 1) → j ∈ Finset.Icc 2 k := fun hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
  obtain ⟨hall, -, hGk_int⟩ := ada_memLp_and_gap_integrable (x_star := x_star) (by omega : 1 ≤ k)
    hm.le hf hsmooth hnoise hx1_mem hx_step hy_step (fun j hj ↦ (hA j hj).ne') hM
    (fun j hj ↦ (hD j hj).ne')
  obtain ⟨-, -, hGk1_int⟩ := ada_memLp_and_gap_integrable (x_star := x_star) (k := k - 1)
    (by omega) hm.le hf hsmooth hnoise hx1_mem (fun j hj ↦ hx_step j (hsub2 hj))
    (fun j hj ↦ hy_step j (hsub1 hj)) (fun j hj ↦ (hA j (hsub1 hj)).ne')
    (fun j hj ↦ hM j (hsub1 hj)) (fun j hj ↦ (hD j (hsub2 hj)).ne')
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hk1_mem : k - 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hAk : 0 < adaWeightSum a k := hA k hk_mem; have hMk : 0 < adaModulus m m0 a k := hM k hk_mem
  have hnoise_km1 := (isFilteredZeroMeanNoise_iff.mp hnoise) (k - 1)
  rw [show k - 1 + 1 = k by omega] at hnoise_km1; obtain ⟨hxk_m, _, hξk_m, hξk_ce⟩ := hnoise_km1
  obtain ⟨hgk_m, hgk_mem⟩ := memLp_grad_of_memLp (𝒢.le (k - 1)) hsmooth hxk_m (hall k hk_mem).2.1
  obtain ⟨-, -, -, -, hzk1_meas, hzk1_mem⟩ := hall (k - 1) hk1_mem
  let vk1 : Ω → E := fun s ↦ x_star - adaConjGrad m m0 a x0 (fun i ↦ x i s) k
    (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (k - 1))
  have hvk1_eq : vk1 = fun s ↦ x_star - (adaWeightSum a k * m + m0)⁻¹ •
      (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (k - 1) +
        ∑ i ∈ Finset.Icc 1 k, (a i * m) • x i s + m0 • x0) :=
    funext fun _ ↦ by simp only [vk1, adaConjGrad_apply]
  have hvk1_meas : StronglyMeasurable[𝒢 (k - 1)] vk1 := hvk1_eq ▸ stronglyMeasurable_const.sub
    (((hzk1_meas.add (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (((hall i hi).1.mono (𝒢.mono (by have := (Finset.mem_Icc.mp hi).2; omega))).const_smul
        _))).add stronglyMeasurable_const).const_smul _)
  have hvk1_mem : MemLp vk1 2 μ := hvk1_eq ▸ (memLp_const x_star).sub (((hzk1_mem.add
    (memLp_finsetSum _ fun i hi ↦ (hall i hi).2.1.const_smul _)).add (memLp_const _)).const_smul _)
  set Ak := adaWeightSum a k; set Ak1 := adaWeightSum a (k - 1); set Mk := adaModulus m m0 a k
  set c_ω : ℝ := -Ak * η k * (1 - L * η k / 2) + (a k) ^ 2 / (2 * Mk)
  obtain ⟨hrhs_int, hrhs_int_eq⟩ := ada_expected_rhs_eq 𝒢 (k - 1) c_ω (Ak * η k) (a k)
    hgk_m hgk_mem hvk1_meas hvk1_mem hξk_m hξk_ce
  have hlhs_int : Integrable (fun s ↦ Ak * adaStochGap m m0 f g a x_star x0 x y ε k s -
      Ak1 * adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s) μ :=
    (hGk_int.const_mul Ak).sub (hGk1_int.const_mul Ak1)
  have hint := integral_mono hlhs_int hrhs_int fun s ↦ by
    have h := adaGap_step_le (x := fun i ↦ x i s) (y := fun i ↦ y i s)
      (ξ := fun i ↦ ε i (x i s) s) (η := η) x_star x0 hk hm.le hf hsmooth (hA (k - 1) hk1_mem)
      (ha k hk_mem) (hM (k - 1) hk1_mem) hMk (hx_step k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) s)
      (hy_step k hk_mem s)
    rw [adaStochGap_apply, adaStochGap_apply]; dsimp only [Ak, Ak1, Mk, c_ω, vk1]; linarith
  rw [show ∫ s, (Ak * adaStochGap m m0 f g a x_star x0 x y ε k s -
      Ak1 * adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s) ∂μ =
      Ak * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ -
        Ak1 * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s ∂μ by
    rw [integral_sub (hGk_int.const_mul Ak) (hGk1_int.const_mul Ak1), integral_const_mul,
      integral_const_mul], hrhs_int_eq] at hint
  have hAk_eq : Ak = Ak1 + a k := adaWeightSum_eq_add_of_one_le a (by omega)
  have hscale := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hAk.le)
  have hsharp : ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ ≤
      (1 - a k / Ak) * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s ∂μ -
        (η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * Ak * Mk)) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ +
        (L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * Ak * Mk)) * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
    set IG := ∫ s, adaStochGap m m0 f g a x_star x0 x y ε k s ∂μ
    set IG1 := ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (k - 1) s ∂μ
    have hlhs_eq : Ak⁻¹ * (Ak * IG - Ak1 * IG1) = IG - (1 - a k / Ak) * IG1 := by
      rw [show Ak⁻¹ * (Ak * IG - Ak1 * IG1) = IG - (Ak1 / Ak) * IG1 by field_simp [hAk.ne'],
        show Ak1 = Ak - a k by linarith, sub_div, div_self hAk.ne']
    have hrhs_eq : Ak⁻¹ * (c_ω * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ +
        (c_ω + Ak * η k) * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ) =
        -(η k - L * (η k) ^ 2 / 2 - (a k) ^ 2 / (2 * Ak * Mk)) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ +
          (L * (η k) ^ 2 / 2 + (a k) ^ 2 / (2 * Ak * Mk)) * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
      dsimp only [c_ω]; field_simp [hAk.ne', hMk.ne']; ring
    linarith
  exact ⟨hsharp, hsharp.trans (ada_modulus_relax_le hm hm0 hAk
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))⟩

/-- **Theorem 1 (`\label{thm:ADA-robust}`, `main.tex` lines 363–368):** ADA satisfies
`HasRobustConvergence` along `adaShiftFiltration 𝒢 1`. -/
theorem ada_hasRobustConvergence [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E}
    {a η : ℕ → ℝ} {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} (hm : 0 < m) (hm0 : 0 ≤ m0)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha_pos : ∀ n, 0 < a (n + 2))
    (hmargin_pos : ∀ n, 0 < adaMargin L m a η (n + 2))
    (hx_step : ∀ n s,
      x (n + 2) s = (adaWeightSum a (n + 1) / adaWeightSum a (n + 2)) • y (n + 1) s +
        (a (n + 2) / adaWeightSum a (n + 2)) • adaConjGrad m m0 a x0 (fun i ↦ x i s) (n + 2)
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (n + 1)))
    (hy_step : ∀ n s,
      y (n + 1) s = x (n + 1) s - η (n + 1) • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s)) :
    HasRobustConvergence μ (adaShiftFiltration 𝒢 1) g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2))
      (fun n ↦ adaStochGap m m0 f g a x_star x0 x y ε (n + 1))
      (fun n ↦ a (n + 2) / adaWeightSum a (n + 2))
      (fun n ↦ adaMargin L m a η (n + 2)) (fun n ↦ adaNoiseSens L m a η (n + 2)) := by
  rw [hasRobustConvergence_iff]; intro n
  have ha_nn : ∀ k, ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i := fun _ i hi ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with h1 | _
    · exact h1 ▸ ha1.le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
      rw [Nat.add_comm 2 j]; exact (ha_pos j).le
  obtain ⟨hA2, hM2, hD2⟩ := ada_weights_pos_aux hm hm0 ha1 (ha_nn (n + 2))
  obtain ⟨hall2, -, -⟩ := ada_memLp_and_gap_integrable (x_star := x_star) (k := n + 2) (by omega)
    hm.le hf hsmooth hnoise hx1_mem (lift_hx_step hx_step (n + 2)) (lift_hy_step hy_step (n + 2))
    (fun j hj ↦ (hA2 j hj).ne') hM2 (fun j hj ↦ (hD2 j hj).ne')
  obtain ⟨hA1, hM1, hD1⟩ := ada_weights_pos_aux hm hm0 ha1 (ha_nn (n + 1))
  obtain ⟨-, hG1_meas, hG1_int⟩ := ada_memLp_and_gap_integrable (x_star := x_star) (k := n + 1)
    (by omega) hm.le hf hsmooth hnoise hx1_mem (lift_hx_step hx_step (n + 1))
    (lift_hy_step hy_step (n + 1)) (fun j hj ↦ (hA1 j hj).ne') hM1 (fun j hj ↦ (hD1 j hj).ne')
  obtain ⟨-, -, -, hG1_nn⟩ := integral_sub_le_adaStochGap (x_star := x_star) (k := n + 1)
    (by omega) hm hm0 hf hsmooth hmin hnoise hx1_mem ha1 (ha_nn (n + 1))
    (lift_hx_step hx_step (n + 1)) (lift_hy_step hy_step (n + 1))
  obtain ⟨hx2_meas, _, hε2_mem, -⟩ := (isFilteredZeroMeanNoise_iff.mp hnoise) (n + 1)
  obtain ⟨-, hg2_mem⟩ := memLp_grad_of_memLp (𝒢.le (n + 1)) hsmooth hx2_meas
    (hall2 (n + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2.1
  have hAn2 : 0 < adaWeightSum a (n + 2) := hA2 (n + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hAn1 : 0 < adaWeightSum a (n + 1) := hA1 (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hr_lt : a (n + 2) / adaWeightSum a (n + 2) < 1 := by
    rw [div_lt_one hAn2, adaWeightSum_eq_add_of_one_le a (by omega),
      show n + 2 - 1 = n + 1 by omega]; linarith
  have hnoise_pos : 0 < adaNoiseSens L m a η (n + 2) := by
    rw [adaNoiseSens_apply]; have := hsmooth.nonneg
    linarith [show 0 ≤ L * (η (n + 2)) ^ 2 / 2 by positivity,
      div_pos (sq_pos_of_pos (ha_pos n)) (by positivity : 0 < 2 * (adaWeightSum a (n + 2)) ^ 2 * m)]
  have hstep := (ada_expected_gap_step_le x_star x0 (k := n + 2) (by omega) hm hm0 hf hsmooth
    hnoise hx1_mem ha1 (ha_nn (n + 2)) (lift_hx_step hx_step (n + 2))
    (lift_hy_step hy_step (n + 2))).2
  rw [show n + 2 - 1 = n + 1 by omega] at hstep; rw [adaShiftFiltration_apply]
  exact ⟨hG1_meas, hx2_meas, hG1_int, hg2_mem.integrable_norm_pow two_ne_zero,
    hε2_mem.integrable_norm_pow two_ne_zero, hG1_nn, div_pos (ha_pos n) hAn2, hr_lt,
    hmargin_pos n, hnoise_pos, hstep⟩

/-- Deterministic accelerated ADA rate `1 - √(m / L)` (`main.tex` lines 370–372). -/
theorem ada_deterministic_accelerated_rate {m L m0 : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (x0 : E) {a η : ℕ → ℝ} {x y : ℕ → E} {K : ℕ} (hK : 1 ≤ K) (hm : 0 < m) (hmL : m ≤ L)
    (hm0 : 0 ≤ m0) (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ x_star) (ha1 : 0 < a 1) (ha : ∀ i ∈ Finset.Icc 1 K, 0 ≤ a i)
    (hratio : ∀ j ∈ Finset.Icc 2 K, a j / adaWeightSum a j = Real.sqrt (m / L))
    (hη : ∀ j ∈ Finset.Icc 2 K, η j = 1 / L)
    (hx : ∀ j ∈ Finset.Icc 2 K,
      x j = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 x j (adaDualPoint a g x 0 (j - 1)))
    (hy : ∀ j ∈ Finset.Icc 2 K, y j = x j - η j • g (x j)) :
    (∀ j ∈ Finset.Icc 2 K, adaGap m m0 f g a x_star x0 x y 0 j ≤
        (1 - Real.sqrt (m / L)) * adaGap m m0 f g a x_star x0 x y 0 (j - 1)) ∧
      f (y K) - f x_star ≤
        (1 - Real.sqrt (m / L)) ^ (K - 1) * adaGap m m0 f g a x_star x0 x y 0 1 := by
  have hL : 0 < L := hm.trans_le hmL; obtain ⟨hA, hM, -⟩ := ada_weights_pos_aux hm hm0 ha1 ha
  have hstep_contr : ∀ j ∈ Finset.Icc 2 K, adaGap m m0 f g a x_star x0 x y 0 j ≤
      (1 - Real.sqrt (m / L)) * adaGap m m0 f g a x_star x0 x y 0 (j - 1) := fun j hj ↦ by
    have hj_ge2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1 : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩
    have hjm1 : j - 1 ∈ Finset.Icc 1 K :=
      Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hj).2; omega⟩
    have hAj : 0 < adaWeightSum a j := hA j hj1
    have hgap := adaGap_step_le x_star x0 hj_ge2 hm.le hf hsmooth (hA (j - 1) hjm1) (ha j hj1)
      (hM (j - 1) hjm1) (hM j hj1) (hx j hj)
      (by simpa only [Pi.zero_apply, add_zero] using hy j hj :
        y j = x j - η j • (g (x j) + (0 : ℕ → E) j))
    simp only [Pi.zero_apply, add_zero, inner_zero_left, mul_zero] at hgap
    have hscale := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr hAj.le)
    have hAj_eq := adaWeightSum_eq_add_of_one_le a (show 1 ≤ j by omega)
    have hlhs : (adaWeightSum a j)⁻¹ *
        (adaWeightSum a j * adaGap m m0 f g a x_star x0 x y 0 j -
          adaWeightSum a (j - 1) * adaGap m m0 f g a x_star x0 x y 0 (j - 1)) =
        adaGap m m0 f g a x_star x0 x y 0 j -
          (1 - Real.sqrt (m / L)) * adaGap m m0 f g a x_star x0 x y 0 (j - 1) := by
      rw [show (adaWeightSum a j)⁻¹ *
          (adaWeightSum a j * adaGap m m0 f g a x_star x0 x y 0 j -
            adaWeightSum a (j - 1) * adaGap m m0 f g a x_star x0 x y 0 (j - 1)) =
        adaGap m m0 f g a x_star x0 x y 0 j -
          (adaWeightSum a (j - 1) / adaWeightSum a j) *
            adaGap m m0 f g a x_star x0 x y 0 (j - 1) by field_simp [hAj.ne'],
        show adaWeightSum a (j - 1) = adaWeightSum a j - a j by linarith,
        sub_div, div_self hAj.ne', hratio j hj]
    have hcoeff_nonpos : (adaWeightSum a j)⁻¹ *
        ((-adaWeightSum a j * η j * (1 - L * η j / 2) +
          (a j) ^ 2 / (2 * adaModulus m m0 a j)) * ‖g (x j)‖ ^ 2) ≤ 0 := by
      rw [hη j hj, show -adaWeightSum a j * (1 / L) * (1 - L * (1 / L) / 2) =
        -(adaWeightSum a j / (2 * L)) by field_simp [hL.ne']; ring]
      have hsq_eq : (a j / adaWeightSum a j) ^ 2 = m / L := by
        rw [hratio j hj, Real.sq_sqrt (div_nonneg hm.le hL.le)]
      have hterm2 : (a j) ^ 2 / (2 * adaModulus m m0 a j) ≤ adaWeightSum a j / (2 * L) := by
        calc (a j) ^ 2 / (2 * adaModulus m m0 a j) ≤ (a j) ^ 2 / (2 * adaWeightSum a j * m) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (by rw [adaModulus_apply]; linarith)
          _ = adaWeightSum a j * ((a j / adaWeightSum a j) ^ 2 / (2 * m)) := by
            field_simp [hAj.ne', hm.ne']
          _ = adaWeightSum a j / (2 * L) := by rw [hsq_eq]; field_simp [hm.ne', hL.ne']
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hAj.le)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    linarith
  have hr_pos : 0 < Real.sqrt (m / L) := Real.sqrt_pos.mpr (div_pos hm hL)
  have hr_le : Real.sqrt (m / L) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hL).mpr hmL)
  have hunroll := rec_const_rate_bound_one (e := adaGap m m0 f g a x_star x0 x y 0)
    hr_pos hr_le le_rfl (k := K - 1) fun j hj ↦ by
      simpa only [Nat.add_sub_cancel, add_zero] using hstep_contr (j + 1) (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  rw [show K - 1 + 1 = K by omega, zero_div, add_zero] at hunroll
  have hk_mem : K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hK, le_rfl⟩
  exact ⟨hstep_contr, (sub_le_adaGap_of_isMinOn x0 x y 0 hf hsmooth.hasFDerivAt hmin ha
    (hA K hk_mem) (hM K hk_mem)).2.trans hunroll⟩
end AdaRobustness

section AdaGrowthCondition
/-- Coupled parameter identities when `(a k / adaWeightSum a k) ^ 2 = m * L * (η k) ^ 2`. -/
theorem ada_coupled_margin_and_noise {L m : ℝ} {a η : ℕ → ℝ} {k : ℕ} (hm : 0 < m) (δ : ℝ)
    (hcouple : (a k / adaWeightSum a k) ^ 2 = m * L * (η k) ^ 2) :
    adaNoiseSens L m a η k = L * (η k) ^ 2 ∧ adaMargin L m a η k = η k - L * (η k) ^ 2 ∧
      adaMargin L m a η k - δ * adaNoiseSens L m a η k = η k * (1 - (1 + δ) * L * η k) := by
  have hterm : (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m) = L * (η k) ^ 2 / 2 := by
    rw [show (a k) ^ 2 / (2 * (adaWeightSum a k) ^ 2 * m) = (a k / adaWeightSum a k) ^ 2 / (2 * m)
      by rw [div_pow, div_div]; ring_nf, hcouple]; field_simp [hm.ne']
  have hn : adaNoiseSens L m a η k = L * (η k) ^ 2 := by rw [adaNoiseSens_apply, hterm]; ring
  have hm_eq : adaMargin L m a η k = η k - L * (η k) ^ 2 := by rw [adaMargin_apply, hterm]; ring
  exact ⟨hn, hm_eq, by rw [hm_eq, hn]; ring⟩

section StochasticGrowth
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Coupled one-step expected ADA gap recurrence (`main.tex` lines 1471–1473 and 1526–1528). -/
theorem ada_growth_step_coupled {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {m L m0 δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} (x_star x0 : E) {a η : ℕ → ℝ}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {n : ℕ} (hm : 0 < m) (hm0 : 0 ≤ m0)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ∈ Finset.Icc 1 (n + 2), 0 ≤ a i)
    (hcouple : (a (n + 2) / adaWeightSum a (n + 2)) ^ 2 = m * L * (η (n + 2)) ^ 2)
    (hη : 0 ≤ η (n + 2))
    (hx_step : ∀ j ∈ Finset.Icc 2 (n + 2), ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ∈ Finset.Icc 1 (n + 2), ∀ s,
      y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (n + 2) s ∂μ ≤
      (1 - Real.sqrt (m * L) * η (n + 2)) *
        ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (n + 1) s ∂μ -
        η (n + 2) * (1 - (1 + δ) * L * η (n + 2)) * ∫ s, ‖g (x (n + 2) s)‖ ^ 2 ∂μ +
        L * (η (n + 2)) ^ 2 * σ_sq := by
  have hstep := (ada_expected_gap_step_le x_star x0 (k := n + 2) (by omega) hm hm0 hf hsmooth
    hnoise hx1_mem ha1 ha hx_step hy_step).2
  rw [show n + 2 - 1 = n + 1 by omega] at hstep
  obtain ⟨hn_eq, -, hnet_eq⟩ := ada_coupled_margin_and_noise hm δ hcouple
  have hAn2 : 0 < adaWeightSum a (n + 2) := adaWeightSum_pos (by omega) ha1 ha
  have hr_nn := div_nonneg (ha (n + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hAn2.le
  have hrhs_nn := mul_nonneg (Real.sqrt_nonneg (m * L)) hη
  have hr_eq : a (n + 2) / adaWeightSum a (n + 2) = Real.sqrt (m * L) * η (n + 2) := by
    have hsq : (a (n + 2) / adaWeightSum a (n + 2)) ^ 2 = (Real.sqrt (m * L) * η (n + 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hm.le hsmooth.nonneg), hcouple]
    nlinarith [sq_abs (a (n + 2) / adaWeightSum a (n + 2)), sq_abs (Real.sqrt (m * L) * η (n + 2))]
  have := hsmooth.nonneg
  have hnoise_mul := mul_le_mul_of_nonneg_left ((satisfiesAdaptedGrowthCondition_iff.mp hgc) n).2
    (show 0 ≤ L * (η (n + 2)) ^ 2 by positivity)
  rw [hr_eq, hn_eq] at hstep
  have hcomb : -adaMargin L m a η (n + 2) * ∫ s, ‖g (x (n + 2) s)‖ ^ 2 ∂μ +
      L * (η (n + 2)) ^ 2 * (δ * ∫ s, ‖g (x (n + 2) s)‖ ^ 2 ∂μ + σ_sq) =
      -(η (n + 2) * (1 - (1 + δ) * L * η (n + 2))) * ∫ s, ‖g (x (n + 2) s)‖ ^ 2 ∂μ +
        L * (η (n + 2)) ^ 2 * σ_sq := by rw [← hnet_eq, hn_eq]; ring
  linarith

/-- **Corollary 4 (`\label{cor:ADA-iADA-RMM}`, `main.tex` lines 524–529, 1407–1420):** constant
stepsize `1 / (L * (1 + δ))` and `adaScheduleWeight` achieve contraction rate `adaGrowthRate`. -/
theorem ada_cor_growth_rate {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ}
    {m L m0 δ σ_sq : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E}
    {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E} (hm : 0 < m) (hm0 : 0 ≤ m0) (hL : 0 < L)
    (hδ : 0 ≤ δ) (hsub : m < L * (1 + δ) ^ 2) (hσ : 0 ≤ σ_sq)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ x_star)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ)
    (hx_step : ∀ n s,
      let a := adaScheduleWeight (fun _ ↦ adaGrowthRate m L δ)
      x (n + 2) s = (adaWeightSum a (n + 1) / adaWeightSum a (n + 2)) • y (n + 1) s +
        (a (n + 2) / adaWeightSum a (n + 2)) • adaConjGrad m m0 a x0 (fun i ↦ x i s) (n + 2)
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (n + 1)))
    (hy_step : ∀ n s, y (n + 1) s = x (n + 1) s -
      (1 / (L * (1 + δ))) • (g (x (n + 1) s) + ε (n + 1) (x (n + 1) s) s)) (K : ℕ) :
    let η_c := 1 / (L * (1 + δ)); let a := adaScheduleWeight (fun _ ↦ adaGrowthRate m L δ)
    (∀ n, a (n + 2) / adaWeightSum a (n + 2) = adaGrowthRate m L δ ∧
      δ * adaNoiseSens L m a (fun _ ↦ η_c) (n + 2) - adaMargin L m a (fun _ ↦ η_c) (n + 2) = 0 ∧
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (n + 2) s ∂μ ≤
        (1 - adaGrowthRate m L δ) * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (n + 1) s ∂μ +
          σ_sq / (L * (1 + δ) ^ 2)) ∧
      ∫ s, (f (y (K + 1) s) - f x_star) ∂μ ≤
        (1 - adaGrowthRate m L δ) ^ K * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ +
          σ_sq / (L * (1 + δ) ^ 2 * adaGrowthRate m L δ) := by
  intro η_c a; have h1δ_pos : 0 < 1 + δ := by linarith
  have hden_pos : 0 < L * (1 + δ) ^ 2 := by positivity
  have hr_pos : 0 < adaGrowthRate m L δ := by
    rw [adaGrowthRate_apply]; exact Real.sqrt_pos.mpr (div_pos hm hden_pos)
  have hr_lt : adaGrowthRate m L δ < 1 := by
    rw [adaGrowthRate_apply]; conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hm.le hden_pos.le) ((div_lt_one hden_pos).mpr hsub)
  obtain ⟨ha1, -, ha_nn, hratio⟩ := adaSchedule_const_props hr_pos hr_lt
  have hcouple : ∀ n, (a (n + 2) / adaWeightSum a (n + 2)) ^ 2 = m * L * η_c ^ 2 := fun n ↦ by
    rw [hratio n, adaGrowthRate_apply, Real.sq_sqrt (div_nonneg hm.le hden_pos.le)]
    dsimp only [η_c]; field_simp [hL.ne', h1δ_pos.ne']
  have hstep_all : ∀ n, a (n + 2) / adaWeightSum a (n + 2) = adaGrowthRate m L δ ∧
      δ * adaNoiseSens L m a (fun _ ↦ η_c) (n + 2) - adaMargin L m a (fun _ ↦ η_c) (n + 2) = 0 ∧
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (n + 2) s ∂μ ≤
        (1 - adaGrowthRate m L δ) * ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (n + 1) s ∂μ +
          σ_sq / (L * (1 + δ) ^ 2) := fun n ↦ by
    obtain ⟨-, -, hnet⟩ := ada_coupled_margin_and_noise (η := fun _ ↦ η_c) hm δ (hcouple n)
    have h1 : 1 - (1 + δ) * L * η_c = 0 := by dsimp [η_c]; field_simp [hL.ne', h1δ_pos.ne']; ring
    have hraw := ada_growth_step_coupled (η := fun _ ↦ η_c) x_star x0 hm hm0 hf hsmooth hnoise
      hgc hx1_mem ha1 (ha_nn (n + 2)) (hcouple n) (by dsimp only [η_c]; positivity)
      (lift_hx_step hx_step (n + 2)) (lift_hy_step (η := fun _ ↦ η_c) hy_step (n + 2))
    have hrate_eq : Real.sqrt (m * L) * η_c = adaGrowthRate m L δ := by
      have hsq_eq : (Real.sqrt (m * L) * η_c) ^ 2 = (adaGrowthRate m L δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), adaGrowthRate_apply,
          Real.sq_sqrt (div_nonneg hm.le hden_pos.le)]
        dsimp only [η_c]; field_simp [hL.ne', h1δ_pos.ne']
      have hnn1 : 0 ≤ Real.sqrt (m * L) * η_c := by dsimp only [η_c]; positivity
      nlinarith [sq_abs (Real.sqrt (m * L) * η_c), sq_abs (adaGrowthRate m L δ)]
    have hvar_eq : L * η_c ^ 2 * σ_sq = σ_sq / (L * (1 + δ) ^ 2) := by
      dsimp only [η_c]; field_simp [hL.ne', h1δ_pos.ne']
    rw [hrate_eq, h1, mul_zero, zero_mul, sub_zero, hvar_eq] at hraw
    exact ⟨hratio n, by rw [h1, mul_zero] at hnet; linarith, hraw⟩
  have he_unroll := rec_const_rate_bound_zero (e := fun j ↦
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (j + 1) s ∂μ)
    hr_pos hr_lt.le (div_nonneg hσ hden_pos.le) (k := K) fun j _ ↦ (hstep_all j).2.2
  rw [div_div] at he_unroll
  exact ⟨hstep_all, ((integral_sub_le_adaStochGap (x_star := x_star) (η := fun _ ↦ η_c)
    (k := K + 1) (by omega) hm hm0 hf hsmooth hmin hnoise hx1_mem ha1 (ha_nn (K + 1))
    (lift_hx_step hx_step (K + 1))
    (lift_hy_step (η := fun _ ↦ η_c) hy_step (K + 1))).2.2.1).trans he_unroll⟩
end StochasticGrowth

section Witness
private lemma bool_eq_ind_add {E : Type*} [AddCommMonoid E] (h : Bool → E) :
    h = ({true} : Set Bool).indicator (fun _ ↦ h true) +
      ({false} : Set Bool).indicator (fun _ ↦ h false) := by ext b; cases b <;> simp
private lemma stronglyMeasurable_top_bool_aux {E : Type*} [NormedAddCommGroup E] (h : Bool → E) :
    StronglyMeasurable[⊤] h := by
  have ht : MeasurableSet[⊤] ({true} : Set Bool) := trivial
  have hf : MeasurableSet[⊤] ({false} : Set Bool) := trivial
  exact bool_eq_ind_add h ▸ (stronglyMeasurable_const.indicator ht).add
    (stronglyMeasurable_const.indicator hf)
private lemma memLp_two_bool_aux {E : Type*} [NormedAddCommGroup E]
    (μ : @Measure Bool ⊤) [IsFiniteMeasure μ] (h : Bool → E) : MemLp h 2 μ := by
  let : MeasurableSpace Bool := ⊤; have ht : MeasurableSet ({true} : Set Bool) := trivial
  have hf : MeasurableSet ({false} : Set Bool) := trivial
  exact bool_eq_ind_add h ▸ ((memLp_const (h true)).indicator ht.nullMeasurableSet).add
    ((memLp_const (h false)).indicator hf.nullMeasurableSet)
private lemma integral_rademacher_bool_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : Bool → F) :
    ∫ b, h b ∂((2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)) =
      (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]; simp

/-- Non-vacuity witness on any nontrivial real Hilbert space `E` instantiating
`ada_hasRobustConvergence` under `IsFilteredZeroMeanNoise` and `SatisfiesAdaptedGrowthCondition`. -/
theorem exists_nontrivial_ada_robust {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (x y : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      let a := adaScheduleWeight (fun _ ↦ adaGrowthRate 1 1 3); let η : ℕ → ℝ := fun _ ↦ 1 / 4
      0 < ∫ b, ‖x 1 b‖ ^ 2 ∂μ ∧ 0 < ∫ b, ‖ε 2 (x 2 b) b‖ ^ 2 ∂μ ∧
      IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)) ∧
      SatisfiesAdaptedGrowthCondition μ (adaQuadRegGrad 1 0) (fun n ↦ x (n + 2))
        (fun n ↦ ε (n + 2)) 3 (∫ b, ‖ε 2 (x 2 b) b‖ ^ 2 ∂μ) ∧
      HasRobustConvergence μ (adaShiftFiltration 𝒢 1) (adaQuadRegGrad 1 0)
        (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2))
        (fun n ↦ adaStochGap 1 0 (adaQuadReg 1 0) (adaQuadRegGrad 1 0) a 0 0 x y ε (n + 1))
        (fun n ↦ a (n + 2) / adaWeightSum a (n + 2))
        (fun n ↦ adaMargin 1 1 a η (n + 2)) (fun n ↦ adaNoiseSens 1 1 a η (n + 2)) := by
  let : MeasurableSpace Bool := ⊤; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hprob : IsProbabilityMeasure μ := ⟨(show μ univ = 2 * 2⁻¹ by simp [μ, ← two_mul]).trans
    (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k ≤ 1 then ⊥ else ⊤, le' := fun _ ↦ le_top
      mono' := fun _ _ _ ↦ by dsimp; split_ifs <;> first | exact le_rfl | exact bot_le | omega }
  let g : E → E := adaQuadRegGrad 1 0; let η : ℕ → ℝ := fun _ ↦ 1 / 4
  let a : ℕ → ℝ := adaScheduleWeight (fun _ ↦ adaGrowthRate 1 1 3)
  let ε : ℕ → E → Bool → E := fun k _ b ↦ if k = 2 then (if b then v₀ else -v₀) else 0
  let stepFn : ℕ → (E × E × E × E) → Bool → (E × E × E × E)
    | 0, _, b => (v₀, v₀ - η 1 • (g v₀ + ε 1 v₀ b), -(a 1 • (g v₀ + ε 1 v₀ b)), (a 1 * 1) • v₀)
    | j + 1, s, b =>
      let k' := j + 2; let xk := (adaWeightSum a k' * adaModulus 1 0 a k' - (a k') ^ 2 * 1)⁻¹ •
        ((adaWeightSum a (j + 1) * adaModulus 1 0 a k') • s.2.1 +
          a k' • (s.2.2.1 + s.2.2.2 + (0 : ℝ) • (0 : E)))
      (xk, xk - η k' • (g xk + ε k' xk b), s.2.2.1 - a k' • (g xk + ε k' xk b),
        s.2.2.2 + (a k' * 1) • xk)
  let st : ℕ → Bool → E × E × E × E := fun k b ↦ Nat.rec (0, 0, 0, 0) (fun j p ↦ stepFn j p b) k
  let x : ℕ → Bool → E := fun k b ↦ (st k b).1; let y : ℕ → Bool → E := fun k b ↦ (st k b).2.1
  have hrate_val : adaGrowthRate 1 1 3 = 1 / 4 := by
    rw [adaGrowthRate_apply, show (1 : ℝ) / (1 * (1 + 3) ^ 2) = (1 / 4) ^ 2 by norm_num]; simp
  obtain ⟨ha1, ha_pos2, ha_nn, hrat⟩ := adaSchedule_const_props
    (r := adaGrowthRate 1 1 3) (by rw [hrate_val]; norm_num) (by rw [hrate_val]; norm_num)
  have hst_inv : ∀ k b,
      (st k b).2.2.1 = adaDualPoint a g (fun i ↦ x i b) (fun i ↦ ε i (x i b) b) k ∧
      (st k b).2.2.2 = ∑ i ∈ Finset.Icc 1 k, (a i * 1) • x i b := fun k b ↦ by
    induction k with
    | zero => simp [st, adaDualPoint_zero]
    | succ k ih => cases k with
      | zero => simp [st, stepFn, x, adaDualPoint_def]
      | succ j =>
        refine ⟨by rw [adaDualPoint_eq_sub_of_one_le a g _ _ (by omega),
          show j + 1 + 1 - 1 = j + 1 by omega, ← ih.1], ?_⟩
        conv_rhs => rw [show j + 1 + 1 = (j + 1) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega), ← ih.2]
  have hx1_const : x 1 = fun _ ↦ v₀ := rfl; have hv_pos := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  have hx2_eq : x 2 = fun _ ↦ x 2 true := funext fun b ↦ by cases b <;> rfl
  have hx1_pos : 0 < ∫ b, ‖x 1 b‖ ^ 2 ∂μ := by
    rw [hx1_const, integral_rademacher_bool_aux]
    change 0 < (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖v₀‖ ^ 2); linarith
  have hε2_pos : 0 < ∫ b, ‖ε 2 (x 2 b) b‖ ^ 2 ∂μ := by
    rw [integral_rademacher_bool_aux]
    change 0 < (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖-v₀‖ ^ 2); rw [norm_neg]; linarith
  have hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)) := by
    rw [isFilteredZeroMeanNoise_iff]; intro j; rcases j with _ | _ | j''
    · refine ⟨hx1_const ▸ stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change μ[(0 : Bool → E) | 𝒢 0] =ᵐ[μ] 0; rw [condExp_zero]
    · refine ⟨hx2_eq ▸ stronglyMeasurable_const, stronglyMeasurable_top_bool_aux _,
        memLp_two_bool_aux μ _, ?_⟩
      change μ[fun b : Bool ↦ if b then v₀ else -v₀ | ⊥] =ᵐ[μ] 0; rw [condExp_bot]
      rw [integral_rademacher_bool_aux]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_neg_cancel, smul_zero]; rfl
    · refine ⟨(show 𝒢 (j'' + 2) = ⊤ by simp [𝒢]) ▸ stronglyMeasurable_top_bool_aux _,
        stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change μ[(0 : Bool → E) | 𝒢 (j'' + 2)] =ᵐ[μ] 0; rw [condExp_zero]
  have hgc : SatisfiesAdaptedGrowthCondition μ g (fun n ↦ x (n + 2)) (fun n ↦ ε (n + 2)) 3
      (∫ b, ‖ε 2 (x 2 b) b‖ ^ 2 ∂μ) := satisfiesAdaptedGrowthCondition_iff.mpr fun n ↦ by
    refine ⟨(memLp_two_bool_aux μ _).integrable_norm_pow two_ne_zero, ?_⟩
    have hg_nn : 0 ≤ ∫ b, ‖g (x (n + 2) b)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rcases n with _ | n'
    · linarith
    · rw [show (fun b ↦ ‖ε (n' + 1 + 2) (x (n' + 1 + 2) b) b‖ ^ 2) = 0 by ext b; simp [ε],
        Pi.zero_def, integral_zero]; linarith
  have hmin0 : IsMinOn (adaQuadReg 1 0) Set.univ (0 : E) := isMinOn_iff.mpr fun u _ ↦ by
    simp only [adaQuadReg_apply, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  have hmargin_pos : ∀ n, 0 < adaMargin 1 1 a η (n + 2) := fun n ↦ by
    rw [(ada_coupled_margin_and_noise zero_lt_one 0 (by rw [hrat n, hrate_val]; norm_num)).2.1]
    dsimp only [η]; norm_num
  have hx_step : ∀ n b,
      x (n + 2) b = (adaWeightSum a (n + 1) / adaWeightSum a (n + 2)) • y (n + 1) b +
        (a (n + 2) / adaWeightSum a (n + 2)) • adaConjGrad 1 0 a 0 (fun i ↦ x i b) (n + 2)
          (adaDualPoint a g (fun i ↦ x i b) (fun i ↦ ε i (x i b) b) (n + 1)) := fun n b ↦ by
    obtain ⟨hA, hM, hD⟩ := ada_weights_pos_aux (m := 1) (m0 := 0) (k := n + 2)
      zero_lt_one le_rfl ha1 (ha_nn (n + 2))
    have hk1 : n + 2 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hk2 : n + 2 ∈ Finset.Icc 2 (n + 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    refine (ada_implicit_step_iff (x0 := (0 : E)) (x := fun i ↦ x i b) (y := fun i ↦ y i b)
      (z := fun i ↦ adaDualPoint a g (fun l ↦ x l b) (fun l ↦ ε l (x l b) b) i)
      (k := n + 2) (by omega) (hA (n + 2) hk1).ne' (hM (n + 2) hk1).ne' (hD (n + 2) hk2).ne').mpr ?_
    obtain ⟨hz, hS⟩ := hst_inv (n + 1) b; change (stepFn (n + 1) (st (n + 1) b) b).1 = _
    rw [adaExplicitStep_def, show n + 2 - 1 = n + 1 by omega]; dsimp only [stepFn, y]; rw [hz, hS]
  exact ⟨μ, hprob, 𝒢, x, y, ε, hx1_pos, hε2_pos, hnoise, hgc,
    ada_hasRobustConvergence (μ := μ) (𝒢 := 𝒢) (m := 1) (L := 1) (m0 := 0) (x_star := (0 : E))
      (x0 := (0 : E)) zero_lt_one le_rfl (strongConvexOn_adaQuadReg 1 0)
      (hasLipschitzGrad_adaQuadReg zero_le_one 0) hmin0 hnoise
      (memLp_two_bool_aux μ (x 1)) ha1 ha_pos2 hmargin_pos hx_step (fun n _ ↦ by cases n <;> rfl)⟩
end Witness
end AdaGrowthCondition
end Papers.arxiv_2006_06782
end
