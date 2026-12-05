module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086, https://arxiv.org/abs/2011.15086. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15086.Defs
public import PaperLib.Probability.Martingale.BurkholderLower.TwoSided

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Martingale Error Analysis and `σ = 1` Estimate for Randomised Trapezoidal Quadrature

This module formalizes the probabilistic foundations, unbiasedness, discrete-time martingale
decomposition, Burkholder–Davis–Gundy reduction, and $\sigma = 1$ quadratic-sum estimate in
Section 3.2 (`\label{sec:rtr}`, Theorem `\label{thm:random_trap}`) of Yue Wu, *A randomised
trapezoidal quadrature* (`arXiv:2011.15086v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15086.integral_eval_uniform`, `integral_eval_one_sub_uniform`:
  pushforward expectation identities along $\tau_i \sim \mathcal{U}(0, 1)$ on $[t_i, t_{i+1}]$.
* `Papers.arxiv_2011_15086.randomisedTrapezoidal_memLp`, `randomisedTrapezoidal_unbiased`,
  `stepRandomisedTrapezoidal_unbiased`: $L^p(\Omega; \mathbb{R}^d)$ integrability and
  unbiasedness $\mathbb{E}[RQ_h^{\tau,n}[g]] = I^n[g]$.
* `Papers.arxiv_2011_15086.rtqIncrement`, `rtqStoppedError`, `rtqFiltration`,
  `martingale_rtqStoppedError`: martingale structure of the stopped quadrature error process
  $E^{\min(n,N)} = I^{\min(n,N)}[g] - RQ_h^{\tau,\min(n,N)}[g]$ with respect to the natural
  filtration $\mathcal{F}_n = \sigma(\tau_0, \ldots, \tau_{\min(n,N)-1})$.
* `Papers.arxiv_2011_15086.rtqStoppedError_bdg_bound`, `rtq_sigma_one_sum_bound`:
  discrete-time BDG maximal estimate and quadratic-sum bound in the $\sigma = 1$ regime.

## Source correspondence

* Pushforward expectation identities (`main_v3.tex`, Section 3.2): `integral_eval_uniform`,
  `integral_eval_one_sub_uniform`.
* Unbiasedness and $L^p$ membership (`main_v3.tex`, Theorem `\label{thm:random_trap}`):
  `randomisedTrapezoidal_memLp`, `randomisedTrapezoidal_unbiased`,
  `stepRandomisedTrapezoidal_unbiased`.
* Error martingale `\label{eqn:error term}` and BDG step `\label{eqn:bdg}`, `\label{eqn:bdgafter}`:
  `rtqIncrement`, `rtqStoppedError`, `rtqFiltration`, `martingale_rtqStoppedError`,
  `rtqStoppedError_bdg_bound`.
* Regime bounds `\label{eqn:bound_p2}` and `\label{eqn:bound_plarger2}` ($\sigma = 1$):
  `discrete_holder_subinterval_bound`, `norm_rtqIncrement_le_sigma_one`, `rtq_sigma_one_sum_bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2011_15086

/-! ### Pushforward expectation identities along `τ_i ~ U(0, 1)` -/

section Pushforward

/-- Restricting an i.i.d. uniform family on `Fin N` to `Fin n` for `n ≤ N`. -/
theorem IsIIDUniformUnit.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N n : ℕ}
    {τ : ℕ → Ω → ℝ} (hτ : IsIIDUniformUnit P N τ) (hn : n ≤ N) :
    IsIIDUniformUnit P n τ := by
  refine ⟨fun i hi ↦ hτ.measurable (lt_of_lt_of_le hi hn),
    fun i hi ↦ hτ.map_eq (lt_of_lt_of_le hi hn), ?_⟩
  let emb : Fin n → Fin N := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hn⟩
  have hemb : Function.Injective emb := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  simpa [emb] using hτ.iIndepFun.precomp hemb

private theorem continuousOn_grid_affine {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    {N i : ℕ} (hT : 0 ≤ T) (hN : N ≠ 0) (hi : i < N) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun r : ℝ ↦ g (gridNode T N i + r * gridStep T N)) (Set.Icc 0 1) :=
  hg.comp (by fun_prop) fun _ hr ↦ gridNode_add_step_mul_mem_Icc_interval hT hN hi hr

private theorem continuousOn_grid_one_sub_affine {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {N i : ℕ} (hT : 0 ≤ T) (hN : N ≠ 0) (hi : i < N)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun r : ℝ ↦ g (gridNode T N i + (1 - r) * gridStep T N)) (Set.Icc 0 1) :=
  hg.comp (by fun_prop) fun _ hr ↦
    gridNode_add_step_mul_mem_Icc_interval hT hN hi ⟨by linarith [hr.2], by linarith [hr.1]⟩

private theorem aestronglyMeasurable_uniform01_of_continuousOn_Icc {E : Type*}
    [NormedAddCommGroup E] {φ : ℝ → E} (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    AEStronglyMeasurable φ (TauCeti.Probability.uniformMeasure 0 1) := by
  have h01 : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
  rw [h01]
  exact (hφ.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

private theorem integrable_uniform01_of_continuousOn_Icc {E : Type*}
    [NormedAddCommGroup E] {φ : ℝ → E} (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    Integrable φ (TauCeti.Probability.uniformMeasure 0 1) :=
  TauCeti.Probability.integrable_uniformMeasure
    (hφ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- Pushforward expectation identity $\mathbb{E}[g(t_i + \tau_i h)] = h^{-1} \int_{t_i}^{t_{i+1}}
g(t)\,dt$ for $\tau_i \sim \mathcal{U}(0, 1)$. -/
theorem integral_eval_uniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hi : i < N) :
    ∫ ω, g (gridNode T N i + τ i ω * gridStep T N) ∂P =
      (gridStep T N)⁻¹ • ∫ t in gridNode T N i..gridNode T N (i + 1), g t := by
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hi)
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ g (gridNode T N i + r * gridStep T N)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    continuousOn_grid_affine hreg.T_pos.le hN hi hreg.continuousOn
  have hφ_meas : AEStronglyMeasurable φ (Measure.map (τ i) P) := by
    rw [hτ.map_eq hi]; exact aestronglyMeasurable_uniform01_of_continuousOn_Icc hφ_cont
  have hmap : ∫ ω, φ (τ i ω) ∂P = ∫ r, φ r ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    rw [← MeasureTheory.integral_map (hτ.measurable hi).aemeasurable hφ_meas, hτ.map_eq hi]
  have hsub : ∫ r in (0 : ℝ)..1, g (gridNode T N i + gridStep T N * r) =
      (gridStep T N)⁻¹ • ∫ t in gridNode T N i..gridNode T N (i + 1), g t := by
    rw [intervalIntegral.integral_comp_add_mul g hh.ne' (gridNode T N i)]
    have h0 : gridNode T N i + gridStep T N * 0 = gridNode T N i := by ring
    have h1 : gridNode T N i + gridStep T N * 1 = gridNode T N (i + 1) := by
      have := gridNode_succ_sub T N i; linarith
    rw [h0, h1]
  calc ∫ ω, g (gridNode T N i + τ i ω * gridStep T N) ∂P = ∫ ω, φ (τ i ω) ∂P := rfl
    _ = ∫ r, φ r ∂(TauCeti.Probability.uniformMeasure 0 1) := hmap
    _ = (1 - 0 : ℝ)⁻¹ • ∫ r in (0 : ℝ)..1, φ r :=
        TauCeti.Probability.integral_uniformMeasure zero_le_one φ
    _ = ∫ r in (0 : ℝ)..1, g (gridNode T N i + gridStep T N * r) := by
        simp only [sub_zero, inv_one, one_smul, φ, mul_comm _ (gridStep T N)]
    _ = (gridStep T N)⁻¹ • ∫ t in gridNode T N i..gridNode T N (i + 1), g t := hsub

/-- Pushforward expectation identity $\mathbb{E}[g(t_i + (1 - \tau_i) h)] = h^{-1}
\int_{t_i}^{t_{i+1}} g(t)\,dt$ for $\tau_i \sim \mathcal{U}(0, 1)$. -/
theorem integral_eval_one_sub_uniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hi : i < N) :
    ∫ ω, g (gridNode T N i + (1 - τ i ω) * gridStep T N) ∂P =
      (gridStep T N)⁻¹ • ∫ t in gridNode T N i..gridNode T N (i + 1), g t := by
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ g (gridNode T N i + (1 - r) * gridStep T N)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    continuousOn_grid_one_sub_affine hreg.T_pos.le hN hi hreg.continuousOn
  have hψ_meas : AEStronglyMeasurable ψ (Measure.map (τ i) P) := by
    rw [hτ.map_eq hi]; exact aestronglyMeasurable_uniform01_of_continuousOn_Icc hψ_cont
  have hmap : ∫ ω, ψ (τ i ω) ∂P = ∫ r, ψ r ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    rw [← MeasureTheory.integral_map (hτ.measurable hi).aemeasurable hψ_meas, hτ.map_eq hi]
  have hflip : ∫ r in (0 : ℝ)..1, ψ r =
      ∫ r in (0 : ℝ)..1, g (gridNode T N i + r * gridStep T N) := by
    simpa [ψ] using intervalIntegral.integral_comp_sub_left
      (fun r ↦ g (gridNode T N i + r * gridStep T N)) (1 : ℝ) (a := 0) (b := 1)
  have hflip_eval : ∫ r in (0 : ℝ)..1, ψ r =
      ∫ ω, g (gridNode T N i + τ i ω * gridStep T N) ∂P := by
    have hτ_eval := integral_eval_uniform hreg hτ hi
    have hN' : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ g (gridNode T N i + r * gridStep T N)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      continuousOn_grid_affine hreg.T_pos.le hN' hi hreg.continuousOn
    have hφ_meas : AEStronglyMeasurable φ (Measure.map (τ i) P) := by
      rw [hτ.map_eq hi]; exact aestronglyMeasurable_uniform01_of_continuousOn_Icc hφ_cont
    have hmap' : ∫ ω, φ (τ i ω) ∂P = ∫ r in (0 : ℝ)..1, φ r := by
      rw [← MeasureTheory.integral_map (hτ.measurable hi).aemeasurable hφ_meas, hτ.map_eq hi,
        TauCeti.Probability.integral_uniformMeasure zero_le_one φ]
      simp
    exact hflip.trans hmap'.symm
  calc ∫ ω, g (gridNode T N i + (1 - τ i ω) * gridStep T N) ∂P = ∫ ω, ψ (τ i ω) ∂P := rfl
    _ = ∫ r, ψ r ∂(TauCeti.Probability.uniformMeasure 0 1) := hmap
    _ = ∫ r in (0 : ℝ)..1, ψ r := by
        rw [TauCeti.Probability.integral_uniformMeasure zero_le_one ψ]; simp
    _ = ∫ ω, g (gridNode T N i + τ i ω * gridStep T N) ∂P := hflip_eval
    _ = (gridStep T N)⁻¹ • ∫ t in gridNode T N i..gridNode T N (i + 1), g t :=
        integral_eval_uniform hreg hτ hi

end Pushforward

/-! ### `L^p` integrability and unbiasedness of `RQ_h^{τ,n}[g]` -/

section Unbiased

/-- Bochner integrability of $\omega \mapsto g(t_i + \tau_i(\omega) h)$ for
$\tau_i \sim \mathcal{U}(0, 1)$. -/
theorem integrable_eval_uniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hi : i < N) :
    Integrable (fun ω ↦ g (gridNode T N i + τ i ω * gridStep T N)) P := by
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ g (gridNode T N i + r * gridStep T N)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    continuousOn_grid_affine hreg.T_pos.le hN hi hreg.continuousOn
  have hφ_int : Integrable φ (Measure.map (τ i) P) := by
    rw [hτ.map_eq hi]; exact integrable_uniform01_of_continuousOn_Icc hφ_cont
  exact (integrable_map_measure hφ_int.aestronglyMeasurable (hτ.measurable hi).aemeasurable).mp
    hφ_int

/-- Bochner integrability of $\omega \mapsto g(t_i + (1 - \tau_i(\omega)) h)$ for
$\tau_i \sim \mathcal{U}(0, 1)$. -/
theorem integrable_eval_one_sub_uniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ}
    {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ)
    (hi : i < N) :
    Integrable (fun ω ↦ g (gridNode T N i + (1 - τ i ω) * gridStep T N)) P := by
  have hN : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ g (gridNode T N i + (1 - r) * gridStep T N)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    continuousOn_grid_one_sub_affine hreg.T_pos.le hN hi hreg.continuousOn
  have hψ_int : Integrable ψ (Measure.map (τ i) P) := by
    rw [hτ.map_eq hi]; exact integrable_uniform01_of_continuousOn_Icc hψ_cont
  exact (integrable_map_measure hψ_int.aestronglyMeasurable (hτ.measurable hi).aemeasurable).mp
    hψ_int

/-- For every $n \le N$, the randomised trapezoidal estimator $RQ_h^{\tau,n}[g]$ belongs to
$L^p(\Omega; \mathbb{R}^d)$. -/
theorem randomisedTrapezoidal_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N n : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hn : n ≤ N) :
    MemLp (randomisedTrapezoidal g T N τ n) (ENNReal.ofReal p) P := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hreg.continuousOn
  have hterm : ∀ i < N, MemLp (fun ω ↦ g (gridNode T N i + τ i ω * gridStep T N) +
      g (gridNode T N i + (1 - τ i ω) * gridStep T N)) (ENNReal.ofReal p) P := by
    intro i hi
    have hN : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
    have h1 := integrable_eval_uniform hreg hτ hi
    have h2 := integrable_eval_one_sub_uniform hreg hτ hi
    refine MemLp.of_bound (h1.add h2).aestronglyMeasurable (M + M) ?_
    filter_upwards [hτ.ae_mem_Icc hi, hτ.ae_one_sub_mem_Icc hi] with ω hω1 hω2
    have hm1 := hM _ (gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN hi hω1)
    have hm2 := hM _ (gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN hi hω2)
    exact (norm_add_le _ _).trans (add_le_add hm1 hm2)
  have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range n,
      (g (gridNode T N i + τ i ω * gridStep T N) +
        g (gridNode T N i + (1 - τ i ω) * gridStep T N))) (ENNReal.ofReal p) P :=
    memLp_finsetSum _ fun i hi ↦ hterm i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
  have hsmul := hsum.const_smul (gridStep T N / 2)
  convert hsmul using 1
  funext ω
  simp [randomisedTrapezoidal_apply]

/-- Unbiasedness $\mathbb{E}[RQ_h^{\tau,n}[g]] = I^n[g]$ for all $n \le N$. -/
theorem randomisedTrapezoidal_unbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N n : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hn : n ≤ N) :
    ∫ ω, randomisedTrapezoidal g T N τ n ω ∂P = partialIntegral g T N n := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hn
    have hN : N ≠ 0 := (Nat.zero_lt_of_lt hkN).ne'
    have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hkN)
    have h1 := integrable_eval_uniform hreg hτ hkN
    have h2 := integrable_eval_one_sub_uniform hreg hτ hkN
    have hprev_int : Integrable (randomisedTrapezoidal g T N τ k) P :=
      (randomisedTrapezoidal_memLp hreg hτ hkN.le).integrable
        (ENNReal.one_le_ofReal.mpr (by linarith [hreg.two_le_p]))
    have h_int1 : IntervalIntegrable g volume 0 (gridNode T N k) :=
      (hreg.continuousOn.mono (Set.Icc_subset_Icc_right
        (gridNode_mem_Icc hreg.T_pos.le hN hkN.le).2)).intervalIntegrable_of_Icc
        (gridNode_mem_Icc hreg.T_pos.le hN hkN.le).1
    have h_int2 : IntervalIntegrable g volume (gridNode T N k) (gridNode T N (k + 1)) :=
      (hreg.continuousOn.mono (Set.Icc_subset_Icc
        (gridNode_mem_Icc hreg.T_pos.le hN hkN.le).1
        (gridNode_mem_Icc hreg.T_pos.le hN hn).2)).intervalIntegrable_of_Icc
        (gridNode_le_succ hreg.T_pos.le N k)
    have hstep_eval :
        ∫ ω, (gridStep T N / 2) •
          (g (gridNode T N k + τ k ω * gridStep T N) +
            g (gridNode T N k + (1 - τ k ω) * gridStep T N)) ∂P =
        ∫ t in gridNode T N k..gridNode T N (k + 1), g t := by
      rw [MeasureTheory.integral_smul, MeasureTheory.integral_add h1 h2,
        integral_eval_uniform hreg hτ hkN, integral_eval_one_sub_uniform hreg hτ hkN,
        ← two_smul ℝ, smul_smul, smul_smul]
      have hcoef : (gridStep T N / 2) * 2 * (gridStep T N)⁻¹ = 1 := by
        field_simp [hh.ne']
      rw [hcoef, one_smul]
    calc ∫ ω, randomisedTrapezoidal g T N τ (k + 1) ω ∂P =
          ∫ ω, (randomisedTrapezoidal g T N τ k ω +
            (gridStep T N / 2) • (g (gridNode T N k + τ k ω * gridStep T N) +
              g (gridNode T N k + (1 - τ k ω) * gridStep T N))) ∂P := by
            simp_rw [randomisedTrapezoidal_succ]
      _ = (∫ ω, randomisedTrapezoidal g T N τ k ω ∂P) +
            ∫ ω, (gridStep T N / 2) • (g (gridNode T N k + τ k ω * gridStep T N) +
              g (gridNode T N k + (1 - τ k ω) * gridStep T N)) ∂P :=
            MeasureTheory.integral_add hprev_int
              (Integrable.smul (gridStep T N / 2) (h1.add h2))
      _ = partialIntegral g T N k + ∫ t in gridNode T N k..gridNode T N (k + 1), g t := by
            rw [ih hkN.le, hstep_eval]
      _ = partialIntegral g T N (k + 1) := (partialIntegral_succ h_int1 h_int2).symm

/-- Step-parameterized unbiasedness $\mathbb{E}[RQ_h^{\tau,n}[g]] = \int_0^{nh} g(t)\,dt$
whenever $0 < h$ and $n h \le T$. -/
theorem stepRandomisedTrapezoidal_unbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p h : ℝ} {N n : ℕ}
    {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ)
    (hnN : n ≤ N) (hh : 0 < h) (hnh : (n : ℝ) * h ≤ T) :
    ∫ ω, stepRandomisedTrapezoidal g h τ n ω ∂P = stepPartialIntegral g h n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · have hT'0 : 0 < (n : ℝ) * h := mul_pos (Nat.cast_pos.mpr hn0) hh
    obtain ⟨hreg', _⟩ := hreg.restrict hT'0 hnh
    have hstep : gridStep ((n : ℝ) * h) n = h := by
      rw [gridStep_apply, mul_div_cancel_left₀ h (Nat.cast_ne_zero.mpr hn0.ne')]
    have hquad : stepRandomisedTrapezoidal g h τ n =
        randomisedTrapezoidal g ((n : ℝ) * h) n τ n := by
      ext ω; rw [randomisedTrapezoidal_eq_stepRandomisedTrapezoidal, hstep]
    have hpart : stepPartialIntegral g h n = partialIntegral g ((n : ℝ) * h) n n := by
      rw [partialIntegral_eq_stepPartialIntegral, hstep]
    rw [hquad, hpart]
    exact randomisedTrapezoidal_unbiased hreg' (hτ.mono hnN) le_rfl

end Unbiased

/-! ### Martingale structure of the stopped error process `E^{min(n, N)}` -/

section MartingaleError

/-- The $i$-th subinterval quadrature error increment
$\xi_i(\omega) = \int_{t_i}^{t_{i+1}} g(t)\,dt - \frac{h}{2}(g(t_i + \tau_i(\omega) h) +
g(t_i + (1 - \tau_i(\omega)) h))$. -/
@[expose] def rtqIncrement {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
    (gridStep T N / 2) •
      (g (gridNode T N i + τ i ω * gridStep T N) +
        g (gridNode T N i + (1 - τ i ω) * gridStep T N))

theorem rtqIncrement_def {d : ℕ} {Ω : Type*} :
    rtqIncrement (d := d) (Ω := Ω) =
      fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) ↦
        (∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
          (gridStep T N / 2) •
            (g (gridNode T N i + τ i ω * gridStep T N) +
              g (gridNode T N i + (1 - τ i ω) * gridStep T N)) := rfl

theorem rtqIncrement_apply {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    rtqIncrement g T N τ i ω =
      (∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
        (gridStep T N / 2) •
          (g (gridNode T N i + τ i ω * gridStep T N) +
            g (gridNode T N i + (1 - τ i ω) * gridStep T N)) := rfl

/-- The stopped quadrature error process
$E^{\min(n, N)}(\omega) = I^{\min(n, N)}[g] - RQ_h^{\tau, \min(n, N)}[g](\omega)$. -/
@[expose] def rtqStoppedError {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  partialIntegral g T N (min n N) - randomisedTrapezoidal g T N τ (min n N) ω

theorem rtqStoppedError_def {d : ℕ} {Ω : Type*} :
    rtqStoppedError (d := d) (Ω := Ω) =
      fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) ↦
        partialIntegral g T N (min n N) - randomisedTrapezoidal g T N τ (min n N) ω := rfl

theorem rtqStoppedError_apply {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rtqStoppedError g T N τ n ω =
      partialIntegral g T N (min n N) - randomisedTrapezoidal g T N τ (min n N) ω := rfl

@[simp] theorem rtqStoppedError_zero {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (ω : Ω) :
    rtqStoppedError g T N τ 0 ω = 0 := by
  simp [rtqStoppedError_apply]

/-- Decomposition of the stopped error process into independent subinterval increments
(`main_v3.tex`). -/
theorem rtqStoppedError_eq_sum {d : ℕ} {Ω : Type*} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Set.Icc 0 T)) (N : ℕ) (τ : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    rtqStoppedError g T N τ n ω = ∑ i ∈ Finset.range (min n N), rtqIncrement g T N τ i ω := by
  have hm : min n N ≤ N := min_le_right n N
  have hN : N ≠ 0 ∨ min n N = 0 := by
    rcases eq_or_ne N 0 with rfl | hN
    · exact Or.inr (by simp)
    · exact Or.inl hN
  suffices ∀ m ≤ N, partialIntegral g T N m - randomisedTrapezoidal g T N τ m ω =
      ∑ i ∈ Finset.range m, rtqIncrement g T N τ i ω from this (min n N) hm
  intro m hmN
  induction m with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hmN
    have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hkN).ne'
    have h_int1 : IntervalIntegrable g volume 0 (gridNode T N k) :=
      (hg.mono (Set.Icc_subset_Icc_right
        (gridNode_mem_Icc hT hN0 hkN.le).2)).intervalIntegrable_of_Icc
        (gridNode_mem_Icc hT hN0 hkN.le).1
    have h_int2 : IntervalIntegrable g volume (gridNode T N k) (gridNode T N (k + 1)) :=
      (hg.mono (Set.Icc_subset_Icc (gridNode_mem_Icc hT hN0 hkN.le).1
        (gridNode_mem_Icc hT hN0 hmN).2)).intervalIntegrable_of_Icc (gridNode_le_succ hT N k)
    rw [partialIntegral_succ h_int1 h_int2, randomisedTrapezoidal_succ, Finset.sum_range_succ,
      ← ih hkN.le, rtqIncrement_apply]
    abel

/-- Quadratic variation $[E]_N(\omega) = \sum_{i=0}^{N-1} \|\xi_i(\omega)\|^2$. -/
theorem quadraticVariation_rtqStoppedError {d : ℕ} {Ω : Type*}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Set.Icc 0 T))
    (N : ℕ) (τ : ℕ → Ω → ℝ) (ω : Ω) :
    quadraticVariation (rtqStoppedError g T N τ) N ω =
      ∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2 := by
  rw [quadraticVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [rtqStoppedError_eq_sum hT hg N τ (k + 1) ω, rtqStoppedError_eq_sum hT hg N τ k ω,
    min_eq_left hkN.le, min_eq_left (Nat.succ_le_of_lt hkN), Finset.sum_range_succ,
    add_sub_cancel_left]

/-- Each subinterval quadrature error increment has mean zero: $\mathbb{E}[\xi_i] = 0$. -/
theorem integral_rtqIncrement_eq_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hi : i < N) :
    ∫ ω, rtqIncrement g T N τ i ω ∂P = 0 := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hi)
  have h1 := integrable_eval_uniform hreg hτ hi
  have h2 := integrable_eval_one_sub_uniform hreg hτ hi
  have hsub_int : Integrable (fun ω ↦ (gridStep T N / 2) •
      (g (gridNode T N i + τ i ω * gridStep T N) +
        g (gridNode T N i + (1 - τ i ω) * gridStep T N))) P :=
    Integrable.smul (gridStep T N / 2) (h1.add h2)
  simp only [rtqIncrement_apply]
  rw [MeasureTheory.integral_sub (integrable_const _) hsub_int,
    MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_smul,
    MeasureTheory.integral_add h1 h2, integral_eval_uniform hreg hτ hi,
    integral_eval_one_sub_uniform hreg hτ hi, ← two_smul ℝ, smul_smul, smul_smul]
  have hcoef : (gridStep T N / 2) * 2 * (gridStep T N)⁻¹ = 1 := by field_simp [hh.ne']
  rw [hcoef, one_smul, sub_self]

/-- The natural filtration $\mathcal{F}_n = \sigma(\tau_i : i < \min(n, N))$ generated by the
first $\min(n, N)$ uniform random variables. -/
def rtqFiltration {Ω : Type*} [m0 : MeasurableSpace Ω] (N : ℕ) (τ : ℕ → Ω → ℝ)
    (hτ_meas : ∀ i < N, Measurable (τ i)) : Filtration ℕ m0 where
  seq n := ⨆ (i : ℕ) (_ : i < min n N), MeasurableSpace.comap (τ i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ lt_of_lt_of_le hi (min_le_min_right N hmn)
  le' n := iSup₂_le fun i hi ↦ (hτ_meas i (lt_of_lt_of_le hi (min_le_right n N))).comap_le

/-- The stopped error process $(E^{\min(n, N)})_{n \in \mathbb{N}}$ is an
$\mathbb{R}^d$-valued martingale with respect to the natural filtration `rtqFiltration`. -/
theorem martingale_rtqStoppedError {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} (hg : Continuous g)
    {T σ p : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p)
    (hτ : IsIIDUniformUnit P N τ) :
    Martingale (rtqStoppedError g T N τ)
      (rtqFiltration N τ (fun _ hi ↦ hτ.measurable hi)) P := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  let ℱ := rtqFiltration N τ (fun _ hi ↦ hτ.measurable hi)
  have hξ_comap : ∀ i < N,
      StronglyMeasurable[MeasurableSpace.comap (τ i) inferInstance] (rtqIncrement g T N τ i) := by
    intro i _
    let f : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
      (∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
        (gridStep T N / 2) •
          (g (gridNode T N i + r * gridStep T N) +
            g (gridNode T N i + (1 - r) * gridStep T N))
    have hf : Continuous f := by
      dsimp only [f]
      fun_prop
    exact hf.stronglyMeasurable.comp_measurable (comap_measurable (τ i))
  have hadp : StronglyAdapted ℱ (rtqStoppedError g T N τ) := fun n ↦ by
    rw [show rtqStoppedError g T N τ n =
        ∑ i ∈ Finset.range (min n N), rtqIncrement g T N τ i by
      funext ω; rw [Finset.sum_apply]
      exact rtqStoppedError_eq_sum hreg.T_pos.le hreg.continuousOn N τ n ω]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    have hi_min : i < min n N := Finset.mem_range.mp hi
    exact (hξ_comap i (lt_of_lt_of_le hi_min (min_le_right n N))).mono
      (le_iSup₂ (f := fun j (_ : j < min n N) ↦ MeasurableSpace.comap (τ j) inferInstance) i hi_min)
  have hξ_int : ∀ i < N, Integrable (rtqIncrement g T N τ i) P := fun i hi ↦
    (integrable_const _).sub
      (Integrable.smul (gridStep T N / 2)
        ((integrable_eval_uniform hreg hτ hi).add (integrable_eval_one_sub_uniform hreg hτ hi)))
  have hint : ∀ n, Integrable (rtqStoppedError g T N τ n) P := fun n ↦ by
    rw [show rtqStoppedError g T N τ n =
        ∑ i ∈ Finset.range (min n N), rtqIncrement g T N τ i by
      funext ω; rw [Finset.sum_apply]
      exact rtqStoppedError_eq_sum hreg.T_pos.le hreg.continuousOn N τ n ω]
    exact integrable_finsetSum' _ fun i hi ↦
      hξ_int i (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right n N))
  have hstep : ∀ k < N, P[rtqIncrement g T N τ k | ℱ k] =ᵐ[P] 0 := fun k hk ↦ by
    have hindep : ProbabilityTheory.Indep
        (MeasurableSpace.comap (τ k) inferInstance) (ℱ k) P := by
      let kFin : Fin N := ⟨k, hk⟩
      have hdisj : Disjoint ({kFin} : Set (Fin N)) {j : Fin N | j.1 < min k N} := by
        simp [kFin]
      have hiSup := ProbabilityTheory.indep_iSup_of_disjoint
        (fun j : Fin N ↦ (hτ.measurable j.2).comap_le) hτ.iIndepFun hdisj
      rw [iSup_singleton] at hiSup
      have hsub_eq : (⨆ j ∈ {j : Fin N | j.1 < min k N},
          MeasurableSpace.comap (τ j.1) inferInstance) = ℱ k := by
        apply le_antisymm
        · refine iSup₂_le fun j hj ↦ ?_
          exact le_iSup₂ (f := fun i (_ : i < min k N) ↦ MeasurableSpace.comap (τ i) inferInstance)
            j.1 hj
        · refine iSup₂_le fun i hi ↦ ?_
          have hiN : i < N := lt_of_lt_of_le hi (min_le_right k N)
          exact le_iSup₂
            (f := fun (j : Fin N) (_ : j.1 < min k N) ↦ MeasurableSpace.comap (τ j.1) inferInstance)
            ⟨i, hiN⟩ hi
      rwa [hsub_eq] at hiSup
    refine (condExp_indep_eq (hτ.measurable hk).comap_le (ℱ.le k)
      (hξ_comap k hk) hindep).trans (.of_forall fun _ ↦ ?_)
    exact integral_rtqIncrement_eq_zero hreg hτ hk
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    by_cases hkN : k < N
    · have hsucc_eq : rtqStoppedError g T N τ (k + 1) =
          rtqStoppedError g T N τ k + rtqIncrement g T N τ k := by
        funext ω
        simp only [Pi.add_apply, rtqStoppedError_eq_sum hreg.T_pos.le hreg.continuousOn N τ _ ω,
          min_eq_left hkN.le, min_eq_left (Nat.succ_le_of_lt hkN), Finset.sum_range_succ]
      have htower : P[rtqIncrement g T N τ k | ℱ s] =ᵐ[P] 0 :=
        (ℱ.condExp_condExp (rtqIncrement g T N τ k) hsk).symm.trans
          ((condExp_congr_ae (hstep k hkN)).trans (by simp only [condExp_zero]; rfl))
      rw [hsucc_eq]
      filter_upwards [condExp_add (hint k) (hξ_int k hkN) (ℱ s), ih, htower] with ω hadd hih htw
      simp only [Pi.add_apply, Pi.zero_apply] at hadd hih htw
      rw [hadd, hih, htw, add_zero]
    · have hsucc_eq : rtqStoppedError g T N τ (k + 1) = rtqStoppedError g T N τ k := by
        funext ω
        have hkge : N ≤ k := Nat.not_lt.mp hkN
        simp [rtqStoppedError_apply, min_eq_right hkge, min_eq_right (Nat.le_succ_of_le hkge)]
      rwa [hsucc_eq]

end MartingaleError

/-! ### BDG inequality and Minkowski reduction -/

section BDGStep

/-- Minkowski's inequality in $L^{p/2}(\Omega)$ for sums of squares. -/
theorem rpow_integral_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {a : ℕ → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (ha_meas : ∀ i < N, AEStronglyMeasurable (a i) P)
    (ha_int : ∀ i < N, Integrable (fun ω ↦ |a i ω| ^ p) P) :
    (∫ ω, (∑ i ∈ Finset.range N, a i ω ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
      (∑ i ∈ Finset.range N, (∫ ω, |a i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp2_ge1 : 1 ≤ p / 2 := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  let q0 : ℝ≥0∞ := ENNReal.ofReal (p / 2)
  have hq0_ge1 : 1 ≤ q0 := by
    simpa only [q0, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp2_ge1
  have hq0_ne0 : q0 ≠ 0 := (zero_lt_one.trans_le hq0_ge1).ne'
  have hq0_top : q0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsq_mem : ∀ i ∈ Finset.range N, MemLp (fun ω ↦ a i ω ^ 2) q0 P := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hsm : AEStronglyMeasurable (fun ω ↦ a i ω ^ 2) P := (ha_meas i hiN).pow 2
    refine (integrable_norm_rpow_iff hsm hq0_ne0 hq0_top).mp ?_
    rw [ENNReal.toReal_ofReal hp2_pos.le]
    convert ha_int i hiN using 2 with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (a i ω), ← Real.rpow_natCast |a i ω| 2,
      ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
  have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ Finset.range N, a i ω ^ 2) q0 P :=
    memLp_finsetSum _ hsq_mem
  have htri : eLpNorm (fun ω ↦ ∑ i ∈ Finset.range N, a i ω ^ 2) q0 P ≤
      ∑ i ∈ Finset.range N, eLpNorm (fun ω ↦ a i ω ^ 2) q0 P := by
    have hsum_eq : (∑ i ∈ Finset.range N, fun ω ↦ a i ω ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range N, a i ω ^ 2 := funext fun ω ↦ Finset.sum_apply ω _ _
    rw [← hsum_eq]
    exact eLpNorm_sum_le (ι := ℕ) (f := fun i ω ↦ a i ω ^ 2) (s := Finset.range N)
      (μ := P) hq0_ge1
  have hlhs_eq : (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range N, a i ω ^ 2) q0 P).toReal =
      (∫ ω, (∑ i ∈ Finset.range N, a i ω ^ 2) ^ (p / 2) ∂P) ^ (2 / p) := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hq0_ne0 hq0_top
      hsum_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp2_pos.le, inv_div]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hrhs_eq : ∀ i ∈ Finset.range N,
      (eLpNorm (fun ω ↦ a i ω ^ 2) q0 P).toReal = (∫ ω, |a i ω| ^ p ∂P) ^ (2 / p) := by
    intro i hi
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hq0_ne0 hq0_top
      (hsq_mem i hi).aestronglyMeasurable, ENNReal.toReal_ofReal hp2_pos.le, inv_div]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (a i ω), ← Real.rpow_natCast |a i ω| 2,
      ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
  have hreal : (∫ ω, (∑ i ∈ Finset.range N, a i ω ^ 2) ^ (p / 2) ∂P) ^ (2 / p) ≤
      ∑ i ∈ Finset.range N, (∫ ω, |a i ω| ^ p ∂P) ^ (2 / p) := by
    have hfin : (∑ i ∈ Finset.range N, eLpNorm (fun ω ↦ a i ω ^ 2) q0 P) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i hi ↦ (hsq_mem i hi).eLpNorm_ne_top
    have hto := (ENNReal.toReal_le_toReal hsum_mem.eLpNorm_ne_top hfin).mpr htri
    rw [hlhs_eq, ENNReal.toReal_sum fun i hi ↦ (hsq_mem i hi).eLpNorm_ne_top] at hto
    simpa only [Finset.sum_congr rfl hrhs_eq] using hto
  have hhalf := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)
    hreal (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
    show (2 / p) * (1 / 2 : ℝ) = 1 / p by field_simp [hp0.ne']] at hhalf
  exact hhalf

private def clipInterval {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  g (max 0 (min t T))

private theorem continuous_clipInterval {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Set.Icc 0 T)) : Continuous (clipInterval g T) :=
  hg.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩

private theorem clipInterval_eq_of_mem {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : clipInterval g T t = g t := by
  simp [clipInterval, min_eq_left ht.2, max_eq_right ht.1]

/-- Application of the Hilbert-space discrete upper BDG inequality to the stopped quadrature
error process (`main_v3.tex`). -/
theorem rtqStoppedError_bdg_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) :
    (∫ ω, partialSups
        (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
        N ω ^ p ∂P) ^ (1 / p) ≤
      MeasureTheory.discreteBdgConst p ^ (1 / p) *
        (∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P) ^ (1 / p) := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have hp0 : 0 < p := hreg.p_pos
  have hp1 : 1 ≤ p := by linarith [hreg.two_le_p]
  let gC := clipInterval g T
  have hgC_cont : Continuous gC := continuous_clipInterval hreg.T_pos.le hreg.continuousOn
  have hregC : HasFracSobolevReg gC g' T σ p := by
    refine ⟨hreg.T_pos, hreg.one_le_sigma, hreg.sigma_lt_two, hreg.two_le_p,
      hgC_cont.continuousOn, hreg.intervalIntegrable_deriv, ?_, ?_,
      hreg.integrableOn_deriv_rpow, hreg.integrableOn_slobodeckij⟩
    · intro a b ha hb
      dsimp only [gC]
      rw [clipInterval_eq_of_mem g ha, clipInterval_eq_of_mem g hb]
      exact hreg.fundamental_thm ha hb
    · refine hreg.integrableOn_rpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only [gC]
      rw [clipInterval_eq_of_mem g (Set.Ioo_subset_Icc_self ht)]
  have hmg := martingale_rtqStoppedError hgC_cont hregC hτ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgC_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (gC 0)).trans (hM 0 ⟨le_rfl, hreg.T_pos.le⟩)
  have hM_g : ∀ x ∈ Set.Icc 0 T, ‖g x‖ ≤ M := fun x hx ↦ by
    have h := hM x hx
    rwa [show gC x = g x from clipInterval_eq_of_mem g hx] at h
  have hM_clip : ∀ y : ℝ, ‖gC y‖ ≤ M := fun y ↦
    hM_g (max 0 (min y T)) ⟨le_max_left 0 _, max_le hreg.T_pos.le (min_le_right y T)⟩
  have hquad_bdd : ∀ ω, quadraticVariation (rtqStoppedError gC T N τ) N ω ^ (p / 2) ≤
      ((N : ℝ) * ((gridStep T N * (2 * M)) ^ 2)) ^ (p / 2) := by
    intro ω
    rw [quadraticVariation_rtqStoppedError hreg.T_pos.le hgC_cont.continuousOn]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ (by positivity)
    calc ∑ i ∈ Finset.range N, ‖rtqIncrement gC T N τ i ω‖ ^ 2 ≤
          ∑ _i ∈ Finset.range N, (gridStep T N * (2 * M)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN : i < N := Finset.mem_range.mp hi
          have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hiN).ne'
          have hh : 0 ≤ gridStep T N := gridStep_nonneg hreg.T_pos.le N
          have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) :=
            gridNode_le_succ hreg.T_pos.le N i
          have hsub_Icc : Set.Icc (gridNode T N i) (gridNode T N (i + 1)) ⊆ Set.Icc 0 T :=
            Set.Icc_subset_Icc (gridNode_mem_Icc hreg.T_pos.le hN0 hiN.le).1
              (gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hiN)).2
          have hint_norm : ‖∫ t in gridNode T N i..gridNode T N (i + 1), gC t‖ ≤
              M * gridStep T N := by
            have hb := intervalIntegral.norm_integral_le_of_norm_le_const
              (C := M) (a := gridNode T N i) (b := gridNode T N (i + 1)) fun t ht ↦ by
                rw [Set.uIoc_of_le hstep_le] at ht
                exact hM t (hsub_Icc (Set.Ioc_subset_Icc_self ht))
            rwa [abs_of_nonneg (sub_nonneg.mpr hstep_le), gridNode_succ_sub] at hb
          have hev_norm : ‖(gridStep T N / 2) •
              (gC (gridNode T N i + τ i ω * gridStep T N) +
                gC (gridNode T N i + (1 - τ i ω) * gridStep T N))‖ ≤ M * gridStep T N := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh zero_le_two)]
            have h1 : ‖gC (gridNode T N i + τ i ω * gridStep T N)‖ ≤ M :=
              hM_clip (gridNode T N i + τ i ω * gridStep T N)
            have h2 : ‖gC (gridNode T N i + (1 - τ i ω) * gridStep T N)‖ ≤ M :=
              hM_clip (gridNode T N i + (1 - τ i ω) * gridStep T N)
            have hsum2 : ‖gC (gridNode T N i + τ i ω * gridStep T N) +
                gC (gridNode T N i + (1 - τ i ω) * gridStep T N)‖ ≤ M + M :=
              (norm_add_le _ _).trans (add_le_add h1 h2)
            nlinarith
          have hξ_norm : ‖rtqIncrement gC T N τ i ω‖ ≤ gridStep T N * (2 * M) := by
            rw [rtqIncrement_apply]
            have htri := (norm_sub_le _ _).trans (add_le_add hint_norm hev_norm)
            linarith
          exact sq_le_sq.mpr (by
            rwa [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (mul_nonneg hh (mul_nonneg zero_le_two hM0))])
      _ = (N : ℝ) * (gridStep T N * (2 * M)) ^ 2 := by simp
  have hquad_int :
      Integrable (fun ω ↦ quadraticVariation (rtqStoppedError gC T N τ) N ω ^ (p / 2)) P := by
    have hmeas :
        StronglyMeasurable
          (fun ω ↦ quadraticVariation (rtqStoppedError gC T N τ) N ω ^ (p / 2)) := by
      have hadp_qv := hmg.stronglyAdapted.quadraticVariation N
      exact ((hadp_qv.mono ((rtqFiltration N τ
        (fun _ hi ↦ hτ.measurable hi)).le N)).measurable.pow_const (p / 2)).stronglyMeasurable
    exact (integrable_const _).mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg _ _ _) _)]
      exact hquad_bdd ω)
  have hbdg := hmg.integral_partialSups_norm_rpow_le_quadraticVariation
    (.of_forall fun ω ↦ rtqStoppedError_zero gC T N τ ω) hp1 N hquad_int
  have hsup_ae : (fun ω ↦ partialSups
      (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖) N ω ^ p) =ᵐ[P]
      fun ω ↦ partialSups (fun n ω' ↦ ‖rtqStoppedError gC T N τ n ω'‖) N ω ^ p := by
    filter_upwards [hτ.ae_all_mem_Icc] with ω hω
    congr 1
    simp only [Pi.partialSups_apply, partialSups_apply]
    refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Finset.mem_Iic.mp hk
    have hN0 : N ≠ 0 ∨ k = 0 := by
      rcases eq_or_ne N 0 with rfl | hN
      · exact Or.inr (Nat.eq_zero_of_le_zero hkN)
      · exact Or.inl hN
    have hpart_eq : partialIntegral g T N k = partialIntegral gC T N k := by
      simp only [partialIntegral_apply]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rcases hN0 with hN | rfl
      · rw [← gridNode_zero T N,
          Set.uIcc_of_le (gridNode_mono hreg.T_pos.le N (Nat.zero_le k)), gridNode_zero] at ht
        exact (clipInterval_eq_of_mem g
          ⟨ht.1, ht.2.trans (gridNode_mem_Icc hreg.T_pos.le hN hkN).2⟩).symm
      · rw [gridNode_zero, Set.uIcc_self, Set.mem_singleton_iff] at ht; subst ht; dsimp only [gC]
        exact (clipInterval_eq_of_mem g ⟨le_rfl, hreg.T_pos.le⟩).symm
    have hquad_eq : randomisedTrapezoidal g T N τ k ω = randomisedTrapezoidal gC T N τ k ω := by
      simp only [randomisedTrapezoidal_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hiN : i < N := lt_of_lt_of_le hik hkN
      have hN' : N ≠ 0 := (Nat.zero_lt_of_lt hiN).ne'
      have hm1 := gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN' hiN (hω i hiN)
      have hm2 := gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN' hiN
        ⟨sub_nonneg.mpr (hω i hiN).2, sub_le_self 1 (hω i hiN).1⟩
      dsimp only [gC]
      rw [clipInterval_eq_of_mem g hm1, clipInterval_eq_of_mem g hm2]
    rw [rtqStoppedError_apply, min_eq_left hkN, hpart_eq, hquad_eq]
  have hqv_ae : (fun ω ↦ quadraticVariation (rtqStoppedError gC T N τ) N ω ^ (p / 2)) =ᵐ[P]
      fun ω ↦ (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) := by
    filter_upwards [hτ.ae_all_mem_Icc] with ω hω
    rw [quadraticVariation_rtqStoppedError hreg.T_pos.le hgC_cont.continuousOn]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hN' : N ≠ 0 := (Nat.zero_lt_of_lt hiN).ne'
    have hint_eq : ∫ t in gridNode T N i..gridNode T N (i + 1), gC t =
        ∫ t in gridNode T N i..gridNode T N (i + 1), g t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (gridNode_le_succ hreg.T_pos.le N i)] at ht
      exact clipInterval_eq_of_mem g
        ⟨(gridNode_mem_Icc hreg.T_pos.le hN' hiN.le).1.trans ht.1,
         ht.2.trans (gridNode_mem_Icc hreg.T_pos.le hN' (Nat.succ_le_of_lt hiN)).2⟩
    have hm1 := gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN' hiN (hω i hiN)
    have hm2 := gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN' hiN
      ⟨sub_nonneg.mpr (hω i hiN).2, sub_le_self 1 (hω i hiN).1⟩
    dsimp only [gC] at hint_eq ⊢
    simp only [rtqIncrement_apply, hint_eq, clipInterval_eq_of_mem g hm1,
      clipInterval_eq_of_mem g hm2]
  rw [integral_congr_ae hsup_ae.symm, integral_congr_ae hqv_ae] at hbdg
  have hsup_nn : 0 ≤ ∫ ω, partialSups
      (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖) N ω ^ p ∂P :=
    integral_nonneg fun ω ↦ by
      rw [Pi.partialSups_apply]
      exact Real.rpow_nonneg
        ((norm_nonneg _).trans
          (le_partialSups_of_le
            (fun n ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω‖)
            (Nat.zero_le N))) p
  have hqv_nn : 0 ≤ ∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hrpow := Real.rpow_le_rpow hsup_nn hbdg (by positivity : 0 ≤ 1 / p)
  rwa [Real.mul_rpow (MeasureTheory.discreteBdgConst_pos p).le hqv_nn] at hrpow

end BDGStep

/-! ### Subinterval error estimates for `σ = 1` and `σ ∈ (1, 2)` -/

section SubintervalBounds

/-- Unified discrete Hölder bound (`\label{eqn:bound_p2}` for $p = 2$ and
`\label{eqn:bound_plarger2}` for $p > 2$): for $J_i \ge 0$ with $\sum_{i<N} J_i \le B^p$,
$h^{\alpha + 1/q} (\sum_{i<N} J_i^{2/p})^{1/2} \le T^{(p-2)/(2p)} h^{1/2 + \alpha} B$. -/
theorem discrete_holder_subinterval_bound {T h α p B : ℝ} {N : ℕ} (hT : 0 < T) (hh : 0 < h)
    (hNh : (N : ℝ) * h = T) (hp : 2 ≤ p) (hB : 0 ≤ B) {J : ℕ → ℝ}
    (hJ_nonneg : ∀ i < N, 0 ≤ J i) (hJ_sum : ∑ i ∈ Finset.range N, J i ≤ B ^ p) :
    h ^ (α + (1 - 1 / p)) * (∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
      T ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + α) * B := by
  have hp0 : 0 < p := by linarith
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hNh; linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hsum_rpow : (∑ i ∈ Finset.range N, J i) ^ (1 / p) ≤ B := by
    calc (∑ i ∈ Finset.range N, J i) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ hJ_nonneg i (Finset.mem_range.mp hi))
            hJ_sum (by positivity)
      _ = B := by rw [one_div]; exact Real.rpow_rpow_inv hB hp0.ne'
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have hexp1 : α + (1 - 1 / (2 : ℝ)) = 1 / 2 + α := by ring
    have hexp2 : ((2 : ℝ) - 2) / (2 * 2) = 0 := by norm_num
    rw [hexp1, hexp2, Real.rpow_zero, one_mul, show (2 / 2 : ℝ) = 1 by norm_num]
    simp only [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hsum_rpow (Real.rpow_nonneg hh.le _)
  · have hpm2 : 0 < p - 2 := sub_pos.mpr hp_gt
    have hr : 1 < p / 2 := by linarith
    have hrq : 1 / (p / 2) + 1 / (p / (p - 2)) = 1 := by field_simp [hp0.ne', hpm2.ne']; ring
    have hd := sum_le_card_rpow_mul_rpow (Finset.range N) hr hrq
      (fun i hi ↦ Real.rpow_nonneg (hJ_nonneg i (Finset.mem_range.mp hi)) (2 / p))
    simp only [Finset.card_range] at hd
    have hpow_simp : ∀ i ∈ Finset.range N, (J i ^ (2 / p)) ^ (p / 2) = J i := fun i hi ↦ by
      rw [← Real.rpow_mul (hJ_nonneg i (Finset.mem_range.mp hi)),
        show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one]
    simp only [Finset.sum_congr rfl hpow_simp] at hd
    have hhalf := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hJ_nonneg i (Finset.mem_range.mp hi)) (2 / p))
      hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg hN_pos.le _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ hJ_nonneg i (Finset.mem_range.mp hi)) _),
      ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ hJ_nonneg i (Finset.mem_range.mp hi)),
      show (1 / (p / (p - 2))) * (1 / 2 : ℝ) = (p - 2) / (2 * p) by
        field_simp [hp0.ne', hpm2.ne'],
      show (1 / (p / 2)) * (1 / 2 : ℝ) = 1 / p by field_simp [hp0.ne']] at hhalf
    have hN_eq : (N : ℝ) = T / h := eq_div_of_mul_eq hh.ne' hNh
    have hN_rpow : (N : ℝ) ^ ((p - 2) / (2 * p)) =
        T ^ ((p - 2) / (2 * p)) * h ^ (-((p - 2) / (2 * p))) := by
      rw [hN_eq, Real.div_rpow hT.le hh.le, div_eq_mul_inv, Real.rpow_neg hh.le]
    calc h ^ (α + (1 - 1 / p)) * (∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
          h ^ (α + (1 - 1 / p)) * ((N : ℝ) ^ ((p - 2) / (2 * p)) *
            (∑ i ∈ Finset.range N, J i) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hh.le _)
      _ = T ^ ((p - 2) / (2 * p)) *
            (h ^ (α + (1 - 1 / p)) * h ^ (-((p - 2) / (2 * p)))) *
            (∑ i ∈ Finset.range N, J i) ^ (1 / p) := by rw [hN_rpow]; ring
      _ = T ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + α) * (∑ i ∈ Finset.range N, J i) ^ (1 / p) := by
          rw [← Real.rpow_add hh]
          have hexp : α + (1 - 1 / p) + -((p - 2) / (2 * p)) = 1 / 2 + α := by
            field_simp [hp0.ne']; ring
          rw [hexp]
      _ ≤ T ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + α) * B :=
          mul_le_mul_of_nonneg_left hsum_rpow (mul_nonneg (Real.rpow_nonneg hT.le _)
            (Real.rpow_nonneg hh.le _))

private theorem norm_integral_sub_eval_le {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ‖∫ t in gridNode T N i..gridNode T N (i + 1),
        (g t - g (gridNode T N i + u * gridStep T N))‖ ≤
      gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hh : 0 ≤ gridStep T N := gridStep_nonneg hreg.T_pos.le N
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have ha0 : gridNode T N i ∈ Set.Icc 0 T := gridNode_mem_Icc hreg.T_pos.le hN0 hi.le
  have hb0 : gridNode T N (i + 1) ∈ Set.Icc 0 T :=
    gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hi)
  have hu0 : gridNode T N i + u * gridStep T N ∈ Set.Icc 0 T :=
    gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN0 hi hu
  have hu_sub := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu
  have hg'_int : IntervalIntegrable g' volume (gridNode T N i) (gridNode T N (i + 1)) :=
    hreg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
      exact Set.Icc_subset_Icc ha0.1 hb0.2)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ g t - g (gridNode T N i + u * gridStep T N))
    (C := ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖)
    (a := gridNode T N i) (b := gridNode T N (i + 1)) fun t ht ↦ by
      rw [Set.uIoc_of_le hstep_le] at ht
      have ht_Icc : t ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1)) :=
        Set.Ioc_subset_Icc_self ht
      have ht0 : t ∈ Set.Icc 0 T := ⟨ha0.1.trans ht_Icc.1, ht_Icc.2.trans hb0.2⟩
      rw [hreg.fundamental_thm hu0 ht0]
      have huIcc : Set.uIcc (gridNode T N i + u * gridStep T N) t ⊆
          Set.uIcc (gridNode T N i) (gridNode T N (i + 1)) :=
        Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hstep_le]; exact hu_sub)
          (by rw [Set.uIcc_of_le hstep_le]; exact ht_Icc)
      have hg'_ioc : IntegrableOn (fun s ↦ ‖g' s‖)
          (Set.Ioc (gridNode T N i) (gridNode T N (i + 1))) volume := by
        have h := hg'_int.norm.def'
        rwa [Set.uIoc_of_le hstep_le] at h
      calc ‖∫ s in (gridNode T N i + u * gridStep T N)..t, g' s‖ ≤
            |∫ s in (gridNode T N i + u * gridStep T N)..t, ‖g' s‖| :=
            intervalIntegral.norm_integral_le_abs_integral_norm
        _ = ∫ s in Set.uIoc (gridNode T N i + u * gridStep T N) t, ‖g' s‖ := by
            by_cases hle : gridNode T N i + u * gridStep T N ≤ t
            · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle,
                abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
            · have hge : t ≤ gridNode T N i + u * gridStep T N := le_of_not_ge hle
              rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hge,
                Set.uIoc_of_ge hge,
                abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
        _ ≤ ∫ s in Set.uIoc (gridNode T N i) (gridNode T N (i + 1)), ‖g' s‖ :=
            MeasureTheory.setIntegral_mono_set
              (by rwa [Set.uIoc_of_le hstep_le])
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Filter.Eventually.of_forall fun _ hx ↦
                Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc huIcc hx)
        _ = ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
            rw [Set.uIoc_of_le hstep_le]
            exact (intervalIntegral.integral_of_le hstep_le).symm
  rwa [abs_of_nonneg (sub_nonneg.mpr hstep_le), gridNode_succ_sub,
    mul_comm (∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) (gridStep T N)] at hb

/-- Almost-sure $W^{1,p}$ increment bound
$\|\xi_i(\omega)\| \le h \int_{t_i}^{t_{i+1}} \|g'(s)\|\,ds$ (`main_v3.tex`, line 270). -/
theorem norm_rtqIncrement_le_sigma_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hi : i < N) :
    ∀ᵐ ω ∂P, ‖rtqIncrement g T N τ i ω‖ ≤
      gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
  have hh : 0 ≤ gridStep T N := gridStep_nonneg hreg.T_pos.le N
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hg_int : IntervalIntegrable g volume (gridNode T N i) (gridNode T N (i + 1)) :=
    (hreg.continuousOn.mono (Set.Icc_subset_Icc
      (gridNode_mem_Icc hreg.T_pos.le hN0 hi.le).1
      (gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hi)).2)).intervalIntegrable_of_Icc
      hstep_le
  filter_upwards [hτ.ae_mem_Icc hi, hτ.ae_one_sub_mem_Icc hi] with ω hω1 hω2
  have hsplit : rtqIncrement g T N τ i ω =
      ((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
        (g t - g (gridNode T N i + τ i ω * gridStep T N))) +
      ((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
        (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N))) := by
    rw [rtqIncrement_apply,
      intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_sub hg_int intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, gridNode_succ_sub]
    module
  rw [hsplit]
  have hb1 := norm_integral_sub_eval_le hreg hi hω1
  have hb2 := norm_integral_sub_eval_le hreg hi hω2
  calc ‖((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
          (g t - g (gridNode T N i + τ i ω * gridStep T N))) +
        ((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
          (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N)))‖ ≤
        ‖(1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
          (g t - g (gridNode T N i + τ i ω * gridStep T N))‖ +
        ‖(1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
          (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N))‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖∫ t in gridNode T N i..gridNode T N (i + 1),
          (g t - g (gridNode T N i + τ i ω * gridStep T N))‖ +
        (1 / 2 : ℝ) * ‖∫ t in gridNode T N i..gridNode T N (i + 1),
          (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N))‖ := by
        simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) +
        (1 / 2 : ℝ) * (gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
          (mul_le_mul_of_nonneg_left hb2 (by norm_num))
    _ = gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by ring

private theorem aestronglyMeasurable_rtqIncrement {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ}
    {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ)
    (hi : i < N) :
    AEStronglyMeasurable (rtqIncrement g T N τ i) P := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have h1 := integrable_eval_uniform hreg hτ hi
  have h2 := integrable_eval_one_sub_uniform hreg hτ hi
  have hint := (integrable_const (∫ t in gridNode T N i..gridNode T N (i + 1), g t)).sub
    (Integrable.smul (gridStep T N / 2) (h1.add h2))
  refine hint.aestronglyMeasurable.congr (.of_forall fun ω ↦ ?_)
  simp [rtqIncrement_apply]

/-- Bochner integrability of $\|\xi_i\|^p$ under $W^{\sigma,p}$ regularity. -/
theorem integrable_norm_rpow_rtqIncrement {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ}
    {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ)
    (hi : i < N) :
    Integrable (fun ω ↦ |‖rtqIncrement g T N τ i ω‖| ^ p) P := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  simp_rw [abs_of_nonneg (norm_nonneg _)]
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖rtqIncrement g T N τ i ω‖ ^ p) P :=
    ((aestronglyMeasurable_rtqIncrement hreg hτ hi).norm.aemeasurable.pow_const
      p).aestronglyMeasurable
  let B : ℝ := gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖
  have hB_nn : 0 ≤ B := mul_nonneg (gridStep_nonneg hreg.T_pos.le N)
    (intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
      fun _ _ ↦ norm_nonneg _)
  refine (integrable_const (|B| ^ p)).mono' hmeas ?_
  filter_upwards [norm_rtqIncrement_le_sigma_one hreg hτ hi] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), abs_of_nonneg hB_nn]
  exact Real.rpow_le_rpow (norm_nonneg _) hω hreg.p_pos.le

/-- Quadratic-sum $L^p$ estimate in the $\sigma = 1$ regime (`main_v3.tex`,
`\label{eqn:bound_p2}` and `\label{eqn:bound_plarger2}`). -/
theorem rtq_sigma_one_sum_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hN : 0 < N)
    (hσ : σ = 1) :
    (∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
      T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) * fracSobolevNorm g g' T σ p := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have hp0 : 0 < p := hreg.p_pos
  have hp_gt1 : 1 < p := by linarith [hreg.two_le_p]
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos hN
  let q : ℝ := p / (p - 1)
  have hpq : 1 / p + 1 / q = 1 := by
    have hpm1 : 0 < p - 1 := sub_pos.mpr hp_gt1
    dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring
  have h1q : 1 / q = 1 - 1 / p := by linarith
  let J : ℕ → ℝ := fun i ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ ^ p
  have hJ_nonneg : ∀ i < N, 0 ≤ J i := fun i _ ↦ by
    dsimp only [J]
    exact intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hJ_sum : ∑ i ∈ Finset.range N, J i ≤ fracSobolevNorm g g' T σ p ^ p := by
    have hsplit : ∀ k ≤ N, ∑ i ∈ Finset.range k, J i =
        ∫ s in (0 : ℝ)..gridNode T N k, ‖g' s‖ ^ p := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hmN : m < N := Nat.lt_of_succ_le hk
        have h1 : IntervalIntegrable (fun s ↦ ‖g' s‖ ^ p) volume 0 (gridNode T N m) := by
          rw [← gridNode_zero T N]
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
            (gridNode_mono hreg.T_pos.le N (Nat.zero_le m))).mpr
            (hreg.integrableOn_deriv_rpow.mono_set (by
              rw [gridNode_zero]
              exact Set.Ioo_subset_Ioo_right
                (gridNode_mem_Icc hreg.T_pos.le hN.ne' hmN.le).2))
        have h2 : IntervalIntegrable (fun s ↦ ‖g' s‖ ^ p) volume
            (gridNode T N m) (gridNode T N (m + 1)) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (gridNode_le_succ hreg.T_pos.le N m)).mpr
            (hreg.integrableOn_deriv_rpow.mono_set (Set.Ioo_subset_Ioo
              (gridNode_mem_Icc hreg.T_pos.le hN.ne' hmN.le).1
              (gridNode_mem_Icc hreg.T_pos.le hN.ne' hk).2))
        rw [Finset.sum_range_succ, ih hmN.le]
        dsimp only [J]
        exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [hsplit N le_rfl, gridNode_self T hN.ne', intervalIntegral.integral_of_le hreg.T_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact hreg.rpow_deriv_le_fracSobolevNorm_rpow
  have hterm : ∀ i < N,
      (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p) ≤
        gridStep T N ^ (1 + (1 - 1 / p)) * J i ^ (1 / p) := by
    intro i hi
    have h_ae := norm_rtqIncrement_le_sigma_one hreg hτ hi
    let B : ℝ := gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖
    have hB_nn : 0 ≤ B := mul_nonneg hh.le
      (intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
        fun _ _ ↦ norm_nonneg _)
    have hint_le : ∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P ≤ B ^ p := by
      calc ∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P ≤ ∫ _ω : Ω, B ^ p ∂P :=
            integral_mono_ae (integrable_norm_rpow_rtqIncrement hreg hτ hi) (integrable_const _)
              (h_ae.mono fun ω hω ↦ Real.rpow_le_rpow (abs_nonneg _)
                (by simpa [abs_of_nonneg (norm_nonneg _)] using hω) hp0.le)
        _ = B ^ p := by simp
    have hrpow_le : (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p) ≤ B := by
      rw [one_div]
      exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hint_le (by positivity)).trans_eq (Real.rpow_rpow_inv hB_nn hp0.ne')
    have hg'_meas : AEStronglyMeasurable (fun s ↦ ‖g' s‖)
        (volume.restrict (Set.Ioc (gridNode T N i) (gridNode T N (i + 1)))) :=
      (hreg.intervalIntegrable_deriv.mono_set (by
        rw [Set.uIcc_of_le (gridNode_le_succ hreg.T_pos.le N i), Set.uIcc_of_le hreg.T_pos.le]
        exact Set.Icc_subset_Icc (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
          (gridNode_mem_Icc hreg.T_pos.le hN.ne'
            (Nat.succ_le_of_lt hi)).2)).aestronglyMeasurable.norm
    have hg'_p_int : IntegrableOn (fun s ↦ ‖‖g' s‖‖ ^ p)
        (Set.Ioc (gridNode T N i) (gridNode T N (i + 1))) volume := by
      simp_rw [norm_norm]
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hreg.integrableOn_deriv_rpow.mono_set (Set.Ioo_subset_Ioo
        (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
        (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2)
    have hhold := norm_intervalIntegral_le_rpow (gridNode_le_succ hreg.T_pos.le N i)
      hp_gt1 hpq hg'_meas hg'_p_int
    simp_rw [norm_norm] at hhold
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
      fun _ _ ↦ norm_nonneg _), gridNode_succ_sub, h1q] at hhold
    have hexp_ne : 1 + (1 - 1 / p) ≠ 0 := by
      have h1p : 1 / p ≤ 1 := div_le_one_of_le₀ (by linarith [hreg.two_le_p]) hp0.le
      linarith
    calc (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p) ≤ B := hrpow_le
      _ ≤ gridStep T N * (gridStep T N ^ (1 - 1 / p) * J i ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hhold hh.le
      _ = gridStep T N ^ (1 + (1 - 1 / p)) * J i ^ (1 / p) := by
          rw [← mul_assoc, ← Real.rpow_one_add' hh.le hexp_ne]
  have hmink := rpow_integral_sum_sq_le (a := fun i ω ↦ ‖rtqIncrement g T N τ i ω‖) hreg.two_le_p
    (fun i hi ↦ (aestronglyMeasurable_rtqIncrement hreg hτ hi).norm)
    (fun i hi ↦ integrable_norm_rpow_rtqIncrement hreg hτ hi)
  have hsum_term :
      (∑ i ∈ Finset.range N, (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
      gridStep T N ^ (1 + (1 - 1 / p)) * (∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) := by
    have hsq_le : ∑ i ∈ Finset.range N, (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (2 / p) ≤
        (gridStep T N ^ (1 + (1 - 1 / p))) ^ 2 * ∑ i ∈ Finset.range N, J i ^ (2 / p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hsq : ((∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p)) ^ 2 ≤
          (gridStep T N ^ (1 + (1 - 1 / p)) * J i ^ (1 / p)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _),
            abs_of_nonneg
              (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (hJ_nonneg i hiN) _))]
          exact hterm i hiN)
      rw [mul_pow, ← Real.rpow_natCast ((∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p)) 2,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_natCast (J i ^ (1 / p)) 2, ← Real.rpow_mul (hJ_nonneg i hiN),
        show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by norm_num; ring] at hsq
      exact hsq
    calc (∑ i ∈ Finset.range N,
            (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
          ((gridStep T N ^ (1 + (1 - 1 / p))) ^ 2 *
            ∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _) hsq_le (by norm_num)
      _ = gridStep T N ^ (1 + (1 - 1 / p)) *
            (∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun i hi ↦
            Real.rpow_nonneg (hJ_nonneg i (Finset.mem_range.mp hi)) _),
            ← Real.rpow_natCast (gridStep T N ^ (1 + (1 - 1 / p))) 2,
            ← Real.rpow_mul (Real.rpow_nonneg hh.le _),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  subst hσ
  exact (hmink.trans hsum_term).trans
    (discrete_holder_subinterval_bound hreg.T_pos hh (mul_gridStep_self T hN.ne') hreg.two_le_p
      (fracSobolevNorm_nonneg g g' T 1 p) hJ_nonneg hJ_sum)

end SubintervalBounds

end Papers.arxiv_2011_15086
