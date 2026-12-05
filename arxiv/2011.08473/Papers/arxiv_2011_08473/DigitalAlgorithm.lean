module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08473.DigitalBeamforming

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Exact Zero-Forcing Algorithm Convergence and Cluster-Point Optimality

This module extends the zero-forcing (ZF) digital beamforming and fractional power-allocation
analysis in `Papers.arxiv_2011_08473.DigitalBeamforming` (`arXiv:2011.08473v1`, Section IV-A,
Algorithm 1) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Antenna-to-User Dimension Bound**: `card_users_le_totalAntennas_of_isUnit` proves $K \le N N_a$
  whenever $\mathbf{H}\mathbf{H}^H$ is invertible.
* **Continuity and Global Maximizer Existence**: `continuousOn_zfPowerAllocObj`,
  `exists_isMaxOn_zfPowerAllocObj`, `continuousOn_energyEfficiency_zfBeamformer`, and
  `exists_isMaxOn_energyEfficiency_zfBeamformer` establish continuity on $\{p \mid \forall k,\,
  p_k \ge 0\}$ and global maximizer existence over the compact nonempty feasible ZF power set for
  both the reduced fractional power-allocation objective and exact ZF system energy efficiency.
* **Cluster-Point Optimality for Reduced Algorithm 1**: `clusterPoint_digitalAlgOptIter` proves
  that along any convergent subsequence of `digitalAlgOptIter`, the limit $p^\star$ is feasible,
  the auxiliary multipliers converge to `optimalQuadMultiplier p_star σ ω P_s`, and $p^\star$
  globally maximizes `zfQuadTransformObj · (optimalQuadMultiplier p_star σ ω P_s) σ ω P_s` over
  the feasible ZF power set.
* **Concrete Callback-Free Exact ZF Algorithm 1**: Defines `exactDigitalAlgOptStep`,
  `exactDigitalAlgOptIter`, and `exactDigitalAlgOptOutput` using `exactZFQuadTransformObj` and
  `exactZFOptimalQuadMultiplier`, and proves feasibility, two-block alternating trajectory
  structure, monotone energy-efficiency ascent, convergence to the supremum, subsequence
  compactness, and cluster-point optimality (`clusterPoint_exactDigitalAlgOptIter`).
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate

/-! ### Private Helpers -/

private theorem isFeasibleZFPower_nonneg {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} {P_T : Fin N → ℝ} {p : Fin K → ℝ}
    (hp : IsFeasibleZFPower H P_T p) : ∀ k : Fin K, 0 ≤ p k :=
  ((isFeasibleZFPower_def H P_T p).mp hp).1

private theorem isFeasibleZFPower_digital {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} {P_T : Fin N → ℝ} {p : Fin K → ℝ}
    (hp : IsFeasibleZFPower H P_T p) : IsFeasibleDigital P_T (zfBeamformer H p) :=
  ((isFeasibleZFPower_def H P_T p).mp hp).2

private theorem continuousOn_sum_fin {K : ℕ} {X : Type*} [TopologicalSpace X] {u : Set X}
    {f : Fin K → X → ℝ} (hf : ∀ k, ContinuousOn (f k) u) :
    ContinuousOn (fun x ↦ ∑ k : Fin K, f k x) u := by
  classical
  have h : ∀ s : Finset (Fin K), ContinuousOn (fun x ↦ ∑ k ∈ s, f k x) u := fun s ↦
    Finset.induction_on s (by simpa using continuousOn_const) fun a s ha ih ↦ by
      have hsum : (fun x ↦ ∑ k ∈ insert a s, f k x) = f a + fun x ↦ ∑ k ∈ s, f k x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]; exact (hf a).add ih
  exact h Finset.univ

private theorem continuous_sum_fin {K : ℕ} {X : Type*} [TopologicalSpace X]
    {f : Fin K → X → ℝ} (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k : Fin K, f k x) :=
  continuousOn_univ.mp (continuousOn_sum_fin fun k ↦ (hf k).continuousOn)

private theorem continuousOn_totalPower_zfBeamformer {K N Na M : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    ContinuousOn
      (fun p : Fin K → ℝ ↦ totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p))
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  let c : Fin N → Fin K → ℝ := fun n k ↦
    (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
      bsBeamformerBlock (zfBaseBeamformer H) n) k k).re
  have hEq :
      Set.EqOn
        (fun p : Fin K → ℝ ↦ totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p))
        (fun p : Fin K → ℝ ↦
          (∑ n : Fin N, ω * ∑ k : Fin K, p k * c n k) + staticPower P_B P_R L P_U)
        {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
    intro p hp
    dsimp only
    rw [totalPower_eq_weighted_transmit_add_staticPower]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [bsTransmitPower_zfBeamformer_eq_sum H hp n]
  have hCont :
      Continuous
        (fun p : Fin K → ℝ ↦
          (∑ n : Fin N, ω * ∑ k : Fin K, p k * c n k) + staticPower P_B P_R L P_U) := by
    refine Continuous.add (continuous_sum_fin fun n ↦ ?_) continuous_const
    exact continuous_const.mul
      (continuous_sum_fin fun k ↦ (continuous_apply k).mul continuous_const)
  exact hCont.continuousOn.congr hEq

private theorem continuous_zfPowerAllocDen {K : ℕ} (ω P_s : ℝ) :
    Continuous (fun p : Fin K → ℝ ↦ zfPowerAllocDen p ω P_s) := by
  have hEq : (fun p : Fin K → ℝ ↦ zfPowerAllocDen p ω P_s) =
      fun p ↦ ω * (∑ k : Fin K, p k) + P_s := by
    ext p; rw [zfPowerAllocDen_def]
  rw [hEq]
  exact (continuous_const.mul (continuous_sum_fin fun k ↦ continuous_apply k)).add continuous_const

private theorem continuous_quadraticTransform_right (a b : ℝ) :
    Continuous (quadraticTransform a b) := by
  have hEq : quadraticTransform a b = fun y : ℝ ↦ 2 * y * Real.sqrt a - y ^ 2 * b := by
    ext y; rw [quadraticTransform_apply]
  rw [hEq]
  exact ((continuous_const.mul continuous_id).mul continuous_const).sub
    ((continuous_pow 2).mul continuous_const)

private theorem tendsto_of_continuousOn_nonneg {K : ℕ} {f : (Fin K → ℝ) → ℝ}
    (hf : ContinuousOn f {p : Fin K → ℝ | ∀ k, 0 ≤ p k})
    {u : ℕ → Fin K → ℝ} {p_star : Fin K → ℝ}
    (hu_nonneg : ∀ n, ∀ k, 0 ≤ u n k) (hp_nonneg : ∀ k, 0 ≤ p_star k)
    (hu : Filter.Tendsto u Filter.atTop (nhds p_star)) :
    Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (nhds (f p_star)) := by
  have hu_mem : ∀ n, u n ∈ {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := fun n ↦ hu_nonneg n
  have hp_mem : p_star ∈ {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := hp_nonneg
  exact (hf p_star hp_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu
      (Filter.Eventually.of_forall hu_mem))

/-! ### Antenna-to-User Dimension Bound -/

/-- Whenever the $K \times K$ Gram matrix $\mathbf{H}\mathbf{H}^H$ of the cascade channel
$\mathbf{H} \in \mathbb{C}^{K \times N N_a}$ is invertible, the number of served users $K$ is
bounded above by the total number of BS antennas $N N_a$. -/
theorem card_users_le_totalAntennas_of_isUnit {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) :
    K ≤ N * Na := by
  have hInv : (H * Hᴴ) * (H * Hᴴ)⁻¹ = (1 : Matrix (Fin K) (Fin K) ℂ) :=
    Matrix.mul_nonsing_inv (H * Hᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  calc K = (1 : Matrix (Fin K) (Fin K) ℂ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = ((H * Hᴴ) * (H * Hᴴ)⁻¹).rank := by rw [hInv]
    _ ≤ (H * Hᴴ).rank := Matrix.rank_mul_le_left (H * Hᴴ) (H * Hᴴ)⁻¹
    _ ≤ H.rank := Matrix.rank_mul_le_left H Hᴴ
    _ ≤ Fintype.card (Fin N × Fin Na) := Matrix.rank_le_card_width H
    _ = N * Na := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### Continuity and Global Maximizer Existence -/

/-- Continuity of the reduced ZF power-allocation objective
$p \mapsto \mathrm{zfPowerAllocObj}\ p\ \sigma\ \omega\ P_s$ on $\{p \mid \forall k,\, p_k \ge 0\}$
whenever $\omega \ge 0$ and $\mathcal{P}_s > 0$. -/
theorem continuousOn_zfPowerAllocObj {K : ℕ} (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) :
    ContinuousOn (fun p : Fin K → ℝ ↦ zfPowerAllocObj p σ ω P_s)
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hEq :
      (fun p : Fin K → ℝ ↦ zfPowerAllocObj p σ ω P_s) =
        fun p ↦ zfPowerAllocNum p σ / zfPowerAllocDen p ω P_s := by
    ext p; rw [zfPowerAllocObj_def]
  rw [hEq]
  exact ContinuousOn.div (continuousOn_zfPowerAllocNum σ)
    (continuous_zfPowerAllocDen ω P_s).continuousOn
    fun p hp ↦ (zfPowerAllocDen_pos hp hω hPs).ne'

/-- Continuity of `zfPowerAllocObj` on the feasible ZF user power allocation set. -/
theorem continuousOn_zfPowerAllocObj_feasible {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (P_T : Fin N → ℝ)
    (σ : ℝ) {ω P_s : ℝ} (hω : 0 ≤ ω) (hPs : 0 < P_s) :
    ContinuousOn (fun p : Fin K → ℝ ↦ zfPowerAllocObj p σ ω P_s)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} :=
  (continuousOn_zfPowerAllocObj σ hω hPs).mono fun _ hp ↦ isFeasibleZFPower_nonneg hp

/-- Existence of a global maximizer for `zfPowerAllocObj` over the compact nonempty feasible ZF
power set whenever $\mathbf{H}\mathbf{H}^H$ is invertible, $P_T^{(n)} \ge 0$, $\omega \ge 0$,
and $\mathcal{P}_s > 0$. -/
theorem exists_isMaxOn_zfPowerAllocObj {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) :
    ∃ p_star ∈ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p},
      IsMaxOn (fun p ↦ zfPowerAllocObj p σ ω P_s)
        {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} p_star :=
  (isCompact_isFeasibleZFPower hH P_T).exists_isMaxOn (nonempty_isFeasibleZFPower H hPT)
    (continuousOn_zfPowerAllocObj_feasible H P_T σ hω hPs)

/-- Continuity of the exact ZF system energy efficiency
$p \mapsto \mathrm{energyEfficiency}\ B\ \mathbf{H}\ (\mathrm{zfBeamformer}\ \mathbf{H}\ p)\
\sigma\ (\lambda\_.\,\omega)\ P_B\ P_R\ L\ P_U$ on $\{p \mid \forall k,\, p_k \ge 0\}$ whenever
$\mathbf{H}\mathbf{H}^H$ is invertible, $\omega \ge 0$, and $\mathcal{P}_s > 0$. -/
theorem continuousOn_energyEfficiency_zfBeamformer {K N Na M : ℕ}
    (B : ℝ) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) {P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {L : ℕ} {P_U : Fin K → ℝ} (hs : 0 < staticPower P_B P_R L P_U) :
    ContinuousOn
      (fun p : Fin K → ℝ ↦
        energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U)
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hEq :
      Set.EqOn
        (fun p : Fin K → ℝ ↦
          energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U)
        (fun p : Fin K → ℝ ↦
          B * zfPowerAllocNum p σ /
            totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p))
        {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
    intro p hp
    dsimp only
    rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hH hp σ]
  refine ContinuousOn.congr ?_ hEq
  exact ContinuousOn.div
    (continuousOn_const.mul (continuousOn_zfPowerAllocNum σ))
    (continuousOn_totalPower_zfBeamformer H ω P_B P_R L P_U)
    fun p _ ↦ (totalPower_pos (zfBeamformer H p) (fun _ ↦ hω) hs).ne'

/-- Continuity of exact ZF `energyEfficiency` on the feasible ZF user power allocation set. -/
theorem continuousOn_energyEfficiency_zfBeamformer_feasible {K N Na M : ℕ}
    (B : ℝ) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (P_T : Fin N → ℝ) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U) :
    ContinuousOn
      (fun p : Fin K → ℝ ↦
        energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} :=
  (continuousOn_energyEfficiency_zfBeamformer B hH σ hω hs).mono
    fun _ hp ↦ isFeasibleZFPower_nonneg hp

/-- Existence of a global maximizer for exact ZF `energyEfficiency` over the compact nonempty
feasible ZF power set whenever $\mathbf{H}\mathbf{H}^H$ is invertible, $P_T^{(n)} \ge 0$,
$\omega \ge 0$, and $\mathcal{P}_s > 0$. -/
theorem exists_isMaxOn_energyEfficiency_zfBeamformer {K N Na M : ℕ}
    (B : ℝ) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) {P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {L : ℕ} {P_U : Fin K → ℝ} (hs : 0 < staticPower P_B P_R L P_U) :
    ∃ p_star ∈ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p},
      IsMaxOn
        (fun p ↦ energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U)
        {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} p_star :=
  (isCompact_isFeasibleZFPower hH P_T).exists_isMaxOn (nonempty_isFeasibleZFPower H hPT)
    (continuousOn_energyEfficiency_zfBeamformer_feasible B hH P_T σ hω hs)

/-! ### Cluster-Point Optimality for Reduced Algorithm 1 -/

/-- Continuity of `optimalQuadMultiplier` on $\{p \mid \forall k,\, p_k \ge 0\}$ when $\omega \ge 0$
and $\mathcal{P}_s > 0$. -/
theorem continuousOn_optimalQuadMultiplier {K : ℕ} (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) :
    ContinuousOn (fun p : Fin K → ℝ ↦ optimalQuadMultiplier p σ ω P_s)
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hEq :
      (fun p : Fin K → ℝ ↦ optimalQuadMultiplier p σ ω P_s) =
        fun p ↦ Real.sqrt (zfPowerAllocNum p σ) / zfPowerAllocDen p ω P_s := by
    ext p; rw [optimalQuadMultiplier_def]
  rw [hEq]
  exact ContinuousOn.div
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_zfPowerAllocNum σ))
    (continuous_zfPowerAllocDen ω P_s).continuousOn
    fun p hp ↦ (zfPowerAllocDen_pos hp hω hPs).ne'

/-- Cluster-point optimality for the concrete reduced Algorithm 1 iterate sequence
`digitalAlgOptIter`: along any strictly monotone subsequence $\varphi$ converging to $p^\star$,
$p^\star$ is feasible, the multipliers converge to `optimalQuadMultiplier p_star σ ω P_s`, and
$p^\star$ globally maximizes the quadratic-transform surrogate at that multiplier over the feasible
ZF power set. -/
theorem clusterPoint_digitalAlgOptIter {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) {p₀ : Fin K → ℝ}
    (hp₀ : IsFeasibleZFPower H P_T p₀) {p_star : Fin K → ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hp_tendsto :
      Filter.Tendsto (digitalAlgOptIter hH hPT σ ω P_s p₀ ∘ φ) Filter.atTop (nhds p_star)) :
    IsFeasibleZFPower H P_T p_star ∧
    Filter.Tendsto
      (fun n ↦ optimalQuadMultiplier (digitalAlgOptIter hH hPT σ ω P_s p₀ (φ n)) σ ω P_s)
      Filter.atTop (nhds (optimalQuadMultiplier p_star σ ω P_s)) ∧
    IsMaxOn
      (fun p ↦ zfQuadTransformObj p (optimalQuadMultiplier p_star σ ω P_s) σ ω P_s)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} p_star := by
  let p_seq := digitalAlgOptIter hH hPT σ ω P_s p₀
  let y_seq : ℕ → ℝ := fun n ↦ optimalQuadMultiplier (p_seq n) σ ω P_s
  let y_star : ℝ := optimalQuadMultiplier p_star σ ω P_s
  have hp_feas : ∀ m : ℕ, IsFeasibleZFPower H P_T (p_seq m) := fun m ↦
    (isFeasibleZFPower_digitalAlgOptIter hH hPT σ ω P_s hp₀ m).1
  have hp_star : IsFeasibleZFPower H P_T p_star :=
    (isClosed_isFeasibleZFPower H P_T).mem_of_tendsto hp_tendsto
      (Filter.Eventually.of_forall fun n ↦ hp_feas (φ n))
  have hy_tendsto : Filter.Tendsto (fun n ↦ y_seq (φ n)) Filter.atTop (nhds y_star) :=
    tendsto_of_continuousOn_nonneg (continuousOn_optimalQuadMultiplier σ hω hPs)
      (fun n ↦ isFeasibleZFPower_nonneg (hp_feas (φ n)))
      (isFeasibleZFPower_nonneg hp_star) hp_tendsto
  refine ⟨hp_star, hy_tendsto, fun p' hp' ↦ ?_⟩
  have hMono := zfPowerAllocObj_digitalAlgOptIter_monotone hH hPT σ hω hPs hp₀
  have hle : ∀ n : ℕ,
      zfQuadTransformObj p' (y_seq (φ n)) σ ω P_s ≤
        zfPowerAllocObj (p_seq (φ (n + 1))) σ ω P_s := fun n ↦
    calc zfQuadTransformObj p' (y_seq (φ n)) σ ω P_s
        ≤ zfQuadTransformObj (p_seq (φ n + 1)) (y_seq (φ n)) σ ω P_s := by
          rw [show p_seq (φ n + 1) = digitalAlgOptStep hH hPT σ ω P_s (y_seq (φ n)) from
            digitalAlgOptIter_succ hH hPT σ ω P_s p₀ (φ n)]
          exact isMaxOn_digitalAlgOptStep hH hPT σ ω P_s (y_seq (φ n)) hp'
      _ ≤ zfPowerAllocObj (p_seq (φ n + 1)) σ ω P_s :=
          zfQuadTransformObj_le_zfPowerAllocObj (y_seq (φ n))
            (zfPowerAllocNum_nonneg (isFeasibleZFPower_nonneg (hp_feas (φ n + 1))) σ)
            (zfPowerAllocDen_pos (isFeasibleZFPower_nonneg (hp_feas (φ n + 1))) hω hPs)
      _ ≤ zfPowerAllocObj (p_seq (φ (n + 1))) σ ω P_s := hMono (hφ (Nat.lt_succ_self n))
  have hlhs :
      Filter.Tendsto (fun n ↦ zfQuadTransformObj p' (y_seq (φ n)) σ ω P_s)
        Filter.atTop (nhds (zfQuadTransformObj p' y_star σ ω P_s)) := by
    simp only [zfQuadTransformObj_eq_quadraticTransform]
    exact ((continuous_quadraticTransform_right (zfPowerAllocNum p' σ)
      (zfPowerAllocDen p' ω P_s)).tendsto y_star).comp hy_tendsto
  have hrhs :
      Filter.Tendsto (fun n ↦ zfPowerAllocObj (p_seq (φ (n + 1))) σ ω P_s)
        Filter.atTop (nhds (zfQuadTransformObj p_star y_star σ ω P_s)) := by
    have hp_shift :
        Filter.Tendsto (fun n ↦ p_seq (φ (n + 1))) Filter.atTop (nhds p_star) :=
      hp_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
    have hObj :=
      tendsto_of_continuousOn_nonneg (continuousOn_zfPowerAllocObj σ hω hPs)
        (fun n ↦ isFeasibleZFPower_nonneg (hp_feas (φ (n + 1))))
        (isFeasibleZFPower_nonneg hp_star) hp_shift
    have hOpt : zfPowerAllocObj p_star σ ω P_s = zfQuadTransformObj p_star y_star σ ω P_s :=
      (zfQuadTransformObj_optimalQuadMultiplier
        (zfPowerAllocNum_nonneg (isFeasibleZFPower_nonneg hp_star) σ)
        (zfPowerAllocDen_pos (isFeasibleZFPower_nonneg hp_star) hω hPs).ne').symm
    rwa [← hOpt]
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hle)

/-! ### Concrete Callback-Free Exact Zero-Forcing Algorithm 1 -/

/-- Continuity of the exact ZF energy-efficiency quadratic-transform surrogate
$p \mapsto \mathrm{exactZFQuadTransformObj}\ B\ \mathbf{H}\ p\ y\ \sigma\ \omega\ P_B\ P_R\ L\
P_U$ on $\{p \mid \forall k,\, p_k \ge 0\}$. -/
theorem continuousOn_exactZFQuadTransformObj {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (y σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    ContinuousOn (fun p : Fin K → ℝ ↦ exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U)
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hEq :
      (fun p : Fin K → ℝ ↦ exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U) =
        fun p ↦
          2 * y * Real.sqrt (B * zfPowerAllocNum p σ) -
            y ^ 2 * totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p) := by
    ext p
    rw [exactZFQuadTransformObj_def, quadraticTransform_apply]
  rw [hEq]
  refine ContinuousOn.sub
    (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.mul (continuousOn_zfPowerAllocNum σ))))
    (continuousOn_const.mul (continuousOn_totalPower_zfBeamformer H ω P_B P_R L P_U))

/-- Existence of a global maximizer for the concave exact ZF energy-efficiency quadratic-transform
subproblem over the compact nonempty feasible ZF power set whenever $\mathbf{H}\mathbf{H}^H$ is
invertible and $P_T^{(n)} \ge 0$. -/
theorem exists_isMaxOn_exactZFQuadTransformObj {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B y σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    ∃ p_star ∈ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p},
      IsMaxOn (fun p ↦ exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U)
        {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} p_star :=
  (isCompact_isFeasibleZFPower hH P_T).exists_isMaxOn (nonempty_isFeasibleZFPower H hPT)
    ((continuousOn_exactZFQuadTransformObj B H y σ ω P_B P_R L P_U).mono
      fun _ hp ↦ isFeasibleZFPower_nonneg hp)

/-- Concrete Algorithm 1 maximizer step selecting an exact feasible maximizer of
$p \mapsto \mathrm{exactZFQuadTransformObj}\ B\ \mathbf{H}\ p\ y\ \sigma\ \omega\ P_B\ P_R\ L\
P_U$ over the feasible ZF power set. -/
noncomputable def exactDigitalAlgOptStep {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (y : ℝ) : Fin K → ℝ :=
  Classical.choose (exists_isMaxOn_exactZFQuadTransformObj hH hPT B y σ ω P_B P_R L P_U)

theorem isFeasibleZFPower_exactDigitalAlgOptStep {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (y : ℝ) :
    IsFeasibleZFPower H P_T (exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U y) :=
  (Classical.choose_spec
    (exists_isMaxOn_exactZFQuadTransformObj hH hPT B y σ ω P_B P_R L P_U)).1

theorem isMaxOn_exactDigitalAlgOptStep {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (y : ℝ) :
    IsMaxOn (fun p ↦ exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p}
      (exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U y) :=
  (Classical.choose_spec
    (exists_isMaxOn_exactZFQuadTransformObj hH hPT B y σ ω P_B P_R L P_U)).2

/-- Concrete Algorithm 1 power-allocation iterate sequence for exact ZF energy efficiency,
alternating the closed-form multiplier update `exactZFOptimalQuadMultiplier` with the exact
compactness-backed maximizer `exactDigitalAlgOptStep`. -/
noncomputable def exactDigitalAlgOptIter {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (p₀ : Fin K → ℝ) : ℕ → (Fin K → ℝ)
  | 0 => p₀
  | n + 1 =>
    exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U
      (exactZFOptimalQuadMultiplier B H
        (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n) σ ω P_B P_R L P_U)

@[simp]
theorem exactDigitalAlgOptIter_zero {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (p₀ : Fin K → ℝ) :
    exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ 0 = p₀ := by rfl

@[simp]
theorem exactDigitalAlgOptIter_succ {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (p₀ : Fin K → ℝ) (n : ℕ) :
    exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ (n + 1) =
      exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U
        (exactZFOptimalQuadMultiplier B H
          (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n) σ ω P_B P_R L P_U) := by rfl

/-- Digital beamformer output of the concrete exact-ZF Algorithm 1 iterate sequence after
`numIter` steps. -/
noncomputable def exactDigitalAlgOptOutput {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (p₀ : Fin K → ℝ) (numIter : ℕ) : Matrix (Fin N × Fin Na) (Fin K) ℂ :=
  zfBeamformer H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ numIter)

theorem exactDigitalAlgOptOutput_def {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (p₀ : Fin K → ℝ) (numIter : ℕ) :
    exactDigitalAlgOptOutput hH hPT B σ ω P_B P_R L P_U p₀ numIter =
      zfBeamformer H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ numIter) := by rfl

/-- Feasibility of every iterate of `exactDigitalAlgOptIter` and its associated ZF precoder
`exactDigitalAlgOptOutput`, with no abstract step-function callback. -/
theorem isFeasibleZFPower_exactDigitalAlgOptIter {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) (n : ℕ) :
    IsFeasibleZFPower H P_T (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n) ∧
    IsFeasibleDigital P_T (exactDigitalAlgOptOutput hH hPT B σ ω P_B P_R L P_U p₀ n) := by
  have hIter :
      IsFeasibleZFPower H P_T (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n) := by
    cases n with
    | zero => exact hp₀
    | succ _ => exact isFeasibleZFPower_exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U _
  exact ⟨hIter, isFeasibleZFPower_digital hIter⟩

/-- The concrete exact-ZF Algorithm 1 iterate pair `(p_n, y_n)` forms a two-block alternating
maximization trajectory (`IsTwoBlockAlternatingTrajectory`) for
`exactZFQuadTransformObj`. -/
theorem isTwoBlockAlternatingTrajectory_exactDigitalAlgOptIter {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) :
    IsTwoBlockAlternatingTrajectory
      (fun p y ↦ exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} Set.univ
      (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀)
      (fun n ↦
        exactZFOptimalQuadMultiplier B H
          (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n) σ ω P_B P_R L P_U) := by
  refine ⟨fun n ↦ (isFeasibleZFPower_exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U hp₀ n).1,
    fun _ ↦ Set.mem_univ _,
    fun n p' hp' ↦ isMaxOn_exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U _ hp',
    fun n y' _ ↦ ?_⟩
  have hFeas :=
    (isFeasibleZFPower_exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U hp₀ (n + 1)).1
  rw [exactZFQuadTransformObj_optimal hB hH (isFeasibleZFPower_nonneg hFeas) σ hω hs]
  exact exactZFQuadTransformObj_le_energyEfficiency hB hH (isFeasibleZFPower_nonneg hFeas)
    y' σ hω hs

private theorem energyEfficiency_exactDigitalAlgOptIter_eq {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) :
    (fun n : ℕ ↦
        energyEfficiency B H
          (zfBeamformer H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n))
          σ (fun _ ↦ ω) P_B P_R L P_U) =
      fun n : ℕ ↦
        exactZFQuadTransformObj B H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n)
          (exactZFOptimalQuadMultiplier B H
            (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n) σ ω P_B P_R L P_U)
          σ ω P_B P_R L P_U := by
  ext n
  have hFeas := (isFeasibleZFPower_exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U hp₀ n).1
  exact (exactZFQuadTransformObj_optimal hB hH (isFeasibleZFPower_nonneg hFeas) σ hω hs).symm

/-- Monotone non-decreasing exact ZF energy-efficiency sequence along `exactDigitalAlgOptIter`,
with no abstract step callbacks. -/
theorem energyEfficiency_exactDigitalAlgOptIter_monotone {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) :
    Monotone (fun n : ℕ ↦
      energyEfficiency B H
        (zfBeamformer H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n))
        σ (fun _ ↦ ω) P_B P_R L P_U) := by
  rw [energyEfficiency_exactDigitalAlgOptIter_eq hB hH hPT σ hω hs hp₀]
  exact
    (isTwoBlockAlternatingTrajectory_exactDigitalAlgOptIter hB hH hPT σ hω hs hp₀).monotone_value

/-- Unconditional convergence of the exact ZF energy-efficiency sequence generated by
`exactDigitalAlgOptIter` to its finite supremum whenever $B \ge 0$, $\omega \ge 0$, and
$\mathcal{P}_s > 0$. -/
theorem energyEfficiency_exactDigitalAlgOptIter_tendsto {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) :
    Filter.Tendsto
      (fun n : ℕ ↦
        energyEfficiency B H
          (zfBeamformer H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n))
          σ (fun _ ↦ ω) P_B P_R L P_U)
      Filter.atTop
      (nhds (⨆ n : ℕ,
        energyEfficiency B H
          (zfBeamformer H (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ n))
          σ (fun _ ↦ ω) P_B P_R L P_U)) := by
  obtain ⟨p_max, _, hMax⟩ := exists_isMaxOn_energyEfficiency_zfBeamformer B hH hPT σ hω hs
  have hEq := energyEfficiency_exactDigitalAlgOptIter_eq hB hH hPT σ hω hs hp₀
  rw [hEq]
  refine (isTwoBlockAlternatingTrajectory_exactDigitalAlgOptIter
    hB hH hPT σ hω hs hp₀).tendsto_value
    (U := energyEfficiency B H (zfBeamformer H p_max) σ (fun _ ↦ ω) P_B P_R L P_U) fun n ↦ ?_
  rw [← congrFun hEq n]
  exact hMax (isFeasibleZFPower_exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U hp₀ n).1

/-- Sequential compactness extraction for `exactDigitalAlgOptIter`: the iterate sequence admits a
strictly monotone subsequence converging to a feasible cluster point. -/
theorem exists_subseq_tendsto_exactDigitalAlgOptIter {K N Na M : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    (B σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) :
    ∃ p_star ∈ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto
          (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ ∘ φ)
          Filter.atTop (nhds p_star) :=
  (isCompact_isFeasibleZFPower hH P_T).tendsto_subseq
    fun n ↦ (isFeasibleZFPower_exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U hp₀ n).1

/-- Continuity of `exactZFOptimalQuadMultiplier` on $\{p \mid \forall k,\, p_k \ge 0\}$ when
$\omega \ge 0$ and $\mathcal{P}_s > 0$. -/
theorem continuousOn_exactZFOptimalQuadMultiplier {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U) :
    ContinuousOn
      (fun p : Fin K → ℝ ↦ exactZFOptimalQuadMultiplier B H p σ ω P_B P_R L P_U)
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hEq :
      (fun p : Fin K → ℝ ↦ exactZFOptimalQuadMultiplier B H p σ ω P_B P_R L P_U) =
        fun p ↦
          Real.sqrt (B * zfPowerAllocNum p σ) /
            totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p) := by
    ext p
    rw [exactZFOptimalQuadMultiplier_def, quadraticTransformOpt_apply]
  rw [hEq]
  exact ContinuousOn.div
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (continuousOn_zfPowerAllocNum σ)))
    (continuousOn_totalPower_zfBeamformer H ω P_B P_R L P_U)
    fun p _ ↦ (totalPower_pos (zfBeamformer H p) (fun _ ↦ hω) hs).ne'

/-- Cluster-point optimality for the concrete exact-ZF Algorithm 1 iterate sequence
`exactDigitalAlgOptIter`: along any strictly monotone subsequence $\varphi$ converging to $p^\star$,
$p^\star$ is feasible, the multipliers converge to `exactZFOptimalQuadMultiplier B H p_star σ ω P_B
P_R L P_U`, and $p^\star$ globally maximizes `exactZFQuadTransformObj` at that multiplier over the
feasible ZF power set. -/
theorem clusterPoint_exactDigitalAlgOptIter {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) {p_star : Fin K → ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hp_tendsto :
      Filter.Tendsto
        (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ ∘ φ)
        Filter.atTop (nhds p_star)) :
    IsFeasibleZFPower H P_T p_star ∧
    Filter.Tendsto
      (fun n ↦
        exactZFOptimalQuadMultiplier B H
          (exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀ (φ n)) σ ω P_B P_R L P_U)
      Filter.atTop (nhds (exactZFOptimalQuadMultiplier B H p_star σ ω P_B P_R L P_U)) ∧
    IsMaxOn
      (fun p ↦
        exactZFQuadTransformObj B H p
          (exactZFOptimalQuadMultiplier B H p_star σ ω P_B P_R L P_U) σ ω P_B P_R L P_U)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} p_star := by
  let p_seq := exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U p₀
  let y_seq : ℕ → ℝ := fun n ↦ exactZFOptimalQuadMultiplier B H (p_seq n) σ ω P_B P_R L P_U
  let y_star : ℝ := exactZFOptimalQuadMultiplier B H p_star σ ω P_B P_R L P_U
  have hp_feas : ∀ m : ℕ, IsFeasibleZFPower H P_T (p_seq m) := fun m ↦
    (isFeasibleZFPower_exactDigitalAlgOptIter hH hPT B σ ω P_B P_R L P_U hp₀ m).1
  have hp_star : IsFeasibleZFPower H P_T p_star :=
    (isClosed_isFeasibleZFPower H P_T).mem_of_tendsto hp_tendsto
      (Filter.Eventually.of_forall fun n ↦ hp_feas (φ n))
  have hy_tendsto : Filter.Tendsto (fun n ↦ y_seq (φ n)) Filter.atTop (nhds y_star) :=
    tendsto_of_continuousOn_nonneg
      (continuousOn_exactZFOptimalQuadMultiplier B H σ hω hs)
      (fun n ↦ isFeasibleZFPower_nonneg (hp_feas (φ n)))
      (isFeasibleZFPower_nonneg hp_star) hp_tendsto
  refine ⟨hp_star, hy_tendsto, fun p' hp' ↦ ?_⟩
  have hMono := energyEfficiency_exactDigitalAlgOptIter_monotone hB hH hPT σ hω hs hp₀
  have hle : ∀ n : ℕ,
      exactZFQuadTransformObj B H p' (y_seq (φ n)) σ ω P_B P_R L P_U ≤
        energyEfficiency B H (zfBeamformer H (p_seq (φ (n + 1)))) σ (fun _ ↦ ω)
          P_B P_R L P_U := fun n ↦
    calc exactZFQuadTransformObj B H p' (y_seq (φ n)) σ ω P_B P_R L P_U
        ≤ exactZFQuadTransformObj B H (p_seq (φ n + 1)) (y_seq (φ n)) σ ω P_B P_R L P_U := by
          rw [show p_seq (φ n + 1) = exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U (y_seq (φ n))
            from exactDigitalAlgOptIter_succ hH hPT B σ ω P_B P_R L P_U p₀ (φ n)]
          exact isMaxOn_exactDigitalAlgOptStep hH hPT B σ ω P_B P_R L P_U (y_seq (φ n)) hp'
      _ ≤ energyEfficiency B H (zfBeamformer H (p_seq (φ n + 1))) σ (fun _ ↦ ω)
            P_B P_R L P_U :=
          exactZFQuadTransformObj_le_energyEfficiency hB hH
            (isFeasibleZFPower_nonneg (hp_feas (φ n + 1))) (y_seq (φ n)) σ hω hs
      _ ≤ energyEfficiency B H (zfBeamformer H (p_seq (φ (n + 1)))) σ (fun _ ↦ ω)
            P_B P_R L P_U := hMono (hφ (Nat.lt_succ_self n))
  have hlhs :
      Filter.Tendsto (fun n ↦ exactZFQuadTransformObj B H p' (y_seq (φ n)) σ ω P_B P_R L P_U)
        Filter.atTop (nhds (exactZFQuadTransformObj B H p' y_star σ ω P_B P_R L P_U)) := by
    simp only [exactZFQuadTransformObj_def]
    exact ((continuous_quadraticTransform_right (B * zfPowerAllocNum p' σ)
      (totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p'))).tendsto y_star).comp
      hy_tendsto
  have hrhs :
      Filter.Tendsto
        (fun n ↦
          energyEfficiency B H (zfBeamformer H (p_seq (φ (n + 1)))) σ (fun _ ↦ ω)
            P_B P_R L P_U)
        Filter.atTop (nhds (exactZFQuadTransformObj B H p_star y_star σ ω P_B P_R L P_U)) := by
    have hp_shift :
        Filter.Tendsto (fun n ↦ p_seq (φ (n + 1))) Filter.atTop (nhds p_star) :=
      hp_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
    have hEE :=
      tendsto_of_continuousOn_nonneg
        (continuousOn_energyEfficiency_zfBeamformer B hH σ hω hs)
        (fun n ↦ isFeasibleZFPower_nonneg (hp_feas (φ (n + 1))))
        (isFeasibleZFPower_nonneg hp_star) hp_shift
    have hOpt :
        energyEfficiency B H (zfBeamformer H p_star) σ (fun _ ↦ ω) P_B P_R L P_U =
          exactZFQuadTransformObj B H p_star y_star σ ω P_B P_R L P_U :=
      (exactZFQuadTransformObj_optimal hB hH (isFeasibleZFPower_nonneg hp_star) σ hω hs).symm
    rwa [← hOpt]
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hle)

end Papers.arxiv_2011_08473

end
