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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2011_08473.AnalogBeamforming

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Feasible Set Compactness and Alternating EEM Trajectory Convergence

This module formalizes topological closedness, boundedness, and compactness of the digital,
discrete RIS, and joint hybrid beamforming feasible sets, continuity and maximizer existence for
the digital, RIS, and joint energy-efficiency problems, and global convergence and cluster-point
block-coordinate optimality of the concrete callback-free alternating EEM algorithm under standard
Lean axioms (`arXiv:2011.08473v1`).

## Main declarations

* **Feasible Set Compactness, Objective Continuity, and Maximizer Existence**:
  `isClosed_isFeasibleDigital`, `isBounded_isFeasibleDigital`, `isCompact_isFeasibleDigital`,
  `isCompact_isFeasibleRIS`, `isCompact_isFeasibleHBF`, `continuous_energyEfficiency`,
  `continuous_energyEfficiency_digital`, `continuous_energyEfficiency_hbf`,
  `exists_optimal_digitalSubproblem`, `exists_optimal_risSubproblem`, `exists_optimal_hbf`.
* **Concrete Callback-Free Alternating EEM Algorithm**: `eemConcreteStepV`,
  `isFeasibleDigital_eemConcreteStepV`, `isMaxOn_eemConcreteStepV`, `eemConcreteStepQ`,
  `isFeasibleRIS_eemConcreteStepQ`, `isMaxOn_eemConcreteStepQ`, `eemConcreteV`, `eemConcreteQ`,
  `eemConcreteV_zero`, `eemConcreteV_succ`, `eemConcreteQ_zero`, `eemConcreteQ_succ`,
  `isFeasibleHBF_eemConcrete`, `isTwoBlockAlternatingTrajectory_eemConcrete`,
  `eemConcrete_monotone`, `eemConcrete_tendsto`, `eemConcrete_exists_stopping_step`,
  `exists_subseq_tendsto_eemConcrete`, `clusterPoint_eemConcrete`,
  `exists_clusterPoint_eemConcrete`.

## Source correspondence

* `arXiv:2011.08473v1`, Section III (Eqs. (10), (11a), (12a)) and
  Section IV-C: compact feasible sets, continuous energy-efficiency objective, subproblem and
  joint maximizer attainment, and alternating EEM monotone convergence and cluster-point
  stationarity.

## Formalization notes

None in the results proved in this module; see `Papers.arxiv_2011_08473.AnalogBeamforming` for
discrete phase quantization, coordinate-sweep local optimality, and the intended-domain witness.
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate

/-! ### Feasible Set Compactness, Objective Continuity, and Maximizer Existence -/

section
open scoped Matrix.Norms.Elementwise

private theorem continuous_matrix_apply {X m n : Type*} [TopologicalSpace X]
    [Finite m] [Finite n] {f : X → Matrix m n ℂ} (hf : Continuous f) (i : m) (j : n) :
    Continuous (fun x ↦ f x i j) := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  have hLip : LipschitzWith 1 (fun A : Matrix m n ℂ ↦ A i j) :=
    lipschitzWith_iff_norm_sub_le.mpr fun A B ↦ by
      rw [NNReal.coe_one, one_mul]
      simpa [Matrix.sub_apply] using Matrix.norm_apply_le_norm (A - B)
  exact hLip.continuous.comp hf

private theorem continuous_of_matrix_entries {X m n : Type*} [TopologicalSpace X]
    [Finite m] [Finite n] {f : X → Matrix m n ℂ}
    (hf : ∀ i j, Continuous (fun x ↦ f x i j)) : Continuous f := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  have hinv : Continuous (fun g : m × n → ℂ ↦ Matrix.of (fun i j ↦ g (i, j))) :=
    (lipschitzWith_iff_norm_sub_le (C := 1)).mpr (fun g₁ g₂ ↦ by
      rw [NNReal.coe_one, one_mul, Matrix.norm_le_iff (norm_nonneg _)]
      intro i j
      exact norm_le_pi_norm (g₁ - g₂) (i, j)) |>.continuous
  exact hinv.comp (continuous_pi fun p ↦ hf p.1 p.2)

private theorem continuous_sum_finset {X ι M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_matrix_mul {X l m n : Type*} [TopologicalSpace X]
    [Finite l] [Fintype m] [Finite n] {A : X → Matrix l m ℂ} {B : X → Matrix m n ℂ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ A x * B x) := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  refine continuous_of_matrix_entries fun i k ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_sum_finset Finset.univ fun j _ ↦
    (continuous_matrix_apply hA i j).mul (continuous_matrix_apply hB j k)

private theorem continuous_bsTransmitPower {K N Na : ℕ} (n : Fin N) :
    Continuous (fun V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ ↦ bsTransmitPower V_D n) := by
  have hEq :
      (fun V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ ↦ bsTransmitPower V_D n) =
        fun V_D ↦ ∑ a : Fin Na, ∑ k : Fin K, ‖V_D (n, a) k‖ ^ 2 := by
    ext V_D; exact bsTransmitPower_eq_sum_norm_sq V_D n
  rw [hEq]
  exact continuous_sum_finset Finset.univ fun a _ ↦
    continuous_sum_finset Finset.univ fun k _ ↦
      (continuous_matrix_apply continuous_id (n, a) k).norm.pow 2

private theorem entry_norm_le_of_isFeasibleDigital {K N Na : ℕ}
    {P_T : Fin N → ℝ} {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    (hV : IsFeasibleDigital P_T V_D) (na : Fin N × Fin Na) (k : Fin K) :
    ‖V_D na k‖ ≤ Real.sqrt (max 0 (∑ n' : Fin N, P_T n')) := by
  rcases na with ⟨n, a⟩
  have hsq : ‖V_D (n, a) k‖ ^ 2 ≤ max 0 (∑ n' : Fin N, P_T n') := by
    have h1 : ‖V_D (n, a) k‖ ^ 2 ≤ ∑ k' : Fin K, ‖V_D (n, a) k'‖ ^ 2 :=
      Finset.single_le_sum (f := fun k' : Fin K ↦ ‖V_D (n, a) k'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k' : Fin K, ‖V_D (n, a) k'‖ ^ 2 ≤ bsTransmitPower V_D n := by
      rw [bsTransmitPower_eq_sum_norm_sq]
      exact Finset.single_le_sum (f := fun a' : Fin Na ↦ ∑ k' : Fin K, ‖V_D (n, a') k'‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have h3 : bsTransmitPower V_D n ≤ ∑ n' : Fin N, bsTransmitPower V_D n' :=
      Finset.single_le_sum (fun n' _ ↦ bsTransmitPower_nonneg V_D n') (Finset.mem_univ n)
    have h4 : ∑ n' : Fin N, bsTransmitPower V_D n' ≤ ∑ n' : Fin N, P_T n' :=
      Finset.sum_le_sum fun n' _ ↦ hV n'
    exact h1.trans (h2.trans (h3.trans (h4.trans (le_max_right 0 _))))
  calc ‖V_D (n, a) k‖ = Real.sqrt (‖V_D (n, a) k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (max 0 (∑ n' : Fin N, P_T n')) := Real.sqrt_le_sqrt hsq

/-- Closedness of the feasible digital beamformer set
$\{\mathbf{V}_D \mid \forall n,\, p_t^{(n)}(\mathbf{V}_D) \le P_T^{(n)}\}$. -/
theorem isClosed_isFeasibleDigital {K N Na : ℕ} (P_T : Fin N → ℝ) :
    IsClosed {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D} := by
  have hEq :
      {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D} =
        ⋂ n : Fin N,
          {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | bsTransmitPower V_D n ≤ P_T n} := by
    ext V_D; simp [isFeasibleDigital_def]
  rw [hEq]
  exact isClosed_iInter fun n ↦ isClosed_le (continuous_bsTransmitPower n) continuous_const

/-- Boundedness of the feasible digital beamformer set under the per-BS power constraints. -/
theorem isBounded_isFeasibleDigital {K N Na : ℕ} (P_T : Fin N → ℝ) :
    Bornology.IsBounded
      {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D} := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (max 0 (∑ n' : Fin N, P_T n')), fun V_D hV ↦ ?_⟩
  rw [Matrix.norm_le_iff (Real.sqrt_nonneg _)]
  exact entry_norm_le_of_isFeasibleDigital hV

/-- Compactness of the feasible digital beamformer set
$\{\mathbf{V}_D \in \mathbb{C}^{NN_a \times K} \mid \mathrm{IsFeasibleDigital}\ P_T\
\mathbf{V}_D\}$. -/
theorem isCompact_isFeasibleDigital {K N Na : ℕ} (P_T : Fin N → ℝ) :
    IsCompact {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_isFeasibleDigital P_T) (isBounded_isFeasibleDigital P_T)

/-- Compactness of the finite $b$-bit discrete RIS phase-shift configuration set. -/
theorem isCompact_isFeasibleRIS {M L : ℕ} (b : ℕ) :
    IsCompact {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q} := by
  have hEq :
      {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q} =
        Set.range (risPhaseConfigMatrix b) := by
    ext Q
    simp only [Set.mem_ofPred_eq, isFeasibleRIS_def, Set.mem_range, risPhaseConfigMatrix_def]
    exact ⟨fun ⟨idx, h⟩ ↦ ⟨idx, h.symm⟩, fun ⟨idx, h⟩ ↦ ⟨idx, h.symm⟩⟩
  rw [hEq]
  exact (Set.finite_range (risPhaseConfigMatrix b)).isCompact

/-- Compactness of the joint hybrid beamforming feasible set. -/
theorem isCompact_isFeasibleHBF {K N Na M L : ℕ} (P_T : Fin N → ℝ) (b : ℕ) :
    IsCompact {p : Matrix (Fin N × Fin Na) (Fin K) ℂ ×
        Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ |
      IsFeasibleHBF P_T b p.1 p.2} := by
  have hEq :
      {p : Matrix (Fin N × Fin Na) (Fin K) ℂ ×
          Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ |
        IsFeasibleHBF P_T b p.1 p.2} =
        {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D} ×ˢ
          {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q} := by
    ext p; rfl
  rw [hEq]
  exact (isCompact_isFeasibleDigital P_T).prod (isCompact_isFeasibleRIS b)

/-- Joint continuity of the system energy efficiency
$(\mathbf{H}, \mathbf{V}_D) \mapsto \eta(B, \mathbf{H}, \mathbf{V}_D, \sigma, \omega, P_B,
P_R, L, P_U)$ whenever $\sigma \neq 0$, $\omega_n \ge 0$, and $\mathcal{P}_s > 0$. -/
theorem continuous_energyEfficiency {K N Na M : ℕ}
    (B : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U) :
    Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
        Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
      energyEfficiency B p.1 p.2 σ ω P_B P_R L P_U) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hGain : ∀ k k' : Fin K,
      Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
          Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        userChannelGain p.1 p.2 k k') := fun k k' ↦ by
    simp_rw [userChannelGain_def]
    exact continuous_matrix_apply (continuous_matrix_mul continuous_fst continuous_snd) k k'
  have hInterf : ∀ k : Fin K,
      Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
          Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        interferencePower p.1 p.2 k) := fun k ↦ by
    have hEq :
        (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ × Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
          interferencePower p.1 p.2 k) =
          fun p ↦ ∑ k' ∈ Finset.univ.erase k, ‖userChannelGain p.1 p.2 k k'‖ ^ 2 := by
      funext p; exact interferencePower_def p.1 p.2 k
    rw [hEq]
    exact continuous_sum_finset (Finset.univ.erase k) fun k' _ ↦ (hGain k k').norm.pow 2
  have hSINR : ∀ k : Fin K,
      Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
          Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        userSINR p.1 p.2 σ k) := fun k ↦ by
    have hEq :
        (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ × Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
          userSINR p.1 p.2 σ k) =
          fun p ↦ ‖userChannelGain p.1 p.2 k k‖ ^ 2 /
            (interferencePower p.1 p.2 k + σ ^ 2) := by
      ext p; exact userSINR_def p.1 p.2 σ k
    rw [hEq]
    exact ((hGain k k).norm.pow 2).div ((hInterf k).add continuous_const) fun p ↦
      (add_pos_of_nonneg_of_pos (interferencePower_nonneg p.1 p.2 k) hσ2).ne'
  have hRate : ∀ k : Fin K,
      Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
          Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        userRate p.1 p.2 σ k) := fun k ↦ by
    have hEq :
        (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ × Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
          userRate p.1 p.2 σ k) =
          fun p ↦ Real.log (1 + userSINR p.1 p.2 σ k) / Real.log 2 := by
      ext p; rw [userRate_def, Real.logb]
    rw [hEq]
    exact (Continuous.log (continuous_const.add (hSINR k)) fun p ↦
      (by linarith [userSINR_nonneg p.1 p.2 σ k] :
        0 < 1 + userSINR p.1 p.2 σ k).ne').div_const (Real.log 2)
  have hSumRate :
      Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
          Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        sumRate p.1 p.2 σ) := by
    have hEq :
        (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ × Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
          sumRate p.1 p.2 σ) =
          fun p ↦ ∑ k : Fin K, userRate p.1 p.2 σ k := by
      funext p; exact sumRate_def p.1 p.2 σ
    rw [hEq]
    exact continuous_sum_finset Finset.univ fun k _ ↦ hRate k
  have hTotPower :
      Continuous (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ ×
          Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        totalPower ω P_B P_R L P_U p.2) := by
    have hEq :
        (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ × Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
          totalPower ω P_B P_R L P_U p.2) =
          fun p ↦ (∑ n : Fin N, ω n * bsTransmitPower p.2 n) + staticPower P_B P_R L P_U := by
      ext p; exact totalPower_eq_weighted_transmit_add_staticPower ω P_B P_R L P_U p.2
    rw [hEq]
    exact (continuous_sum_finset Finset.univ fun n _ ↦
      continuous_const.mul ((continuous_bsTransmitPower n).comp continuous_snd)).add
      continuous_const
  have hEq :
      (fun p : Matrix (Fin K) (Fin N × Fin Na) ℂ × Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
        energyEfficiency B p.1 p.2 σ ω P_B P_R L P_U) =
        fun p ↦ B * sumRate p.1 p.2 σ / totalPower ω P_B P_R L P_U p.2 := by
    ext p; exact energyEfficiency_def B p.1 p.2 σ ω P_B P_R L P_U
  rw [hEq]
  exact (continuous_const.mul hSumRate).div hTotPower fun p ↦
    (totalPower_pos p.2 hω hPs).ne'

/-- Continuity of the digital beamforming subproblem objective
$\mathbf{V}_D \mapsto \eta(B, \mathbf{H}, \mathbf{V}_D, \sigma, \omega, P_B, P_R, L, P_U)$ for
fixed channel $\mathbf{H}$. -/
theorem continuous_energyEfficiency_digital {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U) :
    Continuous (fun V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ ↦
      energyEfficiency B H V_D σ ω P_B P_R L P_U) :=
  (continuous_energyEfficiency B hσ hω hPs).comp (continuous_const.prodMk continuous_id)

/-- Joint continuity of the hybrid beamforming objective
$(\mathbf{V}_D, \mathbf{Q}) \mapsto \eta(B, \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q}
\mathbf{H}_{BR}, \mathbf{V}_D, \sigma, \omega, P_B, P_R, L, P_U)$. -/
theorem continuous_energyEfficiency_hbf {K N Na M L : ℕ}
    (B : ℝ) (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0)
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U) :
    Continuous (fun p : Matrix (Fin N × Fin Na) (Fin K) ℂ ×
        Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ ↦
      energyEfficiency B (equivChannel H_D H_RU p.2 H_BR) p.1 σ ω P_B P_R L P_U) := by
  have hEquiv :
      Continuous (fun Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ ↦
        equivChannel H_D H_RU Q H_BR) := by
    have hEq :
        (fun Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ ↦
          equivChannel H_D H_RU Q H_BR) =
          fun Q ↦ H_D + H_RUᴴ * Q * H_BR := by
      funext Q; exact equivChannel_def H_D H_RU Q H_BR
    rw [hEq]
    exact continuous_const.add
      (continuous_matrix_mul (continuous_matrix_mul continuous_const continuous_id)
        continuous_const)
  exact (continuous_energyEfficiency B hσ hω hPs).comp
    ((hEquiv.comp continuous_snd).prodMk continuous_fst)

/-- **Existence of an optimal digital beamformer** for the digital beamforming subproblem
Eq. (11a) with fixed channel $\mathbf{H}$, whenever $P_T^{(n)} \ge 0$, $\sigma \neq 0$,
$\omega_n \ge 0$, and $\mathcal{P}_s > 0$. -/
theorem exists_optimal_digitalSubproblem {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    {σ : ℝ} (hσ : σ ≠ 0)
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U) :
    ∃ V_D_star ∈ {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D},
      IsMaxOn (fun V_D ↦ energyEfficiency B H V_D σ ω P_B P_R L P_U)
        {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D} V_D_star :=
  (isCompact_isFeasibleDigital P_T).exists_isMaxOn ⟨0, isFeasibleDigital_zero hPT⟩
    (continuous_energyEfficiency_digital B H hσ hω hPs).continuousOn

/-- **Existence of an optimal $b$-bit discrete RIS phase-shift matrix** for the RIS-based analog
beamforming subproblem Eq. (12a) with fixed digital beamformer $\mathbf{V}_D$. -/
theorem exists_optimal_risSubproblem {K N Na M L : ℕ}
    (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (P_U : Fin K → ℝ) :
    ∃ Q_star ∈ {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q},
      IsMaxOn
        (fun Q ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U)
        {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q} Q_star := by
  obtain ⟨idx_star, _, hMax⟩ := Finset.exists_max_image Finset.univ
    (fun idx : Fin M × Fin L → Fin (2 ^ b) ↦
      energyEfficiency B (equivChannel H_D H_RU (risPhaseConfigMatrix b idx) H_BR)
        V_D σ ω P_B P_R L P_U)
    ⟨fun _ ↦ ⟨0, by positivity⟩, Finset.mem_univ _⟩
  refine ⟨risPhaseConfigMatrix b idx_star, isFeasibleRIS_risPhaseConfigMatrix b idx_star, ?_⟩
  rintro Q ⟨idx, rfl⟩
  rw [← risPhaseConfigMatrix_def]
  exact hMax idx (Finset.mem_univ idx)

/-- **Global maximizer existence for the joint hybrid beamforming problem Eq. (10)**: over
the compact nonempty joint feasible set `IsFeasibleHBF P_T b`, `energyEfficiency` attains its
global maximum at a jointly feasible pair $(\mathbf{V}_D^\star, \mathbf{Q}^\star)$. -/
theorem exists_optimal_hbf {K N Na M L : ℕ}
    (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n)
    {σ : ℝ} (hσ : σ ≠ 0)
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U) :
    ∃ V_D_star Q_star, IsFeasibleHBF P_T b V_D_star Q_star ∧
      ∀ V_D Q, IsFeasibleHBF P_T b V_D Q →
        energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D_star σ ω P_B P_R L P_U := by
  obtain ⟨⟨V_D_star, Q_star⟩, hFeas, hMax⟩ :=
    (isCompact_isFeasibleHBF P_T b).exists_isMaxOn
      ⟨(0, 1), isFeasibleDigital_zero hPT, isFeasibleRIS_one b⟩
      (continuous_energyEfficiency_hbf B H_D H_RU H_BR hσ hω hPs).continuousOn
  exact ⟨V_D_star, Q_star, hFeas, fun V_D Q hVQ ↦ hMax (show (V_D, Q) ∈ _ from hVQ)⟩

/-! ### Concrete Callback-Free Alternating EEM Algorithm -/

/-- Exact digital beamforming subproblem maximizer step for fixed RIS phase-shift matrix
$\mathbf{Q}$. -/
noncomputable def eemConcreteStepV {K N Na M L : ℕ} (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) : Matrix (Fin N × Fin Na) (Fin K) ℂ :=
  Classical.choose
    (exists_optimal_digitalSubproblem B (equivChannel H_D H_RU Q H_BR) hPT hσ hω hPs)

theorem isFeasibleDigital_eemConcreteStepV {K N Na M L : ℕ} (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    IsFeasibleDigital P_T (eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs Q) :=
  (Classical.choose_spec
    (exists_optimal_digitalSubproblem B (equivChannel H_D H_RU Q H_BR) hPT hσ hω hPs)).1

theorem isMaxOn_eemConcreteStepV {K N Na M L : ℕ} (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    IsMaxOn
      (fun V_D ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U)
      {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D}
      (eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs Q) :=
  (Classical.choose_spec
    (exists_optimal_digitalSubproblem B (equivChannel H_D H_RU Q H_BR) hPT hσ hω hPs)).2

/-- Exact RIS discrete phase-shift subproblem maximizer step for fixed digital beamformer
$\mathbf{V}_D$. -/
noncomputable def eemConcreteStepQ {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (σ : ℝ) (ω P_B : Fin N → ℝ)
    (P_R : Fin M → ℝ) (P_U : Fin K → ℝ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ :=
  Classical.choose
    (exists_optimal_risSubproblem b B H_D H_RU H_BR V_D σ ω P_B P_R P_U)

theorem isFeasibleRIS_eemConcreteStepQ {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (σ : ℝ) (ω P_B : Fin N → ℝ)
    (P_R : Fin M → ℝ) (P_U : Fin K → ℝ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    IsFeasibleRIS b (eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U V_D) :=
  (Classical.choose_spec
    (exists_optimal_risSubproblem b B H_D H_RU H_BR V_D σ ω P_B P_R P_U)).1

theorem isMaxOn_eemConcreteStepQ {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) (σ : ℝ) (ω P_B : Fin N → ℝ)
    (P_R : Fin M → ℝ) (P_U : Fin K → ℝ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    IsMaxOn
      (fun Q ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U)
      {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q}
      (eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U V_D) :=
  (Classical.choose_spec
    (exists_optimal_risSubproblem b B H_D H_RU H_BR V_D σ ω P_B P_R P_U)).2

private noncomputable def eemConcretePair {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    ℕ → Matrix (Fin N × Fin Na) (Fin K) ℂ × Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ
  | 0 => (V₀, Q₀)
  | n + 1 =>
    let V_next :=
      eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs
        (eemConcretePair b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n).2
    (V_next, eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U V_next)

/-- Concrete callback-free alternating EEM digital beamformer iterate $\mathbf{V}_D^{(n)}$. -/
noncomputable def eemConcreteV {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) (n : ℕ) :
    Matrix (Fin N × Fin Na) (Fin K) ℂ :=
  (eemConcretePair b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n).1

/-- Concrete callback-free alternating EEM RIS phase-shift matrix iterate $\mathbf{Q}^{(n)}$. -/
noncomputable def eemConcreteQ {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) (n : ℕ) :
    Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ :=
  (eemConcretePair b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n).2

@[simp]
theorem eemConcreteV_zero {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ 0 = V₀ := by rfl

@[simp]
theorem eemConcreteQ_zero {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ 0 = Q₀ := by rfl

@[simp]
theorem eemConcreteV_succ {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) (n : ℕ) :
    eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (n + 1) =
      eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs
        (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n) := by rfl

@[simp]
theorem eemConcreteQ_succ {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) (n : ℕ) :
    eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (n + 1) =
      eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U
        (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (n + 1)) := by rfl

/-- Joint hybrid beamforming feasibility of every iterate `(eemConcreteV ... n, eemConcreteQ ... n)`
of the concrete alternating EEM algorithm. -/
theorem isFeasibleHBF_eemConcrete {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) :
    ∀ n : ℕ, IsFeasibleHBF P_T b
      (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n)
      (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n) := by
  intro n
  cases n with
  | zero => exact hVQ₀
  | succ _ =>
    exact ⟨isFeasibleDigital_eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs _,
      isFeasibleRIS_eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U _⟩

/-- The concrete alternating EEM iterate sequence forms a two-block alternating maximization
trajectory (`IsTwoBlockAlternatingTrajectory`) for `energyEfficiency`. -/
theorem isTwoBlockAlternatingTrajectory_eemConcrete {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) :
    IsTwoBlockAlternatingTrajectory
      (fun V_D Q ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U)
      {V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ | IsFeasibleDigital P_T V_D}
      {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ | IsFeasibleRIS b Q}
      (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀)
      (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀) :=
  ⟨fun n ↦ (isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ n).1,
   fun n ↦ (isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ n).2,
   fun _ _ hV' ↦ isMaxOn_eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs _ hV',
   fun _ _ hQ' ↦ isMaxOn_eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U _ hQ'⟩

/-- Monotone non-decreasing energy efficiency along the concrete alternating EEM iterates. -/
theorem eemConcrete_monotone {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) :
    Monotone (fun n : ℕ ↦
      energyEfficiency B
        (equivChannel H_D H_RU
          (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n) H_BR)
        (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n)
        σ ω P_B P_R L P_U) :=
  (isTwoBlockAlternatingTrajectory_eemConcrete
    b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀).monotone_value

/-- Unconditional convergence of the concrete alternating EEM objective sequence to its finite
supremum. -/
theorem eemConcrete_tendsto {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) :
    Filter.Tendsto
      (fun n : ℕ ↦
        energyEfficiency B
          (equivChannel H_D H_RU
            (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n) H_BR)
          (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n)
          σ ω P_B P_R L P_U)
      Filter.atTop
      (nhds (⨆ n : ℕ,
        energyEfficiency B
          (equivChannel H_D H_RU
            (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n) H_BR)
          (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ n)
          σ ω P_B P_R L P_U)) := by
  obtain ⟨V_star, Q_star, _, hMax⟩ :=
    exists_optimal_hbf b B H_D H_RU H_BR hPT hσ hω hPs
  exact (isTwoBlockAlternatingTrajectory_eemConcrete
    b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀).tendsto_value
    (U := energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_star σ ω P_B P_R L P_U)
    fun n ↦ hMax _ _ (isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ n)

/-- Finite-$\varepsilon$ stopping-step guarantee for the concrete alternating EEM algorithm: for
every $\varepsilon > 0$, there exists an iteration $\zeta \ge 1$ satisfying
$0 \le \eta^{(\zeta)} - \eta^{(\zeta - 1)} \le \varepsilon$. -/
theorem eemConcrete_exists_stopping_step {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℕ, 1 ≤ ζ ∧
      0 ≤ energyEfficiency B
            (equivChannel H_D H_RU
              (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ ζ) H_BR)
            (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ ζ)
            σ ω P_B P_R L P_U -
          energyEfficiency B
            (equivChannel H_D H_RU
              (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (ζ - 1)) H_BR)
            (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (ζ - 1))
            σ ω P_B P_R L P_U ∧
      energyEfficiency B
            (equivChannel H_D H_RU
              (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ ζ) H_BR)
            (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ ζ)
            σ ω P_B P_R L P_U -
          energyEfficiency B
            (equivChannel H_D H_RU
              (eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (ζ - 1)) H_BR)
            (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (ζ - 1))
            σ ω P_B P_R L P_U ≤ ε := by
  obtain ⟨V_star, Q_star, _, hMax⟩ :=
    exists_optimal_hbf b B H_D H_RU H_BR hPT hσ hω hPs
  refine eem_sequence_exists_stopping_step
    (eemConcrete_monotone b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀)
    ⟨energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_star σ ω P_B P_R L P_U, ?_⟩ hε
  rintro _ ⟨n, rfl⟩
  exact hMax _ _ (isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ n)

/-- Sequential compactness extraction for the concrete alternating EEM iterates: the pair
sequence $(\mathbf{V}_D^{(n)}, \mathbf{Q}^{(n)})$ admits a strictly monotone subsequence
converging to a jointly feasible cluster point $(\mathbf{V}_D^\star, \mathbf{Q}^\star)$. -/
theorem exists_subseq_tendsto_eemConcrete {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) :
    ∃ V_star Q_star, IsFeasibleHBF P_T b V_star Q_star ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto
          (fun n ↦ (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (φ n),
            eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (φ n)))
          Filter.atTop (nhds (V_star, Q_star)) := by
  have : FirstCountableTopology
      (Matrix (Fin N × Fin Na) (Fin K) ℂ × Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :=
    UniformSpace.firstCountableTopology _
  obtain ⟨⟨V_star, Q_star⟩, hFeas, φ, hφ, hTendsto⟩ :=
    (isCompact_isFeasibleHBF P_T b).tendsto_subseq
      (fun n ↦ isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ n)
  exact ⟨V_star, Q_star, hFeas, φ, hφ, hTendsto⟩

/-- **Block-coordinate optimality of cluster points of the concrete alternating EEM algorithm**:
along any strictly monotone subsequence $\varphi$ converging to a cluster point
$(\mathbf{V}_D^\star, \mathbf{Q}^\star)$ of the concrete alternating EEM sequence,
$(\mathbf{V}_D^\star, \mathbf{Q}^\star)$ is jointly feasible and simultaneously globally optimal
for both the digital beamforming subproblem (given $\mathbf{Q}^\star$) and the discrete RIS
phase-shift subproblem (given $\mathbf{V}_D^\star$). -/
theorem clusterPoint_eemConcrete {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀)
    {V_star : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q_star : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hTendsto :
      Filter.Tendsto
        (fun n ↦ (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (φ n),
          eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (φ n)))
        Filter.atTop (nhds (V_star, Q_star))) :
    IsFeasibleHBF P_T b V_star Q_star ∧
      (∀ V_D, IsFeasibleDigital P_T V_D →
        energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_star σ ω P_B P_R L P_U) ∧
      (∀ Q, IsFeasibleRIS b Q →
        energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_star σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_star σ ω P_B P_R L P_U) := by
  let V_seq := eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀
  let Q_seq := eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀
  have hFeas : IsFeasibleHBF P_T b V_star Q_star :=
    (isCompact_isFeasibleHBF P_T b).isClosed.mem_of_tendsto hTendsto
      (Filter.Eventually.of_forall fun n ↦
        isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ (φ n))
  have hCont := continuous_energyEfficiency_hbf B H_D H_RU H_BR hσ hω hPs
  have hV_tendsto : Filter.Tendsto (fun n ↦ V_seq (φ n)) Filter.atTop (nhds V_star) :=
    continuous_fst.continuousAt.tendsto.comp hTendsto
  have hQ_tendsto : Filter.Tendsto (fun n ↦ Q_seq (φ n)) Filter.atTop (nhds Q_star) :=
    continuous_snd.continuousAt.tendsto.comp hTendsto
  refine ⟨hFeas, fun V_D hV ↦ ?_, fun Q hQ ↦ ?_⟩
  · have hlhs :
        Filter.Tendsto
          (fun n ↦ energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ n)) H_BR)
            V_D σ ω P_B P_R L P_U)
          Filter.atTop
          (nhds (energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D σ ω P_B P_R L P_U)) :=
      (hCont.tendsto (V_D, Q_star)).comp (tendsto_const_nhds.prodMk_nhds hQ_tendsto)
    have hrhs :
        Filter.Tendsto
          (fun n ↦ energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ (n + 1))) H_BR)
            (V_seq (φ (n + 1))) σ ω P_B P_R L P_U)
          Filter.atTop
          (nhds (energyEfficiency B (equivChannel H_D H_RU Q_star H_BR)
            V_star σ ω P_B P_R L P_U)) :=
      (hCont.tendsto (V_star, Q_star)).comp (hTendsto.comp (Filter.tendsto_add_atTop_nat 1))
    refine le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ ?_
    calc energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ n)) H_BR)
            V_D σ ω P_B P_R L P_U
        ≤ energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ n)) H_BR)
            (V_seq (φ n + 1)) σ ω P_B P_R L P_U :=
          isMaxOn_eemConcreteStepV B H_D H_RU H_BR hPT hσ hω hPs (Q_seq (φ n)) hV
      _ ≤ energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ n + 1)) H_BR)
            (V_seq (φ n + 1)) σ ω P_B P_R L P_U :=
          isMaxOn_eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U (V_seq (φ n + 1))
            (isFeasibleHBF_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ (φ n)).2
      _ ≤ energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ (n + 1))) H_BR)
            (V_seq (φ (n + 1))) σ ω P_B P_R L P_U :=
          eemConcrete_monotone b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀
            (hφ (Nat.lt_succ_self n))
  · have hlhs :
        Filter.Tendsto
          (fun n ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR)
            (V_seq (φ n)) σ ω P_B P_R L P_U)
          Filter.atTop
          (nhds (energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_star σ ω P_B P_R L P_U)) :=
      (hCont.tendsto (V_star, Q)).comp (hV_tendsto.prodMk_nhds tendsto_const_nhds)
    have hrhs :
        Filter.Tendsto
          (fun n ↦ energyEfficiency B (equivChannel H_D H_RU (Q_seq (φ n)) H_BR)
            (V_seq (φ n)) σ ω P_B P_R L P_U)
          Filter.atTop
          (nhds (energyEfficiency B (equivChannel H_D H_RU Q_star H_BR)
            V_star σ ω P_B P_R L P_U)) :=
      (hCont.tendsto (V_star, Q_star)).comp hTendsto
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hphi_pos : 1 ≤ φ n := hn.trans (hφ.id_le n)
    obtain ⟨m, hm⟩ : ∃ m, φ n = m + 1 := ⟨φ n - 1, (Nat.sub_add_cancel hphi_pos).symm⟩
    have hQeq : Q_seq (φ n) = eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U (V_seq (φ n)) := by
      simp only [Q_seq, V_seq, hm, eemConcreteQ_succ]
    dsimp only
    rw [hQeq]
    exact isMaxOn_eemConcreteStepQ b B H_D H_RU H_BR σ ω P_B P_R P_U (V_seq (φ n)) hQ

/-- **Existence of a block-coordinate optimal cluster point for the concrete alternating EEM
algorithm**: starting from any feasible pair $(\mathbf{V}_0, \mathbf{Q}_0)$, the concrete
alternating EEM sequence admits a cluster point $(\mathbf{V}_D^\star, \mathbf{Q}^\star)$ along a
strictly monotone subsequence $\varphi$ that is jointly feasible and simultaneously globally optimal
for both the digital beamforming subproblem (given $\mathbf{Q}^\star$) and the discrete RIS
phase-shift subproblem (given $\mathbf{V}_D^\star$). -/
theorem exists_clusterPoint_eemConcrete {K N Na M L : ℕ} (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ) (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ}
    (hPT : ∀ n, 0 ≤ P_T n) {σ : ℝ} (hσ : σ ≠ 0) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {P_U : Fin K → ℝ} (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    {V₀ : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q₀ : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hVQ₀ : IsFeasibleHBF P_T b V₀ Q₀) :
    ∃ V_star Q_star,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto
          (fun n ↦ (eemConcreteV b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (φ n),
            eemConcreteQ b B H_D H_RU H_BR hPT hσ hω hPs V₀ Q₀ (φ n)))
          Filter.atTop (nhds (V_star, Q_star))) ∧
      IsFeasibleHBF P_T b V_star Q_star ∧
      (∀ V_D, IsFeasibleDigital P_T V_D →
        energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_star σ ω P_B P_R L P_U) ∧
      (∀ Q, IsFeasibleRIS b Q →
        energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_star σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_star σ ω P_B P_R L P_U) := by
  obtain ⟨V_star, Q_star, _, φ, hφ, hTendsto⟩ :=
    exists_subseq_tendsto_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀
  exact ⟨V_star, Q_star, ⟨φ, hφ, hTendsto⟩,
    clusterPoint_eemConcrete b B H_D H_RU H_BR hPT hσ hω hPs hVQ₀ hφ hTendsto⟩

end

end Papers.arxiv_2011_08473

end
