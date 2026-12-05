module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, Amir
   G. Aghdam, "MinMax Mean-Field Team Approach for a Leader-Follower Network: A Saddle-Point
   Strategy", arXiv:2012.02838, https://arxiv.org/abs/2012.02838. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02838.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Orthogonal Mean-Field and Deviation Decomposition

Orthogonal decomposition of the leader-follower network dynamics, feedback strategies, pathwise
quadratic cost functional, and independent-noise quadratic expectations in Baharloo, Arabneydi,
and Aghdam (`arXiv:2012.02838`):

- **Decoupled state evolution**: decomposition of `coupledTrajectory` into the aggregate augmented
  state $(x^0_t, \bar{x}_t)$ governed by $(\bar{A}_t, \bar{B}_t)$ and the $n$ individual
  follower deviations $\breve{x}^i_t = x^i_t - \bar{x}_t$ governed by $(A_t, B_t)$
  (Equation (4)).
- **Feedback strategy decomposition**: block-matrix action of `optimalMFSStrategy` on the
  augmented state $(x^0_t, \bar{x}_t)$ and on each individual deviation $\breve{x}^i_t$
  (Equations (6)–(7)).
- **Quadratic form orthogonality**: algebraic Pythagoras identity for empirical and weighted
  averages of symmetric quadratic forms (Remark 1), and exact decoupling of `pathwiseCost` into
  deviation and augmented subsystems (Appendix A).
- **Independent zero-mean noise expectations**: trace identity
  $\mathbb{E}[(X + W)^\top M (X + W)] = \mathbb{E}[X^\top M X] + \mathrm{tr}(M\,\mathrm{Cov}(W))$
  for coordinatewise $L^2$ independent random vectors with $\mathbb{E}[W] = 0$.

## Main declarations

- `meanField_coupledTrajectory_succ`, `deviation_coupledTrajectory_succ`,
  `augState_coupledTrajectory_succ`.
- `optimalMFSStrategy_augControl`, `optimalMFSStrategy_devControl`.
- `avg_quadForm_eq_deviation_add_meanField`, `weightedAvg_quadForm_eq`,
  `pathwiseCost_eq_decoupled`.
- `integral_add_quadForm_of_indepFun_zeroMean`.

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section II: cost Equation (3) and Remark 1 (lines 176–178).
- Section III: decoupled dynamics Equation (4) and optimal MFS strategy Equations (6)–(7).
- Appendix A: decoupled cost identity (line 377) and quadratic noise expectation decomposition
  (lines 423–433).
-/

open scoped Matrix BigOperators

namespace Papers.arxiv_2012_02838

open Matrix ProbabilityTheory MeasureTheory

/-! ### Section 1: Mean-field and block-vector algebraic helpers -/

section Helpers

private lemma meanField_const {n d : ℕ} [NeZero n] (c : Fin d → ℝ) :
    meanField (fun _ : Fin n ↦ c) = c := by
  ext k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [meanField_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private lemma fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₁) (Fin n₂) ℝ)
    (C : Matrix (Fin m₂) (Fin n₁) ℝ) (D : Matrix (Fin m₂) (Fin n₂) ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  ext (k | k) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private lemma elim_dotProduct_elim {m₁ m₂ : ℕ}
    (x₁ y₁ : Fin m₁ → ℝ) (x₂ y₂ : Fin m₂ → ℝ) :
    Sum.elim x₁ x₂ ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma elim_dotProduct_fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₁) (Fin n₂) ℝ)
    (C : Matrix (Fin m₂) (Fin n₁) ℝ) (D : Matrix (Fin m₂) (Fin n₂) ℝ)
    (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ Sum.elim v₁ v₂) =
      u₁ ⬝ᵥ (A *ᵥ v₁) + u₁ ⬝ᵥ (B *ᵥ v₂) + u₂ ⬝ᵥ (C *ᵥ v₁) + u₂ ⬝ᵥ (D *ᵥ v₂) := by
  rw [fromBlocks_mulVec_elim, elim_dotProduct_elim, dotProduct_add, dotProduct_add]
  ring

private lemma dotProduct_mulVec_comm_of_isSymm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsSymm) (u v : Fin d → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  calc u ⬝ᵥ (Q *ᵥ v)
      = (u ᵥ* Q) ⬝ᵥ v := Matrix.dotProduct_mulVec u Q v
    _ = v ⬝ᵥ (u ᵥ* Q) := dotProduct_comm _ v
    _ = v ⬝ᵥ (Qᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (Q *ᵥ u) := by rw [hQ.eq]

private lemma indepFun_coord_integral_mul_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X W : Ω → ι → ℝ} (i j : ι)
    (hX : MemLp (fun ω ↦ X ω i) 2 μ) (hW : MemLp (fun ω ↦ W ω j) 2 μ)
    (hIndep : IndepFun X W μ) (hWMean : ∫ ω, W ω j ∂μ = 0) :
    ∫ ω, X ω i * W ω j ∂μ = 0 := by
  have hij : IndepFun (fun ω ↦ X ω i) (fun ω ↦ W ω j) μ :=
    hIndep.comp (measurable_pi_apply i) (measurable_pi_apply j)
  rw [IndepFun.integral_fun_mul_eq_mul_integral hij hX.aestronglyMeasurable
    hW.aestronglyMeasurable, hWMean, mul_zero]

end Helpers

public section

/-! ### Section 2: Decoupled trajectory evolution -/

section TrajectoryDecomposition

/-- One-step evolution of the follower empirical average $\bar{x}_{t+1}$ in Equation (4). -/
theorem meanField_coupledTrajectory_succ {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    let prev := coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc
    let x0 := prev.1
    let xbar := meanField prev.2
    let ubar := meanField (u t)
    let dbar := meanField (d t)
    let wbar := meanField (w t)
    meanField (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.succ).2 =
      (sys.A t + sys.S t) *ᵥ xbar + sys.B t *ᵥ ubar + sys.E t *ᵥ x0 + dbar + wbar := by
  dsimp only
  rw [coupledTrajectory_succ]
  dsimp only
  have h1 : (fun i : Fin n ↦
        sys.A t *ᵥ (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).2 i +
          sys.B t *ᵥ u t i +
          sys.S t *ᵥ meanField (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).2 +
          sys.E t *ᵥ (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).1 +
          d t i + w t i) =
      (fun i ↦ sys.A t *ᵥ (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).2 i) +
      (fun i ↦ sys.B t *ᵥ u t i) +
      (fun _ ↦ sys.S t *ᵥ
        meanField (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).2) +
      (fun _ ↦ sys.E t *ᵥ (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).1) +
      d t + w t := by
    ext i k
    simp [Pi.add_apply]
  rw [h1, meanField_add, meanField_add, meanField_add, meanField_add, meanField_add,
    ← mulVec_meanField, ← mulVec_meanField, meanField_const, meanField_const,
    Matrix.add_mulVec]
  abel

/-- One-step evolution of the individual follower deviation $\breve{x}^i_{t+1} = x^i_{t+1} -
\bar{x}_{t+1}$ in Equation (4). -/
theorem deviation_coupledTrajectory_succ {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) (i : Fin n) :
    let xt := (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc).2
    deviation (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.succ).2 i =
      sys.A t *ᵥ deviation xt i + sys.B t *ᵥ deviation (u t) i +
        deviation (d t) i + deviation (w t) i := by
  dsimp only
  rw [deviation_def, meanField_coupledTrajectory_succ, coupledTrajectory_succ]
  dsimp only
  rw [Matrix.add_mulVec, deviation_def, deviation_def, deviation_def, deviation_def,
    Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

/-- One-step evolution of the stacked aggregate state $(x^0_{t+1}, \bar{x}_{t+1})$ under the
augmented matrices $(\bar{A}_t, \bar{B}_t)$. -/
theorem augState_coupledTrajectory_succ {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    let prev := coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc
    let x0 := prev.1
    let xbar := meanField prev.2
    let ubar := meanField (u t)
    let dbar := meanField (d t)
    let wbar := meanField (w t)
    Sum.elim (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.succ).1
        (meanField (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.succ).2) =
      sys.augA t *ᵥ Sum.elim x0 xbar + sys.augB t *ᵥ Sum.elim (u₀ t) ubar +
        Sum.elim (d₀ t) dbar + Sum.elim (w₀ t) wbar := by
  dsimp only
  rw [meanField_coupledTrajectory_succ, coupledTrajectory_succ]
  dsimp only
  rw [LeaderFollowerParams.augA_def, LeaderFollowerParams.augB_def,
    fromBlocks_mulVec_elim, fromBlocks_mulVec_elim]
  ext (k | k) <;> simp <;> ring

end TrajectoryDecomposition

/-! ### Section 3: Feedback strategy decomposition -/

section StrategyDecomposition

/-- Under the optimal MFS saddle-point strategy $\mathbf{g}^\ast$, the stacked aggregate control
$(u^0_t, \bar{u}_t)$ equals $\bar{L}_t [x^0_t; \bar{x}_t]$. -/
theorem optimalMFSStrategy_augControl {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (xt : Fin n → Fin ℓx → ℝ) :
    let g := sys.optimalMFSStrategy γ n
    let xbar := meanField xt
    Sum.elim (g.leader t x0 xbar) (meanField (fun i ↦ g.follower t i (xt i) xbar x0)) =
      sys.augGain γ t *ᵥ Sum.elim x0 xbar := by
  dsimp only
  have hfol :
      meanField (fun i ↦
        (sys.optimalMFSStrategy γ n).follower t i (xt i) (meanField xt) x0) =
      sys.augGain21 γ t *ᵥ x0 + sys.augGain22 γ t *ᵥ meanField xt := by
    simp only [LeaderFollowerParams.optimalMFSStrategy_follower]
    have h1 : (fun i : Fin n ↦
          sys.devGain γ t *ᵥ xt i + sys.augGain21 γ t *ᵥ x0 +
            (sys.augGain22 γ t - sys.devGain γ t) *ᵥ meanField xt) =
        (fun i ↦ sys.devGain γ t *ᵥ xt i) +
        (fun _ ↦ sys.augGain21 γ t *ᵥ x0) +
        (fun _ ↦ (sys.augGain22 γ t - sys.devGain γ t) *ᵥ meanField xt) := by
      ext i k
      simp [Pi.add_apply]
    rw [h1, meanField_add, meanField_add, ← mulVec_meanField, meanField_const,
      meanField_const, Matrix.sub_mulVec]
    abel
  rw [LeaderFollowerParams.optimalMFSStrategy_leader, hfol]
  have hblocks :
      Matrix.fromBlocks (sys.augGain11 γ t) (sys.augGain12 γ t)
        (sys.augGain21 γ t) (sys.augGain22 γ t) = sys.augGain γ t :=
    Matrix.fromBlocks_toBlocks (sys.augGain γ t)
  rw [← hblocks, fromBlocks_mulVec_elim]

/-- Under the optimal MFS saddle-point strategy $\mathbf{g}^\ast$, each individual follower
control deviation $\breve{u}^i_t = u^i_t - \bar{u}_t$ equals $\breve{L}_t \breve{x}^i_t$. -/
theorem optimalMFSStrategy_devControl {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 xbar : Fin ℓx → ℝ) (xt : Fin n → Fin ℓx → ℝ) (i : Fin n) :
    let g := sys.optimalMFSStrategy γ n
    deviation (fun j ↦ g.follower t j (xt j) xbar x0) i =
      sys.devGain γ t *ᵥ deviation xt i := by
  dsimp only
  simp only [LeaderFollowerParams.optimalMFSStrategy_follower]
  have h1 : (fun j : Fin n ↦
        sys.devGain γ t *ᵥ xt j + sys.augGain21 γ t *ᵥ x0 +
          (sys.augGain22 γ t - sys.devGain γ t) *ᵥ xbar) =
      (fun j ↦ sys.devGain γ t *ᵥ xt j) +
      (fun _ ↦ sys.augGain21 γ t *ᵥ x0 + (sys.augGain22 γ t - sys.devGain γ t) *ᵥ xbar) := by
    ext j k
    simp [Pi.add_apply, add_assoc]
  rw [deviation_def, h1, meanField_add, ← mulVec_meanField, meanField_const,
    deviation_def, Matrix.mulVec_sub]
  abel

end StrategyDecomposition

/-! ### Section 4: Quadratic form orthogonality and decoupled pathwise cost -/

section QuadraticOrthogonality

/-- Pythagoras identity for weighted averages of symmetric quadratic forms (Remark 1,
`final_conf.tex:176-178`): for weights $\alpha_i$ summing to $1$ and
$\bar{x} = \sum_i \alpha_i x^i$,
$\sum_i \alpha_i (x^i)^\top Q x^i = \sum_i \alpha_i (x^i - \bar{x})^\top Q (x^i - \bar{x}) +
\bar{x}^\top Q \bar{x}$. -/
theorem weightedAvg_quadForm_eq {n d : ℕ} (α : Fin n → ℝ) (hα : ∑ i : Fin n, α i = 1)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (x : Fin n → Fin d → ℝ) :
    let xbar := ∑ i : Fin n, α i • x i
    ∑ i : Fin n, α i * (x i ⬝ᵥ (Q *ᵥ x i)) =
      ∑ i : Fin n, α i * ((x i - xbar) ⬝ᵥ (Q *ᵥ (x i - xbar))) + xbar ⬝ᵥ (Q *ᵥ xbar) := by
  dsimp only
  set xbar : Fin d → ℝ := ∑ i : Fin n, α i • x i
  have hterm : ∀ i : Fin n,
      α i * ((x i - xbar) ⬝ᵥ (Q *ᵥ (x i - xbar))) =
        α i * (x i ⬝ᵥ (Q *ᵥ x i)) - 2 * (α i * (x i ⬝ᵥ (Q *ᵥ xbar))) +
          α i * (xbar ⬝ᵥ (Q *ᵥ xbar)) := by
    intro i
    have hsymm : xbar ⬝ᵥ (Q *ᵥ x i) = x i ⬝ᵥ (Q *ᵥ xbar) :=
      dotProduct_mulVec_comm_of_isSymm hQ xbar (x i)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hα, one_mul]
  have hcross : ∑ i : Fin n, α i * (x i ⬝ᵥ (Q *ᵥ xbar)) = xbar ⬝ᵥ (Q *ᵥ xbar) := by
    have h1 : ∀ i : Fin n, α i * (x i ⬝ᵥ (Q *ᵥ xbar)) = (α i • x i) ⬝ᵥ (Q *ᵥ xbar) := by
      intro i
      rw [smul_dotProduct, smul_eq_mul]
    simp_rw [h1, ← sum_dotProduct]
    rfl
  rw [hcross]
  ring

/-- Pythagoras identity for the uniform empirical average of symmetric quadratic forms:
$\frac{1}{n} \sum_{i=1}^n (x^i)^\top Q x^i = \frac{1}{n} \sum_{i=1}^n (\breve{x}^i)^\top Q
\breve{x}^i + \bar{x}^\top Q \bar{x}$. -/
theorem avg_quadForm_eq_deviation_add_meanField {n d : ℕ} [NeZero n]
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (x : Fin n → Fin d → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⬝ᵥ (Q *ᵥ x i) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, deviation x i ⬝ᵥ (Q *ᵥ deviation x i) +
        meanField x ⬝ᵥ (Q *ᵥ meanField x) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hα : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn
  have hxbar : (∑ i : Fin n, (n : ℝ)⁻¹ • x i) = meanField x := by
    ext k
    simp [meanField_apply, Finset.mul_sum]
  have hw := weightedAvg_quadForm_eq (fun _ : Fin n ↦ (n : ℝ)⁻¹) hα hQ x
  dsimp only at hw
  rw [hxbar] at hw
  simp only [← Finset.mul_sum, ← deviation_def] at hw
  exact hw

/-- Orthogonal decoupling of `pathwiseCost` into the $n$ individual deviation subsystems and the
$2$-block augmented subsystem (Appendix A, line 377). -/
theorem pathwiseCost_eq_decoupled {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (hSymm : IsSymmetricParams sys)
    (γ : ℝ) (x₀ : Fin (T + 1) → Fin ℓx → ℝ) (x : Fin (T + 1) → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ) :
    pathwiseCost sys γ x₀ x u₀ u d₀ d =
      ∑ t : Fin T,
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (deviation (x t.castSucc) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc) i) +
              deviation (u t) i ⬝ᵥ (sys.R t *ᵥ deviation (u t) i) -
              γ ^ 2 * (deviation (d t) i ⬝ᵥ deviation (d t) i)) +
          Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)) ⬝ᵥ
            (sys.augQ t *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc))) +
          Sum.elim (u₀ t) (meanField (u t)) ⬝ᵥ
            (sys.augR t *ᵥ Sum.elim (u₀ t) (meanField (u t))) -
          γ ^ 2 * (Sum.elim (d₀ t) (meanField (d t)) ⬝ᵥ Sum.elim (d₀ t) (meanField (d t)))) := by
  rw [pathwiseCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rcases hSymm t with ⟨hQ, _, hR, _, _, _, _⟩
  set xt := x t.castSucc
  set xbar := meanField xt
  set ubar := meanField (u t)
  set dbar := meanField (d t)
  have hsum_split :
      (n : ℝ)⁻¹ * (∑ i : Fin n,
        (xt i ⬝ᵥ (sys.Q t *ᵥ xt i) + u t i ⬝ᵥ (sys.R t *ᵥ u t i) -
          γ ^ 2 * (d t i ⬝ᵥ d t i))) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, xt i ⬝ᵥ (sys.Q t *ᵥ xt i)) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, u t i ⬝ᵥ (sys.R t *ᵥ u t i)) -
        γ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, d t i ⬝ᵥ d t i) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hdev_split :
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (deviation xt i ⬝ᵥ (sys.Q t *ᵥ deviation xt i) +
          deviation (u t) i ⬝ᵥ (sys.R t *ᵥ deviation (u t) i) -
          γ ^ 2 * (deviation (d t) i ⬝ᵥ deviation (d t) i)) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, deviation xt i ⬝ᵥ (sys.Q t *ᵥ deviation xt i)) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, deviation (u t) i ⬝ᵥ (sys.R t *ᵥ deviation (u t) i)) -
        γ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, deviation (d t) i ⬝ᵥ deviation (d t) i) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hQd : (n : ℝ)⁻¹ * ∑ i : Fin n, d t i ⬝ᵥ d t i =
      (n : ℝ)⁻¹ * ∑ i : Fin n, deviation (d t) i ⬝ᵥ deviation (d t) i + dbar ⬝ᵥ dbar := by
    have h1 := avg_quadForm_eq_deviation_add_meanField
      (Matrix.isSymm_one : (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ).IsSymm) (d t)
    simpa only [Matrix.one_mulVec] using h1
  have haugQ :
      Sum.elim (x₀ t.castSucc) xbar ⬝ᵥ (sys.augQ t *ᵥ Sum.elim (x₀ t.castSucc) xbar) =
        x₀ t.castSucc ⬝ᵥ (sys.Q₀ t *ᵥ x₀ t.castSucc) +
          (xbar - x₀ t.castSucc) ⬝ᵥ (sys.F t *ᵥ (xbar - x₀ t.castSucc)) +
          xbar ⬝ᵥ (sys.Q t *ᵥ xbar) + xbar ⬝ᵥ (sys.P t *ᵥ xbar) := by
    rw [LeaderFollowerParams.augQ_def, elim_dotProduct_fromBlocks_mulVec_elim]
    simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, dotProduct_add,
      dotProduct_sub, dotProduct_neg, sub_dotProduct]
    ring
  have haugR :
      Sum.elim (u₀ t) ubar ⬝ᵥ (sys.augR t *ᵥ Sum.elim (u₀ t) ubar) =
        u₀ t ⬝ᵥ (sys.R₀ t *ᵥ u₀ t) + ubar ⬝ᵥ (sys.H t *ᵥ ubar) + ubar ⬝ᵥ (sys.R t *ᵥ ubar) := by
    rw [LeaderFollowerParams.augR_def, elim_dotProduct_fromBlocks_mulVec_elim]
    simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, dotProduct_add]
    ring
  have haugD :
      Sum.elim (d₀ t) dbar ⬝ᵥ Sum.elim (d₀ t) dbar = d₀ t ⬝ᵥ d₀ t + dbar ⬝ᵥ dbar :=
    elim_dotProduct_elim (d₀ t) (d₀ t) dbar dbar
  rw [hsum_split, hdev_split, avg_quadForm_eq_deviation_add_meanField hQ xt,
    avg_quadForm_eq_deviation_add_meanField hR (u t), hQd, haugQ, haugR, haugD]
  ring

end QuadraticOrthogonality

/-! ### Section 5: Independent zero-mean noise quadratic expectations -/

section NoiseExpectations

/-- Quadratic expectation decomposition $\mathbb{E}[(X + W)^\top M (X + W)] =
\mathbb{E}[X^\top M X] + \mathrm{tr}(M\,\mathrm{Cov}(W))$ for coordinatewise $L^2$ independent
random vectors $X, W$ with $\mathbb{E}[W] = 0$. -/
theorem integral_add_quadForm_of_indepFun_zeroMean {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X W : Ω → ι → ℝ}
    (hX : ∀ k, MemLp (fun ω ↦ X ω k) 2 μ) (hW : ∀ k, MemLp (fun ω ↦ W ω k) 2 μ)
    (hIndep : IndepFun X W μ) (hWMean : vecMean μ W = 0)
    (M : Matrix ι ι ℝ) :
    ∫ ω, (X ω + W ω) ⬝ᵥ (M *ᵥ (X ω + W ω)) ∂μ =
      (∫ ω, X ω ⬝ᵥ (M *ᵥ X ω) ∂μ) + (M * vecCov μ W).trace := by
  have hWquad : ∫ ω, W ω ⬝ᵥ (M *ᵥ W ω) ∂μ = (M * vecCov μ W).trace := by
    rw [integral_dotProduct_mulVec_eq_trace_add M hW, hWMean, Matrix.mulVec_zero, dotProduct_zero,
      add_zero]
  have hWmean_at : ∀ j : ι, ∫ ω, W ω j ∂μ = 0 := fun j ↦ by
    simpa [vecMean_apply] using congrFun hWMean j
  have hXW_int : ∀ i j : ι, Integrable (fun ω ↦ M i j * (X ω i * W ω j)) μ :=
    fun i j ↦ ((hX i).integrable_mul (hW j)).const_mul (M i j)
  have hWX_int : ∀ i j : ι, Integrable (fun ω ↦ M i j * (X ω j * W ω i)) μ :=
    fun i j ↦ ((hX j).integrable_mul (hW i)).const_mul (M i j)
  have hXX_int : Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) μ := by
    have hpt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (X ω i * X ω j) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hX i).integrable_mul (hX j)).const_mul (M i j)
  have hWW_int : Integrable (fun ω ↦ W ω ⬝ᵥ (M *ᵥ W ω)) μ := by
    have hpt : (fun ω ↦ W ω ⬝ᵥ (M *ᵥ W ω)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (W ω i * W ω j) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hW i).integrable_mul (hW j)).const_mul (M i j)
  have hXW_pt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ W ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (X ω i * W ω j) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hWX_pt : (fun ω ↦ W ω ⬝ᵥ (M *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (X ω j * W ω i) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hXW_int_tot : Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ W ω)) μ := by
    rw [hXW_pt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hXW_int i j
  have hWX_int_tot : Integrable (fun ω ↦ W ω ⬝ᵥ (M *ᵥ X ω)) μ := by
    rw [hWX_pt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hWX_int i j
  have hXW_zero : ∫ ω, X ω ⬝ᵥ (M *ᵥ W ω) ∂μ = 0 := by
    rw [hXW_pt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hXW_int i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hXW_int i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul,
      indepFun_coord_integral_mul_eq_zero i j (hX i) (hW j) hIndep (hWmean_at j), mul_zero]
  have hWX_zero : ∫ ω, W ω ⬝ᵥ (M *ᵥ X ω) ∂μ = 0 := by
    rw [hWX_pt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hWX_int i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hWX_int i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul,
      indepFun_coord_integral_mul_eq_zero j i (hX j) (hW i) hIndep (hWmean_at i), mul_zero]
  have hexp : (fun ω ↦ (X ω + W ω) ⬝ᵥ (M *ᵥ (X ω + W ω))) =
      fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω) + X ω ⬝ᵥ (M *ᵥ W ω) +
        W ω ⬝ᵥ (M *ᵥ X ω) + W ω ⬝ᵥ (M *ᵥ W ω) := by
    ext ω
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  rw [hexp, integral_add _ hWW_int, integral_add _ hWX_int_tot,
    integral_add hXX_int hXW_int_tot, hXW_zero, hWX_zero, hWquad]
  · ring
  · exact hXX_int.add hXW_int_tot
  · exact (hXX_int.add hXW_int_tot).add hWX_int_tot

end NoiseExpectations

end

end Papers.arxiv_2012_02838
