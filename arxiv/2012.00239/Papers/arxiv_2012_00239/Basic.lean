module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Mohammad M. Baharloo, Amir
   G. Aghdam, "Optimal Distributed Control for Leader-Follower Networks: A Scalable Design",
   arXiv:2012.00239 (v1), https://arxiv.org/abs/2012.00239. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Leader-Follower Mean-Field LQR Foundations

Foundational structures, algebraic decompositions, stage/finite-horizon cost functionals, and
stochastic $L^2$ / `ℝ≥0∞` integrability foundations for optimal distributed control in
leader-follower linear-quadratic multi-agent networks, formalized under standard Lean axioms.
Discrete time stages $1, \dots, T$ are zero-indexed in `ℕ` as `t ∈ Finset.range T`.

## Main declarations

- Mean-field & deviation isomorphism: `meanField`, `devField`, `zeroSumSubmodule`,
  `meanFieldEquiv`, `meanField_const`, `meanField_mulVec`, `sum_devField_eq_zero`,
  `devField_mulVec`.
- Dynamics & strategies: `leaderStep`, `followerStep`, `networkTraj`, `leaderTraj`,
  `followerTraj`, `DecentralizedStrategy`, `stationaryStrategy`, `CentralizedStrategy`,
  `DecentralizedStrategy.toCentralized`, `centralizedTraj`, `centralizedLeaderState`,
  `centralizedFollowerState`, `centralizedLeaderAction`, `centralizedFollowerAction`,
  `decentralizedLeaderState`, `decentralizedFollowerState`, `decentralizedLeaderAction`,
  `decentralizedFollowerAction`, `IsMeasurableDecentralized`, `IsMeasurableCentralized`.
- Stage cost & decoupling: `stageCost`, `referenceLeaderTraj`, `leaderTraj_eq_reference_of_zero`,
  `augmentedA`, `augmentedB`, `augmentedQ`, `augmentedR`, `devField_followerStep`,
  `sumElim_leaderStep_meanField_followerStep`, `stageCost_eq_decoupled`.
- Stochastic $L^2$ / `ℝ≥0∞` foundations: `IsPositiveStageWeights`, `stageCost_nonneg`,
  `primitiveSlice`, `IsPrimitiveNoise`, `measurable_centralizedTraj`,
  `indepFun_centralizedTuple_noise`, `integral_add_dotProduct_mulVec_of_indepFun`,
  `exists_pos_mul_dotProduct_le_of_posDef`, `memLp_two_iff_lintegral_dotProduct_mulVec_ne_top`,
  `centralizedFiniteCostENNReal`, `decentralizedFiniteCostENNReal`, `centralizedFiniteCost`,
  `decentralizedFiniteCost`, `centralizedFiniteCostENNReal_ne_top_iff`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`):
- Section II (`\ref{sec:prob}`): `meanField`, `meanFieldEquiv`; dynamics
  `\eqref{eq:dynamics-leader}`–`\eqref{eq:dynamics-followers}`; strategies
  `\eqref{eq:info-leader}`–`\eqref{eq:info-follower}`; Problem 1 (`\ref{prob}`,
  `\eqref{eq:cost-function}`); Remark 1 (`referenceLeaderTraj`).
- Section III (`\ref{sec:main}`): Assumption 1 (`\ref{assump:noise}`, `IsPrimitiveNoise`); block
  matrices (eqs. (6)–(7), `augmentedA`/`B`/`Q`/`R`); Assumption 2 (`\ref{assump:positive}`,
  `IsPositiveStageWeights`); decoupled dynamics `\eqref{eq:dynamics-breve}` and cost identities
  `\eqref{eq:proof_cost-1}`–`\eqref{eq:proof-cost}`.

## Formalization Notes

None in the foundational setup covered by this module.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00239

section PrivateHelpers
private lemma dotProduct_mulVec_comm {d : Type*} [Fintype d] {M : Matrix d d ℝ}
    (hM : M.IsSymm) (x y : d → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hM.eq, dotProduct_comm]

private lemma sum_dotProduct_left {ι d : Type*} [Fintype d] (s : Finset ι)
    (f : ι → d → ℝ) (y : d → ℝ) : (∑ i ∈ s, f i) ⬝ᵥ y = ∑ i ∈ s, (f i ⬝ᵥ y) := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma measurable_mulVec {d₁ d₂ : Type*} [Fintype d₂] (M : Matrix d₁ d₂ ℝ) :
    Measurable (fun v : d₂ → ℝ ↦ M *ᵥ v) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [mulVec, dotProduct] using Finset.measurable_fun_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma memLp_real_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  have hsq : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) μ := hf.integrable_sq.add hg.integrable_sq
  refine hsq.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with ω; rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f ω| - |g ω|), abs_mul (f ω) (g ω), sq_abs (f ω), sq_abs (g ω)]

private lemma pi_norm_sq_le_dotProduct {d : Type*} [Fintype d] (v : d → ℝ) :
    ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hvnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
  have hle : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_; simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ k)
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (v ⬝ᵥ v)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hle
    _ = v ⬝ᵥ v := Real.sq_sqrt hvnn
end PrivateHelpers

/-! ### 1. Mean-field average and zero-sum deviation isomorphism -/

section MeanFieldAndDeviation
/-- Mean-field average $\bar v = \frac{1}{n} \sum_{i=1}^n v_i$ (`0` at `n = 0`). -/
noncomputable def meanField {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) : d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, v i
theorem meanField_def {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) :
    meanField v = (n : ℝ)⁻¹ • ∑ i : Fin n, v i := rfl
@[simp, grind =] lemma meanField_apply {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (k : d) :
    meanField v k = (n : ℝ)⁻¹ * ∑ i : Fin n, v i k := by
  simp [meanField_def, Finset.sum_apply, smul_eq_mul]
@[simp] lemma meanField_zero {n : ℕ} {d : Type*} : meanField (0 : Fin n → d → ℝ) = 0 := by
  ext k; simp
theorem meanField_add {n : ℕ} {d : Type*} (v w : Fin n → d → ℝ) :
    meanField (v + w) = meanField v + meanField w := by
  ext k; simp [Finset.sum_add_distrib, mul_add]
theorem meanField_sub {n : ℕ} {d : Type*} (v w : Fin n → d → ℝ) :
    meanField (v - w) = meanField v - meanField w := by
  ext k; simp [Finset.sum_sub_distrib, mul_sub]
@[simp] theorem meanField_neg {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) :
    meanField (-v) = -meanField v := by ext k; simp [Finset.sum_neg_distrib]
theorem meanField_smul {n : ℕ} {d : Type*} (c : ℝ) (v : Fin n → d → ℝ) :
    meanField (c • v) = c • meanField v := by ext k; simp [← Finset.mul_sum]; ring
@[simp] theorem meanField_const {n : ℕ} (hn : 1 ≤ n) {d : Type*} (c : d → ℝ) :
    meanField (fun _ : Fin n ↦ c) = c := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  ext k; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn0]
theorem meanField_mulVec {n : ℕ} {d₁ d₂ : Type*} [Fintype d₂]
    (M : Matrix d₁ d₂ ℝ) (v : Fin n → d₂ → ℝ) :
    meanField (fun i ↦ M *ᵥ v i) = M *ᵥ meanField v := by
  ext k; simp only [meanField_apply, mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The **deviation from the mean-field** $\breve v_i = v_i - \bar v$ for agent `i : Fin n`. -/
noncomputable def devField {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i : Fin n) : d → ℝ :=
  v i - meanField v
theorem devField_def {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i : Fin n) :
    devField v i = v i - meanField v := rfl
@[simp, grind =] lemma devField_apply {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i : Fin n)
    (k : d) : devField v i k = v i k - (n : ℝ)⁻¹ * ∑ j : Fin n, v j k := by simp [devField_def]
@[simp] lemma devField_add_meanField {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i : Fin n) :
    devField v i + meanField v = v i := by rw [devField_def, sub_add_cancel]
lemma meanField_add_devField {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i : Fin n) :
    meanField v + devField v i = v i := by rw [add_comm, devField_add_meanField]
@[simp] lemma devField_zero {n : ℕ} {d : Type*} (i : Fin n) :
    devField (0 : Fin n → d → ℝ) i = 0 := by simp [devField_def]
theorem sum_devField_eq_zero {n : ℕ} (hn : 1 ≤ n) {d : Type*} (v : Fin n → d → ℝ) :
    ∑ i : Fin n, devField v i = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  ext k; simp [devField_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0]
theorem meanField_devField_eq_zero {n : ℕ} (hn : 1 ≤ n) {d : Type*} (v : Fin n → d → ℝ) :
    meanField (devField v) = 0 := by rw [meanField_def, sum_devField_eq_zero hn v, smul_zero]
theorem devField_sub_devField {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i j : Fin n) :
    devField v i - devField v j = v i - v j := by simp [devField_def]
theorem devField_add {n : ℕ} {d : Type*} (v w : Fin n → d → ℝ) (i : Fin n) :
    devField (v + w) i = devField v i + devField w i := by simp [devField_def, meanField_add]; abel
theorem devField_sub {n : ℕ} {d : Type*} (v w : Fin n → d → ℝ) (i : Fin n) :
    devField (v - w) i = devField v i - devField w i := by simp [devField_def, meanField_sub]; abel
@[simp] theorem devField_neg {n : ℕ} {d : Type*} (v : Fin n → d → ℝ) (i : Fin n) :
    devField (-v) i = -devField v i := by simp [devField_def]; abel
theorem devField_smul {n : ℕ} {d : Type*} (c : ℝ) (v : Fin n → d → ℝ) (i : Fin n) :
    devField (c • v) i = c • devField v i := by simp [devField_def, meanField_smul, smul_sub]
theorem devField_mulVec {n : ℕ} {d₁ d₂ : Type*} [Fintype d₂]
    (M : Matrix d₁ d₂ ℝ) (v : Fin n → d₂ → ℝ) (i : Fin n) :
    devField (fun j ↦ M *ᵥ v j) i = M *ᵥ devField v i := by
  rw [devField_def, meanField_mulVec, ← mulVec_sub, ← devField_def]

/-- Submodule of zero-sum $n$-tuples $\sum_i z_i = 0$ in `Fin n → d → ℝ`. -/
def zeroSumSubmodule (n : ℕ) (d : Type*) : Submodule ℝ (Fin n → d → ℝ) where
  carrier := {z | ∑ i : Fin n, z i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i : Fin n, (x i + y i) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change ∑ i : Fin n, c • x i = 0; rw [← Finset.smul_sum, hx, smul_zero]
theorem zeroSumSubmodule_def (n : ℕ) (d : Type*) :
    (zeroSumSubmodule n d : Set (Fin n → d → ℝ)) = {z | ∑ i : Fin n, z i = 0} := rfl
@[simp, grind =] lemma mem_zeroSumSubmodule_iff {n : ℕ} {d : Type*} (z : Fin n → d → ℝ) :
    z ∈ zeroSumSubmodule n d ↔ ∑ i : Fin n, z i = 0 := Iff.rfl

/-- Isomorphic transformation `(zeroSumSubmodule n d × (d → ℝ)) ≃ₗ[ℝ] (Fin n → d → ℝ)` sending
`(z, bar)` to `fun i ↦ z.1 i + bar`, with inverse `v ↦ (devField v, meanField v)` for `1 ≤ n`. -/
noncomputable def meanFieldEquiv {n : ℕ} (hn : 1 ≤ n) (d : Type*) :
    (zeroSumSubmodule n d × (d → ℝ)) ≃ₗ[ℝ] (Fin n → d → ℝ) where
  toFun p i := p.1.1 i + p.2
  invFun v := (⟨devField v, sum_devField_eq_zero hn v⟩, meanField v)
  map_add' p q := by ext i k; simp; ring
  map_smul' c p := by ext i k; simp; ring
  left_inv p := by
    rcases p with ⟨⟨z, hz⟩, bar⟩
    have hmf : meanField (fun i ↦ z i + bar) = bar := by
      have hmz : meanField z = 0 := by rw [meanField_def, hz, smul_zero]
      change meanField (z + fun _ : Fin n ↦ bar) = bar
      rw [meanField_add, hmz, meanField_const hn bar, zero_add]
    refine Prod.ext (Subtype.ext ?_) hmf
    ext i k; dsimp only; rw [devField_def]
    change (z i + bar - meanField fun j ↦ z j + bar) k = z i k; rw [hmf, add_sub_cancel_right]
  right_inv v := by ext i k; simp [devField_def]
@[simp, grind =] lemma meanFieldEquiv_apply {n : ℕ} (hn : 1 ≤ n) (d : Type*)
    (p : zeroSumSubmodule n d × (d → ℝ)) : meanFieldEquiv hn d p = fun i ↦ p.1.1 i + p.2 := rfl
@[simp, grind =] lemma meanFieldEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (d : Type*)
    (v : Fin n → d → ℝ) :
    (meanFieldEquiv hn d).symm v = (⟨devField v, sum_devField_eq_zero hn v⟩, meanField v) := rfl
end MeanFieldAndDeviation

/-! ### 2. Leader-follower dynamics, information structures, and closed-loop trajectories -/

section DynamicsAndStrategies
/-- One-step leader dynamics $x^0_{t+1} = A^0 x^0_t + B^0 u^0_t + D^0 \bar x_t + w^0_t$. -/
noncomputable def leaderStep {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (w0 : dx → ℝ) : dx → ℝ :=
  A0 *ᵥ x0 + B0 *ᵥ u0 + D0 *ᵥ meanField x + w0
theorem leaderStep_def {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u0 : du → ℝ) (w0 : dx → ℝ) :
    leaderStep A0 D0 B0 x0 x u0 w0 = A0 *ᵥ x0 + B0 *ᵥ u0 + D0 *ᵥ meanField x + w0 := rfl
@[simp, grind =] lemma leaderStep_apply {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u0 : du → ℝ) (w0 : dx → ℝ) (k : dx) : leaderStep A0 D0 B0 x0 x u0 w0 k =
      (A0 *ᵥ x0) k + (B0 *ᵥ u0) k + (D0 *ᵥ meanField x) k + w0 k := rfl

/-- One-step follower dynamics $x^i_{t+1} = A x^i_t + B u^i_t + D \bar x_t + E x^0_t + w^i_t$. -/
noncomputable def followerStep {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u : Fin n → du → ℝ) (w : Fin n → dx → ℝ) (i : Fin n) : dx → ℝ :=
  A *ᵥ x i + B *ᵥ u i + D *ᵥ meanField x + E *ᵥ x0 + w i
theorem followerStep_def {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u : Fin n → du → ℝ) (w : Fin n → dx → ℝ) (i : Fin n) :
    followerStep A D E B x0 x u w i = A *ᵥ x i + B *ᵥ u i + D *ᵥ meanField x + E *ᵥ x0 + w i :=
  rfl
@[simp, grind =] lemma followerStep_apply {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u : Fin n → du → ℝ) (w : Fin n → dx → ℝ) (i : Fin n) (k : dx) :
    followerStep A D E B x0 x u w i k =
      (A *ᵥ x i) k + (B *ᵥ u i) k + (D *ᵥ meanField x) k + (E *ᵥ x0) k + w i k := rfl

section OpenLoopTraj
variable {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
variable (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
variable (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
variable (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ)
variable (u0 : ℕ → du → ℝ) (u : ℕ → Fin n → du → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)

/-- Open-loop pathwise state trajectory `(x^0_t, (x^i_t)_{i=1}^n)`. -/
noncomputable def networkTraj : ℕ → (dx → ℝ) × (Fin n → dx → ℝ)
  | 0 => (x0_init, x_init)
  | t + 1 => let s := networkTraj t
      (leaderStep (A0 t) (D0 t) (B0 t) s.1 s.2 (u0 t) (w0 t),
       followerStep (A t) (D t) (E t) (B t) s.1 s.2 (u t) (w t))
theorem networkTraj_def : networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w =
    Nat.rec (x0_init, x_init) (fun t s ↦
      (leaderStep (A0 t) (D0 t) (B0 t) s.1 s.2 (u0 t) (w0 t),
       followerStep (A t) (D t) (E t) (B t) s.1 s.2 (u t) (w t))) := by
  funext t; induction t with | zero => rfl | succ t ih => rw [networkTraj, ih]
@[simp, grind =] lemma networkTraj_zero :
    networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w 0 = (x0_init, x_init) := rfl
@[simp, grind =] lemma networkTraj_succ (t : ℕ) :
    networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w (t + 1) =
      let s := networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t
      (leaderStep (A0 t) (D0 t) (B0 t) s.1 s.2 (u0 t) (w0 t),
       followerStep (A t) (D t) (E t) (B t) s.1 s.2 (u t) (w t)) := rfl

/-- Open-loop pathwise leader state trajectory. -/
noncomputable def leaderTraj (t : ℕ) : dx → ℝ :=
  (networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t).1
/-- Open-loop pathwise follower state trajectory. -/
noncomputable def followerTraj (t : ℕ) : Fin n → dx → ℝ :=
  (networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t).2
theorem leaderTraj_def (t : ℕ) : leaderTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t =
    (networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t).1 := rfl
theorem followerTraj_def (t : ℕ) : followerTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t =
    (networkTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t).2 := rfl
@[simp, grind =] lemma leaderTraj_zero :
    leaderTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w 0 = x0_init := rfl
@[simp, grind =] lemma leaderTraj_succ (t : ℕ) :
    leaderTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w (t + 1) =
      leaderStep (A0 t) (D0 t) (B0 t) (leaderTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t)
        (followerTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t) (u0 t) (w0 t) := rfl
@[simp, grind =] lemma followerTraj_zero :
    followerTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w 0 = x_init := rfl
@[simp, grind =] lemma followerTraj_succ (t : ℕ) :
    followerTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w (t + 1) =
      followerStep (A t) (D t) (E t) (B t)
        (leaderTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t)
        (followerTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t) (u t) (w t) := rfl
end OpenLoopTraj

/-- **Decentralized mean-field control strategy**: the leader maps `(x^0_t, \bar x_t)` to
`u^0_t` and each follower `i` maps `(x^i_t, \bar x_t, x^0_t)` to `u^i_t`. -/
@[ext] structure DecentralizedStrategy (n : ℕ) (dx du : Type*) where
  /-- Leader control law $g^0_t(x^0_t, \bar x_t)$. -/
  leader : ℕ → (dx → ℝ) → (dx → ℝ) → (du → ℝ)
  /-- Follower control law $g^i_t(x^i_t, \bar x_t, x^0_t)$. -/
  follower : ℕ → Fin n → (dx → ℝ) → (dx → ℝ) → (dx → ℝ) → (du → ℝ)

/-- Time-homogeneous decentralized strategy constructed from stationary laws `g0, g`. -/
def stationaryStrategy {n : ℕ} {dx du : Type*} (g0 : (dx → ℝ) → (dx → ℝ) → (du → ℝ))
    (g : Fin n → (dx → ℝ) → (dx → ℝ) → (dx → ℝ) → (du → ℝ)) :
    DecentralizedStrategy n dx du where
  leader _ := g0
  follower _ := g
@[simp, grind =] lemma stationaryStrategy_leader {n : ℕ} {dx du : Type*}
    (g0 : (dx → ℝ) → (dx → ℝ) → (du → ℝ))
    (g : Fin n → (dx → ℝ) → (dx → ℝ) → (dx → ℝ) → (du → ℝ)) (t : ℕ) :
    (stationaryStrategy g0 g).leader t = g0 := rfl
@[simp, grind =] lemma stationaryStrategy_follower {n : ℕ} {dx du : Type*}
    (g0 : (dx → ℝ) → (dx → ℝ) → (du → ℝ))
    (g : Fin n → (dx → ℝ) → (dx → ℝ) → (dx → ℝ) → (du → ℝ)) (t : ℕ) :
    (stationaryStrategy g0 g).follower t = g := rfl

/-- **Centralized state-feedback strategy**: every agent observes `(x^0_t, (x^j_t)_{j=1}^n)`. -/
@[ext] structure CentralizedStrategy (n : ℕ) (dx du : Type*) where
  /-- Centralized leader control law $g^0_t(x^0_t, x_t)$. -/
  leader : ℕ → (dx → ℝ) → (Fin n → dx → ℝ) → (du → ℝ)
  /-- Centralized follower control law $g^i_t(x^0_t, x_t)$. -/
  follower : ℕ → Fin n → (dx → ℝ) → (Fin n → dx → ℝ) → (du → ℝ)

/-- Embedding of a decentralized strategy into centralized strategies. -/
noncomputable def DecentralizedStrategy.toCentralized {n : ℕ} {dx du : Type*}
    (g : DecentralizedStrategy n dx du) : CentralizedStrategy n dx du where
  leader t x0 x := g.leader t x0 (meanField x)
  follower t i x0 x := g.follower t i (x i) (meanField x) x0
@[simp, grind =] lemma DecentralizedStrategy.toCentralized_leader {n : ℕ} {dx du : Type*}
    (g : DecentralizedStrategy n dx du) (t : ℕ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    g.toCentralized.leader t x0 x = g.leader t x0 (meanField x) := rfl
@[simp, grind =] lemma DecentralizedStrategy.toCentralized_follower {n : ℕ} {dx du : Type*}
    (g : DecentralizedStrategy n dx du) (t : ℕ) (i : Fin n) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    g.toCentralized.follower t i x0 x = g.follower t i (x i) (meanField x) x0 := rfl

section ClosedLoopTraj
variable {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
variable (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
variable (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
variable (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)

/-- Closed-loop state trajectory under a centralized strategy `g`. -/
noncomputable def centralizedTraj (g : CentralizedStrategy n dx du) :
    ℕ → (dx → ℝ) × (Fin n → dx → ℝ)
  | 0 => (x0_init, x_init)
  | t + 1 => let s := centralizedTraj g t
      (leaderStep (A0 t) (D0 t) (B0 t) s.1 s.2 (g.leader t s.1 s.2) (w0 t),
       followerStep (A t) (D t) (E t) (B t) s.1 s.2 (fun i ↦ g.follower t i s.1 s.2) (w t))
@[simp, grind =] lemma centralizedTraj_zero (g : CentralizedStrategy n dx du) :
    centralizedTraj A0 D0 B0 A D E B x0_init x_init w0 w g 0 = (x0_init, x_init) := rfl
@[simp, grind =] lemma centralizedTraj_succ (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedTraj A0 D0 B0 A D E B x0_init x_init w0 w g (t + 1) =
      let s := centralizedTraj A0 D0 B0 A D E B x0_init x_init w0 w g t
      (leaderStep (A0 t) (D0 t) (B0 t) s.1 s.2 (g.leader t s.1 s.2) (w0 t),
       followerStep (A t) (D t) (E t) (B t) s.1 s.2 (fun i ↦ g.follower t i s.1 s.2) (w t)) :=
  rfl

/-- Closed-loop leader state under a centralized strategy `g`. -/
noncomputable def centralizedLeaderState (g : CentralizedStrategy n dx du) (t : ℕ) : dx → ℝ :=
  (centralizedTraj A0 D0 B0 A D E B x0_init x_init w0 w g t).1
/-- Closed-loop follower states under a centralized strategy `g`. -/
noncomputable def centralizedFollowerState (g : CentralizedStrategy n dx du) (t : ℕ) :
    Fin n → dx → ℝ := (centralizedTraj A0 D0 B0 A D E B x0_init x_init w0 w g t).2
/-- Closed-loop leader control action under a centralized strategy `g`. -/
noncomputable def centralizedLeaderAction (g : CentralizedStrategy n dx du) (t : ℕ) : du → ℝ :=
  g.leader t (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
    (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t)
/-- Closed-loop follower control action under a centralized strategy `g`. -/
noncomputable def centralizedFollowerAction (g : CentralizedStrategy n dx du) (t : ℕ)
    (i : Fin n) : du → ℝ :=
  g.follower t i (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
    (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t)
@[simp, grind =] lemma centralizedLeaderState_zero (g : CentralizedStrategy n dx du) :
    centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g 0 = x0_init := rfl
@[simp, grind =] lemma centralizedLeaderState_succ (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g (t + 1) =
      leaderStep (A0 t) (D0 t) (B0 t)
        (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g t) (w0 t) := rfl
@[simp, grind =] lemma centralizedFollowerState_zero (g : CentralizedStrategy n dx du) :
    centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g 0 = x_init := rfl
@[simp, grind =] lemma centralizedFollowerState_succ (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g (t + 1) =
      followerStep (A t) (D t) (E t) (B t)
        (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g t) (w t) := rfl

/-- Closed-loop centralized trajectory agrees with `networkTraj` driven by closed-loop actions. -/
theorem centralizedTraj_eq_networkTraj (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedTraj A0 D0 B0 A D E B x0_init x_init w0 w g t =
      networkTraj A0 D0 B0 A D E B x0_init x_init
        (centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g)
        (centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g) w0 w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [centralizedTraj_succ, networkTraj_succ, ← ih]; rfl
theorem centralizedLeaderState_eq_leaderTraj (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t =
      leaderTraj A0 D0 B0 A D E B x0_init x_init
        (centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g)
        (centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g) w0 w t :=
  congrArg Prod.fst (centralizedTraj_eq_networkTraj A0 D0 B0 A D E B x0_init x_init w0 w g t)
theorem centralizedFollowerState_eq_followerTraj (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t =
      followerTraj A0 D0 B0 A D E B x0_init x_init
        (centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g)
        (centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g) w0 w t :=
  congrArg Prod.snd (centralizedTraj_eq_networkTraj A0 D0 B0 A D E B x0_init x_init w0 w g t)

/-- Closed-loop leader state under a decentralized strategy `g`. -/
noncomputable def decentralizedLeaderState (g : DecentralizedStrategy n dx du) (t : ℕ) :
    dx → ℝ := centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t
/-- Closed-loop follower states under a decentralized strategy `g`. -/
noncomputable def decentralizedFollowerState (g : DecentralizedStrategy n dx du) (t : ℕ) :
    Fin n → dx → ℝ :=
  centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t
/-- Closed-loop leader control action under a decentralized strategy `g`. -/
noncomputable def decentralizedLeaderAction (g : DecentralizedStrategy n dx du) (t : ℕ) :
    du → ℝ := centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t
/-- Closed-loop follower control action under a decentralized strategy `g`. -/
noncomputable def decentralizedFollowerAction (g : DecentralizedStrategy n dx du) (t : ℕ)
    (i : Fin n) : du → ℝ :=
  centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t i
@[simp, grind =] lemma decentralizedLeaderState_def (g : DecentralizedStrategy n dx du) (t : ℕ) :
    decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t =
      centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t := rfl
@[simp, grind =] lemma decentralizedFollowerState_def (g : DecentralizedStrategy n dx du)
    (t : ℕ) : decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t =
      centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t := rfl
@[simp, grind =] lemma decentralizedLeaderAction_def (g : DecentralizedStrategy n dx du) (t : ℕ) :
    decentralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g t =
      centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t := rfl
@[simp, grind =] lemma decentralizedFollowerAction_def (g : DecentralizedStrategy n dx du)
    (t : ℕ) (i : Fin n) : decentralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g t i =
      centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g.toCentralized t i := rfl
theorem decentralizedLeaderAction_eq (g : DecentralizedStrategy n dx du) (t : ℕ) :
    decentralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g t = g.leader t
      (decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
      (meanField (decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t)) := rfl
theorem decentralizedFollowerAction_eq (g : DecentralizedStrategy n dx du) (t : ℕ) (i : Fin n) :
    decentralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g t i = g.follower t i
      (decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t i)
      (meanField (decentralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t))
      (decentralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t) := rfl
end ClosedLoopTraj

/-- Measurability of the mean-field average map `(Fin n → dx → ℝ) → (dx → ℝ)`. -/
theorem measurable_meanField {n : ℕ} {dx : Type*} :
    Measurable (meanField : (Fin n → dx → ℝ) → dx → ℝ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_; simp only [meanField_apply]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (measurable_pi_apply k).comp (measurable_pi_apply i))

/-- Measurability predicate for a decentralized strategy `g`. -/
def IsMeasurableDecentralized {n : ℕ} {dx du : Type*} (g : DecentralizedStrategy n dx du) : Prop :=
  (∀ t, Measurable (fun p : (dx → ℝ) × (dx → ℝ) ↦ g.leader t p.1 p.2)) ∧
    (∀ t i, Measurable (fun p : (dx → ℝ) × (dx → ℝ) × (dx → ℝ) ↦ g.follower t i p.1 p.2.1 p.2.2))
theorem isMeasurableDecentralized_def {n : ℕ} {dx du : Type*}
    (g : DecentralizedStrategy n dx du) : IsMeasurableDecentralized g =
      ((∀ t, Measurable (fun p : (dx → ℝ) × (dx → ℝ) ↦ g.leader t p.1 p.2)) ∧ (∀ t i,
        Measurable (fun p : (dx → ℝ) × (dx → ℝ) × (dx → ℝ) ↦ g.follower t i p.1 p.2.1 p.2.2))) :=
  rfl
@[simp, grind =] lemma isMeasurableDecentralized_iff {n : ℕ} {dx du : Type*}
    (g : DecentralizedStrategy n dx du) : IsMeasurableDecentralized g ↔
      (∀ t, Measurable (fun p : (dx → ℝ) × (dx → ℝ) ↦ g.leader t p.1 p.2)) ∧ (∀ t i,
        Measurable (fun p : (dx → ℝ) × (dx → ℝ) × (dx → ℝ) ↦ g.follower t i p.1 p.2.1 p.2.2)) :=
  Iff.rfl

/-- Measurability predicate for a centralized strategy `g`. -/
def IsMeasurableCentralized {n : ℕ} {dx du : Type*} (g : CentralizedStrategy n dx du) : Prop :=
  (∀ t, Measurable (fun p : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g.leader t p.1 p.2)) ∧
    (∀ t i, Measurable (fun p : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g.follower t i p.1 p.2))
theorem isMeasurableCentralized_def {n : ℕ} {dx du : Type*} (g : CentralizedStrategy n dx du) :
    IsMeasurableCentralized g =
      ((∀ t, Measurable (fun p : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g.leader t p.1 p.2)) ∧
        (∀ t i, Measurable (fun p : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g.follower t i p.1 p.2))) := rfl
@[simp, grind =] lemma isMeasurableCentralized_iff {n : ℕ} {dx du : Type*}
    (g : CentralizedStrategy n dx du) : IsMeasurableCentralized g ↔
      (∀ t, Measurable (fun p : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g.leader t p.1 p.2)) ∧
        (∀ t i, Measurable (fun p : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g.follower t i p.1 p.2)) :=
  Iff.rfl

theorem IsMeasurableDecentralized.toCentralized {n : ℕ} {dx du : Type*}
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    IsMeasurableCentralized g.toCentralized :=
  ⟨fun t ↦ (hg.1 t).comp (measurable_fst.prodMk (measurable_meanField.comp measurable_snd)),
   fun t i ↦ (hg.2 t i).comp (((measurable_pi_apply i).comp measurable_snd).prodMk
     ((measurable_meanField.comp measurable_snd).prodMk measurable_fst))⟩
end DynamicsAndStrategies

/-! ### 3. Stage cost, reference tracking, block matrices, and decoupled identities -/

section StageCostAndDecoupling
/-- Single-stage quadratic cost combining leader, follower tracking, action, and consensus. -/
noncomputable def stageCost {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) : ℝ :=
  x0 ⬝ᵥ (Q0 *ᵥ x0) + u0 ⬝ᵥ (R0 *ᵥ u0) + (n : ℝ)⁻¹ * (∑ i : Fin n,
      (x i ⬝ᵥ (Q *ᵥ x i) + (x i - x0) ⬝ᵥ (P *ᵥ (x i - x0)) + u i ⬝ᵥ (R *ᵥ u i))) +
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j))
theorem stageCost_def {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    stageCost Q0 Q P H R0 R x0 x u0 u = x0 ⬝ᵥ (Q0 *ᵥ x0) + u0 ⬝ᵥ (R0 *ᵥ u0) + (n : ℝ)⁻¹ *
      (∑ i : Fin n, (x i ⬝ᵥ (Q *ᵥ x i) + (x i - x0) ⬝ᵥ (P *ᵥ (x i - x0)) +
        u i ⬝ᵥ (R *ᵥ u i))) + (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
      (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) := rfl

/-- Autonomous reference trajectory $x^0_{t+1} = A^0_t x^0_t + w^0_t$. -/
def referenceLeaderTraj {dx : Type*} [Fintype dx]
    (A0 : ℕ → Matrix dx dx ℝ) (x0_init : dx → ℝ) (w0 : ℕ → dx → ℝ) : ℕ → dx → ℝ
  | 0 => x0_init
  | t + 1 => A0 t *ᵥ referenceLeaderTraj A0 x0_init w0 t + w0 t
@[simp, grind =] lemma referenceLeaderTraj_zero {dx : Type*} [Fintype dx]
    (A0 : ℕ → Matrix dx dx ℝ) (x0_init : dx → ℝ) (w0 : ℕ → dx → ℝ) :
    referenceLeaderTraj A0 x0_init w0 0 = x0_init := rfl
@[simp, grind =] lemma referenceLeaderTraj_succ {dx : Type*} [Fintype dx]
    (A0 : ℕ → Matrix dx dx ℝ) (x0_init : dx → ℝ) (w0 : ℕ → dx → ℝ) (t : ℕ) :
    referenceLeaderTraj A0 x0_init w0 (t + 1) =
      A0 t *ᵥ referenceLeaderTraj A0 x0_init w0 t + w0 t := rfl
theorem leaderTraj_eq_reference_of_zero {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    {A0 D0 : ℕ → Matrix dx dx ℝ} {B0 : ℕ → Matrix dx du ℝ}
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (u0 : ℕ → du → ℝ) (u : ℕ → Fin n → du → ℝ)
    (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)
    (hB0 : ∀ t, B0 t = 0) (hD0 : ∀ t, D0 t = 0) (t : ℕ) :
    leaderTraj A0 D0 B0 A D E B x0_init x_init u0 u w0 w t =
      referenceLeaderTraj A0 x0_init w0 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [leaderTraj_succ, leaderStep_def, hB0 t, hD0 t, zero_mulVec, zero_mulVec,
      add_zero, add_zero, ih, referenceLeaderTraj_succ]
theorem stageCost_of_zero_leader_weights {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (Q P H : Matrix dx dx ℝ) (R : Matrix du du ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    stageCost 0 Q P H 0 R x0 x u0 u = (n : ℝ)⁻¹ * (∑ i : Fin n,
        (x i ⬝ᵥ (Q *ᵥ x i) + (x i - x0) ⬝ᵥ (P *ᵥ (x i - x0)) + u i ⬝ᵥ (R *ᵥ u i))) +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) := by simp [stageCost_def]

/-- Augmented state block matrix $\bar A$. -/
def augmentedA {dx : Type*} (A0 D0 E A D : Matrix dx dx ℝ) : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ :=
  Matrix.fromBlocks A0 D0 E (A + D)
/-- Augmented control block matrix $\bar B = \mathrm{diag}(B^0, B)$. -/
def augmentedB {dx du : Type*} (B0 B : Matrix dx du ℝ) : Matrix (dx ⊕ dx) (du ⊕ du) ℝ :=
  Matrix.fromBlocks B0 0 0 B
/-- Augmented state-weight block matrix $\bar Q$ coupling leader and mean field. -/
def augmentedQ {dx : Type*} (Q0 Q P : Matrix dx dx ℝ) : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ :=
  Matrix.fromBlocks (Q0 + P) (-P) (-P) (Q + P)
/-- Augmented control-weight block matrix $\bar R = \mathrm{diag}(R^0, R)$. -/
def augmentedR {du : Type*} (R0 R : Matrix du du ℝ) : Matrix (du ⊕ du) (du ⊕ du) ℝ :=
  Matrix.fromBlocks R0 0 0 R
theorem augmentedA_def {dx : Type*} (A0 D0 E A D : Matrix dx dx ℝ) :
    augmentedA A0 D0 E A D = Matrix.fromBlocks A0 D0 E (A + D) := rfl
theorem augmentedB_def {dx du : Type*} (B0 B : Matrix dx du ℝ) :
    augmentedB B0 B = Matrix.fromBlocks B0 0 0 B := rfl
theorem augmentedQ_def {dx : Type*} (Q0 Q P : Matrix dx dx ℝ) :
    augmentedQ Q0 Q P = Matrix.fromBlocks (Q0 + P) (-P) (-P) (Q + P) := rfl
theorem augmentedR_def {du : Type*} (R0 R : Matrix du du ℝ) :
    augmentedR R0 R = Matrix.fromBlocks R0 0 0 R := rfl
@[simp] lemma toBlocks₁₁_augmentedA {dx : Type*} (A0 D0 E A D : Matrix dx dx ℝ) :
    (augmentedA A0 D0 E A D).toBlocks₁₁ = A0 := rfl
@[simp] lemma toBlocks₁₂_augmentedA {dx : Type*} (A0 D0 E A D : Matrix dx dx ℝ) :
    (augmentedA A0 D0 E A D).toBlocks₁₂ = D0 := rfl
@[simp] lemma toBlocks₂₁_augmentedA {dx : Type*} (A0 D0 E A D : Matrix dx dx ℝ) :
    (augmentedA A0 D0 E A D).toBlocks₂₁ = E := rfl
@[simp] lemma toBlocks₂₂_augmentedA {dx : Type*} (A0 D0 E A D : Matrix dx dx ℝ) :
    (augmentedA A0 D0 E A D).toBlocks₂₂ = A + D := rfl
@[simp] lemma toBlocks₁₁_augmentedB {dx du : Type*} (B0 B : Matrix dx du ℝ) :
    (augmentedB B0 B).toBlocks₁₁ = B0 := rfl
@[simp] lemma toBlocks₂₂_augmentedB {dx du : Type*} (B0 B : Matrix dx du ℝ) :
    (augmentedB B0 B).toBlocks₂₂ = B := rfl
@[simp] lemma toBlocks₁₁_augmentedQ {dx : Type*} (Q0 Q P : Matrix dx dx ℝ) :
    (augmentedQ Q0 Q P).toBlocks₁₁ = Q0 + P := rfl
@[simp] lemma toBlocks₂₂_augmentedQ {dx : Type*} (Q0 Q P : Matrix dx dx ℝ) :
    (augmentedQ Q0 Q P).toBlocks₂₂ = Q + P := rfl
@[simp] lemma toBlocks₁₁_augmentedR {du : Type*} (R0 R : Matrix du du ℝ) :
    (augmentedR R0 R).toBlocks₁₁ = R0 := rfl
@[simp] lemma toBlocks₂₂_augmentedR {du : Type*} (R0 R : Matrix du du ℝ) :
    (augmentedR R0 R).toBlocks₂₂ = R := rfl
theorem isSymm_augmentedQ {dx : Type*} {Q0 Q P : Matrix dx dx ℝ}
    (hQ0 : Q0.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) : (augmentedQ Q0 Q P).IsSymm := by
  simp only [augmentedQ_def, IsSymm, fromBlocks_transpose, transpose_add, transpose_neg,
    hQ0.eq, hQ.eq, hP.eq]
theorem isSymm_augmentedR {du : Type*} {R0 R : Matrix du du ℝ}
    (hR0 : R0.IsSymm) (hR : R.IsSymm) : (augmentedR R0 R).IsSymm := by
  simp only [augmentedR_def, IsSymm, fromBlocks_transpose, transpose_zero, hR0.eq, hR.eq]

/-- Decoupled dynamics of the deviation component $\breve x^i_{t+1} = A \breve x^i_t +
B \breve u^i_t + \breve w^i_t$. -/
theorem devField_followerStep {n : ℕ} (hn : 1 ≤ n) {dx du : Type*} [Fintype dx] [Fintype du]
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u : Fin n → du → ℝ) (w : Fin n → dx → ℝ) (i : Fin n) :
    devField (followerStep A D E B x0 x u w) i =
      A *ᵥ devField x i + B *ᵥ devField u i + devField w i := by
  have hfs : followerStep A D E B x0 x u w =
      (fun j ↦ A *ᵥ x j) + (fun j ↦ B *ᵥ u j) + (fun _ ↦ D *ᵥ meanField x + E *ᵥ x0) + w := by
    ext j k; simp; ring
  rw [devField_def, hfs, meanField_add, meanField_add, meanField_add,
    meanField_const hn (D *ᵥ meanField x + E *ᵥ x0), meanField_mulVec, meanField_mulVec,
    devField_def, devField_def, devField_def, mulVec_sub, mulVec_sub]
  ext k; simp; ring

/-- Mean-field dynamics $\bar x_{t+1} = E x^0_t + (A + D)\bar x_t + B \bar u_t + \bar w_t$. -/
theorem meanField_followerStep {n : ℕ} (hn : 1 ≤ n) {dx du : Type*} [Fintype dx] [Fintype du]
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u : Fin n → du → ℝ) (w : Fin n → dx → ℝ) :
    meanField (followerStep A D E B x0 x u w) =
      E *ᵥ x0 + (A + D) *ᵥ meanField x + B *ᵥ meanField u + meanField w := by
  have hfs : followerStep A D E B x0 x u w =
      (fun j ↦ A *ᵥ x j) + (fun j ↦ B *ᵥ u j) + (fun _ ↦ D *ᵥ meanField x + E *ᵥ x0) + w := by
    ext j k; simp; ring
  rw [hfs, meanField_add, meanField_add, meanField_add,
    meanField_const hn (D *ᵥ meanField x + E *ᵥ x0), meanField_mulVec, meanField_mulVec,
    add_mulVec]; abel

/-- Decoupled joint `(leader, mean-field)` step in terms of `augmentedA` and `augmentedB`. -/
theorem sumElim_leaderStep_meanField_followerStep {n : ℕ} (hn : 1 ≤ n) {dx du : Type*}
    [Fintype dx] [Fintype du] (A0 D0 E A D : Matrix dx dx ℝ) (B0 B : Matrix dx du ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ)
    (w0 : dx → ℝ) (w : Fin n → dx → ℝ) :
    Sum.elim (leaderStep A0 D0 B0 x0 x u0 w0) (meanField (followerStep A D E B x0 x u w)) =
      augmentedA A0 D0 E A D *ᵥ Sum.elim x0 (meanField x) +
        augmentedB B0 B *ᵥ Sum.elim u0 (meanField u) + Sum.elim w0 (meanField w) := by
  rw [augmentedA_def, augmentedB_def, fromBlocks_mulVec, fromBlocks_mulVec,
    meanField_followerStep hn, leaderStep_def]
  ext (k | k)
  · simp; ring
  · simp

/-- Intermediate expansion of `stageCost` in terms of `devField` and `meanField`. -/
theorem stageCost_eq_devField_expanded {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    stageCost Q0 Q P H R0 R x0 x u0 u = x0 ⬝ᵥ (Q0 *ᵥ x0) + u0 ⬝ᵥ (R0 *ᵥ u0) +
      (n : ℝ)⁻¹ * (∑ i : Fin n,
        ((devField x i + meanField x) ⬝ᵥ (Q *ᵥ (devField x i + meanField x)) +
          (devField x i + meanField x - x0) ⬝ᵥ (P *ᵥ (devField x i + meanField x - x0)) +
          (devField u i + meanField u) ⬝ᵥ (R *ᵥ (devField u i + meanField u)))) +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (devField x i - devField x j) ⬝ᵥ (H *ᵥ (devField x i - devField x j)) := by
  simp only [stageCost_def, devField_add_meanField, devField_sub_devField]

private lemma inv_mul_sum_devField_add_quad {n : ℕ} (hn : 1 ≤ n) {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) (v : Fin n → d → ℝ) (c : d → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (devField v i + c) ⬝ᵥ (M *ᵥ (devField v i + c)) =
      c ⬝ᵥ (M *ᵥ c) + (n : ℝ)⁻¹ * ∑ i : Fin n, devField v i ⬝ᵥ (M *ᵥ devField v i) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hz : ∑ i : Fin n, devField v i = 0 := sum_devField_eq_zero hn v
  have hexp : ∀ i : Fin n, (devField v i + c) ⬝ᵥ (M *ᵥ (devField v i + c)) =
      c ⬝ᵥ (M *ᵥ c) + devField v i ⬝ᵥ (M *ᵥ devField v i) +
        2 * (devField v i ⬝ᵥ (M *ᵥ c)) := fun i ↦ by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_mulVec_comm hM c (devField v i)]; ring
  have hcross : ∑ i : Fin n, 2 * (devField v i ⬝ᵥ (M *ᵥ c)) = 0 := by
    rw [← Finset.mul_sum, ← sum_dotProduct_left, hz, zero_dotProduct, mul_zero]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [hcross, add_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Decoupled stage-cost identity decomposing `stageCost` into the `(leader, mean-field)` block
cost and the $n$ zero-sum deviation costs. -/
theorem stageCost_eq_decoupled {n : ℕ} (hn : 1 ≤ n) {dx du : Type*} [Fintype dx] [Fintype du]
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hQ : Q.IsSymm) (hP : P.IsSymm) (hR : R.IsSymm) (hH : H.IsSymm)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    stageCost Q0 Q P H R0 R x0 x u0 u =
      Sum.elim x0 (meanField x) ⬝ᵥ (augmentedQ Q0 Q P *ᵥ Sum.elim x0 (meanField x)) +
        Sum.elim u0 (meanField u) ⬝ᵥ (augmentedR R0 R *ᵥ Sum.elim u0 (meanField u)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (devField x i ⬝ᵥ ((Q + P + H) *ᵥ devField x i) +
            devField u i ⬝ᵥ (R *ᵥ devField u i)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsum_dx : ∑ i : Fin n, devField x i = 0 := sum_devField_eq_zero hn x
  have hQ_term : (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⬝ᵥ (Q *ᵥ x i) = meanField x ⬝ᵥ (Q *ᵥ meanField x) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (Q *ᵥ devField x i) := by
    simpa only [devField_add_meanField] using inv_mul_sum_devField_add_quad hn hQ x (meanField x)
  have hP_term : (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - x0) ⬝ᵥ (P *ᵥ (x i - x0)) =
      (meanField x - x0) ⬝ᵥ (P *ᵥ (meanField x - x0)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (P *ᵥ devField x i) := by
    have hx0 : ∀ i : Fin n, x i - x0 = devField x i + (meanField x - x0) := fun i ↦ by
      rw [← devField_add_meanField x i]; abel
    simp_rw [hx0]; exact inv_mul_sum_devField_add_quad hn hP x (meanField x - x0)
  have hR_term : (n : ℝ)⁻¹ * ∑ i : Fin n, u i ⬝ᵥ (R *ᵥ u i) = meanField u ⬝ᵥ (R *ᵥ meanField u) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, devField u i ⬝ᵥ (R *ᵥ devField u i) := by
    simpa only [devField_add_meanField] using inv_mul_sum_devField_add_quad hn hR u (meanField u)
  have hH_term : (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (H *ᵥ devField x i) := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) =
        (n : ℝ) * (devField x i ⬝ᵥ (H *ᵥ devField x i)) +
          ∑ j : Fin n, devField x j ⬝ᵥ (H *ᵥ devField x j) := fun i ↦ by
      have hexp : ∀ j : Fin n, (x i - x j) ⬝ᵥ (H *ᵥ (x i - x j)) =
          devField x i ⬝ᵥ (H *ᵥ devField x i) + devField x j ⬝ᵥ (H *ᵥ devField x j) -
            2 * (devField x j ⬝ᵥ (H *ᵥ devField x i)) := fun j ↦ by
        rw [← devField_sub_devField x i j, mulVec_sub, sub_dotProduct, dotProduct_sub,
          dotProduct_sub, dotProduct_mulVec_comm hH (devField x i) (devField x j)]; ring
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← sum_dotProduct_left, hsum_dx, zero_dotProduct, mul_zero, sub_zero]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hn0]; ring
  have haugQ : Sum.elim x0 (meanField x) ⬝ᵥ (augmentedQ Q0 Q P *ᵥ Sum.elim x0 (meanField x)) =
      x0 ⬝ᵥ (Q0 *ᵥ x0) + meanField x ⬝ᵥ (Q *ᵥ meanField x) +
        (meanField x - x0) ⬝ᵥ (P *ᵥ (meanField x - x0)) := by
    rw [augmentedQ_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    have h1 : Sum.elim x0 (meanField x) ∘ Sum.inl = x0 := rfl
    have h2 : Sum.elim x0 (meanField x) ∘ Sum.inr = meanField x := rfl
    rw [h1, h2]
    simp only [add_mulVec, neg_mulVec, mulVec_sub, dotProduct_add, dotProduct_sub, sub_dotProduct,
      dotProduct_neg, dotProduct_mulVec_comm hP (meanField x) x0]; ring
  have haugR : Sum.elim u0 (meanField u) ⬝ᵥ (augmentedR R0 R *ᵥ Sum.elim u0 (meanField u)) =
      u0 ⬝ᵥ (R0 *ᵥ u0) + meanField u ⬝ᵥ (R *ᵥ meanField u) := by
    rw [augmentedR_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]; simp
  have hsplit : (n : ℝ)⁻¹ * (∑ i : Fin n, (x i ⬝ᵥ (Q *ᵥ x i) +
        (x i - x0) ⬝ᵥ (P *ᵥ (x i - x0)) + u i ⬝ᵥ (R *ᵥ u i))) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ⬝ᵥ (Q *ᵥ x i)) + ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - x0) ⬝ᵥ
        (P *ᵥ (x i - x0))) + ((n : ℝ)⁻¹ * ∑ i : Fin n, u i ⬝ᵥ (R *ᵥ u i)) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hcomb : (n : ℝ)⁻¹ * ∑ i : Fin n, (devField x i ⬝ᵥ ((Q + P + H) *ᵥ devField x i) +
        devField u i ⬝ᵥ (R *ᵥ devField u i)) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (Q *ᵥ devField x i)) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (P *ᵥ devField x i)) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (H *ᵥ devField x i)) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, devField u i ⬝ᵥ (R *ᵥ devField u i)) := by
    simp only [add_mulVec, dotProduct_add, Finset.sum_add_distrib, mul_add]
  rw [stageCost_def, hsplit, hQ_term, hP_term, hR_term, hH_term, haugQ, haugR, hcomb]; ring
end StageCostAndDecoupling

/-! ### 4. Assumptions 1 & 2, finite-horizon costs, and stochastic `L²` foundations -/

section AssumptionsAndStochasticFoundations
/-- Stage-weight symmetry and definiteness assumption. -/
def IsPositiveStageWeights {dx du : Type*}
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) : Prop :=
  Q0.IsSymm ∧ R0.IsSymm ∧ Q.IsSymm ∧ P.IsSymm ∧ R.IsSymm ∧ H.IsSymm ∧
    (Q + P + H).PosSemidef ∧ (augmentedQ Q0 Q P).PosSemidef ∧ R0.PosDef ∧ R.PosDef
theorem isPositiveStageWeights_def {dx du : Type*}
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) :
    IsPositiveStageWeights Q0 Q P H R0 R = (Q0.IsSymm ∧ R0.IsSymm ∧ Q.IsSymm ∧ P.IsSymm ∧
      R.IsSymm ∧ H.IsSymm ∧ (Q + P + H).PosSemidef ∧ (augmentedQ Q0 Q P).PosSemidef ∧
      R0.PosDef ∧ R.PosDef) := rfl
@[simp, grind =] lemma isPositiveStageWeights_iff {dx du : Type*}
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) :
    IsPositiveStageWeights Q0 Q P H R0 R ↔ Q0.IsSymm ∧ R0.IsSymm ∧ Q.IsSymm ∧ P.IsSymm ∧
      R.IsSymm ∧ H.IsSymm ∧ (Q + P + H).PosSemidef ∧ (augmentedQ Q0 Q P).PosSemidef ∧
      R0.PosDef ∧ R.PosDef := Iff.rfl
theorem IsPositiveStageWeights.isSymm_augmentedQ {dx du : Type*}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (h : IsPositiveStageWeights Q0 Q P H R0 R) : (augmentedQ Q0 Q P).IsSymm :=
  Papers.arxiv_2012_00239.isSymm_augmentedQ h.1 h.2.2.1 h.2.2.2.1
theorem IsPositiveStageWeights.posDef_augmentedR {dx du : Type*} [Finite du]
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (h : IsPositiveStageWeights Q0 Q P H R0 R) : (augmentedR R0 R).PosDef := by
  let := Fintype.ofFinite du
  have hR0 : R0.PosDef := h.2.2.2.2.2.2.2.2.1; have hR : R.PosDef := h.2.2.2.2.2.2.2.2.2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [isHermitian_iff_isSymm]; exact isSymm_augmentedR h.2.1 h.2.2.2.2.1
  · rw [augmentedR_def, fromBlocks_mulVec, dotProduct_block]
    simp only [star_trivial, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      zero_mulVec, add_zero, zero_add]
    have hnn0 : 0 ≤ (fun x ↦ v (Sum.inl x)) ⬝ᵥ (R0 *ᵥ fun x ↦ v (Sum.inl x)) := by
      simpa using hR0.posSemidef.dotProduct_mulVec_nonneg (fun x ↦ v (Sum.inl x))
    have hnn1 : 0 ≤ (fun x ↦ v (Sum.inr x)) ⬝ᵥ (R *ᵥ fun x ↦ v (Sum.inr x)) := by
      simpa using hR.posSemidef.dotProduct_mulVec_nonneg (fun x ↦ v (Sum.inr x))
    by_cases h0 : (fun x ↦ v (Sum.inl x)) = 0
    · have h1 : (fun x ↦ v (Sum.inr x)) ≠ 0 := fun h1 ↦ hv (by
        ext (i | i) <;> [exact congrFun h0 i; exact congrFun h1 i])
      have hpos : 0 < (fun x ↦ v (Sum.inr x)) ⬝ᵥ (R *ᵥ fun x ↦ v (Sum.inr x)) := by
        simpa using hR.dotProduct_mulVec_pos h1
      linarith
    · have hpos : 0 < (fun x ↦ v (Sum.inl x)) ⬝ᵥ (R0 *ᵥ fun x ↦ v (Sum.inl x)) := by
        simpa using hR0.dotProduct_mulVec_pos h0
      linarith

/-- Nonnegativity of `stageCost` for `1 ≤ n` under `IsPositiveStageWeights`. -/
theorem stageCost_nonneg {n : ℕ} (hn : 1 ≤ n) {dx du : Type*} [Fintype dx] [Fintype du]
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    0 ≤ stageCost Q0 Q P H R0 R x0 x u0 u := by
  rw [stageCost_eq_decoupled hn hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1]
  refine add_nonneg (add_nonneg ?_ ?_) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
  · simpa using hw.2.2.2.2.2.2.2.1.dotProduct_mulVec_nonneg (Sum.elim x0 (meanField x))
  · simpa using hw.posDef_augmentedR.posSemidef.dotProduct_mulVec_nonneg
      (Sum.elim u0 (meanField u))
  · exact add_nonneg
      (by simpa using hw.2.2.2.2.2.2.1.dotProduct_mulVec_nonneg (devField x i))
      (by simpa using hw.2.2.2.2.2.2.2.2.2.posSemidef.dotProduct_mulVec_nonneg (devField u i))

/-- Joint primitive random-variable slice indexed by `Option ℕ`. -/
def primitiveSlice {Ω : Type*} {n : ℕ} {dx : Type*}
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) :
    Option ℕ → Ω → (dx → ℝ) × (Fin n → dx → ℝ)
  | none => fun ω ↦ (x0_init ω, fun i ↦ x_init i ω)
  | some t => fun ω ↦ (w0 t ω, fun i ↦ w t i ω)
theorem primitiveSlice_def {Ω : Type*} {n : ℕ} {dx : Type*} (x0_init : Ω → dx → ℝ)
    (x_init : Fin n → Ω → dx → ℝ) (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) :
    primitiveSlice x0_init x_init w0 w = Option.rec (fun ω ↦ (x0_init ω, fun i ↦ x_init i ω))
      (fun t ω ↦ (w0 t ω, fun i ↦ w t i ω)) := by funext s; cases s <;> rfl
@[simp, grind =] lemma primitiveSlice_none {Ω : Type*} {n : ℕ} {dx : Type*}
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ) (w0 : ℕ → Ω → dx → ℝ)
    (w : ℕ → Fin n → Ω → dx → ℝ) (ω : Ω) :
    primitiveSlice x0_init x_init w0 w none ω = (x0_init ω, fun i ↦ x_init i ω) := rfl
@[simp, grind =] lemma primitiveSlice_some {Ω : Type*} {n : ℕ} {dx : Type*}
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ) (w0 : ℕ → Ω → dx → ℝ)
    (w : ℕ → Fin n → Ω → dx → ℝ) (t : ℕ) (ω : Ω) :
    primitiveSlice x0_init x_init w0 w (some t) ω = (w0 t ω, fun i ↦ w t i ω) := rfl

/-- Primitive noise assumption: measurability, mutual independence, $L^2$, and zero-mean noise. -/
def IsPrimitiveNoise {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx : Type*} [Fintype dx]
    (μ : Measure Ω) (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) : Prop :=
  Measurable x0_init ∧ (∀ i, Measurable (x_init i)) ∧
    (∀ t, Measurable (w0 t)) ∧ (∀ t i, Measurable (w t i)) ∧
    ProbabilityTheory.iIndepFun (primitiveSlice x0_init x_init w0 w) μ ∧
    MeasureTheory.MemLp x0_init 2 μ ∧ (∀ i, MeasureTheory.MemLp (x_init i) 2 μ) ∧
    (∀ t, MeasureTheory.MemLp (w0 t) 2 μ) ∧ (∀ t i, MeasureTheory.MemLp (w t i) 2 μ) ∧
    (∀ t k, ∫ ω, w0 t ω k ∂μ = 0) ∧ (∀ t i k, ∫ ω, w t i ω k ∂μ = 0)
theorem isPrimitiveNoise_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx : Type*} [Fintype dx]
    (μ : Measure Ω) (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) :
    IsPrimitiveNoise μ x0_init x_init w0 w =
      (Measurable x0_init ∧ (∀ i, Measurable (x_init i)) ∧
        (∀ t, Measurable (w0 t)) ∧ (∀ t i, Measurable (w t i)) ∧
        ProbabilityTheory.iIndepFun (primitiveSlice x0_init x_init w0 w) μ ∧
        MeasureTheory.MemLp x0_init 2 μ ∧ (∀ i, MeasureTheory.MemLp (x_init i) 2 μ) ∧
        (∀ t, MeasureTheory.MemLp (w0 t) 2 μ) ∧ (∀ t i, MeasureTheory.MemLp (w t i) 2 μ) ∧
        (∀ t k, ∫ ω, w0 t ω k ∂μ = 0) ∧ (∀ t i k, ∫ ω, w t i ω k ∂μ = 0)) := rfl
@[simp, grind =] lemma isPrimitiveNoise_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx : Type*}
    [Fintype dx] (μ : Measure Ω) (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) :
    IsPrimitiveNoise μ x0_init x_init w0 w ↔
      Measurable x0_init ∧ (∀ i, Measurable (x_init i)) ∧
        (∀ t, Measurable (w0 t)) ∧ (∀ t i, Measurable (w t i)) ∧
        ProbabilityTheory.iIndepFun (primitiveSlice x0_init x_init w0 w) μ ∧
        MeasureTheory.MemLp x0_init 2 μ ∧ (∀ i, MeasureTheory.MemLp (x_init i) 2 μ) ∧
        (∀ t, MeasureTheory.MemLp (w0 t) 2 μ) ∧ (∀ t i, MeasureTheory.MemLp (w t i) 2 μ) ∧
        (∀ t k, ∫ ω, w0 t ω k ∂μ = 0) ∧ (∀ t i k, ∫ ω, w t i ω k ∂μ = 0) := Iff.rfl

section HistoryFactorization
private def pastSliceSet (t : ℕ) : Finset (Option ℕ) := insert none ((Finset.range t).image some)
private lemma some_notMem_pastSliceSet (t : ℕ) : some t ∉ pastSliceSet t := by simp [pastSliceSet]
private lemma mem_pastSliceSet_of_lt {s t : ℕ} (hs : s < t) : some s ∈ pastSliceSet t := by
  simp [pastSliceSet, hs]
private lemma pastSliceSet_mono {t : ℕ} : pastSliceSet t ⊆ pastSliceSet (t + 1) := by
  intro a ha
  simp only [pastSliceSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha ⊢
  rcases ha with rfl | ⟨s, hs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, rfl⟩

private lemma measurable_primitiveSlice {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx : Type*}
    [Fintype dx] {μ : Measure Ω} {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (s : Option ℕ) :
    Measurable (primitiveSlice x0_init x_init w0 w s) := by
  cases s with
  | none => exact hp.1.prodMk (measurable_pi_iff.mpr fun i ↦ hp.2.1 i)
  | some t => exact (hp.2.2.1 t).prodMk (measurable_pi_iff.mpr fun i ↦ hp.2.2.2.1 t i)

private noncomputable def centralizedPastStep {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (g0 : (dx → ℝ) → (Fin n → dx → ℝ) → du → ℝ)
    (gi : Fin n → (dx → ℝ) → (Fin n → dx → ℝ) → du → ℝ)
    (p : ((dx → ℝ) × (Fin n → dx → ℝ)) × ((dx → ℝ) × (Fin n → dx → ℝ))) :
    (dx → ℝ) × (Fin n → dx → ℝ) :=
  (leaderStep A0 D0 B0 p.1.1 p.1.2 (g0 p.1.1 p.1.2) p.2.1,
   followerStep A D E B p.1.1 p.1.2 (fun i ↦ gi i p.1.1 p.1.2) p.2.2)

private lemma measurable_centralizedPastStep {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    {g0 : (dx → ℝ) → (Fin n → dx → ℝ) → du → ℝ}
    {gi : Fin n → (dx → ℝ) → (Fin n → dx → ℝ) → du → ℝ}
    (hg0 : Measurable (fun s : (dx → ℝ) × (Fin n → dx → ℝ) ↦ g0 s.1 s.2))
    (hgi : ∀ i, Measurable (fun s : (dx → ℝ) × (Fin n → dx → ℝ) ↦ gi i s.1 s.2)) :
    Measurable (centralizedPastStep A0 D0 B0 A D E B g0 gi) := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun i ↦ ?_)
  · simp only [leaderStep_def]
    exact (((measurable_mulVec A0).comp (measurable_fst.comp measurable_fst)).add
        ((measurable_mulVec B0).comp (hg0.comp measurable_fst))).add
      ((measurable_mulVec D0).comp (measurable_meanField.comp
        (measurable_snd.comp measurable_fst))) |>.add (measurable_fst.comp measurable_snd)
  · simp only [followerStep_def]
    exact ((((measurable_mulVec A).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_fst))).add
      ((measurable_mulVec B).comp ((hgi i).comp measurable_fst))).add
      ((measurable_mulVec D).comp (measurable_meanField.comp
        (measurable_snd.comp measurable_fst)))).add
      ((measurable_mulVec E).comp (measurable_fst.comp measurable_fst)) |>.add
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

private noncomputable def centralizedPastMap {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ) (g : CentralizedStrategy n dx du) :
    ∀ t : ℕ, (pastSliceSet t → (dx → ℝ) × (Fin n → dx → ℝ)) → (dx → ℝ) × (Fin n → dx → ℝ)
  | 0 => fun p ↦ p ⟨none, by simp [pastSliceSet]⟩
  | t + 1 => fun p ↦ centralizedPastStep (A0 t) (D0 t) (B0 t) (A t) (D t) (E t) (B t)
      (g.leader t) (g.follower t)
      (centralizedPastMap A0 D0 B0 A D E B g t (fun a ↦ p ⟨a.1, pastSliceSet_mono a.2⟩),
       p ⟨some t, mem_pastSliceSet_of_lt (Nat.lt_succ_self t)⟩)

private lemma centralizedPastMap_succ_eq {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ) (g : CentralizedStrategy n dx du)
    (t : ℕ) : centralizedPastMap A0 D0 B0 A D E B g (t + 1) = fun p ↦
      centralizedPastStep (A0 t) (D0 t) (B0 t) (A t) (D t) (E t) (B t)
        (g.leader t) (g.follower t)
        (centralizedPastMap A0 D0 B0 A D E B g t (fun a ↦ p ⟨a.1, pastSliceSet_mono a.2⟩),
         p ⟨some t, mem_pastSliceSet_of_lt (Nat.lt_succ_self t)⟩) := rfl

private lemma measurable_centralizedPastMap {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ) (A D E : ℕ → Matrix dx dx ℝ)
    (B : ℕ → Matrix dx du ℝ) {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (t : ℕ) : Measurable (centralizedPastMap A0 D0 B0 A D E B g t) := by
  induction t with
  | zero => exact measurable_pi_apply _
  | succ t ih =>
    rw [centralizedPastMap_succ_eq]
    exact (measurable_centralizedPastStep (A0 t) (D0 t) (B0 t) (A t) (D t) (E t) (B t)
      (hg.1 t) (hg.2 t)).comp ((ih.comp (measurable_pi_iff.mpr fun _ ↦
        measurable_pi_apply _)).prodMk (measurable_pi_apply _))

private lemma centralizedTraj_eq_centralizedPastMap {Ω : Type*} {n : ℕ} {dx du : Type*}
    [Fintype dx] [Fintype du] (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ) (w0 : ℕ → Ω → dx → ℝ)
    (w : ℕ → Fin n → Ω → dx → ℝ) (g : CentralizedStrategy n dx du) (t : ℕ) (ω : Ω) :
    centralizedTraj A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t =
      centralizedPastMap A0 D0 B0 A D E B g t
        (fun a ↦ primitiveSlice x0_init x_init w0 w a.1 ω) := by
  induction t with | zero => rfl | succ t ih => rw [centralizedTraj_succ, ih]; rfl
end HistoryFactorization

section StochasticTrajProperties
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
variable {μ : Measure Ω} (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
variable (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
variable {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
variable {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}

/-- Measurability of the closed-loop joint state, leader/follower states, and actions at step `t`.
-/
theorem measurable_centralizedTraj (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ) :
    Measurable (fun ω ↦ centralizedTraj A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) := by
  have hfac : (fun ω ↦ centralizedTraj A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =
      (centralizedPastMap A0 D0 B0 A D E B g t) ∘
        (fun ω (a : pastSliceSet t) ↦ primitiveSlice x0_init x_init w0 w a.1 ω) := by
    ext1 ω; exact centralizedTraj_eq_centralizedPastMap A0 D0 B0 A D E B x0_init x_init w0 w g t ω
  rw [hfac]
  exact (measurable_centralizedPastMap A0 D0 B0 A D E B hg t).comp
    (measurable_pi_iff.mpr fun a ↦ measurable_primitiveSlice hp a.1)
theorem measurable_centralizedLeaderState (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ) :
    Measurable (fun ω ↦ centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) :=
  measurable_fst.comp (measurable_centralizedTraj A0 D0 B0 A D E B hp hg t)
theorem measurable_centralizedFollowerState (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ) :
    Measurable (fun ω ↦ centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) :=
  measurable_snd.comp (measurable_centralizedTraj A0 D0 B0 A D E B hp hg t)
theorem measurable_centralizedLeaderAction (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ) :
    Measurable (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) :=
  (hg.1 t).comp (measurable_centralizedTraj A0 D0 B0 A D E B hp hg t)
theorem measurable_centralizedFollowerAction (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ) :
    Measurable (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
      (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) :=
  measurable_pi_iff.mpr fun i ↦
    (hg.2 t i).comp (measurable_centralizedTraj A0 D0 B0 A D E B hp hg t)

/-- Independence of the closed-loop state-action 4-tuple at step `t` from stage-`t` noise. -/
theorem indepFun_centralizedTuple_noise (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t,
         centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t,
         centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t,
         centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t))
      (fun ω ↦ (w0 t ω, fun i ↦ w t i ω)) μ := by
  have hind := hp.2.2.2.2.1.indepFun_finset (pastSliceSet t) {some t}
    (Finset.disjoint_singleton_right.mpr (some_notMem_pastSliceSet t))
    (measurable_primitiveSlice hp)
  let ψ : (dx → ℝ) × (Fin n → dx → ℝ) →
      (dx → ℝ) × (Fin n → dx → ℝ) × (du → ℝ) × (Fin n → du → ℝ) :=
    fun s ↦ (s.1, s.2, g.leader t s.1 s.2, fun i ↦ g.follower t i s.1 s.2)
  have hψ : Measurable ψ := measurable_fst.prodMk (measurable_snd.prodMk
    ((hg.1 t).prodMk (measurable_pi_iff.mpr fun i ↦ hg.2 t i)))
  have hleft : Measurable (ψ ∘ centralizedPastMap A0 D0 B0 A D E B g t) :=
    hψ.comp (measurable_centralizedPastMap A0 D0 B0 A D E B hg t)
  have hright : Measurable (fun p : ({some t} : Finset (Option ℕ)) → (dx → ℝ) × (Fin n → dx → ℝ) ↦
      p ⟨some t, Finset.mem_singleton_self _⟩) := measurable_pi_apply _
  have hL : (fun ω ↦ (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t,
        centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t,
        centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t,
        centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) =
      (ψ ∘ centralizedPastMap A0 D0 B0 A D E B g t) ∘
        (fun ω (a : pastSliceSet t) ↦ primitiveSlice x0_init x_init w0 w a.1 ω) := by
    ext1 ω
    have htr := centralizedTraj_eq_centralizedPastMap A0 D0 B0 A D E B x0_init x_init w0 w g t ω
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun i ↦ ?_)))
    · dsimp only [centralizedLeaderState, ψ, Function.comp_def]; rw [htr]
    · dsimp only [centralizedFollowerState, ψ, Function.comp_def]; rw [htr]
    · dsimp only [centralizedLeaderAction, centralizedLeaderState, centralizedFollowerState,
        ψ, Function.comp_def]; rw [htr]
    · dsimp only [centralizedFollowerAction, centralizedLeaderState, centralizedFollowerState,
        ψ, Function.comp_def]; rw [htr]
  have hR : (fun ω ↦ (w0 t ω, fun i ↦ w t i ω)) =
      (fun p : ({some t} : Finset (Option ℕ)) → (dx → ℝ) × (Fin n → dx → ℝ) ↦
        p ⟨some t, Finset.mem_singleton_self _⟩) ∘
        (fun ω (a : ({some t} : Finset (Option ℕ))) ↦
          primitiveSlice x0_init x_init w0 w a.1 ω) := rfl
  rw [hL, hR]; exact hind.comp hleft hright
end StochasticTrajProperties

/-- `MemLp` preservation under `meanField`, `devField`, and left matrix multiplication. -/
theorem memLp_meanField {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {n : ℕ} {d : Type*} [Fintype d] {x : Fin n → Ω → d → ℝ}
    (hx : ∀ i, MeasureTheory.MemLp (x i) p μ) :
    MeasureTheory.MemLp (fun ω ↦ meanField (fun i ↦ x i ω)) p μ := by
  have heq : (fun ω ↦ meanField (fun i ↦ x i ω)) = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by
    ext ω k; simp [Finset.sum_apply, smul_eq_mul]
  rw [heq]; exact (memLp_finsetSum' Finset.univ fun i _ ↦ hx i).const_smul (n : ℝ)⁻¹
theorem memLp_meanField_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {n : ℕ} {d : Type*} [Fintype d] {x : Ω → Fin n → d → ℝ}
    (hx : ∀ i, MeasureTheory.MemLp (fun ω ↦ x ω i) p μ) :
    MeasureTheory.MemLp (fun ω ↦ meanField (x ω)) p μ :=
  memLp_meanField (x := fun i ω ↦ x ω i) hx
theorem memLp_devField {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {n : ℕ} {d : Type*} [Fintype d] {x : Ω → Fin n → d → ℝ}
    (hx : ∀ i, MeasureTheory.MemLp (fun ω ↦ x ω i) p μ) (i : Fin n) :
    MeasureTheory.MemLp (fun ω ↦ devField (x ω) i) p μ := (hx i).sub (memLp_meanField_fun hx)
theorem memLp_matrix_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (M : Matrix d₁ d₂ ℝ) {X : Ω → d₂ → ℝ}
    (hX : MeasureTheory.MemLp X p μ) : MeasureTheory.MemLp (fun ω ↦ M *ᵥ X ω) p μ := by
  rw [memLp_pi_iff]; intro i
  have hrow : (fun ω ↦ (M *ᵥ X ω) i) = ∑ j : d₂, (M i j) • (fun ω ↦ X ω j) := by
    ext ω; simp [mulVec, dotProduct, Finset.sum_apply, smul_eq_mul]
  rw [hrow]; exact memLp_finsetSum' Finset.univ fun j _ ↦ (hX.eval j).const_smul (M i j)

/-- Zero-mean preservation under `meanField` and `devField`. -/
theorem integral_meanField_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {d : Type*} [Fintype d]
    {w : Fin n → Ω → d → ℝ} (hw_lp : ∀ i, MeasureTheory.MemLp (w i) 2 μ)
    (hw_mean : ∀ i k, ∫ ω, w i ω k ∂μ = 0) (k : d) :
    ∫ ω, meanField (fun i ↦ w i ω) k ∂μ = 0 := by
  have hw_int : ∀ i, Integrable (fun ω ↦ w i ω k) μ := fun i ↦
    (hw_lp i).eval k |>.integrable one_le_two
  simp only [meanField_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hw_int i]; simp [hw_mean]
theorem integral_devField_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {d : Type*} [Fintype d]
    {w : Fin n → Ω → d → ℝ} (hw_lp : ∀ i, MeasureTheory.MemLp (w i) 2 μ)
    (hw_mean : ∀ i k, ∫ ω, w i ω k ∂μ = 0) (i : Fin n) (k : d) :
    ∫ ω, devField (fun j ↦ w j ω) i k ∂μ = 0 := by
  have hi_int : Integrable (fun ω ↦ w i ω k) μ := (hw_lp i).eval k |>.integrable one_le_two
  have hm_int : Integrable (fun ω ↦ meanField (fun j ↦ w j ω) k) μ :=
    (memLp_meanField hw_lp).eval k |>.integrable one_le_two
  change ∫ ω, (w i ω k - meanField (fun j ↦ w j ω) k) ∂μ = 0
  rw [integral_sub hi_int hm_int, hw_mean i k, integral_meanField_zero hw_lp hw_mean k, sub_zero]

/-- Integrability of any matrix bilinear pairing `Y ω ⬝ᵥ (M *ᵥ X ω)` for $L^2$ random vectors. -/
theorem integrable_dotProduct_mulVec_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (M : Matrix d₁ d₂ ℝ)
    {Y : Ω → d₁ → ℝ} {X : Ω → d₂ → ℝ} (hY : MeasureTheory.MemLp Y 2 μ)
    (hX : MeasureTheory.MemLp X 2 μ) : Integrable (fun ω ↦ Y ω ⬝ᵥ (M *ᵥ X ω)) μ := by
  have hsum : (fun ω ↦ Y ω ⬝ᵥ (M *ᵥ X ω)) =
      fun ω ↦ ∑ i : d₁, ∑ j : d₂, M i j * (Y ω i * X ω j) := by
    ext ω; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (memLp_real_mul_integrable (hY.eval i) (hX.eval j)).const_mul (M i j)

/-- **Zero-mean $L^2$ quadratic orthogonality**. -/
theorem integral_add_dotProduct_mulVec_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Type*} [Fintype d] {M : Matrix d d ℝ}
    (hM : M.IsSymm) {X W : Ω → d → ℝ} (hXW : ProbabilityTheory.IndepFun X W μ)
    (hX : MeasureTheory.MemLp X 2 μ) (hW : MeasureTheory.MemLp W 2 μ)
    (hW0 : ∀ k, ∫ ω, W ω k ∂μ = 0) :
    ∫ ω, (X ω + W ω) ⬝ᵥ (M *ᵥ (X ω + W ω)) ∂μ =
      (∫ ω, X ω ⬝ᵥ (M *ᵥ X ω) ∂μ) + (∫ ω, W ω ⬝ᵥ (M *ᵥ W ω) ∂μ) := by
  have hXX := integrable_dotProduct_mulVec_of_memLp M hX hX
  have hWW := integrable_dotProduct_mulVec_of_memLp M hW hW
  have hXMW := integrable_dotProduct_mulVec_of_memLp M hX hW
  have hXXWW : Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω) + W ω ⬝ᵥ (M *ᵥ W ω)) μ := hXX.add hWW
  have hexp : (fun ω ↦ (X ω + W ω) ⬝ᵥ (M *ᵥ (X ω + W ω))) =
      (fun ω ↦ (X ω ⬝ᵥ (M *ᵥ X ω) + W ω ⬝ᵥ (M *ᵥ W ω)) + 2 * (X ω ⬝ᵥ (M *ᵥ W ω))) := by
    ext ω; rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_mulVec_comm hM (W ω) (X ω)]; ring
  have hcross_int : ∀ i j : d, ∫ ω, X ω i * W ω j ∂μ = 0 := fun i j ↦ by
    have hij := hXW.comp (measurable_pi_apply i) (measurable_pi_apply j)
    change ∫ ω, ((fun f : d → ℝ ↦ f i) ∘ X) ω * ((fun f : d → ℝ ↦ f j) ∘ W) ω ∂μ = 0
    rw [hij.integral_fun_mul_eq_mul_integral (hX.eval i).aestronglyMeasurable
      (hW.eval j).aestronglyMeasurable]
    dsimp only [Function.comp_apply]; rw [hW0 j, mul_zero]
  have hcross : ∫ ω, X ω ⬝ᵥ (M *ᵥ W ω) ∂μ = 0 := by
    have hsum : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ W ω)) =
        fun ω ↦ ∑ i : d, ∑ j : d, M i j * (X ω i * W ω j) := by
      ext ω; simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_real_mul_integrable (hX.eval i) (hW.eval j)).const_mul (M i j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (memLp_real_mul_integrable (hX.eval i) (hW.eval j)).const_mul (M i j)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hcross_int i j, mul_zero]
  rw [hexp, integral_add hXXWW (hXMW.const_mul 2), integral_add hXX hWW,
    integral_const_mul, hcross, mul_zero, add_zero]

/-- Strict quadratic coercivity of a positive-definite real matrix `R`. -/
theorem exists_pos_mul_dotProduct_le_of_posDef {du : Type*} [Fintype du]
    {R : Matrix du du ℝ} (hR : R.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : du → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (R *ᵥ v) := by
  classical
  obtain ⟨c, _, hc, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨c, hc, fun v ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ du)‖ ^ 2 = v ⬝ᵥ v := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 v)).1

/-- Strict positive-definite $L^2$ finiteness characterization. -/
theorem memLp_two_iff_lintegral_dotProduct_mulVec_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {du : Type*} [Fintype du] {R : Matrix du du ℝ} (hR : R.PosDef)
    {U : Ω → du → ℝ} (hU : AEStronglyMeasurable U μ) :
    MeasureTheory.MemLp U 2 μ ↔ (∫⁻ ω, ENNReal.ofReal (U ω ⬝ᵥ (R *ᵥ U ω)) ∂μ) ≠ ⊤ := by
  constructor
  · intro hmem
    have hint := integrable_dotProduct_mulVec_of_memLp R hmem hmem
    exact (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa using hR.posSemidef.dotProduct_mulVec_nonneg (U ω))).mpr hint
  · intro hlt
    obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_dotProduct_le_of_posDef hR
    have hle : ∀ ω, ENNReal.ofReal c * ‖U ω‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (U ω ⬝ᵥ (R *ᵥ U ω)) := fun ω ↦ by
      have hsq : ENNReal.ofReal c * ‖U ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (c * ‖U ω‖ ^ 2) := by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul hc.le]
      rw [hsq]; exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (pi_norm_sq_le_dotProduct (U ω)) hc.le).trans (hcoerc (U ω)))
    have hlin_lt : ENNReal.ofReal c * ∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (lintegral_mono hle).trans_lt (lt_top_iff_ne_top.mpr hlt)
    have hnorm_lt : ∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp hlin_lt with ⟨_, h2⟩ | h0 | h0
      · exact h2
      · exact ((ENNReal.ofReal_pos.mpr hc).ne' h0).elim
      · rw [h0]; exact ENNReal.zero_lt_top
    change MeasureTheory.eLpNorm U 2 μ < ⊤
    exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2)
      two_ne_zero ENNReal.ofNat_ne_top hU).mpr (by simpa using hnorm_lt)

private lemma decoupled_stageCost_bounds {n : ℕ} (hn : 1 ≤ n) {dx du : Type*}
    [Fintype dx] [Fintype du] {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    u0 ⬝ᵥ (R0 *ᵥ u0) ≤ stageCost Q0 Q P H R0 R x0 x u0 u ∧
      meanField u ⬝ᵥ (R *ᵥ meanField u) ≤ stageCost Q0 Q P H R0 R x0 x u0 u ∧
      ∀ i : Fin n,
        (n : ℝ)⁻¹ * (devField u i ⬝ᵥ (R *ᵥ devField u i)) ≤ stageCost Q0 Q P H R0 R x0 x u0 u := by
  have hdec := stageCost_eq_decoupled (Q0 := Q0) (R0 := R0) hn
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1 x0 x u0 u
  have haugR : Sum.elim u0 (meanField u) ⬝ᵥ (augmentedR R0 R *ᵥ Sum.elim u0 (meanField u)) =
      u0 ⬝ᵥ (R0 *ᵥ u0) + meanField u ⬝ᵥ (R *ᵥ meanField u) := by
    rw [augmentedR_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]; simp
  have hq : 0 ≤ Sum.elim x0 (meanField x) ⬝ᵥ
      (augmentedQ Q0 Q P *ᵥ Sum.elim x0 (meanField x)) := by
    simpa using hw.2.2.2.2.2.2.2.1.dotProduct_mulVec_nonneg _
  have hu0_nn : 0 ≤ u0 ⬝ᵥ (R0 *ᵥ u0) := by
    simpa using hw.2.2.2.2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg u0
  have hm_nn : 0 ≤ meanField u ⬝ᵥ (R *ᵥ meanField u) := by
    simpa using hw.2.2.2.2.2.2.2.2.2.posSemidef.dotProduct_mulVec_nonneg (meanField u)
  have hterm_nn : ∀ j : Fin n, 0 ≤ devField x j ⬝ᵥ ((Q + P + H) *ᵥ devField x j) +
      devField u j ⬝ᵥ (R *ᵥ devField u j) := fun j ↦ add_nonneg
    (by simpa using hw.2.2.2.2.2.2.1.dotProduct_mulVec_nonneg _)
    (by simpa using hw.2.2.2.2.2.2.2.2.2.posSemidef.dotProduct_mulVec_nonneg _)
  have hd : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (devField x j ⬝ᵥ ((Q + P + H) *ᵥ devField x j) +
      devField u j ⬝ᵥ (R *ᵥ devField u j)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
  refine ⟨by rw [hdec, haugR]; linarith, by rw [hdec, haugR]; linarith, fun i ↦ ?_⟩
  have hle_term : devField u i ⬝ᵥ (R *ᵥ devField u i) ≤
      devField x i ⬝ᵥ ((Q + P + H) *ᵥ devField x i) + devField u i ⬝ᵥ (R *ᵥ devField u i) :=
    le_add_of_nonneg_left (by simpa using hw.2.2.2.2.2.2.1.dotProduct_mulVec_nonneg _)
  have hsum_ge := hle_term.trans (Finset.single_le_sum (f := fun j : Fin n ↦
    devField x j ⬝ᵥ ((Q + P + H) *ᵥ devField x j) + devField u j ⬝ᵥ (R *ᵥ devField u j))
    (fun j _ ↦ hterm_nn j) (Finset.mem_univ i))
  have hinv_le := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  rw [hdec, haugR]; linarith

section FiniteHorizonCost
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
variable (μ : Measure Ω) (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
variable (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
variable (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
variable (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
variable (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (T : ℕ)

/-- Extended-nonnegative (`ℝ≥0∞`) finite-horizon cost functional for a centralized strategy. -/
noncomputable def centralizedFiniteCostENNReal (g : CentralizedStrategy n dx du) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
    (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) ∂μ
theorem centralizedFiniteCostENNReal_def (g : CentralizedStrategy n dx du) :
    centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
        (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
        (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
        (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
        (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) ∂μ := rfl
/-- Extended-nonnegative (`ℝ≥0∞`) finite-horizon cost functional for a decentralized strategy. -/
noncomputable def decentralizedFiniteCostENNReal (g : DecentralizedStrategy n dx du) : ℝ≥0∞ :=
  centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
    x0_init x_init w0 w T g.toCentralized
@[simp, grind =] lemma decentralizedFiniteCostENNReal_def (g : DecentralizedStrategy n dx du) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g.toCentralized := rfl
/-- Real-valued finite-horizon cost functional for a centralized strategy. -/
noncomputable def centralizedFiniteCost (g : CentralizedStrategy n dx du) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.range T, stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
    (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) ∂μ
theorem centralizedFiniteCost_def (g : CentralizedStrategy n dx du) :
    centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      ∫ ω, ∑ t ∈ Finset.range T, stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
        (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
        (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
        (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
        (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) ∂μ := rfl
/-- Real-valued finite-horizon cost functional for a decentralized strategy. -/
noncomputable def decentralizedFiniteCost (g : DecentralizedStrategy n dx du) : ℝ :=
  centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g.toCentralized
@[simp, grind =] lemma decentralizedFiniteCost_def (g : DecentralizedStrategy n dx du) :
    decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g.toCentralized := rfl
end FiniteHorizonCost

section FiniteHorizonIntegrability
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
variable {μ : Measure Ω} (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
variable (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
variable (Q0 Q P H : ℕ → Matrix dx dx ℝ) (R0 R : ℕ → Matrix du du ℝ)
variable {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
variable {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}

/-- Under `IsPrimitiveNoise` and $L^2$ actions up to `T`, states for `t ≤ T` are in `MemLp 2`. -/
theorem memLp_centralizedStates_of_memLp_actions (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (g : CentralizedStrategy n dx du) (T : ℕ)
    (hu : ∀ t < T,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) :
    ∀ t ≤ T,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderState A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ := by
  intro t ht; induction t with
  | zero => exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hx0t, hxt⟩ := ih (Nat.le_of_lt htT); obtain ⟨hu0t, hut⟩ := hu t htT
    have hmean := memLp_meanField_fun hxt
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [centralizedLeaderState_succ, leaderStep_def]
      exact (((memLp_matrix_mulVec (A0 t) hx0t).add (memLp_matrix_mulVec (B0 t) hu0t)).add
        (memLp_matrix_mulVec (D0 t) hmean)).add (hp.2.2.2.2.2.2.2.1 t)
    · simp only [centralizedFollowerState_succ, followerStep_def]
      exact ((((memLp_matrix_mulVec (A t) (hxt i)).add (memLp_matrix_mulVec (B t) (hut i))).add
        (memLp_matrix_mulVec (D t) hmean)).add (memLp_matrix_mulVec (E t) hx0t)).add
        (hp.2.2.2.2.2.2.2.2.1 t i)

/-- Under `IsPrimitiveNoise` and $L^2$ actions up to `T`, each stage cost is `Integrable`. -/
theorem integrable_stageCost_of_memLp_actions (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (g : CentralizedStrategy n dx du) (T : ℕ)
    (hu : ∀ t < T,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) :
    ∀ t < T, Integrable (fun ω ↦ stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
      (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
      (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
      (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
      (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) μ := by
  have hx := memLp_centralizedStates_of_memLp_actions A0 D0 B0 A D E B hp g T hu
  intro t ht; obtain ⟨hx0t, hxt⟩ := hx t (Nat.le_of_lt ht); obtain ⟨hu0t, hut⟩ := hu t ht
  simp only [stageCost_def]
  refine ((integrable_dotProduct_mulVec_of_memLp (Q0 t) hx0t hx0t).add
    (integrable_dotProduct_mulVec_of_memLp (R0 t) hu0t hu0t)).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ ?_).smul (n : ℝ)⁻¹) |>.add
    ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_).smul (2 * (n : ℝ) ^ 2)⁻¹)
  · exact ((integrable_dotProduct_mulVec_of_memLp (Q t) (hxt i) (hxt i)).add
      (integrable_dotProduct_mulVec_of_memLp (P t) ((hxt i).sub hx0t) ((hxt i).sub hx0t))).add
      (integrable_dotProduct_mulVec_of_memLp (R t) (hut i) (hut i))
  · exact integrable_dotProduct_mulVec_of_memLp (H t) ((hxt i).sub (hxt j)) ((hxt i).sub (hxt j))

/-- **Finiteness-$L^2$ equivalence for `centralizedFiniteCostENNReal`**. -/
theorem centralizedFiniteCostENNReal_ne_top_iff (hn : 1 ≤ n)
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (T : ℕ) (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g ≠ ⊤ ↔
      ∀ t < T,
        MeasureTheory.MemLp (fun ω ↦ centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
          (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
        ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
          (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ := by
  let x0s (t : ℕ) (ω : Ω) := centralizedLeaderState A0 D0 B0 A D E B (x0_init ω)
    (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
  let xs (t : ℕ) (ω : Ω) := centralizedFollowerState A0 D0 B0 A D E B (x0_init ω)
    (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
  let u0s (t : ℕ) (ω : Ω) := centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
    (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
  let us (t : ℕ) (ω : Ω) := centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
    (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
  constructor
  · intro hne t ht; have hwt := hw t ht
    have hle_sum : ∀ {f : Ω → ℝ}, (∀ ω, f ω ≤ stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) → (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ⊤ :=
      fun hf ↦ ((lintegral_mono fun ω ↦ le_trans (ENNReal.ofReal_le_ofReal (hf ω))
        (Finset.single_le_sum (f := fun s ↦ ENNReal.ofReal (stageCost (Q0 s) (Q s) (P s) (H s)
          (R0 s) (R s) (x0s s ω) (xs s ω) (u0s s ω) (us s ω)))
          (fun _ _ ↦ bot_le) (Finset.mem_range.mpr ht))).trans_lt
        (lt_top_iff_ne_top.mpr hne)).ne
    have hu0_lp := (memLp_two_iff_lintegral_dotProduct_mulVec_ne_top hwt.2.2.2.2.2.2.2.2.1
      (measurable_centralizedLeaderAction A0 D0 B0 A D E B hp hg t).aestronglyMeasurable).mpr
      (hle_sum fun ω ↦ (decoupled_stageCost_bounds hn hwt _ _ _ _).1)
    have hmean_meas := measurable_meanField.comp
      (measurable_centralizedFollowerAction A0 D0 B0 A D E B hp hg t)
    have hmean_lp := (memLp_two_iff_lintegral_dotProduct_mulVec_ne_top hwt.2.2.2.2.2.2.2.2.2
      hmean_meas.aestronglyMeasurable).mpr
      (hle_sum fun ω ↦ (decoupled_stageCost_bounds hn hwt _ _ _ _).2.1)
    refine ⟨hu0_lp, fun i ↦ ?_⟩
    have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    have hdev_scaled := hle_sum fun ω ↦ (decoupled_stageCost_bounds hn hwt _ _ _ _).2.2 i
    have hdev_eq : (∫⁻ ω, ENNReal.ofReal ((n : ℝ)⁻¹ *
          (devField (us t ω) i ⬝ᵥ (R t *ᵥ devField (us t ω) i))) ∂μ) = ENNReal.ofReal (n : ℝ)⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (devField (us t ω) i ⬝ᵥ (R t *ᵥ devField (us t ω) i)) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hinv_pos.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hdev_eq] at hdev_scaled
    have hdev_ne : (∫⁻ ω, ENNReal.ofReal
        (devField (us t ω) i ⬝ᵥ (R t *ᵥ devField (us t ω) i)) ∂μ) ≠ ⊤ :=
      fun htop ↦ hdev_scaled (by simp [htop, (ENNReal.ofReal_pos.mpr hinv_pos).ne'])
    have hdev_lp := (memLp_two_iff_lintegral_dotProduct_mulVec_ne_top hwt.2.2.2.2.2.2.2.2.2
      (((measurable_pi_apply i).comp (measurable_centralizedFollowerAction A0 D0 B0 A D E B
        hp hg t)).sub hmean_meas).aestronglyMeasurable).mpr hdev_ne
    have hrecon : (fun ω ↦ us t ω i) = fun ω ↦ devField (us t ω) i + meanField (us t ω) :=
      funext fun ω ↦ (devField_add_meanField (us t ω) i).symm
    rw [hrecon]; exact hdev_lp.add hmean_lp
  · intro hu
    have hint_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, stageCost (Q0 t) (Q t) (P t) (H t)
        (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) μ :=
      integrable_finsetSum (Finset.range T) fun t ht ↦ integrable_stageCost_of_memLp_actions
        A0 D0 B0 A D E B Q0 Q P H R0 R hp g T hu t (Finset.mem_range.mp ht)
    have hnn : ∀ ω (t : ℕ), t ∈ Finset.range T → 0 ≤ stageCost (Q0 t) (Q t) (P t) (H t)
        (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω) := fun ω t ht ↦
      stageCost_nonneg hn (hw t (Finset.mem_range.mp ht)) _ _ _ _
    have hrew : (fun ω ↦ ∑ t ∈ Finset.range T, ENNReal.ofReal (stageCost (Q0 t) (Q t) (P t) (H t)
        (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω))) = fun ω ↦ ENNReal.ofReal
        (∑ t ∈ Finset.range T, stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
          (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) :=
      funext fun ω ↦ (ENNReal.ofReal_sum_of_nonneg (hnn ω)).symm
    rw [centralizedFiniteCostENNReal_def]
    change (∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (stageCost (Q0 t) (Q t) (P t) (H t)
      (R0 t) (R t) (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) ∂μ) ≠ ⊤
    rw [hrew]; exact (lintegral_ofReal_ne_top_iff_integrable hint_sum.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg (hnn ω))).mpr hint_sum

/-- Bridge between `centralizedFiniteCostENNReal` and `ENNReal.ofReal ∘ centralizedFiniteCost`. -/
theorem centralizedFiniteCostENNReal_eq_ofReal (hn : 1 ≤ n)
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (T : ℕ) (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w T g ≠ ⊤) :
    centralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      ENNReal.ofReal (centralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g) := by
  have hu := (centralizedFiniteCostENNReal_ne_top_iff A0 D0 B0 A D E B Q0 Q P H R0 R
    hn hp T hw hg).mp hfin
  let sc (t : ℕ) (ω : Ω) := stageCost (Q0 t) (Q t) (P t) (H t) (R0 t) (R t)
    (centralizedLeaderState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction A0 D0 B0 A D E B (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
  have hint_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, sc t ω) μ :=
    integrable_finsetSum (Finset.range T) fun t ht ↦ integrable_stageCost_of_memLp_actions
      A0 D0 B0 A D E B Q0 Q P H R0 R hp g T hu t (Finset.mem_range.mp ht)
  have hnn : ∀ ω, ∀ t ∈ Finset.range T, 0 ≤ sc t ω := fun ω t ht ↦
    stageCost_nonneg hn (hw t (Finset.mem_range.mp ht)) _ _ _ _
  rw [centralizedFiniteCostENNReal_def, centralizedFiniteCost_def]
  change (∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (sc t ω) ∂μ) =
    ENNReal.ofReal (∫ ω, ∑ t ∈ Finset.range T, sc t ω ∂μ)
  rw [ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun ω ↦ Finset.sum_nonneg (hnn ω))]
  exact lintegral_congr fun ω ↦ (ENNReal.ofReal_sum_of_nonneg (hnn ω)).symm

/-- Finiteness-$L^2$ equivalence for `decentralizedFiniteCostENNReal`. -/
theorem decentralizedFiniteCostENNReal_ne_top_iff (hn : 1 ≤ n)
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (T : ℕ) (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g ≠ ⊤ ↔
      ∀ t < T,
        MeasureTheory.MemLp (fun ω ↦ decentralizedLeaderAction A0 D0 B0 A D E B (x0_init ω)
          (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
        ∀ i, MeasureTheory.MemLp (fun ω ↦ decentralizedFollowerAction A0 D0 B0 A D E B (x0_init ω)
          (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ :=
  centralizedFiniteCostENNReal_ne_top_iff A0 D0 B0 A D E B Q0 Q P H R0 R hn hp T hw
    hg.toCentralized

theorem decentralizedFiniteCostENNReal_eq_ofReal (hn : 1 ≤ n)
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (T : ℕ) (hw : ∀ t < T, IsPositiveStageWeights (Q0 t) (Q t) (P t) (H t) (R0 t) (R t))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g)
    (hfin : decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w T g ≠ ⊤) :
    decentralizedFiniteCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w T g =
      ENNReal.ofReal (decentralizedFiniteCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w T g) :=
  centralizedFiniteCostENNReal_eq_ofReal A0 D0 B0 A D E B Q0 Q P H R0 R hn hp T hw
    hg.toCentralized hfin
end FiniteHorizonIntegrability

end AssumptionsAndStochasticFoundations
end Papers.arxiv_2012_00239
