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

public import Papers.arxiv_2012_02838.IntermittentEstimation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration

/-!
# Intermittent Mean-Field Sharing: Approximate Saddle-Point Strategy

Formalization of Problem 2 and Theorem 2 (approximate saddle-point optimality under Intermittent
Mean-Field Sharing, IMFS) in Baharloo, Arabneydi, and Aghdam (`arXiv:2012.02838`), building on
the statistical assumptions and $O(1/n)$ estimation error bound in `IntermittentEstimation`:

- **Admissible disturbances (`IsAdmissibleDisturbance`)**: coordinatewise $L^2(\mu)$ disturbance
  processes $(d^0, d)$ adapted (non-anticipative) with respect to the primitive shock history
  `primitiveHistoryAt`.
- **Penalty constant (`imfsApproxPenaltyConst`, `imfsApproxPenaltyConst_nonneg`)**: explicit
  $n$-independent constant $C \ge 0$ weighting the stage estimation-error second moments by the
  augmented Riccati control-perturbation Hessian.
- **Approximate saddle-point strategy (`theorem2_imfs_approx_saddlePoint`)**: under Assumption 1,
  stage disturbance concavity, and Assumptions 2–3, there exists an $n$-independent constant
  $C \ge 0$ such that
  $0 \le \sup_{\mathbf{d}} J^\gamma_n(\mathbf{g}_{\mathrm{IMFS}}, \mathbf{d}) - J^{\gamma,\ast}_n
  \le C / n \to 0$ as $n \to \infty$ (Problem 2, Theorem 2).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsAdmissibleDisturbance`, `imfsApproxPenaltyConst`, `imfsApproxPenaltyConst_nonneg`,
  `theorem2_imfs_approx_saddlePoint`.

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section II: Problem 2 (lines 169–175).
- Section III: approximate IMFS strategy Equation (8) (lines 290–295) and Theorem 2
  (lines 298–300).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2012_02838

open Matrix ProbabilityTheory MeasureTheory

/-! ### Section 1: Private feedback-gain, mean-deviation, and Schur-complement helpers -/

section PrivateHelpers

private lemma meanField_const {n d : ℕ} [NeZero n] (c : Fin d → ℝ) :
    meanField (fun _ : Fin n ↦ c) = c := by
  ext k; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [meanField_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

private lemma worstCaseDisturbance_leader_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (x : Fin n → Fin ℓx → ℝ) : (sys.worstCaseDisturbance γ n).leader t x0 x =
      (sys.augDistGain γ t).toBlocks₁₁ *ᵥ x0 + (sys.augDistGain γ t).toBlocks₁₂ *ᵥ meanField x :=
  rfl

private lemma worstCaseDisturbance_follower_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) (i : Fin n)
    (x0 : Fin ℓx → ℝ) (x : Fin n → Fin ℓx → ℝ) :
    (sys.worstCaseDisturbance γ n).follower t i x0 x =
      (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 + (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField x +
        sys.devDistGain γ t *ᵥ deviation x i := rfl

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma memLp_mulVec_coord {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} (M : Matrix ι κ ℝ) {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) (r : ι) :
    MemLp (fun ω ↦ (M *ᵥ X ω) r) 2 μ := by
  classical
  have hpt : (fun ω ↦ (M *ᵥ X ω) r) = fun ω ↦ ∑ j : κ, M r j * X ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hpt]
  have hsum : ∀ s : Finset κ, MemLp (fun ω ↦ ∑ j ∈ s, M r j * X ω j) 2 μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun ω ↦ ∑ j ∈ insert a s, M r j * X ω j) =
          fun ω ↦ M r a * X ω a + ∑ j ∈ s, M r j * X ω j := by
        ext ω; exact Finset.sum_insert ha
      rw [h1]; exact ((hX a).const_mul (M r a)).add ih
  exact hsum Finset.univ

private lemma devDistGain_eq {ℓx ℓu T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) : sys.devDistGain γ t =
      (γ ^ 2)⁻¹ • (sys.devRiccati γ t.succ *
        (sys.devDelta γ t (sys.devRiccati γ t.succ))⁻¹ * sys.A t) := rfl

private lemma augDistGain_eq {ℓx ℓu T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) : sys.augDistGain γ t =
      (γ ^ 2)⁻¹ • (sys.augRiccati γ t.succ *
        (sys.augDelta γ t (sys.augRiccati γ t.succ))⁻¹ * sys.augA t) := rfl

private lemma optimalValue_eq {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (n : ℕ)
    (covDevInit : Fin n → Matrix (Fin ℓx) (Fin ℓx) ℝ) (meanDevInit : Fin n → Fin ℓx → ℝ)
    (covAugInit : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) (meanAugInit : Fin ℓx ⊕ Fin ℓx → ℝ)
    (covDevNoise : Fin T → Fin n → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (covAugNoise : Fin T → Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) :
    sys.optimalValue γ n covDevInit meanDevInit covAugInit meanAugInit covDevNoise covAugNoise =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ((sys.devRiccati γ 0 * covDevInit i).trace +
          meanDevInit i ⬝ᵥ (sys.devRiccati γ 0 *ᵥ meanDevInit i) +
          ∑ t : Fin T, (sys.devRiccati γ t.succ * covDevNoise t i).trace)) +
        (sys.augRiccati γ 0 * covAugInit).trace +
        meanAugInit ⬝ᵥ (sys.augRiccati γ 0 *ᵥ meanAugInit) +
        ∑ t : Fin T, (sys.augRiccati γ t.succ * covAugNoise t).trace := rfl

private lemma vecMean_deviation_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} [NeZero n] {Y : Fin n → Ω → Fin d → ℝ} {m : Fin d → ℝ}
    (hLp : ∀ i k, MemLp (fun ω ↦ Y i ω k) 2 μ) (hMean : ∀ i, vecMean μ (Y i) = m)
    (i : Fin n) : vecMean μ (fun ω ↦ deviation (fun j ↦ Y j ω) i) = 0 := by
  have hmbar := vecMean_ensembleMean (NeZero.ne n) (fun j k ↦ (hLp j k).integrable one_le_two) hMean
  ext k; simp only [vecMean_apply, deviation_apply, Pi.zero_apply]
  rw [integral_sub ((hLp i k).integrable one_le_two)
    ((memLp_meanField hLp k).integrable one_le_two)]
  have h1 : ∫ ω, Y i ω k ∂μ = m k := by simpa [vecMean_apply] using congrFun (hMean i) k
  have h2 : ∫ ω, meanField (fun j ↦ Y j ω) k ∂μ = m k := by
    simpa [vecMean_apply] using congrFun hmbar k
  rw [h1, h2, sub_self]

private lemma fin_sum_sub_eq_last_sub_zero {T : ℕ} (f : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (f t.succ - f t.castSucc) = f (Fin.last T) - f 0 := by
  induction T with
  | zero => simp [Fin.last]
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]; have hih := ih (fun k ↦ f k.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last] at hih ⊢; linarith

private lemma schur_perturbation_quad_cancel {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (B : Matrix m k ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hM : M.PosSemidef) (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) (δv : k → ℝ) :
    let H := (γ ^ 2) • (1 : Matrix m m ℝ) - M
    δv ⬝ᵥ ((lqrControlHessian B R M + Bᵀ * M * H⁻¹ * M * B) *ᵥ δv) -
      (-((H⁻¹ * (M * B)) *ᵥ δv)) ⬝ᵥ (H *ᵥ (-((H⁻¹ * (M * B)) *ᵥ δv))) =
      δv ⬝ᵥ (lqrControlHessian B R M *ᵥ δv) := by
  intro H; have hHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hγM.isUnit)
  have h1 : (-((H⁻¹ * (M * B)) *ᵥ δv)) ⬝ᵥ (H *ᵥ (-((H⁻¹ * (M * B)) *ᵥ δv))) =
      ((H⁻¹ * (M * B)) *ᵥ δv) ⬝ᵥ ((M * B) *ᵥ δv) := by
    rw [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc H H⁻¹ (M * B), hHinv, Matrix.one_mul]
  have h2 : ((H⁻¹ * (M * B)) *ᵥ δv) ⬝ᵥ ((M * B) *ᵥ δv) =
      δv ⬝ᵥ ((Bᵀ * M * H⁻¹ * M * B) *ᵥ δv) := by
    have htr : (M * B)ᵀ = Bᵀ * M := by rw [Matrix.transpose_mul, hM.isHermitian.isSymm.eq]
    symm
    calc δv ⬝ᵥ ((Bᵀ * M * H⁻¹ * M * B) *ᵥ δv) = δv ⬝ᵥ ((M * B)ᵀ *ᵥ ((H⁻¹ * (M * B)) *ᵥ δv)) := by
            rw [← htr]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ((M * B) *ᵥ δv) ⬝ᵥ ((H⁻¹ * (M * B)) *ᵥ δv) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ((H⁻¹ * (M * B)) *ᵥ δv) ⬝ᵥ ((M * B) *ᵥ δv) := dotProduct_comm _ _
  rw [h1, h2, Matrix.add_mulVec, dotProduct_add]; ring

private def projPrevHistory {ℓx n m : ℕ}
    (h : PrimitiveHistory ℓx n (m + 1)) : PrimitiveHistory ℓx n m :=
  (h.1, h.2.1, fun s : Fin m ↦ h.2.2 s.castSucc)

private lemma measurable_projPrevHistory {ℓx n m : ℕ} :
    Measurable (projPrevHistory (ℓx := ℓx) (n := n) (m := m)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (measurable_pi_iff.mp (measurable_snd.comp measurable_snd)) s.castSucc))

private lemma projPrevHistory_primitiveHistoryAt {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (ω : Ω) :
    projPrevHistory (primitiveHistoryAt x₀Init xInit w₀ w t.succ ω) =
      primitiveHistoryAt x₀Init xInit w₀ w t.castSucc ω := by
  ext <;> rfl

private lemma primitiveHistoryAt_snd_snd_last {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w t.succ ω).2.2 (Fin.last t.1) = (w₀ t ω, w t ω) := rfl

private lemma measurable_worstCaseLeader {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) :
    Measurable fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
      (sys.worstCaseDisturbance γ n).leader t p.1 p.2 := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  simp only [worstCaseDisturbance_leader_eq, Pi.add_apply, Matrix.mulVec, dotProduct,
    meanField_apply]
  fun_prop

private lemma measurable_worstCaseFollower {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) :
    Measurable fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
      fun i ↦ (sys.worstCaseDisturbance γ n).follower t i p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦ ?_
  simp only [worstCaseDisturbance_follower_eq, Pi.add_apply, Matrix.mulVec, dotProduct,
    meanField_apply, deviation_apply]
  fun_prop

end PrivateHelpers

/-! ### Section 2: Problem 2 / Theorem 2 approximate saddle-point strategy under IMFS -/

section Theorem2IMFSApproxSaddlePoint

/-- Admissibility of a disturbance process $(d^0, d)$: coordinatewise $L^2(\mu)$ integrability and
non-anticipativity with respect to the primitive shock history up to stage $t$. -/
structure IsAdmissibleDisturbance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ) : Prop where
  d₀_memLp : ∀ t k, MemLp (fun ω ↦ d₀ t ω k) 2 μ
  d_memLp : ∀ t i k, MemLp (fun ω ↦ d t ω i k) 2 μ
  adapted : ∀ t : Fin T, ∃ (φ₀ : PrimitiveHistory ℓx n t.1 → Fin ℓx → ℝ)
      (φ : PrimitiveHistory ℓx n t.1 → Fin n → Fin ℓx → ℝ), Measurable φ₀ ∧ Measurable φ ∧
      (∀ ω, d₀ t ω = φ₀ (primitiveHistoryAt x₀Init xInit w₀ w t.castSucc ω)) ∧
      (∀ ω, d t ω = φ (primitiveHistoryAt x₀Init xInit w₀ w t.castSucc ω))

private noncomputable def imfsStagePenaltyMat {ℓx ℓu T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) : Matrix (Fin ℓx) (Fin ℓx) ℝ :=
  let Hγ := (γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) - sys.augRiccati γ t.succ
  let Ppen := lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) +
    (sys.augB t)ᵀ * sys.augRiccati γ t.succ * Hγ⁻¹ * sys.augRiccati γ t.succ * sys.augB t
  let Kerr : Matrix (Fin ℓu ⊕ Fin ℓu) (Fin ℓx) ℝ := Matrix.of fun r c ↦ match r with
      | Sum.inl r₁ => sys.augGain12 γ t r₁ c
      | Sum.inr r₂ => (sys.augGain22 γ t - sys.devGain γ t) r₂ c
  Kerrᵀ * Ppen * Kerr

/-- Explicit $n$-independent quadratic perturbation penalty constant $C \ge 0$ in Theorem 2. -/
noncomputable def imfsApproxPenaltyConst {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ) («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ) : ℝ :=
  ∑ t : Fin T,
    entryAbsSum (imfsStagePenaltyMat sys γ t) * imfsErrorBoundSeq sys γ «Σx₁» «Σw» t.castSucc

lemma imfsApproxPenaltyConst_nonneg {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ) («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ) :
    0 ≤ imfsApproxPenaltyConst sys γ «Σx₁» «Σw» := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (entryAbsSum_nonneg _) (imfsErrorBoundSeq_nonneg sys γ «Σx₁» «Σw» t.castSucc)

private noncomputable def imfsOpenLoopCost {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) : ℝ :=
  let traj := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w
  let x₀ := fun k ↦ (traj k).1; let x := fun k ↦ (traj k).2.1; let mhat := fun k ↦ (traj k).2.2
  let u₀ := fun t ↦ sys.augGain11 γ t *ᵥ x₀ t.castSucc + sys.augGain12 γ t *ᵥ mhat t.castSucc
  let u := fun t i ↦ sys.devGain γ t *ᵥ x t.castSucc i + sys.augGain21 γ t *ᵥ x₀ t.castSucc +
      (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t.castSucc
  pathwiseCost sys γ x₀ x u₀ u d₀ d

private noncomputable def imfsFeedbackClosedLoop {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (dp : DisturbancePolicy ℓx n T)
    (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    Fin (T + 1) → (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) × (Fin ℓx → ℝ) :=
  Fin.induction (x₀Init, xInit, if obs 0 then meanField xInit else m₁) fun t prev ↦
    let u0t := sys.augGain11 γ t *ᵥ prev.1 + sys.augGain12 γ t *ᵥ prev.2.2
    let ut := fun i ↦ sys.devGain γ t *ᵥ prev.2.1 i + sys.augGain21 γ t *ᵥ prev.1 +
        (sys.augGain22 γ t - sys.devGain γ t) *ᵥ prev.2.2
    let x0Next := sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u0t + sys.S₀ t *ᵥ meanField prev.2.1 +
      dp.leader t prev.1 prev.2.1 + w₀ t
    let xNext := fun i ↦ sys.A t *ᵥ prev.2.1 i + sys.B t *ᵥ ut i + sys.S t *ᵥ meanField prev.2.1 +
      sys.E t *ᵥ prev.1 + dp.follower t i prev.1 prev.2.1 + w t i
    (x0Next, xNext, if obs t.succ then meanField xNext
      else (sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ prev.2.2 +
        (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ prev.1 +
        meanField (fun i ↦ dp.follower t i prev.1 prev.2.1))

private lemma imfsFeedbackClosedLoop_eq_openLoop {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (dp : DisturbancePolicy ℓx n T)
    (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    let fb := imfsFeedbackClosedLoop sys γ dp m₁ obs x₀Init xInit w₀ w
    fb = imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit
      (fun t ↦ dp.leader t (fb t.castSucc).1 (fb t.castSucc).2.1)
      (fun t i ↦ dp.follower t i (fb t.castSucc).1 (fb t.castSucc).2.1) w₀ w := by
  dsimp only; funext k; induction k using Fin.induction with
  | zero => simp [imfsFeedbackClosedLoop, imfsClosedLoopTrajectory_zero]
  | succ t ih =>
    simp only [imfsFeedbackClosedLoop, Fin.induction_succ, imfsClosedLoopTrajectory_succ] at ih ⊢
    rw [ih]

private lemma worstCaseDisturbance_admissible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
    {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    (hx₀ : ∀ k, MemLp (fun ω ↦ x₀Init ω k) 2 μ) (hx : ∀ i k, MemLp (fun ω ↦ xInit ω i k) 2 μ)
    (hw₀ : ∀ t k, MemLp (fun ω ↦ w₀ t ω k) 2 μ) (hw : ∀ t i k, MemLp (fun ω ↦ w t ω i k) 2 μ) :
    let dp := sys.worstCaseDisturbance γ n
    let fb := fun ω ↦
      imfsFeedbackClosedLoop sys γ dp m₁ obs (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    IsAdmissibleDisturbance μ x₀Init xInit w₀ w
      (fun t ω ↦ dp.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2.1)
      (fun t ω i ↦ dp.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2.1) := by
  dsimp only; set dp := sys.worstCaseDisturbance γ n
  set fb := fun ω ↦ imfsFeedbackClosedLoop sys γ dp m₁ obs (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
  have hfb : ∀ k : Fin (T + 1), (∀ r, MemLp (fun ω ↦ (fb ω k).1 r) 2 μ) ∧
      (∀ i r, MemLp (fun ω ↦ (fb ω k).2.1 i r) 2 μ) ∧ (∀ r, MemLp (fun ω ↦ (fb ω k).2.2 r) 2 μ) ∧
      ∃ (ψ₀ : PrimitiveHistory ℓx n k.1 → Fin ℓx → ℝ)
        (ψ : PrimitiveHistory ℓx n k.1 → Fin n → Fin ℓx → ℝ)
        (ψm : PrimitiveHistory ℓx n k.1 → Fin ℓx → ℝ),
        Measurable ψ₀ ∧ Measurable ψ ∧ Measurable ψm ∧
        (∀ ω, (fb ω k).1 = ψ₀ (primitiveHistoryAt x₀Init xInit w₀ w k ω)) ∧
        (∀ ω, (fb ω k).2.1 = ψ (primitiveHistoryAt x₀Init xInit w₀ w k ω)) ∧
        (∀ ω, (fb ω k).2.2 = ψm (primitiveHistoryAt x₀Init xInit w₀ w k ω)) := by
    intro k; induction k using Fin.induction with
    | zero =>
      refine ⟨hx₀, hx, ?_, fun h ↦ h.1, fun h ↦ h.2.1,
        fun h ↦ if obs 0 then meanField h.2.1 else m₁,
        measurable_fst, measurable_fst.comp measurable_snd, ?_,
        fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · intro r; simp only [fb, imfsFeedbackClosedLoop, Fin.induction_zero]
        cases obs 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact memLp_const (m₁ r)
        · simp only [↓reduceIte]; exact memLp_meanField hx r
      · cases obs 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact measurable_const
        · refine measurable_pi_iff.mpr fun r ↦ ?_
          simp only [↓reduceIte, meanField_apply]; fun_prop
    | succ t ih =>
      obtain ⟨hx0t, hxt, hmt, ψ₀, ψ, ψm, hψ₀m, hψm, hψmm, hψ₀eq, hψeq, hψmeq⟩ := ih
      have hu0t : ∀ r, MemLp (fun ω ↦ (sys.augGain11 γ t *ᵥ (fb ω t.castSucc).1 +
          sys.augGain12 γ t *ᵥ (fb ω t.castSucc).2.2) r) 2 μ :=
        fun r ↦ (memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ hmt r)
      have hut : ∀ i r, MemLp (fun ω ↦ (sys.devGain γ t *ᵥ (fb ω t.castSucc).2.1 i +
          sys.augGain21 γ t *ᵥ (fb ω t.castSucc).1 +
          (sys.augGain22 γ t - sys.devGain γ t) *ᵥ (fb ω t.castSucc).2.2) r) 2 μ := fun i r ↦
        ((memLp_mulVec_coord _ (hxt i) r).add (memLp_mulVec_coord _ hx0t r)).add
          (memLp_mulVec_coord _ hmt r)
      have hd0t : ∀ r,
          MemLp (fun ω ↦ dp.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2.1 r) 2 μ :=
        fun r ↦ (memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ (memLp_meanField hxt) r)
      have hdt : ∀ i r, MemLp (fun ω ↦
          dp.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2.1 r) 2 μ := fun i r ↦
        ((memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ (memLp_meanField hxt) r)).add
          (memLp_mulVec_coord _ (memLp_deviation hxt i) r)
      have hx0Next : ∀ r, MemLp (fun ω ↦ (fb ω t.succ).1 r) 2 μ := fun r ↦ by
        simp only [fb, imfsFeedbackClosedLoop, Fin.induction_succ]
        exact ((((memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ hu0t r)).add
          (memLp_mulVec_coord _ (memLp_meanField hxt) r)).add (hd0t r)).add (hw₀ t r)
      have hxNext : ∀ i r, MemLp (fun ω ↦ (fb ω t.succ).2.1 i r) 2 μ := fun i r ↦ by
        simp only [fb, imfsFeedbackClosedLoop, Fin.induction_succ]
        exact (((((memLp_mulVec_coord _ (hxt i) r).add (memLp_mulVec_coord _ (hut i) r)).add
          (memLp_mulVec_coord _ (memLp_meanField hxt) r)).add
          (memLp_mulVec_coord _ hx0t r)).add (hdt i r)).add (hw t i r)
      have hmNext : ∀ r, MemLp (fun ω ↦ (fb ω t.succ).2.2 r) 2 μ := fun r ↦ by
        simp only [fb, imfsFeedbackClosedLoop, Fin.induction_succ]; cases obs t.succ
        · exact ((memLp_mulVec_coord _ hmt r).add (memLp_mulVec_coord _ hx0t r)).add
            (memLp_meanField (fun i r' ↦ hdt i r') r)
        · exact memLp_meanField hxNext r
      refine ⟨hx0Next, hxNext, hmNext, ?_⟩
      have hψ₀p := hψ₀m.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      have hψp := hψm.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      have hψmp := hψmm.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      let ψ₀Next : PrimitiveHistory ℓx n (t.1 + 1) → Fin ℓx → ℝ := fun h ↦
        let x0p := ψ₀ (projPrevHistory h); let xp := ψ (projPrevHistory h); sys.A₀ t *ᵥ x0p +
          sys.B₀ t *ᵥ (sys.augGain11 γ t *ᵥ x0p + sys.augGain12 γ t *ᵥ ψm (projPrevHistory h)) +
          sys.S₀ t *ᵥ meanField xp + dp.leader t x0p xp + (h.2.2 (Fin.last t.1)).1
      let ψNext : PrimitiveHistory ℓx n (t.1 + 1) → Fin n → Fin ℓx → ℝ := fun h i ↦
        let x0p := ψ₀ (projPrevHistory h); let xp := ψ (projPrevHistory h)
        let up := sys.devGain γ t *ᵥ xp i + sys.augGain21 γ t *ᵥ x0p +
          (sys.augGain22 γ t - sys.devGain γ t) *ᵥ ψm (projPrevHistory h)
        sys.A t *ᵥ xp i + sys.B t *ᵥ up + sys.S t *ᵥ meanField xp +
          sys.E t *ᵥ x0p + dp.follower t i x0p xp + (h.2.2 (Fin.last t.1)).2 i
      let ψmNext : PrimitiveHistory ℓx n (t.1 + 1) → Fin ℓx → ℝ := fun h ↦
        if obs t.succ then meanField (ψNext h)
        else (sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ ψm (projPrevHistory h) +
          (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ ψ₀ (projPrevHistory h) +
          meanField (fun i ↦ dp.follower t i (ψ₀ (projPrevHistory h)) (ψ (projPrevHistory h)))
      have hψ₀Next_meas : Measurable ψ₀Next := by
        refine measurable_pi_iff.mpr fun r ↦ ?_; simp only [ψ₀Next, projPrevHistory, dp,
          worstCaseDisturbance_leader_eq, Pi.add_apply, Matrix.mulVec, dotProduct, meanField_apply]
        fun_prop
      have hψNext_meas : Measurable ψNext := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦ ?_; simp only [ψNext,
          projPrevHistory, dp, worstCaseDisturbance_follower_eq, Pi.add_apply, Matrix.mulVec,
          dotProduct, meanField_apply, deviation_apply]; fun_prop
      have hψmNext_meas : Measurable ψmNext := by
        simp only [ψmNext]; cases obs t.succ
        · simp only [Bool.false_eq_true, ↓reduceIte]; refine measurable_pi_iff.mpr fun r ↦ ?_
          simp only [projPrevHistory, dp, worstCaseDisturbance_follower_eq, Pi.add_apply,
            Matrix.mulVec, dotProduct, meanField_apply, deviation_apply]; fun_prop
        · simp only [↓reduceIte]; refine measurable_pi_iff.mpr fun r ↦ ?_
          simp only [meanField_apply]; fun_prop
      refine ⟨ψ₀Next, ψNext, ψmNext, hψ₀Next_meas, hψNext_meas, hψmNext_meas, ?_, ?_, ?_⟩
      · intro ω
        have h1 := hψ₀eq ω; have h2 := hψeq ω; have h3 := hψmeq ω
        dsimp only [fb] at h1 h2 h3 ⊢; simp only [imfsFeedbackClosedLoop] at h1 h2 h3
        simp only [imfsFeedbackClosedLoop, Fin.induction_succ, ψ₀Next,
          projPrevHistory_primitiveHistoryAt, primitiveHistoryAt_snd_snd_last]; rw [h1, h2, h3]
      · intro ω
        have h1 := hψ₀eq ω; have h2 := hψeq ω; have h3 := hψmeq ω
        dsimp only [fb] at h1 h2 h3 ⊢; simp only [imfsFeedbackClosedLoop] at h1 h2 h3
        simp only [imfsFeedbackClosedLoop, Fin.induction_succ, ψNext,
          projPrevHistory_primitiveHistoryAt, primitiveHistoryAt_snd_snd_last]
        ext i r; rw [h1, h2, h3]
      · intro ω
        have h1 := hψ₀eq ω; have h2 := hψeq ω; have h3 := hψmeq ω
        dsimp only [fb] at h1 h2 h3 ⊢; simp only [imfsFeedbackClosedLoop] at h1 h2 h3
        simp only [imfsFeedbackClosedLoop, Fin.induction_succ, ψmNext,
          projPrevHistory_primitiveHistoryAt]; cases obs t.succ
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [h1, h2, h3]
        · simp only [↓reduceIte, ψNext, projPrevHistory_primitiveHistoryAt,
            primitiveHistoryAt_snd_snd_last]; congr 1; ext i r; rw [h1, h2, h3]
  refine ⟨fun t r ↦ ?_, fun t i r ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hx0t, hxt, _, _⟩ := hfb t.castSucc
    exact (memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ (memLp_meanField hxt) r)
  · obtain ⟨hx0t, hxt, _, _⟩ := hfb t.castSucc
    exact ((memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ (memLp_meanField hxt) r)).add
      (memLp_mulVec_coord _ (memLp_deviation hxt i) r)
  · obtain ⟨_, _, _, ψ₀, ψ, _, hψ₀m, hψm, _, hψ₀eq, hψeq, _⟩ := hfb t.castSucc
    exact ⟨fun h ↦ dp.leader t (ψ₀ h) (ψ h), fun h i ↦ dp.follower t i (ψ₀ h) (ψ h),
      (measurable_worstCaseLeader sys γ t).comp (hψ₀m.prodMk hψm),
      (measurable_worstCaseFollower sys γ t).comp (hψ₀m.prodMk hψm),
      fun ω ↦ by rw [hψ₀eq ω, hψeq ω], fun ω ↦ by ext i r; rw [hψ₀eq ω, hψeq ω]⟩

private lemma imfs_stage_bounds {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) {γ : ℝ} (hγ : γ ≠ 0)
    (_hSymm : IsSymmetricParams sys) (hConv : AssumpConvexity sys) (hDevConc : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ).PosDef)
    (hAugConc : ∀ t : Fin T, ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        sys.augRiccati γ t.succ).PosDef) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    let traj := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w
    let x₀ : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).1
    let x : Fin (T + 1) → Fin n → Fin ℓx → ℝ := fun k ↦ (traj k).2.1
    let mhat : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).2.2
    let e : Fin ℓx → ℝ := mhat t.castSucc - meanField (x t.castSucc)
    let u₀ : Fin T → Fin ℓu → ℝ :=
      fun s ↦ sys.augGain11 γ s *ᵥ x₀ s.castSucc + sys.augGain12 γ s *ᵥ mhat s.castSucc
    let u : Fin T → Fin n → Fin ℓu → ℝ := fun s i ↦ sys.devGain γ s *ᵥ x s.castSucc i +
      sys.augGain21 γ s *ᵥ x₀ s.castSucc + (sys.augGain22 γ s - sys.devGain γ s) *ᵥ mhat s.castSucc
    let stageCost := (n : ℝ)⁻¹ * (∑ i : Fin n,
          (deviation (x t.castSucc) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc) i) +
            deviation (u t) i ⬝ᵥ (sys.R t *ᵥ deviation (u t) i) -
            γ ^ 2 * (deviation (d t) i ⬝ᵥ deviation (d t) i))) +
        Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)) ⬝ᵥ
          (sys.augQ t *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc))) +
        Sum.elim (u₀ t) (meanField (u t)) ⬝ᵥ (sys.augR t *ᵥ Sum.elim (u₀ t) (meanField (u t))) -
        γ ^ 2 * (Sum.elim (d₀ t) (meanField (d t)) ⬝ᵥ Sum.elim (d₀ t) (meanField (d t)))
    let valAt := fun (k : Fin (T + 1)) (x0k : Fin ℓx → ℝ) (xk : Fin n → Fin ℓx → ℝ) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, deviation xk i ⬝ᵥ (sys.devRiccati γ k *ᵥ deviation xk i) +
        Sum.elim x0k (meanField xk) ⬝ᵥ (sys.augRiccati γ k *ᵥ Sum.elim x0k (meanField xk))
    let detNext0 := fun i : Fin n ↦
      sys.A t *ᵥ deviation (x t.castSucc) i + sys.B t *ᵥ deviation (u t) i + deviation (d t) i
    let detNextAug := sys.augA t *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)) +
        sys.augB t *ᵥ Sum.elim (u₀ t) (meanField (u t)) + Sum.elim (d₀ t) (meanField (d t))
    (stageCost + (n : ℝ)⁻¹ * ∑ i : Fin n, detNext0 i ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ detNext0 i) +
        detNextAug ⬝ᵥ (sys.augRiccati γ t.succ *ᵥ detNextAug) ≤
      valAt t.castSucc (x₀ t.castSucc) (x t.castSucc) + e ⬝ᵥ (imfsStagePenaltyMat sys γ t *ᵥ e)) ∧
    ((∀ i, d t i = (sys.worstCaseDisturbance γ n).follower t i (x₀ t.castSucc) (x t.castSucc)) →
      d₀ t = (sys.worstCaseDisturbance γ n).leader t (x₀ t.castSucc) (x t.castSucc) →
      valAt t.castSucc (x₀ t.castSucc) (x t.castSucc) ≤
        stageCost + (n : ℝ)⁻¹ * ∑ i : Fin n, detNext0 i ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ detNext0 i) +
          detNextAug ⬝ᵥ (sys.augRiccati γ t.succ *ᵥ detNextAug)) := by
  dsimp only; have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  set traj := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w
  set x₀ : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).1
  set x : Fin (T + 1) → Fin n → Fin ℓx → ℝ := fun k ↦ (traj k).2.1
  set mhat : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).2.2
  set e : Fin ℓx → ℝ := mhat t.castSucc - meanField (x t.castSucc)
  set u₀ : Fin T → Fin ℓu → ℝ :=
    fun s ↦ sys.augGain11 γ s *ᵥ x₀ s.castSucc + sys.augGain12 γ s *ᵥ mhat s.castSucc
  set u : Fin T → Fin n → Fin ℓu → ℝ := fun s i ↦ sys.devGain γ s *ᵥ x s.castSucc i +
    sys.augGain21 γ s *ᵥ x₀ s.castSucc + (sys.augGain22 γ s - sys.devGain γ s) *ᵥ mhat s.castSucc
  have hdev_u : ∀ i : Fin n, deviation (u t) i = sys.devGain γ t *ᵥ deviation (x t.castSucc) i := by
    intro i; have h1 : u t = (fun j ↦ sys.devGain γ t *ᵥ x t.castSucc j) + (fun _ ↦
        sys.augGain21 γ t *ᵥ x₀ t.castSucc + (sys.augGain22 γ t - sys.devGain γ t) *ᵥ
          mhat t.castSucc) := by ext j k; simp [u, Pi.add_apply, add_assoc]
    rw [deviation_def, h1, meanField_add, ← mulVec_meanField, meanField_const, deviation_def,
      Matrix.mulVec_sub]; ext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
  let Kerr : Matrix (Fin ℓu ⊕ Fin ℓu) (Fin ℓx) ℝ := Matrix.of fun r c ↦ match r with
    | Sum.inl r₁ => sys.augGain12 γ t r₁ c
    | Sum.inr r₂ => (sys.augGain22 γ t - sys.devGain γ t) r₂ c
  have haug_u : Sum.elim (u₀ t) (meanField (u t)) =
      sys.augGain γ t *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)) + Kerr *ᵥ e := by
    have hopt := optimalMFSStrategy_augControl sys γ t (x₀ t.castSucc) (x t.castSucc)
    dsimp only at hopt; rw [← hopt]
    have hubar : meanField (u t) = meanField (fun i ↦ (sys.optimalMFSStrategy γ n).follower t i
        (x t.castSucc i) (meanField (x t.castSucc)) (x₀ t.castSucc)) +
        (sys.augGain22 γ t - sys.devGain γ t) *ᵥ e := by
      have h1 : u t = (fun i ↦ (sys.optimalMFSStrategy γ n).follower t i (x t.castSucc i)
          (meanField (x t.castSucc)) (x₀ t.castSucc)) +
          (fun _ ↦ (sys.augGain22 γ t - sys.devGain γ t) *ᵥ e) := by
        ext i k; simp only [u, LeaderFollowerParams.optimalMFSStrategy_follower, e, Pi.add_apply,
          Matrix.mulVec_sub, Pi.sub_apply]; ring
      rw [h1, meanField_add, meanField_const]
    ext (r | r)
    · simp only [Sum.elim_inl, u₀, LeaderFollowerParams.optimalMFSStrategy_leader, e, Kerr,
        Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    · simp only [Sum.elim_inr, hubar, Kerr, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
  have hMdev := sys.posSemidef_devRiccati hγ hConv hDevConc t.succ
  have hMaug := sys.posSemidef_augRiccati hγ hConv hAugConc t.succ
  obtain ⟨hQ, _, hR, _⟩ := hConv t; obtain ⟨_, haugQ, _, haugR⟩ := hConv t
  have hΔdev : sys.devDelta γ t (sys.devRiccati γ t.succ) =
      gameDeltaMat (sys.B t) (sys.R t) (sys.devRiccati γ t.succ) γ := by
    rw [sys.devDelta_def, gameDeltaMat_def]
  have hΔaug : sys.augDelta γ t (sys.augRiccati γ t.succ) =
      gameDeltaMat (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) γ := by
    rw [sys.augDelta_def, gameDeltaMat_def]
  let devTerm : Fin n → ℝ := fun i ↦
    deviation (x t.castSucc) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc) i) +
      deviation (u t) i ⬝ᵥ (sys.R t *ᵥ deviation (u t) i) -
      γ ^ 2 * (deviation (d t) i ⬝ᵥ deviation (d t) i) +
      (sys.A t *ᵥ deviation (x t.castSucc) i + sys.B t *ᵥ deviation (u t) i +
        deviation (d t) i) ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ
          (sys.A t *ᵥ deviation (x t.castSucc) i + sys.B t *ᵥ deviation (u t) i +
            deviation (d t) i))
  have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n, devTerm i = (n : ℝ)⁻¹ * ∑ i : Fin n,
        (deviation (x t.castSucc) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc) i) +
          deviation (u t) i ⬝ᵥ (sys.R t *ᵥ deviation (u t) i) -
          γ ^ 2 * (deviation (d t) i ⬝ᵥ deviation (d t) i)) + (n : ℝ)⁻¹ * ∑ i : Fin n,
        (sys.A t *ᵥ deviation (x t.castSucc) i + sys.B t *ᵥ deviation (u t) i +
          deviation (d t) i) ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ
            (sys.A t *ᵥ deviation (x t.castSucc) i + sys.B t *ᵥ deviation (u t) i +
              deviation (d t) i)) := by simp only [devTerm, Finset.sum_add_distrib, mul_add]
  refine ⟨?_, ?_⟩
  · have hdev_each : ∀ i : Fin n, devTerm i ≤ deviation (x t.castSucc) i ⬝ᵥ
          (sys.devRiccati γ t.castSucc *ᵥ deviation (x t.castSucc) i) := by
      intro i; dsimp only [devTerm]
      rw [hdev_u i, sys.devGain_def, hΔdev, LeaderFollowerParams.devRiccati_castSucc,
        LeaderFollowerParams.devRiccatiStep_def, hΔdev]
      have hcs := game_stage_completion_of_squares_at_optimal_control (sys.A t) (sys.B t) (sys.Q t)
        hR hMdev hγ (hDevConc t) (deviation (x t.castSucc) i) (deviation (d t) i)
      dsimp only at hcs; rw [hcs]
      exact sub_le_self _ (posSemidef_quad_nonneg (hDevConc t).posSemidef _)
    have haug_step := game_stage_perturbed_upper_bound (sys.augA t) (sys.augB t) (sys.augQ t)
      haugR hMaug hγ (hAugConc t) (Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)))
      (Kerr *ᵥ e) (Sum.elim (d₀ t) (meanField (d t)))
    dsimp only at haug_step
    rw [haug_u, sys.augGain_def, hΔaug, LeaderFollowerParams.augRiccati_castSucc,
      LeaderFollowerParams.augRiccatiStep_def, hΔaug]
    have hKerr_quad : (Kerr *ᵥ e) ⬝ᵥ
        ((lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) +
          (sys.augB t)ᵀ * sys.augRiccati γ t.succ *
            ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
              sys.augRiccati γ t.succ)⁻¹ * sys.augRiccati γ t.succ * sys.augB t) *ᵥ (Kerr *ᵥ e)) =
        e ⬝ᵥ (imfsStagePenaltyMat sys γ t *ᵥ e) := by
      dsimp only [imfsStagePenaltyMat]
      let Ppen := lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) +
        (sys.augB t)ᵀ * sys.augRiccati γ t.succ *
          ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
            sys.augRiccati γ t.succ)⁻¹ * sys.augRiccati γ t.succ * sys.augB t
      change (Kerr *ᵥ e) ⬝ᵥ (Ppen *ᵥ (Kerr *ᵥ e)) = e ⬝ᵥ ((Kerrᵀ * Ppen * Kerr) *ᵥ e)
      calc (Kerr *ᵥ e) ⬝ᵥ (Ppen *ᵥ (Kerr *ᵥ e))
          = (e ᵥ* Kerrᵀ) ⬝ᵥ ((Ppen * Kerr) *ᵥ e) := by
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = e ⬝ᵥ ((Kerrᵀ * Ppen * Kerr) *ᵥ e) := by
            rw [Matrix.mul_assoc]
            exact (Matrix.dotProduct_mulVec e Kerrᵀ ((Ppen * Kerr) *ᵥ e)).symm.trans
              (congrArg (dotProduct e) (Matrix.mulVec_mulVec e Kerrᵀ (Ppen * Kerr)))
    rw [hKerr_quad] at haug_step
    have hsum_dev : (n : ℝ)⁻¹ * ∑ i : Fin n, devTerm i ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        deviation (x t.castSucc) i ⬝ᵥ (sys.devRiccati γ t.castSucc *ᵥ deviation (x t.castSucc) i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdev_each i) hn_nonneg
    linarith [hrew, hsum_dev, haug_step]
  · intro hd_fol hd_lead
    have hd_split : d t = (fun j ↦ sys.devDistGain γ t *ᵥ deviation (x t.castSucc) j) +
        (fun _ ↦ (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x₀ t.castSucc +
          (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField (x t.castSucc)) := by
      ext j k; rw [hd_fol j, worstCaseDisturbance_follower_eq]; simp only [Pi.add_apply]; ring
    have hd_dev : ∀ i : Fin n, deviation (d t) i =
        sys.devDistGain γ t *ᵥ deviation (x t.castSucc) i := fun i ↦ by
      rw [deviation_def, hd_split, meanField_add, ← mulVec_meanField, meanField_deviation,
        Matrix.mulVec_zero, meanField_const]
      ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; ring
    have hd_aug : Sum.elim (d₀ t) (meanField (d t)) =
        sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)) := by
      have hdbar : meanField (d t) = (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x₀ t.castSucc +
          (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField (x t.castSucc) := by
        rw [hd_split, meanField_add, ← mulVec_meanField, meanField_deviation, Matrix.mulVec_zero,
          meanField_const]
        ext k; simp only [Pi.add_apply, Pi.zero_apply]; ring
      rw [hd_lead, hdbar, worstCaseDisturbance_leader_eq,
        ← Matrix.fromBlocks_toBlocks (sys.augDistGain γ t)]
      ext (r | r)
      · simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]; rfl
      · simp only [Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]; rfl
    have hdev_eq : ∀ i : Fin n, devTerm i = deviation (x t.castSucc) i ⬝ᵥ
          (sys.devRiccati γ t.castSucc *ᵥ deviation (x t.castSucc) i) := by
      intro i; dsimp only [devTerm]
      rw [hdev_u i, hd_dev i, sys.devGain_def, hΔdev, LeaderFollowerParams.devRiccati_castSucc,
        LeaderFollowerParams.devRiccatiStep_def, hΔdev]
      have hcs := game_stage_completion_of_squares_at_optimal_control (sys.A t) (sys.B t) (sys.Q t)
        hR hMdev hγ (hDevConc t) (deviation (x t.castSucc) i)
        (sys.devDistGain γ t *ᵥ deviation (x t.castSucc) i)
      dsimp only at hcs
      rw [hcs, devDistGain_eq, hΔdev, sub_self, Matrix.mulVec_zero, dotProduct_zero, sub_zero]
    have haug_pert := game_stage_completion_of_squares_perturbed (sys.augA t) (sys.augB t)
      (sys.augQ t) haugR hMaug hγ (hAugConc t) (Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)))
      (Kerr *ᵥ e) (Sum.elim (d₀ t) (meanField (d t)))
    dsimp only at haug_pert
    rw [hd_aug, ← hΔaug, ← sys.augGain_def, ← haug_u, ← LeaderFollowerParams.augRiccatiStep_def,
      ← LeaderFollowerParams.augRiccati_castSucc] at haug_pert
    have hd_cancel : (sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc))) -
        ((γ ^ 2)⁻¹ • (sys.augRiccati γ t.succ * (sys.augDelta γ t (sys.augRiccati γ t.succ))⁻¹ *
          sys.augA t)) *ᵥ Sum.elim (x₀ t.castSucc) (meanField (x t.castSucc)) = 0 := by
      rw [augDistGain_eq]; exact sub_self _
    rw [hd_cancel, zero_sub] at haug_pert
    have hrem := schur_perturbation_quad_cancel (R := sys.augR t) (sys.augB t) hMaug (hAugConc t)
      (Kerr *ᵥ e)
    dsimp only at hrem; have hSnonneg : 0 ≤ (Kerr *ᵥ e) ⬝ᵥ
        (lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) *ᵥ (Kerr *ᵥ e)) := by
      simpa only [star_trivial] using
        (posDef_lqrControlHessian (sys.augB t) haugR hMaug).posSemidef.dotProduct_mulVec_nonneg
          (Kerr *ᵥ e)
    have hsum_dev : (n : ℝ)⁻¹ * ∑ i : Fin n, devTerm i = (n : ℝ)⁻¹ * ∑ i : Fin n,
          deviation (x t.castSucc) i ⬝ᵥ
            (sys.devRiccati γ t.castSucc *ᵥ deviation (x t.castSucc) i) := by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ hdev_eq i
    rw [hd_aug]; linarith [hrew, haug_pert, hsum_dev, hrem, hSnonneg]

private noncomputable def imfsGaussianOptVal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) : ℝ :=
  sys.optimalValue γ n (fun i ↦ vecCov μ (fun ω ↦ deviation (xInit ω) i))
    (fun i ↦ vecMean μ (fun ω ↦ deviation (xInit ω) i))
    (vecCov μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
    (vecMean μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
    (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
    (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))

private lemma imfs_upper_and_lower_eval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) {γ : ℝ} (hγ : 0 < γ)
    (hSymm : IsSymmetricParams sys) (hConv : AssumpConvexity sys) (hDevConc : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ).PosDef)
    (hAugConc : ∀ t : Fin T, ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        sys.augRiccati γ t.succ).PosDef) (m₁ : Fin ℓx → ℝ) («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ)
    («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (hIID : AssumpFollowerIID μ x₀Init xInit w₀ w m₁ «Σx₁» «Σw»)
    (Cerr : Fin (T + 1) → ℝ)
    (hCerr_bound : ∀ (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
      (t : Fin (T + 1)),
      let traj := fun ω ↦
        imfsClosedLoopTrajectory sys γ m₁ obs (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
      let e : Ω → Fin ℓx → ℝ := fun ω ↦ (traj ω t).2.2 - meanField (traj ω t).2.1
      ∫ ω, e ω ⬝ᵥ e ω ∂μ ≤ Cerr t / (n : ℝ))
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (hadm : IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d) :
    let jStar := imfsGaussianOptVal μ sys γ x₀Init xInit w₀ w
    let jEval :=
      ∫ ω, imfsOpenLoopCost sys γ m₁ obs (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) ∂μ
    (jEval - jStar ≤
      (∑ t : Fin T, entryAbsSum (imfsStagePenaltyMat sys γ t) * Cerr t.castSucc) / (n : ℝ)) ∧
    ((∀ t i ω, d t ω i = (sys.worstCaseDisturbance γ n).follower t i
        (imfsClosedLoopTrajectory sys γ m₁ obs (x₀Init ω) (xInit ω)
          (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t.castSucc).1
        (imfsClosedLoopTrajectory sys γ m₁ obs (x₀Init ω) (xInit ω)
          (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t.castSucc).2.1) →
      (∀ t ω, d₀ t ω = (sys.worstCaseDisturbance γ n).leader t
        (imfsClosedLoopTrajectory sys γ m₁ obs (x₀Init ω) (xInit ω)
          (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t.castSucc).1
        (imfsClosedLoopTrajectory sys γ m₁ obs (x₀Init ω) (xInit ω)
          (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t.castSucc).2.1) → jStar ≤ jEval) := by
  dsimp only [imfsGaussianOptVal]
  let traj := fun ω ↦
    imfsClosedLoopTrajectory sys γ m₁ obs (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
  let x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦ (traj ω k).1
  let x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ := fun k ω ↦ (traj ω k).2.1
  let mhat : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦ (traj ω k).2.2
  let u₀ : Fin T → Ω → Fin ℓu → ℝ :=
    fun t ω ↦ sys.augGain11 γ t *ᵥ x₀ t.castSucc ω + sys.augGain12 γ t *ᵥ mhat t.castSucc ω
  let u : Fin T → Ω → Fin n → Fin ℓu → ℝ := fun t ω i ↦
    sys.devGain γ t *ᵥ x t.castSucc ω i + sys.augGain21 γ t *ᵥ x₀ t.castSucc ω +
      (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t.castSucc ω
  let e : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦ mhat k ω - meanField (x k ω)
  have htraj_prop : ∀ k : Fin (T + 1), (∀ r, MemLp (fun ω ↦ x₀ k ω r) 2 μ) ∧
      (∀ i r, MemLp (fun ω ↦ x k ω i r) 2 μ) ∧ (∀ r, MemLp (fun ω ↦ mhat k ω r) 2 μ) ∧
      ∃ (ψ₀ : PrimitiveHistory ℓx n k.1 → Fin ℓx → ℝ)
        (ψ : PrimitiveHistory ℓx n k.1 → Fin n → Fin ℓx → ℝ)
        (ψm : PrimitiveHistory ℓx n k.1 → Fin ℓx → ℝ),
        Measurable ψ₀ ∧ Measurable ψ ∧ Measurable ψm ∧
        (∀ ω, x₀ k ω = ψ₀ (primitiveHistoryAt x₀Init xInit w₀ w k ω)) ∧
        (∀ ω, x k ω = ψ (primitiveHistoryAt x₀Init xInit w₀ w k ω)) ∧
        (∀ ω, mhat k ω = ψm (primitiveHistoryAt x₀Init xInit w₀ w k ω)) := by
    intro k; induction k using Fin.induction with
    | zero =>
      refine ⟨(fun r ↦ by simpa [x₀, traj] using hIID.x₀Init_memLp r),
        (fun i r ↦ by simpa [x, traj] using hIID.xInit_memLp i r), ?_, fun h ↦ h.1, fun h ↦ h.2.1,
        fun h ↦ if obs 0 then meanField h.2.1 else m₁,
        measurable_fst, measurable_fst.comp measurable_snd, ?_,
        (fun _ ↦ by simp only [x₀, traj, imfsClosedLoopTrajectory_zero]; rfl),
        (fun _ ↦ by simp only [x, traj, imfsClosedLoopTrajectory_zero]; rfl),
        (fun _ ↦ by simp only [mhat, traj, imfsClosedLoopTrajectory_zero]; rfl)⟩
      · intro r; simp only [mhat, traj, imfsClosedLoopTrajectory_zero]
        cases obs 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact memLp_const (m₁ r)
        · simp only [↓reduceIte]; exact memLp_meanField hIID.xInit_memLp r
      · cases obs 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact measurable_const
        · simp only [↓reduceIte]; refine measurable_pi_iff.mpr fun r ↦ ?_
          simp only [meanField_apply]; fun_prop
    | succ t ih =>
      obtain ⟨hx0t, hxt, hmt, ψ₀, ψ, ψm, hψ₀m, hψm, hψmm, hψ₀eq, hψeq, hψmeq⟩ := ih
      obtain ⟨φ₀, φ, hφ₀m, hφm, hφ₀eq, hφeq⟩ := hadm.adapted t
      have hu0t : ∀ r, MemLp (fun ω ↦ u₀ t ω r) 2 μ :=
        fun r ↦ (memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ hmt r)
      have hut : ∀ i r, MemLp (fun ω ↦ u t ω i r) 2 μ := fun i r ↦
        ((memLp_mulVec_coord _ (hxt i) r).add (memLp_mulVec_coord _ hx0t r)).add
          (memLp_mulVec_coord _ hmt r)
      have hx0Next : ∀ r, MemLp (fun ω ↦ x₀ t.succ ω r) 2 μ := fun r ↦ by
        simp only [x₀, traj, imfsClosedLoopTrajectory_succ]
        exact ((((memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ hu0t r)).add
          (memLp_mulVec_coord _ (memLp_meanField hxt) r)).add (hadm.d₀_memLp t r)).add
          (hIID.w₀_memLp t r)
      have hxNext : ∀ i r, MemLp (fun ω ↦ x t.succ ω i r) 2 μ := fun i r ↦ by
        simp only [x, traj, imfsClosedLoopTrajectory_succ]
        exact (((((memLp_mulVec_coord _ (hxt i) r).add (memLp_mulVec_coord _ (hut i) r)).add
          (memLp_mulVec_coord _ (memLp_meanField hxt) r)).add (memLp_mulVec_coord _ hx0t r)).add
          (hadm.d_memLp t i r)).add (hIID.w_memLp t i r)
      have hmNext : ∀ r, MemLp (fun ω ↦ mhat t.succ ω r) 2 μ := fun r ↦ by
        simp only [mhat, traj, imfsClosedLoopTrajectory_succ]; cases obs t.succ
        · exact ((memLp_mulVec_coord _ hmt r).add (memLp_mulVec_coord _ hx0t r)).add
            (memLp_meanField (hadm.d_memLp t) r)
        · exact memLp_meanField (fun i r' ↦ by
            simpa only [x, traj, imfsClosedLoopTrajectory_succ] using hxNext i r') r
      refine ⟨hx0Next, hxNext, hmNext, ?_⟩
      have hψ₀p := hψ₀m.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      have hψp := hψm.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      have hψmp := hψmm.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      have hφ₀p := hφ₀m.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      have hφp := hφm.comp (measurable_projPrevHistory (ℓx := ℓx) (n := n) (m := t.1))
      let ψ₀Next : PrimitiveHistory ℓx n (t.1 + 1) → Fin ℓx → ℝ := fun h ↦
        let x0p := ψ₀ (projPrevHistory h); let xp := ψ (projPrevHistory h); sys.A₀ t *ᵥ x0p +
          sys.B₀ t *ᵥ (sys.augGain11 γ t *ᵥ x0p + sys.augGain12 γ t *ᵥ ψm (projPrevHistory h)) +
          sys.S₀ t *ᵥ meanField xp + φ₀ (projPrevHistory h) + (h.2.2 (Fin.last t.1)).1
      let ψNext : PrimitiveHistory ℓx n (t.1 + 1) → Fin n → Fin ℓx → ℝ := fun h i ↦
        let x0p := ψ₀ (projPrevHistory h); let xp := ψ (projPrevHistory h)
        let up := sys.devGain γ t *ᵥ xp i + sys.augGain21 γ t *ᵥ x0p +
          (sys.augGain22 γ t - sys.devGain γ t) *ᵥ ψm (projPrevHistory h)
        sys.A t *ᵥ xp i + sys.B t *ᵥ up + sys.S t *ᵥ meanField xp +
          sys.E t *ᵥ x0p + φ (projPrevHistory h) i + (h.2.2 (Fin.last t.1)).2 i
      let ψmNext : PrimitiveHistory ℓx n (t.1 + 1) → Fin ℓx → ℝ := fun h ↦
        if obs t.succ then meanField (ψNext h)
        else (sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ ψm (projPrevHistory h) +
          (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ ψ₀ (projPrevHistory h) +
          meanField (φ (projPrevHistory h))
      have hψ₀Next_meas : Measurable ψ₀Next := by
        refine measurable_pi_iff.mpr fun r ↦ ?_; simp only [ψ₀Next, projPrevHistory,
          Pi.add_apply, Matrix.mulVec, dotProduct, meanField_apply]; fun_prop
      have hψNext_meas : Measurable ψNext := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦ ?_; simp only [ψNext,
          projPrevHistory, Pi.add_apply, Matrix.mulVec, dotProduct, meanField_apply]; fun_prop
      have hψmNext_meas : Measurable ψmNext := by
        simp only [ψmNext]; cases obs t.succ
        · simp only [Bool.false_eq_true, ↓reduceIte]; refine measurable_pi_iff.mpr fun r ↦ ?_
          simp only [projPrevHistory, Pi.add_apply, Matrix.mulVec, dotProduct,
            meanField_apply]; fun_prop
        · simp only [↓reduceIte]; refine measurable_pi_iff.mpr fun r ↦ ?_
          simp only [meanField_apply]; fun_prop
      refine ⟨ψ₀Next, ψNext, ψmNext, hψ₀Next_meas, hψNext_meas, hψmNext_meas, ?_, ?_, ?_⟩
      · intro ω; simp only [x₀, traj, imfsClosedLoopTrajectory_succ, ψ₀Next,
          projPrevHistory_primitiveHistoryAt, primitiveHistoryAt_snd_snd_last]
        dsimp only [x₀, x, mhat, traj] at hψ₀eq hψeq hψmeq
        rw [hψ₀eq ω, hψeq ω, hψmeq ω, hφ₀eq ω]
      · intro ω; simp only [x, traj, imfsClosedLoopTrajectory_succ, ψNext,
          projPrevHistory_primitiveHistoryAt, primitiveHistoryAt_snd_snd_last]
        dsimp only [x₀, x, mhat, traj] at hψ₀eq hψeq hψmeq
        ext i r; rw [hψ₀eq ω, hψeq ω, hψmeq ω, hφeq ω]
      · intro ω; simp only [mhat, traj, imfsClosedLoopTrajectory_succ, ψmNext,
          projPrevHistory_primitiveHistoryAt]; dsimp only [x₀, x, mhat, traj] at hψ₀eq hψeq hψmeq
        cases obs t.succ
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hψ₀eq ω, hψmeq ω, hφeq ω]
        · simp only [↓reduceIte, ψNext, projPrevHistory_primitiveHistoryAt,
            primitiveHistoryAt_snd_snd_last]
          congr 1; ext i r; rw [hψ₀eq ω, hψeq ω, hψmeq ω, hφeq ω]
  let valAt : Fin (T + 1) → Ω → ℝ := fun k ω ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, deviation (x k ω) i ⬝ᵥ (sys.devRiccati γ k *ᵥ deviation (x k ω) i) +
    Sum.elim (x₀ k ω) (meanField (x k ω)) ⬝ᵥ
      (sys.augRiccati γ k *ᵥ Sum.elim (x₀ k ω) (meanField (x k ω)))
  have hval_int : ∀ k, Integrable (valAt k) μ := fun k ↦ by
    obtain ⟨hx0k, hxk, _, _⟩ := htraj_prop k
    exact ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_dotProduct_mulVec _
        (memLp_deviation hxk i) (memLp_deviation hxk i)).const_mul _).add
      (integrable_dotProduct_mulVec _
        (memLp_sumElim hx0k (memLp_meanField hxk)) (memLp_sumElim hx0k (memLp_meanField hxk)))
  let stageCost : Fin T → Ω → ℝ := fun t ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n,
        (deviation (x t.castSucc ω) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc ω) i) +
          deviation (u t ω) i ⬝ᵥ (sys.R t *ᵥ deviation (u t ω) i) -
          γ ^ 2 * (deviation (d t ω) i ⬝ᵥ deviation (d t ω) i))) +
      Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ⬝ᵥ
        (sys.augQ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) +
      Sum.elim (u₀ t ω) (meanField (u t ω)) ⬝ᵥ
        (sys.augR t *ᵥ Sum.elim (u₀ t ω) (meanField (u t ω))) -
      γ ^ 2 * (Sum.elim (d₀ t ω) (meanField (d t ω)) ⬝ᵥ Sum.elim (d₀ t ω) (meanField (d t ω)))
  let detNext0 : Fin T → Ω → Fin n → Fin ℓx → ℝ := fun t ω i ↦
    sys.A t *ᵥ deviation (x t.castSucc ω) i + sys.B t *ᵥ deviation (u t ω) i + deviation (d t ω) i
  let detNextAug : Fin T → Ω → Fin ℓx ⊕ Fin ℓx → ℝ := fun t ω ↦
    sys.augA t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) +
      sys.augB t *ᵥ Sum.elim (u₀ t ω) (meanField (u t ω)) + Sum.elim (d₀ t ω) (meanField (d t ω))
  let detNextQuad : Fin T → Ω → ℝ := fun t ω ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, detNext0 t ω i ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ detNext0 t ω i) +
      detNextAug t ω ⬝ᵥ (sys.augRiccati γ t.succ *ᵥ detNextAug t ω)
  have hstage_u_Lp : ∀ t, (∀ r, MemLp (fun ω ↦ u₀ t ω r) 2 μ) ∧
      (∀ i r, MemLp (fun ω ↦ u t ω i r) 2 μ) ∧ (∀ i r, MemLp (fun ω ↦ detNext0 t ω i r) 2 μ) ∧
      (∀ idx, MemLp (fun ω ↦ detNextAug t ω idx) 2 μ) := fun t ↦ by
    obtain ⟨hx0t, hxt, hmt, _⟩ := htraj_prop t.castSucc
    have hu0t : ∀ r, MemLp (fun ω ↦ u₀ t ω r) 2 μ :=
      fun r ↦ (memLp_mulVec_coord _ hx0t r).add (memLp_mulVec_coord _ hmt r)
    have hut : ∀ i r, MemLp (fun ω ↦ u t ω i r) 2 μ := fun i r ↦
      ((memLp_mulVec_coord _ (hxt i) r).add (memLp_mulVec_coord _ hx0t r)).add
        (memLp_mulVec_coord _ hmt r)
    exact ⟨hu0t, hut, fun i r ↦ ((memLp_mulVec_coord _ (memLp_deviation hxt i) r).add
        (memLp_mulVec_coord _ (memLp_deviation hut i) r)).add
        (memLp_deviation (hadm.d_memLp t) i r),
      fun idx ↦ ((memLp_mulVec_coord _ (memLp_sumElim hx0t (memLp_meanField hxt)) idx).add
        (memLp_mulVec_coord _ (memLp_sumElim hu0t (memLp_meanField hut)) idx)).add
        (memLp_sumElim (hadm.d₀_memLp t) (memLp_meanField (hadm.d_memLp t)) idx)⟩
  have hstage_int : ∀ t, Integrable (stageCost t) μ := fun t ↦ by
    obtain ⟨hx0t, hxt, _, _⟩ := htraj_prop t.castSucc; obtain ⟨hu0t, hut, _, _⟩ := hstage_u_Lp t
    exact ((((integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_dotProduct_mulVec _ (memLp_deviation hxt i) (memLp_deviation hxt i)).add
        (integrable_dotProduct_mulVec _ (memLp_deviation hut i) (memLp_deviation hut i))).sub
        ((integrable_dotProduct_self (memLp_deviation (hadm.d_memLp t) i)).const_mul _)).const_mul
          _).add (integrable_dotProduct_mulVec _ (memLp_sumElim hx0t (memLp_meanField hxt))
        (memLp_sumElim hx0t (memLp_meanField hxt)))).add
      (integrable_dotProduct_mulVec _ (memLp_sumElim hu0t (memLp_meanField hut))
        (memLp_sumElim hu0t (memLp_meanField hut)))).sub ((integrable_dotProduct_self
        (memLp_sumElim (hadm.d₀_memLp t) (memLp_meanField (hadm.d_memLp t)))).const_mul _)
  have hdetNext_int : ∀ t, Integrable (detNextQuad t) μ := fun t ↦ by
    obtain ⟨_, _, h0Lp, hAugLp⟩ := hstage_u_Lp t
    exact ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_dotProduct_mulVec _ (h0Lp i)
      (h0Lp i)).const_mul _).add (integrable_dotProduct_mulVec _ hAugLp hAugLp)
  have hint_val : ∀ (x0v : Ω → Fin ℓx → ℝ) (xv : Ω → Fin n → Fin ℓx → ℝ)
      (Mdev : Matrix (Fin ℓx) (Fin ℓx) ℝ) (Maug : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ),
      (∀ r, MemLp (fun ω ↦ x0v ω r) 2 μ) → (∀ i r, MemLp (fun ω ↦ xv ω i r) 2 μ) →
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, deviation (xv ω) i ⬝ᵥ (Mdev *ᵥ deviation (xv ω) i) +
        Sum.elim (x0v ω) (meanField (xv ω)) ⬝ᵥ
          (Maug *ᵥ Sum.elim (x0v ω) (meanField (xv ω)))) ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ ω, deviation (xv ω) i ⬝ᵥ (Mdev *ᵥ deviation (xv ω) i) ∂μ) +
      ∫ ω, Sum.elim (x0v ω) (meanField (xv ω)) ⬝ᵥ
        (Maug *ᵥ Sum.elim (x0v ω) (meanField (xv ω))) ∂μ := by
    intro x0v xv Mdev Maug hx0v hxv
    have h1 : ∀ i, Integrable (fun ω ↦ deviation (xv ω) i ⬝ᵥ (Mdev *ᵥ deviation (xv ω) i)) μ :=
      fun i ↦ integrable_dotProduct_mulVec _ (memLp_deviation hxv i) (memLp_deviation hxv i)
    have h2 := integrable_dotProduct_mulVec Maug
      (memLp_sumElim hx0v (memLp_meanField hxv)) (memLp_sumElim hx0v (memLp_meanField hxv))
    rw [integral_add ((integrable_finsetSum Finset.univ fun i _ ↦ h1 i).const_mul _) h2,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h1 i]
  have hval_succ_exp : ∀ t : Fin T, ∫ ω, valAt t.succ ω ∂μ = (∫ ω, detNextQuad t ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (sys.devRiccati γ t.succ * vecCov μ (fun ω ↦ deviation (w t ω) i)).trace +
        (sys.augRiccati γ t.succ *
          vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))).trace := by
    intro t
    obtain ⟨_, _, _, ψ₀, ψ, ψm, hψ₀m, hψm, hψmm, hψ₀eq, hψeq, hψmeq⟩ := htraj_prop t.castSucc
    obtain ⟨φ₀, φ, hφ₀m, hφm, hφ₀eq, hφeq⟩ := hadm.adapted t
    obtain ⟨_, _, h0Lp, hAugLp⟩ := hstage_u_Lp t
    have hdev_split : ∀ ω i, deviation (x t.succ ω) i = detNext0 t ω i + deviation (w t ω) i :=
      fun ω i ↦ by
        have hce := imfsClosedLoopTrajectory_coupled_and_estimate sys γ m₁ obs
          (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω); dsimp only at hce
        have hdev := deviation_coupledTrajectory_succ sys
          (x₀Init ω) (xInit ω) (u₀ · ω) (u · ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t i
        dsimp only at hdev; have hxs := congrArg (fun p ↦ deviation p.2 i) (hce.1 t.succ)
        have hxc := congrArg Prod.snd (hce.1 t.castSucc)
        change deviation (x t.succ ω) i = _ at hxs; change x t.castSucc ω = _ at hxc
        dsimp only [detNext0]; rw [hxs, hxc]; exact hdev
    have haug_split : ∀ ω, Sum.elim (x₀ t.succ ω) (meanField (x t.succ ω)) =
        detNextAug t ω + Sum.elim (w₀ t ω) (meanField (w t ω)) := fun ω ↦ by
      have hce := imfsClosedLoopTrajectory_coupled_and_estimate sys γ m₁ obs
        (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω); dsimp only at hce
      have haug := augState_coupledTrajectory_succ sys
        (x₀Init ω) (xInit ω) (u₀ · ω) (u · ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t
      dsimp only at haug
      have hx0s := congrArg Prod.fst (hce.1 t.succ); have hxs := congrArg Prod.snd (hce.1 t.succ)
      have hx0c := congrArg Prod.fst (hce.1 t.castSucc)
      have hxc := congrArg Prod.snd (hce.1 t.castSucc)
      change x₀ t.succ ω = _ at hx0s; change x t.succ ω = _ at hxs
      change x₀ t.castSucc ω = _ at hx0c; change x t.castSucc ω = _ at hxc
      dsimp only [detNextAug]; rw [hx0s, hxs, hx0c, hxc]; exact haug
    have hind_dev : ∀ i : Fin n,
        IndepFun (fun ω ↦ detNext0 t ω i) (fun ω ↦ deviation (w t ω) i) μ := by
      intro i; let g₁ : PrimitiveHistory ℓx n t.1 → Fin ℓx → ℝ := fun h ↦
        let up : Fin n → Fin ℓu → ℝ := fun j ↦ sys.devGain γ t *ᵥ ψ h j +
          sys.augGain21 γ t *ᵥ ψ₀ h + (sys.augGain22 γ t - sys.devGain γ t) *ᵥ ψm h
        sys.A t *ᵥ deviation (ψ h) i + sys.B t *ᵥ deviation up i + deviation (φ h) i
      have hg₁ : Measurable g₁ := by
        refine measurable_pi_iff.mpr fun r ↦ ?_; simp only [g₁, Pi.add_apply, Matrix.mulVec,
          dotProduct, deviation_apply, meanField_apply]; fun_prop
      have hg₂ : Measurable (fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦ deviation p.2 i) := by
        refine measurable_pi_iff.mpr fun r ↦ ?_
        simp only [deviation_apply, meanField_apply]; fun_prop
      have hcomp := (hIID.noise_indep_past t).symm.comp hg₁ hg₂
      have heq₁ : (g₁ ∘ primitiveHistoryAt x₀Init xInit w₀ w t.castSucc) =
          fun ω ↦ detNext0 t ω i := by
        ext ω; simp only [Function.comp_apply, g₁, detNext0, u]
        rw [hψ₀eq ω, hψeq ω, hψmeq ω, hφeq ω]
      rwa [heq₁] at hcomp
    have hind_aug :
        IndepFun (detNextAug t) (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))) μ := by
      let g₁ : PrimitiveHistory ℓx n t.1 → Fin ℓx ⊕ Fin ℓx → ℝ := fun h ↦
        let u0p := sys.augGain11 γ t *ᵥ ψ₀ h + sys.augGain12 γ t *ᵥ ψm h
        let up : Fin n → Fin ℓu → ℝ := fun j ↦ sys.devGain γ t *ᵥ ψ h j +
          sys.augGain21 γ t *ᵥ ψ₀ h + (sys.augGain22 γ t - sys.devGain γ t) *ᵥ ψm h
        sys.augA t *ᵥ Sum.elim (ψ₀ h) (meanField (ψ h)) +
          sys.augB t *ᵥ Sum.elim u0p (meanField up) + Sum.elim (φ₀ h) (meanField (φ h))
      have hg₁ : Measurable g₁ := by
        refine measurable_pi_iff.mpr fun idx ↦ ?_; cases idx <;>
          (simp only [g₁, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr, meanField_apply]; fun_prop)
      have hg₂ : Measurable (fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
          Sum.elim p.1 (meanField p.2)) := by
        refine measurable_pi_iff.mpr fun idx ↦ ?_
        cases idx <;> (simp only [Sum.elim_inl, Sum.elim_inr, meanField_apply]; fun_prop)
      have hcomp := (hIID.noise_indep_past t).symm.comp hg₁ hg₂
      have heq₁ : (g₁ ∘ primitiveHistoryAt x₀Init xInit w₀ w t.castSucc) = detNextAug t := by
        ext ω; simp only [Function.comp_apply, g₁, detNextAug, u₀, u]
        rw [hψ₀eq ω, hψeq ω, hψmeq ω, hφ₀eq ω, hφeq ω]
      rwa [heq₁] at hcomp
    have hdev_exp : ∀ i : Fin n, ∫ ω, deviation (x t.succ ω) i ⬝ᵥ
          (sys.devRiccati γ t.succ *ᵥ deviation (x t.succ ω) i) ∂μ =
        (∫ ω, detNext0 t ω i ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ detNext0 t ω i) ∂μ) +
          (sys.devRiccati γ t.succ * vecCov μ (fun ω ↦ deviation (w t ω) i)).trace := fun i ↦ by
      simp_rw [hdev_split]; exact integral_add_quadForm_of_indepFun_zeroMean (h0Lp i)
        (memLp_deviation (hIID.w_memLp t) i) (hind_dev i)
        (vecMean_deviation_eq_zero (hIID.w_memLp t) (hIID.w_mean t) i) (sys.devRiccati γ t.succ)
    have haug_exp : ∫ ω, Sum.elim (x₀ t.succ ω) (meanField (x t.succ ω)) ⬝ᵥ
          (sys.augRiccati γ t.succ *ᵥ Sum.elim (x₀ t.succ ω) (meanField (x t.succ ω))) ∂μ =
        (∫ ω, detNextAug t ω ⬝ᵥ (sys.augRiccati γ t.succ *ᵥ detNextAug t ω) ∂μ) +
          (sys.augRiccati γ t.succ *
            vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))).trace := by
      simp_rw [haug_split]
      have hm0 : vecMean μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))) = 0 := by
        have hmbar := vecMean_ensembleMean (NeZero.ne n)
          (fun i k ↦ (hIID.w_memLp t i k).integrable one_le_two) (hIID.w_mean t)
        ext (k | k)
        · simpa [vecMean_apply] using congrFun (hIID.w₀_mean t) k
        · simpa [vecMean_apply] using congrFun hmbar k
      exact integral_add_quadForm_of_indepFun_zeroMean hAugLp
        (memLp_sumElim (hIID.w₀_memLp t) (memLp_meanField (hIID.w_memLp t)))
        hind_aug hm0 (sys.augRiccati γ t.succ)
    obtain ⟨hx0s, hxs, _, _⟩ := htraj_prop t.succ; simp only [valAt, detNextQuad]
    rw [hint_val (x₀ t.succ) (x t.succ) (sys.devRiccati γ t.succ) (sys.augRiccati γ t.succ)
        hx0s hxs, integral_add ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_dotProduct_mulVec _ (h0Lp i) (h0Lp i)).const_mul _)
        (integrable_dotProduct_mulVec _ hAugLp hAugLp),
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_mulVec _ (h0Lp i) (h0Lp i)]
    simp_rw [hdev_exp]; rw [haug_exp, Finset.sum_add_distrib, mul_add]; ring
  have hV_last : ∫ ω, valAt (Fin.last T) ω ∂μ = 0 := by
    have hpt : valAt (Fin.last T) = 0 := by
      ext ω
      simp only [valAt, LeaderFollowerParams.devRiccati_last, LeaderFollowerParams.augRiccati_last,
        Matrix.zero_mulVec, dotProduct_zero, Finset.sum_const_zero, mul_zero, add_zero,
        Pi.zero_apply]
    simp [hpt]
  have hV_zero : ∫ ω, valAt 0 ω ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((sys.devRiccati γ 0 * vecCov μ (fun ω ↦ deviation (xInit ω) i)).trace +
          vecMean μ (fun ω ↦ deviation (xInit ω) i) ⬝ᵥ
            (sys.devRiccati γ 0 *ᵥ vecMean μ (fun ω ↦ deviation (xInit ω) i))) +
      (sys.augRiccati γ 0 * vecCov μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω)))).trace +
      vecMean μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))) ⬝ᵥ (sys.augRiccati γ 0 *ᵥ
          vecMean μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω)))) := by
    have hx0_0 : x₀ 0 = x₀Init := by ext ω; simp [x₀, traj, imfsClosedLoopTrajectory_zero]
    have hx_0 : x 0 = xInit := by ext ω; simp [x, traj, imfsClosedLoopTrajectory_zero]
    simp only [valAt, hx0_0, hx_0]
    rw [hint_val x₀Init xInit (sys.devRiccati γ 0) (sys.augRiccati γ 0)
        hIID.x₀Init_memLp hIID.xInit_memLp,
      integral_dotProduct_mulVec_eq_trace_add (sys.augRiccati γ 0)
        (memLp_sumElim hIID.x₀Init_memLp (memLp_meanField hIID.xInit_memLp))]
    simp_rw [integral_dotProduct_mulVec_eq_trace_add (sys.devRiccati γ 0)
      (memLp_deviation hIID.xInit_memLp _)]; ring
  have hcost_eq : (fun ω ↦ imfsOpenLoopCost sys γ m₁ obs
      (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)) =
      fun ω ↦ ∑ t : Fin T, stageCost t ω := funext fun ω ↦
    pathwiseCost_eq_decoupled sys hSymm γ (x₀ · ω) (x · ω) (u₀ · ω) (u · ω) (d₀ · ω) (d · ω)
  have htele : (∫ ω, ∑ t : Fin T, stageCost t ω ∂μ) -
        imfsGaussianOptVal μ sys γ x₀Init xInit w₀ w = ∑ t : Fin T,
      ((∫ ω, stageCost t ω ∂μ) + (∫ ω, detNextQuad t ω ∂μ) - ∫ ω, valAt t.castSucc ω ∂μ) := by
    dsimp only [imfsGaussianOptVal]; rw [integral_finsetSum Finset.univ fun t _ ↦ hstage_int t,
      optimalValue_eq, Finset.mul_sum]; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    have hsum_noise : (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : Fin T,
        (sys.devRiccati γ t.succ * vecCov μ (fun ω ↦ deviation (w t ω) i)).trace =
        ∑ t : Fin T, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (sys.devRiccati γ t.succ * vecCov μ (fun ω ↦ deviation (w t ω) i)).trace := by
      rw [Finset.sum_comm, Finset.mul_sum]
    have hsub := fin_sum_sub_eq_last_sub_zero (fun k ↦ ∫ ω, valAt k ω ∂μ)
    rw [hV_last, hV_zero, zero_sub] at hsub; simp_rw [hval_succ_exp] at hsub
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, Finset.mul_sum] at hsub ⊢
    have hcomm2 : (∑ i : Fin n, ∑ t : Fin T,
          (n : ℝ)⁻¹ * (sys.devRiccati γ t.succ * vecCov μ fun ω ↦ deviation (w t ω) i).trace) =
        ∑ t : Fin T, ∑ i : Fin n,
          (n : ℝ)⁻¹ * (sys.devRiccati γ t.succ * vecCov μ fun ω ↦ deviation (w t ω) i).trace :=
      Finset.sum_comm
    linarith [hsum_noise, hsub, hcomm2]
  change (∫ ω, imfsOpenLoopCost sys γ m₁ obs
    (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) ∂μ) -
    imfsGaussianOptVal μ sys γ x₀Init xInit w₀ w ≤
    (∑ t : Fin T, entryAbsSum (imfsStagePenaltyMat sys γ t) * Cerr t.castSucc) / (n : ℝ) ∧ _
  rw [hcost_eq]
  refine ⟨?_, fun hd_fol hd_lead ↦ ?_⟩
  · rw [htele, Finset.sum_div]; refine Finset.sum_le_sum fun t _ ↦ ?_
    let Mpen := imfsStagePenaltyMat sys γ t; obtain ⟨_, hxt, hmt, _⟩ := htraj_prop t.castSucc
    have heLp : ∀ r, MemLp (fun ω ↦ e t.castSucc ω r) 2 μ :=
      fun r ↦ (hmt r).sub (memLp_meanField hxt r)
    have hint_bound : (∫ ω, stageCost t ω ∂μ) + (∫ ω, detNextQuad t ω ∂μ) ≤
        (∫ ω, valAt t.castSucc ω ∂μ) +
          entryAbsSum Mpen * ∫ ω, e t.castSucc ω ⬝ᵥ e t.castSucc ω ∂μ := by
      rw [← integral_add (hstage_int t) (hdetNext_int t), ← integral_const_mul,
        ← integral_add (hval_int t.castSucc) ((integrable_dotProduct_self heLp).const_mul _)]
      refine integral_mono ((hstage_int t).add (hdetNext_int t))
        ((hval_int t.castSucc).add ((integrable_dotProduct_self heLp).const_mul _)) fun ω ↦ ?_
      have hst := (imfs_stage_bounds sys hγ.ne' hSymm hConv hDevConc hAugConc
        m₁ obs (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t).1; dsimp only at hst
      linarith [hst, dotProduct_mulVec_le_entryAbsSum Mpen (e t.castSucc ω)]
    have herr_t := hCerr_bound d₀ d t.castSucc
    change ∫ ω, e t.castSucc ω ⬝ᵥ e t.castSucc ω ∂μ ≤ Cerr t.castSucc / (n : ℝ) at herr_t
    have hmul_err : entryAbsSum Mpen * ∫ ω, e t.castSucc ω ⬝ᵥ e t.castSucc ω ∂μ ≤
        entryAbsSum Mpen * Cerr t.castSucc / (n : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left herr_t (entryAbsSum_nonneg Mpen)
    dsimp only [Mpen] at hmul_err
    linarith [hint_bound, hmul_err]
  · have hge0 : 0 ≤ (∫ ω, ∑ t : Fin T, stageCost t ω ∂μ) -
          imfsGaussianOptVal μ sys γ x₀Init xInit w₀ w := by
      rw [htele]; refine Finset.sum_nonneg fun t _ ↦ ?_
      have hint_low : ∫ ω, valAt t.castSucc ω ∂μ ≤
          (∫ ω, stageCost t ω ∂μ) + (∫ ω, detNextQuad t ω ∂μ) := by
        rw [← integral_add (hstage_int t) (hdetNext_int t)]
        refine integral_mono (hval_int t.castSucc) ((hstage_int t).add (hdetNext_int t))
          fun ω ↦ ?_
        have hst := (imfs_stage_bounds sys hγ.ne' hSymm hConv hDevConc hAugConc
          m₁ obs (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t).2
          (fun i ↦ hd_fol t i ω) (hd_lead t ω)
        linarith [hst]
      linarith
    dsimp only [imfsGaussianOptVal] at hge0
    linarith

/-- **Theorem 2 (`final_conf.tex:298-300`, Problem 2)**: under Assumption 1 (`AssumpConvexity`),
strict stage concavity $\gamma^2 I - \breve{M}_{t+1} \succ 0$ and
$\gamma^2 I - \bar{M}_{t+1} \succ 0$, and Assumptions 2 & 3 (`AssumpFollowerIID` and
`AssumpPopulationInvariant`), there exists an $n$-independent constant $C \ge 0$ such that for
every population size $n \ge 1$, every IMFS observation schedule, and every admissible
disturbance $(d^0, d)$,
$$J^\gamma_n(\mathbf{g}_{\mathrm{IMFS}}, \mathbf{d}) - J^{\gamma,\ast}_n \le \frac{C}{n},$$
and consequently
$$0 \le \sup_{\mathbf{d}} J^\gamma_n(\mathbf{g}_{\mathrm{IMFS}}, \mathbf{d}) -
J^{\gamma,\ast}_n \le \frac{C}{n} \xrightarrow[n \to \infty]{} 0.$$ -/
theorem theorem2_imfs_approx_saddlePoint {ℓx ℓu T : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (sysFamily : ℕ → LeaderFollowerParams ℓx ℓu T) (m₁Family : ℕ → Fin ℓx → ℝ)
    («Σx₁Family» : ℕ → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    («ΣwFamily» : ℕ → Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (hSymm : ∀ n : ℕ, [NeZero n] → IsSymmetricParams (sysFamily n))
    (hConv : ∀ n : ℕ, [NeZero n] → AssumpConvexity (sysFamily n))
    (hDevConc : ∀ (n : ℕ) [NeZero n] (t : Fin T),
      ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - (sysFamily n).devRiccati γ t.succ).PosDef)
    (hAugConc : ∀ (n : ℕ) [NeZero n] (t : Fin T),
      ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        (sysFamily n).augRiccati γ t.succ).PosDef)
    (hPopInv : AssumpPopulationInvariant sysFamily m₁Family «Σx₁Family» «ΣwFamily») :
    ∃ C : ℝ, 0 ≤ C ∧ Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) [NeZero n] (obs : Fin (T + 1) → Bool)
        (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
        (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ),
        AssumpFollowerIID μ x₀Init xInit w₀ w (m₁Family n) («Σx₁Family» n) («ΣwFamily» n) →
        let sys := sysFamily n
        let jStar : ℝ := sys.optimalValue γ n (fun i ↦ vecCov μ (fun ω ↦ deviation (xInit ω) i))
            (fun i ↦ vecMean μ (fun ω ↦ deviation (xInit ω) i))
            (vecCov μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
            (vecMean μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
            (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
            (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))
        let jIMFS : (Fin T → Ω → Fin ℓx → ℝ) → (Fin T → Ω → Fin n → Fin ℓx → ℝ) → ℝ :=
          fun d₀ d ↦ ∫ ω,
            let traj := imfsClosedLoopTrajectory sys γ (m₁Family n) obs
              (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
            let x₀ := fun k ↦ (traj k).1
            let x := fun k ↦ (traj k).2.1
            let mhat := fun k ↦ (traj k).2.2
            let u₀ := fun t ↦
              sys.augGain11 γ t *ᵥ x₀ t.castSucc + sys.augGain12 γ t *ᵥ mhat t.castSucc
            let u := fun t i ↦
              sys.devGain γ t *ᵥ x t.castSucc i + sys.augGain21 γ t *ᵥ x₀ t.castSucc +
              (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t.castSucc
            pathwiseCost sys γ x₀ x u₀ u (d₀ · ω) (d · ω) ∂μ
        (∀ (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ),
          IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d → jIMFS d₀ d - jStar ≤ C / (n : ℝ)) ∧
        let supCost : ℝ :=
          sSup { v : ℝ | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧ v = jIMFS d₀ d }
        0 ≤ supCost - jStar ∧ supCost - jStar ≤ C / (n : ℝ) := by
  obtain ⟨sys, m₁, «Σx₁», «Σw», hEq⟩ := assumpPopulationInvariant_iff.mp hPopInv
  obtain ⟨Cerr, hCerr_nonneg, hCerr_bound⟩ := imfs_estimation_error_secondMoment_bound γ
    sysFamily m₁Family «Σx₁Family» «ΣwFamily» hPopInv
  let C : ℝ := ∑ t : Fin T, entryAbsSum (imfsStagePenaltyMat sys γ t) * Cerr t.castSucc
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (entryAbsSum_nonneg _) (hCerr_nonneg t.castSucc)
  refine ⟨C, hC_nonneg, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
  intro Ω _ μ _ n _ obs x₀Init xInit w₀ w hIID; have hSymm_n := hSymm n; have hConv_n := hConv n
  have hDevConc_n := hDevConc n; have hAugConc_n := hAugConc n
  obtain ⟨hsys, hm₁, «hΣx₁», «hΣw»⟩ := hEq n; rw [hsys] at hSymm_n hConv_n hDevConc_n hAugConc_n
  have hCerr_n := hCerr_bound μ n obs x₀Init xInit
  rw [hm₁, «hΣx₁», «hΣw»] at hIID
  dsimp only; rw [hsys, hm₁]
  have h_eval := imfs_upper_and_lower_eval sys hγ hSymm_n hConv_n hDevConc_n hAugConc_n
    m₁ «Σx₁» «Σw» obs x₀Init xInit w₀ w hIID Cerr
    (fun d₀ d t ↦ by
      have h := hCerr_n d₀ d w₀ w (by rw [hm₁, «hΣx₁», «hΣw»]; exact hIID) t
      rw [hsys, hm₁] at h
      exact h)
  dsimp only [imfsOpenLoopCost, imfsGaussianOptVal] at h_eval
  refine ⟨fun d₀ d hadm ↦ (h_eval d₀ d hadm).1, ?_⟩
  let dp := sys.worstCaseDisturbance γ n
  let fb := fun ω ↦ imfsFeedbackClosedLoop sys γ dp m₁ obs (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
  let d₀Star : Fin T → Ω → Fin ℓx → ℝ :=
    fun t ω ↦ dp.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2.1
  let dStar : Fin T → Ω → Fin n → Fin ℓx → ℝ :=
    fun t ω i ↦ dp.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2.1
  have hadmStar := worstCaseDisturbance_admissible sys γ m₁ obs
    hIID.x₀Init_memLp hIID.xInit_memLp hIID.w₀_memLp hIID.w_memLp
  have hfb_eq : ∀ ω, fb ω = imfsClosedLoopTrajectory sys γ m₁ obs
      (x₀Init ω) (xInit ω) (d₀Star · ω) (dStar · ω) (w₀ · ω) (w · ω) :=
    fun ω ↦ imfsFeedbackClosedLoop_eq_openLoop sys γ dp m₁ obs (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
  have hlowStar := (h_eval d₀Star dStar hadmStar).2
    (fun t i ω ↦ by
      change dp.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2.1 = _
      rw [← hfb_eq ω])
    (fun t ω ↦ by change dp.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2.1 = _; rw [← hfb_eq ω])
  let S : Set ℝ := { v : ℝ | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
      v = ∫ ω, imfsOpenLoopCost sys γ m₁ obs
        (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) ∂μ }
  have hmemStar : (∫ ω, imfsOpenLoopCost sys γ m₁ obs
        (x₀Init ω) (xInit ω) (d₀Star · ω) (dStar · ω) (w₀ · ω) (w · ω) ∂μ) ∈ S :=
    ⟨d₀Star, dStar, hadmStar, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨imfsGaussianOptVal μ sys γ x₀Init xInit w₀ w + C / (n : ℝ), ?_⟩
    rintro v ⟨d₀, d, hadm, hv⟩
    have hev1 := (h_eval d₀ d hadm).1; dsimp only [imfsOpenLoopCost, imfsGaussianOptVal] at hv ⊢
    linarith [hv, hev1]
  have hle_sup := le_csSup hS_bdd hmemStar
  have hsup_le : sSup S ≤ imfsGaussianOptVal μ sys γ x₀Init xInit w₀ w + C / (n : ℝ) :=
    csSup_le ⟨_, hmemStar⟩ fun v ⟨d₀, d, hadm, hv⟩ ↦ by
      have hev1 := (h_eval d₀ d hadm).1; dsimp only [imfsOpenLoopCost, imfsGaussianOptVal] at hv ⊢
      linarith [hv, hev1]
  dsimp only [imfsOpenLoopCost, imfsGaussianOptVal] at hmemStar hle_sup hsup_le
  change 0 ≤ sSup S - _ ∧ sSup S - _ ≤ _
  exact ⟨by linarith, by linarith⟩

end Theorem2IMFSApproxSaddlePoint

end Papers.arxiv_2012_02838
