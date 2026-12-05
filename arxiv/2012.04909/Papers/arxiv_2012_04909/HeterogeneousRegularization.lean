module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, Bulent Tavli,
"3-D Dynamic UAV Base Station Location Problem", arXiv:2012.04909 (v1),
https://arxiv.org/abs/2012.04909, DOI: 10.1287/ijoc.2020.1034.
Original paper copyright (c) 2020 Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin,
Bulent Tavli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2012_04909.ContinuumApprox
public import Papers.arxiv_2012_04909.DiscreteFormulation

import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact

/-!
# Heterogeneous Continuum Approximation and Regularization Algorithm (`arXiv:2012.04909v1`)

Formalization of Section 5.2 (`\label{subsec:heterogeneous}`, Eq. `\label{eqn:heterogen}`,
Fig. 3 `\label{fig:forces}`, Algorithm 2 `\label{algo:regularize}`,
`arxiv.tex`, lines 419–476) of Cicek–Shen–Gultekin–Tavli,
*3-D Dynamic UAV Base Station Location Problem* (`arXiv:2012.04909v1`), under standard Lean axioms.

## Main declarations

- **Heterogeneous local CA model (`\label{eqn:heterogen}`), footprint/altitude maximization, and
  altitude-area scaling**:
  `heteroLocalObj`, `heteroOptVal`, `heteroLocalObj_le_opt`, `heteroLocalObj_eq_opt_iff`,
  `suburban_heteroLocalObj_le_opt`, `exists_isMaxOn_heteroOptVal_compact`,
  `exists_isMaxOn_heteroOptVal_finset`, `heteroOptVal_joint_max_at_min_altitude`,
  `suburban_heteroOptVal_joint_max_at_min_altitude`, `caTotalCoverage`,
  `caTotalCoverage_eq_mul_sum`, `scaledArea`, `scaledArea_eq_ratio`, `scaledArea_example_up`,
  `scaledArea_example_down`.
- **Trajectory regularization (`\label{algo:regularize}`), Fig. 3 `\theta_{kj}` forces,
  boundary-violation restoring force, and `\mathcal{P}`-probabilistic pair selection**:
  `CAIterate`, `caInit`, `movePairCloser`, `movePairCloser_dist_eq`, `movePairCloser_dist_le`,
  `movePairCloser_mem_of_convex`, `movePairCloser_mem_paperRegionQ`, `pairElevAngle`,
  `sin_pairElevAngle`, `cos_pairElevAngle`, `angleRepulsionForce`, `angleRepulsionForce_eq_smul`,
  `movePairCloser_eq_angleRepulsion`, `boundaryViolationForce`,
  `boundaryViolationForce_eq_zero_of_inside`, `maxRelocConsecPair`, `maxRelocConsecPair_isMax`,
  `probPairSelect`, `pairSelectWeight`, `sum_pairSelectWeight_eq_one`, `regStep`,
  `regStep_bestObj_mono`, `regStep_obj_invariant`, `regStep_mem_of_convex`,
  `regStep_stepSize_nonneg`, `regStep_stepSize_antitone`, `regStep_noImprove_of_lt`,
  `regStep_noImprove_of_le`, `regRun`, `regRun_bestObj_mono`, `regRun_mem_of_convex`,
  `regRun_noImprove_of_le`.
- **Physical suburban instantiation on `discreteObj (pathLoss suburbanChannel)`**:
  `suburban_regStep_improves_discreteObj`.

## Source correspondence

`arxiv.tex` (`arXiv:2012.04909v1`):
- Eq. `\label{eqn:heterogen}`, pointwise footprint/altitude search, and interval aggregation
  `\overline{\Omega}_C` (lines 426–435): `heteroLocalObj`, `heteroOptVal`, `heteroLocalObj_le_opt`,
  `heteroLocalObj_eq_opt_iff`, `suburban_heteroLocalObj_le_opt`,
  `exists_isMaxOn_heteroOptVal_compact`, `exists_isMaxOn_heteroOptVal_finset`,
  `heteroOptVal_joint_max_at_min_altitude`, `caTotalCoverage`, `caTotalCoverage_eq_mul_sum`.
- Fig. 3 (`fig3.jpg`, `\label{fig:forces}`) `\theta_{kj}` horizontal/vertical force decomposition,
  altitude-area scaling, and boundary-violation restoring force (lines 440–449): `pairElevAngle`,
  `angleRepulsionForce`, `movePairCloser_eq_angleRepulsion`, `scaledArea`, `scaledArea_eq_ratio`,
  `boundaryViolationForce`, `boundaryViolationForce_eq_zero_of_inside`.
- Algorithm 2 `\label{algo:regularize}`, `\mathcal{P}`-probabilistic pair selection, and true
  discrete-objective acceptance `\Omega_D(\cdot)` (lines 436–476): `maxRelocConsecPair`,
  `probPairSelect`, `pairSelectWeight`, `sum_pairSelectWeight_eq_one`, `CAIterate`, `caInit`,
  `movePairCloser`, `movePairCloser_mem_of_convex`, `movePairCloser_dist_eq`, `regStep`, `regRun`,
  `regRun_noImprove_of_le`, `suburban_regStep_improves_discreteObj`.

## Formalization notes

None in Section 5.2 (uses the fixed-altitude concavity `concaveOn_caObj_area` and closed-form
optimum `caObj_le_optCaObj` from `ContinuumApprox.lean`).
-/

public section

namespace Papers.arxiv_2012_04909

/-! ### 1. Heterogeneous local CA problem (`\label{eqn:heterogen}`) and area scaling -/

section HeterogeneousCAModel

/-- Local heterogeneous CA covered-weight density `φ_t(y, A)` at spatial location `y ∈ ℝ²` and
interval median `tau`, using local weight `w y tau` and demand `d y tau`. -/
noncomputable def heteroLocalObj (F B η Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h A : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  caObj F B η (w y tau) (d y tau) Lmin h A

/-- Definitional unfolding of `heteroLocalObj`. -/
theorem heteroLocalObj_def (F B η Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h A : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    heteroLocalObj F B η Lmin w d tau h A y = caObj F B η (w y tau) (d y tau) Lmin h A := by rfl

@[simp] theorem heteroLocalObj_zero_area (F B η Lmin : ℝ)
    (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (tau h : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    heteroLocalObj F B η Lmin w d tau h 0 y = 0 := by simp [heteroLocalObj_def]

/-- Pointwise optimality of the local service area `optServiceArea F B η (d y tau) h` for every
spatial point `y` and time median `tau`. -/
theorem heteroLocalObj_le_opt (F B η Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h A : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hw : 0 ≤ w y tau) (hd : 0 ≤ d y tau)
    (hdL : Lmin < d y tau) (hL : 0 < losLoss F B η h) (hA : 0 ≤ A) :
    heteroLocalObj F B η Lmin w d tau h A y ≤
      heteroLocalObj F B η Lmin w d tau h (optServiceArea F B η (d y tau) h) y := by
  rw [heteroLocalObj_def, heteroLocalObj_def,
    caObj_optServiceArea_eq F B η (w y tau) (d y tau) Lmin h hdL.ne' hL hd]
  exact caObj_le_optCaObj F B η (w y tau) (d y tau) Lmin h A hw hd hdL hL hA

/-- Uniqueness of the local optimal service area `optServiceArea F B η (d y tau) h` at `(y, tau)`.
-/
theorem heteroLocalObj_eq_opt_iff (F B η Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h A : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hw : 0 < w y tau) (hd : 0 < d y tau)
    (hdL : Lmin < d y tau) (hL : 0 < losLoss F B η h) (hA : 0 ≤ A) :
    heteroLocalObj F B η Lmin w d tau h A y =
        optCaObj F B η (w y tau) (d y tau) Lmin h ↔
      A = optServiceArea F B η (d y tau) h := by
  rw [heteroLocalObj_def]
  exact caObj_eq_optCaObj_iff F B η (w y tau) (d y tau) Lmin h A hw hd hdL hL hA

/-- Suburban operating-altitude (`h ≥ 50`) specialization of `heteroLocalObj_le_opt` requiring no
external `0 < losLoss` binder. -/
theorem suburban_heteroLocalObj_le_opt (Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h A : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hw : 0 ≤ w y tau) (hd : 0 ≤ d y tau)
    (hdL : Lmin < d y tau) (hh : 50 ≤ h) (hA : 0 ≤ A) :
    heteroLocalObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta Lmin
        w d tau h A y ≤
      heteroLocalObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta Lmin
        w d tau h
        (optServiceArea suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta
          (d y tau) h) y :=
  heteroLocalObj_le_opt _ _ _ Lmin w d tau h A y hw hd hdL
    (by linarith [suburban_losLoss_gt_seventy hh]) hA

/-- Pointwise optimal heterogeneous CA value `\varphi_t^\ast(y, A^\ast(y, h))` at spatial
location `y`, interval median `tau`, and altitude `h`. -/
noncomputable def heteroOptVal (F B η Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  optCaObj F B η (w y tau) (d y tau) Lmin h

lemma heteroOptVal_def (F B η Lmin : ℝ) (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (tau h : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    heteroOptVal F B η Lmin w d tau h y = optCaObj F B η (w y tau) (d y tau) Lmin h := by rfl

/-- On any nonempty compact service region `S` where `w(·, tau)` and `d(·, tau)` are continuous
with `Lmin < d(y, tau)`, a maximizing UAV-BS footprint `y_t^\ast(h) ∈ S` exists for every fixed
altitude `h` with `0 < losLoss F B η h`. -/
theorem exists_isMaxOn_heteroOptVal_compact (F B η Lmin : ℝ)
    (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (tau h : ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hne : S.Nonempty) (hw : ContinuousOn (fun y ↦ w y tau) S)
    (hd : ContinuousOn (fun y ↦ d y tau) S) (hdL : ∀ y ∈ S, Lmin < d y tau)
    (hL : 0 < losLoss F B η h) :
    ∃ yStar ∈ S, IsMaxOn (heteroOptVal F B η Lmin w d tau h) S yStar := by
  refine hS.exists_isMaxOn hne ?_
  have heq : heteroOptVal F B η Lmin w d tau h =
      fun y ↦ Real.pi * w y tau * (d y tau) ^ 3 /
        (3 * (d y tau - Lmin) * losLoss F B η h ^ 2) := by
    funext y; rw [heteroOptVal_def, optCaObj_def]
  rw [heq]
  have hnum : ContinuousOn (fun y ↦ Real.pi * w y tau * (d y tau) ^ 3) S :=
    (continuousOn_const.mul hw).mul (hd.pow 3)
  have hden : ContinuousOn (fun y ↦ 3 * (d y tau - Lmin) * losLoss F B η h ^ 2) S :=
    (continuousOn_const.mul (hd.sub continuousOn_const)).mul continuousOn_const
  exact hnum.div hden fun y hy ↦ by
    have hdL' : 0 < d y tau - Lmin := sub_pos.mpr (hdL y hy); positivity

/-- On any nonempty finite spatial grid `Sbar` (`\overline{s}` representative points in `S`), a
maximizing footprint `y_t^\ast(h) ∈ Sbar` exists for every fixed altitude `h`. -/
theorem exists_isMaxOn_heteroOptVal_finset (F B η Lmin : ℝ)
    (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (tau h : ℝ)
    (Sbar : Finset (EuclideanSpace ℝ (Fin 2))) (hne : Sbar.Nonempty) :
    ∃ yStar ∈ Sbar, ∀ y ∈ Sbar,
      heteroOptVal F B η Lmin w d tau h y ≤ heteroOptVal F B η Lmin w d tau h yStar :=
  Finset.exists_max_image Sbar (heteroOptVal F B η Lmin w d tau h) hne

/-- Joint optimality of the footprint maximizer `y_t^\ast(hMin)` at the minimum feasible altitude
`hMin`: for every `y ∈ S`, altitude `h ≥ hMin`, and service area `A ≥ 0`, `heteroLocalObj` is
bounded above by its value at `(yStar, hMin, optServiceArea ...)` (line 434). -/
theorem heteroOptVal_joint_max_at_min_altitude (F B η Lmin : ℝ)
    (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (tau hMin : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {yStar : EuclideanSpace ℝ (Fin 2)}
    (hη : 0 < η) (hhMin : 0 < hMin) (hLMin : 0 < losLoss F B η hMin)
    (hw : ∀ y ∈ S, 0 ≤ w y tau) (hd : ∀ y ∈ S, 0 ≤ d y tau) (hdL : ∀ y ∈ S, Lmin < d y tau)
    (hyStar : yStar ∈ S) (hmax : IsMaxOn (heteroOptVal F B η Lmin w d tau hMin) S yStar)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ S) {h A : ℝ} (hh : hMin ≤ h) (hA : 0 ≤ A) :
    heteroLocalObj F B η Lmin w d tau h A y ≤
      heteroLocalObj F B η Lmin w d tau hMin (optServiceArea F B η (d yStar tau) hMin) yStar := by
  have hLh : 0 < losLoss F B η h :=
    hLMin.trans_le ((strictMonoOn_losLoss hη).monotoneOn hhMin (hhMin.trans_le hh) hh)
  calc
    heteroLocalObj F B η Lmin w d tau h A y
      ≤ heteroOptVal F B η Lmin w d tau h y :=
        caObj_le_optCaObj F B η (w y tau) (d y tau) Lmin h A (hw y hy) (hd y hy) (hdL y hy) hLh hA
    _ ≤ heteroOptVal F B η Lmin w d tau hMin y :=
        optCaObj_antitoneOn_altitude F B η (w y tau) (d y tau) Lmin hMin h hη (hw y hy) (hd y hy)
          (hdL y hy) hhMin hh hLMin
    _ ≤ heteroOptVal F B η Lmin w d tau hMin yStar := hmax hy
    _ = heteroLocalObj F B η Lmin w d tau hMin
          (optServiceArea F B η (d yStar tau) hMin) yStar :=
        (caObj_optServiceArea_eq F B η (w yStar tau) (d yStar tau) Lmin hMin
          (hdL yStar hyStar).ne' hLMin (hd yStar hyStar)).symm

/-- Suburban specialization of `heteroOptVal_joint_max_at_min_altitude` at the minimum flight-box
altitude `hMin = 50`. -/
theorem suburban_heteroOptVal_joint_max_at_min_altitude (Lmin : ℝ)
    (w d : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (tau : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {yStar : EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ y ∈ S, 0 ≤ w y tau) (hd : ∀ y ∈ S, 0 ≤ d y tau) (hdL : ∀ y ∈ S, Lmin < d y tau)
    (hyStar : yStar ∈ S)
    (hmax : IsMaxOn (heteroOptVal suburbanChannel.freqConst suburbanChannel.losDiff
      suburbanChannel.eta Lmin w d tau 50) S yStar)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ S) {h A : ℝ} (hh : 50 ≤ h) (hA : 0 ≤ A) :
    heteroLocalObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta Lmin
        w d tau h A y ≤
      heteroLocalObj suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta Lmin
        w d tau 50
        (optServiceArea suburbanChannel.freqConst suburbanChannel.losDiff suburbanChannel.eta
          (d yStar tau) 50) yStar :=
  heteroOptVal_joint_max_at_min_altitude _ _ _ Lmin w d tau 50 (by simp) (by norm_num)
    (by linarith [suburban_losLoss_gt_seventy (le_refl (50 : ℝ))]) hw hd hdL hyStar hmax hy hh hA

/-- Total heterogeneous CA coverage `\overline{\Omega}_C = \sum_{t \in \mathcal{T}} \gamma
\varphi_t^\ast` across `T` equal-duration intervals of length `γ`. -/
noncomputable def caTotalCoverage {T : ℕ} (γ : ℝ) (vals : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, γ * vals t

theorem caTotalCoverage_def {T : ℕ} (γ : ℝ) (vals : Fin T → ℝ) :
    caTotalCoverage γ vals = ∑ t : Fin T, γ * vals t := by rfl

/-- Factoring the interval duration `γ` out of `caTotalCoverage`. -/
theorem caTotalCoverage_eq_mul_sum {T : ℕ} (γ : ℝ) (vals : Fin T → ℝ) :
    caTotalCoverage γ vals = γ * ∑ t : Fin T, vals t := by
  rw [caTotalCoverage_def, Finset.mul_sum]

/-- Altitude-area scaling factor `(1 + (h' - h) / h) * A` when moving from altitude `h` to `h'`.
-/
noncomputable def scaledArea (h h' A : ℝ) : ℝ := (1 + (h' - h) / h) * A

theorem scaledArea_def (h h' A : ℝ) : scaledArea h h' A = (1 + (h' - h) / h) * A := by rfl

/-- For nonzero initial altitude `h ≠ 0`, `scaledArea h h' A` equals `(h' / h) * A`. -/
theorem scaledArea_eq_ratio {h h' A : ℝ} (hh : h ≠ 0) : scaledArea h h' A = (h' / h) * A := by
  rw [scaledArea_def]; field_simp; ring

/-- Lifting the UAV-BS from `200` m to `205` m widens the service area by `1 + 5 / 200`. -/
theorem scaledArea_example_up (A : ℝ) : scaledArea 200 205 A = (1 + 5 / 200) * A := by
  rw [scaledArea_def]; norm_num

/-- Lowering the UAV-BS from `200` m to `195` m shrinks the service area by `1 - 5 / 200`. -/
theorem scaledArea_example_down (A : ℝ) : scaledArea 200 195 A = (1 - 5 / 200) * A := by
  rw [scaledArea_def]; norm_num

end HeterogeneousCAModel

/-! ### 2. Trajectory regularization loop (`\label{algo:regularize}`) and convex invariance -/

section TrajectoryRegularization

/-- Iterate of the CA trajectory regularization loop across `T` time intervals. -/
@[ext]
structure CAIterate (T : ℕ) where
  /-- Current incumbent UAV-BS trajectory `{x_t*}` across `T` intervals. -/
  traj : Fin T → EuclideanSpace ℝ (Fin 3)
  /-- Best objective value observed so far (`Ω*`). -/
  bestObj : ℝ
  /-- Consecutive non-improving iteration counter (`k`). -/
  noImprove : ℕ
  /-- Iterations elapsed since the last step-size decay (`i`). -/
  iterMod : ℕ
  /-- Current relocation step size (`ρ_k`). -/
  stepSize : ℝ

/-- Initial iterate of the CA regularization loop: `k = 0`, `i = 0`, `stepSize = ρ`, and
`bestObj = obj traj₀`. -/
def caInit {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (traj₀ : Fin T → EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) : CAIterate T :=
  ⟨traj₀, obj traj₀, 0, 0, ρ⟩

lemma caInit_def {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (traj₀ : Fin T → EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    caInit obj traj₀ ρ = ⟨traj₀, obj traj₀, 0, 0, ρ⟩ := by rfl

/-- Move `traj t₁` and `traj t₂` toward each other by `ρ` along their connecting unit direction,
clamped at the midpoint so they never overshoot. When `t₁ = t₂`, `traj t₁ = traj t₂`, or `ρ ≤ 0`,
the trajectory is left unchanged. -/
noncomputable def movePairCloser {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    (t₁ t₂ : Fin T) (ρ : ℝ) : Fin T → EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if t₁ = t₂ ∨ ‖traj t₂ - traj t₁‖ = 0 ∨ ρ ≤ 0 then traj
  else let dist := ‖traj t₂ - traj t₁‖; let step := min ρ (dist / 2)
    let dir := dist⁻¹ • (traj t₂ - traj t₁)
    Function.update (Function.update traj t₁ (traj t₁ + step • dir)) t₂ (traj t₂ - step • dir)

theorem movePairCloser_def {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    (t₁ t₂ : Fin T) (ρ : ℝ) : movePairCloser traj t₁ t₂ ρ = (by classical
      exact if t₁ = t₂ ∨ ‖traj t₂ - traj t₁‖ = 0 ∨ ρ ≤ 0 then traj
      else let dist := ‖traj t₂ - traj t₁‖; let step := min ρ (dist / 2)
        let dir := dist⁻¹ • (traj t₂ - traj t₁)
        Function.update (Function.update traj t₁ (traj t₁ + step • dir))
          t₂ (traj t₂ - step • dir)) := by rfl

@[simp] theorem movePairCloser_self {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    (t : Fin T) (ρ : ℝ) : movePairCloser traj t t ρ = traj := by
  classical simp [movePairCloser_def]

@[simp] theorem movePairCloser_of_nonpos {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    (t₁ t₂ : Fin T) {ρ : ℝ} (hρ : ρ ≤ 0) : movePairCloser traj t₁ t₂ ρ = traj := by
  classical simp [movePairCloser_def, hρ]

/-- `movePairCloser` leaves every interval outside `{t₁, t₂}` unchanged. -/
theorem movePairCloser_apply_of_ne {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    {t₁ t₂ t : Fin T} (ht₁ : t ≠ t₁) (ht₂ : t ≠ t₂) (ρ : ℝ) :
    movePairCloser traj t₁ t₂ ρ t = traj t := by
  classical rw [movePairCloser_def]; split_ifs
  · rfl
  · simp [Function.update_of_ne ht₁, Function.update_of_ne ht₂]

/-- `movePairCloser` preserves membership in any convex region `Q ⊆ ℝ³`. -/
theorem movePairCloser_mem_of_convex {T : ℕ} {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex ℝ Q) {traj : Fin T → EuclideanSpace ℝ (Fin 3)} (htraj : ∀ t, traj t ∈ Q)
    (t₁ t₂ : Fin T) (ρ : ℝ) (t : Fin T) :
    movePairCloser traj t₁ t₂ ρ t ∈ Q := by
  classical
  rw [movePairCloser_def]
  split_ifs with hcond
  · exact htraj t
  · push Not at hcond
    obtain ⟨ht₁₂, hdist_ne, hρ_gt⟩ := hcond
    have hdist_pos : 0 < ‖traj t₂ - traj t₁‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist_ne)
    set dist := ‖traj t₂ - traj t₁‖
    set step := min ρ (dist / 2)
    set α := step * dist⁻¹
    have hstep_pos : 0 ≤ step := le_min hρ_gt.le (by positivity)
    have hstep_le : step ≤ dist / 2 := min_le_right _ _
    have hα0 : 0 ≤ α := mul_nonneg hstep_pos (inv_nonneg.mpr hdist_pos.le)
    have hα1 : α ≤ 1 := by
      have : step * dist⁻¹ ≤ (dist / 2) * dist⁻¹ :=
        mul_le_mul_of_nonneg_right hstep_le (inv_nonneg.mpr hdist_pos.le)
      have hhalf : (dist / 2) * dist⁻¹ = 1 / 2 := by field_simp [hdist_pos.ne']
      linarith
    have hp1 : traj t₁ + step • (dist⁻¹ • (traj t₂ - traj t₁)) ∈ Q := by
      have hcomb : traj t₁ + step • (dist⁻¹ • (traj t₂ - traj t₁)) =
          (1 - α) • traj t₁ + α • traj t₂ := by
        dsimp only [α]; rw [smul_smul]; module
      rw [hcomb]
      exact hQ (htraj t₁) (htraj t₂) (by linarith) hα0 (by ring)
    have hp2 : traj t₂ - step • (dist⁻¹ • (traj t₂ - traj t₁)) ∈ Q := by
      have hcomb : traj t₂ - step • (dist⁻¹ • (traj t₂ - traj t₁)) =
          α • traj t₁ + (1 - α) • traj t₂ := by
        dsimp only [α]; rw [smul_smul]; module
      rw [hcomb]
      exact hQ (htraj t₁) (htraj t₂) hα0 (by linarith) (by ring)
    by_cases ht2 : t = t₂
    · subst ht2; rw [Function.update_self]; exact hp2
    · rw [Function.update_of_ne ht2]
      by_cases ht1 : t = t₁
      · subst ht1; rw [Function.update_self]; exact hp1
      · rw [Function.update_of_ne ht1]; exact htraj t

/-- `movePairCloser` keeps trajectories inside `paperRegionQ`. -/
theorem movePairCloser_mem_paperRegionQ {T : ℕ} {traj : Fin T → EuclideanSpace ℝ (Fin 3)}
    (htraj : ∀ t, traj t ∈ paperRegionQ) (t₁ t₂ : Fin T) (ρ : ℝ) (t : Fin T) :
    movePairCloser traj t₁ t₂ ρ t ∈ paperRegionQ :=
  movePairCloser_mem_of_convex convex_paperRegionQ htraj t₁ t₂ ρ t

/-- Exact post-step Euclidean separation when `t₁ ≠ t₂`, `0 < ρ`, and `traj t₁ ≠ traj t₂`. -/
theorem movePairCloser_dist_eq {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    {t₁ t₂ : Fin T} (ht : t₁ ≠ t₂) {ρ : ℝ} (hρ : 0 < ρ) (hdist : 0 < ‖traj t₂ - traj t₁‖) :
    ‖movePairCloser traj t₁ t₂ ρ t₂ - movePairCloser traj t₁ t₂ ρ t₁‖ =
      ‖traj t₂ - traj t₁‖ - 2 * min ρ (‖traj t₂ - traj t₁‖ / 2) := by
  classical
  have hcond : ¬(t₁ = t₂ ∨ ‖traj t₂ - traj t₁‖ = 0 ∨ ρ ≤ 0) := by simp [ht, hdist.ne', hρ]
  rw [movePairCloser_def]; simp only [hcond, ↓reduceIte]
  set dist := ‖traj t₂ - traj t₁‖; set step := min ρ (dist / 2)
  have h1 : Function.update (Function.update traj t₁
        (traj t₁ + step • (dist⁻¹ • (traj t₂ - traj t₁))))
      t₂ (traj t₂ - step • (dist⁻¹ • (traj t₂ - traj t₁))) t₁ =
      traj t₁ + step • (dist⁻¹ • (traj t₂ - traj t₁)) := by
    rw [Function.update_of_ne ht, Function.update_self]
  have h2 : Function.update (Function.update traj t₁
        (traj t₁ + step • (dist⁻¹ • (traj t₂ - traj t₁))))
      t₂ (traj t₂ - step • (dist⁻¹ • (traj t₂ - traj t₁))) t₂ =
      traj t₂ - step • (dist⁻¹ • (traj t₂ - traj t₁)) := Function.update_self _ _ _
  rw [h1, h2]
  have hdiff : (traj t₂ - step • (dist⁻¹ • (traj t₂ - traj t₁))) -
        (traj t₁ + step • (dist⁻¹ • (traj t₂ - traj t₁))) =
      (1 - 2 * step * dist⁻¹) • (traj t₂ - traj t₁) := by rw [smul_smul]; module
  have hcoeff_nonneg : 0 ≤ 1 - 2 * step * dist⁻¹ := by
    have hle : step ≤ dist / 2 := min_le_right _ _
    have : 2 * step * dist⁻¹ ≤ 1 := by
      calc 2 * step * dist⁻¹ ≤ 2 * (dist / 2) * dist⁻¹ := by gcongr
      _ = 1 := by field_simp [hdist.ne']
    linarith
  rw [hdiff, norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
  field_simp [hdist.ne']
  rw [mul_comm]

/-- Moving `traj t₁` and `traj t₂` closer never increases their Euclidean separation. -/
theorem movePairCloser_dist_le {T : ℕ}
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : Fin T) (ρ : ℝ) :
    ‖movePairCloser traj t₁ t₂ ρ t₂ - movePairCloser traj t₁ t₂ ρ t₁‖ ≤ ‖traj t₂ - traj t₁‖ := by
  by_cases ht : t₁ = t₂
  · subst ht; simp
  by_cases hρ : ρ ≤ 0
  · simp [hρ]
  by_cases hdist : ‖traj t₂ - traj t₁‖ = 0
  · rw [hdist]
    have heq : traj t₂ = traj t₁ := sub_eq_zero.mp (norm_eq_zero.mp hdist)
    classical simp [movePairCloser_def, heq]
  have hdist_pos : 0 < ‖traj t₂ - traj t₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist)
  rw [movePairCloser_dist_eq traj ht (lt_of_not_ge hρ) hdist_pos]
  have hstep : 0 ≤ min ρ (‖traj t₂ - traj t₁‖ / 2) :=
    le_min (lt_of_not_ge hρ).le (by positivity)
  linarith

/-- One iteration of the trajectory regularization loop: decays `stepSize` by `ϱ` when
`iterMod = l`, generates a candidate trajectory via `movePairCloser`, updates the incumbent if
`obj` strictly improves, and updates `noImprove` and `iterMod`. -/
noncomputable def regStep {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T) : CAIterate T := by
  classical
  exact let ρ' := if s.iterMod = l then s.stepSize * ϱ else s.stepSize
    let i₀ := if s.iterMod = l then 0 else s.iterMod
    let cand := movePairCloser s.traj t₁ t₂ ρ'
    if s.bestObj < obj cand then ⟨cand, obj cand, 0, i₀ + 1, ρ'⟩
    else ⟨s.traj, s.bestObj, s.noImprove + 1, i₀ + 1, ρ'⟩

/-- Definitional unfolding of `regStep`. -/
theorem regStep_def {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T) :
    regStep obj l ϱ t₁ t₂ s = (by classical
      exact let ρ' := if s.iterMod = l then s.stepSize * ϱ else s.stepSize
        let i₀ := if s.iterMod = l then 0 else s.iterMod
        let cand := movePairCloser s.traj t₁ t₂ ρ'
        if s.bestObj < obj cand then ⟨cand, obj cand, 0, i₀ + 1, ρ'⟩
        else ⟨s.traj, s.bestObj, s.noImprove + 1, i₀ + 1, ρ'⟩) := by rfl

/-- Step-size update rule across one `regStep` iteration. -/
theorem regStep_stepSize {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T) :
    (regStep obj l ϱ t₁ t₂ s).stepSize = if s.iterMod = l then s.stepSize * ϱ else s.stepSize := by
  classical rw [regStep_def]; dsimp only
  by_cases ho : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize)) <;> simp [ho]

/-- Iteration-modulo counter update rule across one `regStep` iteration. -/
theorem regStep_iterMod {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T) :
    (regStep obj l ϱ t₁ t₂ s).iterMod = (if s.iterMod = l then 0 else s.iterMod) + 1 := by
  classical rw [regStep_def]; dsimp only
  by_cases ho : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize)) <;> simp [ho]

/-- The incumbent objective value `bestObj` is monotonically nondecreasing across `regStep`. -/
theorem regStep_bestObj_mono {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T) :
    s.bestObj ≤ (regStep obj l ϱ t₁ t₂ s).bestObj := by
  classical rw [regStep_def]; dsimp only
  by_cases ho : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize))
  · simp [ho, ho.le]
  · simp [ho]

/-- `bestObj = obj traj` is an invariant of `regStep`. -/
theorem regStep_obj_invariant {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T) (hinv : s.bestObj = obj s.traj) :
    (regStep obj l ϱ t₁ t₂ s).bestObj = obj (regStep obj l ϱ t₁ t₂ s).traj := by
  classical rw [regStep_def]; dsimp only
  by_cases ho : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize))
  · simp [ho]
  · simp only [ho, ↓reduceIte]; exact hinv

/-- `regStep` preserves trajectory membership in any convex region `Q ⊆ ℝ³`. -/
theorem regStep_mem_of_convex {T : ℕ} {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex ℝ Q)
    (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T)
    {s : CAIterate T} (htraj : ∀ t, s.traj t ∈ Q) (t : Fin T) :
    (regStep obj l ϱ t₁ t₂ s).traj t ∈ Q := by
  classical rw [regStep_def]; dsimp only
  by_cases ho : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize))
  · simp only [ho, ↓reduceIte]
    exact movePairCloser_mem_of_convex hQ htraj t₁ t₂ _ t
  · simp only [ho, ↓reduceIte]; exact htraj t

/-- Nonnegativity of `stepSize` is preserved when `0 ≤ ϱ`. -/
theorem regStep_stepSize_nonneg {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (t₁ t₂ : Fin T) (s : CAIterate T) (hs : 0 ≤ s.stepSize) :
    0 ≤ (regStep obj l ϱ t₁ t₂ s).stepSize := by
  rw [regStep_stepSize]; split
  · exact mul_nonneg hs hϱ
  · exact hs

/-- When `0 ≤ s.stepSize` and `ϱ ∈ [0, 1]`, `regStep` does not increase `stepSize`. -/
theorem regStep_stepSize_antitone {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Icc 0 1) (t₁ t₂ : Fin T) (s : CAIterate T)
    (hs : 0 ≤ s.stepSize) : (regStep obj l ϱ t₁ t₂ s).stepSize ≤ s.stepSize := by
  rw [regStep_stepSize]; split
  · exact mul_le_of_le_one_right hs hϱ.2
  · exact le_rfl

/-- If the candidate objective strictly improves on `s.bestObj`, `bestObj` updates to the
candidate objective. -/
theorem regStep_bestObj_of_lt {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T)
    (h : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize))) :
    (regStep obj l ϱ t₁ t₂ s).bestObj = obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize)) := by
  classical rw [regStep_def]; dsimp only; simp [h]

/-- If the candidate objective strictly improves on `s.bestObj`, `noImprove` resets to `0`. -/
theorem regStep_noImprove_of_lt {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T)
    (h : s.bestObj < obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize))) :
    (regStep obj l ϱ t₁ t₂ s).noImprove = 0 := by
  classical rw [regStep_def]; dsimp only; simp [h]

/-- If the candidate objective does not strictly improve on `s.bestObj`, `noImprove` increments
by `1`. -/
theorem regStep_noImprove_of_le {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (t₁ t₂ : Fin T) (s : CAIterate T)
    (h : obj (movePairCloser s.traj t₁ t₂
      (if s.iterMod = l then s.stepSize * ϱ else s.stepSize)) ≤ s.bestObj) :
    (regStep obj l ϱ t₁ t₂ s).noImprove = s.noImprove + 1 := by
  classical rw [regStep_def]; dsimp only; simp [not_lt.mpr h]

/-- Iterating `regStep` for `k` steps along a pair-selection schedule `pairs`. -/
noncomputable def regRun {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (pairs : ℕ → Fin T × Fin T) (s : CAIterate T) : ℕ → CAIterate T
  | 0 => s
  | k + 1 => regStep obj l ϱ (pairs k).1 (pairs k).2 (regRun obj l ϱ pairs s k)

@[simp] theorem regRun_zero {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (pairs : ℕ → Fin T × Fin T) (s : CAIterate T) :
    regRun obj l ϱ pairs s 0 = s := by rfl

/-- Step equation for `regRun`. -/
theorem regRun_succ {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (pairs : ℕ → Fin T × Fin T) (s : CAIterate T) (k : ℕ) :
    regRun obj l ϱ pairs s (k + 1) =
      regStep obj l ϱ (pairs k).1 (pairs k).2 (regRun obj l ϱ pairs s k) := by rfl

/-- Monotonicity of `bestObj` across any number of `regRun` iterations. -/
theorem regRun_bestObj_mono {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (pairs : ℕ → Fin T × Fin T) (s : CAIterate T) :
    ∀ k : ℕ, s.bestObj ≤ (regRun obj l ϱ pairs s k).bestObj
  | 0 => le_rfl
  | k + 1 => (regRun_bestObj_mono obj l ϱ pairs s k).trans
      (regStep_bestObj_mono obj l ϱ (pairs k).1 (pairs k).2 _)

/-- Convex-region feasibility of `traj` is preserved across all `regRun` iterations. -/
theorem regRun_mem_of_convex {T : ℕ} {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex ℝ Q)
    (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (l : ℕ) (ϱ : ℝ)
    (pairs : ℕ → Fin T × Fin T) {s : CAIterate T} (htraj : ∀ t, s.traj t ∈ Q) :
    ∀ k t, (regRun obj l ϱ pairs s k).traj t ∈ Q
  | 0, t => htraj t
  | k + 1, t => regStep_mem_of_convex hQ obj l ϱ (pairs k).1 (pairs k).2
      (regRun_mem_of_convex hQ obj l ϱ pairs htraj k) t

/-- Repeatedly applying `K` consecutive non-improving `regStep` transitions increases `noImprove`
by `K`, reaching the termination threshold `K` from `noImprove = 0`. -/
theorem regRun_noImprove_of_le {T : ℕ} (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (l : ℕ) (ϱ : ℝ) (pairs : ℕ → Fin T × Fin T) :
    ∀ K (s : CAIterate T),
      (∀ m < K, let st := regRun obj l ϱ pairs s m
        obj (movePairCloser st.traj (pairs m).1 (pairs m).2
          (if st.iterMod = l then st.stepSize * ϱ else st.stepSize)) ≤ st.bestObj) →
      (regRun obj l ϱ pairs s K).noImprove = s.noImprove + K
  | 0, _, _ => by simp
  | k + 1, s, h => by
    have hk := regRun_noImprove_of_le obj l ϱ pairs k s fun m hm ↦ h m (Nat.lt_succ_of_lt hm)
    have hlast := h k (Nat.lt_succ_self k)
    rw [regRun_succ, regStep_noImprove_of_le obj l ϱ (pairs k).1 (pairs k).2 _ hlast, hk]; omega

/-- Elevation angle `\theta_{kj} ∈ [-π/2, π/2]` from UAV-BS location `xk` toward `xj`
(Fig. 3, `\label{fig:forces}`, line 440). -/
noncomputable def pairElevAngle (xk xj : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin ((xj 2 - xk 2) / ‖xj - xk‖)

lemma pairElevAngle_def (xk xj : EuclideanSpace ℝ (Fin 3)) :
    pairElevAngle xk xj = Real.arcsin ((xj 2 - xk 2) / ‖xj - xk‖) := by rfl

private lemma abs_vert_diff_le_norm (xk xj : EuclideanSpace ℝ (Fin 3)) :
    |xj 2 - xk 2| ≤ ‖xj - xk‖ := by
  have hsq : (xj 2 - xk 2) ^ 2 ≤ ‖xj - xk‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (xj 0 - xk 0), sq_nonneg (xj 1 - xk 1)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (xj - xk))]
  exact Real.sqrt_le_sqrt hsq

/-- Exact sine identity `\sin \theta_{kj} = (x_{j,2} - x_{k,2}) / ‖x_j - x_k‖` for `x_k ≠ x_j`. -/
theorem sin_pairElevAngle {xk xj : EuclideanSpace ℝ (Fin 3)} (h : 0 < ‖xj - xk‖) :
    Real.sin (pairElevAngle xk xj) = (xj 2 - xk 2) / ‖xj - xk‖ := by
  have habs := abs_le.mp (abs_vert_diff_le_norm xk xj)
  rw [pairElevAngle_def, Real.sin_arcsin]
  · rw [le_div_iff₀ h]; linarith
  · rw [div_le_iff₀ h]; linarith

/-- Exact cosine identity `\cos \theta_{kj} = ‖horizProj x_j - horizProj x_k‖ / ‖x_j - x_k‖`. -/
theorem cos_pairElevAngle {xk xj : EuclideanSpace ℝ (Fin 3)} (h : 0 < ‖xj - xk‖) :
    Real.cos (pairElevAngle xk xj) = ‖horizProj xj - horizProj xk‖ / ‖xj - xk‖ := by
  rw [pairElevAngle_def, Real.cos_arcsin]
  have hsq3 : ‖xj - xk‖ ^ 2 = ‖horizProj xj - horizProj xk‖ ^ 2 + (xj 2 - xk 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [horizProj_apply_zero, horizProj_apply_one]
  have hsub : 1 - ((xj 2 - xk 2) / ‖xj - xk‖) ^ 2 =
      (‖horizProj xj - horizProj xk‖ / ‖xj - xk‖) ^ 2 := by
    have hd : ‖xj - xk‖ ≠ 0 := h.ne'
    field_simp [hd]
    linarith
  rw [hsub, Real.sqrt_sq (div_nonneg (norm_nonneg _) h.le)]

/-- Fig. 3 (`fig3.jpg`, `\label{fig:forces}`) horizontal-and-vertical displacement vector on `x_k`
using `\theta_{kj}`: horizontal magnitude `step * \cos \theta_{kj}` along the horizontal connecting
direction and vertical component `step * \sin \theta_{kj}`. -/
noncomputable def angleRepulsionForce (xk xj : EuclideanSpace ℝ (Fin 3)) (step : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let θ := pairElevAngle xk xj
  let r := ‖horizProj xj - horizProj xk‖
  let fh := (step * Real.cos θ) • (r⁻¹ • (horizProj xj - horizProj xk))
  WithLp.toLp 2 ![fh 0, fh 1, step * Real.sin θ]

lemma angleRepulsionForce_def (xk xj : EuclideanSpace ℝ (Fin 3)) (step : ℝ) :
    angleRepulsionForce xk xj step =
      let θ := pairElevAngle xk xj
      let r := ‖horizProj xj - horizProj xk‖
      let fh := (step * Real.cos θ) • (r⁻¹ • (horizProj xj - horizProj xk))
      WithLp.toLp 2 ![fh 0, fh 1, step * Real.sin θ] := by rfl

/-- The Fig. 3 `(\rho \cos \theta_{kj}, \rho \sin \theta_{kj})` decomposition coincides identically
with the 3-D unit-direction step `step • (‖x_j - x_k‖⁻¹ • (x_j - x_k))` for all `x_k ≠ x_j`. -/
theorem angleRepulsionForce_eq_smul {xk xj : EuclideanSpace ℝ (Fin 3)} (h : 0 < ‖xj - xk‖)
    (step : ℝ) : angleRepulsionForce xk xj step = step • (‖xj - xk‖⁻¹ • (xj - xk)) := by
  ext c
  rw [angleRepulsionForce_def]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, horizProj_apply_zero]
    by_cases hr : ‖horizProj xj - horizProj xk‖ = 0
    · have h0 : xj 0 - xk 0 = 0 := by
        have hsub : horizProj xj - horizProj xk = 0 := norm_eq_zero.mp hr
        simpa [horizProj_apply_zero] using congrFun (congrArg WithLp.ofLp hsub) 0
      simp [hr, h0]
    · rw [cos_pairElevAngle h]; field_simp [hr, h.ne']
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, horizProj_apply_one]
    by_cases hr : ‖horizProj xj - horizProj xk‖ = 0
    · have h1 : xj 1 - xk 1 = 0 := by
        have hsub : horizProj xj - horizProj xk = 0 := norm_eq_zero.mp hr
        simpa [horizProj_apply_one] using congrFun (congrArg WithLp.ofLp hsub) 1
      simp [hr, h1]
    · rw [cos_pairElevAngle h]; field_simp [hr, h.ne']
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    rw [sin_pairElevAngle h]; field_simp [h.ne']

/-- Exact equivalence between `movePairCloser` and the Fig. 3 `\theta_{kj}` horizontal/vertical
forces at `t₁` and `t₂`. -/
theorem movePairCloser_eq_angleRepulsion {T : ℕ} (traj : Fin T → EuclideanSpace ℝ (Fin 3))
    {t₁ t₂ : Fin T} (ht : t₁ ≠ t₂) {ρ : ℝ} (hρ : 0 < ρ) (hdist : 0 < ‖traj t₂ - traj t₁‖) :
    let step := min ρ (‖traj t₂ - traj t₁‖ / 2)
    movePairCloser traj t₁ t₂ ρ t₁ = traj t₁ + angleRepulsionForce (traj t₁) (traj t₂) step ∧
      movePairCloser traj t₁ t₂ ρ t₂ =
        traj t₂ - angleRepulsionForce (traj t₁) (traj t₂) step := by
  classical
  intro step
  have hcond : ¬(t₁ = t₂ ∨ ‖traj t₂ - traj t₁‖ = 0 ∨ ρ ≤ 0) := by simp [ht, hdist.ne', hρ]
  rw [movePairCloser_def]
  simp only [hcond, ↓reduceIte, Function.update_of_ne ht, Function.update_self,
    angleRepulsionForce_eq_smul hdist step]
  exact ⟨rfl, rfl⟩

/-- Boundary-violation restoring force (line 449): applies `+ρ` on a coordinate when the lower
boundary is exceeded and `-ρ` when the upper boundary is exceeded, cancelling symmetrically to `0`
if both boundaries are exceeded simultaneously, and leaving altitude unchanged. -/
noncomputable def boundaryViolationForce (lo hi : EuclideanSpace ℝ (Fin 2)) (radius ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(if x 0 - radius < lo 0 then ρ else 0) + (if hi 0 < x 0 + radius then -ρ else 0),
      (if x 1 - radius < lo 1 then ρ else 0) + (if hi 1 < x 1 + radius then -ρ else 0),
      0]

lemma boundaryViolationForce_def (lo hi : EuclideanSpace ℝ (Fin 2)) (radius ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boundaryViolationForce lo hi radius ρ x = WithLp.toLp 2
      ![(if x 0 - radius < lo 0 then ρ else 0) + (if hi 0 < x 0 + radius then -ρ else 0),
        (if x 1 - radius < lo 1 then ρ else 0) + (if hi 1 < x 1 + radius then -ρ else 0),
        0] := by rfl

/-- The boundary-violation force acts purely horizontally and leaves altitude unchanged. -/
@[simp] theorem boundaryViolationForce_vert (lo hi : EuclideanSpace ℝ (Fin 2)) (radius ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : (boundaryViolationForce lo hi radius ρ x) 2 = 0 := by rfl

/-- When the service disc stays inside the bounding box `[lo, hi]`, no boundary force is applied.
-/
theorem boundaryViolationForce_eq_zero_of_inside {lo hi : EuclideanSpace ℝ (Fin 2)} {radius ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (h0l : lo 0 ≤ x 0 - radius) (h0u : x 0 + radius ≤ hi 0)
    (h1l : lo 1 ≤ x 1 - radius) (h1u : x 1 + radius ≤ hi 1) :
    boundaryViolationForce lo hi radius ρ x = 0 := by
  ext c; fin_cases c
  · simp [boundaryViolationForce_def, not_lt.mpr h0l, not_lt.mpr h0u]
  · simp [boundaryViolationForce_def, not_lt.mpr h1l, not_lt.mpr h1u]
  · simp [boundaryViolationForce_def]

/-- One-sided lower-boundary violation along coordinate `0` applies a `+ρ` horizontal shift. -/
theorem boundaryViolationForce_add_low_zero {lo hi : EuclideanSpace ℝ (Fin 2)} {radius ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hlo : x 0 - radius < lo 0) (hhi : x 0 + radius ≤ hi 0) :
    (x + boundaryViolationForce lo hi radius ρ x) 0 = x 0 + ρ := by
  simp [boundaryViolationForce_def, hlo, not_lt.mpr hhi]

/-- One-sided upper-boundary violation along coordinate `0` applies a `-ρ` horizontal shift. -/
theorem boundaryViolationForce_add_high_zero {lo hi : EuclideanSpace ℝ (Fin 2)} {radius ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hlo : lo 0 ≤ x 0 - radius) (hhi : hi 0 < x 0 + radius) :
    (x + boundaryViolationForce lo hi radius ρ x) 0 = x 0 - ρ := by
  simp [boundaryViolationForce_def, not_lt.mpr hlo, hhi]
  ring

/-- Simultaneous lower- and upper-boundary violations along coordinate `0` cancel to `0`. -/
theorem boundaryViolationForce_cancel_zero {lo hi : EuclideanSpace ℝ (Fin 2)} {radius ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hlo : x 0 - radius < lo 0) (hhi : hi 0 < x 0 + radius) :
    (boundaryViolationForce lo hi radius ρ x) 0 = 0 := by
  simp [boundaryViolationForce_def, hlo, hhi]

/-- Consecutive interval pair `(k, k + 1)` attaining the maximum consecutive relocation distance
`‖traj (k + 1) - traj k‖` (line 436). -/
noncomputable def maxRelocConsecPair {T : ℕ} (hT : 2 ≤ T)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) : Fin T × Fin T :=
  let hne : (Finset.univ : Finset (Fin (T - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let k := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin (T - 1)))
    (fun j ↦ ‖traj ⟨j.1 + 1, by omega⟩ - traj ⟨j.1, by omega⟩‖) hne)
  (⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)

/-- `maxRelocConsecPair` always returns two consecutive intervals `(k, k + 1)`. -/
theorem maxRelocConsecPair_isConsec {T : ℕ} (hT : 2 ≤ T)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) :
    (maxRelocConsecPair hT traj).2.1 = (maxRelocConsecPair hT traj).1.1 + 1 := by
  rfl

/-- `maxRelocConsecPair` maximizes consecutive relocation distance across all `k ∈ Fin (T - 1)`. -/
theorem maxRelocConsecPair_isMax {T : ℕ} (hT : 2 ≤ T)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) (j : Fin (T - 1)) :
    ‖traj ⟨j.1 + 1, by omega⟩ - traj ⟨j.1, by omega⟩‖ ≤
      ‖traj (maxRelocConsecPair hT traj).2 - traj (maxRelocConsecPair hT traj).1‖ := by
  let hne : (Finset.univ : Finset (Fin (T - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin (T - 1)))
    (fun i ↦ ‖traj ⟨i.1 + 1, by omega⟩ - traj ⟨i.1, by omega⟩‖) hne)).2 j (Finset.mem_univ j)

/-- `\mathcal{P}`-probabilistic Algorithm 2 pair selection (line 436): selects `maxRelocConsecPair`
when the exploration draw `u < P` and the random pair `randPair` otherwise. -/
noncomputable def probPairSelect {T : ℕ} (hT : 2 ≤ T) (P : ℝ)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) (u : ℝ) (randPair : Fin T × Fin T) :
    Fin T × Fin T :=
  if u < P then maxRelocConsecPair hT traj else randPair

/-- One-step pair-selection probability mass (line 436): weight `P` on `maxRelocConsecPair` plus
uniform weight `(1 - P) / T²` across all pairs in `Fin T × Fin T`. -/
noncomputable def pairSelectWeight {T : ℕ} (hT : 2 ≤ T) (P : ℝ)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) (pair : Fin T × Fin T) : ℝ :=
  (if pair = maxRelocConsecPair hT traj then P else 0) + (1 - P) / ((T : ℝ) * T)

/-- For `P ∈ [0, 1]`, `pairSelectWeight` is nonnegative on every pair. -/
theorem pairSelectWeight_nonneg {T : ℕ} (hT : 2 ≤ T) {P : ℝ} (hP : P ∈ Set.Icc 0 1)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) (pair : Fin T × Fin T) :
    0 ≤ pairSelectWeight hT P traj pair := by
  unfold pairSelectWeight
  have h1 : 0 ≤ if pair = maxRelocConsecPair hT traj then P else 0 := by
    split_ifs <;> linarith [hP.1]
  have h2 : 0 ≤ (1 - P) / ((T : ℝ) * T) := div_nonneg (by linarith [hP.2]) (by positivity)
  linarith

/-- The `\mathcal{P}`-probabilistic pair-selection weights sum to `1` over `Fin T × Fin T`. -/
theorem sum_pairSelectWeight_eq_one {T : ℕ} (hT : 2 ≤ T) (P : ℝ)
    (traj : Fin T → EuclideanSpace ℝ (Fin 3)) :
    ∑ pair : Fin T × Fin T, pairSelectWeight hT P traj pair = 1 := by
  unfold pairSelectWeight
  rw [Finset.sum_add_distrib]
  have h1 : (∑ pair : Fin T × Fin T, if pair = maxRelocConsecPair hT traj then P else 0) = P := by
    simp
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h2 : (∑ _pair : Fin T × Fin T, (1 - P) / ((T : ℝ) * T)) = 1 - P := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hT_pos.ne']
  linarith

/-- Any realization of `probPairSelect` preserves `paperRegionQ` membership and objective
monotonicity under `regStep`. -/
theorem regStep_probPairSelect_invariant {T : ℕ} (hT : 2 ≤ T)
    (obj : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (l : ℕ) (ϱ P u : ℝ)
    (randPair : Fin T × Fin T) {s : CAIterate T} (htraj : ∀ t, s.traj t ∈ paperRegionQ) :
    let pair := probPairSelect hT P s.traj u randPair
    (∀ t, (regStep obj l ϱ pair.1 pair.2 s).traj t ∈ paperRegionQ) ∧
      s.bestObj ≤ (regStep obj l ϱ pair.1 pair.2 s).bestObj :=
  ⟨regStep_mem_of_convex convex_paperRegionQ obj l ϱ _ _ htraj,
    regStep_bestObj_mono obj l ϱ _ _ s⟩

end TrajectoryRegularization

/-! ### 3. Suburban instantiation on the true discrete objective `\Omega_D` -/

section DiscreteObjectiveRegularization

/-- Non-degenerate 2-user, 2-interval physical suburban instantiation of `CAIterate`, `caInit`,
and `regStep` on the discrete objective `discreteObj (pathLoss suburbanChannel)` with
`relocDist` (`l = 100`, `ρ = 20`, `ϱ = 0.5`, `Lmin = 70`, `d = 105`, `w = ![0.4, 0.6]`, `p = 0.5`),
showing that regularizing a dispersed trajectory inside `paperRegionQ` preserves `paperRegionQ`
membership, strictly increases `discreteObj`, and resets `noImprove` to `0`. -/
theorem suburban_regStep_improves_discreteObj :
    let x0 : EuclideanSpace ℝ (Fin 3) := !₂[750, 750, 100]
    let traj₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![!₂[730, 750, 100], !₂[770, 750, 100]]
    let Y : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i _ ↦ if i = 0 then !₂[748, 750] else !₂[752, 750]
    let D : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 105
    let w : Fin 2 → ℝ := ![0.4, 0.6]
    let obj := discreteObj (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0) w Y D
    let s₀ : CAIterate 2 := caInit obj traj₀ 20
    let s₁ : CAIterate 2 := regStep obj 100 0.5 0 1 s₀
    (∀ t, traj₀ t ∈ paperRegionQ) ∧ (∀ i t, Y i t ∈ paperRegionS) ∧
      (∀ t, s₁.traj t ∈ paperRegionQ) ∧
      s₀.bestObj < s₁.bestObj ∧ s₁.noImprove = 0 := by
  intro x0 traj₀ Y D w obj s₀ s₁
  have htrajQ : ∀ t, traj₀ t ∈ paperRegionQ := fun t ↦ by
    fin_cases t <;> simp [mem_paperRegionQ_iff, traj₀] <;> norm_num
  have hYS : ∀ i t, Y i t ∈ paperRegionS := fun i t ↦ by
    fin_cases i <;> fin_cases t <;> simp [mem_paperRegionS_iff, Y] <;> norm_num
  have hs₀Q : ∀ t, s₀.traj t ∈ paperRegionQ := fun t ↦ by simpa [s₀, caInit_def] using htrajQ t
  have hs₁Q : ∀ t, s₁.traj t ∈ paperRegionQ :=
    regStep_mem_of_convex convex_paperRegionQ obj 100 0.5 0 1 hs₀Q
  have hdist₀ : ‖traj₀ 1 - traj₀ 0‖ = 40 := by
    have hsq : ‖traj₀ 1 - traj₀ 0‖ ^ 2 = 40 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [traj₀]
    nlinarith [norm_nonneg (traj₀ 1 - traj₀ 0)]
  have hcand_eq : movePairCloser traj₀ 0 1 20 = fun _ : Fin 2 ↦ x0 := by
    classical
    rw [movePairCloser_def]
    split_ifs with hcond
    · exfalso; rw [hdist₀] at hcond; norm_num at hcond
    simp only [hdist₀]
    have hmin : min (20 : ℝ) (40 / 2) = 20 := by norm_num
    ext t j
    fin_cases t <;> fin_cases j <;>
      simp [hmin, traj₀, x0] <;> norm_num
  have hreloc_cand : relocDist x0 x0 (fun _ : Fin 2 ↦ x0) = 0 := by
    rw [relocDist_def, Fin.sum_univ_three]
    simp [trajExtend_def]
  have hreloc_pos : 0 < relocDist x0 x0 traj₀ := by
    rw [relocDist_def, Fin.sum_univ_three]
    have h0 : 0 < ‖trajExtend x0 x0 traj₀ (Fin.succ 0) -
        trajExtend x0 x0 traj₀ (Fin.castSucc 0)‖ := by
      have hsq : ‖trajExtend x0 x0 traj₀ (Fin.succ 0) -
          trajExtend x0 x0 traj₀ (Fin.castSucc 0)‖ ^ 2 = 20 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [trajExtend_def, traj₀, x0]; norm_num
      nlinarith [norm_nonneg (trajExtend x0 x0 traj₀ (Fin.succ 0) -
        trajExtend x0 x0 traj₀ (Fin.castSucc 0))]
    have h1 := norm_nonneg (trajExtend x0 x0 traj₀ (Fin.succ 1) -
      trajExtend x0 x0 traj₀ (Fin.castSucc 1))
    have h2 := norm_nonneg (trajExtend x0 x0 traj₀ (Fin.succ 2) -
      trajExtend x0 x0 traj₀ (Fin.castSucc 2))
    linarith
  have hD : ∀ i t, (70 : ℝ) < D i t := fun _ _ ↦ by norm_num [D]
  have hcov_le : ∀ i t, w i * coverageLevel (pathLoss suburbanChannel) 70 (traj₀ t) (Y i t)
      (D i t) ≤ w i * coverageLevel (pathLoss suburbanChannel) 70 x0 (Y i t) (D i t) := by
    intro i t
    have hw_pos : 0 ≤ w i := by fin_cases i <;> simp [w] <;> norm_num
    refine mul_le_mul_of_nonneg_left ?_ hw_pos
    rw [coverageLevel_def, coverageLevel_def]
    refine max_le_max le_rfl ?_
    have hH : vertDist x0 = vertDist (traj₀ t) := by
      fin_cases t <;> simp [vertDist_def, x0, traj₀]
    have hr : horizDist x0 (Y i t) < horizDist (traj₀ t) (Y i t) := by
      have h1 : horizDist x0 (Y i t) = 2 := by
        have hsq : horizDist x0 (Y i t) ^ 2 = 2 ^ 2 := by
          fin_cases i <;> fin_cases t <;> rw [horizDist_sq] <;> norm_num [x0, Y]
        nlinarith [horizDist_nonneg x0 (Y i t)]
      have h2 : 10 < horizDist (traj₀ t) (Y i t) := by
        have hsq : 10 ^ 2 < horizDist (traj₀ t) (Y i t) ^ 2 := by
          fin_cases i <;> fin_cases t <;> rw [horizDist_sq] <;> norm_num [traj₀, Y]
        nlinarith [horizDist_nonneg (traj₀ t) (Y i t)]
      linarith
    have hL_lt : pathLoss suburbanChannel x0 (Y i t) <
        pathLoss suburbanChannel (traj₀ t) (Y i t) :=
      pathLoss_strictMono_horizDist suburbanChannel (by simp) (by simp; norm_num)
        (by simp; norm_num) (by simp; norm_num) (by norm_num [x0]) hH hr
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [hD i t])
  have hsum_le :
      (∑ t : Fin 2, ∑ i : Fin 2,
        w i * coverageLevel (pathLoss suburbanChannel) 70 (traj₀ t) (Y i t) (D i t)) ≤
      ∑ t : Fin 2, ∑ i : Fin 2,
        w i * coverageLevel (pathLoss suburbanChannel) 70 x0 (Y i t) (D i t) :=
    Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hcov_le i t
  have hobj_lt : obj traj₀ < obj (fun _ : Fin 2 ↦ x0) := by
    dsimp only [obj]
    rw [discreteObj_eq_sum_coverageLevel (pathLoss suburbanChannel) 0.5 (relocDist x0 x0) w Y hD
        traj₀,
      discreteObj_eq_sum_coverageLevel (pathLoss suburbanChannel) 0.5 (relocDist x0 x0) w Y hD
        (fun _ ↦ x0),
      hreloc_cand]
    linarith
  have himp : s₀.bestObj < obj (movePairCloser s₀.traj 0 1
      (if s₀.iterMod = 100 then s₀.stepSize * 0.5 else s₀.stepSize)) := by
    have hstep : (if s₀.iterMod = 100 then s₀.stepSize * 0.5 else s₀.stepSize) = 20 := by
      simp [s₀, caInit_def]
    have htraj_s₀ : s₀.traj = traj₀ := by rfl
    have hbest_s₀ : s₀.bestObj = obj traj₀ := by rfl
    rw [hstep, htraj_s₀, hbest_s₀, hcand_eq]
    exact hobj_lt
  refine ⟨htrajQ, hYS, hs₁Q, ?_, regStep_noImprove_of_lt obj 100 0.5 0 1 s₀ himp⟩
  dsimp only [s₁]
  rw [regStep_bestObj_of_lt obj 100 0.5 0 1 s₀ himp]
  exact himp

end DiscreteObjectiveRegularization

end Papers.arxiv_2012_04909
