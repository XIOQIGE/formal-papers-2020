module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye,
   Steven H. Low, Adam Wierman, "Learning-Based Predictive Control via Real-Time Aggregate
   Flexibility", arXiv:2012.11261 (updated 2022-05-31), https://arxiv.org/abs/2012.11261, DOI:
   https://doi.org/10.1109/TSG.2021.3094719. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11261.Defs
public import Papers.arxiv_2012_11261.ErrataCounterexamples
public import Papers.arxiv_2012_11261.MaxEntropyFeedback
public import Papers.arxiv_2012_11261.Measurability
public import Papers.arxiv_2012_11261.PenalizedControl

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Basic

/-!
# Intended-Domain Joint Non-Vacuity Witness on the Two-Stage Unit-Disk System

Instantiates every main theorem of the formalization jointly on a single non-degenerate
two-stage continuous dynamical control system whose feasible action set is the closed unit disk
`unitDisk2D = {u ∈ ℝ² | u₀² + u₁² ≤ 1}` with quadratic stage costs `c₀(u) = (u - 3/2)²` and
`c₁(u) = (u - 2)²`.

## Main declarations

- `diskDyn`, `diskStateConstraint`, `diskActionConstraint`: Borel dynamical realization of
  `unitDisk2D` (`feasibleSet_diskDyn_eq_unitDisk2D`), instantiating `lemma_measurability`.
- `diskCost`, `diskOpt`: quadratic costs and unique offline optimum `![3/5, 4/5]`
  (`isMinOn_diskCost_unitDisk2D`, `diskOpt_mem_positiveCore`).
- `costToGoReal_diskCost_eq`, `hasDerivAt_costToGoReal_diskCost`: explicit cost-to-go formula
  `f₀(u₁) = (√(1 - u₁²) - 2)²` and derivative `f₀'(3/5) = 9/5`.
- `unitDisk2D_joint_witness`: jointly instantiates `lemma_measurability_timeVarying`,
  `isValidCondDensity_mefDensity`, `lemma_explicit_mef_attains`, `lemma_connection_inf_of_dense`,
  `corollary_feasibility`, and `thm_optimality` with explicit positive tuning parameter
  `b 0 = 48 / 25`.

## Source correspondence

Concrete continuous-action verification for the main results of
`bare_jrnl.tex` (`arXiv:2012.11261`), Sections II, III, and V.
-/

namespace Papers.arxiv_2012_11261

open MeasureTheory Filter Topology

public section

/-! ### Dynamical system realization of the 2D unit disk -/

/-- Cumulative energy-squared transition `x_{t+1} = x_t + u_t²` realizing `unitDisk2D`. -/
def diskDyn : Fin 2 → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  fun _ x u _ ↦ x 0 + u ^ 2

/-- Unfolding lemma for `diskDyn`. -/
theorem diskDyn_def :
    diskDyn = fun (_ : Fin 2) (x : Fin 1 → ℝ) (u : ℝ) (_ : Fin 1) ↦ x 0 + u ^ 2 := by rfl

/-- Time-varying state constraint `x_t ≤ 1` for the unit-disk realization. -/
def diskStateConstraint : Fin 3 → Set (Fin 1 → ℝ) :=
  fun _ ↦ { x | x 0 ≤ 1 }

/-- Unfolding lemma for `diskStateConstraint`. -/
theorem diskStateConstraint_def :
    diskStateConstraint = fun (_ : Fin 3) ↦ { x : Fin 1 → ℝ | x 0 ≤ 1 } := by rfl

/-- Time-varying action constraint `U_t = ℝ` for the unit-disk realization. -/
def diskActionConstraint : Fin 2 → Set ℝ :=
  fun _ ↦ Set.univ

/-- Unfolding lemma for `diskActionConstraint`. -/
theorem diskActionConstraint_def :
    diskActionConstraint = fun (_ : Fin 2) ↦ (Set.univ : Set ℝ) := by rfl

/-- Each stage transition `diskDyn t` is jointly Borel measurable. -/
theorem measurable_diskDyn (t : Fin 2) :
    Measurable fun p : (Fin 1 → ℝ) × ℝ ↦ diskDyn t p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  have hfun : (fun p : (Fin 1 → ℝ) × ℝ ↦ diskDyn t p.1 p.2 0) =
      fun p ↦ p.1 0 + p.2 ^ 2 := funext fun _ ↦ by simp [diskDyn_def]
  change Measurable fun p : (Fin 1 → ℝ) × ℝ ↦ diskDyn t p.1 p.2 0
  rw [hfun]
  exact ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).add (measurable_snd.pow_const 2)

/-- Each state constraint set `diskStateConstraint t` is Borel measurable. -/
theorem measurableSet_diskStateConstraint (t : Fin 3) :
    MeasurableSet (diskStateConstraint t) := by
  rw [diskStateConstraint_def]
  exact measurableSet_le (measurable_pi_apply (0 : Fin 1)) measurable_const

/-- The feasible action trajectory set of `(diskDyn, diskStateConstraint)` equals `unitDisk2D`. -/
theorem feasibleSet_diskDyn_eq_unitDisk2D :
    feasibleSet Set.univ diskDyn 0
      (fun t _ _ ↦ diskStateConstraint t) (fun t _ _ ↦ diskActionConstraint t) = unitDisk2D := by
  ext u
  rw [mem_feasibleSet_iff, mem_unitDisk2D_iff]
  have hstep : ∀ (t : Fin 2) (x : Fin 1 → ℝ) (a : ℝ), diskDyn t x a 0 = x 0 + a ^ 2 :=
    fun _ _ _ ↦ by simp [diskDyn_def]
  have hx0 : stateTraj diskDyn 0 u 0 0 = 0 := by simp [stateTraj_zero]
  have hx1 : stateTraj diskDyn 0 u 1 0 = (u 0) ^ 2 := by
    have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := rfl
    rw [h1, stateTraj_succ, hstep]
    change stateTraj diskDyn 0 u 0 0 + (u 0) ^ 2 = (u 0) ^ 2
    rw [hx0, zero_add]
  have hx2 : stateTraj diskDyn 0 u 2 0 = (u 0) ^ 2 + (u 1) ^ 2 := by
    have h2 : (2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
    rw [h2, stateTraj_succ, hstep]
    change stateTraj diskDyn 0 u 1 0 + (u 1) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2
    rw [hx1]
  constructor
  · rintro ⟨_, hX, _⟩
    have h2 := hX 2
    rw [diskStateConstraint_def] at h2
    simpa [hx2] using h2
  · intro hu
    refine ⟨fun _ ↦ Set.mem_univ _, fun t ↦ ?_, fun _ ↦ by simp [diskActionConstraint_def]⟩
    rw [diskStateConstraint_def]
    fin_cases t
    · change stateTraj diskDyn 0 u 0 0 ≤ 1
      rw [hx0]; norm_num
    · change stateTraj diskDyn 0 u 1 0 ≤ 1
      rw [hx1]; nlinarith [sq_nonneg (u 1)]
    · change stateTraj diskDyn 0 u 2 0 ≤ 1
      rw [hx2]; exact hu

/-! ### Quadratic stage costs, unique offline optimum, and cost-to-go -/

/-- Nonnegative, smooth, strictly convex stage costs `c₀(u) = (u - 3/2)²`, `c₁(u) = (u - 2)²`. -/
noncomputable def diskCost : Fin 2 → ℝ → ℝ :=
  ![fun u ↦ (u - 3 / 2) ^ 2, fun u ↦ (u - 2) ^ 2]

/-- Unfolding lemma for `diskCost`. -/
theorem diskCost_def :
    diskCost = ![fun u ↦ (u - 3 / 2) ^ 2, fun u ↦ (u - 2) ^ 2] := by rfl

@[simp]
theorem diskCost_zero (u : ℝ) : diskCost 0 u = (u - 3 / 2) ^ 2 := by
  simp [diskCost_def]

@[simp]
theorem diskCost_one (u : ℝ) : diskCost 1 u = (u - 2) ^ 2 := by
  simp [diskCost_def]

/-- Unique offline optimal action trajectory `u* = (3/5, 4/5)` on `unitDisk2D`. -/
noncomputable def diskOpt : Fin 2 → ℝ := ![(3 : ℝ) / 5, 4 / 5]

/-- Unfolding lemma for `diskOpt`. -/
theorem diskOpt_def : diskOpt = ![(3 : ℝ) / 5, 4 / 5] := by rfl

@[simp]
theorem diskOpt_zero : diskOpt 0 = 3 / 5 := by simp [diskOpt_def]

@[simp]
theorem diskOpt_one : diskOpt 1 = 4 / 5 := by simp [diskOpt_def]

/-- Every stage cost `diskCost t` is nonnegative on `ℝ`. -/
theorem diskCost_nonneg (t : Fin 2) (u : ℝ) : 0 ≤ diskCost t u := by
  fin_cases t
  · simp [sq_nonneg]
  · simp [sq_nonneg]

/-- Every stage cost `diskCost t` is differentiable on `ℝ`. -/
theorem differentiable_diskCost (t : Fin 2) : Differentiable ℝ (diskCost t) := by
  fin_cases t <;> dsimp
  · have h : diskCost 0 = fun u ↦ (u - 3 / 2) ^ 2 := funext diskCost_zero
    rw [h]; fun_prop
  · have h : diskCost 1 = fun u ↦ (u - 2) ^ 2 := funext diskCost_one
    rw [h]; fun_prop

/-- Every stage cost `diskCost t` is strictly convex on `ℝ`. -/
theorem strictConvexOn_diskCost (t : Fin 2) : StrictConvexOn ℝ Set.univ (diskCost t) := by
  have hquad : ∀ c : ℝ, StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ (u - c) ^ 2) := fun c ↦ by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hpos : 0 < a * b * (x - y) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hne)
    have hid : a * (x - c) ^ 2 + b * (y - c) ^ 2 - (a * x + b * y - c) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have ha' : b = 1 - a := by linarith
      rw [ha']; ring
    simp only [smul_eq_mul]
    linarith
  fin_cases t <;> dsimp
  · have h : diskCost 0 = fun u ↦ (u - 3 / 2) ^ 2 := funext diskCost_zero
    rw [h]; exact hquad (3 / 2)
  · have h : diskCost 1 = fun u ↦ (u - 2) ^ 2 := funext diskCost_one
    rw [h]; exact hquad 2

/-- The offline optimum `diskOpt = ![3/5, 4/5]` belongs to `unitDisk2D`. -/
theorem diskOpt_mem_unitDisk2D : diskOpt ∈ unitDisk2D := by
  rw [mem_unitDisk2D_iff, diskOpt_zero, diskOpt_one]
  norm_num

/-- `diskOpt = ![3/5, 4/5]` is the unique offline minimizer of `diskCost` on `unitDisk2D`. -/
theorem isMinOn_diskCost_unitDisk2D :
    IsMinOn (fun v ↦ ∑ t : Fin 2, diskCost t (v t)) unitDisk2D diskOpt := by
  intro v hv
  rw [mem_unitDisk2D_iff] at hv
  change ∑ t : Fin 2, diskCost t (diskOpt t) ≤ ∑ t : Fin 2, diskCost t (v t)
  simp only [Fin.sum_univ_two, diskCost_zero, diskCost_one, diskOpt_zero, diskOpt_one]
  nlinarith [sq_nonneg (v 0 - 3 / 5), sq_nonneg (v 1 - 4 / 5)]

/-- The positive-section core of `unitDisk2D` contains the open unit disk, hence is dense in
`unitDisk2D`. -/
theorem unitDisk2D_subset_closure_positiveCore :
    unitDisk2D ⊆ closure (positiveCore unitDisk2D) := by
  intro u hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr0, hr1, hrε⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ 1 - r < ε / 2 := by
    refine ⟨max 0 (1 - ε / 4), le_max_left _ _, ?_, ?_⟩
    · exact max_lt zero_lt_one (by linarith)
    · linarith [le_max_right (0 : ℝ) (1 - ε / 4)]
  refine ⟨r • u, ?_, ?_⟩
  · rw [mem_positiveCore_iff]
    rw [mem_unitDisk2D_iff] at hu
    have hr_sq : r ^ 2 < 1 := by nlinarith
    have hru_mem : r • u ∈ unitDisk2D := by
      rw [mem_unitDisk2D_iff, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine ⟨hru_mem, fun t ↦ ?_⟩
    fin_cases t
    · have h0 : volume (subsequentSet unitDisk2D 0 (Nat.zero_le 2)
          (prefixVec 0 (Nat.zero_le 2) (r • u))) = volume unitDisk2D :=
        volume_subsequentSet_zero unitDisk2D _
      rw [h0]
      exact volume_unitDisk2D_pos_ne_top
    · have hpref : prefixVec 1 (by omega) (r • u) = ![r * u 0] := by
        funext i; fin_cases i; simp [prefixVec_apply]
      rw [hpref, volume_subsequentSet_unitDisk2D]
      have hru0_sq : (r * u 0) ^ 2 < 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hpos_val : 0 < 2 * Real.sqrt (1 - (r * u 0) ^ 2) :=
        mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
      exact ⟨ENNReal.ofReal_pos.mpr hpos_val, ENNReal.ofReal_ne_top⟩
  · rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have hui : |u i| ≤ 1 := by
      rw [mem_unitDisk2D_iff] at hu
      fin_cases i <;> dsimp
      · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u 1)], by nlinarith [sq_nonneg (u 1)]⟩
      · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u 0)], by nlinarith [sq_nonneg (u 0)]⟩
    have hsub : u i - r * u i = (1 - r) * u i := by ring
    rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < 1 - r)]
    calc (1 - r) * |u i| ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hui (by linarith)
      _ = 1 - r := mul_one _
      _ < ε := by linarith

/-- The offline optimum `diskOpt = ![3/5, 4/5]` lies in `positiveCore unitDisk2D`. -/
theorem diskOpt_mem_positiveCore : diskOpt ∈ positiveCore unitDisk2D := by
  rw [mem_positiveCore_iff]
  refine ⟨diskOpt_mem_unitDisk2D, fun t ↦ ?_⟩
  fin_cases t
  · rw [volume_subsequentSet_zero]
    exact volume_unitDisk2D_pos_ne_top
  · have hpref : prefixVec 1 (by omega) diskOpt = ![(3 : ℝ) / 5] := by
      funext i; fin_cases i; simp [prefixVec_apply]
    rw [hpref, volume_subsequentSet_unitDisk2D]
    have hpos : 0 < 2 * Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_ne_top⟩

/-- Explicit closed-form optimal future cost-to-go `f₀(u₁) = (√(1 - u₁²) - 2)²` for `|u₁| ≤ 1`. -/
theorem costToGoReal_diskCost_eq {u₁ : ℝ} (hu : |u₁| ≤ 1) :
    costToGoReal diskCost unitDisk2D 0 ![] u₁ = (Real.sqrt (1 - u₁ ^ 2) - 2) ^ 2 := by
  rw [costToGoReal_def]
  have hsnoc : (Fin.snoc (![] : Fin 0 → ℝ) u₁ : Fin 1 → ℝ) = ![u₁] := by
    funext i; fin_cases i; simp
  rw [hsnoc]
  set r := Real.sqrt (1 - u₁ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg u₁]
  have hmem : (![r] : Fin 1 → ℝ) ∈ subsequentSet unitDisk2D 1 (by omega) ![u₁] := by
    rw [subsequentSet_unitDisk2D_of_abs_le hu]
    exact ⟨by simp only [Matrix.cons_val_zero]; linarith, by simp [r]⟩
  have hval : (∑ τ : Fin (2 - (0 + 1)), diskCost ⟨0 + 1 + τ.1, by omega⟩ (![r] τ)) =
      (r - 2) ^ 2 := by
    simp
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨![r], hmem, hval⟩
    rintro _ ⟨v, _, rfl⟩
    exact Finset.sum_nonneg fun τ _ ↦ diskCost_nonneg _ _
  · refine le_csInf ⟨_, ⟨![r], hmem, hval⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ subsequentSet unitDisk2D 1 (by omega) ![u₁] := hv
    rw [subsequentSet_unitDisk2D_of_abs_le hu] at hv'
    change (r - 2) ^ 2 ≤ ∑ τ : Fin 1, diskCost ⟨1 + τ.1, by omega⟩ (v τ)
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
    change (r - 2) ^ 2 ≤ diskCost 1 (v ⟨0, by omega⟩)
    rw [diskCost_one]
    have hv1 : v ⟨0, by omega⟩ ≤ r := hv'.2
    nlinarith

/-- Derivative of the optimal cost-to-go at `u₁ = 3/5`: `f₀'(3/5) = 9/5`. -/
theorem hasDerivAt_costToGoReal_diskCost :
    HasDerivAt (costToGoReal diskCost unitDisk2D 0 ![]) (9 / 5) (3 / 5) := by
  have heq : costToGoReal diskCost unitDisk2D 0 ![] =ᶠ[𝓝 (3 / 5 : ℝ)]
      fun u₁ ↦ (Real.sqrt (1 - u₁ ^ 2) - 2) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (3 / 5 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)]
      with x hx
    exact costToGoReal_diskCost_eq (abs_le.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * (3 / 5 : ℝ)) (3 / 5) := by
    simpa using
      (hasDerivAt_const (3 / 5 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (3 / 5 : ℝ)).fun_pow 2)
  have hpos : (1 - ((3 : ℝ) / 5) ^ 2) ≠ 0 := by norm_num
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((-2 * (3 / 5 : ℝ)) / (2 * Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2))) (3 / 5) :=
    hinner.sqrt hpos
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) - 2)
      ((-2 * (3 / 5 : ℝ)) / (2 * Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2))) (3 / 5) :=
    hsqrt.sub_const 2
  have hpow : HasDerivAt (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2) - 2) ^ 2)
      ((2 : ℝ) * (Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) - 2) ^ (2 - 1) *
        ((-2 * (3 / 5 : ℝ)) / (2 * Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2)))) (3 / 5) := by
    simpa using hsub.fun_pow 2
  have hsqrt_val : Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = 4 / 5 := by
    rw [show (1 - ((3 : ℝ) / 5) ^ 2 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnum : (2 : ℝ) * (Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) - 2) ^ (2 - 1) *
      ((-2 * (3 / 5 : ℝ)) / (2 * Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2))) = 9 / 5 := by
    rw [hsqrt_val]; norm_num
  rwa [hnum] at hpow

/-! ### Joint non-vacuity witness across all main results -/

/-- **Joint intended-domain non-vacuity witness**: the two-stage unit-disk dynamical system with
quadratic costs `diskCost` and offline optimum `diskOpt = ![3/5, 4/5]` simultaneously satisfies
every main theorem (measurability, MEF optimality and capacity attainment, dense penalized
equivalence, PPC feasibility, and exact PPC optimality recovery with explicit tuning parameter
`b 0 = 48 / 25`). -/
theorem unitDisk2D_joint_witness :
    MeasurableSet unitDisk2D ∧
    IsValidCondDensity (Set.Icc (-1 : ℝ) 1) unitDisk2D (mefDensity unitDisk2D) ∧
    (∑ t : Fin 2, condDiffEntropy (mefDensity unitDisk2D) t =
      Real.log (volume.real unitDisk2D)) ∧
    (∀ β : ℝ, 0 < β →
      ⨅ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1),
          penalizedTotalObj diskCost β unitDisk2D u =
        (⨅ u ∈ unitDisk2D, ((∑ t : Fin 2, diskCost t (u t) : ℝ) : EReal)) +
          ((β * Real.log (volume.real unitDisk2D) : ℝ) : EReal)) ∧
    (∃ b : Fin 2 → ℝ,
      (∀ t : Fin 2, 0 < b t) ∧
      b 0 = 48 / 25 ∧
      IsPPCTrajectory Set.univ diskCost b unitDisk2D diskOpt ∧
      (∀ u : Fin 2 → ℝ, IsPPCTrajectory Set.univ diskCost b unitDisk2D u ↔ u = diskOpt) ∧
      (∀ u : Fin 2 → ℝ, IsPPCTrajectory Set.univ diskCost b unitDisk2D u → u ∈ unitDisk2D)) := by
  have hmeas : MeasurableSet unitDisk2D := by
    rw [← feasibleSet_diskDyn_eq_unitDisk2D]
    exact lemma_measurability_timeVarying MeasurableSet.univ measurable_diskDyn
      measurableSet_diskStateConstraint (fun _ ↦ MeasurableSet.univ)
  have hvol := volume_unitDisk2D_pos_ne_top
  have hbox := unitDisk2D_subset_box
  have hU_fin : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hvalid : IsValidCondDensity (Set.Icc (-1 : ℝ) 1) unitDisk2D (mefDensity unitDisk2D) :=
    isValidCondDensity_mefDensity (by omega) hmeas hbox hvol.1 hvol.2
  have hattain : ∑ t : Fin 2, condDiffEntropy (mefDensity unitDisk2D) t =
      Real.log (volume.real unitDisk2D) :=
    lemma_explicit_mef_attains (by omega) hmeas hbox hU_fin hvol.1
  have hconn : ∀ β : ℝ, 0 < β →
      ⨅ u ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1),
          penalizedTotalObj diskCost β unitDisk2D u =
        (⨅ u ∈ unitDisk2D, ((∑ t : Fin 2, diskCost t (u t) : ℝ) : EReal)) +
          ((β * Real.log (volume.real unitDisk2D) : ℝ) : EReal) := fun β hβ ↦
    lemma_connection_inf_of_dense (by omega) hβ hbox unitDisk2D_subset_closure_positiveCore
      (fun t ↦ (differentiable_diskCost t).continuous.continuousOn)
  have hpref0 : prefixVec (0 : Fin 2).1 (0 : Fin 2).2.le diskOpt = ![] := by
    funext i; exact Fin.elim0 i
  have hsnoc0 : ∀ u : ℝ,
      (Fin.snoc (prefixVec (0 : Fin 2).1 (0 : Fin 2).2.le diskOpt) u : Fin 1 → ℝ) = ![u] := by
    intro u; funext i; fin_cases i
    exact snoc_last_eq (prefixVec (0 : Fin 2).1 (0 : Fin 2).2.le diskOpt) u
  have hI0 : { u : ℝ | 0 < volume (subsequentSet unitDisk2D ((0 : Fin 2).1 + 1) (0 : Fin 2).2
        (Fin.snoc (prefixVec (0 : Fin 2).1 (0 : Fin 2).2.le diskOpt) u)) } =
      Set.Ioo (-1 : ℝ) 1 := by
    ext u
    rw [Set.mem_ofPred_eq, hsnoc0 u]
    change 0 < volume (subsequentSet unitDisk2D 1 (by omega) ![u]) ↔ u ∈ Set.Ioo (-1 : ℝ) 1
    rw [volume_subsequentSet_unitDisk2D, ENNReal.ofReal_pos]
    constructor
    · intro hpos
      have hsq : 0 < 1 - u ^ 2 := Real.sqrt_pos.mp (by linarith)
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hu
      exact mul_pos two_pos (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2]))
  have hg_deriv : deriv (negLogSubVol unitDisk2D 0
      (prefixVec (0 : Fin 2).1 (0 : Fin 2).2.le diskOpt)) (3 / 5) = 15 / 16 := by
    rw [hpref0]
    have hd := hasDerivAt_negLogSubVol_unitDisk2D (show (3 / 5 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    rw [hd.deriv]
    norm_num
  have hf_deriv : deriv (costToGoReal diskCost unitDisk2D 0
      (prefixVec (0 : Fin 2).1 (0 : Fin 2).2.le diskOpt)) (3 / 5) = 9 / 5 := by
    rw [hpref0]
    exact hasDerivAt_costToGoReal_diskCost.deriv
  obtain ⟨b, hb_pos, hppc, huniq, hformula⟩ := thm_optimality
    diskOpt_mem_positiveCore isMinOn_diskCost_unitDisk2D convex_unitDisk2D
    differentiable_diskCost strictConvexOn_diskCost
    (fun t hlt u ↦ by
      have ht0 : t = 0 := by ext; omega
      subst ht0
      rw [hsnoc0 u]
      change volume (subsequentSet unitDisk2D 1 (by omega) ![u]) ≠ ⊤
      rw [volume_subsequentSet_unitDisk2D]
      exact ENNReal.ofReal_ne_top)
    (fun t hlt ↦ by
      have ht0 : t = 0 := by ext; omega
      subst ht0
      refine ⟨hI0.symm ▸ isOpen_Ioo, ?_, ?_⟩
      · rw [hI0, hpref0]; exact differentiableOn_negLogSubVol_unitDisk2D
      · rw [hI0, hpref0]; exact strictConvexOn_negLogSubVol_unitDisk2D)
    (fun t hlt ↦ by
      have ht0 : t = 0 := by ext; omega
      subst ht0
      rw [hpref0, diskOpt_zero]
      exact hasDerivAt_costToGoReal_diskCost.differentiableAt)
    (fun t hlt ↦ by
      have ht0 : t = 0 := by ext; omega
      subst ht0
      left
      rw [diskOpt_zero, hf_deriv, hg_deriv]
      norm_num)
  have hb0 : b 0 = 48 / 25 := by
    have h0 := hformula 0 (by omega) (by rw [diskOpt_zero, hg_deriv]; norm_num)
    rw [diskOpt_zero, hf_deriv, hg_deriv] at h0
    linarith
  have hfeas : ∀ u : Fin 2 → ℝ, IsPPCTrajectory Set.univ diskCost b unitDisk2D u →
      u ∈ unitDisk2D := fun u hu ↦
    corollary_feasibility hmeas (fun _ _ _ _ ↦ Set.mem_univ _) hvol.1 hvol.2 hb_pos hu
  exact ⟨hmeas, hvalid, hattain, hconn, b, hb_pos, hb0, hppc, huniq, hfeas⟩

end

end Papers.arxiv_2012_11261
