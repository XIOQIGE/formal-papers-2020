module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Xiang, Lei Lei, Symeon Chatzinotas,
   Björn Ottersten, Robert Schober, "Towards Power-Efficient Aerial Communications via Dynamic
   Multi-UAV Cooperation", arXiv:2001.11255 (v1), https://arxiv.org/abs/2001.11255. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2001_11255.SystemModel

/-!
# Joint Trajectory, Cooperation, and Beamforming Optimization Problem (Section III)

This module formalizes Section III (`Problem Formulation`, eq. `(6)`, lines 378–446) of
arXiv:2001.11255v1:

1. **System budgets, weights, QoS, and navigation limits** (`PowerCostParams`, `QoSParams`,
   `NavLimits`): BS and UAV power budgets `P_{BS}^{max}`, `P_l^{max}`, hovering and movement
   constants `c₁, c₂ ≥ 0`, normalized objective weights `α_l ∈ [0, 1]` with
   `α_0 = 1 - ∑_l α_l ∈ [0, 1]`, minimum SINRs `Γ_k^{min} > 0` with target rates
   `R_k^{min} = (1/2) log₂(1 + Γ_k^{min})`, maximum step distance `d^{max}`, minimum UAV
   separation `d^{min}`, and rectangular navigation zone `[d_{Nav}^{min}, d_{Nav}^{max}]`.
2. **Navigation power and weighted sum-power objective** (`prevUavPos`, `navigationPower`,
   `slotWeightedPower`, `totalWeightedPower`):
   `P_{Nav,l,t} = c₁ + c₂ ‖d_{l,t} - d_{l,t-1}‖` and
   `f_0(w, d) = ∑_{t ∈ 𝒯} f_t(w, d)`.
3. **Constraints C1–C9 and joint problem `(6)`** (`SatisfiesC1` .. `SatisfiesC9`,
   `IsJointlyFeasible`, `IsOptimalJointSolution`).
4. **Structural equivalence theorems** (`c4_iff_forall_norm_sq_le`, `c4_iff_coopTopology`,
   `c5_implies_minDataRate`, `c6_implies_minFronthaulRate`):
   - Equivalence of the big-M constraint `C4` with the radiation-pattern coupling constraint
     `(1 - q_{l,k}) ‖w_{l,k,t}‖ = 0` under `C2` and `C3`.
   - Minimum instantaneous data and fronthaul rate guarantees implied by `C5` and `C6`.

## Main declarations

- `Papers.arxiv_2001_11255.PowerCostParams`
- `Papers.arxiv_2001_11255.QoSParams`
- `Papers.arxiv_2001_11255.NavLimits`
- `Papers.arxiv_2001_11255.prevUavPos`
- `Papers.arxiv_2001_11255.navigationPower`
- `Papers.arxiv_2001_11255.slotWeightedPower`
- `Papers.arxiv_2001_11255.totalWeightedPower`
- `Papers.arxiv_2001_11255.SatisfiesC1` .. `Papers.arxiv_2001_11255.SatisfiesC9`
- `Papers.arxiv_2001_11255.IsJointlyFeasible`
- `Papers.arxiv_2001_11255.c4_iff_coopTopology`
- `Papers.arxiv_2001_11255.c5_implies_minDataRate`
- `Papers.arxiv_2001_11255.c6_implies_minFronthaulRate`

## Source correspondence

- `UAV20200130.tex`: Section III (`Problem Formulation`,
  lines 378–446) and eq. `(6)`.
-/

public section

namespace Papers.arxiv_2001_11255

/-- Power budgets, mechanical navigation power coefficients, and objective weights in
eq. `(6)`. -/
@[ext]
structure PowerCostParams (dim : NetworkDimensions) where
  /-- Maximum transmit power budget `P_{BS}^{max} > 0` at the ground BS. -/
  bsMaxPower : ℝ
  /-- Maximum total power budget `P_l^{max} > 0` at UAV `l`. -/
  uavMaxPower : Fin dim.numUavs → ℝ
  /-- Hovering power constant `c₁ ≥ 0`. -/
  hoverPower : ℝ
  /-- Unit-distance repositioning power constant `c₂ ≥ 0`. -/
  movePowerCoeff : ℝ
  /-- Objective weight `α_l ∈ [0, 1]` assigned to UAV `l`. -/
  uavWeight : Fin dim.numUavs → ℝ
  /-- Positivity of `P_{BS}^{max}`. -/
  bsMaxPower_pos : 0 < bsMaxPower
  /-- Positivity of `P_l^{max}`. -/
  uavMaxPower_pos : ∀ l, 0 < uavMaxPower l
  /-- Nonnegativity of `c₁`. -/
  hoverPower_nonneg : 0 ≤ hoverPower
  /-- Nonnegativity of `c₂`. -/
  movePowerCoeff_nonneg : 0 ≤ movePowerCoeff
  /-- Nonnegativity of `α_l`. -/
  uavWeight_nonneg : ∀ l, 0 ≤ uavWeight l
  /-- Total UAV weight satisfies `∑_{l ∈ ℒ} α_l ≤ 1` so `α_0 = 1 - ∑_l α_l ∈ [0, 1]`. -/
  sum_uavWeight_le_one : ∑ l : Fin dim.numUavs, uavWeight l ≤ 1

namespace PowerCostParams

/-- Ground BS objective weight `α_0 = 1 - ∑_{l ∈ ℒ} α_l`. -/
def bsWeight {dim : NetworkDimensions} (cost : PowerCostParams dim) : ℝ :=
  1 - ∑ l : Fin dim.numUavs, cost.uavWeight l

lemma bsWeight_def {dim : NetworkDimensions} (cost : PowerCostParams dim) :
    cost.bsWeight = 1 - ∑ l : Fin dim.numUavs, cost.uavWeight l := by
  unfold bsWeight; rfl

lemma bsWeight_nonneg {dim : NetworkDimensions} (cost : PowerCostParams dim) :
    0 ≤ cost.bsWeight :=
  sub_nonneg.2 cost.sum_uavWeight_le_one

lemma bsWeight_le_one {dim : NetworkDimensions} (cost : PowerCostParams dim) :
    cost.bsWeight ≤ 1 :=
  sub_le_self 1 (Finset.sum_nonneg fun l _ ↦ cost.uavWeight_nonneg l)

lemma uavWeight_le_one {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (l : Fin dim.numUavs) : cost.uavWeight l ≤ 1 :=
  le_trans
    (Finset.single_le_sum (fun i _ ↦ cost.uavWeight_nonneg i) (Finset.mem_univ l))
    cost.sum_uavWeight_le_one

end PowerCostParams

/-- Quality-of-service (QoS) thresholds `Γ_k^{min} > 0` and
`R_k^{min} = (1/2) log₂(1 + Γ_k^{min})`. -/
@[ext]
structure QoSParams (dim : NetworkDimensions) where
  /-- Minimum required downlink SINR `Γ_k^{min} > 0` for user `k`. -/
  minSinr : Fin dim.numUsers → ℝ
  /-- Positivity of `Γ_k^{min}`. -/
  minSinr_pos : ∀ k, 0 < minSinr k

namespace QoSParams

/-- Minimum required data rate `R_k^{min} = (1/2) log₂(1 + Γ_k^{min})` for user `k`. -/
noncomputable def minRate {dim : NetworkDimensions} (qos : QoSParams dim)
    (k : Fin dim.numUsers) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + qos.minSinr k)

lemma minRate_def {dim : NetworkDimensions} (qos : QoSParams dim) (k : Fin dim.numUsers) :
    qos.minRate k = (1 / 2 : ℝ) * Real.logb 2 (1 + qos.minSinr k) := by
  unfold minRate; rfl

lemma minRate_pos {dim : NetworkDimensions} (qos : QoSParams dim) (k : Fin dim.numUsers) :
    0 < qos.minRate k := by
  rw [minRate_def]
  refine mul_pos (by norm_num) ?_
  exact Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (qos.minSinr_pos k))

end QoSParams

/-- Navigation kinematics and spatial box boundaries (`d^{max}`, `d^{min}`, `d_{Nav}^{min}`,
`d_{Nav}^{max}`). -/
@[ext]
structure NavLimits where
  /-- Maximum per-slot flight distance `d^{max} ≥ 0`. -/
  maxStepDist : ℝ
  /-- Minimum safe inter-UAV separation `d^{min} ≥ 0`. -/
  minSepDist : ℝ
  /-- Component-wise lower corner `d_{Nav}^{min} ∈ ℝ³` of the navigation zone. -/
  navMin : EuclideanSpace ℝ (Fin 3)
  /-- Component-wise upper corner `d_{Nav}^{max} ∈ ℝ³` of the navigation zone. -/
  navMax : EuclideanSpace ℝ (Fin 3)
  /-- Nonnegativity of `d^{max}`. -/
  maxStepDist_nonneg : 0 ≤ maxStepDist
  /-- Nonnegativity of `d^{min}`. -/
  minSepDist_nonneg : 0 ≤ minSepDist
  /-- Nonemptiness of the navigation box `d_{Nav}^{min} ⪯ d_{Nav}^{max}`. -/
  navMin_le_navMax : ∀ c : Fin 3, navMin.ofLp c ≤ navMax.ofLp c

/-! ### Navigation Power and Weighted Power Objective -/

/-- Position `d_{l,t-1}` of UAV `l` immediately preceding slot `t`, equal to `d_{l,0}` at the
first slot `0` and `d_{l, s}` at slot `s + 1`. -/
def prevUavPos {dim : NetworkDimensions} (traj : Trajectory dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) : EuclideanSpace ℝ (Fin 3) :=
  Fin.cases (traj.initPos l) (traj.pos l) (Fin.castSucc t)

lemma prevUavPos_def {dim : NetworkDimensions} (traj : Trajectory dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    prevUavPos traj l t = Fin.cases (traj.initPos l) (traj.pos l) (Fin.castSucc t) := by
  unfold prevUavPos; rfl

@[simp]
lemma prevUavPos_zero {dim : NetworkDimensions} (traj : Trajectory dim) (l : Fin dim.numUavs) :
    prevUavPos traj l ⟨0, dim.numSlots_pos⟩ = traj.initPos l := by
  rw [prevUavPos_def]
  rfl

@[simp]
lemma prevUavPos_succ {dim : NetworkDimensions} (traj : Trajectory dim) (l : Fin dim.numUavs)
    (s : ℕ) (hs : s + 1 < dim.numSlots) :
    prevUavPos traj l ⟨s + 1, hs⟩ = traj.pos l ⟨s, Nat.lt_of_succ_lt hs⟩ := by
  rw [prevUavPos_def]
  rfl

/-- Mechanical navigation power `P_{Nav,l,t} = c₁ + c₂ ‖d_{l,t} - d_{l,t-1}‖` of UAV `l` in slot
`t`. -/
noncomputable def navigationPower {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (t : Fin dim.numSlots) : ℝ :=
  cost.hoverPower + cost.movePowerCoeff * ‖traj.pos l t - prevUavPos traj l t‖

lemma navigationPower_def {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    navigationPower cost traj l t =
      cost.hoverPower + cost.movePowerCoeff * ‖traj.pos l t - prevUavPos traj l t‖ := by
  unfold navigationPower; rfl

@[simp]
lemma navigationPower_nonneg {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    0 ≤ navigationPower cost traj l t := by
  rw [navigationPower_def]
  exact add_nonneg cost.hoverPower_nonneg (mul_nonneg cost.movePowerCoeff_nonneg (norm_nonneg _))

/-- Instantaneous weighted sum power `f_t(w, d)` in time slot `t` (eq. `(6)`).
-/
noncomputable def slotWeightedPower {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) (t : Fin dim.numSlots) : ℝ :=
  (∑ l : Fin dim.numUavs,
      cost.uavWeight l *
        ((∑ k : Fin dim.numUsers, ‖pol.dataBeam l k t‖ ^ 2) +
          navigationPower cost traj l t)) +
    cost.bsWeight * ∑ l : Fin dim.numUavs, ‖pol.fronthaulBeam l t‖ ^ 2

lemma slotWeightedPower_def {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) (t : Fin dim.numSlots) :
    slotWeightedPower cost traj pol t =
      (∑ l : Fin dim.numUavs,
          cost.uavWeight l *
            ((∑ k : Fin dim.numUsers, ‖pol.dataBeam l k t‖ ^ 2) +
              navigationPower cost traj l t)) +
        cost.bsWeight * ∑ l : Fin dim.numUavs, ‖pol.fronthaulBeam l t‖ ^ 2 := by
  unfold slotWeightedPower; rfl

lemma slotWeightedPower_nonneg {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) (t : Fin dim.numSlots) :
    0 ≤ slotWeightedPower cost traj pol t := by
  rw [slotWeightedPower_def]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (cost.uavWeight_nonneg l) ?_
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      (navigationPower_nonneg cost traj l t)
  · exact mul_nonneg cost.bsWeight_nonneg (Finset.sum_nonneg fun l _ ↦ sq_nonneg _)

/-- Total block weighted sum power objective `f_0(w, d) = ∑_{t ∈ 𝒯} f_t(w, d)` in
eq. `(6)`. -/
noncomputable def totalWeightedPower {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) : ℝ :=
  ∑ t : Fin dim.numSlots, slotWeightedPower cost traj pol t

lemma totalWeightedPower_def {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim)
    (pol : BeamformingPolicy dim) :
    totalWeightedPower cost traj pol =
      ∑ t : Fin dim.numSlots, slotWeightedPower cost traj pol t := by
  unfold totalWeightedPower; rfl

lemma totalWeightedPower_nonneg {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    0 ≤ totalWeightedPower cost traj pol :=
  Finset.sum_nonneg fun t _ ↦ slotWeightedPower_nonneg cost traj pol t

/-! ### Constraints C1–C9 and Joint Optimization Problem `(6)` -/

/-- Constraint `C1`: `∑_{l ∈ ℒ} ‖w_{F,l,t}‖² ≤ P_{BS}^{max}` for all `t ∈ 𝒯`. -/
def SatisfiesC1 {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (pol : BeamformingPolicy dim) : Prop :=
  ∀ t : Fin dim.numSlots, ∑ l : Fin dim.numUavs, ‖pol.fronthaulBeam l t‖ ^ 2 ≤ cost.bsMaxPower

/-- Constraint `C2`: `∑_{k ∈ 𝒦} ‖w_{l,k,t}‖² + P_{Nav,l,t} ≤ P_l^{max}` for all `l, t`. -/
def SatisfiesC2 {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) : Prop :=
  ∀ l t, (∑ k : Fin dim.numUsers, ‖pol.dataBeam l k t‖ ^ 2) +
    navigationPower cost traj l t ≤ cost.uavMaxPower l

/-- Constraint `C3`: `q_{l,k} ∈ {0, 1}` for all `l, k`. -/
def SatisfiesC3 {dim : NetworkDimensions} (pol : BeamformingPolicy dim) : Prop :=
  IsBinaryCooperation pol

/-- Constraint `C4`: `max_{t ∈ 𝒯} ‖w_{l,k,t}‖² ≤ P_l^{max} q_{l,k}` for all `l, k`. -/
def SatisfiesC4 {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (pol : BeamformingPolicy dim) : Prop :=
  ∀ l k,
    Finset.univ.sup' ⟨⟨0, dim.numSlots_pos⟩, Finset.mem_univ _⟩
      (fun t : Fin dim.numSlots ↦ ‖pol.dataBeam l k t‖ ^ 2) ≤
    cost.uavMaxPower l * pol.coop l k

/-- Constraint `C5`: `Γ_{D,k,t} ≥ Γ_k^{min}` for all `k, t`. -/
def SatisfiesC5 {dim : NetworkDimensions} (ch : ChannelParams dim) (qos : QoSParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) : Prop :=
  ∀ k t, qos.minSinr k ≤ dataSinr ch traj pol k t

/-- Constraint `C6`: `Γ_{F,l,t} ≥ 2^{∑_{k ∈ 𝒦} q_{l,k} R_k^{min}} - 1` for all `l, t`. -/
noncomputable def SatisfiesC6 {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim) : Prop :=
  ∀ l t, (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1 ≤
    fronthaulSinr ch traj pol l t

/-- Constraint `C7`: `‖d_{l,t} - d_{l,t-1}‖ ≤ d^{max}` for all `l, t`. -/
def SatisfiesC7 {dim : NetworkDimensions} (nav : NavLimits) (traj : Trajectory dim) : Prop :=
  ∀ l t, ‖traj.pos l t - prevUavPos traj l t‖ ≤ nav.maxStepDist

/-- Constraint `C8`: `‖d_{l,t} - d_{j,t}‖ ≥ d^{min}` for all `l ≠ j` and `t`. -/
def SatisfiesC8 {dim : NetworkDimensions} (nav : NavLimits) (traj : Trajectory dim) : Prop :=
  ∀ l j t, l ≠ j → nav.minSepDist ≤ ‖traj.pos l t - traj.pos j t‖

/-- Constraint `C9`: `d_{Nav}^{min} ⪯ d_{l,t} ⪯ d_{Nav}^{max}` component-wise for all `l, t`. -/
def SatisfiesC9 {dim : NetworkDimensions} (nav : NavLimits) (traj : Trajectory dim) : Prop :=
  ∀ l t (c : Fin 3), nav.navMin.ofLp c ≤ (traj.pos l t).ofLp c ∧
    (traj.pos l t).ofLp c ≤ nav.navMax.ofLp c

@[simp]
lemma satisfiesC1_iff {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (pol : BeamformingPolicy dim) :
    SatisfiesC1 cost pol ↔
      ∀ t : Fin dim.numSlots,
        ∑ l : Fin dim.numUavs, ‖pol.fronthaulBeam l t‖ ^ 2 ≤ cost.bsMaxPower := by
  unfold SatisfiesC1; rfl

@[simp]
lemma satisfiesC2_iff {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    SatisfiesC2 cost traj pol ↔
      ∀ l t, (∑ k : Fin dim.numUsers, ‖pol.dataBeam l k t‖ ^ 2) +
        navigationPower cost traj l t ≤ cost.uavMaxPower l := by
  unfold SatisfiesC2; rfl

@[simp]
lemma satisfiesC5_iff {dim : NetworkDimensions} (ch : ChannelParams dim) (qos : QoSParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    SatisfiesC5 ch qos traj pol ↔ ∀ k t, qos.minSinr k ≤ dataSinr ch traj pol k t := by
  unfold SatisfiesC5; rfl

@[simp]
lemma satisfiesC6_iff {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    SatisfiesC6 ch qos traj pol ↔
      ∀ l t, (2 : ℝ) ^ (∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k) - 1 ≤
        fronthaulSinr ch traj pol l t := by
  unfold SatisfiesC6; rfl

/-- Joint feasibility predicate for the mixed-integer non-convex problem `(6)`
(`C1` through `C9`). -/
def IsJointlyFeasible {dim : NetworkDimensions} (ch : ChannelParams dim)
    (cost : PowerCostParams dim) (qos : QoSParams dim) (nav : NavLimits)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) : Prop :=
  SatisfiesC1 cost pol ∧
  SatisfiesC2 cost traj pol ∧
  SatisfiesC3 pol ∧
  SatisfiesC4 cost pol ∧
  SatisfiesC5 ch qos traj pol ∧
  SatisfiesC6 ch qos traj pol ∧
  SatisfiesC7 nav traj ∧
  SatisfiesC8 nav traj ∧
  SatisfiesC9 nav traj

@[simp]
lemma satisfiesC3_iff {dim : NetworkDimensions} (pol : BeamformingPolicy dim) :
    SatisfiesC3 pol ↔ IsBinaryCooperation pol := by
  unfold SatisfiesC3; rfl

@[simp]
lemma satisfiesC7_iff {dim : NetworkDimensions} (nav : NavLimits) (traj : Trajectory dim) :
    SatisfiesC7 nav traj ↔ ∀ l t, ‖traj.pos l t - prevUavPos traj l t‖ ≤ nav.maxStepDist := by
  unfold SatisfiesC7; rfl

@[simp]
lemma satisfiesC8_iff {dim : NetworkDimensions} (nav : NavLimits) (traj : Trajectory dim) :
    SatisfiesC8 nav traj ↔ ∀ l j t, l ≠ j → nav.minSepDist ≤ ‖traj.pos l t - traj.pos j t‖ := by
  unfold SatisfiesC8; rfl

@[simp]
lemma satisfiesC9_iff {dim : NetworkDimensions} (nav : NavLimits) (traj : Trajectory dim) :
    SatisfiesC9 nav traj ↔
      ∀ l t (c : Fin 3), nav.navMin.ofLp c ≤ (traj.pos l t).ofLp c ∧
        (traj.pos l t).ofLp c ≤ nav.navMax.ofLp c := by
  unfold SatisfiesC9; rfl

@[simp]
lemma isJointlyFeasible_iff {dim : NetworkDimensions} (ch : ChannelParams dim)
    (cost : PowerCostParams dim) (qos : QoSParams dim) (nav : NavLimits)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    IsJointlyFeasible ch cost qos nav traj pol ↔
      SatisfiesC1 cost pol ∧
      SatisfiesC2 cost traj pol ∧
      SatisfiesC3 pol ∧
      SatisfiesC4 cost pol ∧
      SatisfiesC5 ch qos traj pol ∧
      SatisfiesC6 ch qos traj pol ∧
      SatisfiesC7 nav traj ∧
      SatisfiesC8 nav traj ∧
      SatisfiesC9 nav traj := by
  unfold IsJointlyFeasible; rfl

/-- Global optimality of `(traj*, pol*)` for the joint optimization problem `(6)`.
-/
def IsOptimalJointSolution {dim : NetworkDimensions} (ch : ChannelParams dim)
    (cost : PowerCostParams dim) (qos : QoSParams dim) (nav : NavLimits)
    (trajOpt : Trajectory dim) (polOpt : BeamformingPolicy dim) : Prop :=
  IsJointlyFeasible ch cost qos nav trajOpt polOpt ∧
  ∀ traj pol, IsJointlyFeasible ch cost qos nav traj pol →
    totalWeightedPower cost trajOpt polOpt ≤ totalWeightedPower cost traj pol

/-! ### Structural Equivalence Theorems (Section III) -/

/-- `C4` (`max_{t ∈ 𝒯} ‖w_{l,k,t}‖² ≤ P_l^{max} q_{l,k}`) is equivalent to the per-slot
inequality `∀ l k t, ‖w_{l,k,t}‖² ≤ P_l^{max} q_{l,k}`. -/
theorem c4_iff_forall_norm_sq_le {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (pol : BeamformingPolicy dim) :
    SatisfiesC4 cost pol ↔
      ∀ l k t, ‖pol.dataBeam l k t‖ ^ 2 ≤ cost.uavMaxPower l * pol.coop l k := by
  constructor
  · intro hc4 l k t
    exact le_trans
      (Finset.le_sup' (fun s : Fin dim.numSlots ↦ ‖pol.dataBeam l k s‖ ^ 2) (Finset.mem_univ t))
      (hc4 l k)
  · intro hall l k
    exact Finset.sup'_le _ _ fun t _ ↦ hall l k t

/-- **Big-M equivalence of `C4` and radiation-pattern coupling `(2)`**: Given the per-UAV power
budget `C2` and binary cooperation indicators `C3`, `C4` is equivalent to `SatisfiesCoopTopology`.
-/
theorem c4_iff_coopTopology {dim : NetworkDimensions} (cost : PowerCostParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (hc2 : SatisfiesC2 cost traj pol) (hc3 : SatisfiesC3 pol) :
    SatisfiesC4 cost pol ↔ SatisfiesCoopTopology pol := by
  rw [c4_iff_forall_norm_sq_le, satisfiesCoopTopology_iff_eq_zero pol hc3]
  constructor
  · intro hall l k t h0
    have hle := hall l k t
    rw [h0, mul_zero] at hle
    have hsq : ‖pol.dataBeam l k t‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · intro hzero l k t
    have hbin : ∀ l k, pol.coop l k = 0 ∨ pol.coop l k = 1 :=
      (isBinaryCooperation_iff pol).1 hc3
    rcases hbin l k with h0 | h1
    · rw [hzero l k t h0, norm_zero, sq, mul_zero, h0, mul_zero]
    · rw [h1, mul_one]
      have hterm : ‖pol.dataBeam l k t‖ ^ 2 ≤
          ∑ j : Fin dim.numUsers, ‖pol.dataBeam l j t‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin dim.numUsers ↦ ‖pol.dataBeam l j t‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have hnav : 0 ≤ navigationPower cost traj l t := navigationPower_nonneg cost traj l t
      linarith [hc2 l t]

/-- `C5` implies that every user achieves at least its minimum required data rate `R_k^{min}` in
every time slot (`R_{D,k,t} ≥ R_k^{min}`). -/
theorem c5_implies_minDataRate {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (hc5 : SatisfiesC5 ch qos traj pol) (k : Fin dim.numUsers) (t : Fin dim.numSlots) :
    qos.minRate k ≤ dataRate ch traj pol k t := by
  rw [QoSParams.minRate_def, dataRate_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans (lt_add_of_pos_right 1 (qos.minSinr_pos k)))
    (add_le_add_right (hc5 k t) 1)

/-- `C6` implies the fronthaul achievable rate lower bound
`R_{F,l,t} ≥ (1/2) ∑_{k ∈ 𝒦} q_{l,k} R_k^{min}` in every slot `t`. -/
theorem c6_implies_minFronthaulRate {dim : NetworkDimensions} (ch : ChannelParams dim)
    (qos : QoSParams dim) (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (hc6 : SatisfiesC6 ch qos traj pol) (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    (1 / 2 : ℝ) * ∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k ≤
      fronthaulRate ch traj pol l t := by
  set S : ℝ := ∑ k : Fin dim.numUsers, pol.coop l k * qos.minRate k
  have hpos : 0 < (2 : ℝ) ^ S := Real.rpow_pos_of_pos (by norm_num) S
  have hle : (2 : ℝ) ^ S ≤ 1 + fronthaulSinr ch traj pol l t := by
    linarith [hc6 l t]
  have hlog : S ≤ Real.logb 2 (1 + fronthaulSinr ch traj pol l t) := by
    calc
      S = Real.logb 2 ((2 : ℝ) ^ S) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ ≤ Real.logb 2 (1 + fronthaulSinr ch traj pol l t) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
  rw [fronthaulRate_def]
  linarith

end Papers.arxiv_2001_11255
