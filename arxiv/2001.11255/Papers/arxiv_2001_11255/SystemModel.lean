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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# System Model for Dynamic Multi-UAV Cooperative Downlink Communications

This module formalizes Section II (`System Model`, subsections II-A, II-B, and II-C) of
arXiv:2001.11255v1:

1. **Network dimensions and channel parameters** (`NetworkDimensions`, `ChannelParams`): `L` UAVs
   each equipped with `M` antennas, `K` single-antenna ground users, a ground base station (BS)
   with `N` antennas (`1 ≤ L ≤ N`, `1 ≤ K ≤ L * M`), and a block of `T` time slots (`1 ≤ T`).
2. **Channel modeling** (`ueDistance`, `bsDistance`, `uavChannelVec`, `fronthaulChannelMat`,
   `IsRankOneLoSChannel`): 3D Euclidean distances, path-loss and multipath fading vectors
   `h_{l,k,t} = √(A_{l,k} d_{l,k,t}^{-α_{l,k}}) g_{l,k}`, and low-rank LoS fronthaul matrices
   `H_{F,l,t} = √(A_{F,l} d_{F,l,t}^{-α_{F,l}}) G_{F,l}`.
3. **Dynamic UAV cooperation and signal models** (`IsBinaryCooperation`, `cooperatingUavs`,
   `SatisfiesCoopTopology`, `receivedUserSignal`, `receivedFronthaulSignal`): binary cooperation
   variables `q_{l,k} ∈ {0, 1}`, the radiation-pattern coupling constraint
   `(1 - q_{l,k}) ‖w_{l,k,t}‖ = 0`, and baseband received signals.
4. **Achievable SINRs and data rates** (`fronthaulSinr`, `fronthaulRate`, `dataSinr`, `dataRate`,
   `SatisfiesFronthaulCapacity`): half-duplex time-slotted achievable rates
   `(1/2) log₂(1 + Γ)` and fronthaul sum-rate capacity condition.

## Main declarations

- `Papers.arxiv_2001_11255.NetworkDimensions`
- `Papers.arxiv_2001_11255.ChannelParams`
- `Papers.arxiv_2001_11255.Trajectory`
- `Papers.arxiv_2001_11255.BeamformingPolicy`
- `Papers.arxiv_2001_11255.ueDistance`
- `Papers.arxiv_2001_11255.bsDistance`
- `Papers.arxiv_2001_11255.uavChannelVec`
- `Papers.arxiv_2001_11255.fronthaulChannelMat`
- `Papers.arxiv_2001_11255.SatisfiesCoopTopology`
- `Papers.arxiv_2001_11255.fronthaulSinr`
- `Papers.arxiv_2001_11255.fronthaulRate`
- `Papers.arxiv_2001_11255.dataSinr`
- `Papers.arxiv_2001_11255.dataRate`

## Source correspondence

- `UAV20200130.tex`: Section II (`System Model`, lines 204–375),
  equations `(1)`–`(5)`.
-/

public section

namespace Papers.arxiv_2001_11255

open scoped InnerProductSpace Matrix

/-- Network dimensions for the multi-UAV cooperative downlink system: `L` UAVs with `M`
antennas each, `K` single-antenna users, a ground BS with `N` antennas, and `T` time slots,
satisfying the feasibility dimension conditions `1 ≤ L`, `1 ≤ K`, `1 ≤ M`, `1 ≤ T`, `L ≤ N`,
and `K ≤ L * M`. -/
@[ext]
structure NetworkDimensions where
  /-- Number of UAVs `L`. -/
  numUavs : ℕ
  /-- Number of ground users `K`. -/
  numUsers : ℕ
  /-- Number of antennas `N` at the ground base station. -/
  bsAntennas : ℕ
  /-- Number of antennas `M` on each UAV. -/
  uavAntennas : ℕ
  /-- Number of time slots `T` in a block. -/
  numSlots : ℕ
  /-- At least one UAV is deployed. -/
  numUavs_pos : 0 < numUavs
  /-- At least one user is served. -/
  numUsers_pos : 0 < numUsers
  /-- Each UAV has at least one antenna. -/
  uavAntennas_pos : 0 < uavAntennas
  /-- At least one time slot is considered. -/
  numSlots_pos : 0 < numSlots
  /-- Ground BS antenna count satisfies `N ≥ L`. -/
  bsAntennas_ge_numUavs : numUavs ≤ bsAntennas
  /-- Total aerial antenna count satisfies `L * M ≥ K`. -/
  totalUavAntennas_ge_numUsers : numUsers ≤ numUavs * uavAntennas

namespace NetworkDimensions

/-- The ground BS has at least one antenna (`N ≥ 1`). -/
lemma bsAntennas_pos (dim : NetworkDimensions) : 0 < dim.bsAntennas :=
  lt_of_lt_of_le dim.numUavs_pos dim.bsAntennas_ge_numUavs

end NetworkDimensions

/-- Channel parameters, fixed ground coordinates, and receiver noise variances for a block of
`T` time slots (Section II-A and II-C). -/
@[ext]
structure ChannelParams (dim : NetworkDimensions) where
  /-- Fixed 3D position `d_k^{UE} ∈ ℝ³` of user `k`. -/
  uePos : Fin dim.numUsers → EuclideanSpace ℝ (Fin 3)
  /-- Fixed 3D position `d^{BS} ∈ ℝ³` of the ground base station. -/
  bsPos : EuclideanSpace ℝ (Fin 3)
  /-- Path-loss antenna-gain constant `A_{l,k} > 0` for UAV `l` to user `k`. -/
  dataGain : Fin dim.numUavs → Fin dim.numUsers → ℝ
  /-- Path-loss exponent `α_{l,k} > 0` for UAV `l` to user `k`. -/
  dataExponent : Fin dim.numUavs → Fin dim.numUsers → ℝ
  /-- Small-scale fading vector `g_{l,k} ∈ ℂ^M` for UAV `l` to user `k`. -/
  dataFading : Fin dim.numUavs → Fin dim.numUsers → EuclideanSpace ℂ (Fin dim.uavAntennas)
  /-- Path-loss antenna-gain constant `A_{F,l} > 0` for the ground BS to UAV `l`. -/
  fronthaulGain : Fin dim.numUavs → ℝ
  /-- Path-loss exponent `α_{F,l} > 0` for the ground BS to UAV `l`. -/
  fronthaulExponent : Fin dim.numUavs → ℝ
  /-- Small-scale fronthaul channel matrix `G_{F,l} ∈ ℂ^{N × M}` for the ground BS to UAV `l`. -/
  fronthaulFading : Fin dim.numUavs → Matrix (Fin dim.bsAntennas) (Fin dim.uavAntennas) ℂ
  /-- AWGN variance `σ_k² > 0` at user `k`. -/
  userNoiseVar : Fin dim.numUsers → ℝ
  /-- AWGN variance `σ_{F,l}² > 0` at UAV `l`. -/
  fronthaulNoiseVar : Fin dim.numUavs → ℝ
  /-- Positivity of `A_{l,k}`. -/
  dataGain_pos : ∀ l k, 0 < dataGain l k
  /-- Positivity of `α_{l,k}`. -/
  dataExponent_pos : ∀ l k, 0 < dataExponent l k
  /-- Positivity of `A_{F,l}`. -/
  fronthaulGain_pos : ∀ l, 0 < fronthaulGain l
  /-- Positivity of `α_{F,l}`. -/
  fronthaulExponent_pos : ∀ l, 0 < fronthaulExponent l
  /-- Positivity of `σ_k²`. -/
  userNoiseVar_pos : ∀ k, 0 < userNoiseVar k
  /-- Positivity of `σ_{F,l}²`. -/
  fronthaulNoiseVar_pos : ∀ l, 0 < fronthaulNoiseVar l

/-- Trajectory `d = (d_{l,t})` of all `L` UAVs across `T` time slots, together with initial
positions `d_{l,0} ∈ ℝ³`. -/
@[ext]
structure Trajectory (dim : NetworkDimensions) where
  /-- Initial 3D position `d_{l,0} ∈ ℝ³` of UAV `l`. -/
  initPos : Fin dim.numUavs → EuclideanSpace ℝ (Fin 3)
  /-- 3D position `d_{l,t} ∈ ℝ³` of UAV `l` in time slot `t`. -/
  pos : Fin dim.numUavs → Fin dim.numSlots → EuclideanSpace ℝ (Fin 3)

/-- Cooperative beamforming and association policy `(w_{l,k,t}, w_{F,l,t}, q_{l,k})`. -/
@[ext]
structure BeamformingPolicy (dim : NetworkDimensions) where
  /-- Data transmit beamforming vector `w_{l,k,t} ∈ ℂ^M` at UAV `l` for user `k` at slot `t`. -/
  dataBeam :
    Fin dim.numUavs → Fin dim.numUsers → Fin dim.numSlots → EuclideanSpace ℂ (Fin dim.uavAntennas)
  /-- Fronthaul transmit beamforming vector `w_{F,l,t} ∈ ℂ^N` at the ground BS for UAV `l`
  at slot `t`. -/
  fronthaulBeam :
    Fin dim.numUavs → Fin dim.numSlots → EuclideanSpace ℂ (Fin dim.bsAntennas)
  /-- Cooperation decision variable `q_{l,k}` (`1` if UAV `l` serves user `k`, `0` otherwise). -/
  coop : Fin dim.numUavs → Fin dim.numUsers → ℝ

/-! ### Section II-A: Channel Modeling -/

/-- Euclidean distance `d_{l,k,t} = ‖d_{l,t} - d_k^{UE}‖` between UAV `l` and user `k` at slot `t`.
-/
noncomputable def ueDistance {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (k : Fin dim.numUsers)
    (t : Fin dim.numSlots) : ℝ :=
  ‖traj.pos l t - ch.uePos k‖

lemma ueDistance_def {dim : NetworkDimensions} (ch : ChannelParams dim) (traj : Trajectory dim)
    (l : Fin dim.numUavs) (k : Fin dim.numUsers) (t : Fin dim.numSlots) :
    ueDistance ch traj l k t = ‖traj.pos l t - ch.uePos k‖ := by
  unfold ueDistance; rfl

@[simp]
lemma ueDistance_nonneg {dim : NetworkDimensions} (ch : ChannelParams dim) (traj : Trajectory dim)
    (l : Fin dim.numUavs) (k : Fin dim.numUsers) (t : Fin dim.numSlots) :
    0 ≤ ueDistance ch traj l k t :=
  norm_nonneg _

/-- Euclidean distance `d_{F,l,t} = ‖d_{l,t} - d^{BS}‖` between UAV `l` and the ground BS at slot
`t`. -/
noncomputable def bsDistance {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (t : Fin dim.numSlots) : ℝ :=
  ‖traj.pos l t - ch.bsPos‖

lemma bsDistance_def {dim : NetworkDimensions} (ch : ChannelParams dim) (traj : Trajectory dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    bsDistance ch traj l t = ‖traj.pos l t - ch.bsPos‖ := by
  unfold bsDistance; rfl

@[simp]
lemma bsDistance_nonneg {dim : NetworkDimensions} (ch : ChannelParams dim) (traj : Trajectory dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    0 ≤ bsDistance ch traj l t :=
  norm_nonneg _

/-- UAV-to-user channel vector
`h_{l,k,t} = √(A_{l,k} d_{l,k,t}^{-α_{l,k}}) g_{l,k} ∈ ℂ^M`. -/
noncomputable def uavChannelVec {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (k : Fin dim.numUsers)
    (t : Fin dim.numSlots) : EuclideanSpace ℂ (Fin dim.uavAntennas) :=
  (Real.sqrt (ch.dataGain l k * ueDistance ch traj l k t ^ (-ch.dataExponent l k)) : ℂ) •
    ch.dataFading l k

lemma uavChannelVec_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (k : Fin dim.numUsers)
    (t : Fin dim.numSlots) :
    uavChannelVec ch traj l k t =
      (Real.sqrt (ch.dataGain l k * ueDistance ch traj l k t ^ (-ch.dataExponent l k)) : ℂ) •
        ch.dataFading l k := by
  unfold uavChannelVec; rfl

/-- Ground-BS-to-UAV fronthaul channel matrix
`H_{F,l,t} = √(A_{F,l} d_{F,l,t}^{-α_{F,l}}) G_{F,l} ∈ ℂ^{N × M}`. -/
noncomputable def fronthaulChannelMat {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    Matrix (Fin dim.bsAntennas) (Fin dim.uavAntennas) ℂ :=
  (Real.sqrt (ch.fronthaulGain l * bsDistance ch traj l t ^ (-ch.fronthaulExponent l)) : ℂ) •
    ch.fronthaulFading l

lemma fronthaulChannelMat_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    fronthaulChannelMat ch traj l t =
      (Real.sqrt (ch.fronthaulGain l * bsDistance ch traj l t ^ (-ch.fronthaulExponent l)) : ℂ) •
        ch.fronthaulFading l := by
  unfold fronthaulChannelMat; rfl

/-- Rank-one LoS fronthaul channel gain approximation
`G_{F,l} = g_{F,l}^{tx} (g_{F,l}^{rx})^H`. -/
def IsRankOneLoSChannel {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) : Prop :=
  ∃ (gtx : Fin N → ℂ) (grx : Fin M → ℂ), G = Matrix.vecMulVec gtx (star grx)

lemma IsRankOneLoSChannel.rank_le_one {N M : ℕ} {G : Matrix (Fin N) (Fin M) ℂ}
    (hG : IsRankOneLoSChannel G) : G.rank ≤ 1 := by
  rcases hG with ⟨gtx, grx, rfl⟩
  exact Matrix.rank_vecMulVec_le gtx (star grx)

/-! ### Section II-B: Dynamic UAV Cooperation for Data Transmission -/

/-- Binary constraint `q_{l,k} ∈ {0, 1}` on the cooperation indicators. -/
def IsBinaryCooperation {dim : NetworkDimensions} (pol : BeamformingPolicy dim) : Prop :=
  ∀ l k, pol.coop l k = 0 ∨ pol.coop l k = 1

@[simp]
lemma isBinaryCooperation_iff {dim : NetworkDimensions} (pol : BeamformingPolicy dim) :
    IsBinaryCooperation pol ↔ ∀ l k, pol.coop l k = 0 ∨ pol.coop l k = 1 := by
  unfold IsBinaryCooperation; rfl

/-- Cooperating UAV index set `ℒ_k = {l | q_{l,k} = 1}` serving user `k`. -/
noncomputable def cooperatingUavs {dim : NetworkDimensions} (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) : Finset (Fin dim.numUavs) :=
  Finset.univ.filter fun l ↦ pol.coop l k = 1

@[simp]
lemma mem_cooperatingUavs_iff {dim : NetworkDimensions} (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (l : Fin dim.numUavs) :
    l ∈ cooperatingUavs pol k ↔ pol.coop l k = 1 := by
  simp [cooperatingUavs]

/-- Radiation-pattern coupling constraint `(1 - q_{l,k}) ‖w_{l,k,t}‖ = 0` for all `l, k, t`
(equation `(2)` in the paper). -/
def SatisfiesCoopTopology {dim : NetworkDimensions} (pol : BeamformingPolicy dim) : Prop :=
  ∀ l k t, (1 - pol.coop l k) * ‖pol.dataBeam l k t‖ = 0

/-- Under binary `q_{l,k} ∈ {0, 1}`, the radiation-pattern coupling constraint `(2)` holds iff
`q_{l,k} = 0` forces `w_{l,k,t} = 0`. -/
theorem satisfiesCoopTopology_iff_eq_zero {dim : NetworkDimensions} (pol : BeamformingPolicy dim)
    (hq : IsBinaryCooperation pol) :
    SatisfiesCoopTopology pol ↔ ∀ l k t, pol.coop l k = 0 → pol.dataBeam l k t = 0 := by
  constructor
  · intro htop l k t h0
    have h := htop l k t
    rw [h0, sub_zero, one_mul, norm_eq_zero] at h
    exact h
  · intro hzero l k t
    rcases hq l k with h0 | h1
    · rw [hzero l k t h0, norm_zero, mul_zero]
    · rw [h1, sub_self, zero_mul]

/-- Baseband data signal `y_{k,t}` received at user `k` in slot `t` (equation `(1)`). -/
noncomputable def receivedUserSignal {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (sym : Fin dim.numUsers → ℂ) (noise : ℂ)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots) : ℂ :=
  (∑ l : Fin dim.numUavs,
      ⟪uavChannelVec ch traj l k t, ∑ j : Fin dim.numUsers, sym j • pol.dataBeam l j t⟫_ℂ) +
    noise

/-- Baseband fronthaul signal `y_{F,l,t}` received at UAV `l` in slot `t` (equation `(3)`). -/
noncomputable def receivedFronthaulSignal {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (symF : Fin dim.numUavs → ℂ) (noiseF : EuclideanSpace ℂ (Fin dim.uavAntennas))
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) : EuclideanSpace ℂ (Fin dim.uavAntennas) :=
  WithLp.toLp 2
    ((fronthaulChannelMat ch traj l t)ᴴ *ᵥ
      (∑ j : Fin dim.numUavs, symF j • (pol.fronthaulBeam j t).ofLp)) + noiseF

/-! ### Section II-C: Achievable SINRs and Data Rates -/

/-- Effective fronthaul channel gain `A_{F,l} ‖G_{F,l}^H w_{F,j,t}‖² / d_{F,l,t}^{α_{F,l}}`. -/
noncomputable def fronthaulLinkPower {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l j : Fin dim.numUavs) (t : Fin dim.numSlots) : ℝ :=
  ch.fronthaulGain l *
      ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 /
    bsDistance ch traj l t ^ ch.fronthaulExponent l

lemma fronthaulLinkPower_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l j : Fin dim.numUavs) (t : Fin dim.numSlots) :
    fronthaulLinkPower ch traj pol l j t =
      ch.fronthaulGain l *
          ‖WithLp.toLp 2 ((ch.fronthaulFading l)ᴴ *ᵥ (pol.fronthaulBeam j t).ofLp)‖ ^ 2 /
        bsDistance ch traj l t ^ ch.fronthaulExponent l := by
  unfold fronthaulLinkPower; rfl

lemma fronthaulLinkPower_nonneg {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l j : Fin dim.numUavs) (t : Fin dim.numSlots) :
    0 ≤ fronthaulLinkPower ch traj pol l j t := by
  unfold fronthaulLinkPower
  exact div_nonneg (mul_nonneg (ch.fronthaulGain_pos l).le (sq_nonneg _))
    (Real.rpow_nonneg (bsDistance_nonneg ch traj l t) _)

/-- Wireless fronthaul SINR `Γ_{F,l,t}` at UAV `l` in slot `t` (equation `(4)`). -/
noncomputable def fronthaulSinr {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) : ℝ :=
  fronthaulLinkPower ch traj pol l l t /
    (ch.fronthaulNoiseVar l +
      ∑ j ∈ Finset.univ.erase l, fronthaulLinkPower ch traj pol l j t)

lemma fronthaulSinr_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    fronthaulSinr ch traj pol l t =
      fronthaulLinkPower ch traj pol l l t /
        (ch.fronthaulNoiseVar l +
          ∑ j ∈ Finset.univ.erase l, fronthaulLinkPower ch traj pol l j t) := by
  unfold fronthaulSinr; rfl

lemma fronthaulSinr_nonneg {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    0 ≤ fronthaulSinr ch traj pol l t := by
  rw [fronthaulSinr_def]
  refine div_nonneg (fronthaulLinkPower_nonneg ch traj pol l l t) ?_
  exact add_nonneg (ch.fronthaulNoiseVar_pos l).le
    (Finset.sum_nonneg fun j _ ↦ fronthaulLinkPower_nonneg ch traj pol l j t)

/-- Achievable fronthaul rate `R_{F,l,t} = (1/2) log₂(1 + Γ_{F,l,t})` at UAV `l` in slot `t`. -/
noncomputable def fronthaulRate {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + fronthaulSinr ch traj pol l t)

lemma fronthaulRate_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (t : Fin dim.numSlots) :
    fronthaulRate ch traj pol l t =
      (1 / 2 : ℝ) * Real.logb 2 (1 + fronthaulSinr ch traj pol l t) := by
  unfold fronthaulRate; rfl

/-- Effective data-link received power `A_{l,k} |g_{l,k}^H w_{l,j,t}|² / d_{l,k,t}^{α_{l,k}}`. -/
noncomputable def dataLinkPower {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (k j : Fin dim.numUsers) (t : Fin dim.numSlots) : ℝ :=
  ch.dataGain l k * ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2 /
    ueDistance ch traj l k t ^ ch.dataExponent l k

lemma dataLinkPower_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (k j : Fin dim.numUsers) (t : Fin dim.numSlots) :
    dataLinkPower ch traj pol l k j t =
      ch.dataGain l k * ‖⟪ch.dataFading l k, pol.dataBeam l j t⟫_ℂ‖ ^ 2 /
        ueDistance ch traj l k t ^ ch.dataExponent l k := by
  unfold dataLinkPower; rfl

lemma dataLinkPower_nonneg {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (l : Fin dim.numUavs) (k j : Fin dim.numUsers) (t : Fin dim.numSlots) :
    0 ≤ dataLinkPower ch traj pol l k j t := by
  unfold dataLinkPower
  exact div_nonneg (mul_nonneg (ch.dataGain_pos l k).le (sq_nonneg _))
    (Real.rpow_nonneg (ueDistance_nonneg ch traj l k t) _)

/-- Downlink data SINR `Γ_{D,k,t}` at user `k` in slot `t` (equation `(5)`). -/
noncomputable def dataSinr {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots) : ℝ :=
  (∑ l : Fin dim.numUavs, dataLinkPower ch traj pol l k k t) /
    (ch.userNoiseVar k +
      ∑ l : Fin dim.numUavs, ∑ j ∈ Finset.univ.erase k, dataLinkPower ch traj pol l k j t)

lemma dataSinr_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots) :
    dataSinr ch traj pol k t =
      (∑ l : Fin dim.numUavs, dataLinkPower ch traj pol l k k t) /
        (ch.userNoiseVar k +
          ∑ l : Fin dim.numUavs, ∑ j ∈ Finset.univ.erase k, dataLinkPower ch traj pol l k j t) := by
  unfold dataSinr; rfl

lemma dataSinr_nonneg {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots) :
    0 ≤ dataSinr ch traj pol k t := by
  rw [dataSinr_def]
  refine div_nonneg (Finset.sum_nonneg fun l _ ↦ dataLinkPower_nonneg ch traj pol l k k t) ?_
  refine add_nonneg (ch.userNoiseVar_pos k).le (Finset.sum_nonneg fun l _ ↦ ?_)
  exact Finset.sum_nonneg fun j _ ↦ dataLinkPower_nonneg ch traj pol l k j t

/-- Achievable downlink data rate `R_{D,k,t} = (1/2) log₂(1 + Γ_{D,k,t})` at user `k` in slot `t`.
-/
noncomputable def dataRate {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + dataSinr ch traj pol k t)

lemma dataRate_def {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim)
    (k : Fin dim.numUsers) (t : Fin dim.numSlots) :
    dataRate ch traj pol k t =
      (1 / 2 : ℝ) * Real.logb 2 (1 + dataSinr ch traj pol k t) := by
  unfold dataRate; rfl

/-- Fronthaul rate sufficiency condition `R_{F,l,t} ≥ ∑_{k ∈ 𝒦} q_{l,k} R_{D,k,t}` for all
`l, t`. -/
def SatisfiesFronthaulCapacity {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) : Prop :=
  ∀ l t, ∑ k : Fin dim.numUsers, pol.coop l k * dataRate ch traj pol k t ≤
    fronthaulRate ch traj pol l t

lemma satisfiesFronthaulCapacity_iff {dim : NetworkDimensions} (ch : ChannelParams dim)
    (traj : Trajectory dim) (pol : BeamformingPolicy dim) :
    SatisfiesFronthaulCapacity ch traj pol ↔
      ∀ l t, ∑ k : Fin dim.numUsers, pol.coop l k * dataRate ch traj pol k t ≤
        fronthaulRate ch traj pol l t := by
  unfold SatisfiesFronthaulCapacity; rfl

end Papers.arxiv_2001_11255
