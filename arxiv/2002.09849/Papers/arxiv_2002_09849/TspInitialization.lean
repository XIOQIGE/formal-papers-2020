module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09849.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Antenna UAV Data Harvesting: TSP and TSPN Trajectory Initialization

Formalization of Section IV-A (`paper.tex:580–597`) of *Multi-Antenna UAV Data Harvesting: Joint
Trajectory and Communication Optimization* by Jingwei Zhang, Yong Zeng, and Rui Zhang
(`arXiv:2002.09849v1`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Case 1 (`T ≥ T_tsp`, Section IV-A1, lines 587–590)**:
  - `tspPathDist`, `norm_sub_le_tspPathDist`: Euclidean tour length visiting `Ω` hovering locations
    in permutation order `π` from `q_I` to `q_F` and triangle-inequality lower bound.
  - `exists_optimal_tspPerm`, `optimalTspPerm`, `minTspTime`: existence and optimality of the
    minimum-flying-time permutation `π*` and `T_tsp = L_tsp / v_h`.
  - `propHoverTime`, `tspTransitSlots`, `tspInitialTrajectory`, `tspInitialTrajectory_feasible`,
    `tspInitialTrajectory_visits_hover`: proportional remaining-time allocation and speed/endpoint-
    feasible initial trajectory visiting all hovering locations.
- **Case 2 (`T < T_tsp`, Section IV-A2, lines 591–596)**:
  - `IsTSPNFeasible`, `isTSPNFeasible_mono`, `maxEndpointHoverDist`,
    `exists_tspn_feasible_of_endpoint_feasible`: traveling salesman problem with neighborhoods
    (TSPN) disk-reachability feasibility and constructive feasibility bound.
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

/-- Total Euclidean path length for visiting `Ω` hovering locations `qHover` in permutation order
`π`, starting at `qI` and terminating at `qF` (Section IV-A, lines 583–585). -/
noncomputable def tspPathDist {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (π : Equiv.Perm (Fin Ω)) : ℝ :=
  if h : Ω = 0 then ‖qF - qI‖
  else
    ‖qHover (π ⟨0, Nat.pos_of_ne_zero h⟩) - qI‖ +
      (∑ i : Fin (Ω - 1),
        ‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖) +
      ‖qF - qHover (π ⟨Ω - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩)‖

theorem tspPathDist_def {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (π : Equiv.Perm (Fin Ω)) :
    tspPathDist qI qF qHover π = if h : Ω = 0 then ‖qF - qI‖ else
      ‖qHover (π ⟨0, Nat.pos_of_ne_zero h⟩) - qI‖ +
        (∑ i : Fin (Ω - 1),
          ‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖) +
        ‖qF - qHover (π ⟨Ω - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩)‖ := by rfl

@[simp, grind =]
theorem tspPathDist_zero (qI qF : PlanePos) (qHover : Fin 0 → PlanePos)
    (π : Equiv.Perm (Fin 0)) : tspPathDist qI qF qHover π = ‖qF - qI‖ := by simp [tspPathDist_def]

theorem tspPathDist_of_pos {Ω : ℕ} (hΩ : 0 < Ω) (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (π : Equiv.Perm (Fin Ω)) :
    tspPathDist qI qF qHover π =
      ‖qHover (π ⟨0, hΩ⟩) - qI‖ +
        (∑ i : Fin (Ω - 1),
          ‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖) +
        ‖qF - qHover (π ⟨Ω - 1, Nat.sub_lt hΩ Nat.one_pos⟩)‖ := by
  rw [tspPathDist_def, dite_eq_right_of_eq_false (eq_false hΩ.ne')]

/-- Nonnegativity of the TSP path length `tspPathDist`. -/
theorem tspPathDist_nonneg {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (π : Equiv.Perm (Fin Ω)) : 0 ≤ tspPathDist qI qF qHover π := by
  rcases Nat.eq_zero_or_pos Ω with rfl | hpos
  · simp [tspPathDist_zero]
  · rw [tspPathDist_of_pos hpos]
    have hsum : 0 ≤ ∑ i : Fin (Ω - 1),
        ‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [norm_nonneg (qHover (π ⟨0, hpos⟩) - qI),
      norm_nonneg (qF - qHover (π ⟨Ω - 1, Nat.sub_lt hpos Nat.one_pos⟩))]

private theorem norm_sub_le_sum_steps (f : ℕ → PlanePos) :
    ∀ m : ℕ, ‖f m - f 0‖ ≤ ∑ i ∈ Finset.range m, ‖f (i + 1) - f i‖
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ]
      have htri : ‖f (m + 1) - f 0‖ ≤ ‖f (m + 1) - f m‖ + ‖f m - f 0‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (f (m + 1) - f m) (f m - f 0)
      linarith [norm_sub_le_sum_steps f m]

/-- Triangle-inequality lower bound: any TSP tour visiting `qHover` is at least as long as the
direct endpoint separation `‖qF - qI‖`. -/
theorem norm_sub_le_tspPathDist {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (π : Equiv.Perm (Fin Ω)) : ‖qF - qI‖ ≤ tspPathDist qI qF qHover π := by
  rcases Nat.eq_zero_or_pos Ω with rfl | hpos
  · simp [tspPathDist_zero]
  · rw [tspPathDist_of_pos hpos]
    let f : ℕ → PlanePos := fun k ↦ if hk : k < Ω then qHover (π ⟨k, hk⟩) else qF
    have hsteps := norm_sub_le_sum_steps f (Ω - 1)
    rw [show f 0 = qHover (π ⟨0, hpos⟩) by simp [f, hpos],
      show f (Ω - 1) = qHover (π ⟨Ω - 1, Nat.sub_lt hpos Nat.one_pos⟩) by
        simp [f, Nat.sub_lt hpos Nat.one_pos], ← Fin.sum_univ_eq_sum_range] at hsteps
    have hmid : ‖qHover (π ⟨Ω - 1, Nat.sub_lt hpos Nat.one_pos⟩) - qHover (π ⟨0, hpos⟩)‖ ≤
        ∑ i : Fin (Ω - 1),
          ‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖ :=
      hsteps.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        simp [f, show i.val < Ω by omega, show i.val + 1 < Ω by omega])
    have htri : ∀ a b c : PlanePos, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (a - b) (b - c)
    linarith [htri qF (qHover (π ⟨Ω - 1, Nat.sub_lt hpos Nat.one_pos⟩)) qI,
      htri (qHover (π ⟨Ω - 1, Nat.sub_lt hpos Nat.one_pos⟩)) (qHover (π ⟨0, hpos⟩)) qI]

/-- Existence of an optimal visit permutation minimizing `tspPathDist` over the finite nonempty
group `Equiv.Perm (Fin Ω)`. -/
theorem exists_optimal_tspPerm {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) :
    ∃ πStar : Equiv.Perm (Fin Ω),
      ∀ π : Equiv.Perm (Fin Ω), tspPathDist qI qF qHover πStar ≤ tspPathDist qI qF qHover π := by
  classical
  obtain ⟨πStar, _, hmin⟩ :=
    Finset.univ.exists_min_image (tspPathDist qI qF qHover) Finset.univ_nonempty
  exact ⟨πStar, fun π ↦ hmin π (Finset.mem_univ π)⟩

/-- Chosen optimal permutation visiting `qHover` from `qI` to `qF`. -/
noncomputable def optimalTspPerm {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) :
    Equiv.Perm (Fin Ω) := Classical.choose (exists_optimal_tspPerm qI qF qHover)

/-- Optimality specification for `optimalTspPerm`. -/
theorem optimalTspPerm_spec {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (π : Equiv.Perm (Fin Ω)) :
    tspPathDist qI qF qHover (optimalTspPerm qI qF qHover) ≤ tspPathDist qI qF qHover π :=
  Classical.choose_spec (exists_optimal_tspPerm qI qF qHover) π

/-- Minimum TSP flying time `T_tsp = L_tsp / v_h` required to visit all hovering locations at
maximum horizontal speed `v_h` (Section IV-A, line 585). -/
noncomputable def minTspTime {Ω : ℕ} (vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) : ℝ :=
  tspPathDist qI qF qHover (optimalTspPerm qI qF qHover) / vh

@[simp, grind =]
theorem minTspTime_def {Ω : ℕ} (vh : ℝ) (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) :
    minTspTime vh qI qF qHover =
      tspPathDist qI qF qHover (optimalTspPerm qI qF qHover) / vh := by rfl

/-- `minTspTime` is nonnegative whenever `0 ≤ vh`. -/
theorem minTspTime_nonneg {Ω : ℕ} {vh : ℝ} (hvh : 0 ≤ vh) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) : 0 ≤ minTspTime vh qI qF qHover :=
  div_nonneg (tspPathDist_nonneg qI qF qHover _) hvh

/-- `minTspTime` bounds `tspPathDist / vh` from below for every visit permutation `π`. -/
theorem minTspTime_le {Ω : ℕ} {vh : ℝ} (hvh : 0 ≤ vh) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω)) :
    minTspTime vh qI qF qHover ≤ tspPathDist qI qF qHover π / vh :=
  div_le_div_of_nonneg_right (optimalTspPerm_spec qI qF qHover π) hvh

/-- Proportional hovering time allocation `((T - T_tsp) / T) * τ_ω` at hovering location `ω` when
`T ≥ T_tsp` (Section IV-A1, line 589). -/
noncomputable def propHoverTime {Ω : ℕ} (T Ttsp : ℝ) (τ : Fin Ω → ℝ) (ω : Fin Ω) : ℝ :=
  ((T - Ttsp) / T) * τ ω

@[simp, grind =]
theorem propHoverTime_def {Ω : ℕ} (T Ttsp : ℝ) (τ : Fin Ω → ℝ) (ω : Fin Ω) :
    propHoverTime T Ttsp τ ω = ((T - Ttsp) / T) * τ ω := by rfl

/-- Proportional hovering time allocation is nonnegative when `T_tsp ≤ T`, `0 < T`, and `0 ≤ τ`. -/
theorem propHoverTime_nonneg {Ω : ℕ} {T Ttsp : ℝ} (hT : 0 < T) (hTtsp : Ttsp ≤ T)
    {τ : Fin Ω → ℝ} (hτ : ∀ ω, 0 ≤ τ ω) (ω : Fin Ω) : 0 ≤ propHoverTime T Ttsp τ ω :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hTtsp) hT.le) (hτ ω)

/-- The proportional hovering times sum to the remaining time `T - T_tsp` whenever `0 < T` and
`∑ ω, τ ω = T`. -/
theorem sum_propHoverTime {Ω : ℕ} {T : ℝ} (hT : 0 < T) (Ttsp : ℝ) {τ : Fin Ω → ℝ}
    (hsum : ∑ ω : Fin Ω, τ ω = T) : ∑ ω : Fin Ω, propHoverTime T Ttsp τ ω = T - Ttsp := by
  simp only [propHoverTime_def, ← Finset.mul_sum, hsum]; field_simp [hT.ne']

/-- Minimum number of discrete transit steps of length at most `Vh` required to visit all
hovering locations `qHover` in permutation order `π` from `qI` to `qF`. -/
noncomputable def tspTransitSlots {Ω : ℕ} (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω)) : ℕ :=
  if h : Ω = 0 then Nat.ceil (‖qF - qI‖ / Vh)
  else
    Nat.ceil (‖qHover (π ⟨0, Nat.pos_of_ne_zero h⟩) - qI‖ / Vh) +
      (∑ i : Fin (Ω - 1),
        Nat.ceil (‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖ / Vh)) +
      Nat.ceil (‖qF - qHover (π ⟨Ω - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩)‖ / Vh)

theorem tspTransitSlots_def {Ω : ℕ} (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω)) :
    tspTransitSlots Vh qI qF qHover π = if h : Ω = 0 then Nat.ceil (‖qF - qI‖ / Vh) else
      Nat.ceil (‖qHover (π ⟨0, Nat.pos_of_ne_zero h⟩) - qI‖ / Vh) +
        (∑ i : Fin (Ω - 1),
          Nat.ceil (‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖ / Vh)) +
        Nat.ceil (‖qF - qHover (π ⟨Ω - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩)‖ /
          Vh) := by rfl

/-- Upper bound relating the discrete transit step count to `tspPathDist / Vh + (Ω + 1)`. -/
theorem tspTransitSlots_lt_pathDist_div_add {Ω : ℕ} {Vh : ℝ} (hVh : 0 < Vh)
    (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω)) :
    (tspTransitSlots Vh qI qF qHover π : ℝ) <
      tspPathDist qI qF qHover π / Vh + (Ω + 1 : ℝ) := by
  rcases Nat.eq_zero_or_pos Ω with rfl | hpos
  · simpa [tspTransitSlots_def, tspPathDist_zero] using
      Nat.ceil_lt_add_one (div_nonneg (norm_nonneg _) hVh.le)
  · rw [tspTransitSlots_def, tspPathDist_of_pos hpos,
      dite_eq_right_of_eq_false (eq_false hpos.ne')]; push_cast
    have h0 := Nat.ceil_lt_add_one (div_nonneg (norm_nonneg (qHover (π ⟨0, hpos⟩) - qI)) hVh.le)
    have hl := Nat.ceil_lt_add_one
      (div_nonneg (norm_nonneg (qF - qHover (π ⟨Ω - 1, Nat.sub_lt hpos Nat.one_pos⟩))) hVh.le)
    have hmid : (∑ i : Fin (Ω - 1),
        (Nat.ceil (‖qHover (π ⟨i.val + 1, by omega⟩) -
          qHover (π ⟨i.val, by omega⟩)‖ / Vh) : ℝ)) ≤
        (∑ i : Fin (Ω - 1),
          ‖qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩)‖ / Vh) +
          ((Ω - 1 : ℕ) : ℝ) := by
      have hle := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (Ω - 1)) _ ↦
        (Nat.ceil_lt_add_one (div_nonneg (norm_nonneg
          (qHover (π ⟨i.val + 1, by omega⟩) - qHover (π ⟨i.val, by omega⟩))) hVh.le)).le
      simpa [Finset.sum_add_distrib] using hle
    have hΩreal : ((Ω - 1 : ℕ) : ℝ) = (Ω : ℝ) - 1 := by rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [add_div, add_div, Finset.sum_div]; linarith

private noncomputable def segmentPoints (a b : PlanePos) (k : ℕ) : List PlanePos :=
  List.ofFn fun i : Fin k ↦ a + (((i.val + 1 : ℕ) : ℝ) / (k : ℝ)) • (b - a)

private def IsValidPath (Vh : ℝ) (qI qEnd : PlanePos) (L : List PlanePos) : Prop :=
  ∃ hne : L ≠ [], L[0]'(List.length_pos_of_ne_nil hne) = qI ∧
    L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = qEnd ∧
    ∀ i, ∀ h : i + 1 < L.length, ‖L[i + 1] - L[i]‖ ≤ Vh

private theorem isValidPath_to_speedEndpoint {N : ℕ} [NeZero N] {Vh : ℝ} {qI qF : PlanePos}
    {path : List PlanePos} (hval : IsValidPath Vh qI qF path) (hlen : path.length = N) :
    IsSpeedEndpointFeasible (N := N) Vh qI qF
      (fun n : Fin N ↦ path[n.val]'(Nat.lt_of_lt_of_eq n.isLt hlen.symm)) := by
  rcases hval with ⟨_, h0, hlast, hstep⟩; rw [isSpeedEndpointFeasible_iff]
  refine ⟨fun n hn ↦ hstep n.val (Nat.lt_of_lt_of_eq hn hlen.symm), h0, ?_⟩
  simp only [show N - 1 = path.length - 1 by omega]; exact hlast

private theorem isValidPath_append_segment {Vh : ℝ} {qI cur : PlanePos} {L : List PlanePos}
    (hL : IsValidPath Vh qI cur L) (next : PlanePos) (k : ℕ)
    (hdist : ‖next - cur‖ ≤ (k : ℝ) * Vh) :
    IsValidPath Vh qI next (L ++ segmentPoints cur next k) ∧
      (L ++ segmentPoints cur next k).length = L.length + k ∧
      (∀ x ∈ L, x ∈ L ++ segmentPoints cur next k) ∧
      next ∈ L ++ segmentPoints cur next k := by
  rcases hL with ⟨hne, h0, hlast, hstep⟩
  have hlenS : (segmentPoints cur next k).length = k := by simp [segmentPoints]
  have hlen_add : (L ++ segmentPoints cur next k).length = L.length + k := by simp [hlenS]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hcur : next = cur := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hdist))
    subst hcur; rw [show L ++ segmentPoints next next 0 = L by simp [segmentPoints]]
    exact ⟨⟨hne, h0, hlast, hstep⟩, by simp, fun _ hx ↦ hx, hlast ▸ List.getElem_mem _⟩
  · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil hne
    have hS_last : (segmentPoints cur next k)[k - 1]'(by rw [hlenS]; omega) = next := by
      simp only [segmentPoints, List.getElem_ofFn]
      rw [show ((k - 1 + 1 : ℕ) : ℝ) / (k : ℝ) = 1 by
        rw [Nat.sub_add_cancel hkpos, div_self hkR.ne'], one_smul, add_sub_cancel]
    refine ⟨⟨by simp [hne], by rw [List.getElem_append_left hLpos, h0], ?_, ?_⟩,
      hlen_add, fun _ hx ↦ List.mem_append_left _ hx,
      List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨k - 1, by rw [hlenS]; omega, hS_last⟩)⟩
    · rw [List.getElem_append_right (by omega)]
      simp only [show (L ++ segmentPoints cur next k).length - 1 - L.length = k - 1 by omega,
        hS_last]
    · intro i hi
      by_cases hiL : i + 1 < L.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hiL), List.getElem_append_left hiL]
        exact hstep i hiL
      · by_cases hieq : i + 1 = L.length
        · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          have hLi : L[i]'(by omega) = cur := by
            simpa [show i = L.length - 1 by omega] using hlast
          simp only [hLi, show i + 1 - L.length = 0 by omega, segmentPoints, List.getElem_ofFn,
            zero_add, Nat.cast_one]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
            one_div, inv_mul_eq_div, div_le_iff₀ hkR]; rwa [mul_comm]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [segmentPoints, List.getElem_ofFn]
          have hc : (((i + 1 - L.length + 1 : ℕ) : ℝ) / (k : ℝ)) -
              (((i - L.length + 1 : ℕ) : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by
            rw [show i + 1 - L.length = (i - L.length) + 1 by omega]; push_cast; ring
          rw [add_sub_add_left_eq_sub, ← sub_smul, hc, norm_smul,
            Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div, div_le_iff₀ hkR]
          rwa [mul_comm]

attribute [local irreducible] segmentPoints

private noncomputable def buildTspPath (Vh : ℝ) (L : List PlanePos) (cur : PlanePos) :
    List (PlanePos × ℕ) → List PlanePos
  | [] => L
  | (next, h) :: rest =>
      let L₁ := L ++ segmentPoints cur next (Nat.ceil (‖next - cur‖ / Vh))
      buildTspPath Vh (L₁ ++ segmentPoints next next h) next rest

private noncomputable def tspSteps (Vh : ℝ) (cur : PlanePos) : List (PlanePos × ℕ) → ℕ
  | [] => 0
  | (next, h) :: rest => Nat.ceil (‖next - cur‖ / Vh) + h + tspSteps Vh next rest

private def lastWaypoint (cur : PlanePos) : List (PlanePos × ℕ) → PlanePos
  | [] => cur
  | (next, _) :: rest => lastWaypoint next rest

private theorem lastWaypoint_append_singleton (cur qF : PlanePos) (h : ℕ) :
    ∀ ws : List (PlanePos × ℕ), lastWaypoint cur (ws ++ [(qF, h)]) = qF
  | [] => rfl
  | (next, _) :: rest => by simp [lastWaypoint, lastWaypoint_append_singleton next]

private theorem buildTspPath_props {Vh : ℝ} (hVh : 0 < Vh) {qStart : PlanePos} :
    ∀ (ws : List (PlanePos × ℕ)) (L : List PlanePos) (cur : PlanePos),
      IsValidPath Vh qStart cur L →
      IsValidPath Vh qStart (lastWaypoint cur ws) (buildTspPath Vh L cur ws) ∧
        (buildTspPath Vh L cur ws).length = L.length + tspSteps Vh cur ws ∧
        (∀ x, x ∈ L ∨ (∃ h, (x, h) ∈ ws) → x ∈ buildTspPath Vh L cur ws)
  | [], L, cur, hL => ⟨hL, by simp [buildTspPath, tspSteps],
      fun x hx ↦ hx.elim id fun ⟨_, hm⟩ ↦ by simp at hm⟩
  | (next, h) :: rest, L, cur, hL => by
      obtain ⟨hL1, hlen1, hsub1, hmem1⟩ :=
        isValidPath_append_segment hL next _ ((div_le_iff₀ hVh).mp (Nat.le_ceil _))
      obtain ⟨hL2, hlen2, hsub2, _⟩ := isValidPath_append_segment hL1 next h
        (by simpa using mul_nonneg (Nat.cast_nonneg h) hVh.le)
      obtain ⟨ihVal, ihLen, ihMem⟩ := buildTspPath_props hVh rest _ next hL2
      refine ⟨ihVal, by simp only [buildTspPath, tspSteps, ihLen, hlen2, hlen1, Nat.add_assoc], ?_⟩
      rintro x (hxL | ⟨m, hm⟩)
      · exact ihMem x (Or.inl (hsub2 x (hsub1 x hxL)))
      · rcases List.mem_cons.mp hm with heq | htl
        · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact ihMem x (Or.inl (hsub2 x hmem1))
        · exact ihMem x (Or.inr ⟨m, htl⟩)

private theorem tspSteps_succ (Vh : ℝ) (qF : PlanePos) :
    ∀ (m : ℕ) (f : Fin (m + 1) → PlanePos) (g : Fin (m + 1) → ℕ),
      tspSteps Vh (f 0) ((List.ofFn fun i : Fin m ↦ (f i.succ, g i.succ)) ++ [(qF, 0)]) =
        (∑ i : Fin m, Nat.ceil (‖f i.succ - f i.castSucc‖ / Vh)) +
          Nat.ceil (‖qF - f ⟨m, Nat.lt_succ_self m⟩‖ / Vh) + ∑ i : Fin m, g i.succ
  | 0, _, _ => by simp [tspSteps]
  | m + 1, f, g => by
      have ih := tspSteps_succ Vh qF m (fun i ↦ f i.succ) (fun i ↦ g i.succ)
      rw [List.ofFn_succ, List.cons_append, tspSteps, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
      change Nat.ceil (‖f (0 : Fin (m + 1)).succ - f (0 : Fin (m + 1)).castSucc‖ / Vh) +
          g (0 : Fin (m + 1)).succ +
          ((∑ i : Fin m, Nat.ceil (‖f i.succ.succ - f i.succ.castSucc‖ / Vh)) +
            Nat.ceil (‖qF - f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩‖ / Vh) +
            ∑ i : Fin m, g i.succ.succ) = _
      omega

private theorem tspSteps_tspCore {Ω : ℕ} (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω)) (hoverSlots : Fin Ω → ℕ) :
    tspSteps Vh qI ((List.ofFn fun i : Fin Ω ↦ (qHover (π i), hoverSlots (π i))) ++ [(qF, 0)]) =
      tspTransitSlots Vh qI qF qHover π + ∑ ω : Fin Ω, hoverSlots ω := by
  rcases Nat.eq_zero_or_pos Ω with rfl | hpos
  · simp [tspSteps, tspTransitSlots_def]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, Ω = m + 1 := ⟨Ω - 1, by omega⟩
    rw [List.ofFn_succ, List.cons_append, tspSteps,
      tspSteps_succ Vh qF m (fun i ↦ qHover (π i)) (fun i ↦ hoverSlots (π i)),
      tspTransitSlots_def, dite_eq_right_of_eq_false (eq_false (by omega))]
    have hsum : (∑ i : Fin m, Nat.ceil (‖qHover (π i.succ) - qHover (π i.castSucc)‖ / Vh)) =
        ∑ i : Fin (m + 1 - 1), Nat.ceil (‖qHover (π ⟨i.val + 1, by omega⟩) -
          qHover (π ⟨i.val, by omega⟩)‖ / Vh) := by
      rw [← Equiv.sum_comp (finCongr (by omega : m + 1 - 1 = m))]; rfl
    have hperm : (∑ ω : Fin (m + 1), hoverSlots ω) =
        hoverSlots (π 0) + ∑ i : Fin m, hoverSlots (π i.succ) := by
      rw [← Equiv.sum_comp π hoverSlots, Fin.sum_univ_succ]
    change Nat.ceil (‖qHover (π 0) - qI‖ / Vh) + hoverSlots (π 0) +
        ((∑ i : Fin m, Nat.ceil (‖qHover (π i.succ) - qHover (π i.castSucc)‖ / Vh)) +
          Nat.ceil (‖qF - qHover (π ⟨m, Nat.lt_succ_self m⟩)‖ / Vh) +
          ∑ i : Fin m, hoverSlots (π i.succ)) =
      Nat.ceil (‖qHover (π 0) - qI‖ / Vh) +
        (∑ i : Fin (m + 1 - 1), Nat.ceil (‖qHover (π ⟨i.val + 1, by omega⟩) -
          qHover (π ⟨i.val, by omega⟩)‖ / Vh)) +
        Nat.ceil (‖qF - qHover (π ⟨m, Nat.lt_succ_self m⟩)‖ / Vh) + ∑ ω : Fin (m + 1), hoverSlots ω
    rw [hsum, hperm]; omega

private noncomputable def tspFullPath {N Ω : ℕ} (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω)) (hoverSlots : Fin Ω → ℕ) :
    List PlanePos :=
  let ws := (List.ofFn fun i : Fin Ω ↦ (qHover (π i), hoverSlots (π i))) ++ [(qF, 0)]
  buildTspPath Vh [qI] qI ws ++ segmentPoints qF qF ((N - 1) - tspSteps Vh qI ws)

/-- Discrete TSP initial trajectory `q⁰ : Fin N → PlanePos` visiting `qHover` in permutation
order `π` with `hoverSlots (π ω)` extra hovering slots at each `qHover (π ω)`, staying at `qF`
for any remaining slots (Section IV-A1, lines 587–590). -/
noncomputable def tspInitialTrajectory {N Ω : ℕ} (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω))
    (hoverSlots : Fin Ω → ℕ) (n : Fin N) : PlanePos :=
  let path := tspFullPath (N := N) Vh qI qF qHover π hoverSlots
  if _h : n.val < path.length then path[n.val] else qF

private theorem tspInitialTrajectory_props {N Ω : ℕ} [NeZero N] {Vh : ℝ} (hVh : 0 < Vh)
    (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω))
    (hoverSlots : Fin Ω → ℕ)
    (hslots : tspTransitSlots Vh qI qF qHover π + ∑ ω : Fin Ω, hoverSlots ω ≤ N - 1) :
    IsSpeedEndpointFeasible (N := N) Vh qI qF
        (tspInitialTrajectory Vh qI qF qHover π hoverSlots) ∧
      ∀ ω : Fin Ω, ∃ n : Fin N,
        tspInitialTrajectory Vh qI qF qHover π hoverSlots n = qHover ω := by
  let path := tspFullPath (N := N) Vh qI qF qHover π hoverSlots
  let ws := (List.ofFn fun i : Fin Ω ↦ (qHover (π i), hoverSlots (π i))) ++ [(qF, 0)]
  let rem := (N - 1) - tspSteps Vh qI ws
  have hsteps_le : tspSteps Vh qI ws ≤ N - 1 := by rwa [tspSteps_tspCore]
  obtain ⟨hcore_val, hcore_len, hcore_mem⟩ := buildTspPath_props hVh ws [qI] qI
    ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ h ↦ by simp at h⟩
  rw [lastWaypoint_append_singleton] at hcore_val
  obtain ⟨hval, hlen_eq, hsub, _⟩ := isValidPath_append_segment hcore_val qF rem
    (by simpa using mul_nonneg (Nat.cast_nonneg rem) hVh.le)
  have hlen : path.length = N := by
    have hN1 : 1 ≤ N := NeZero.pos N
    change (buildTspPath Vh [qI] qI ws ++ segmentPoints qF qF rem).length = N
    rw [hlen_eq, hcore_len]; simp only [List.length_singleton, rem]; omega
  have hget : tspInitialTrajectory Vh qI qF qHover π hoverSlots =
      fun k : Fin N ↦ path[k.val]'(Nat.lt_of_lt_of_eq k.isLt hlen.symm) := by
    funext k; change (if _h : k.val < path.length then path[k.val] else qF) = _
    exact dite_eq_left_of_eq_true (eq_true (Nat.lt_of_lt_of_eq k.isLt hlen.symm))
  rw [hget]
  refine ⟨isValidPath_to_speedEndpoint hval hlen, fun ω ↦ ?_⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hsub (qHover ω) (hcore_mem (qHover ω)
    (Or.inr ⟨hoverSlots ω, List.mem_append_left _ (List.mem_ofFn.mpr ⟨π.symm ω, by simp⟩)⟩)))
  exact ⟨⟨idx, Nat.lt_of_lt_of_eq hidx_lt hlen⟩, hidx_eq⟩

/-- When sufficient transit and hovering slots are available
(`tspTransitSlots + ∑ hoverSlots ≤ N - 1`), the Case 1 discrete trajectory
`tspInitialTrajectory` is speed- and endpoint-feasible for `(P1)`. -/
theorem tspInitialTrajectory_feasible {N Ω : ℕ} [NeZero N] {Vh : ℝ} (hVh : 0 < Vh)
    (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω))
    (hoverSlots : Fin Ω → ℕ)
    (hslots : tspTransitSlots Vh qI qF qHover π + ∑ ω : Fin Ω, hoverSlots ω ≤ N - 1) :
    IsSpeedEndpointFeasible (N := N) Vh qI qF
      (tspInitialTrajectory Vh qI qF qHover π hoverSlots) :=
  (tspInitialTrajectory_props hVh qI qF qHover π hoverSlots hslots).1

/-- The Case 1 discrete trajectory `tspInitialTrajectory` visits every hovering location
`qHover ω`. -/
theorem tspInitialTrajectory_visits_hover {N Ω : ℕ} [NeZero N] {Vh : ℝ} (hVh : 0 < Vh)
    (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) (π : Equiv.Perm (Fin Ω))
    (hoverSlots : Fin Ω → ℕ)
    (hslots : tspTransitSlots Vh qI qF qHover π + ∑ ω : Fin Ω, hoverSlots ω ≤ N - 1)
    (ω : Fin Ω) :
    ∃ n : Fin N, tspInitialTrajectory Vh qI qF qHover π hoverSlots n = qHover ω :=
  (tspInitialTrajectory_props hVh qI qF qHover π hoverSlots hslots).2 ω

/-- Feasibility of a discrete trajectory `q : Fin N → PlanePos` for the TSP-with-neighborhoods
(TSPN) formulation with disk radius `R` centered at each hovering location `qHover ω`
(Section IV-A2, lines 591–596). -/
def IsTSPNFeasible {N Ω : ℕ} [NeZero N] (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (R : ℝ) (q : Fin N → PlanePos) : Prop :=
  IsSpeedEndpointFeasible Vh qI qF q ∧ ∀ ω : Fin Ω, ∃ n : Fin N, ‖q n - qHover ω‖ ≤ R

theorem isTSPNFeasible_def {N Ω : ℕ} [NeZero N] (Vh : ℝ) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) (R : ℝ) (q : Fin N → PlanePos) :
    IsTSPNFeasible Vh qI qF qHover R q =
      (IsSpeedEndpointFeasible Vh qI qF q ∧ ∀ ω : Fin Ω, ∃ n : Fin N, ‖q n - qHover ω‖ ≤ R) := by
  rfl

@[simp, grind =]
theorem isTSPNFeasible_iff {N Ω : ℕ} [NeZero N] {Vh : ℝ} {qI qF : PlanePos}
    {qHover : Fin Ω → PlanePos} {R : ℝ} {q : Fin N → PlanePos} :
    IsTSPNFeasible Vh qI qF qHover R q ↔
      IsSpeedEndpointFeasible Vh qI qF q ∧ ∀ ω : Fin Ω, ∃ n : Fin N, ‖q n - qHover ω‖ ≤ R := by
  rfl

/-- Monotonicity of TSPN feasibility in the neighborhood radius `R`. -/
theorem isTSPNFeasible_mono {N Ω : ℕ} [NeZero N] {Vh : ℝ} {qI qF : PlanePos}
    {qHover : Fin Ω → PlanePos} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {q : Fin N → PlanePos}
    (h : IsTSPNFeasible Vh qI qF qHover R₁ q) : IsTSPNFeasible Vh qI qF qHover R₂ q :=
  ⟨h.1, fun ω ↦ let ⟨n, hn⟩ := h.2 ω; ⟨n, hn.trans hR⟩⟩

/-- Maximum distance from the initial or final waypoint `qI, qF` to any hovering location
`qHover ω` (taken to be `0` when `Ω = 0`). -/
noncomputable def maxEndpointHoverDist {Ω : ℕ} (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) : ℝ :=
  if h : 0 < Ω then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      fun ω ↦ max ‖qI - qHover ω‖ ‖qF - qHover ω‖
  else 0

theorem maxEndpointHoverDist_def {Ω : ℕ} (qI qF : PlanePos) (qHover : Fin Ω → PlanePos) :
    maxEndpointHoverDist qI qF qHover = if h : 0 < Ω then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        fun ω ↦ max ‖qI - qHover ω‖ ‖qF - qHover ω‖ else 0 := by rfl

theorem maxEndpointHoverDist_of_pos {Ω : ℕ} (hΩ : 0 < Ω) (qI qF : PlanePos)
    (qHover : Fin Ω → PlanePos) :
    maxEndpointHoverDist qI qF qHover =
      Finset.univ.sup' ⟨⟨0, hΩ⟩, Finset.mem_univ _⟩
        fun ω ↦ max ‖qI - qHover ω‖ ‖qF - qHover ω‖ :=
  dite_eq_left_of_eq_true (eq_true hΩ)

/-- Whenever the direct endpoint distance `‖qF - qI‖ ≤ ((N : ℝ) - 1) * Vh`, the straight-line
trajectory is TSPN-feasible for radius `maxEndpointHoverDist qI qF qHover`
(Case 2, lines 595–596). -/
theorem exists_tspn_feasible_of_endpoint_feasible {N Ω : ℕ} [NeZero N] {Vh : ℝ}
    (qI qF : PlanePos) (qHover : Fin Ω → PlanePos)
    (hdist : ‖qF - qI‖ ≤ ((N : ℝ) - 1) * Vh) :
    ∃ q : Fin N → PlanePos,
      IsTSPNFeasible Vh qI qF qHover (maxEndpointHoverDist qI qF qHover) q := by
  have hN1 : 1 ≤ N := NeZero.pos N
  by_cases hN : N = 1
  · subst hN
    have hqF : qF = qI := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hdist))
    refine ⟨fun _ ↦ qI, isSpeedEndpointFeasible_iff.mpr ⟨fun _ hn ↦ by omega, rfl, hqF.symm⟩,
      fun ω ↦ ⟨0, ?_⟩⟩
    rw [maxEndpointHoverDist_of_pos (Fin.pos ω)]
    exact (le_max_left _ _).trans
      (Finset.le_sup' (fun ω' ↦ max ‖qI - qHover ω'‖ ‖qF - qHover ω'‖) (Finset.mem_univ ω))
  · have hMpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let q : Fin N → PlanePos := fun n ↦ qI + ((n.val : ℝ) / ((N - 1 : ℕ) : ℝ)) • (qF - qI)
    refine ⟨q, isSpeedEndpointFeasible_iff.mpr ⟨fun n hn ↦ ?_, ?_, ?_⟩, fun ω ↦ ⟨⟨0, hN1⟩, ?_⟩⟩
    · have hstep : q ⟨n.val + 1, hn⟩ - q n = (1 / ((N - 1 : ℕ) : ℝ)) • (qF - qI) := by
        dsimp [q]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hstep, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div,
        div_le_iff₀ hMpos, mul_comm, Nat.cast_sub hN1, Nat.cast_one]
      exact hdist
    · simp [q]
    · simp [q, div_self hMpos.ne']
    · simp only [q, Nat.cast_zero, zero_div, zero_smul, add_zero]
      rw [maxEndpointHoverDist_of_pos (Fin.pos ω)]
      exact (le_max_left _ _).trans
        (Finset.le_sup' (fun ω' ↦ max ‖qI - qHover ω'‖ ‖qF - qHover ω'‖) (Finset.mem_univ ω))

end Papers.arxiv_2002_09849
