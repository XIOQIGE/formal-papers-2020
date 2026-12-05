module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. Martinsen, Anastasios M. Lekkas,
   Sébastien Gros, "Optimal model-based trajectory planning with static polygonal constraints",
   arXiv:2010.14428 (v1), https://arxiv.org/abs/2010.14428, DOI:
   https://doi.org/10.1109/TCST.2021.3094617. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_14428.ValueFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vehicle Models, Objectives, Admissible Heuristics, and Path Curvature

Formalizes the dynamical systems, running costs, admissible heuristics, smooth objective
surrogates, and trajectory curvature formula from Section 3 (`content/example.tex`) of
Martinsen–Lekkas–Gros (`arXiv:2010.14428v1`).

## Main declarations

* `Papers.arxiv_2010_14428.KinematicCarState`,
  `Papers.arxiv_2010_14428.kinematicCarDynamics`,
  `Papers.arxiv_2010_14428.kinematicCarDistCost`,
  `Papers.arxiv_2010_14428.kinematicCarProblem`,
  `Papers.arxiv_2010_14428.kinematicCarHeuristic_admissible`:
  Simple kinematic car model, unit-speed path-length cost, and Euclidean heuristic admissibility.
* `Papers.arxiv_2010_14428.ASVState`, `Papers.arxiv_2010_14428.ASVControl`,
  `Papers.arxiv_2010_14428.asvKinematicsMatrix`,
  `Papers.arxiv_2010_14428.asvUnitHeading_invariant`,
  `Papers.arxiv_2010_14428.milliAmpereMass`, `Papers.arxiv_2010_14428.milliAmpereCoriolis`,
  `Papers.arxiv_2010_14428.milliAmpereDamping`, `Papers.arxiv_2010_14428.azimuthThrust`,
  `Papers.arxiv_2010_14428.asvDynamics`:
  3-DOF autonomous surface vessel kinematics, unit-circle heading invariance, and milliAmpere
  parameters.
* `Papers.arxiv_2010_14428.asvTimeHeuristic_admissible`,
  `Papers.arxiv_2010_14428.asvDistHeuristic_admissible`,
  `Papers.arxiv_2010_14428.asvEnergyHeuristic_admissible`:
  Minimum-time, minimum-distance, and minimum-energy objectives, admissible heuristics, and
  smooth surrogates.
* `Papers.arxiv_2010_14428.planarTrajectoryCurvature`,
  `Papers.arxiv_2010_14428.planarTrajectoryCurvature_eq_areaForm_div_norm_cube`:
  Planar trajectory curvature formula (Eq. `(37)`) and equivalence with Mathlib's
  `Orientation.areaForm` curvature quotient.

## Source correspondence

* `content/example.tex`:
  - Simple kinematic car model (`example.tex:11-66`, Eqs. `(15)–(16)`): `KinematicCarState`,
    `kinematicCarDynamics`, `kinematicCarDistCost`, `kinematicCarDistCost_eq_abs`,
    `kinematicCarDistCost_unit`, `kinematicCarProblem`, `kinematicCarHeuristic_admissible`.
  - 3-DOF autonomous surface vessel (`example.tex:96-165`, Eqs. `(17)–(22)`, Figure 6):
    `ASVState`, `ASVControl`, `asvKinematicsMatrix`, `asvKinematicsMatrix_of_trig`,
    `asvUnitHeading_invariant`, `milliAmpereMass`, `milliAmpereMassInv`,
    `milliAmpereCoriolis`, `milliAmpereDamping`, `azimuthThrust`, `milliAmpereControlSet`,
    `asvDynamics`.
  - Minimum time, distance, and energy objectives (`example.tex:186-270`, Eqs. `(23)–(36)`):
    `asvTimeHeuristic_admissible`, `asv_planar_speed_sq`, `asvDistHeuristic_admissible`,
    `sqrt_uv_lt_smooth`, `asvEnergyHeuristic_admissible`, `abs_lt_sqrt_sq_add_eps`.
  - Trajectory curvature (`example.tex:278-282`, Eq. `(37)`): `planarTrajectoryCurvature`,
    `planarTrajectoryCurvature_eq_areaForm_div_norm_cube`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2010_14428

section PlanarAdmissibilityHelpers

private lemma integral_eq_sub_of_hasDerivAt_of_le_finset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (F : Finset ℝ)
    (hderiv : ∀ x ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = f b - f a := by
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
    intro x hx
    exact hderiv x ⟨hx, by simp⟩
  | @insert p F hp ih =>
    by_cases hpa : p ≤ a
    · refine ih hab hcont (fun x hx ↦ hderiv x ⟨hx.1, ?_⟩) hint
      simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
      refine ⟨?_, hx.2⟩
      intro hxp
      linarith [hx.1.1]
    · by_cases hbp : b ≤ p
      · refine ih hab hcont (fun x hx ↦ hderiv x ⟨hx.1, ?_⟩) hint
        simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
        refine ⟨?_, hx.2⟩
        intro hxp
        linarith [hx.1.2]
      · push Not at hpa hbp
        have hap : a ≤ p := hpa.le
        have hpb : p ≤ b := hbp.le
        have hint1 : IntervalIntegrable f' volume a p := by
          refine hint.mono_set ?_
          rw [uIcc_of_le hap, uIcc_of_le hab]
          exact Icc_subset_Icc le_rfl hpb
        have hint2 : IntervalIntegrable f' volume p b := by
          refine hint.mono_set ?_
          rw [uIcc_of_le hpb, uIcc_of_le hab]
          exact Icc_subset_Icc hap le_rfl
        have h1 : ∫ y in a..p, f' y = f p - f a := by
          refine ih hap (hcont.mono (Icc_subset_Icc le_rfl hpb)) ?_ hint1
          intro x hx
          refine hderiv x ⟨⟨hx.1.1, hx.1.2.trans hbp⟩, ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
          exact ⟨hx.1.2.ne, hx.2⟩
        have h2 : ∫ y in p..b, f' y = f b - f p := by
          refine ih hpb (hcont.mono (Icc_subset_Icc hap le_rfl)) ?_ hint2
          intro x hx
          refine hderiv x ⟨⟨hpa.trans hx.1.1, hx.1.2⟩, ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
          exact ⟨hx.1.1.ne', hx.2⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
        abel

private lemma dist_pos_le_trajCost_of_norm_bound
    {State U Tri : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    {P : ControlProblem State U Tri} (hAut : P.IsAutonomous)
    {L : State →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hpos : ∀ z, P.pos z = L z)
    {x₀ : State} {S : List Tri} {x : ℝ → State} {u : ℝ → U}
    {t : Fin (S.length + 1) → ℝ} (htraj : FeasibleTraj P x₀ S x u t)
    {c : ℝ}
    (hbound : ∀ s ∈ Icc (t 0) (t (Fin.last S.length)),
      ‖L (P.f (x s) (u s))‖ ≤ c * P.J 0 (x s) (u s)) :
    dist (P.pos x₀) (P.pos (x (t (Fin.last S.length)))) ≤ c * trajCost P S x u t := by
  set a := t 0
  set b := t (Fin.last S.length)
  have hab : a ≤ b := htraj.t_mono (Fin.zero_le _)
  obtain ⟨F, hF⟩ := htraj.hasDeriv
  have hfL_int : IntervalIntegrable (fun s ↦ L (P.f (x s) (u s))) volume a b := by
    have hbound_int := htraj.f_int.norm.const_mul ‖L‖
    exact ⟨hbound_int.1.mono' (L.continuous.comp_aestronglyMeasurable htraj.f_int.1.1)
      (Filter.Eventually.of_forall fun s ↦ L.le_opNorm _),
      hbound_int.2.mono' (L.continuous.comp_aestronglyMeasurable htraj.f_int.2.1)
      (Filter.Eventually.of_forall fun s ↦ L.le_opNorm _)⟩
  have hftc : ∫ s in a..b, L (P.f (x s) (u s)) = L (x b) - L (x a) := by
    refine integral_eq_sub_of_hasDerivAt_of_le_finset hab
      (L.continuous.comp_continuousOn htraj.cont) F ?_ hfL_int
    intro s hs
    exact L.hasFDerivAt.comp_hasDerivAt s (hF s hs)
  have hnorm_int : IntervalIntegrable (fun s ↦ ‖L (P.f (x s) (u s))‖) volume a b :=
    hfL_int.norm
  have hcost_int : IntervalIntegrable (fun s ↦ c * P.J 0 (x s) (u s)) volume a b := by
    have hJ0 : IntervalIntegrable (fun s ↦ P.J 0 (x s) (u s)) volume a b := by
      refine htraj.J_int.congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [P.isAutonomous_def] at hAut
      exact hAut s (x s) (u s)
    exact hJ0.const_mul c
  have hdist_eq : dist (P.pos x₀) (P.pos (x b)) = ‖L (x b) - L (x a)‖ := by
    rw [hpos x₀, hpos (x b), ← htraj.init_eq, dist_eq_norm, norm_sub_rev]
  rw [hdist_eq, ← hftc, trajCost_eq_integral htraj]
  calc
    ‖∫ s in a..b, L (P.f (x s) (u s))‖
      ≤ ∫ s in a..b, ‖L (P.f (x s) (u s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ s in a..b, c * P.J 0 (x s) (u s) :=
        intervalIntegral.integral_mono_on hab hnorm_int hcost_int hbound
    _ = c * ∫ s in a..b, P.J 0 (x s) (u s) :=
        intervalIntegral.integral_const_mul c _
    _ = c * ∫ s in a..b, P.J s (x s) (u s) := by
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [P.isAutonomous_def] at hAut
        exact (hAut s (x s) (u s)).symm

private lemma admissibleHeuristic_of_pos_bound
    {State U Tri : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    {P : ControlProblem State U Tri} (hAut : P.IsAutonomous)
    {L : State →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hpos : ∀ z, P.pos z = L z)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x u, x ∈ P.stateSet → u ∈ P.controlSet → ‖L (P.f x u)‖ ≤ c * P.J 0 x u) :
    P.IsAdmissibleHeuristic (fun s₁ s₂ ↦ dist (P.pos s₁) (P.pos s₂) / c) := by
  rw [P.isAdmissibleHeuristic_def]
  intro x_M x_f S _
  rw [P.fixedValue_def]
  refine le_sInf ?_
  rintro val ⟨x, u, t, htraj, hfin, rfl⟩
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hc, mul_comm]
  have hle := dist_pos_le_trajCost_of_norm_bound hAut hpos htraj fun s hs ↦
    hbound (x s) (u s) (htraj.state_mem s hs) (htraj.control_mem s hs)
  rwa [hfin] at hle

end PlanarAdmissibilityHelpers

/-! ### Section 1: Simple Kinematic Car Model -/

section KinematicCar

/-- State vector `[x, y, ψ]` of the simple kinematic car (`example.tex:14-31`). -/
abbrev KinematicCarState := EuclideanSpace ℝ (Fin 3)

/-- Planar position projection `(x, y)` of a kinematic car state. -/
noncomputable def kinematicCarPos (s : KinematicCarState) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s 0, s 1]

/-- Definitional unfolding of `kinematicCarPos`. -/
theorem kinematicCarPos_def (s : KinematicCarState) :
    kinematicCarPos s = WithLp.toLp 2 ![s 0, s 1] := by
  rfl

@[simp]
theorem kinematicCarPos_apply_zero (s : KinematicCarState) : kinematicCarPos s 0 = s 0 := by
  rfl

@[simp]
theorem kinematicCarPos_apply_one (s : KinematicCarState) : kinematicCarPos s 1 = s 1 := by
  rfl

private noncomputable def kinematicCarPosCLM : KinematicCarState →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := kinematicCarPos
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }

/-- Continuous-time dynamics `f([x, y, ψ], r) = [cos(ψ) v, sin(ψ) v, r]` (Eq. `(15)`). -/
noncomputable def kinematicCarDynamics (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    KinematicCarState :=
  WithLp.toLp 2 ![Real.cos (s 2) * v, Real.sin (s 2) * v, r]

/-- Definitional unfolding of `kinematicCarDynamics`. -/
theorem kinematicCarDynamics_def (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    kinematicCarDynamics v s r = WithLp.toLp 2 ![Real.cos (s 2) * v, Real.sin (s 2) * v, r] := by
  rfl

@[simp]
theorem kinematicCarDynamics_apply_zero (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    kinematicCarDynamics v s r 0 = Real.cos (s 2) * v := by
  rfl

@[simp]
theorem kinematicCarDynamics_apply_one (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    kinematicCarDynamics v s r 1 = Real.sin (s 2) * v := by
  rfl

@[simp]
theorem kinematicCarDynamics_apply_two (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    kinematicCarDynamics v s r 2 = r := by
  rfl

/-- Path-length running cost `√((cos(ψ) v)² + (sin(ψ) v)²)` (Eq. `(16)`). -/
noncomputable def kinematicCarDistCost (v : ℝ) (s : KinematicCarState) (_r : ℝ) : ℝ :=
  Real.sqrt ((Real.cos (s 2) * v) ^ 2 + (Real.sin (s 2) * v) ^ 2)

/-- Definitional unfolding of `kinematicCarDistCost`. -/
theorem kinematicCarDistCost_def (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    kinematicCarDistCost v s r =
      Real.sqrt ((Real.cos (s 2) * v) ^ 2 + (Real.sin (s 2) * v) ^ 2) := by
  rfl

/-- Algebraic simplification in Eq. `(16)`: `√((cos(ψ) v)² + (sin(ψ) v)²) = |v|`. -/
theorem kinematicCarDistCost_eq_abs (v : ℝ) (s : KinematicCarState) (r : ℝ) :
    kinematicCarDistCost v s r = |v| := by
  rw [kinematicCarDistCost_def]
  have hsq : (Real.cos (s 2) * v) ^ 2 + (Real.sin (s 2) * v) ^ 2 = v ^ 2 := by
    linear_combination v ^ 2 * Real.cos_sq_add_sin_sq (s 2)
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Unit-speed specialization `v = 1` in Eq. `(16)`: `J(x, u, t) = 1`. -/
theorem kinematicCarDistCost_unit (s : KinematicCarState) (r : ℝ) :
    kinematicCarDistCost 1 s r = 1 := by
  rw [kinematicCarDistCost_eq_abs, abs_one]

/-- Trajectory planning control problem for the unit-speed kinematic car with turning-rate
bound `|r| ≤ rMax` (`example.tex:31-65`). -/
noncomputable def kinematicCarProblem {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) : ControlProblem KinematicCarState ℝ Tri where
  f := kinematicCarDynamics 1
  J := fun _ s r ↦ kinematicCarDistCost 1 s r
  stateSet := Set.univ
  controlSet := Set.Icc (-rMax) rMax
  pos := kinematicCarPos
  tri := tri
  adj := adj
  t₀ := 0

/-- Definitional unfolding of `kinematicCarProblem`. -/
theorem kinematicCarProblem_def {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    kinematicCarProblem tri adj rMax =
      { f := kinematicCarDynamics 1
        J := fun _ s r ↦ kinematicCarDistCost 1 s r
        stateSet := Set.univ
        controlSet := Set.Icc (-rMax) rMax
        pos := kinematicCarPos
        tri := tri
        adj := adj
        t₀ := 0 } := by
  rfl

@[simp]
theorem kinematicCarProblem_f {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    (kinematicCarProblem tri adj rMax).f = kinematicCarDynamics 1 := by
  rfl

@[simp]
theorem kinematicCarProblem_J {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    (kinematicCarProblem tri adj rMax).J = fun _ s r ↦ kinematicCarDistCost 1 s r := by
  rfl

@[simp]
theorem kinematicCarProblem_pos {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    (kinematicCarProblem tri adj rMax).pos = kinematicCarPos := by
  rfl

/-- The kinematic car path-length problem is autonomous. -/
theorem kinematicCarProblem_isAutonomous {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    (kinematicCarProblem tri adj rMax).IsAutonomous := by
  rw [ControlProblem.isAutonomous_def]
  intro _ _ _
  rfl

/-- The kinematic car path-length problem has non-negative running cost. -/
theorem kinematicCarProblem_nonnegCost {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    (kinematicCarProblem tri adj rMax).NonnegCost := by
  rw [ControlProblem.nonnegCost_def]
  intro _ s r
  simp [kinematicCarDistCost_unit]

/-- Straight-line planar Euclidean distance heuristic for the kinematic car. -/
noncomputable def kinematicCarHeuristic (s₁ s₂ : KinematicCarState) : ℝ :=
  dist (kinematicCarPos s₁) (kinematicCarPos s₂)

/-- Definitional unfolding of `kinematicCarHeuristic`. -/
theorem kinematicCarHeuristic_def (s₁ s₂ : KinematicCarState) :
    kinematicCarHeuristic s₁ s₂ = dist (kinematicCarPos s₁) (kinematicCarPos s₂) := by
  rfl

/-- Euclidean distance is an admissible heuristic for the unit-speed kinematic car. -/
theorem kinematicCarHeuristic_admissible {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (rMax : ℝ) :
    (kinematicCarProblem tri adj rMax).IsAdmissibleHeuristic kinematicCarHeuristic := by
  have hadm := admissibleHeuristic_of_pos_bound
    (kinematicCarProblem_isAutonomous tri adj rMax)
    (L := kinematicCarPosCLM) (fun _ ↦ rfl) zero_lt_one fun s r _ _ ↦ by
      simp only [kinematicCarProblem_f, kinematicCarProblem_J, one_mul,
        kinematicCarDistCost_unit]
      have hnorm : ‖kinematicCarPosCLM (kinematicCarDynamics 1 s r)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one, one_pow,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue]
        change (Real.cos (s 2) * 1) * (Real.cos (s 2) * 1) +
          (Real.sin (s 2) * 1) * (Real.sin (s 2) * 1) = 1
        linear_combination Real.cos_sq_add_sin_sq (s 2)
      exact hnorm.le
  rw [ControlProblem.isAdmissibleHeuristic_def] at hadm ⊢
  intro x_M x_f S hS
  simpa [kinematicCarHeuristic_def] using hadm x_M x_f S hS

end KinematicCar

/-! ### Section 2: 3-DOF Autonomous Surface Vessel (ASV) Model -/

section ASVModel

/-- 3-DOF ASV state `(η, ν)` where `η = [x, y, z_r, z_i]` and `ν = [u, v, r]`
(`example.tex:98`). -/
abbrev ASVState := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3)

/-- Azimuth thruster control `(u₁, u₂)` of thrust magnitude and angle (`example.tex:157-164`). -/
abbrev ASVControl := ℝ × ℝ

/-- Earth-fixed planar position `(x, y)` of an ASV state. -/
noncomputable def asvPos (s : ASVState) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s.1 0, s.1 1]

/-- Definitional unfolding of `asvPos`. -/
theorem asvPos_def (s : ASVState) : asvPos s = WithLp.toLp 2 ![s.1 0, s.1 1] := by
  rfl

@[simp]
theorem asvPos_apply_zero (s : ASVState) : asvPos s 0 = s.1 0 := by
  rfl

@[simp]
theorem asvPos_apply_one (s : ASVState) : asvPos s 1 = s.1 1 := by
  rfl

private noncomputable def asvPosCLM : ASVState →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := asvPos
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }

/-- Body-to-earth kinematic transformation matrix `J(η)` (`eq. (19)`, `example.tex:118-124`). -/
def asvKinematicsMatrix (η : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => η 2
    | 0, 1 => -η 3
    | 0, 2 => 0
    | 1, 0 => η 3
    | 1, 1 => η 2
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => -η 3
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => η 2

/-- Definitional unfolding of `asvKinematicsMatrix`. -/
theorem asvKinematicsMatrix_def (η : EuclideanSpace ℝ (Fin 4)) :
    asvKinematicsMatrix η = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => η 2
      | 0, 1 => -η 3
      | 0, 2 => 0
      | 1, 0 => η 3
      | 1, 1 => η 2
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => -η 3
      | 3, 0 => 0
      | 3, 1 => 0
      | 3, 2 => η 2 := by
  rfl

@[simp]
theorem asvKinematicsMatrix_mulVec_zero (η : EuclideanSpace ℝ (Fin 4))
    (ν : EuclideanSpace ℝ (Fin 3)) :
    (asvKinematicsMatrix η).mulVec ν.ofLp 0 = η 2 * ν 0 - η 3 * ν 1 := by
  simp [asvKinematicsMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

@[simp]
theorem asvKinematicsMatrix_mulVec_one (η : EuclideanSpace ℝ (Fin 4))
    (ν : EuclideanSpace ℝ (Fin 3)) :
    (asvKinematicsMatrix η).mulVec ν.ofLp 1 = η 3 * ν 0 + η 2 * ν 1 := by
  simp [asvKinematicsMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem asvKinematicsMatrix_mulVec_two (η : EuclideanSpace ℝ (Fin 4))
    (ν : EuclideanSpace ℝ (Fin 3)) :
    (asvKinematicsMatrix η).mulVec ν.ofLp 2 = -η 3 * ν 2 := by
  simp [asvKinematicsMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem asvKinematicsMatrix_mulVec_three (η : EuclideanSpace ℝ (Fin 4))
    (ν : EuclideanSpace ℝ (Fin 3)) :
    (asvKinematicsMatrix η).mulVec ν.ofLp 3 = η 2 * ν 2 := by
  simp [asvKinematicsMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma stdOrientation_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm u v =
      u 0 * v 1 - u 1 * v 0 := by
  rw [Orientation.areaForm_to_volumeForm,
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.volumeForm_robust
      (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp [EuclideanSpace.basisFun_toBasis, Module.Basis.toMatrix_apply, mul_comm]

private lemma stdOrientation_rightAngleRotation (v : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation v =
      WithLp.toLp 2 ![-v 1, v 0] := by
  apply ext_inner_right ℝ
  intro w
  rw [Orientation.inner_rightAngleRotation_left, stdOrientation_areaForm]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- At trigonometric heading `η = [x, y, cos ψ, sin ψ]`, the upper-left `2 × 2` block of
`asvKinematicsMatrix η` matches Mathlib's planar rotation
`(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rotation (ψ : Real.Angle)` and the
heading rows match `d/dt (cos ψ, sin ψ) = (-r sin ψ, r cos ψ)` (`example.tex:111-125`). -/
theorem asvKinematicsMatrix_of_trig (x y ψ : ℝ) (ν : EuclideanSpace ℝ (Fin 3)) :
    let η : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x, y, Real.cos ψ, Real.sin ψ]
    WithLp.toLp 2 ![(asvKinematicsMatrix η).mulVec ν.ofLp 0,
        (asvKinematicsMatrix η).mulVec ν.ofLp 1] =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rotation (ψ : Real.Angle)
        (WithLp.toLp 2 ![ν 0, ν 1]) ∧
    (asvKinematicsMatrix η).mulVec ν.ofLp 2 = -ν 2 * Real.sin ψ ∧
    (asvKinematicsMatrix η).mulVec ν.ofLp 3 = ν 2 * Real.cos ψ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
      stdOrientation_rightAngleRotation]
    ext i
    fin_cases i <;> simp [sub_eq_add_neg, add_comm]
  · simp [mul_comm]
  · simp [mul_comm]

/-- Along any curve satisfying `η̇(t) = J(η(t)) ν(t)` at `t`, the derivative of the complex
heading squared modulus `z_r(t)² + z_i(t)²` vanishes identically. -/
theorem hasDerivAt_asvHeadingNormSq_zero
    {η : ℝ → EuclideanSpace ℝ (Fin 4)} {ν : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hη : HasDerivAt η (WithLp.toLp 2 ((asvKinematicsMatrix (η t)).mulVec (ν t).ofLp)) t) :
    HasDerivAt (fun s ↦ (η s 2) ^ 2 + (η s 3) ^ 2) 0 t := by
  let p₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 2
  let p₃ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) 3
  have hd₂ : HasDerivAt (fun s ↦ η s 2) (-η t 3 * ν t 2) t := by
    have hv : p₂ (WithLp.toLp 2 ((asvKinematicsMatrix (η t)).mulVec (ν t).ofLp)) =
        -η t 3 * ν t 2 := by
      simp [p₂]
    exact hv ▸ p₂.hasFDerivAt.comp_hasDerivAt t hη
  have hd₃ : HasDerivAt (fun s ↦ η s 3) (η t 2 * ν t 2) t := by
    have hv : p₃ (WithLp.toLp 2 ((asvKinematicsMatrix (η t)).mulVec (ν t).ofLp)) =
        η t 2 * ν t 2 := by
      simp [p₃]
    exact hv ▸ p₃.hasFDerivAt.comp_hasDerivAt t hη
  have hsum : HasDerivAt (fun s ↦ (η s 2) ^ 2 + (η s 3) ^ 2)
      ((-η t 3 * ν t 2) * η t 2 + η t 2 * (-η t 3 * ν t 2) +
        ((η t 2 * ν t 2) * η t 3 + η t 3 * (η t 2 * ν t 2))) t := by
    have hsq : (fun s ↦ (η s 2) ^ 2 + (η s 3) ^ 2) =
        fun s ↦ η s 2 * η s 2 + η s 3 * η s 3 := by
      funext s
      simp only [sq]
    rw [hsq]
    exact (hd₂.mul hd₂).add (hd₃.mul hd₃)
  have hzero : (-η t 3 * ν t 2) * η t 2 + η t 2 * (-η t 3 * ν t 2) +
      ((η t 2 * ν t 2) * η t 3 + η t 3 * (η t 2 * ν t 2)) = 0 := by
    ring
  exact hzero ▸ hsum

/-- Unit-circle heading invariant (`|z| = 1`, `example.tex:98`): if `η̇ = J(η) ν` holds on a
preconnected set `s` containing `t₀` and `t`, and `(η t₀ 2)² + (η t₀ 3)² = 1`, then
`(η t 2)² + (η t 3)² = 1`. -/
theorem asvUnitHeading_invariant
    {η : ℝ → EuclideanSpace ℝ (Fin 4)} {ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : Set ℝ} (hs : IsPreconnected s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hη : ∀ τ ∈ s, HasDerivAt η (WithLp.toLp 2 ((asvKinematicsMatrix (η τ)).mulVec (ν τ).ofLp)) τ)
    (hinit : (η t₀ 2) ^ 2 + (η t₀ 3) ^ 2 = 1) :
    (η t 2) ^ 2 + (η t 3) ^ 2 = 1 := by
  let g : ℝ → ℝ := fun τ ↦ (η τ 2) ^ 2 + (η τ 3) ^ 2
  have hg_const : ∀ a b : ℝ, a ∈ s → b ∈ s → a < b → g b = g a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ s := hs.ordConnected.out ha hb
    let h : ℝ → ℝ := fun τ ↦ g τ * (b - a) - (g b - g a) * τ
    have h_eq : h a = h b := by
      dsimp [h]
      ring
    have hh_deriv : ∀ τ ∈ Icc a b, HasDerivAt h (0 * (b - a) - (g b - g a) * 1) τ := by
      intro τ hτ
      have hgτ := hasDerivAt_asvHeadingNormSq_zero (hη τ (hsub hτ))
      exact (hgτ.mul_const (b - a)).sub ((hasDerivAt_id τ).const_mul (g b - g a))
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_zero hab
      (fun τ hτ ↦ (hh_deriv τ hτ).continuousAt.continuousWithinAt) h_eq
      (fun τ hτ ↦ hh_deriv τ ⟨hτ.1.le, hτ.2.le⟩)
    linarith
  have hg_eq : g t = g t₀ := by
    rcases lt_trichotomy t₀ t with hlt | rfl | hgt
    · exact hg_const t₀ t ht₀ ht hlt
    · rfl
    · exact (hg_const t t₀ ht ht₀ hgt).symm
  exact hg_eq.trans hinit

/-- Rigid-body plus added inertia matrix `M` of the milliAmpere vessel (`eq. (20)`). -/
def milliAmpereMass : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2138, 2528, 3942]

/-- Definitional unfolding of `milliAmpereMass`. -/
theorem milliAmpereMass_def :
    milliAmpereMass = Matrix.diagonal ![2138, 2528, 3942] := by
  rfl

/-- Inverse inertia matrix `M⁻¹` of the milliAmpere vessel. -/
noncomputable def milliAmpereMassInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 / 2138, 1 / 2528, 1 / 3942]

/-- Definitional unfolding of `milliAmpereMassInv`. -/
theorem milliAmpereMassInv_def :
    milliAmpereMassInv = Matrix.diagonal ![1 / 2138, 1 / 2528, 1 / 3942] := by
  rfl

/-- `M * M⁻¹ = I` for the milliAmpere inertia matrix. -/
theorem milliAmpereMass_mul_inv : milliAmpereMass * milliAmpereMassInv = 1 := by
  rw [milliAmpereMass_def, milliAmpereMassInv_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `M⁻¹ * M = I` for the milliAmpere inertia matrix. -/
theorem milliAmpereMassInv_mul : milliAmpereMassInv * milliAmpereMass = 1 := by
  rw [milliAmpereMass_def, milliAmpereMassInv_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Coriolis-centripetal matrix `C(ν)` for the milliAmpere vessel (`eq. (21)`). -/
def milliAmpereCoriolis (ν : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => -2528 * ν 1
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 2138 * ν 0
    | 2, 0 => 2528 * ν 1
    | 2, 1 => -2138 * ν 0
    | 2, 2 => 0

/-- Definitional unfolding of `milliAmpereCoriolis`. -/
theorem milliAmpereCoriolis_def (ν : EuclideanSpace ℝ (Fin 3)) :
    milliAmpereCoriolis ν = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 0, 2 => -2528 * ν 1
      | 1, 0 => 0
      | 1, 1 => 0
      | 1, 2 => 2138 * ν 0
      | 2, 0 => 2528 * ν 1
      | 2, 1 => -2138 * ν 0
      | 2, 2 => 0 := by
  rfl

/-- Skew-symmetry `C(ν)ᵀ = -C(ν)` of the milliAmpere Coriolis matrix. -/
theorem milliAmpereCoriolis_transpose (ν : EuclideanSpace ℝ (Fin 3)) :
    Matrix.transpose (milliAmpereCoriolis ν) = -milliAmpereCoriolis ν := by
  rw [milliAmpereCoriolis_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Energy neutrality `νᵀ C(ν) ν = 0` of the milliAmpere Coriolis matrix. -/
theorem milliAmpereCoriolis_skew_energy (ν : EuclideanSpace ℝ (Fin 3)) :
    dotProduct ν.ofLp ((milliAmpereCoriolis ν).mulVec ν.ofLp) = 0 := by
  simp only [milliAmpereCoriolis_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.of_apply, Fin.isValue]
  ring

/-- Linear-plus-quadratic hydrodynamic damping matrix `D(ν)` for the milliAmpere vessel
(`eq. (21)`). -/
def milliAmpereDamping (ν : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![10.3 + 114.6 * |ν 0|, 13 + 200.8 * |ν 1|, 201 + 424.1 * |ν 2|]

/-- Definitional unfolding of `milliAmpereDamping`. -/
theorem milliAmpereDamping_def (ν : EuclideanSpace ℝ (Fin 3)) :
    milliAmpereDamping ν =
      Matrix.diagonal ![10.3 + 114.6 * |ν 0|, 13 + 200.8 * |ν 1|, 201 + 424.1 * |ν 2|] := by
  rfl

/-- Componentwise expansion of `C(ν) ν + D(ν) ν` matching `eq. (21)` (`2528 - 2138 = 390`). -/
theorem milliAmpere_coriolis_add_damping_mulVec (ν : EuclideanSpace ℝ (Fin 3)) :
    (milliAmpereCoriolis ν).mulVec ν.ofLp + (milliAmpereDamping ν).mulVec ν.ofLp =
      ![10.3 * ν 0 + 114.6 * |ν 0| * ν 0 - 2528 * ν 1 * ν 2,
        13 * ν 1 + 200.8 * |ν 1| * ν 1 + 2138 * ν 0 * ν 2,
        201 * ν 2 + 424.1 * |ν 2| * ν 2 + 390 * ν 0 * ν 1] := by
  have h0 : ((milliAmpereCoriolis ν).mulVec ν.ofLp + (milliAmpereDamping ν).mulVec ν.ofLp) 0 =
      10.3 * ν 0 + 114.6 * |ν 0| * ν 0 - 2528 * ν 1 * ν 2 := by
    simp [milliAmpereCoriolis_def, milliAmpereDamping_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have h1 : ((milliAmpereCoriolis ν).mulVec ν.ofLp + (milliAmpereDamping ν).mulVec ν.ofLp) 1 =
      13 * ν 1 + 200.8 * |ν 1| * ν 1 + 2138 * ν 0 * ν 2 := by
    simp [milliAmpereCoriolis_def, milliAmpereDamping_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have h2 : ((milliAmpereCoriolis ν).mulVec ν.ofLp + (milliAmpereDamping ν).mulVec ν.ofLp) 2 =
      201 * ν 2 + 424.1 * |ν 2| * ν 2 + 390 * ν 0 * ν 1 := by
    simp [milliAmpereCoriolis_def, milliAmpereDamping_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Azimuth thruster generalized force vector `τ(u₁, u₂)` (`eq. (22)`, `example.tex:157-163`). -/
noncomputable def azimuthThrust (u : ASVControl) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u.1 * Real.cos u.2, u.1 * Real.sin u.2, -2 * u.1 * Real.sin u.2]

/-- Definitional unfolding of `azimuthThrust`. -/
theorem azimuthThrust_def (u : ASVControl) :
    azimuthThrust u =
      WithLp.toLp 2 ![u.1 * Real.cos u.2, u.1 * Real.sin u.2, -2 * u.1 * Real.sin u.2] := by
  rfl

@[simp]
theorem azimuthThrust_apply_zero (u : ASVControl) : azimuthThrust u 0 = u.1 * Real.cos u.2 := by
  rfl

@[simp]
theorem azimuthThrust_apply_one (u : ASVControl) : azimuthThrust u 1 = u.1 * Real.sin u.2 := by
  rfl

@[simp]
theorem azimuthThrust_apply_two (u : ASVControl) :
    azimuthThrust u 2 = -2 * u.1 * Real.sin u.2 := by
  rfl

/-- Admissible control box `0 ≤ u₁ ≤ 400` and `-π/4 ≤ u₂ ≤ π/4` (`example.tex:164`). -/
def milliAmpereControlSet : Set ASVControl :=
  {u | 0 ≤ u.1 ∧ u.1 ≤ 400 ∧ -(Real.pi / 4) ≤ u.2 ∧ u.2 ≤ Real.pi / 4}

/-- Definitional unfolding of `milliAmpereControlSet`. -/
theorem milliAmpereControlSet_def :
    milliAmpereControlSet =
      {u | 0 ≤ u.1 ∧ u.1 ≤ 400 ∧ -(Real.pi / 4) ≤ u.2 ∧ u.2 ≤ Real.pi / 4} := by
  rfl

/-- Right-hand side vector field of the 3-DOF milliAmpere ASV model (`eqs. (17)–(18)`):
`η̇ = J(η) ν` and `ν̇ = M⁻¹ (τ(u) - C(ν) ν - D(ν) ν)`. -/
noncomputable def asvDynamics (s : ASVState) (u : ASVControl) : ASVState :=
  (WithLp.toLp 2 ((asvKinematicsMatrix s.1).mulVec s.2.ofLp),
   WithLp.toLp 2 (milliAmpereMassInv.mulVec
     ((azimuthThrust u).ofLp - (milliAmpereCoriolis s.2).mulVec s.2.ofLp -
       (milliAmpereDamping s.2).mulVec s.2.ofLp)))

/-- Definitional unfolding of `asvDynamics`. -/
theorem asvDynamics_def (s : ASVState) (u : ASVControl) :
    asvDynamics s u =
      (WithLp.toLp 2 ((asvKinematicsMatrix s.1).mulVec s.2.ofLp),
       WithLp.toLp 2 (milliAmpereMassInv.mulVec
         ((azimuthThrust u).ofLp - (milliAmpereCoriolis s.2).mulVec s.2.ofLp -
           (milliAmpereDamping s.2).mulVec s.2.ofLp))) := by
  rfl

/-- Velocity dynamics satisfy `M ν̇ + C(ν) ν + D(ν) ν = τ(u)` (`eq. (18)`). -/
theorem milliAmpereMass_mulVec_asvDynamics_snd (s : ASVState) (u : ASVControl) :
    milliAmpereMass.mulVec (asvDynamics s u).2.ofLp +
      (milliAmpereCoriolis s.2).mulVec s.2.ofLp +
      (milliAmpereDamping s.2).mulVec s.2.ofLp = (azimuthThrust u).ofLp := by
  rw [asvDynamics_def, Matrix.mulVec_mulVec, milliAmpereMass_mul_inv, Matrix.one_mulVec]
  abel

end ASVModel

/-! ### Section 3: Optimization Objectives, Admissible Heuristics, and Smooth Surrogates -/

section ASVObjectives

/-- Kinematic planar speed identity (`eq. (27)`): on the unit circle `z_r² + z_i² = 1`,
`(z_r u - z_i v)² + (z_i u + z_r v)² = u² + v²`. -/
theorem asv_planar_speed_sq {z_r z_i u v : ℝ} (hz : z_r ^ 2 + z_i ^ 2 = 1) :
    (z_r * u - z_i * v) ^ 2 + (z_i * u + z_r * v) ^ 2 = u ^ 2 + v ^ 2 := by
  linear_combination (u ^ 2 + v ^ 2) * hz

private lemma norm_asvPosCLM_asvDynamics_of_unitHeading {s : ASVState}
    (hz : (s.1 2) ^ 2 + (s.1 3) ^ 2 = 1) (u : ASVControl) :
    ‖asvPosCLM (asvDynamics s u)‖ = Real.sqrt ((s.2 0) ^ 2 + (s.2 1) ^ 2) := by
  have hsq : ‖asvPosCLM (asvDynamics s u)‖ ^ 2 = (s.2 0) ^ 2 + (s.2 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue]
    change (asvDynamics s u).1 0 * (asvDynamics s u).1 0 +
      (asvDynamics s u).1 1 * (asvDynamics s u).1 1 = (s.2 0) ^ 2 + (s.2 1) ^ 2
    simp only [asvDynamics_def, WithLp.ofLp_toLp, asvKinematicsMatrix_mulVec_zero,
      asvKinematicsMatrix_mulVec_one, ← sq]
    exact asv_planar_speed_sq hz
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Minimum-time instantaneous cost `J(x, u, t) = 1` (`eq. (23)`). -/
def asvTimeCost (_s : ASVState) (_u : ASVControl) : ℝ := 1

/-- Definitional unfolding of `asvTimeCost`. -/
theorem asvTimeCost_def (s : ASVState) (u : ASVControl) : asvTimeCost s u = 1 := by
  rfl

/-- Minimum-time straight-line heuristic `dist(pos(x_N), pos(x_f)) / U_max` (`eq. (25)`). -/
noncomputable def asvTimeHeuristic (U_max : ℝ) (s₁ s₂ : ASVState) : ℝ :=
  dist (asvPos s₁) (asvPos s₂) / U_max

/-- Definitional unfolding of `asvTimeHeuristic`. -/
theorem asvTimeHeuristic_def (U_max : ℝ) (s₁ s₂ : ASVState) :
    asvTimeHeuristic U_max s₁ s₂ = dist (asvPos s₁) (asvPos s₂) / U_max := by
  rfl

/-- Minimum-time ASV optimal trajectory planning problem (`eqs. (23)–(24)`). -/
noncomputable def asvTimeProblem {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    ControlProblem ASVState ASVControl Tri where
  f := asvDynamics
  J := fun _ s u ↦ asvTimeCost s u
  stateSet := stateSet
  controlSet := milliAmpereControlSet
  pos := asvPos
  tri := tri
  adj := adj
  t₀ := 0

/-- Definitional unfolding of `asvTimeProblem`. -/
theorem asvTimeProblem_def {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    asvTimeProblem tri adj stateSet =
      { f := asvDynamics
        J := fun _ s u ↦ asvTimeCost s u
        stateSet := stateSet
        controlSet := milliAmpereControlSet
        pos := asvPos
        tri := tri
        adj := adj
        t₀ := 0 } := by
  rfl

/-- Admissibility of `asvTimeHeuristic U_max` when `0 < U_max` and every state in `stateSet` has
unit heading `(z_r² + z_i² = 1)` and linear speed `√(u² + v²) ≤ U_max` (`example.tex:203-207`). -/
theorem asvTimeHeuristic_admissible {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) {stateSet : Set ASVState} {U_max : ℝ} (hU : 0 < U_max)
    (hunit : ∀ s ∈ stateSet, (s.1 2) ^ 2 + (s.1 3) ^ 2 = 1)
    (hspeed : ∀ s ∈ stateSet, Real.sqrt ((s.2 0) ^ 2 + (s.2 1) ^ 2) ≤ U_max) :
    (asvTimeProblem tri adj stateSet).IsAdmissibleHeuristic (asvTimeHeuristic U_max) := by
  have hAut : (asvTimeProblem tri adj stateSet).IsAutonomous := by
    rw [ControlProblem.isAutonomous_def]
    intro _ _ _
    rfl
  have hadm := admissibleHeuristic_of_pos_bound hAut (L := asvPosCLM) (fun _ ↦ rfl) hU
    fun s u hs _ ↦ by
      simp only [asvTimeProblem_def, asvTimeCost_def, mul_one]
      rw [norm_asvPosCLM_asvDynamics_of_unitHeading (hunit s hs) u]
      exact hspeed s hs
  rw [ControlProblem.isAdmissibleHeuristic_def] at hadm ⊢
  intro x_M x_f S hS
  simpa [asvTimeHeuristic_def, asvTimeProblem_def] using hadm x_M x_f S hS

/-- Minimum-distance instantaneous arc-length cost `J(x, u, t) = √(u² + v²)` (`eq. (28)`). -/
noncomputable def asvDistCost (s : ASVState) (_u : ASVControl) : ℝ :=
  Real.sqrt ((s.2 0) ^ 2 + (s.2 1) ^ 2)

/-- Definitional unfolding of `asvDistCost`. -/
theorem asvDistCost_def (s : ASVState) (u : ASVControl) :
    asvDistCost s u = Real.sqrt ((s.2 0) ^ 2 + (s.2 1) ^ 2) := by
  rfl

/-- Smooth surrogate `√(u² + v² + ε)` for minimum distance (`eq. (30)`). -/
noncomputable def asvSmoothDistCost (ε : ℝ) (s : ASVState) (_u : ASVControl) : ℝ :=
  Real.sqrt ((s.2 0) ^ 2 + (s.2 1) ^ 2 + ε)

/-- Definitional unfolding of `asvSmoothDistCost`. -/
theorem asvSmoothDistCost_def (ε : ℝ) (s : ASVState) (u : ASVControl) :
    asvSmoothDistCost ε s u = Real.sqrt ((s.2 0) ^ 2 + (s.2 1) ^ 2 + ε) := by
  rfl

/-- Strict domination `√(u² + v²) < √(u² + v² + ε)` for `0 < ε`. -/
theorem sqrt_uv_lt_smooth {u v ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (u ^ 2 + v ^ 2) < Real.sqrt (u ^ 2 + v ^ 2 + ε) :=
  Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- Smooth distance integrand strictly upper-bounds `asvDistCost` for `0 < ε`. -/
theorem asvDistCost_lt_smooth (s : ASVState) (u : ASVControl) {ε : ℝ} (hε : 0 < ε) :
    asvDistCost s u < asvSmoothDistCost ε s u :=
  sqrt_uv_lt_smooth hε

/-- Minimum-distance straight-line Euclidean heuristic `dist(pos(x_N), pos(x_f))` (`eq. (31)`). -/
noncomputable def asvDistHeuristic (s₁ s₂ : ASVState) : ℝ :=
  dist (asvPos s₁) (asvPos s₂)

/-- Definitional unfolding of `asvDistHeuristic`. -/
theorem asvDistHeuristic_def (s₁ s₂ : ASVState) :
    asvDistHeuristic s₁ s₂ = dist (asvPos s₁) (asvPos s₂) := by
  rfl

/-- Minimum-distance ASV optimal trajectory planning problem (`eqs. (28)–(29)`). -/
noncomputable def asvDistProblem {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    ControlProblem ASVState ASVControl Tri where
  f := asvDynamics
  J := fun _ s u ↦ asvDistCost s u
  stateSet := stateSet
  controlSet := milliAmpereControlSet
  pos := asvPos
  tri := tri
  adj := adj
  t₀ := 0

/-- Definitional unfolding of `asvDistProblem`. -/
theorem asvDistProblem_def {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    asvDistProblem tri adj stateSet =
      { f := asvDynamics
        J := fun _ s u ↦ asvDistCost s u
        stateSet := stateSet
        controlSet := milliAmpereControlSet
        pos := asvPos
        tri := tri
        adj := adj
        t₀ := 0 } := by
  rfl

/-- Admissibility of `asvDistHeuristic` when every state in `stateSet` has unit heading
`(z_r² + z_i² = 1)` (`example.tex:239-243`). -/
theorem asvDistHeuristic_admissible {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) {stateSet : Set ASVState}
    (hunit : ∀ s ∈ stateSet, (s.1 2) ^ 2 + (s.1 3) ^ 2 = 1) :
    (asvDistProblem tri adj stateSet).IsAdmissibleHeuristic asvDistHeuristic := by
  have hAut : (asvDistProblem tri adj stateSet).IsAutonomous := by
    rw [ControlProblem.isAutonomous_def]
    intro _ _ _
    rfl
  have hadm := admissibleHeuristic_of_pos_bound hAut (L := asvPosCLM) (fun _ ↦ rfl) zero_lt_one
    fun s u hs _ ↦ by
      simp only [asvDistProblem_def, asvDistCost_def, one_mul]
      rw [norm_asvPosCLM_asvDynamics_of_unitHeading (hunit s hs) u]
  rw [ControlProblem.isAdmissibleHeuristic_def] at hadm ⊢
  intro x_M x_f S hS
  simpa [asvDistHeuristic_def, asvDistProblem_def] using hadm x_M x_f S hS

/-- Minimum-energy absolute instantaneous power cost `|X u| + |Y v| + |N r|` (`eq. (33)`). -/
noncomputable def asvEnergyCost (s : ASVState) (u : ASVControl) : ℝ :=
  |azimuthThrust u 0 * s.2 0| + |azimuthThrust u 1 * s.2 1| + |azimuthThrust u 2 * s.2 2|

/-- Definitional unfolding of `asvEnergyCost`. -/
theorem asvEnergyCost_def (s : ASVState) (u : ASVControl) :
    asvEnergyCost s u =
      |azimuthThrust u 0 * s.2 0| +
        |azimuthThrust u 1 * s.2 1| + |azimuthThrust u 2 * s.2 2| := by
  rfl

/-- Smooth surrogate `√((X u)² + ε) + √((Y v)² + ε) + √((N r)² + ε)` for minimum energy
(`eq. (35)`). -/
noncomputable def asvSmoothEnergyCost (ε : ℝ) (s : ASVState) (u : ASVControl) : ℝ :=
  Real.sqrt ((azimuthThrust u 0 * s.2 0) ^ 2 + ε) +
    Real.sqrt ((azimuthThrust u 1 * s.2 1) ^ 2 + ε) +
    Real.sqrt ((azimuthThrust u 2 * s.2 2) ^ 2 + ε)

/-- Definitional unfolding of `asvSmoothEnergyCost`. -/
theorem asvSmoothEnergyCost_def (ε : ℝ) (s : ASVState) (u : ASVControl) :
    asvSmoothEnergyCost ε s u =
      Real.sqrt ((azimuthThrust u 0 * s.2 0) ^ 2 + ε) +
        Real.sqrt ((azimuthThrust u 1 * s.2 1) ^ 2 + ε) +
        Real.sqrt ((azimuthThrust u 2 * s.2 2) ^ 2 + ε) := by
  rfl

/-- Strict domination `|w| < √(w² + ε)` for `0 < ε` (`example.tex:260-263`). -/
theorem abs_lt_sqrt_sq_add_eps (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |w| < Real.sqrt (w ^ 2 + ε) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)

/-- Smooth energy integrand strictly upper-bounds `asvEnergyCost` for `0 < ε`. -/
theorem asvEnergyCost_lt_smooth (s : ASVState) (u : ASVControl) {ε : ℝ} (hε : 0 < ε) :
    asvEnergyCost s u < asvSmoothEnergyCost ε s u := by
  rw [asvEnergyCost_def, asvSmoothEnergyCost_def]
  exact add_lt_add (add_lt_add (abs_lt_sqrt_sq_add_eps _ hε) (abs_lt_sqrt_sq_add_eps _ hε))
    (abs_lt_sqrt_sq_add_eps _ hε)

/-- Zero heuristic `h(x_N, x_f) = 0` for minimum energy (`eq. (36)`, `example.tex:265-269`). -/
def asvEnergyHeuristic (_s₁ _s₂ : ASVState) : ℝ := 0

/-- Definitional unfolding of `asvEnergyHeuristic`. -/
theorem asvEnergyHeuristic_def (s₁ s₂ : ASVState) : asvEnergyHeuristic s₁ s₂ = 0 := by
  rfl

/-- Minimum-energy ASV optimal trajectory planning problem (`eqs. (33)–(34)`). -/
noncomputable def asvEnergyProblem {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    ControlProblem ASVState ASVControl Tri where
  f := asvDynamics
  J := fun _ s u ↦ asvEnergyCost s u
  stateSet := stateSet
  controlSet := milliAmpereControlSet
  pos := asvPos
  tri := tri
  adj := adj
  t₀ := 0

/-- Definitional unfolding of `asvEnergyProblem`. -/
theorem asvEnergyProblem_def {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    asvEnergyProblem tri adj stateSet =
      { f := asvDynamics
        J := fun _ s u ↦ asvEnergyCost s u
        stateSet := stateSet
        controlSet := milliAmpereControlSet
        pos := asvPos
        tri := tri
        adj := adj
        t₀ := 0 } := by
  rfl

/-- The zero heuristic is admissible for the minimum-energy ASV problem (`example.tex:269`). -/
theorem asvEnergyHeuristic_admissible {Tri : Type*}
    (tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (adj : SimpleGraph Tri) (stateSet : Set ASVState) :
    (asvEnergyProblem tri adj stateSet).IsAdmissibleHeuristic asvEnergyHeuristic := by
  have hNonneg : (asvEnergyProblem tri adj stateSet).NonnegCost := by
    rw [ControlProblem.nonnegCost_def]
    intro _ s u
    simp only [asvEnergyProblem_def, asvEnergyCost_def]
    positivity
  rw [ControlProblem.isAdmissibleHeuristic_def]
  intro x_M x_f S _
  simpa [asvEnergyHeuristic_def] using
    (asvEnergyProblem tri adj stateSet).fixedValue_nonneg hNonneg x_M S x_f

end ASVObjectives

/-! ### Section 4: Trajectory Curvature -/

section TrajectoryCurvature

/-- Coordinate formula for planar trajectory curvature
`κ(t) = (ẋ ÿ - ẏ ẍ) / (ẋ² + ẏ²)^(3/2)` (Eq. `(37)`, `example.tex:279-281`). -/
noncomputable def planarTrajectoryCurvature (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t) /
    ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `planarTrajectoryCurvature`. -/
theorem planarTrajectoryCurvature_def (x y : ℝ → ℝ) (t : ℝ) :
    planarTrajectoryCurvature x y t =
      (deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t) /
        ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2) := by
  rfl

private lemma deriv_coord_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (i : Fin 2) :
    deriv (fun s ↦ γ s i) t = deriv γ t i := by
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  exact (proj.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

private lemma deriv_deriv_coord_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s) (hγ₂ : DifferentiableAt ℝ (deriv γ) t)
    (i : Fin 2) :
    deriv (deriv (fun s ↦ γ s i)) t = deriv (deriv γ) t i := by
  have hev : deriv (fun s ↦ γ s i) =ᶠ[𝓝 t] fun s ↦ deriv γ s i :=
    hγ₁.mono fun s hs ↦ deriv_coord_eq hs i
  rw [hev.deriv_eq]
  exact deriv_coord_eq hγ₂ i

/-- Coordinate trajectory curvature `planarTrajectoryCurvature` agrees identically with
Mathlib's `Orientation.areaForm` curvature quotient `areaForm γ' γ'' / ‖γ'‖³` (Eq. `(37)`). -/
theorem planarTrajectoryCurvature_eq_areaForm_div_norm_cube
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s) (hγ₂ : DifferentiableAt ℝ (deriv γ) t) :
    planarTrajectoryCurvature (fun s ↦ γ s 0) (fun s ↦ γ s 1) t =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm
        (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3 := by
  have h0 : deriv (fun s ↦ γ s 0) t = deriv γ t 0 := deriv_coord_eq hγ₁.self_of_nhds 0
  have h1 : deriv (fun s ↦ γ s 1) t = deriv γ t 1 := deriv_coord_eq hγ₁.self_of_nhds 1
  have hd0 : deriv (deriv (fun s ↦ γ s 0)) t = deriv (deriv γ) t 0 :=
    deriv_deriv_coord_eq hγ₁ hγ₂ 0
  have hd1 : deriv (deriv (fun s ↦ γ s 1)) t = deriv (deriv γ) t 1 :=
    deriv_deriv_coord_eq hγ₁ hγ₂ 1
  have hnorm_sq : (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 = ‖deriv γ t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue, sq]
  have hden : ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2) ^ ((3 : ℝ) / 2) = ‖deriv γ t‖ ^ 3 := by
    rw [hnorm_sq, ← Real.rpow_natCast ‖deriv γ t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [planarTrajectoryCurvature_def, stdOrientation_areaForm, h0, h1, hd0, hd1, hden]

end TrajectoryCurvature

end Papers.arxiv_2010_14428
