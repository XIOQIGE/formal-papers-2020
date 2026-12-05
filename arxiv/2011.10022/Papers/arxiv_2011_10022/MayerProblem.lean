module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Switch Point Schedules, Mayer Optimal Control, and Differential Grönwall Estimates

Foundational definitions and preliminary analytical lemmas for Aghaee and Hager's Switch Point
Algorithm (`arXiv:2011.10022`) under standard Lean axioms: ordered partitions and switch-point
schedules, Mayer problem trajectories and dual costates, Pontryagin minimum principle and
control-affine box switching optimality, singular interval iterated derivative vanishing,
Rademacher norm differentiability, and scalar differential Grönwall estimates.

## Main declarations

* `IsOrderedPartition`, `clampSchedule`, `IsSwitchSchedule`, `uniformSwitchSchedule`.
* `mayerHamiltonian`, `IsMayerTrajectory`, `IsMayerCostateSol`, `IsPontryaginMinimum`,
  `switchingFunction`, `switchingCoord`, `boxSet`, `forall_mem_boxSet_mayerHamiltonian_le_iff`,
  `hasDerivAt_and_iteratedDeriv_eq_zero_of_eq_zero_on_Icc`.
* `lipschitzOnWith_norm_comp`, `abs_deriv_norm_le_of_hasDerivAt`,
  `ae_differentiableAt_and_deriv_norm_le`, `le_exp_mul_add_of_ae_deriv_le_Icc`,
  `le_exp_mul_add_of_ae_deriv_le`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`):
  * Section 1 (`\label{CP}`, `\label{p}`, lines 147–220, 484–486): schedules, Mayer problem,
    costate equation, minimum principle, box switching, and singular interval derivative vanishing.
  * Section 2 (`\label{Lip}`, `\label{deriv0}`, `\label{gronwall}`, `\label{gronwallbound}`,
    lines 551–610): Lipschitz norm derivative bound and scalar differential Grönwall inequality.
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Ordered partitions and switch-point schedules -/

section SwitchSchedules

/-- An ordered `(k + 2)`-point partition `s : Fin (k + 2) → ℝ` of `[a, b]` satisfies `s 0 = a`,
`s (Fin.last (k + 1)) = b`, and `Monotone s`, allowing zero-length subintervals. -/
def IsOrderedPartition {k : ℕ} (a b : ℝ) (s : Fin (k + 2) → ℝ) : Prop :=
  s 0 = a ∧ s (Fin.last (k + 1)) = b ∧ Monotone s
/-- Definitional unfolding of `IsOrderedPartition`. -/
theorem isOrderedPartition_def {k : ℕ} (a b : ℝ) (s : Fin (k + 2) → ℝ) :
    IsOrderedPartition a b s = (s 0 = a ∧ s (Fin.last (k + 1)) = b ∧ Monotone s) := by rfl
@[simp, grind =] theorem isOrderedPartition_iff {k : ℕ} {a b : ℝ} {s : Fin (k + 2) → ℝ} :
    IsOrderedPartition a b s ↔ s 0 = a ∧ s (Fin.last (k + 1)) = b ∧ Monotone s := Iff.rfl

section OrderedPartitionAccessors
variable {k : ℕ} {a b : ℝ} {s : Fin (k + 2) → ℝ}
theorem IsOrderedPartition.zero_eq (hs : IsOrderedPartition a b s) : s 0 = a := hs.1
theorem IsOrderedPartition.last_eq (hs : IsOrderedPartition a b s) :
    s (Fin.last (k + 1)) = b := hs.2.1
theorem IsOrderedPartition.monotone (hs : IsOrderedPartition a b s) : Monotone s := hs.2.2
theorem IsOrderedPartition.le_horizon (hs : IsOrderedPartition a b s) : a ≤ b :=
  hs.zero_eq ▸ hs.last_eq ▸ hs.monotone (Fin.zero_le _)
theorem IsOrderedPartition.castSucc_le_succ (hs : IsOrderedPartition a b s) (j : Fin (k + 1)) :
    s j.castSucc ≤ s j.succ := hs.monotone j.castSucc_le_succ
theorem IsOrderedPartition.mem_Icc (hs : IsOrderedPartition a b s) (i : Fin (k + 2)) :
    s i ∈ Icc a b :=
  ⟨hs.zero_eq ▸ hs.monotone (Fin.zero_le i), hs.last_eq ▸ hs.monotone (Fin.le_last i)⟩
/-- Every closed interval `[a, b]` equipped with an ordered partition `s` decomposes as the union
of its `k + 1` consecutive closed subintervals `[s j.castSucc, s j.succ]`. -/
theorem IsOrderedPartition.iUnion_Icc {k : ℕ} {a b : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsOrderedPartition a b s) :
    (⋃ j : Fin (k + 1), Icc (s j.castSucc) (s j.succ)) = Icc a b := by
  refine Subset.antisymm (iUnion_subset fun j ↦ Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2) ?_
  induction k generalizing b with
  | zero =>
    intro t ht; exact mem_iUnion.mpr ⟨0, by
      simpa only [Fin.castSucc_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        hs.zero_eq, hs.last_eq] using ht⟩
  | succ k ih =>
    intro t ht; let c := s (Fin.last (k + 1)).castSucc
    rcases le_total t c with htc | hct
    · have hs_init : IsOrderedPartition a c (fun i : Fin (k + 2) ↦ s i.castSucc) :=
        ⟨by simpa only [Fin.castSucc_zero] using hs.zero_eq, rfl,
          fun _ _ hle ↦ hs.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)⟩
      rcases mem_iUnion.mp (ih hs_init ⟨ht.1, htc⟩) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨j.castSucc, by simpa only [Fin.castSucc_succ] using hj⟩
    · exact mem_iUnion.mpr ⟨Fin.last (k + 1), hct,
        by simpa only [Fin.succ_last, hs.last_eq] using ht.2⟩
/-- An almost-everywhere property on `[a, b]` holds iff it holds almost everywhere on each
subinterval `[s j.castSucc, s j.succ]` of an ordered partition `s`. -/
theorem IsOrderedPartition.ae_restrict_Icc_iff {P : ℝ → Prop} (hs : IsOrderedPartition a b s) :
    (∀ᵐ t ∂volume.restrict (Icc a b), P t) ↔
      ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)), P t := by
  rw [← hs.iUnion_Icc, ae_restrict_iUnion_iff]
end OrderedPartitionAccessors

/-- Clamping a schedule `s : Fin (k + 2) → ℝ` below at `t₀` maps `s i` to `max t₀ (s i)`. -/
@[expose] def clampSchedule {k : ℕ} (t₀ : ℝ) (s : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  fun i ↦ max t₀ (s i)
/-- Definitional unfolding of `Papers.«arxiv-2011.10022».clampSchedule`. -/
theorem clampSchedule_def {k : ℕ} (t₀ : ℝ) (s : Fin (k + 2) → ℝ) :
    clampSchedule t₀ s = fun i ↦ max t₀ (s i) := by rfl
@[simp, grind =] theorem clampSchedule_apply {k : ℕ} (t₀ : ℝ) (s : Fin (k + 2) → ℝ)
    (i : Fin (k + 2)) : clampSchedule t₀ s i = max t₀ (s i) := by rfl
/-- Clamping an ordered partition of `[a, b]` at `t₀ ∈ [a, b]` yields an ordered partition of
`[t₀, b]`. -/
theorem IsOrderedPartition.clampSchedule {k : ℕ} {a b t₀ : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsOrderedPartition a b s) (ht₀ : t₀ ∈ Icc a b) :
    IsOrderedPartition t₀ b (Papers.arxiv_2011_10022.clampSchedule t₀ s) :=
  ⟨by simp [hs.zero_eq, max_eq_left ht₀.1], by simp [hs.last_eq, max_eq_right ht₀.2],
   fun _ _ hle ↦ max_le_max_left t₀ (hs.monotone hle)⟩

/-- A switch-point schedule `s : Fin (k + 2) → ℝ` on `[0, T]` satisfies
`0 = s 0 < s 1 < ⋯ < s k < s (k + 1) = T`. -/
def IsSwitchSchedule {k : ℕ} (T : ℝ) (s : Fin (k + 2) → ℝ) : Prop :=
  s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s
/-- Definitional unfolding of `IsSwitchSchedule`. -/
theorem isSwitchSchedule_def {k : ℕ} (T : ℝ) (s : Fin (k + 2) → ℝ) :
    IsSwitchSchedule T s = (s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s) := by rfl
@[simp, grind =] theorem isSwitchSchedule_iff {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ} :
    IsSwitchSchedule T s ↔ s 0 = 0 ∧ s (Fin.last (k + 1)) = T ∧ StrictMono s := Iff.rfl

section SwitchScheduleAccessors
variable {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
theorem IsSwitchSchedule.zero_eq (hs : IsSwitchSchedule T s) : s 0 = 0 := hs.1
theorem IsSwitchSchedule.last_eq (hs : IsSwitchSchedule T s) : s (Fin.last (k + 1)) = T := hs.2.1
theorem IsSwitchSchedule.strictMono (hs : IsSwitchSchedule T s) : StrictMono s := hs.2.2
theorem IsSwitchSchedule.isOrderedPartition (hs : IsSwitchSchedule T s) :
    IsOrderedPartition 0 T s := ⟨hs.zero_eq, hs.last_eq, hs.strictMono.monotone⟩
theorem IsSwitchSchedule.pos_horizon (hs : IsSwitchSchedule T s) : 0 < T :=
  hs.zero_eq ▸ hs.last_eq ▸ hs.strictMono (Fin.pos_iff_ne_zero.mpr Fin.last_pos.ne')
theorem IsSwitchSchedule.nonneg_horizon (hs : IsSwitchSchedule T s) : 0 ≤ T := hs.pos_horizon.le
theorem IsSwitchSchedule.castSucc_lt_succ (hs : IsSwitchSchedule T s) (j : Fin (k + 1)) :
    s j.castSucc < s j.succ := hs.strictMono j.castSucc_lt_succ
theorem IsSwitchSchedule.castSucc_le_succ (hs : IsSwitchSchedule T s) (j : Fin (k + 1)) :
    s j.castSucc ≤ s j.succ := (hs.castSucc_lt_succ j).le
theorem IsSwitchSchedule.mem_Icc (hs : IsSwitchSchedule T s) (i : Fin (k + 2)) : s i ∈ Icc 0 T :=
  hs.isOrderedPartition.mem_Icc i
theorem IsSwitchSchedule.interior_mem_Ioo (hs : IsSwitchSchedule T s) (j : Fin k) :
    s j.castSucc.succ ∈ Ioo 0 T :=
  ⟨hs.zero_eq ▸ hs.strictMono (Fin.succ_pos _),
   hs.last_eq ▸ hs.strictMono (by
     rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
     exact Nat.succ_lt_succ j.isLt)⟩
end SwitchScheduleAccessors

/-- The uniform `(k + 2)`-point schedule `i ↦ i * T / (k + 1)` on `[0, T]`. -/
noncomputable def uniformSwitchSchedule (k : ℕ) (T : ℝ) : Fin (k + 2) → ℝ :=
  fun i ↦ ((i : ℕ) : ℝ) * T / ((k : ℝ) + 1)
/-- Definitional unfolding of `uniformSwitchSchedule`. -/
theorem uniformSwitchSchedule_def (k : ℕ) (T : ℝ) :
    uniformSwitchSchedule k T = fun i : Fin (k + 2) ↦ ((i : ℕ) : ℝ) * T / ((k : ℝ) + 1) := by rfl
@[simp, grind =] theorem uniformSwitchSchedule_apply (k : ℕ) (T : ℝ) (i : Fin (k + 2)) :
    uniformSwitchSchedule k T i = ((i : ℕ) : ℝ) * T / ((k : ℝ) + 1) := by rfl
/-- For `0 < T`, the uniform partition is a strictly increasing switch schedule on `[0, T]`. -/
theorem isSwitchSchedule_uniformSwitchSchedule {k : ℕ} {T : ℝ} (hT : 0 < T) :
    IsSwitchSchedule T (uniformSwitchSchedule k T) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨by simp, ?_, fun _ _ hij ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) hk⟩
  simp only [uniformSwitchSchedule_apply, Fin.val_last, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ T hk.ne'
/-- For `0 ≤ T`, the uniform partition is an ordered partition of `[0, T]`. -/
theorem isOrderedPartition_uniformSwitchSchedule {k : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    IsOrderedPartition 0 T (uniformSwitchSchedule k T) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨by simp, ?_, fun _ _ hij ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) hk.le⟩
  simp only [uniformSwitchSchedule_apply, Fin.val_last, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ T hk.ne'
/-- No constant tuple `fun _ ↦ c` can be a valid switch schedule. -/
theorem not_isSwitchSchedule_const (k : ℕ) (T c : ℝ) :
    ¬ IsSwitchSchedule T (fun _ : Fin (k + 2) ↦ c) := fun hs ↦ lt_irrefl c (hs.castSucc_lt_succ 0)
/-- A constant zero tuple is not an ordered partition of `[0, 1]`. -/
theorem not_isOrderedPartition_const_zero_one (k : ℕ) :
    ¬ IsOrderedPartition 0 1 (fun _ : Fin (k + 2) ↦ (0 : ℝ)) := by
  intro hs; have hlast := hs.last_eq; norm_num at hlast
end SwitchSchedules

/-! ### Mayer optimal control problem, costate equation, and box switching optimality -/

section MayerProblem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Type*}
/-- The Pontryagin Hamiltonian `H(x, u, p) = p (f x u)` of a Mayer optimal control problem. -/
def mayerHamiltonian (f : E → U → E) (x : E) (u : U) (p : E →L[ℝ] ℝ) : ℝ := p (f x u)
/-- Definitional unfolding of `mayerHamiltonian`. -/
theorem mayerHamiltonian_def (f : E → U → E) (x : E) (u : U) (p : E →L[ℝ] ℝ) :
    mayerHamiltonian f x u p = p (f x u) := by rfl
@[simp, grind =] theorem mayerHamiltonian_apply (f : E → U → E) (x : E) (u : U) (p : E →L[ℝ] ℝ) :
    mayerHamiltonian f x u p = p (f x u) := by rfl
/-- Zero-costate evaluation of `mayerHamiltonian`. -/
theorem mayerHamiltonian_zero_right (f : E → U → E) (x : E) (u : U) :
    mayerHamiltonian f x u 0 = 0 := by simp
/-- Additivity of `mayerHamiltonian` in the costate argument. -/
theorem mayerHamiltonian_add_right (f : E → U → E) (x : E) (u : U) (p q : E →L[ℝ] ℝ) :
    mayerHamiltonian f x u (p + q) = mayerHamiltonian f x u p + mayerHamiltonian f x u q := by simp
/-- Subtraction linearity of `mayerHamiltonian` in the costate argument. -/
theorem mayerHamiltonian_sub_right (f : E → U → E) (x : E) (u : U) (p q : E →L[ℝ] ℝ) :
    mayerHamiltonian f x u (p - q) = mayerHamiltonian f x u p - mayerHamiltonian f x u q := by simp
/-- Scalar homogeneity of `mayerHamiltonian` in the costate argument. -/
theorem mayerHamiltonian_smul_right (f : E → U → E) (x : E) (u : U) (c : ℝ) (p : E →L[ℝ] ℝ) :
    mayerHamiltonian f x u (c • p) = c * mayerHamiltonian f x u p := by simp
/-- Negation linearity of `mayerHamiltonian` in the costate argument. -/
theorem mayerHamiltonian_neg_right (f : E → U → E) (x : E) (u : U) (p : E →L[ℝ] ℝ) :
    mayerHamiltonian f x u (-p) = -mayerHamiltonian f x u p := by simp

/-- An admissible state-control pair `(x, u)` on `[0, T]` for the Mayer problem satisfies `0 ≤ T`,
absolute continuity of `x` on `[0, T]`, `x 0 = x₀`, `u t ∈ U_ad t` on `[0, T]`, and
`HasDerivAt x (f (x t) (u t)) t` for almost every `t ∈ [0, T]`. -/
def IsMayerTrajectory (T : ℝ) (f : E → U → E) (U_ad : ℝ → Set U) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) : Prop :=
  0 ≤ T ∧ AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, u t ∈ U_ad t) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t

/-- Definitional unfolding of `IsMayerTrajectory`. -/
theorem isMayerTrajectory_def (T : ℝ) (f : E → U → E) (U_ad : ℝ → Set U) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) :
    IsMayerTrajectory T f U_ad x₀ x u =
      (0 ≤ T ∧ AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, u t ∈ U_ad t) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t) := by rfl
@[simp, grind =] theorem isMayerTrajectory_iff {T : ℝ} {f : E → U → E} {U_ad : ℝ → Set U} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U} :
    IsMayerTrajectory T f U_ad x₀ x u ↔
      0 ≤ T ∧ AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, u t ∈ U_ad t) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t := Iff.rfl

section MayerTrajectoryAccessors
variable {T : ℝ} {f : E → U → E} {U_ad : ℝ → Set U} {x₀ : E} {x : ℝ → E} {u : ℝ → U}

theorem IsMayerTrajectory.nonneg_horizon (h : IsMayerTrajectory T f U_ad x₀ x u) : 0 ≤ T := h.1
theorem IsMayerTrajectory.absolutelyContinuousOnInterval
    (h : IsMayerTrajectory T f U_ad x₀ x u) : AbsolutelyContinuousOnInterval x 0 T := h.2.1
theorem IsMayerTrajectory.initial_eq (h : IsMayerTrajectory T f U_ad x₀ x u) : x 0 = x₀ := h.2.2.1
theorem IsMayerTrajectory.mem_admissible (h : IsMayerTrajectory T f U_ad x₀ x u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : u t ∈ U_ad t := h.2.2.2.1 t ht
theorem IsMayerTrajectory.ae_hasDerivAt (h : IsMayerTrajectory T f U_ad x₀ x u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t := h.2.2.2.2
theorem IsMayerTrajectory.continuousOn (h : IsMayerTrajectory T f U_ad x₀ x u) :
    ContinuousOn x (Icc 0 T) := by
  simpa only [uIcc_of_le h.nonneg_horizon] using h.absolutelyContinuousOnInterval.continuousOn

/-- Any strongly measurable control of a Mayer trajectory taking values in uniformly norm-bounded
admissible sets `U_ad t` belongs to `L^∞([0, T], U)` (`MemLp u ⊤`). -/
theorem IsMayerTrajectory.memLp_top_control {V : Type*} [NormedAddCommGroup V]
    {fV : E → V → E} {U_adV : ℝ → Set V} {uV : ℝ → V}
    (h : IsMayerTrajectory T fV U_adV x₀ x uV)
    (hu_meas : AEStronglyMeasurable uV (volume.restrict (Icc 0 T)))
    {M : ℝ} (hU_bdd : ∀ t ∈ Icc 0 T, ∀ v ∈ U_adV t, ‖v‖ ≤ M) :
    MemLp uV ⊤ (volume.restrict (Icc 0 T)) := by
  refine memLp_top_of_bound hu_meas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hU_bdd t ht (uV t) (h.mem_admissible ht)

end MayerTrajectoryAccessors

/-- A dual costate trajectory `p : ℝ → (E →L[ℝ] ℝ)` on `[0, T]` associated with terminal cost `C`
and state-control pair `(x, u)` is absolutely continuous on `[0, T]`, satisfies
`p T = fderiv ℝ C (x T)`, and solves `p'(t) = -p(t) ∘ D_x f(x(t), u(t))` a.e. on `[0, T]`. -/
def IsMayerCostateSol (T : ℝ) (C : E → ℝ) (f : E → U → E) (x : ℝ → E) (u : ℝ → U)
    (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  AbsolutelyContinuousOnInterval p 0 T ∧ p T = fderiv ℝ C (x T) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt p (-(p t).comp (fderiv ℝ (fun z ↦ f z (u t)) (x t))) t

/-- Definitional unfolding of `IsMayerCostateSol`. -/
theorem isMayerCostateSol_def (T : ℝ) (C : E → ℝ) (f : E → U → E) (x : ℝ → E) (u : ℝ → U)
    (p : ℝ → (E →L[ℝ] ℝ)) :
    IsMayerCostateSol T C f x u p =
      (AbsolutelyContinuousOnInterval p 0 T ∧ p T = fderiv ℝ C (x T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt p (-(p t).comp (fderiv ℝ (fun z ↦ f z (u t)) (x t))) t) := by rfl
@[simp, grind =] theorem isMayerCostateSol_iff {T : ℝ} {C : E → ℝ} {f : E → U → E} {x : ℝ → E}
    {u : ℝ → U} {p : ℝ → (E →L[ℝ] ℝ)} :
    IsMayerCostateSol T C f x u p ↔
      AbsolutelyContinuousOnInterval p 0 T ∧ p T = fderiv ℝ C (x T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt p (-(p t).comp (fderiv ℝ (fun z ↦ f z (u t)) (x t))) t := Iff.rfl
theorem IsMayerCostateSol.absolutelyContinuousOnInterval {T : ℝ} {C : E → ℝ} {f : E → U → E}
    {x : ℝ → E} {u : ℝ → U} {p : ℝ → (E →L[ℝ] ℝ)} (hp : IsMayerCostateSol T C f x u p) :
    AbsolutelyContinuousOnInterval p 0 T := hp.1
theorem IsMayerCostateSol.terminal_eq {T : ℝ} {C : E → ℝ} {f : E → U → E} {x : ℝ → E}
    {u : ℝ → U} {p : ℝ → (E →L[ℝ] ℝ)} (hp : IsMayerCostateSol T C f x u p) :
    p T = fderiv ℝ C (x T) := hp.2.1
theorem IsMayerCostateSol.ae_hasDerivAt {T : ℝ} {C : E → ℝ} {f : E → U → E} {x : ℝ → E}
    {u : ℝ → U} {p : ℝ → (E →L[ℝ] ℝ)} (hp : IsMayerCostateSol T C f x u p) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt p (-(p t).comp (fderiv ℝ (fun z ↦ f z (u t)) (x t))) t := hp.2.2

/-- A triple `(x, u, p)` satisfies the Pontryagin minimum principle on `[0, T]` if `u t`
minimizes `v ↦ mayerHamiltonian f (x t) v (p t)` over `U_ad t` a.e. on `[0, T]`. -/
def IsPontryaginMinimum (T : ℝ) (f : E → U → E) (U_ad : ℝ → Set U)
    (x : ℝ → E) (u : ℝ → U) (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ∀ v ∈ U_ad t, mayerHamiltonian f (x t) (u t) (p t) ≤ mayerHamiltonian f (x t) v (p t)

/-- Definitional unfolding of `IsPontryaginMinimum`. -/
theorem isPontryaginMinimum_def (T : ℝ) (f : E → U → E) (U_ad : ℝ → Set U)
    (x : ℝ → E) (u : ℝ → U) (p : ℝ → (E →L[ℝ] ℝ)) :
    IsPontryaginMinimum T f U_ad x u p =
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        ∀ v ∈ U_ad t, mayerHamiltonian f (x t) (u t) (p t) ≤ mayerHamiltonian f (x t) v (p t)) := by
  rfl
@[simp, grind =] theorem isPontryaginMinimum_iff {T : ℝ} {f : E → U → E} {U_ad : ℝ → Set U}
    {x : ℝ → E} {u : ℝ → U} {p : ℝ → (E →L[ℝ] ℝ)} :
    IsPontryaginMinimum T f U_ad x u p ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        ∀ v ∈ U_ad t, mayerHamiltonian f (x t) (u t) (p t) ≤ mayerHamiltonian f (x t) v (p t) :=
  Iff.rfl

/-- When `u t ∈ U_ad t`, each `U_ad t` is compact, and `v ↦ f (x t) v` is continuous on `U_ad t`,
`IsPontryaginMinimum` is equivalent to `H(x t, u t, p t) = sInf (H(x t, ·, p t) '' U_ad t)`
for almost every `t ∈ [0, T]`. -/
theorem isPontryaginMinimum_iff_ae_eq_sInf [TopologicalSpace U] {T : ℝ}
    {f : E → U → E} {U_ad : ℝ → Set U} {x : ℝ → E} {u : ℝ → U} {p : ℝ → (E →L[ℝ] ℝ)}
    (hu : ∀ t ∈ Icc 0 T, u t ∈ U_ad t) (hcomp : ∀ t ∈ Icc 0 T, IsCompact (U_ad t))
    (hcont : ∀ t ∈ Icc 0 T, ContinuousOn (f (x t)) (U_ad t)) :
    IsPontryaginMinimum T f U_ad x u p ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        mayerHamiltonian f (x t) (u t) (p t) =
          sInf ((fun v ↦ mayerHamiltonian f (x t) v (p t)) '' U_ad t) := by
  rw [isPontryaginMinimum_iff]; refine eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let φ : U → ℝ := fun v ↦ mayerHamiltonian f (x t) v (p t)
  have hbdd : BddBelow (φ '' U_ad t) :=
    ((hcomp t ht).image_of_continuousOn ((p t).continuous.comp_continuousOn (hcont t ht))).bddBelow
  have hmem : φ (u t) ∈ φ '' U_ad t := ⟨u t, hu t ht, rfl⟩
  exact ⟨fun hle ↦ le_antisymm
      (le_csInf ⟨φ (u t), hmem⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hle v hv)) (csInf_le hbdd hmem),
    fun heq v hv ↦ heq ▸ csInf_le hbdd ⟨v, hv, rfl⟩⟩

/-- Control-affine switching functional `S(x, p) = p ∘ B(x) : V →L[ℝ] ℝ`. -/
def switchingFunction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E → V →L[ℝ] E) (x : E) (p : E →L[ℝ] ℝ) : V →L[ℝ] ℝ := p.comp (B x)
/-- Definitional unfolding of `switchingFunction`. -/
theorem switchingFunction_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E → V →L[ℝ] E) (x : E) (p : E →L[ℝ] ℝ) : switchingFunction B x p = p.comp (B x) := by rfl
@[simp, grind =] theorem switchingFunction_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B : E → V →L[ℝ] E) (x : E) (p : E →L[ℝ] ℝ) (u : V) :
    switchingFunction B x p u = p (B x u) := by rfl

/-- The `i`-th coordinate component `S_i(x, p) = p (B x (e_i))` of the switching function. -/
noncomputable def switchingCoord {m : ℕ} (B : E → (Fin m → ℝ) →L[ℝ] E) (x : E) (p : E →L[ℝ] ℝ)
    (i : Fin m) : ℝ := switchingFunction B x p (Pi.single i 1)
/-- Definitional unfolding of `switchingCoord`. -/
theorem switchingCoord_def {m : ℕ} (B : E → (Fin m → ℝ) →L[ℝ] E) (x : E) (p : E →L[ℝ] ℝ)
    (i : Fin m) : switchingCoord B x p i = switchingFunction B x p (Pi.single i 1) := by rfl
@[simp, grind =] theorem switchingCoord_apply {m : ℕ} (B : E → (Fin m → ℝ) →L[ℝ] E) (x : E)
    (p : E →L[ℝ] ℝ) (i : Fin m) : switchingCoord B x p i = p (B x (Pi.single i 1)) := by rfl

private lemma switchingFunction_eq_sum_switchingCoord {m : ℕ}
    (B : E → (Fin m → ℝ) →L[ℝ] E) (x : E) (p : E →L[ℝ] ℝ) (v : Fin m → ℝ) :
    p (B x v) = ∑ i : Fin m, switchingCoord B x p i * v i := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, switchingCoord_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Time-dependent box control constraint set `{v : Fin m → ℝ | ∀ i, α t i ≤ v i ∧ v i ≤ β t i}`. -/
def boxSet {m : ℕ} (α β : ℝ → Fin m → ℝ) (t : ℝ) : Set (Fin m → ℝ) :=
  {v : Fin m → ℝ | ∀ i, α t i ≤ v i ∧ v i ≤ β t i}
/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {m : ℕ} (α β : ℝ → Fin m → ℝ) (t : ℝ) :
    boxSet α β t = {v : Fin m → ℝ | ∀ i, α t i ≤ v i ∧ v i ≤ β t i} := by rfl
@[simp, grind =] theorem mem_boxSet_iff {m : ℕ} {α β : ℝ → Fin m → ℝ} {t : ℝ} {v : Fin m → ℝ} :
    v ∈ boxSet α β t ↔ ∀ i, α t i ≤ v i ∧ v i ≤ β t i := Iff.rfl

/-- Every box constraint set `boxSet α β t` is compact in `Fin m → ℝ`. -/
theorem isCompact_boxSet {m : ℕ} (α β : ℝ → Fin m → ℝ) (t : ℝ) : IsCompact (boxSet α β t) := by
  have heq : boxSet α β t = Icc (α t) (β t) := by ext v; simp [boxSet, Pi.le_def, forall_and]
  exact heq ▸ isCompact_Icc

/-- A box constraint set `boxSet α β t` is nonempty iff `α t i ≤ β t i` for every coordinate `i`. -/
theorem nonempty_boxSet_iff {m : ℕ} {α β : ℝ → Fin m → ℝ} {t : ℝ} :
    (boxSet α β t).Nonempty ↔ ∀ i, α t i ≤ β t i :=
  ⟨fun h i ↦ (h.some_mem i).1.trans (h.some_mem i).2, fun h ↦ ⟨α t, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- **Bang-bang and singular box minimality characterization.** For `f z v = g z + B z v` on
`Fin m → ℝ` and `u ∈ boxSet α β t`, `u` minimizes `v ↦ mayerHamiltonian f x v p` over
`boxSet α β t` iff for each `i`, `0 < switchingCoord B x p i → u i = α t i` and
`switchingCoord B x p i < 0 → u i = β t i`. -/
theorem forall_mem_boxSet_mayerHamiltonian_le_iff {m : ℕ} (g : E → E)
    (B : E → (Fin m → ℝ) →L[ℝ] E) (α β : ℝ → Fin m → ℝ) {t : ℝ} {x : E} {p : E →L[ℝ] ℝ}
    {u : Fin m → ℝ} (hu : u ∈ boxSet α β t) :
    (∀ v ∈ boxSet α β t,
      mayerHamiltonian (fun z v ↦ g z + B z v) x u p ≤
        mayerHamiltonian (fun z v ↦ g z + B z v) x v p) ↔
      ∀ i : Fin m, (0 < switchingCoord B x p i → u i = α t i) ∧
        (switchingCoord B x p i < 0 → u i = β t i) := by
  classical
  have hdiff (v : Fin m → ℝ) :
      mayerHamiltonian (fun z w ↦ g z + B z w) x v p -
          mayerHamiltonian (fun z w ↦ g z + B z w) x u p =
        ∑ i : Fin m, switchingCoord B x p i * (v i - u i) := by
    calc p (g x + B x v) - p (g x + B x u)
      _ = p (B x (v - u)) := by simp only [map_add, map_sub]; ring
      _ = ∑ i : Fin m, switchingCoord B x p i * (v i - u i) := by
          rw [switchingFunction_eq_sum_switchingCoord]; rfl
  have htest (hmin : ∀ v ∈ boxSet α β t, mayerHamiltonian (fun z v ↦ g z + B z v) x u p ≤
      mayerHamiltonian (fun z v ↦ g z + B z v) x v p) (i : Fin m) (c : ℝ)
      (hc : α t i ≤ c ∧ c ≤ β t i) : 0 ≤ switchingCoord B x p i * (c - u i) := by
    let v : Fin m → ℝ := Function.update u i c
    have hv : v ∈ boxSet α β t := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [v] using hc
      · simpa only [v, Function.update_of_ne hji] using hu j
    have h0 : 0 ≤ ∑ j : Fin m, switchingCoord B x p j * (v j - u j) :=
      (hdiff v).symm ▸ sub_nonneg.mpr (hmin v hv)
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [v, Function.update_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
    simpa only [v, Function.update_self] using h0
  refine ⟨fun hmin i ↦ ?_, fun hsw v hv ↦ ?_⟩
  · have hαβ : α t i ≤ β t i := (hu i).1.trans (hu i).2
    exact ⟨fun hpos ↦ le_antisymm
        (sub_nonneg.mp (nonneg_of_mul_nonneg_right (htest hmin i (α t i) ⟨le_rfl, hαβ⟩) hpos))
        (hu i).1,
      fun hneg ↦ by
        have := htest hmin i (β t i) ⟨hαβ, le_rfl⟩
        exact le_antisymm (hu i).2 (by nlinarith)⟩
  · rw [← sub_nonneg, hdiff v]; refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases lt_trichotomy (switchingCoord B x p i) 0 with hneg | hzero | hpos
    · rw [(hsw i).2 hneg]; exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr (hv i).2)
    · rw [hzero, zero_mul]
    · rw [(hsw i).1 hpos]; exact mul_nonneg hpos.le (sub_nonneg.mpr (hv i).1)

/-- Trajectory-level bang-bang and singular box optimality equivalence on `[0, T]`. -/
theorem isPontryaginMinimum_boxSet_iff {m : ℕ} {T : ℝ} (g : E → E)
    (B : E → (Fin m → ℝ) →L[ℝ] E) (α β : ℝ → Fin m → ℝ)
    {x : ℝ → E} {u : ℝ → Fin m → ℝ} {p : ℝ → (E →L[ℝ] ℝ)}
    (hu : ∀ t ∈ Icc 0 T, u t ∈ boxSet α β t) :
    IsPontryaginMinimum T (fun z v ↦ g z + B z v) (boxSet α β) x u p ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i : Fin m,
        (0 < switchingCoord B (x t) (p t) i → u t i = α t i) ∧
          (switchingCoord B (x t) (p t) i < 0 → u t i = β t i) := by
  rw [isPontryaginMinimum_iff]; refine eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact forall_mem_boxSet_mayerHamiltonian_le_iff g B α β (hu t ht)

/-- **Singular interval derivative vanishing.** If `S : ℝ → ℝ` vanishes on `[σ, τ]`, then at every
interior point `t ∈ (σ, τ)` one has `HasDerivAt S 0 t` and `iteratedDeriv r S t = 0` for all `r`. -/
theorem hasDerivAt_and_iteratedDeriv_eq_zero_of_eq_zero_on_Icc {S : ℝ → ℝ} {σ τ : ℝ}
    (hS : ∀ s ∈ Icc σ τ, S s = 0) {t : ℝ} (ht : t ∈ Ioo σ τ) :
    HasDerivAt S 0 t ∧ ∀ r : ℕ, iteratedDeriv r S t = 0 := by
  have heq : S =ᶠ[𝓝 t] (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hS s (Ioo_subset_Icc_self hs)
  refine ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq, fun r ↦ ?_⟩
  have hiter : ∀ n : ℕ, iteratedDeriv n S =ᶠ[𝓝 t] (fun _ : ℝ ↦ (0 : ℝ)) := fun n ↦ by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using heq
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ (0 : ℝ))
  exact (hiter r).self_of_nhds

end MayerProblem

/-! ### Lipschitz norm differentiability and scalar differential Grönwall inequality -/

section LipschitzNormAndGronwall
/-- If `x : X → E` is `K`-Lipschitz on `s`, then `t ↦ ‖x t‖` is also `K`-Lipschitz on `s`. -/
theorem lipschitzOnWith_norm_comp {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {K : ℝ≥0} {x : X → E} {s : Set X} (hx : LipschitzOnWith K x s) :
    LipschitzOnWith K (fun t ↦ ‖x t‖) s := by
  change LipschitzOnWith K (norm ∘ x) s
  simpa only [one_mul] using lipschitzWith_one_norm.comp_lipschitzOnWith hx
/-- If `x : ℝ → E` has derivative `v` at `t` and `τ ↦ ‖x τ‖` has derivative `d` at `t`, then
`|d| ≤ ‖v‖`. -/
theorem abs_deriv_norm_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {v : E} {d t : ℝ} (hx : HasDerivAt x v t)
    (hn : HasDerivAt (fun τ ↦ ‖x τ‖) d t) : |d| ≤ ‖v‖ := by
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖h⁻¹ • (‖x (t + h)‖ - ‖x t‖)‖ ≤ ‖h⁻¹ • (x (t + h) - x t)‖ :=
    Eventually.of_forall fun h ↦ by
      rw [norm_smul, norm_smul, Real.norm_eq_abs (‖x (t + h)‖ - ‖x t‖)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (x (t + h)) (x t)) (norm_nonneg _)
  simpa only [Real.norm_eq_abs] using
    le_of_tendsto_of_tendsto hn.tendsto_slope_zero_right.norm hx.tendsto_slope_zero_right.norm hle
/-- At any point `t` where both `x : ℝ → E` and `τ ↦ ‖x τ‖` are differentiable,
`deriv (fun τ ↦ ‖x τ‖) t ≤ ‖deriv x t‖`. -/
theorem deriv_norm_le_norm_deriv_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {t : ℝ} (hx : DifferentiableAt ℝ x t)
    (hn : DifferentiableAt ℝ (fun τ ↦ ‖x τ‖) t) : deriv (fun τ ↦ ‖x τ‖) t ≤ ‖deriv x t‖ :=
  (le_abs_self _).trans (abs_deriv_norm_le_of_hasDerivAt hx.hasDerivAt hn.hasDerivAt)
/-- **Lipschitz norm Rademacher differentiability and derivative bound.** For a `K`-Lipschitz curve
`x : ℝ → E` on `[σ₁, σ₂]` in finite dimension, `t ↦ ‖x t‖` is `K`-Lipschitz on `[σ₁, σ₂]`,
both `x` and `t ↦ ‖x t‖` are differentiable a.e. on `[σ₁, σ₂]`, and
`deriv (fun τ ↦ ‖x τ‖) t ≤ ‖deriv x t‖` a.e. on `[σ₁, σ₂]`. -/
theorem ae_differentiableAt_and_deriv_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : ℝ≥0} {x : ℝ → E} {σ₁ σ₂ : ℝ}
    (hx : LipschitzOnWith K x (Icc σ₁ σ₂)) :
    LipschitzOnWith K (fun t ↦ ‖x t‖) (Icc σ₁ σ₂) ∧
      ∀ᵐ t ∂volume.restrict (Icc σ₁ σ₂),
        (DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (fun τ ↦ ‖x τ‖) t) ∧
          deriv (fun τ ↦ ‖x τ‖) t ≤ ‖deriv x t‖ := by
  have hnorm_lip := lipschitzOnWith_norm_comp hx; refine ⟨hnorm_lip, ?_⟩
  have hx_ioo := (hx.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem (μ := volume)
  have hn_ioo := (hnorm_lip.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem (μ := volume)
  have hne₁ : ∀ᵐ t : ℝ, t ≠ σ₁ := by simp [ae_iff, measure_singleton]
  have hne₂ : ∀ᵐ t : ℝ, t ≠ σ₂ := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hx_ioo, hn_ioo, hne₁, hne₂] with t hxt hnt ht₁ ht₂ ht
  have ht_ioo : t ∈ Ioo σ₁ σ₂ := ⟨ht.1.lt_of_ne' ht₁, ht.2.lt_of_ne ht₂⟩
  have hnhds : Ioo σ₁ σ₂ ∈ 𝓝 t := Ioo_mem_nhds ht_ioo.1 ht_ioo.2
  have hdx := (hxt ht_ioo).differentiableAt hnhds
  have hdn := (hnt ht_ioo).differentiableAt hnhds
  exact ⟨⟨hdx, hdn⟩, deriv_norm_le_norm_deriv_of_differentiableAt hdx hdn⟩
/-- **Scalar differential Grönwall inequality on `[t₀, T]`.** -/
theorem le_exp_mul_add_of_ae_deriv_le_Icc {w : ℝ → ℝ} {t₀ T a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : AbsolutelyContinuousOnInterval w t₀ T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc t₀ T), deriv w t ≤ a * w t + b) :
    ∀ t ∈ Icc t₀ T, w t ≤ Real.exp (a * (t - t₀)) * (w t₀ + b * (t - t₀)) := by
  intro t ht; have ht₀T : t₀ ≤ T := ht.1.trans ht.2
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (-a * (r - t₀)) * w r
  have hexp_cd : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-a * (r - t₀))) := by fun_prop
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ t :=
    hexp_cd.contDiffOn.absolutelyContinuousOnInterval.mul
      (hw.mono (by rw [uIcc_of_le ht.1, uIcc_of_le ht₀T]; exact Icc_subset_Icc_right ht.2))
  have hd_le : ∀ᵐ r ∂volume.restrict (Icc t₀ t), deriv Φ r ≤ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw.ae_differentiableAt, (ae_restrict_iff' measurableSet_Icc).mp hderiv]
      with r hrd hr_le hrt
    have hrT : r ∈ Icc t₀ T := ⟨hrt.1, hrt.2.trans ht.2⟩
    have hlin : HasDerivAt (fun τ : ℝ ↦ -a * (τ - t₀)) (-a) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).sub_const t₀).const_mul (-a)
    have hd_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-a * (τ - t₀)))
        (-a * Real.exp (-a * (r - t₀))) r := by simpa only [mul_comm (Real.exp _)] using hlin.exp
    have hdΦ : HasDerivAt Φ (Real.exp (-a * (r - t₀)) * (deriv w r - a * w r)) r :=
      (hd_exp.mul (hrd (uIcc_of_le ht₀T ▸ hrT)).hasDerivAt).congr_deriv (by ring)
    rw [hdΦ.deriv]
    exact (mul_le_mul_of_nonneg_left (by linarith [hr_le hrT]) (Real.exp_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hrt.1])) hb).trans_eq
        (one_mul b))
  have hint : Φ t - Φ t₀ ≤ b * (t - t₀) := by
    rw [← hΦ_ac.integral_deriv_eq_sub]
    exact (intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_le).trans_eq (by simp [mul_comm])
  have hΦ₀ : Φ t₀ = w t₀ := by simp [Φ]
  have hmul := mul_le_mul_of_nonneg_left (show Φ t ≤ w t₀ + b * (t - t₀) by linarith)
    (Real.exp_nonneg (a * (t - t₀)))
  have hcancel : Real.exp (a * (t - t₀)) * Φ t = w t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add, show a * (t - t₀) + -a * (t - t₀) = 0 by ring,
      Real.exp_zero, one_mul]
  linarith
/-- **Scalar differential Grönwall inequality on `[0, T]`.** -/
theorem le_exp_mul_add_of_ae_deriv_le {w : ℝ → ℝ} {T a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv w t ≤ a * w t + b) :
    ∀ t ∈ Icc 0 T, w t ≤ Real.exp (a * t) * (w 0 + b * t) := fun t ht ↦ by
  simpa only [sub_zero] using le_exp_mul_add_of_ae_deriv_le_Icc ha hb hw hderiv t ht
end LipschitzNormAndGronwall

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses
/-- Positive witness for `IsMayerTrajectory` on `ℝ`. -/
theorem witness_isMayerTrajectory_id :
    IsMayerTrajectory 1 (fun (_ u : ℝ) ↦ u) (fun _ ↦ Icc (-1 : ℝ) 1) 0
      (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (1 : ℝ)) :=
  ⟨zero_le_one, LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
    rfl, fun _ _ ↦ ⟨by norm_num, le_rfl⟩, Eventually.of_forall fun t ↦ hasDerivAt_id' t⟩
/-- Negative witness for `IsMayerTrajectory` on `ℝ`: `x(t) = t + 1` violates `x(0) = 0`. -/
theorem witness_not_isMayerTrajectory_shift :
    ¬ IsMayerTrajectory 1 (fun (_ u : ℝ) ↦ u) (fun _ ↦ Icc (-1 : ℝ) 1) 0
      (fun t : ℝ ↦ t + 1) (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h; have h0 := h.initial_eq; norm_num at h0
/-- Positive witness for `IsMayerCostateSol` on `ℝ` with terminal cost `C(x) = -x`. -/
theorem witness_isMayerCostateSol_neg_id :
    IsMayerCostateSol 1 (fun x : ℝ ↦ -x) (fun (_ u : ℝ) ↦ u)
      (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval,
    (((hasFDerivAt_id (1 : ℝ)).neg).fderiv).symm, Eventually.of_forall fun t ↦ ?_⟩
  have hf : fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ)) t = 0 := by simp
  rw [hf, ContinuousLinearMap.comp_zero, neg_zero]
  exact hasDerivAt_const t (-ContinuousLinearMap.id ℝ ℝ)
/-- Negative witness for `IsMayerCostateSol` on `ℝ`. -/
theorem witness_not_isMayerCostateSol_zero :
    ¬ IsMayerCostateSol 1 (fun x : ℝ ↦ -x) (fun (_ u : ℝ) ↦ u)
      (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) := by
  intro hp
  have hfd : fderiv ℝ (fun x : ℝ ↦ -x) 1 = -ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id (1 : ℝ)).neg).fderiv
  have hterm := DFunLike.congr_fun (hp.terminal_eq.trans hfd) (1 : ℝ)
  norm_num at hterm
/-- Positive witness for `IsPontryaginMinimum` on `ℝ`. -/
theorem witness_isPontryaginMinimum_one :
    IsPontryaginMinimum 1 (fun (_ u : ℝ) ↦ u) (fun _ ↦ Icc (-1 : ℝ) 1)
      (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) :=
  Eventually.of_forall fun _ _ hv ↦ by simp; linarith [hv.2]
/-- Negative witness for `IsPontryaginMinimum` on `ℝ`. -/
theorem witness_not_isPontryaginMinimum_neg_one :
    ¬ IsPontryaginMinimum 1 (fun (_ u : ℝ) ↦ u) (fun _ ↦ Icc (-1 : ℝ) 1)
      (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (-1 : ℝ)) (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) := by
  intro hmp
  have hne : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have h1 : volume (Icc (0 : ℝ) 1) = 0 := by
      simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using
        congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 1)) h0
    simp [Real.volume_Icc] at h1
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨hne⟩
  obtain ⟨_, ht⟩ := hmp.exists; have hle := ht 1 ⟨by norm_num, le_rfl⟩; simp at hle; linarith
end Witnesses

end Papers.arxiv_2011_10022
