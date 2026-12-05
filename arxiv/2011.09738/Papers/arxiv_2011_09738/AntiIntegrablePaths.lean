module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.Potential
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# `C^3` Regularity Bootstrap, Symmetric Half-Period Banach Spaces, and Free-Site Green's Kernel

This module formalizes:
1. Remark (i) (`smoothness_bootstrap_remark_i`): any classical `C^2` lattice solution of
   `eq:system` for a `C^3` on-site potential `V` is automatically `C^3` in time at every lattice
   site `n ∈ ℤ` (`main.tex:368`).
2. Banach spaces `SymmetricHalfPeriodScalar Ω` and `SymmetricHalfPeriodPath Ω` of bounded
   continuous time-even half-period anti-symmetric periodic functions (`f(-t) = f(t)`,
   `f(t + π / Ω) = -f(t)`).
3. Explicit Green's integral operator `freeSiteGreenFun` inverting `d^2/dt^2 + 1` on
   `SymmetricHalfPeriodScalar Ω` whenever `Ω > 1`, together with its uniform and `L^2` bounds.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal
open scoped ContDiff BoundedContinuousFunction

noncomputable section

public section

/-! ### 1. Remark (i): `C^3` Regularity Bootstrap -/

/-- **Remark (i) `C^3` Regularity Bootstrap**:
If `V : ℝ → ℝ` satisfies Condition **A** (`V ∈ C^2`) and `q : ℤ → ℝ → ℝ` is a classical `C^2`
solution of the discrete nonlinear Klein-Gordon system
`q̈_n = κ (q_{n+1} - 2 q_n + q_{n-1}) - V'(q_n)`, then `q n` is `C^3` in time at every lattice
site `n ∈ ℤ`. -/
theorem smoothness_bootstrap_remark_i
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    {κ : ℝ} {q : ℤ → ℝ → ℝ}
    (hq : IsClassicalLatticeSolution V κ q) :
    ∀ n : ℤ, ContDiff ℝ 3 (q n) := by
  have hq_semi := (isClassicalLatticeSolution_iff_semilinear hA κ q).mp hq
  have hV' : ContDiff ℝ 1 (deriv V) := ContDiff.deriv' (n := 1) hA.contDiff
  intro n
  have h2 : ContDiff ℝ 2 (q n) := (hq_semi n).1
  have h1 : ContDiff ℝ 1 (q n) := h2.of_le (by norm_num)
  have h1_plus : ContDiff ℝ 1 (q (n + 1)) := (hq_semi (n + 1)).1.of_le (by norm_num)
  have h1_minus : ContDiff ℝ 1 (q (n - 1)) := (hq_semi (n - 1)).1.of_le (by norm_num)
  have heq : deriv (deriv (q n)) =
      fun t => κ * (q (n + 1) t - 2 * q n t + q (n - 1) t) - deriv V (q n t) := by
    funext t
    have ht := (hq_semi n).2 t
    rw [hA.deriv_remainder_eq, discreteLaplacian_apply] at ht
    linarith
  have hd2 : ContDiff ℝ 1 (deriv (deriv (q n))) := by
    rw [heq]
    have hlin : ContDiff ℝ 1 (fun t => κ * (q (n + 1) t - 2 * q n t + q (n - 1) t)) :=
      contDiff_const.mul ((h1_plus.sub (contDiff_const.mul h1)).add h1_minus)
    exact hlin.sub (hV'.comp h1)
  have hd1_diff : Differentiable ℝ (deriv (q n)) :=
    (ContDiff.deriv' (n := 1) h2).differentiable (by norm_num)
  have hd1 : ContDiff ℝ 2 (deriv (q n)) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨hd1_diff, fun h => by simp at h, hd2⟩
  have hq_diff : Differentiable ℝ (q n) := h2.differentiable (by norm_num)
  rw [show (3 : ℕ∞ω) = 2 + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨hq_diff, fun h => by simp at h, hd1⟩

/-! ### 2. Banach Spaces of Time-Reversible Half-Period Anti-Symmetric Paths -/

/-- Canonical square-summable sequence space `ℓ^2(ℤ)`. -/
abbrev LatticeL2 := lp (fun _ : ℤ => ℝ) 2

/-- Submodule of bounded continuous scalar functions `f : ℝ →ᵇ ℝ` satisfying
time-reversal symmetry `f(-t) = f(t)` and half-period anti-symmetry `f(t + π/Ω) = -f(t)`. -/
def symmetricHalfPeriodScalarSubmodule (Ω : ℝ) : Submodule ℝ (ℝ →ᵇ ℝ) where
  carrier := {f : ℝ →ᵇ ℝ |
    (∀ t : ℝ, f (-t) = f t) ∧ (∀ t : ℝ, f (t + Real.pi / Ω) = -f t)}
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp⟩
  add_mem' {f g} hf hg :=
    ⟨fun t => by simp [hf.1 t, hg.1 t],
     fun t => by simp [hf.2 t, hg.2 t, add_comm]⟩
  smul_mem' c {f} hf :=
    ⟨fun t => by simp [hf.1 t],
     fun t => by simp [hf.2 t]⟩

/-- Closed Banach subspace of bounded continuous scalar functions `f : ℝ →ᵇ ℝ` satisfying
time-reversal symmetry `f(-t) = f(t)` and half-period anti-symmetry `f(t + π/Ω) = -f(t)`. -/
abbrev SymmetricHalfPeriodScalar (Ω : ℝ) := ↥(symmetricHalfPeriodScalarSubmodule Ω)

theorem isClosed_symmetricHalfPeriodScalar (Ω : ℝ) :
    IsClosed (symmetricHalfPeriodScalarSubmodule Ω : Set (ℝ →ᵇ ℝ)) := by
  have heval : ∀ t : ℝ, Continuous (fun f : ℝ →ᵇ ℝ => f t) := fun t =>
    (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
  have h1 : IsClosed {f : ℝ →ᵇ ℝ | ∀ t : ℝ, f (-t) = f t} := by
    rw [show {f : ℝ →ᵇ ℝ | ∀ t : ℝ, f (-t) = f t} =
        ⋂ t : ℝ, {f : ℝ →ᵇ ℝ | f (-t) = f t} by ext; simp]
    exact isClosed_iInter fun t => isClosed_eq (heval (-t)) (heval t)
  have h2 : IsClosed {f : ℝ →ᵇ ℝ | ∀ t : ℝ, f (t + Real.pi / Ω) = -f t} := by
    rw [show {f : ℝ →ᵇ ℝ | ∀ t : ℝ, f (t + Real.pi / Ω) = -f t} =
        ⋂ t : ℝ, {f : ℝ →ᵇ ℝ | f (t + Real.pi / Ω) = -f t} by ext; simp]
    exact isClosed_iInter fun t => isClosed_eq (heval (t + Real.pi / Ω)) (heval t).neg
  exact h1.inter h2

/-- Completeness of `SymmetricHalfPeriodScalar Ω` as a closed subspace of `ℝ →ᵇ ℝ`. -/
instance instCompleteSpaceSymmetricHalfPeriodScalar (Ω : ℝ) :
    CompleteSpace (SymmetricHalfPeriodScalar Ω) :=
  (isClosed_symmetricHalfPeriodScalar Ω).completeSpace_coe

lemma mem_symmetricHalfPeriodScalarSubmodule {Ω : ℝ} {f : ℝ →ᵇ ℝ} :
    f ∈ symmetricHalfPeriodScalarSubmodule Ω ↔
      (∀ t : ℝ, f (-t) = f t) ∧ (∀ t : ℝ, f (t + Real.pi / Ω) = -f t) := by
  unfold symmetricHalfPeriodScalarSubmodule; rfl

/-- Submodule of bounded continuous `ℓ^2(ℤ)`-valued paths `u : ℝ →ᵇ LatticeL2`
satisfying time-reversal symmetry `u(-t) = u(t)` and half-period anti-symmetry
`u(t + π/Ω) = -u(t)`. -/
def symmetricHalfPeriodPathSubmodule (Ω : ℝ) : Submodule ℝ (ℝ →ᵇ LatticeL2) where
  carrier := {u : ℝ →ᵇ LatticeL2 |
    (∀ t : ℝ, u (-t) = u t) ∧ (∀ t : ℝ, u (t + Real.pi / Ω) = -u t)}
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp⟩
  add_mem' {u v} hu hv :=
    ⟨fun t => by simp [hu.1 t, hv.1 t],
     fun t => by simp [hu.2 t, hv.2 t, add_comm]⟩
  smul_mem' c {u} hu :=
    ⟨fun t => by simp [hu.1 t],
     fun t => by simp [hu.2 t]⟩

/-- Closed Banach subspace of bounded continuous `ℓ^2(ℤ)`-valued paths `u : ℝ →ᵇ LatticeL2`
satisfying time-reversal symmetry `u(-t) = u(t)` and half-period anti-symmetry
`u(t + π/Ω) = -u(t)`. -/
abbrev SymmetricHalfPeriodPath (Ω : ℝ) := ↥(symmetricHalfPeriodPathSubmodule Ω)

theorem isClosed_symmetricHalfPeriodPath (Ω : ℝ) :
    IsClosed (symmetricHalfPeriodPathSubmodule Ω : Set (ℝ →ᵇ LatticeL2)) := by
  have heval : ∀ t : ℝ, Continuous (fun u : ℝ →ᵇ LatticeL2 => u t) := fun t =>
    (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
  have h1 : IsClosed {u : ℝ →ᵇ LatticeL2 | ∀ t : ℝ, u (-t) = u t} := by
    rw [show {u : ℝ →ᵇ LatticeL2 | ∀ t : ℝ, u (-t) = u t} =
        ⋂ t : ℝ, {u : ℝ →ᵇ LatticeL2 | u (-t) = u t} by ext; simp]
    exact isClosed_iInter fun t => isClosed_eq (heval (-t)) (heval t)
  have h2 : IsClosed {u : ℝ →ᵇ LatticeL2 | ∀ t : ℝ, u (t + Real.pi / Ω) = -u t} := by
    rw [show {u : ℝ →ᵇ LatticeL2 | ∀ t : ℝ, u (t + Real.pi / Ω) = -u t} =
        ⋂ t : ℝ, {u : ℝ →ᵇ LatticeL2 | u (t + Real.pi / Ω) = -u t} by ext; simp]
    exact isClosed_iInter fun t => isClosed_eq (heval (t + Real.pi / Ω)) (heval t).neg
  exact h1.inter h2

/-- Completeness of `SymmetricHalfPeriodPath Ω` as a closed subspace of `ℝ →ᵇ LatticeL2`. -/
instance instCompleteSpaceSymmetricHalfPeriodPath (Ω : ℝ) :
    CompleteSpace (SymmetricHalfPeriodPath Ω) :=
  (isClosed_symmetricHalfPeriodPath Ω).completeSpace_coe

lemma mem_symmetricHalfPeriodPathSubmodule {Ω : ℝ} {u : ℝ →ᵇ LatticeL2} :
    u ∈ symmetricHalfPeriodPathSubmodule Ω ↔
      (∀ t : ℝ, u (-t) = u t) ∧ (∀ t : ℝ, u (t + Real.pi / Ω) = -u t) := by
  unfold symmetricHalfPeriodPathSubmodule; rfl

namespace SymmetricHalfPeriodScalar

variable {Ω : ℝ} (f : SymmetricHalfPeriodScalar Ω)

lemma even (t : ℝ) : (f : ℝ →ᵇ ℝ) (-t) = (f : ℝ →ᵇ ℝ) t := f.2.1 t

lemma antiperiod (t : ℝ) :
    (f : ℝ →ᵇ ℝ) (t + Real.pi / Ω) = -(f : ℝ →ᵇ ℝ) t := f.2.2 t

lemma period (t : ℝ) :
    (f : ℝ →ᵇ ℝ) (t + 2 * Real.pi / Ω) = (f : ℝ →ᵇ ℝ) t := by
  have h : t + 2 * Real.pi / Ω = (t + Real.pi / Ω) + Real.pi / Ω := by ring
  rw [h, f.antiperiod, f.antiperiod, neg_neg]

lemma zero_mean :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (f : ℝ →ᵇ ℝ) t = 0 := by
  have hsplit : (2 * Real.pi / Ω : ℝ) = Real.pi / Ω + Real.pi / Ω := by ring
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((f : ℝ →ᵇ ℝ).continuous.intervalIntegrable 0 (Real.pi / Ω))
    ((f : ℝ →ᵇ ℝ).continuous.intervalIntegrable (Real.pi / Ω) (2 * Real.pi / Ω))
  rw [← h1]
  have h2 : ∫ t in (Real.pi / Ω)..(2 * Real.pi / Ω), (f : ℝ →ᵇ ℝ) t =
      ∫ t in (0 : ℝ)..(Real.pi / Ω), (f : ℝ →ᵇ ℝ) (t + Real.pi / Ω) := by
    have := intervalIntegral.integral_comp_add_right
      (fun t => (f : ℝ →ᵇ ℝ) t) (Real.pi / Ω) (a := 0) (b := Real.pi / Ω)
    rw [zero_add, ← hsplit] at this
    exact this.symm
  rw [h2]
  have h3 : ∫ t in (0 : ℝ)..(Real.pi / Ω), (f : ℝ →ᵇ ℝ) (t + Real.pi / Ω) =
      -∫ t in (0 : ℝ)..(Real.pi / Ω), (f : ℝ →ᵇ ℝ) t := by
    simp_rw [f.antiperiod]
    exact intervalIntegral.integral_neg
  linarith

lemma abs_le_norm (t : ℝ) : |(f : ℝ →ᵇ ℝ) t| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using (f : ℝ →ᵇ ℝ).norm_coe_le_norm t

end SymmetricHalfPeriodScalar

namespace SymmetricHalfPeriodPath

variable {Ω : ℝ} (u : SymmetricHalfPeriodPath Ω)

lemma even (t : ℝ) : (u : ℝ →ᵇ LatticeL2) (-t) = (u : ℝ →ᵇ LatticeL2) t := u.2.1 t

lemma antiperiod (t : ℝ) :
    (u : ℝ →ᵇ LatticeL2) (t + Real.pi / Ω) = -(u : ℝ →ᵇ LatticeL2) t := u.2.2 t

lemma period (t : ℝ) :
    (u : ℝ →ᵇ LatticeL2) (t + 2 * Real.pi / Ω) = (u : ℝ →ᵇ LatticeL2) t := by
  have h : t + 2 * Real.pi / Ω = (t + Real.pi / Ω) + Real.pi / Ω := by ring
  rw [h, u.antiperiod, u.antiperiod, neg_neg]

lemma period_int (m : ℤ) (t : ℝ) :
    (u : ℝ →ᵇ LatticeL2) (t + (m : ℝ) * (2 * Real.pi / Ω)) = (u : ℝ →ᵇ LatticeL2) t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi / Ω) =
        (t + ((k : ℤ) : ℝ) * (2 * Real.pi / Ω)) + 2 * Real.pi / Ω := by
      rw [Int.cast_add, Int.cast_one]
      ring
    rw [h, u.period, ih]
  | pred k ih =>
    have h1 : (t + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi / Ω)) + 2 * Real.pi / Ω =
        t + ((-k : ℤ) : ℝ) * (2 * Real.pi / Ω) := by push_cast; ring
    have h2 := u.period (t + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi / Ω))
    rw [h1, ih] at h2
    exact h2.symm

lemma uniformContinuous_of_pos (hΩ : 0 < Ω) :
    UniformContinuous (u : ℝ →ᵇ LatticeL2) := by
  set T : ℝ := 2 * Real.pi / Ω
  have hT : 0 < T := by positivity
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) (3 * T)) (u : ℝ →ᵇ LatticeL2).continuous.continuousOn
  rw [Metric.uniformContinuous_iff]
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ₁, hδ₁, hbound⟩ := huc ε hε
  refine ⟨min δ₁ T, lt_min hδ₁ hT, fun t₁ t₂ hdist => ?_⟩
  have hdist_δ₁ : dist t₁ t₂ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_T : dist t₁ t₂ < T := lt_of_lt_of_le hdist (min_le_right _ _)
  let m : ℤ := ⌊t₁ / T⌋ - 1
  let s₁ : ℝ := t₁ - (m : ℝ) * T
  let s₂ : ℝ := t₂ - (m : ℝ) * T
  have hm_le : (⌊t₁ / T⌋ : ℝ) ≤ t₁ / T := Int.floor_le (t₁ / T)
  have hm_lt : t₁ / T < (⌊t₁ / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t₁ / T)
  have hs₁_lo : T ≤ s₁ := by
    have hmul : (⌊t₁ / T⌋ : ℝ) * T ≤ t₁ := (le_div_iff₀ hT).mp hm_le
    have : T ≤ t₁ - ((⌊t₁ / T⌋ : ℝ) - 1) * T := by linarith
    simpa [s₁, m] using this
  have hs₁_hi : s₁ < 2 * T := by
    have hmul : t₁ < ((⌊t₁ / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hm_lt
    have : t₁ - ((⌊t₁ / T⌋ : ℝ) - 1) * T < 2 * T := by linarith
    simpa [s₁, m] using this
  have hs_diff : |s₂ - s₁| < T := by
    have hsub : s₂ - s₁ = t₂ - t₁ := by simp [s₁, s₂]
    rw [Real.dist_eq, abs_sub_comm] at hdist_T
    rwa [hsub]
  have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) (3 * T) := ⟨by linarith, by linarith⟩
  have hs₂_mem : s₂ ∈ Set.Icc (0 : ℝ) (3 * T) := by
    rw [abs_lt] at hs_diff
    exact ⟨by linarith, by linarith⟩
  have hs_dist : dist s₁ s₂ < δ₁ := by
    have hsub : dist s₁ s₂ = dist t₁ t₂ := by simp [Real.dist_eq, s₁, s₂]
    rwa [hsub]
  have hu₁ : (u : ℝ →ᵇ LatticeL2) t₁ = (u : ℝ →ᵇ LatticeL2) s₁ := by
    have h := u.period_int m s₁
    have hadd : s₁ + (m : ℝ) * T = t₁ := by simp [s₁]
    rw [← hadd]
    exact h
  have hu₂ : (u : ℝ →ᵇ LatticeL2) t₂ = (u : ℝ →ᵇ LatticeL2) s₂ := by
    have h := u.period_int m s₂
    have hadd : s₂ + (m : ℝ) * T = t₂ := by simp [s₂]
    rw [← hadd]
    exact h
  rw [hu₁, hu₂]
  exact hbound s₁ hs₁_mem s₂ hs₂_mem hs_dist

/-- Coordinate projection `t ↦ (u t) n` of a path `u : SymmetricHalfPeriodPath Ω` as an
element of `SymmetricHalfPeriodScalar Ω`. -/
def site (n : ℤ) : SymmetricHalfPeriodScalar Ω :=
  ⟨{ toFun := fun t => ((u : ℝ →ᵇ LatticeL2) t) n
     continuous_toFun := by
       have heval : Continuous (fun x : LatticeL2 => x n) := by
         rw [Metric.continuous_iff]
         intro x ε hε
         refine ⟨ε, hε, fun y hxy => ?_⟩
         rw [Real.dist_eq]
         have hsub : y n - x n = (y - x) n := rfl
         rw [hsub]
         exact lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num) (y - x) n)
           (by simpa [dist_eq_norm] using hxy)
       exact heval.comp (u : ℝ →ᵇ LatticeL2).continuous
     map_bounded' := ⟨2 * ‖u‖, fun t₁ t₂ => by
       calc
         dist (((u : ℝ →ᵇ LatticeL2) t₁) n) (((u : ℝ →ᵇ LatticeL2) t₂) n) =
             ‖((u : ℝ →ᵇ LatticeL2) t₁ - (u : ℝ →ᵇ LatticeL2) t₂) n‖ := by
           rw [Real.dist_eq]
           rfl
         _ ≤ ‖(u : ℝ →ᵇ LatticeL2) t₁ - (u : ℝ →ᵇ LatticeL2) t₂‖ :=
           lp.norm_apply_le_norm (by norm_num) _ n
         _ ≤ dist ((u : ℝ →ᵇ LatticeL2) t₁) ((u : ℝ →ᵇ LatticeL2) t₂) := by
           rw [dist_eq_norm]
         _ ≤ 2 * ‖u‖ :=
           (u : ℝ →ᵇ LatticeL2).dist_le_two_norm t₁ t₂⟩ },
   ⟨fun t => by simp [u.even t], fun t => by simp [u.antiperiod t]⟩⟩

@[simp]
lemma site_apply (n : ℤ) (t : ℝ) : (u.site n : ℝ →ᵇ ℝ) t = ((u : ℝ →ᵇ LatticeL2) t) n := by
  simp [site]

lemma norm_site_le (n : ℤ) : ‖u.site n‖ ≤ ‖u‖ := by
  change ‖(u.site n : ℝ →ᵇ ℝ)‖ ≤ ‖(u : ℝ →ᵇ LatticeL2)‖
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro t
  calc
    ‖((u : ℝ →ᵇ LatticeL2) t) n‖ ≤ ‖(u : ℝ →ᵇ LatticeL2) t‖ :=
      lp.norm_apply_le_norm (by norm_num) _ n
    _ ≤ ‖(u : ℝ →ᵇ LatticeL2)‖ :=
      (u : ℝ →ᵇ LatticeL2).norm_coe_le_norm t

lemma site_zero_mean (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), ((u : ℝ →ᵇ LatticeL2) t) n = 0 :=
  (u.site n).zero_mean

end SymmetricHalfPeriodPath

/-! ### 3. Non-Resonant Unexcited-Site Green's Operator `(d^2/dt^2 + 1)^{-1}` -/

/-- Non-resonance lower bound for all nonzero Fourier harmonics `m ≠ 0` when `Ω > 1`:
`m^2 Ω^2 - 1 ≥ Ω^2 - 1 > 0`. -/
theorem nonresonant_harmonic_lower_bound {Ω : ℝ} (hΩ : 1 < Ω) {m : ℤ} (hm : m ≠ 0) :
    0 < Ω ^ 2 - 1 ∧ Ω ^ 2 - 1 ≤ (m : ℝ) ^ 2 * Ω ^ 2 - 1 := by
  have hpos : 0 < Ω ^ 2 - 1 := by nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    have habsR : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (m : ℝ)]
  refine ⟨hpos, ?_⟩
  nlinarith [sq_nonneg Ω]

/-- Operator-norm upper bound `(π / Ω) / (2 cos(π / (2Ω)))` for the unexcited-site
Green's operator `(d^2/dt^2 + 1)^{-1}` on `SymmetricHalfPeriodScalar Ω` when `Ω > 1`. -/
def freeGreenBound (Ω : ℝ) : ℝ :=
  (Real.pi / Ω) / (2 * Real.cos (Real.pi / (2 * Ω)))

lemma freeGreenBound_def (Ω : ℝ) :
    freeGreenBound Ω = (Real.pi / Ω) / (2 * Real.cos (Real.pi / (2 * Ω))) := by
  unfold freeGreenBound; rfl

lemma cos_half_tau_pos {Ω : ℝ} (hΩ : 1 < Ω) :
    0 < Real.cos (Real.pi / (2 * Ω)) := by
  apply Real.cos_pos_of_mem_Ioo
  have hpos : 0 < Real.pi / (2 * Ω) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) (by linarith))
  constructor
  · linarith [Real.pi_pos]
  · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)

lemma freeGreenBound_pos {Ω : ℝ} (hΩ : 1 < Ω) : 0 < freeGreenBound Ω := by
  unfold freeGreenBound
  have hcos := cos_half_tau_pos hΩ
  exact div_pos (div_pos Real.pi_pos (by linarith)) (mul_pos (by norm_num) hcos)

/-- Explicit Green's integral kernel for `y'' + y = f` on half-period anti-symmetric
functions (`f(t + π/Ω) = -f(t)`):
`(G_free f)(t) = (1 / (2 cos(π / (2Ω)))) ∫_t^{t + π/Ω} sin(s - t - π / (2Ω)) f(s) ds`. -/
def freeSiteGreenFun (Ω : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) *
    ∫ s in t..(t + Real.pi / Ω), Real.sin (s - t - Real.pi / (2 * Ω)) * f s

lemma freeSiteGreenFun_def (Ω : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    freeSiteGreenFun Ω f t =
      (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) *
        ∫ s in t..(t + Real.pi / Ω), Real.sin (s - t - Real.pi / (2 * Ω)) * f s := by
  unfold freeSiteGreenFun; rfl

lemma freeSiteGreenFun_antiperiod {Ω : ℝ} (f : SymmetricHalfPeriodScalar Ω) (t : ℝ) :
    freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) (t + Real.pi / Ω) =
      -freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t := by
  unfold freeSiteGreenFun
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s => Real.sin (s - (t + Real.pi / Ω) - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s)
    (Real.pi / Ω) (a := t) (b := t + Real.pi / Ω)
  rw [← hshift]
  have hint :
      ∫ u in t..(t + Real.pi / Ω),
        Real.sin (u + Real.pi / Ω - (t + Real.pi / Ω) - Real.pi / (2 * Ω)) *
          (f : ℝ →ᵇ ℝ) (u + Real.pi / Ω) =
      -∫ u in t..(t + Real.pi / Ω),
        Real.sin (u - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) u := by
    rw [← intervalIntegral.integral_neg (μ := MeasureTheory.volume)
      (a := t) (b := t + Real.pi / Ω)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have harg : u + Real.pi / Ω - (t + Real.pi / Ω) - Real.pi / (2 * Ω) =
        u - t - Real.pi / (2 * Ω) := by ring
    rw [harg, f.antiperiod u]
    ring
  rw [hint]
  ring

lemma freeSiteGreenFun_even {Ω : ℝ} (f : SymmetricHalfPeriodScalar Ω) (t : ℝ) :
    freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) (-t) = freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t := by
  unfold freeSiteGreenFun
  congr 1
  have hneg := intervalIntegral.integral_comp_neg
    (fun s => Real.sin (s - (-t) - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s)
    (a := t - Real.pi / Ω) (b := t)
  have ha : -(t - Real.pi / Ω) = -t + Real.pi / Ω := by ring
  rw [ha] at hneg
  rw [← hneg]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun w => Real.sin (-w - (-t) - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) (-w))
    (-Real.pi / Ω) (a := t) (b := t + Real.pi / Ω)
  have hb1 : t + -Real.pi / Ω = t - Real.pi / Ω := by ring
  have hb2 : t + Real.pi / Ω + -Real.pi / Ω = t := by ring
  rw [hb1, hb2] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have harg : -(u + -Real.pi / Ω) - -t - Real.pi / (2 * Ω) =
      -(u - t - Real.pi / (2 * Ω)) := by ring
  have hfarg : -(u + -Real.pi / Ω) = -(u - Real.pi / Ω) := by ring
  have hfval : (f : ℝ →ᵇ ℝ) (-(u - Real.pi / Ω)) = -(f : ℝ →ᵇ ℝ) u := by
    rw [f.even]
    have h := f.antiperiod (u - Real.pi / Ω)
    have hsub : u - Real.pi / Ω + Real.pi / Ω = u := by ring
    rw [hsub] at h
    linarith
  rw [harg, Real.sin_neg, hfarg, hfval]
  ring

lemma freeSiteGreenFun_shift {Ω : ℝ} (f : ℝ → ℝ) (h t : ℝ) :
    freeSiteGreenFun Ω (fun s => f (s + h)) t = freeSiteGreenFun Ω f (t + h) := by
  unfold freeSiteGreenFun
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s => Real.sin (s - (t + h) - Real.pi / (2 * Ω)) * f s)
    h (a := t) (b := t + Real.pi / Ω)
  have hb : t + Real.pi / Ω + h = t + h + Real.pi / Ω := by ring
  rw [hb] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have harg : u + h - (t + h) - Real.pi / (2 * Ω) = u - t - Real.pi / (2 * Ω) := by ring
  rw [harg]

lemma freeSiteGreenFun_ode {Ω : ℝ} (hΩ : 1 < Ω) (f : SymmetricHalfPeriodScalar Ω) :
    ContDiff ℝ 2 (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ)) ∧
      ∀ t : ℝ, deriv (deriv (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ))) t +
        freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t = (f : ℝ →ᵇ ℝ) t := by
  set τ : ℝ := Real.pi / Ω
  set c : ℝ := 1 / (2 * Real.cos (Real.pi / (2 * Ω)))
  have hcos_ne : Real.cos (Real.pi / (2 * Ω)) ≠ 0 := (cos_half_tau_pos hΩ).ne'
  let g₁ : ℝ → ℝ := fun s => Real.sin (s - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s
  let g₂ : ℝ → ℝ := fun s => Real.cos (s - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s
  let I₁ : ℝ → ℝ := fun t => ∫ s in t..(t + τ), g₁ s
  let I₂ : ℝ → ℝ := fun t => ∫ s in t..(t + τ), g₂ s
  have hg₁_cont : Continuous g₁ := by fun_prop
  have hg₂_cont : Continuous g₂ := by fun_prop
  have hI₁_deriv : ∀ t : ℝ,
      HasDerivAt I₁ (-2 * Real.sin t * Real.cos (Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) t) t := by
    intro t
    have hsplit : I₁ = fun x =>
        (∫ s in (0 : ℝ)..(x + τ), g₁ s) - (∫ s in (0 : ℝ)..x, g₁ s) := by
      funext x
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hg₁_cont.intervalIntegrable 0 x) (hg₁_cont.intervalIntegrable x (x + τ))
      linarith
    rw [hsplit]
    have hd1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x + τ), g₁ s) (g₁ (t + τ)) t := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        (hg₁_cont.intervalIntegrable 0 (t + τ))
        (hg₁_cont.stronglyMeasurableAtFilter _ _) hg₁_cont.continuousAt
      simpa [Function.comp_def] using h0.comp t ((hasDerivAt_id t).add_const τ)
    have hd2 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g₁ s) (g₁ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hg₁_cont.intervalIntegrable 0 t)
        (hg₁_cont.stronglyMeasurableAtFilter _ _) hg₁_cont.continuousAt
    convert hd1.sub hd2 using 1
    simp only [g₁, τ, f.antiperiod t]
    have harg : t + Real.pi / Ω - Real.pi / (2 * Ω) = t + Real.pi / (2 * Ω) := by ring
    rw [harg, Real.sin_add, Real.sin_sub]
    ring
  have hI₂_deriv : ∀ t : ℝ,
      HasDerivAt I₂ (-2 * Real.cos t * Real.cos (Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) t) t := by
    intro t
    have hsplit : I₂ = fun x =>
        (∫ s in (0 : ℝ)..(x + τ), g₂ s) - (∫ s in (0 : ℝ)..x, g₂ s) := by
      funext x
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hg₂_cont.intervalIntegrable 0 x) (hg₂_cont.intervalIntegrable x (x + τ))
      linarith
    rw [hsplit]
    have hd1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x + τ), g₂ s) (g₂ (t + τ)) t := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        (hg₂_cont.intervalIntegrable 0 (t + τ))
        (hg₂_cont.stronglyMeasurableAtFilter _ _) hg₂_cont.continuousAt
      simpa [Function.comp_def] using h0.comp t ((hasDerivAt_id t).add_const τ)
    have hd2 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g₂ s) (g₂ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hg₂_cont.intervalIntegrable 0 t)
        (hg₂_cont.stronglyMeasurableAtFilter _ _) hg₂_cont.continuousAt
    convert hd1.sub hd2 using 1
    simp only [g₂, τ, f.antiperiod t]
    have harg : t + Real.pi / Ω - Real.pi / (2 * Ω) = t + Real.pi / (2 * Ω) := by ring
    rw [harg, Real.cos_add, Real.cos_sub]
    ring
  have hdecomp : freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) =
      fun t => c * (Real.cos t * I₁ t - Real.sin t * I₂ t) := by
    funext t
    simp only [freeSiteGreenFun, c, τ, I₁, I₂, g₁, g₂]
    congr 1
    have h1 : ∫ s in t..(t + Real.pi / Ω),
        Real.sin (s - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s =
        ∫ s in t..(t + Real.pi / Ω),
          (Real.cos t * (Real.sin (s - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s) -
           Real.sin t * (Real.cos (s - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      have harg : s - t - Real.pi / (2 * Ω) = (s - Real.pi / (2 * Ω)) - t := by ring
      rw [harg, Real.sin_sub]
      ring
    rw [h1, intervalIntegral.integral_sub
      ((hg₁_cont.const_mul _).intervalIntegrable t (t + Real.pi / Ω))
      ((hg₂_cont.const_mul _).intervalIntegrable t (t + Real.pi / Ω)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let dy : ℝ → ℝ := fun t => -c * (Real.sin t * I₁ t + Real.cos t * I₂ t)
  have hderiv1 : ∀ t : ℝ, HasDerivAt (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ)) (dy t) t := by
    intro t
    rw [hdecomp]
    have ht1 := (Real.hasDerivAt_cos t).mul (hI₁_deriv t)
    have ht2 := (Real.hasDerivAt_sin t).mul (hI₂_deriv t)
    convert (ht1.sub ht2).const_mul c using 1
    simp only [dy]
    ring
  have hderiv2 : ∀ t : ℝ,
      HasDerivAt dy (-freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t + (f : ℝ →ᵇ ℝ) t) t := by
    intro t
    have ht1 := (Real.hasDerivAt_sin t).mul (hI₁_deriv t)
    have ht2 := (Real.hasDerivAt_cos t).mul (hI₂_deriv t)
    convert (ht1.add ht2).const_mul (-c) using 1
    rw [hdecomp]
    have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have hc : c * Real.cos (Real.pi / (2 * Ω)) = 1 / 2 := by
      simp only [c]
      field_simp
    calc
      -(c * (Real.cos t * I₁ t - Real.sin t * I₂ t)) + (f : ℝ →ᵇ ℝ) t =
          -c * (Real.cos t * I₁ t - Real.sin t * I₂ t) +
            2 * (c * Real.cos (Real.pi / (2 * Ω))) *
              (Real.sin t ^ 2 + Real.cos t ^ 2) * (f : ℝ →ᵇ ℝ) t := by
        rw [hc, htrig]; ring
      _ = -c * (Real.cos t * I₁ t + Real.sin t *
            (-2 * Real.sin t * Real.cos (Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) t) +
            (-Real.sin t * I₂ t + Real.cos t *
            (-2 * Real.cos t * Real.cos (Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) t))) := by
        ring
  have hderiv_eq : deriv (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ)) = dy :=
    funext fun t => (hderiv1 t).deriv
  have hderiv2_eq : deriv dy =
      fun t => -freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t + (f : ℝ →ᵇ ℝ) t :=
    funext fun t => (hderiv2 t).deriv
  have hdiff1 : Differentiable ℝ (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ)) :=
    fun t => (hderiv1 t).differentiableAt
  have hdiff2 : Differentiable ℝ dy :=
    fun t => (hderiv2 t).differentiableAt
  have hcont2 : Continuous (deriv dy) := by
    rw [hderiv2_eq]
    exact hdiff1.continuous.neg.add (f : ℝ →ᵇ ℝ).continuous
  have hcd_dy : ContDiff ℝ 1 dy := contDiff_one_iff_deriv.mpr ⟨hdiff2, hcont2⟩
  have hcd2 : ContDiff ℝ 2 (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ)) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff1, fun h => by simp at h, hderiv_eq ▸ hcd_dy⟩
  refine ⟨hcd2, fun t => ?_⟩
  rw [hderiv_eq, hderiv2_eq]
  ring

lemma freeSiteGreenFun_abs_le {Ω : ℝ} (hΩ : 1 < Ω) (f : SymmetricHalfPeriodScalar Ω) (t : ℝ) :
    |freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t| ≤ freeGreenBound Ω * ‖f‖ := by
  have hτ : 0 ≤ Real.pi / Ω := by positivity
  have hcos : 0 < Real.cos (Real.pi / (2 * Ω)) := cos_half_tau_pos hΩ
  have hc_nn : 0 ≤ 1 / (2 * Real.cos (Real.pi / (2 * Ω))) := by positivity
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (a := t) (b := t + Real.pi / Ω) fun s _ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |Real.sin (s - t - Real.pi / (2 * Ω))| * |(f : ℝ →ᵇ ℝ) s| ≤ 1 * ‖f‖ :=
          mul_le_mul (Real.abs_sin_le_one _) (f.abs_le_norm s) (abs_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
  have habs_sub : |t + Real.pi / Ω - t| = Real.pi / Ω := by
    have : t + Real.pi / Ω - t = Real.pi / Ω := by ring
    rw [this, abs_of_nonneg hτ]
  rw [habs_sub] at hint
  simp only [freeSiteGreenFun, abs_mul, abs_of_nonneg hc_nn, freeGreenBound]
  calc
    (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) *
        |∫ s in t..(t + Real.pi / Ω), Real.sin (s - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s|
      ≤ (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) * (‖f‖ * (Real.pi / Ω)) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hint) hc_nn
    _ = (Real.pi / Ω) / (2 * Real.cos (Real.pi / (2 * Ω))) * ‖f‖ := by ring

/-- Elementary Cauchy–Schwarz inequality for interval integrals on `a ≤ b`:
`(∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, (g s) ^ 2`. -/
lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, (g s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    set I : ℝ := ∫ s in a..b, g s
    set c : ℝ := I / (b - a)
    have hnonneg : 0 ≤ ∫ s in a..b, (g s - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    have hexp : ∫ s in a..b, (g s - c) ^ 2 =
        (∫ s in a..b, (g s) ^ 2) - 2 * c * I + c ^ 2 * (b - a) := by
      have h1 : (fun s => (g s - c) ^ 2) =
          fun s => ((g s) ^ 2 - 2 * c * g s) + c ^ 2 := by
        funext s; ring
      rw [h1,
        intervalIntegral.integral_add
          (f := fun s => (g s) ^ 2 - 2 * c * g s) (g := fun _ => c ^ 2)
          (((hg.pow 2).sub (hg.const_mul (2 * c))).intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b),
        intervalIntegral.integral_sub
          (f := fun s => (g s) ^ 2) (g := fun s => 2 * c * g s)
          ((hg.pow 2).intervalIntegrable a b)
          ((hg.const_mul (2 * c)).intervalIntegrable a b),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      simp only [I]
      ring
    rw [hexp] at hnonneg
    have hquad : 0 ≤ (∫ s in a..b, (g s) ^ 2) - I ^ 2 / (b - a) := by
      have hid : 2 * c * I - c ^ 2 * (b - a) = I ^ 2 / (b - a) := by
        simp only [c]
        field_simp
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hquad hba.le
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ hba.ne'] at hmul
    linarith

lemma freeSiteGreenFun_sq_le_integral {Ω : ℝ} (hΩ : 1 < Ω)
    (f : SymmetricHalfPeriodScalar Ω) (t : ℝ) :
    (freeSiteGreenFun Ω (f : ℝ →ᵇ ℝ) t) ^ 2 ≤
      ((Real.pi / Ω) / (2 * Real.cos (Real.pi / (2 * Ω))) ^ 2) *
        ∫ s in t..(t + Real.pi / Ω), ((f : ℝ →ᵇ ℝ) s) ^ 2 := by
  have hτ : 0 ≤ Real.pi / Ω := by positivity
  have hle : t ≤ t + Real.pi / Ω := by linarith
  have hcs := sq_intervalIntegral_le hle
    (g := fun s => Real.sin (s - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s) (by fun_prop)
  have hsub : t + Real.pi / Ω - t = Real.pi / Ω := by ring
  rw [hsub] at hcs
  have hc1 : Continuous (fun s => (Real.sin (s - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s) ^ 2) :=
    by fun_prop
  have hc2 : Continuous (fun s => ((f : ℝ →ᵇ ℝ) s) ^ 2) := by fun_prop
  have hint_le :
      ∫ s in t..(t + Real.pi / Ω), (Real.sin (s - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s) ^ 2 ≤
      ∫ s in t..(t + Real.pi / Ω), ((f : ℝ →ᵇ ℝ) s) ^ 2 := by
    refine intervalIntegral.integral_mono_on hle (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun s _ => ?_
    have hsin : (Real.sin (s - t - Real.pi / (2 * Ω))) ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (s - t - Real.pi / (2 * Ω)),
        abs_nonneg (Real.sin (s - t - Real.pi / (2 * Ω))),
        sq_abs (Real.sin (s - t - Real.pi / (2 * Ω)))]
    calc
      (Real.sin (s - t - Real.pi / (2 * Ω)) * (f : ℝ →ᵇ ℝ) s) ^ 2 =
          (Real.sin (s - t - Real.pi / (2 * Ω))) ^ 2 * ((f : ℝ →ᵇ ℝ) s) ^ 2 := by ring
      _ ≤ 1 * ((f : ℝ →ᵇ ℝ) s) ^ 2 :=
        mul_le_mul_of_nonneg_right hsin (sq_nonneg _)
      _ = ((f : ℝ →ᵇ ℝ) s) ^ 2 := one_mul _
  simp only [freeSiteGreenFun, mul_pow]
  have hc_sq : 0 ≤ (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) ^ 2 := sq_nonneg _
  have htot := le_trans hcs (mul_le_mul_of_nonneg_left hint_le hτ)
  have hden : (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) ^ 2 *
      ((Real.pi / Ω) * ∫ s in t..(t + Real.pi / Ω), ((f : ℝ →ᵇ ℝ) s) ^ 2) =
      ((Real.pi / Ω) / (2 ^ 2 * Real.cos (Real.pi / (2 * Ω)) ^ 2)) *
        ∫ s in t..(t + Real.pi / Ω), ((f : ℝ →ᵇ ℝ) s) ^ 2 := by ring
  exact le_trans (mul_le_mul_of_nonneg_left htot hc_sq) (le_of_eq hden)

end

end

end Papers.arxiv_2011_09738
