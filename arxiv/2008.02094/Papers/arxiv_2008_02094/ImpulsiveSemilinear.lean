module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Leiva, Walid Zouhair, Mozhgan
   entekhabi Entekhabi, Euro Lucena Delgado, "Approximate controllability of semi-linear heat
   equation with Non-instantaneous impulses, memory and delay", arXiv:2008.02094,
   https://arxiv.org/abs/2008.02094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2008_02094.LinearControllability

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Basic
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Impulsive Semilinear Evolution Equations with Memory and Delay

Abstract formulation and approximate-controllability pullback theorem for non-instantaneous
impulsive semilinear evolution equations with memory and finite point delay driven by a
strongly continuous semigroup `S` on a real Hilbert space `X` with control space `U`.

## Main declarations

- Partitions: `ImpulsivePartition`, `ImpulsivePartition.sLast`, `ImpulsivePartition.sLast_lt_T`,
  `ImpulsivePartition.strictMono_t`, `ImpulsivePartition.strictMono_s`.
- Trajectories: `IsPiecewiseContinuousOn`, `IsPiecewiseHistory`, `historyNorm`,
  `IsImpulsiveTrajectory`, `IsPiecewiseContinuousOn.totallyBounded_image`,
  `IsPiecewiseContinuousOn.isCompact_closure_image`, `IsPiecewiseContinuousOn.bddAbove_norm`,
  `IsPiecewiseContinuousOn.aestronglyMeasurable`, `IsPiecewiseContinuousOn.piecewise_join`,
  `IsImpulsiveTrajectory.isPiecewiseContinuousOn`,
  `IsImpulsiveTrajectory.shift_aestronglyMeasurable`, `continuousOn_duhamel_integral`,
  `memoryDelayForcing`, `IsImpulsiveMildSolution`,
  `IsImpulsiveMildSolution.eq_add_integral_of_sLast_lt`, `HasUniqueImpulsiveMildSolution`.
- Controllability: `IsApproxControllableImpulsive`, `integrableOn_memory_of_bounded`,
  `isApproxControllableImpulsive_of_pointDelay`, `isApproxControllableImpulsive_of_bounded_memory`,
  `continuousOn_pow_add_const`.
- Witnesses: `witnessPartition`, `exists_impulsiveSemilinear_approxControllable_witness`,
  `not_isApproxControllableImpulsive_zero_control`.

## Source correspondence

From `Semilinear_heat_equation_with_NII.tex` (`arXiv:2008.02094v3`):

- Section 1–2, partition, $\mathcal{PW}$, $\mathcal{PC}$, `(2.1)`–`(2.2)`, Def. 2.1 (`\label{Mild}`,
  `(2.3)`), standing uniqueness assumption (line 461): `ImpulsivePartition`, `IsPiecewiseHistory`,
  `historyNorm`, `IsImpulsiveTrajectory`, `memoryDelayForcing`, `IsImpulsiveMildSolution`,
  `HasUniqueImpulsiveMildSolution`.
- Section 4, Theorem 4.1 (`\label{4.2}` on `(4.1)`), Remark 4.1 (`obs`):
  `IsApproxControllableImpulsive`, `isApproxControllableImpulsive_of_pointDelay`,
  `isApproxControllableImpulsive_of_bounded_memory`, `continuousOn_pow_add_const`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2008_02094

/-! ### 1. Impulsive time partitions -/

/-- A non-instantaneous impulsive time partition
`0 = s₀ = t₀ < t₁ ≤ s₁ < t₂ ≤ s₂ < ⋯ < t_N ≤ s_N < t_{N+1} = T` on `[0, T]`. -/
@[ext]
structure ImpulsivePartition (N : ℕ) (T : ℝ) where
  /-- Switching times `t₀, t₁, ..., t_{N+1}` (`t₀ = 0`, `t_{N+1} = T`). -/
  t : Fin (N + 2) → ℝ
  /-- Recovery times `s₀, s₁, ..., s_N` (`s₀ = 0`). -/
  s : Fin (N + 1) → ℝ
  /-- Initial switching time `t₀ = 0`. -/
  t_zero : t 0 = 0
  /-- Initial recovery time `s₀ = 0`. -/
  s_zero : s 0 = 0
  /-- Terminal time `t_{N+1} = T`. -/
  t_last : t (Fin.last (N + 1)) = T
  /-- Each recovery time strictly precedes the next switching time: `s_i < t_{i+1}`. -/
  s_lt_t_succ : ∀ i : Fin (N + 1), s i < t i.succ
  /-- Each switching time precedes or equals its recovery time: `t_i ≤ s_i` (`1 ≤ i ≤ N`). -/
  t_succ_le_s_succ : ∀ i : Fin N, t i.succ.castSucc ≤ s i.succ

namespace ImpulsivePartition

variable {N : ℕ} {T : ℝ}

/-- The final recovery time `s_N` of an impulsive partition (`0` when `N = 0`). -/
def sLast (p : ImpulsivePartition N T) : ℝ := p.s (Fin.last N)

/-- Definitional equation for `ImpulsivePartition.sLast`. -/
theorem sLast_def (p : ImpulsivePartition N T) : p.sLast = p.s (Fin.last N) := rfl

/-- Strict monotonicity of the switching times `p.t`. -/
theorem strictMono_t (p : ImpulsivePartition N T) : StrictMono p.t :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.cases
    (by rw [Fin.castSucc_zero, p.t_zero, ← p.s_zero]; exact p.s_lt_t_succ 0)
    fun j ↦ by
      simp only [Fin.castSucc_succ]; exact (p.t_succ_le_s_succ j).trans_lt (p.s_lt_t_succ j.succ))

/-- Monotonicity of the switching times `p.t`. -/
theorem monotone_t (p : ImpulsivePartition N T) : Monotone p.t := p.strictMono_t.monotone

/-- Strict monotonicity of the recovery times `p.s`. -/
theorem strictMono_s (p : ImpulsivePartition N T) : StrictMono p.s :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    have hlt := p.s_lt_t_succ i.castSucc; rw [Fin.succ_castSucc] at hlt
    exact hlt.trans_le (p.t_succ_le_s_succ i)

/-- Monotonicity of the recovery times `p.s`. -/
theorem monotone_s (p : ImpulsivePartition N T) : Monotone p.s := p.strictMono_s.monotone

/-- Nonnegativity of every switching time `p.t i`. -/
theorem t_nonneg (p : ImpulsivePartition N T) (i : Fin (N + 2)) : 0 ≤ p.t i :=
  p.t_zero.symm.trans_le (p.monotone_t (Fin.zero_le i))

/-- Nonnegativity of every recovery time `p.s i`. -/
theorem s_nonneg (p : ImpulsivePartition N T) (i : Fin (N + 1)) : 0 ≤ p.s i :=
  p.s_zero.symm.trans_le (p.monotone_s (Fin.zero_le i))

/-- Every switching time satisfies `p.t i ≤ T`. -/
theorem t_le_T (p : ImpulsivePartition N T) (i : Fin (N + 2)) : p.t i ≤ T :=
  (p.monotone_t (Fin.le_last i)).trans_eq p.t_last

/-- Every recovery time satisfies `p.s i < T`. -/
theorem s_lt_T (p : ImpulsivePartition N T) (i : Fin (N + 1)) : p.s i < T :=
  (p.s_lt_t_succ i).trans_le (p.t_le_T i.succ)

/-- Nonnegativity of `p.sLast`. -/
theorem sLast_nonneg (p : ImpulsivePartition N T) : 0 ≤ p.sLast := p.s_nonneg (Fin.last N)

/-- The final recovery time satisfies `p.sLast < T`. -/
theorem sLast_lt_T (p : ImpulsivePartition N T) : p.sLast < T := p.s_lt_T (Fin.last N)

/-- Strict positivity of the terminal time `T` for any impulsive partition. -/
theorem T_pos (p : ImpulsivePartition N T) : 0 < T := p.sLast_nonneg.trans_lt p.sLast_lt_T

/-- Every interior switching time `t_{i+1}` (`i : Fin N`) satisfies `p.t i.succ.castSucc < T`. -/
theorem t_succ_lt_T (p : ImpulsivePartition N T) (i : Fin N) : p.t i.succ.castSucc < T :=
  (p.t_succ_le_s_succ i).trans_lt (p.s_lt_T i.succ)

/-- Every interior recovery time `s_{i+1}` (`i : Fin N`) satisfies `p.s i.succ < T`. -/
theorem s_succ_lt_T (p : ImpulsivePartition N T) (i : Fin N) : p.s i.succ < T := p.s_lt_T i.succ

/-- Strict positivity of the first positive switching time `t₁`. -/
theorem t_one_pos (p : ImpulsivePartition N T) : 0 < p.t (Fin.succ 0) :=
  p.s_zero.symm.trans_lt (p.s_lt_t_succ 0)

/-- Strict positivity of every interior switching time `t_{i+1}` (`i : Fin N`). -/
theorem t_succ_pos (p : ImpulsivePartition N T) (i : Fin N) : 0 < p.t i.succ.castSucc :=
  p.t_zero.symm.trans_lt (p.strictMono_t (Fin.lt_def.mpr (Nat.zero_lt_succ i)))

end ImpulsivePartition

/-! ### 2. Piecewise continuous histories and impulsive trajectories -/

section PiecewiseContinuous

/-- A function `φ : ℝ → X` is piecewise continuous on `[a, b]` if it is continuous outside a
finite subset of `[a, b]` and admits left limits on `(a, b]` and right limits on `[a, b)`. -/
def IsPiecewiseContinuousOn {X : Type*} [TopologicalSpace X] (φ : ℝ → X) (a b : ℝ) : Prop :=
  ∃ pts : Finset ℝ, ContinuousOn φ (Set.Icc a b \ (pts : Set ℝ)) ∧
    (∀ t ∈ Set.Ioc a b, ∃ y : X, Filter.Tendsto φ (𝓝[<] t) (𝓝 y)) ∧
    (∀ t ∈ Set.Ico a b, ∃ y : X, Filter.Tendsto φ (𝓝[>] t) (𝓝 y))

/-- Definitional equation for `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def {X : Type*} [TopologicalSpace X] (φ : ℝ → X) (a b : ℝ) :
    IsPiecewiseContinuousOn φ a b =
      (∃ pts : Finset ℝ, ContinuousOn φ (Set.Icc a b \ (pts : Set ℝ)) ∧
        (∀ t ∈ Set.Ioc a b, ∃ y : X, Filter.Tendsto φ (𝓝[<] t) (𝓝 y)) ∧
        (∀ t ∈ Set.Ico a b, ∃ y : X, Filter.Tendsto φ (𝓝[>] t) (𝓝 y))) := rfl

/-- Logical unfolding of `IsPiecewiseContinuousOn`. -/
@[simp, grind =]
theorem isPiecewiseContinuousOn_iff {X : Type*} [TopologicalSpace X] (φ : ℝ → X) (a b : ℝ) :
    IsPiecewiseContinuousOn φ a b ↔
      ∃ pts : Finset ℝ, ContinuousOn φ (Set.Icc a b \ (pts : Set ℝ)) ∧
        (∀ t ∈ Set.Ioc a b, ∃ y : X, Filter.Tendsto φ (𝓝[<] t) (𝓝 y)) ∧
        (∀ t ∈ Set.Ico a b, ∃ y : X, Filter.Tendsto φ (𝓝[>] t) (𝓝 y)) := Iff.rfl

/-- A piecewise continuous initial history on `[-r, 0]`. -/
def IsPiecewiseHistory {X : Type*} [TopologicalSpace X] (φ : ℝ → X) (r : ℝ) : Prop :=
  IsPiecewiseContinuousOn φ (-r) 0

/-- Definitional equation for `IsPiecewiseHistory`. -/
theorem isPiecewiseHistory_def {X : Type*} [TopologicalSpace X] (φ : ℝ → X) (r : ℝ) :
    IsPiecewiseHistory φ r = IsPiecewiseContinuousOn φ (-r) 0 := rfl

/-- Logical unfolding of `IsPiecewiseHistory`. -/
@[simp, grind =]
theorem isPiecewiseHistory_iff {X : Type*} [TopologicalSpace X] (φ : ℝ → X) (r : ℝ) :
    IsPiecewiseHistory φ r ↔ IsPiecewiseContinuousOn φ (-r) 0 := Iff.rfl

/-- Uniform supremum norm on `[-r, 0]` for piecewise continuous histories. -/
def historyNorm {X : Type*} [NormedAddCommGroup X] (r : ℝ) (φ : ℝ → X) : ℝ :=
  sSup ((fun t ↦ ‖φ t‖) '' Set.Icc (-r) 0)

/-- Definitional equation for `historyNorm`. -/
theorem historyNorm_def {X : Type*} [NormedAddCommGroup X] (r : ℝ) (φ : ℝ → X) :
    historyNorm r φ = sSup ((fun t ↦ ‖φ t‖) '' Set.Icc (-r) 0) := rfl

private theorem tendsto_nhdsWithin_Iio_of_continuousOn_diff_finite {X : Type*} [TopologicalSpace X]
    {φ : ℝ → X} {a b : ℝ} {pts : Finset ℝ} (hcont : ContinuousOn φ (Set.Icc a b \ (pts : Set ℝ)))
    {t : ℝ} (ht : t ∈ Set.Ioc a b) (ht_not : t ∉ (pts : Set ℝ)) :
    Filter.Tendsto φ (𝓝[<] t) (𝓝 (φ t)) :=
  (hcont t ⟨⟨ht.1.le, ht.2⟩, ht_not⟩).tendsto.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iio t)
      ((isOpen_Ioi.inter pts.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨ht.1, ht_not⟩))
      fun _ ⟨hst, hsa, hs_not⟩ ↦ ⟨⟨hsa.le, hst.le.trans ht.2⟩, hs_not⟩))

private theorem tendsto_nhdsWithin_Ioi_of_continuousOn_diff_finite {X : Type*} [TopologicalSpace X]
    {φ : ℝ → X} {a b : ℝ} {pts : Finset ℝ} (hcont : ContinuousOn φ (Set.Icc a b \ (pts : Set ℝ)))
    {t : ℝ} (ht : t ∈ Set.Ico a b) (ht_not : t ∉ (pts : Set ℝ)) :
    Filter.Tendsto φ (𝓝[>] t) (𝓝 (φ t)) :=
  (hcont t ⟨⟨ht.1, ht.2.le⟩, ht_not⟩).tendsto.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi t)
      ((isOpen_Iio.inter pts.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨ht.2, ht_not⟩))
      fun _ ⟨hts, hsb, hs_not⟩ ↦ ⟨⟨ht.1.trans hts.le, hsb.le⟩, hs_not⟩))

/-- Every function continuous on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem ContinuousOn.isPiecewiseContinuousOn {X : Type*} [TopologicalSpace X]
    {φ : ℝ → X} {a b : ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) : IsPiecewiseContinuousOn φ a b :=
  have hφ' : ContinuousOn φ (Set.Icc a b \ ((∅ : Finset ℝ) : Set ℝ)) := by simpa using hφ
  ⟨∅, hφ', fun t ht ↦ ⟨φ t, tendsto_nhdsWithin_Iio_of_continuousOn_diff_finite hφ' ht (by simp)⟩,
    fun t ht ↦ ⟨φ t, tendsto_nhdsWithin_Ioi_of_continuousOn_diff_finite hφ' ht (by simp)⟩⟩

private lemma isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc {X : Type*} [TopologicalSpace X]
    {φ ψ : ℝ → X} {a b : ℝ} (hφ : ContinuousOn φ (Set.Icc a b))
    (heq : Set.EqOn ψ φ (Set.Ioc a b)) : IsPiecewiseContinuousOn ψ a b := by
  have hS : Set.Icc a b \ (({a} : Finset ℝ) : Set ℝ) = Set.Ioc a b := by
    ext t; simp only [Finset.coe_singleton, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff,
      Set.mem_Ioc]
    exact ⟨fun ⟨⟨hat, htb⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hat (Ne.symm hne), htb⟩,
      fun ⟨hat, htb⟩ ↦ ⟨⟨hat.le, htb⟩, hat.ne'⟩⟩
  have hcont : ContinuousOn ψ (Set.Icc a b \ (({a} : Finset ℝ) : Set ℝ)) :=
    hS ▸ (hφ.mono Set.Ioc_subset_Icc_self).congr heq
  refine ⟨{a}, hcont, fun t ht ↦ ⟨ψ t, tendsto_nhdsWithin_Iio_of_continuousOn_diff_finite hcont ht
    (by simp [ht.1.ne'])⟩, fun t ht ↦ ⟨φ t, ?_⟩⟩
  refine ((hφ t ⟨ht.1, ht.2.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi t) (isOpen_Iio.mem_nhds ht.2))
      fun _ hs ↦ ⟨ht.1.trans hs.1.le, hs.2.le⟩))).congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi t) (isOpen_Iio.mem_nhds ht.2)] with s hs
  exact (heq ⟨ht.1.trans_lt hs.1, hs.2.le⟩).symm

/-- Congruence of `IsPiecewiseContinuousOn` under agreement on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.congr {X : Type*} [TopologicalSpace X]
    {φ ψ : ℝ → X} {a b : ℝ} (hφ : IsPiecewiseContinuousOn φ a b)
    (heq : Set.EqOn φ ψ (Set.Icc a b)) : IsPiecewiseContinuousOn ψ a b := by
  rcases hφ with ⟨pts, hcont, hL, hR⟩
  refine ⟨pts, hcont.congr (fun t ht ↦ (heq ht.1).symm), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hL t ht
    refine ⟨y, hy.congr' ?_⟩
    filter_upwards [inter_mem_nhdsWithin (Set.Iio t) (isOpen_Ioi.mem_nhds ht.1)] with s hs
    exact heq ⟨hs.2.le, hs.1.le.trans ht.2⟩
  · obtain ⟨y, hy⟩ := hR t ht
    refine ⟨y, hy.congr' ?_⟩
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi t) (isOpen_Iio.mem_nhds ht.2)] with s hs
    exact heq ⟨ht.1.trans hs.1.le, hs.2.le⟩

/-- Restriction of a piecewise continuous function from `[a, b]` to a subinterval `[a', b']`. -/
theorem IsPiecewiseContinuousOn.mono {X : Type*} [TopologicalSpace X]
    {φ : ℝ → X} {a b a' b' : ℝ} (hφ : IsPiecewiseContinuousOn φ a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseContinuousOn φ a' b' := by
  rcases hφ with ⟨pts, hcont, hL, hR⟩
  exact ⟨pts, hcont.mono (fun t ht ↦ ⟨⟨ha.trans ht.1.1, ht.1.2.trans hb⟩, ht.2⟩),
    fun t ht ↦ hL t ⟨ha.trans_lt ht.1, ht.2.trans hb⟩,
    fun t ht ↦ hR t ⟨ha.trans ht.1, ht.2.trans_le hb⟩⟩

/-- Joining two piecewise continuous functions at an intermediate point `c ∈ [a, b]`. -/
theorem IsPiecewiseContinuousOn.piecewise_join {X : Type*} [TopologicalSpace X]
    {φ : ℝ → X} {a c b : ℝ} (_ : a ≤ c) (_ : c ≤ b)
    (h1 : IsPiecewiseContinuousOn φ a c) (h2 : IsPiecewiseContinuousOn φ c b) :
    IsPiecewiseContinuousOn φ a b := by
  classical
  rcases h1 with ⟨pts1, hcont1, hL1, hR1⟩; rcases h2 with ⟨pts2, hcont2, hL2, hR2⟩
  refine ⟨pts1 ∪ pts2 ∪ {c}, fun x hx ↦ ?_,
    fun t ht ↦ (le_or_gt t c).elim (fun h ↦ hL1 t ⟨ht.1, h⟩) (fun h ↦ hL2 t ⟨h, ht.2⟩),
    fun t ht ↦ (lt_or_ge t c).elim (fun h ↦ hR1 t ⟨ht.1, h⟩) (fun h ↦ hR2 t ⟨h, ht.2⟩)⟩
  rcases (show x ≠ c from fun hxc ↦ hx.2 (by simp [hxc])).lt_or_gt with hlt | hgt
  · have hsub : (Set.Icc a b \ ((pts1 ∪ pts2 ∪ {c} : Finset ℝ) : Set ℝ)) ∩ Set.Iio c ⊆
        Set.Icc a c \ (pts1 : Set ℝ) :=
      fun y ⟨hy, hyc⟩ ↦ ⟨⟨hy.1.1, hyc.le⟩, fun hp ↦ hy.2 (by simp [hp])⟩
    exact ((hcont1 x ⟨⟨hx.1.1, hlt.le⟩, fun hp ↦ hx.2 (by simp [hp])⟩).mono hsub).mono_left
      (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt))))
  · have hsub : (Set.Icc a b \ ((pts1 ∪ pts2 ∪ {c} : Finset ℝ) : Set ℝ)) ∩ Set.Ioi c ⊆
        Set.Icc c b \ (pts2 : Set ℝ) :=
      fun y ⟨hy, hcy⟩ ↦ ⟨⟨hcy.le, hy.1.2⟩, fun hp ↦ hy.2 (by simp [hp])⟩
    exact ((hcont2 x ⟨⟨hgt.le, hx.1.2⟩, fun hp ↦ hx.2 (by simp [hp])⟩).mono hsub).mono_left
      (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt))))

/-- The image `φ '' Set.Icc a b` of a piecewise continuous function on `[a, b]` into a metric
space is totally bounded. -/
theorem IsPiecewiseContinuousOn.totallyBounded_image {X : Type*} [MetricSpace X]
    {φ : ℝ → X} {a b : ℝ} (hφ : IsPiecewiseContinuousOn φ a b) :
    TotallyBounded (φ '' Set.Icc a b) := by
  classical
  rcases hφ with ⟨_, _, hL, hR⟩; rw [Metric.totallyBounded_iff]; intro ε hε
  have hlocal : ∀ t : Set.Icc a b, ∃ δ > 0, ∃ yL yR : X,
      ∀ s ∈ Set.Ioo (t.1 - δ) (t.1 + δ) ∩ Set.Icc a b,
        φ s ∈ Metric.ball yL ε ∪ Metric.ball (φ t.1) ε ∪ Metric.ball yR ε := by
    rintro ⟨t, hta, htb⟩
    have hleft : ∃ δ₁ > 0, ∃ yL : X, ∀ s, a ≤ s → s < t → t - δ₁ < s → φ s ∈ Metric.ball yL ε := by
      rcases hta.eq_or_lt with hta_eq | hlt
      · exact ⟨1, one_pos, φ t, fun s has hst _ ↦
          False.elim (lt_irrefl _ ((hta_eq ▸ has).trans_lt hst))⟩
      · obtain ⟨yL, hyL⟩ := hL t ⟨hlt, htb⟩
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hyL ε hε
        exact ⟨δ₁, hδ₁, yL, fun s _ hst _ ↦
          hball hst (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst), neg_sub]; linarith)⟩
    have hright : ∃ δ₂ > 0, ∃ yR : X, ∀ s, t < s → s ≤ b → s < t + δ₂ → φ s ∈ Metric.ball yR ε := by
      rcases htb.eq_or_lt with htb_eq | hlt
      · exact ⟨1, one_pos, φ t, fun s hts hsb _ ↦
          False.elim (lt_irrefl _ (hts.trans_le (hsb.trans_eq htb_eq.symm)))⟩
      · obtain ⟨yR, hyR⟩ := hR t ⟨hta, hlt⟩
        obtain ⟨δ₂, hδ₂, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hyR ε hε
        exact ⟨δ₂, hδ₂, yR, fun s hts _ _ ↦
          hball hts (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]; linarith)⟩
    obtain ⟨δ₁, hδ₁, yL, hLprop⟩ := hleft; obtain ⟨δ₂, hδ₂, yR, hRprop⟩ := hright
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, yL, yR, fun s ⟨hsIoo, hsIcc⟩ ↦ ?_⟩
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact Or.inl (Or.inl (hLprop s hsIcc.1 hlt (by linarith [hsIoo.1, min_le_left δ₁ δ₂])))
    · exact Or.inl (Or.inr (Metric.mem_ball_self hε))
    · exact Or.inr (hRprop s hgt hsIcc.2 (by linarith [hsIoo.2, min_le_right δ₁ δ₂]))
  choose δ hδ_pos yL yR hcover using hlocal
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc a b ↦ Set.Ioo (t.1 - δ t) (t.1 + δ t)) (fun _ ↦ isOpen_Ioo) fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ⟨sub_lt_self t (hδ_pos ⟨t, ht⟩),
      lt_add_of_pos_right t (hδ_pos ⟨t, ht⟩)⟩⟩
  refine ⟨((F.biUnion fun t ↦ {yL t, φ t.1, yR t} : Finset X) : Set X), Finset.finite_toSet _,
    by rintro _ ⟨s, hsIcc, rfl⟩
       obtain ⟨t, htF, hsU⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hF hsIcc
       rcases hcover t s ⟨hsU, hsIcc⟩ with (h | h) | h <;> exact Set.mem_iUnion₂.mpr
         ⟨_, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, htF, by simp⟩), h⟩⟩

/-- In a complete metric space, the closure of the image of a piecewise continuous function on
`[a, b]` is compact. -/
theorem IsPiecewiseContinuousOn.isCompact_closure_image {X : Type*} [MetricSpace X]
    [CompleteSpace X] {φ : ℝ → X} {a b : ℝ} (hφ : IsPiecewiseContinuousOn φ a b) :
    IsCompact (closure (φ '' Set.Icc a b)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hφ.totallyBounded_image.closure, isClosed_closure.isComplete⟩

/-- A piecewise continuous function on `[a, b]` into a normed group has bounded norm on `[a, b]`.
-/
theorem IsPiecewiseContinuousOn.bddAbove_norm {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} {a b : ℝ} (hφ : IsPiecewiseContinuousOn φ a b) :
    BddAbove ((fun t ↦ ‖φ t‖) '' Set.Icc a b) := by
  obtain ⟨C, hC⟩ := hφ.totallyBounded_image.isBounded.exists_norm_le
  exact ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hC (φ t) (Set.mem_image_of_mem φ ht)⟩

/-- Nonnegativity of `historyNorm r φ` for any history function `φ`. -/
theorem historyNorm_nonneg {X : Type*} [NormedAddCommGroup X] (r : ℝ) (φ : ℝ → X) :
    0 ≤ historyNorm r φ := Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ norm_nonneg _

/-- Pointwise norm bound `‖φ t‖ ≤ historyNorm r φ` for `t ∈ [-r, 0]` and piecewise history `φ`.
-/
theorem IsPiecewiseHistory.norm_le_historyNorm {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} {r : ℝ} (hφ : IsPiecewiseHistory φ r) {t : ℝ} (ht : t ∈ Set.Icc (-r) 0) :
    ‖φ t‖ ≤ historyNorm r φ := le_csSup hφ.bddAbove_norm (Set.mem_image_of_mem _ ht)

/-- Almost-everywhere strong measurability of a piecewise continuous function on `Set.Icc a b`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} {a b : ℝ} (hφ : IsPiecewiseContinuousOn φ a b) :
    AEStronglyMeasurable φ (volume.restrict (Set.Icc a b)) := by
  rcases hφ with ⟨pts, hcont, _, _⟩
  have hset : (Set.Icc a b \ (pts : Set ℝ)) =ᵐ[volume] Set.Icc a b := by
    filter_upwards [compl_mem_ae_iff.mpr (pts.finite_toSet.measure_zero volume)] with _ hx
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
  rw [← Measure.restrict_congr_set hset]
  exact hcont.aestronglyMeasurable (measurableSet_Icc.diff pts.measurableSet)

/-- Almost-everywhere strong measurability of a piecewise continuous function on `Set.Ioc a b`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable_Ioc {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} {a b : ℝ} (hφ : IsPiecewiseContinuousOn φ a b) :
    AEStronglyMeasurable φ (volume.restrict (Set.Ioc a b)) :=
  hφ.aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

/-- Membership in `mathcal{PC}([-r, T]; X)`: piecewise continuous on `[-r, 0]`, continuous on
`[0, T] \ {t₁, ..., t_N}`, left-continuous at each `t_i`, and admitting right limits at each
`t_i`. -/
def IsImpulsiveTrajectory {X : Type*} [TopologicalSpace X] {N : ℕ} {T : ℝ}
    (p : ImpulsivePartition N T) (r : ℝ) (φ : ℝ → X) : Prop :=
  IsPiecewiseHistory φ r ∧ ContinuousOn φ
    (Set.Icc 0 T \ (Finset.image (fun i : Fin N ↦ p.t i.succ.castSucc) Finset.univ : Set ℝ)) ∧
  (∀ i : Fin N, Filter.Tendsto φ (𝓝[<] p.t i.succ.castSucc) (𝓝 (φ (p.t i.succ.castSucc)))) ∧
  (∀ i : Fin N, ∃ y : X, Filter.Tendsto φ (𝓝[>] p.t i.succ.castSucc) (𝓝 y))

/-- Definitional equation for `IsImpulsiveTrajectory`. -/
theorem isImpulsiveTrajectory_def {X : Type*} [TopologicalSpace X] {N : ℕ} {T : ℝ}
    (p : ImpulsivePartition N T) (r : ℝ) (φ : ℝ → X) :
    IsImpulsiveTrajectory p r φ =
      (IsPiecewiseHistory φ r ∧ ContinuousOn φ (Set.Icc 0 T \
        (Finset.image (fun i : Fin N ↦ p.t i.succ.castSucc) Finset.univ : Set ℝ)) ∧
      (∀ i : Fin N, Filter.Tendsto φ (𝓝[<] p.t i.succ.castSucc) (𝓝 (φ (p.t i.succ.castSucc)))) ∧
      (∀ i : Fin N, ∃ y : X, Filter.Tendsto φ (𝓝[>] p.t i.succ.castSucc) (𝓝 y))) := rfl

/-- Logical unfolding of `IsImpulsiveTrajectory`. -/
@[simp, grind =]
theorem isImpulsiveTrajectory_iff {X : Type*} [TopologicalSpace X] {N : ℕ} {T : ℝ}
    (p : ImpulsivePartition N T) (r : ℝ) (φ : ℝ → X) :
    IsImpulsiveTrajectory p r φ ↔
      IsPiecewiseHistory φ r ∧ ContinuousOn φ (Set.Icc 0 T \
        (Finset.image (fun i : Fin N ↦ p.t i.succ.castSucc) Finset.univ : Set ℝ)) ∧
      (∀ i : Fin N, Filter.Tendsto φ (𝓝[<] p.t i.succ.castSucc) (𝓝 (φ (p.t i.succ.castSucc)))) ∧
      (∀ i : Fin N, ∃ y : X, Filter.Tendsto φ (𝓝[>] p.t i.succ.castSucc) (𝓝 y)) := Iff.rfl

/-- An impulsive trajectory is piecewise continuous on `[0, T]`. -/
theorem IsImpulsiveTrajectory.isPiecewiseContinuousOn_Icc_zero {X : Type*} [TopologicalSpace X]
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ} {φ : ℝ → X}
    (hφ : IsImpulsiveTrajectory p r φ) : IsPiecewiseContinuousOn φ 0 T := by
  classical
  rcases hφ with ⟨_, hcont, hL, hR⟩
  let pts : Finset ℝ := Finset.image (fun i : Fin N ↦ p.t i.succ.castSucc) Finset.univ
  refine ⟨pts, hcont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hmem : t ∈ (pts : Set ℝ)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      exact ⟨φ (p.t i.succ.castSucc), hL i⟩
    · exact ⟨φ t, tendsto_nhdsWithin_Iio_of_continuousOn_diff_finite hcont ht hmem⟩
  · by_cases hmem : t ∈ (pts : Set ℝ)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem); exact hR i
    · exact ⟨φ t, tendsto_nhdsWithin_Ioi_of_continuousOn_diff_finite hcont ht hmem⟩

/-- An impulsive trajectory is piecewise continuous on `[-r, T]` whenever `0 ≤ r`. -/
theorem IsImpulsiveTrajectory.isPiecewiseContinuousOn {X : Type*} [TopologicalSpace X]
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → X}
    (hφ : IsImpulsiveTrajectory p r φ) : IsPiecewiseContinuousOn φ (-r) T :=
  IsPiecewiseContinuousOn.piecewise_join (neg_nonpos.mpr hr) p.T_pos.le
    hφ.1 hφ.isPiecewiseContinuousOn_Icc_zero

/-- Boundedness of the norm of an impulsive trajectory on `[-r, T]` whenever `0 ≤ r`. -/
theorem IsImpulsiveTrajectory.bddAbove_norm {X : Type*} [NormedAddCommGroup X]
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → X}
    (hφ : IsImpulsiveTrajectory p r φ) : BddAbove ((fun t ↦ ‖φ t‖) '' Set.Icc (-r) T) :=
  (hφ.isPiecewiseContinuousOn hr).bddAbove_norm

/-- Almost-everywhere strong measurability of an impulsive trajectory on `(-r, T]` for `0 ≤ r`.
-/
theorem IsImpulsiveTrajectory.aestronglyMeasurable {X : Type*} [NormedAddCommGroup X]
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → X}
    (hφ : IsImpulsiveTrajectory p r φ) :
    AEStronglyMeasurable φ (volume.restrict (Set.Ioc (-r) T)) :=
  (hφ.isPiecewiseContinuousOn hr).aestronglyMeasurable_Ioc

/-- Almost-everywhere strong measurability of the delayed state `s ↦ φ (s - r)` on `(0, T]` when
`0 ≤ r`. -/
theorem IsPiecewiseContinuousOn.shift_aestronglyMeasurable {X : Type*} [NormedAddCommGroup X]
    {T r : ℝ} (hr : 0 ≤ r) {φ : ℝ → X} (hφ : IsPiecewiseContinuousOn φ (-r) T) :
    AEStronglyMeasurable (fun s : ℝ ↦ φ (s - r)) (volume.restrict (Set.Ioc 0 T)) := by
  have hmeas_pre : (fun s : ℝ ↦ s - r) ⁻¹' Set.Ioc (-r) (T - r) = Set.Ioc 0 T := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun s : ℝ ↦ s - r) (volume.restrict (Set.Ioc 0 T))
      (volume.restrict (Set.Ioc (-r) (T - r))) :=
    hmeas_pre ▸ (measurePreserving_sub_right volume r).restrict_preimage measurableSet_Ioc
  exact (hφ.aestronglyMeasurable.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right (sub_le_self T hr))) le_rfl)).comp_quasiMeasurePreserving
    hmp.quasiMeasurePreserving

/-- Almost-everywhere strong measurability of `s ↦ φ (s - r)` on `(0, T]` for an impulsive
trajectory when `0 ≤ r`. -/
theorem IsImpulsiveTrajectory.shift_aestronglyMeasurable {X : Type*} [NormedAddCommGroup X]
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ} (hr : 0 ≤ r) {φ : ℝ → X}
    (hφ : IsImpulsiveTrajectory p r φ) :
    AEStronglyMeasurable (fun s : ℝ ↦ φ (s - r)) (volume.restrict (Set.Ioc 0 T)) :=
  (hφ.isPiecewiseContinuousOn hr).shift_aestronglyMeasurable hr

end PiecewiseContinuous

/-! ### 3. Duhamel continuity, memory-delay forcing, and mild solutions -/

section DuhamelIntegrable

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Integrability of `s ↦ S.realOperator (t - s) (F s)` on `(a, b]` whenever `F` is integrable on
`(a, b]`. -/
theorem integrableOn_realOperator_sub_apply
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {a b : ℝ} (t : ℝ) {F : ℝ → X} (hF : IntegrableOn F (Set.Ioc a b) volume) :
    IntegrableOn (fun s : ℝ ↦ S.realOperator (t - s) (F s)) (Set.Ioc a b) volume := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let C : ℝ := M * Real.exp (max ω 0 * max (t - a) 0)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ S.realOperator (t - s) (F s))
      (volume.restrict (Set.Ioc a b)) := by
    simpa using aestronglyMeasurable_realOperator_comp S (ContinuousLinearMap.id ℝ X) t
      hF.aestronglyMeasurable
  have hbound : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      ‖S.realOperator (t - s) (F s)‖ ≤ C * ‖F s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hS : ‖S.realOperator (t - s)‖ ≤ C := by
      rw [← S.realOperator_max_zero]
      exact hb.norm_le_mul_exp_max_zero_mul_of_le (le_max_right _ _)
        (max_le_max_right 0 (sub_le_sub_left hs.1.le t))
    exact ((S.realOperator (t - s)).le_opNorm (F s)).trans
      (mul_le_mul_of_nonneg_right hS (norm_nonneg (F s)))
  exact (hF.norm.const_mul C).mono' hmeas hbound

/-- Continuity of the Duhamel variation-of-constants trajectory
`t ↦ S(t - a) z + ∫ s in (a, t], S(t - s) F(s)` on `[a, b]` for any forcing `F` integrable on
`(a, b]`. -/
theorem continuousOn_duhamel_integral
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {a b : ℝ} (_ : a ≤ b) (z : X) {F : ℝ → X} (hF : IntegrableOn F (Set.Ioc a b) volume) :
    ContinuousOn
      (fun t : ℝ ↦ S.realOperator (t - a) z + ∫ s in Set.Ioc a t, S.realOperator (t - s) (F s))
      (Set.Icc a b) := by
  have horb : ContinuousOn (fun t : ℝ ↦ S.realOperator (t - a) z) (Set.Icc a b) :=
    ((S.continuous_realOperator_apply z).comp (continuous_id.sub continuous_const)).continuousOn
  refine horb.add fun t₀ ht₀ ↦ ?_
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * (b - a))
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let g : ℝ → ℝ → X := fun t s ↦ (Set.Ioc a t).indicator (fun s ↦ S.realOperator (t - s) (F s)) s
  have hint_eq : ∀ t ∈ Set.Icc a b, (∫ s in Set.Ioc a t, S.realOperator (t - s) (F s)) =
      ∫ s in Set.Ioc a b, g t s := fun t ht ↦ by
    change _ = ∫ s in Set.Ioc a b, (Set.Ioc a t).indicator (fun s ↦ S.realOperator (t - s) (F s)) s
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2)]
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (g t) (volume.restrict (Set.Ioc a b)) := fun t ↦
    (aestronglyMeasurable_realOperator_comp S (ContinuousLinearMap.id ℝ X) t
      hF.aestronglyMeasurable).indicator measurableSet_Ioc
  have hbound : ∀ᶠ t in 𝓝[Set.Icc a b] t₀,
      ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)), ‖g t s‖ ≤ K * ‖F s‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hst : s ∈ Set.Ioc a t
    · simp only [g, Set.indicator_of_mem hst]
      exact ((S.realOperator (t - s)).le_opNorm (F s)).trans (mul_le_mul_of_nonneg_right
        (hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hst.2) (sub_le_sub ht.2 hs.1.le))
        (norm_nonneg (F s)))
    · simp only [g, Set.indicator_of_notMem hst, norm_zero]; exact mul_nonneg hK (norm_nonneg (F s))
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      Tendsto (fun t ↦ g t s) (𝓝[Set.Icc a b] t₀) (𝓝 (g t₀ s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ s, s ≠ t₀)] with s hs hst₀
    rcases hst₀.lt_or_gt with hlt | hgt
    · have hev : ∀ᶠ t in 𝓝[Set.Icc a b] t₀, g t s = S.realOperator (t - s) (F s) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hlt)] with t ht
        exact Set.indicator_of_mem (s := Set.Ioc a t) ⟨hs.1, ht.le⟩ _
      dsimp only [g]; rw [Set.indicator_of_mem (s := Set.Ioc a t₀) ⟨hs.1, hlt.le⟩ _]
      exact (((S.continuous_realOperator_apply (F s)).comp
        (continuous_id.sub continuous_const)).continuousWithinAt.tendsto).congr'
          (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ t in 𝓝[Set.Icc a b] t₀, g t s = 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hgt)] with t ht
        exact Set.indicator_of_notMem (s := Set.Ioc a t) (fun hmem ↦ not_lt_of_ge hmem.2 ht) _
      dsimp only [g]
      rw [Set.indicator_of_notMem (s := Set.Ioc a t₀) (fun hmem ↦ not_lt_of_ge hmem.2 hgt) _]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend := tendsto_integral_filter_of_dominated_convergence (fun s ↦ K * ‖F s‖)
    (Eventually.of_forall hmeas) hbound (hF.norm.const_mul K) hlim
  rw [← hint_eq t₀ ht₀] at htend
  exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hint_eq t ht).symm)

end DuhamelIntegrable

section MemoryDelayDef

variable {U X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The combined memory and delayed-reaction forcing term
`f²(t, ω, u(t)) = ∫ s in (0, t], M(t, s) • g₁(ω(s - r)) + f₁(t, ω(t - r), u(t))`. -/
def memoryDelayForcing (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X)
    (r : ℝ) (ω : ℝ → X) (u : ℝ → U) (t : ℝ) : X :=
  (∫ s in Set.Ioc 0 t, M t s • g₁ (ω (s - r))) + f₁ t (ω (t - r)) (u t)

/-- Definitional equation for `memoryDelayForcing`. -/
theorem memoryDelayForcing_def (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X)
    (r : ℝ) (ω : ℝ → X) (u : ℝ → U) : memoryDelayForcing M g₁ f₁ r ω u =
      fun t ↦ (∫ s in Set.Ioc 0 t, M t s • g₁ (ω (s - r))) + f₁ t (ω (t - r)) (u t) := rfl

/-- Pointwise evaluation of `memoryDelayForcing`. -/
@[simp, grind =]
theorem memoryDelayForcing_apply (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X)
    (r : ℝ) (ω : ℝ → X) (u : ℝ → U) (t : ℝ) : memoryDelayForcing M g₁ f₁ r ω u t =
      (∫ s in Set.Ioc 0 t, M t s • g₁ (ω (s - r))) + f₁ t (ω (t - r)) (u t) := rfl

end MemoryDelayDef

section ImpulsiveMildDefs

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
  {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) (r : ℝ)
  (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X) (G₁ : Fin N → ℝ → X → U → X)

/-- An impulsive mild solution `ω : ℝ → X` of the non-instantaneous impulsive semilinear system
with memory, delay `r`, history `h`, and control `u`. -/
def IsImpulsiveMildSolution (h : ℝ → X) (u : ℝ → U) (ω : ℝ → X) : Prop :=
  IsImpulsiveTrajectory p r ω ∧ (∀ t ∈ Set.Icc (-r) 0, ω t = h t) ∧
  (∀ t ∈ Set.Icc 0 (p.t (Fin.succ 0)), ω t = S.realOperator t (h 0) + ∫ s in Set.Ioc 0 t,
    S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s)) ∧
  (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.t i.succ.castSucc) (p.s i.succ) →
    ω t = G₁ i t (ω t) (u t)) ∧
  (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.s i.succ) (p.t i.succ.succ) → ω t =
    S.realOperator (t - p.s i.succ) (G₁ i (p.s i.succ) (ω (p.s i.succ)) (u (p.s i.succ))) +
      ∫ s in Set.Ioc (p.s i.succ) t,
        S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s))

/-- Definitional equation for `IsImpulsiveMildSolution`. -/
theorem isImpulsiveMildSolution_def (h : ℝ → X) (u : ℝ → U) (ω : ℝ → X) :
    IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω =
      (IsImpulsiveTrajectory p r ω ∧ (∀ t ∈ Set.Icc (-r) 0, ω t = h t) ∧
      (∀ t ∈ Set.Icc 0 (p.t (Fin.succ 0)), ω t = S.realOperator t (h 0) + ∫ s in Set.Ioc 0 t,
        S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s)) ∧
      (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.t i.succ.castSucc) (p.s i.succ) →
        ω t = G₁ i t (ω t) (u t)) ∧
      (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.s i.succ) (p.t i.succ.succ) → ω t =
        S.realOperator (t - p.s i.succ) (G₁ i (p.s i.succ) (ω (p.s i.succ)) (u (p.s i.succ))) +
          ∫ s in Set.Ioc (p.s i.succ) t,
            S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s))) := rfl

/-- Logical unfolding of `IsImpulsiveMildSolution`. -/
@[simp, grind =]
theorem isImpulsiveMildSolution_iff (h : ℝ → X) (u : ℝ → U) (ω : ℝ → X) :
    IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω ↔
      IsImpulsiveTrajectory p r ω ∧ (∀ t ∈ Set.Icc (-r) 0, ω t = h t) ∧
      (∀ t ∈ Set.Icc 0 (p.t (Fin.succ 0)), ω t = S.realOperator t (h 0) + ∫ s in Set.Ioc 0 t,
        S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s)) ∧
      (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.t i.succ.castSucc) (p.s i.succ) →
        ω t = G₁ i t (ω t) (u t)) ∧
      (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.s i.succ) (p.t i.succ.succ) → ω t =
        S.realOperator (t - p.s i.succ) (G₁ i (p.s i.succ) (ω (p.s i.succ)) (u (p.s i.succ))) +
          ∫ s in Set.Ioc (p.s i.succ) t,
            S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s)) := Iff.rfl

/-- Well-posedness hypothesis: for every piecewise continuous history `h` and square-integrable
control `u`, the impulsive system has a unique mild solution on `[-r, T]`. -/
def HasUniqueImpulsiveMildSolution : Prop :=
  ∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
    (∃ ω : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω) ∧
    (∀ ω₁ ω₂ : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω₁ →
      IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω₂ → Set.EqOn ω₁ ω₂ (Set.Icc (-r) T))

/-- Definitional equation for `HasUniqueImpulsiveMildSolution`. -/
theorem hasUniqueImpulsiveMildSolution_def : HasUniqueImpulsiveMildSolution S B p r M g₁ f₁ G₁ =
    (∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
      (∃ ω : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω) ∧
      (∀ ω₁ ω₂ : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω₁ →
        IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω₂ → Set.EqOn ω₁ ω₂ (Set.Icc (-r) T))) := rfl

/-- Logical unfolding of `HasUniqueImpulsiveMildSolution`. -/
@[simp, grind =]
theorem hasUniqueImpulsiveMildSolution_iff : HasUniqueImpulsiveMildSolution S B p r M g₁ f₁ G₁ ↔
    ∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
      (∃ ω : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω) ∧
      (∀ ω₁ ω₂ : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω₁ →
        IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω₂ →
          Set.EqOn ω₁ ω₂ (Set.Icc (-r) T)) := Iff.rfl

/-- Prefix mild-solution equations restricted to `[-r, τ]` (clauses `(2)`–`(5)` up to `τ`). -/
private def IsImpulsiveMildSolutionOnPrefix (h : ℝ → X) (u : ℝ → U) (τ : ℝ) (ω : ℝ → X) : Prop :=
  (∀ t ∈ Set.Icc (-r) 0, t ≤ τ → ω t = h t) ∧ (∀ t ∈ Set.Icc 0 (p.t (Fin.succ 0)), t ≤ τ →
    ω t = S.realOperator t (h 0) + ∫ s in Set.Ioc 0 t,
      S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s)) ∧
  (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.t i.succ.castSucc) (p.s i.succ) → t ≤ τ →
    ω t = G₁ i t (ω t) (u t)) ∧
  (∀ (i : Fin N) (t : ℝ), t ∈ Set.Ioc (p.s i.succ) (p.t i.succ.succ) → t ≤ τ → ω t =
    S.realOperator (t - p.s i.succ) (G₁ i (p.s i.succ) (ω (p.s i.succ)) (u (p.s i.succ))) +
      ∫ s in Set.Ioc (p.s i.succ) t,
        S.realOperator (t - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s))

/-- Prefix uniqueness: for every `τ ∈ [0, T]`, any two functions satisfying the mild solution
equations on `[-r, τ]` agree on `[-r, τ]`. -/
private def HasPrefixUniqueImpulsiveMildSolution : Prop :=
  ∀ τ ∈ Set.Icc 0 T, ∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ u : ℝ → U,
    MemLp u 2 (volume.restrict (Set.Ioc 0 T)) → ∀ ω₁ ω₂ : ℝ → X,
      IsImpulsiveMildSolutionOnPrefix S B p r M g₁ f₁ G₁ h u τ ω₁ →
      IsImpulsiveMildSolutionOnPrefix S B p r M g₁ f₁ G₁ h u τ ω₂ → Set.EqOn ω₁ ω₂ (Set.Icc (-r) τ)

end ImpulsiveMildDefs

section PullbackIdentity

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem duhamel_pullback_step (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {a b l : ℝ} (hl : 0 ≤ l) (ha : a ≤ b - l) (z : X) {F : ℝ → X}
    (hF : IntegrableOn F (Set.Ioc a b) volume) :
    S.realOperator (b - a) z + ∫ s in Set.Ioc a b, S.realOperator (b - s) (F s) =
      S.realOperator l (S.realOperator (b - l - a) z +
          ∫ s in Set.Ioc a (b - l), S.realOperator (b - l - s) (F s)) +
        ∫ s in Set.Ioc (b - l) b, S.realOperator (b - s) (F s) := by
  have hblb : b - l ≤ b := sub_le_self b hl
  have hfull := integrableOn_realOperator_sub_apply S b hF
  have hsplit : (∫ s in Set.Ioc a b, S.realOperator (b - s) (F s)) =
      (∫ s in Set.Ioc a (b - l), S.realOperator (b - s) (F s)) +
        (∫ s in Set.Ioc (b - l) b, S.realOperator (b - s) (F s)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha hblb]
    exact setIntegral_union (Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1.2 hx2.1)
      measurableSet_Ioc (hfull.mono_set (Set.Ioc_subset_Ioc_right hblb))
      (hfull.mono_set (Set.Ioc_subset_Ioc_left ha))
  have hpush : S.realOperator l (∫ s in Set.Ioc a (b - l), S.realOperator (b - l - s) (F s)) =
      ∫ s in Set.Ioc a (b - l), S.realOperator (b - s) (F s) := by
    rw [← (S.realOperator l).integral_comp_comm
      (integrableOn_realOperator_sub_apply S (b - l) (hF.mono_set (Set.Ioc_subset_Ioc_right hblb)))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← S.realOperator_add_apply l (b - l - s) hl (sub_nonneg.mpr hs.2),
      show l + (b - l - s) = b - s by ring]
  rw [show S.realOperator (b - a) z = S.realOperator l (S.realOperator (b - l - a) z) by
    rw [← S.realOperator_add_apply l (b - l - a) hl (sub_nonneg.mpr ha),
      show l + (b - l - a) = b - a by ring], hsplit, map_add, hpush, add_assoc]

/-- Pullback identity on the final interval `(s_N, T]` when `p.sLast < T - l` and the forcing
`B (u s) + memoryDelayForcing ... s` is integrable on `(s_N, T]`. -/
theorem IsImpulsiveMildSolution.eq_add_integral_of_sLast_lt_of_integrableOn
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ}
    {M : ℝ → ℝ → ℝ} {g₁ : X → X} {f₁ : ℝ → X → U → X}
    {G₁ : Fin N → ℝ → X → U → X} {h : ℝ → X} {u : ℝ → U} {ω : ℝ → X}
    (hω : IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω)
    {l : ℝ} (hl : 0 ≤ l) (hsLast : p.sLast < T - l)
    (hF : IntegrableOn (fun s ↦ B (u s) + memoryDelayForcing M g₁ f₁ r ω u s)
      (Set.Ioc p.sLast T) volume) :
    ω T = S.realOperator l (ω (T - l)) +
      ∫ s in Set.Ioc (T - l) T,
        S.realOperator (T - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s) := by
  have hTl_le : T - l ≤ T := sub_le_self T hl
  cases N with
  | zero =>
    have hs0 : p.sLast = 0 := by rw [p.sLast_def, Fin.last_zero, p.s_zero]
    have ht1 : p.t (Fin.succ 0) = T := by simpa using p.t_last
    rw [hω.2.2.1 T ⟨p.T_pos.le, ht1.symm.le⟩,
      hω.2.2.1 (T - l) ⟨by linarith [hs0 ▸ hsLast], hTl_le.trans ht1.symm.le⟩]
    have hstep := duhamel_pullback_step S hl (by linarith [hs0 ▸ hsLast]) (h 0) (hs0 ▸ hF)
    simp only [sub_zero] at hstep; exact hstep
  | succ k =>
    let iLast : Fin (k + 1) := Fin.last k
    have hsi : p.s iLast.succ = p.sLast := by simp [iLast, p.sLast_def, Fin.succ_last]
    have hti : p.t iLast.succ.succ = T := by
      rw [show iLast.succ.succ = Fin.last (k + 2) by simp [iLast, Fin.succ_last], p.t_last]
    rw [hω.2.2.2.2 iLast T (by rw [hsi, hti]; exact ⟨p.sLast_lt_T, le_rfl⟩),
      hω.2.2.2.2 iLast (T - l) (by rw [hsi, hti]; exact ⟨hsLast, hTl_le⟩), hsi]
    exact duhamel_pullback_step S hl hsLast.le
      (G₁ iLast p.sLast (ω p.sLast) (u p.sLast)) (hsi ▸ hF)

/-- Pullback identity on `(s_N, T]` assuming `MemLp u 2 (volume.restrict (Set.Ioc 0 T))` and
integrability of `memoryDelayForcing` on `(s_N, T]`. -/
theorem IsImpulsiveMildSolution.eq_add_integral_of_sLast_lt
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ}
    {M : ℝ → ℝ → ℝ} {g₁ : X → X} {f₁ : ℝ → X → U → X}
    {G₁ : Fin N → ℝ → X → U → X} {h : ℝ → X} {u : ℝ → U} {ω : ℝ → X}
    (hω : IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω)
    {l : ℝ} (hl : 0 ≤ l) (hsLast : p.sLast < T - l)
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T)))
    (hmem : IntegrableOn (memoryDelayForcing M g₁ f₁ r ω u) (Set.Ioc p.sLast T) volume) :
    ω T = S.realOperator l (ω (T - l)) +
      ∫ s in Set.Ioc (T - l) T,
        S.realOperator (T - s) (B (u s) + memoryDelayForcing M g₁ f₁ r ω u s) :=
  hω.eq_add_integral_of_sLast_lt_of_integrableOn hl hsLast
    ((B.integrable_comp (IntegrableOn.mono_set
      (memLp_one_iff_integrable.mp (hu.mono_exponent one_le_two))
      (Set.Ioc_subset_Ioc_left p.sLast_nonneg))).add hmem)

private lemma pullback_isImpulsiveMildSolution
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) {r : ℝ}
    (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X) (G₁ : Fin N → ℝ → X → U → X)
    {h : ℝ → X} {u_mod : ℝ → U} {ω : ℝ → X} {l : ℝ}
    (hω : IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h 0 ω)
    (hl_pos : 0 < l) (hl_lt : l < min (T - p.sLast) r)
    (hu_mod_mem : MemLp u_mod 2 (volume.restrict (Set.Ioc 0 T)))
    (hu_mod_zero : ∀ s ≤ T - l, u_mod s = 0)
    (hforcing : IntegrableOn (memoryDelayForcing M g₁ f₁ r ω u_mod) (Set.Ioc p.sLast T) volume) :
    ∃ ω_tilde : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u_mod ω_tilde ∧
      Set.EqOn ω ω_tilde (Set.Icc (-r) (T - l)) := by
  let F : ℝ → X := fun s ↦ B (u_mod s) + memoryDelayForcing M g₁ f₁ r ω u_mod s
  let duhamel : ℝ → X := fun t ↦ S.realOperator (t - (T - l)) (ω (T - l)) +
    ∫ s in Set.Ioc (T - l) t, S.realOperator (t - s) (F s)
  let ω_tilde : ℝ → X := fun t ↦ if t ≤ T - l then ω t else duhamel t
  have hsLast_lt : p.sLast < T - l := by linarith [lt_of_lt_of_le hl_lt (min_le_left _ _)]
  have hl_lt_r : l < r := lt_of_lt_of_le hl_lt (min_le_right _ _)
  have hTl_nonneg : 0 ≤ T - l := p.sLast_nonneg.trans hsLast_lt.le
  have hTl_lt : T - l < T := sub_lt_self T hl_pos
  have hs_le : ∀ i : Fin N, p.s i.succ ≤ p.sLast := fun i ↦ p.monotone_s (Fin.le_last i.succ)
  have ht_le : ∀ i : Fin N, p.t i.succ.castSucc ≤ p.sLast :=
    fun i ↦ (p.t_succ_le_s_succ i).trans (hs_le i)
  have hF_int_sLast : IntegrableOn F (Set.Ioc p.sLast T) volume :=
    (B.integrable_comp (IntegrableOn.mono_set (memLp_one_iff_integrable.mp
      (hu_mod_mem.mono_exponent one_le_two)) (Set.Ioc_subset_Ioc_left p.sLast_nonneg))).add hforcing
  have hduh_cont : ContinuousOn duhamel (Set.Icc (T - l) T) := continuousOn_duhamel_integral S
    hTl_lt.le (ω (T - l)) (hF_int_sLast.mono_set (Set.Ioc_subset_Ioc_left hsLast_lt.le))
  have hωt_le : ∀ {t : ℝ}, t ≤ T - l → ω_tilde t = ω t :=
    fun ht ↦ ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt
  have hωt_ge : ∀ {t : ℝ}, T - l ≤ t → ω_tilde t = duhamel t := fun {t} ht ↦ by
    rcases ht.eq_or_lt with rfl | hgt
    · rw [hωt_le le_rfl]; simp [duhamel]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)
  have hmem_eq : ∀ {s : ℝ}, s ≤ T → memoryDelayForcing M g₁ f₁ r ω_tilde u_mod s =
      memoryDelayForcing M g₁ f₁ r ω u_mod s := fun {s} hs ↦ by
    simp only [memoryDelayForcing_apply]
    rw [setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ ?_, hωt_le (by linarith [hs, hl_lt_r])]
    rw [hωt_le (by linarith [hm.2, hs, hl_lt_r])]
  have hseg : ∀ {a t : ℝ} (z : X), a ≤ T - l → t ≤ T →
      (t ≤ T - l → ω t = S.realOperator (t - a) z + ∫ s in Set.Ioc a t,
        S.realOperator (t - s) (B ((0 : ℝ → U) s) + memoryDelayForcing M g₁ f₁ r ω 0 s)) →
      (T - l < t → IntegrableOn F (Set.Ioc a t) volume ∧
        ω (T - l) = S.realOperator (T - l - a) z + ∫ s in Set.Ioc a (T - l),
          S.realOperator (T - l - s) (B ((0 : ℝ → U) s) + memoryDelayForcing M g₁ f₁ r ω 0 s)) →
      ω_tilde t = S.realOperator (t - a) z + ∫ s in Set.Ioc a t,
        S.realOperator (t - s) (B (u_mod s) + memoryDelayForcing M g₁ f₁ r ω_tilde u_mod s) := by
    intro a t z ha htT hle_eq hgt_eq
    rcases le_or_gt t (T - l) with hle | hgt
    · rw [hωt_le hle, hle_eq hle]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ (by
        simp only [hmem_eq (hs.2.trans htT), memoryDelayForcing_apply, Pi.zero_apply,
          hu_mod_zero _ (hs.2.trans hle)])
    · obtain ⟨hF_at, hω_Tl⟩ := hgt_eq hgt
      have hstep := duhamel_pullback_step S (sub_nonneg.mpr hgt.le) (by linarith) z hF_at
      rw [show t - (t - (T - l)) = T - l by ring, show S.realOperator (T - l - a) z +
          ∫ s in Set.Ioc a (T - l), S.realOperator (T - l - s) (F s) = ω (T - l) by
        rw [hω_Tl]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          congrArg _ (by simp [F, hu_mod_zero s hs.2])] at hstep
      rw [hωt_ge hgt.le, show duhamel t = _ from hstep.symm]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        congrArg _ (by dsimp only [F]; rw [hmem_eq (hs.2.trans htT)])
  have hlim_ev : ∀ i : Fin N, ∀ᶠ y in 𝓝 (p.t i.succ.castSucc), ω y = ω_tilde y := fun i ↦
    Filter.mem_of_superset (isOpen_Iio.mem_nhds ((ht_le i).trans_lt hsLast_lt))
      fun _ hy ↦ (hωt_le hy.le).symm
  have htraj : IsImpulsiveTrajectory p r ω_tilde := by
    let pts : Finset ℝ := Finset.image (fun i : Fin N ↦ p.t i.succ.castSucc) Finset.univ
    refine ⟨hω.1.1.congr fun t ht ↦ (hωt_le (ht.2.trans hTl_nonneg)).symm, fun x hx ↦ ?_,
      fun i ↦ (hωt_le ((ht_le i).trans hsLast_lt.le)).symm ▸
        (hω.1.2.2.1 i).congr' (nhdsWithin_le_nhds (hlim_ev i)),
      fun i ↦ let ⟨y, hy⟩ := hω.1.2.2.2 i; ⟨y, hy.congr' (nhdsWithin_le_nhds (hlim_ev i))⟩⟩
    rcases lt_trichotomy x (T - l) with hlt | rfl | hgt
    · exact (((hω.1.2.1 x hx).mono (Set.inter_subset_left (t := Set.Iio (T - l)))).congr
        (fun y hy ↦ hωt_le hy.2.le) (hωt_le hlt.le)).mono_left (nhdsWithin_le_of_mem
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt))))
    · let a₀ : ℝ := (p.sLast + (T - l)) / 2
      have ha₀ : p.sLast < a₀ ∧ a₀ < T - l := ⟨by dsimp [a₀]; linarith, by dsimp [a₀]; linarith⟩
      have h12 : ContinuousOn ω_tilde (Set.Icc a₀ T) := by
        simpa only [Set.Icc_union_Icc_eq_Icc ha₀.2.le hTl_lt.le] using
          ((hω.1.2.1.mono (fun y hy ↦ ⟨⟨p.sLast_nonneg.trans (ha₀.1.le.trans hy.1),
              hy.2.trans hTl_lt.le⟩, fun hmem ↦ by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
            linarith [ht_le i, hi ▸ hy.1]⟩ :
            Set.Icc a₀ (T - l) ⊆ Set.Icc 0 T \ (pts : Set ℝ))).congr
            fun y hy ↦ hωt_le hy.2).union_of_isClosed (hduh_cont.congr fun y hy ↦ hωt_ge hy.1)
            isClosed_Icc isClosed_Icc
      exact (h12 (T - l) ⟨ha₀.2.le, hTl_lt.le⟩).mono_left (nhdsWithin_le_of_mem
        (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          (isOpen_Ioo.mem_nhds ⟨ha₀.2, hTl_lt⟩) Set.Ioo_subset_Icc_self)))
    · exact (((hduh_cont x ⟨hgt.le, hx.1.2⟩).mono (fun y hy ↦ ⟨hy.2.le, hy.1.1.2⟩ :
          (Set.Icc 0 T \ (pts : Set ℝ)) ∩ Set.Ioi (T - l) ⊆ Set.Icc (T - l) T)).congr
        (fun y hy ↦ hωt_ge hy.2.le) (hωt_ge hgt.le)).mono_left (nhdsWithin_le_of_mem
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt))))
  refine ⟨ω_tilde, ⟨htraj, fun t ht ↦ (hωt_le (ht.2.trans hTl_nonneg)).trans (hω.2.1 t ht),
    fun t ht ↦ ?_, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩, fun t ht ↦ (hωt_le ht.2).symm⟩
  · cases N with
    | zero =>
      have hs0 : p.sLast = 0 := by rw [p.sLast_def, Fin.last_zero, p.s_zero]
      have ht1 : p.t (Fin.succ 0) = T := by simpa using p.t_last
      simpa using hseg (h 0) hTl_nonneg (ht.2.trans_eq ht1) (fun _ ↦ by simpa using hω.2.2.1 t ht)
        fun _ ↦ ⟨(hs0 ▸ hF_int_sLast).mono_set (Set.Ioc_subset_Ioc_right (ht.2.trans_eq ht1)),
          by simpa using hω.2.2.1 (T - l) ⟨hTl_nonneg, ht1.symm ▸ hTl_lt.le⟩⟩
    | succ k =>
      have hlt : t < T - l := ht.2.trans_lt ((ht_le 0).trans_lt hsLast_lt)
      simpa using hseg (h 0) hTl_nonneg (ht.2.trans (p.t_le_T _))
        (fun _ ↦ by simpa using hω.2.2.1 t ht) fun hgt ↦ absurd hlt (not_lt.mpr hgt.le)
  · have htle : t ≤ T - l := ht.2.trans ((hs_le i).trans hsLast_lt.le)
    rw [hωt_le htle, hu_mod_zero t htle]; exact hω.2.2.2.1 i t ht
  · cases N with
    | zero => exact Fin.elim0 i
    | succ k =>
      have hs_lt : p.s i.succ < T - l := (hs_le i).trans_lt hsLast_lt
      have htT : t ≤ T := ht.2.trans (p.t_le_T _)
      rw [hωt_le hs_lt.le, hu_mod_zero _ hs_lt.le]
      refine hseg _ hs_lt.le htT (fun _ ↦ hω.2.2.2.2 i t ht) fun hgt ↦ ?_
      rcases eq_or_ne i (Fin.last k) with rfl | hi_ne
      · have hsi : p.s (Fin.last k).succ = p.sLast := by simp [p.sLast_def, Fin.succ_last]
        have hti : p.t (Fin.last k).succ.succ = T := by
          rw [show (Fin.last k).succ.succ = Fin.last (k + 2) by simp [Fin.succ_last], p.t_last]
        exact ⟨hsi ▸ hF_int_sLast.mono_set (Set.Ioc_subset_Ioc_right htT),
          hω.2.2.2.2 (Fin.last k) (T - l) (by rw [hsi, hti]; exact ⟨hsLast_lt, hTl_lt.le⟩)⟩
      · let j : Fin (k + 1) := ⟨i.val + 1, Nat.succ_lt_succ (Fin.val_lt_last hi_ne)⟩
        have htj : p.t i.succ.succ = p.t j.succ.castSucc := congrArg p.t (Fin.ext (by simp [j]))
        exact absurd (ht.2.trans_lt (htj ▸ (ht_le j).trans_lt hsLast_lt)) (not_lt.mpr hgt.le)

end PullbackIdentity

/-! ### 4. Approximate controllability and pullback theorem -/

section ApproxControllable

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
  {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) (r : ℝ)
  (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X) (G₁ : Fin N → ℝ → X → U → X)

/-- Approximate controllability of the impulsive semilinear system with memory and delay on
`[0, T]`. -/
def IsApproxControllableImpulsive : Prop :=
  ∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ ω₁ : X, ∀ ε : ℝ, 0 < ε →
    ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) ∧
      ∃ ω : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω ∧ ‖ω T - ω₁‖ < ε

/-- Definitional equation for `IsApproxControllableImpulsive`. -/
theorem isApproxControllableImpulsive_def : IsApproxControllableImpulsive S B p r M g₁ f₁ G₁ =
    (∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ ω₁ : X, ∀ ε : ℝ, 0 < ε →
      ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) ∧
        ∃ ω : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω ∧ ‖ω T - ω₁‖ < ε) := rfl

/-- Logical unfolding of `IsApproxControllableImpulsive`. -/
@[simp, grind =]
theorem isApproxControllableImpulsive_iff : IsApproxControllableImpulsive S B p r M g₁ f₁ G₁ ↔
    ∀ h : ℝ → X, IsPiecewiseHistory h r → ∀ ω₁ : X, ∀ ε : ℝ, 0 < ε →
      ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) ∧
        ∃ ω : ℝ → X, IsImpulsiveMildSolution S B p r M g₁ f₁ G₁ h u ω ∧ ‖ω T - ω₁‖ < ε := Iff.rfl

end ApproxControllable

section BoundedMemoryAndMainTheorem

/-- Integrability on `(0, T]` of both the memory integral and its norm-kernel integral when `M` is
measurable and a.e. bounded on `(0, T] × (0, T]`, `g₁` is continuous, and `ω` is piecewise
continuous on `[-r, T]` (`0 ≤ r`). -/
theorem integrableOn_memory_of_bounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T r : ℝ} (hr : 0 ≤ r) {M : ℝ → ℝ → ℝ}
    (hM_meas : AEStronglyMeasurable (Function.uncurry M)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hM_bound : ∃ C : ℝ, ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 T)).prod
      (volume.restrict (Set.Ioc 0 T))), |M q.1 q.2| ≤ C)
    {g₁ : X → X} (hg₁ : Continuous g₁) {ω : ℝ → X} (hω : IsPiecewiseContinuousOn ω (-r) T) :
    IntegrableOn (fun s ↦ ∫ m in Set.Ioc 0 s, M s m • g₁ (ω (m - r))) (Set.Ioc 0 T) volume ∧
      IntegrableOn (fun s ↦ ∫ m in Set.Ioc 0 s, ‖M s m • g₁ (ω (m - r))‖)
        (Set.Ioc 0 T) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  obtain ⟨C₀, hC₀⟩ := hM_bound; let C : ℝ := max C₀ 0
  have hC : ∀ᵐ q ∂(μ.prod μ), |M q.1 q.2| ≤ C := hC₀.mono fun q hq ↦ hq.trans (le_max_left C₀ 0)
  obtain ⟨B₀, hB₀⟩ := hω.isCompact_closure_image.exists_bound_of_continuousOn hg₁.continuousOn
  let B : ℝ := max B₀ 0
  have hB_bound : ∀ m ∈ Set.Ioc 0 T, ‖g₁ (ω (m - r))‖ ≤ B := fun m hm ↦ (hB₀ (ω (m - r))
    (subset_closure (Set.mem_image_of_mem ω
      ⟨by linarith [hm.1], (sub_le_self m hr).trans hm.2⟩))).trans (le_max_left B₀ 0)
  let S_tri : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
  let K : ℝ × ℝ → X := S_tri.indicator (fun q ↦ M q.1 q.2 • g₁ (ω (q.2 - r)))
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (hM_meas.smul ((hg₁.comp_aestronglyMeasurable (hω.shift_aestronglyMeasurable
      hr)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hK_int : Integrable K (μ.prod μ) := Integrable.of_bound hK_meas (C * B) (by
    filter_upwards [hC, Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with q hqM hq2
    by_cases hq_tri : q ∈ S_tri
    · dsimp only [K]; rw [Set.indicator_of_mem hq_tri, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hqM (hB_bound q.2 hq2) (norm_nonneg _) (le_max_right C₀ 0)
    · dsimp only [K]; rw [Set.indicator_of_notMem hq_tri, norm_zero]
      exact mul_nonneg (le_max_right C₀ 0) (le_max_right B₀ 0))
  have hinter : ∀ s ∈ Set.Ioc 0 T, Set.Ioc 0 T ∩ Set.Iic s = Set.Ioc 0 s := fun s hs ↦ Set.ext
    fun m ↦ ⟨fun ⟨hm1, hm2⟩ ↦ ⟨hm1.1, hm2⟩, fun ⟨hm1, hm2⟩ ↦ ⟨⟨hm1, hm2.trans hs.2⟩, hm2⟩⟩
  have heq1 : Set.EqOn (fun s ↦ ∫ m, K (s, m) ∂μ)
      (fun s ↦ ∫ m in Set.Ioc 0 s, M s m • g₁ (ω (m - r))) (Set.Ioc 0 T) := fun s hs ↦ by
    change (∫ m in Set.Ioc 0 T, K (s, m)) = _
    rw [show (fun m ↦ K (s, m)) = (Set.Iic s).indicator (fun m ↦ M s m • g₁ (ω (m - r))) by
      ext m; simp [K, S_tri, Set.indicator_apply], setIntegral_indicator measurableSet_Iic,
      hinter s hs]
  have heq2 : Set.EqOn (fun s ↦ ∫ m, ‖K (s, m)‖ ∂μ)
      (fun s ↦ ∫ m in Set.Ioc 0 s, ‖M s m • g₁ (ω (m - r))‖) (Set.Ioc 0 T) := fun s hs ↦ by
    change (∫ m in Set.Ioc 0 T, ‖K (s, m)‖) = _
    rw [show (fun m ↦ ‖K (s, m)‖) = (Set.Iic s).indicator (fun m ↦ ‖M s m • g₁ (ω (m - r))‖) by
      ext m; by_cases hm : m ≤ s <;> simp [K, S_tri, hm], setIntegral_indicator measurableSet_Iic,
      hinter s hs]
  exact ⟨hK_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc heq1),
    hK_int.norm.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc heq2)⟩

private lemma integrableOn_rho_comp_shift {X : Type*} [NormedAddCommGroup X]
    {N : ℕ} {T : ℝ} {p : ImpulsivePartition N T} {r : ℝ} (hr : 0 ≤ r)
    {ω : ℝ → X} (hω : IsImpulsiveTrajectory p r ω) {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ici 0)) :
    IntegrableOn (fun s : ℝ ↦ ρ ‖ω (s - r)‖) (Set.Ioc 0 T) volume := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ρ ‖ω (s - r)‖) (volume.restrict (Set.Ioc 0 T)) :=
    ((hρ.comp_continuous (continuous_id.max continuous_const)
      fun x ↦ le_max_right x 0).comp_aestronglyMeasurable
      (hω.shift_aestronglyMeasurable hr).norm).congr (Eventually.of_forall fun s ↦ by simp)
  obtain ⟨R₀, hR₀⟩ := hω.bddAbove_norm hr
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) (max R₀ 0) ⊆ Set.Ici 0))
  refine Integrable.of_bound hmeas (max B₀ 0) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hB₀ ‖ω (s - r)‖ ⟨norm_nonneg _, (hR₀ (Set.mem_image_of_mem _
      ⟨by linarith [hs.1], (sub_le_self s hr).trans hs.2⟩)).trans (le_max_left R₀ 0)⟩).trans
      (le_max_left B₀ 0))

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Main pullback theorem**: if the impulsive semilinear system with finite point delay `r > 0`
has unique mild solutions, integrable memory/forcing on `(s_N, T]`, a continuous growth
envelope `ρ` on `[0, ∞)` for `f₁`, and the unperturbed linear system is approximately
controllable on every sufficiently short terminal interval `[T - l, T]`, then the impulsive
semilinear system is approximately controllable on `[0, T]`. -/
theorem isApproxControllableImpulsive_of_pointDelay
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) {r : ℝ} (hr : 0 < r)
    (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X) (G₁ : Fin N → ℝ → X → U → X)
    (huniq : HasUniqueImpulsiveMildSolution S B p r M g₁ f₁ G₁)
    (hforcing_int : ∀ ω : ℝ → X, IsImpulsiveTrajectory p r ω →
      ∀ u : ℝ → U, MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
        IntegrableOn (memoryDelayForcing M g₁ f₁ r ω u) (Set.Ioc p.sLast T) volume)
    (hmem_int : ∀ ω : ℝ → X, IsImpulsiveTrajectory p r ω →
      IntegrableOn (fun s ↦ ∫ m in Set.Ioc 0 s, ‖M s m • g₁ (ω (m - r))‖)
        (Set.Ioc p.sLast T) volume)
    (hgrowth : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Set.Ici 0) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z : X, ∀ v : U, ‖f₁ t z v‖ ≤ ρ ‖z‖)
    (hlin : ∀ l : ℝ, 0 < l → l < min (T - p.sLast) r → IsApproxControllableLinearOn S B (T - l) T) :
    IsApproxControllableImpulsive S B p r M g₁ f₁ G₁ := by
  intro h hh ω₁ ε hε
  obtain ⟨ρ, hρ_cont, hρ_bound⟩ := hgrowth
  have hu0 : MemLp (0 : ℝ → U) 2 (volume.restrict (Set.Ioc 0 T)) := MemLp.zero
  obtain ⟨ω, hω⟩ := (huniq h hh 0 hu0).1
  obtain ⟨ω₀, M₀, hb⟩ := S.existsGrowthBound
  let K : ℝ := M₀ * Real.exp (max ω₀ 0 * T)
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let φ₀ : ℝ → ℝ :=
    fun s ↦ K * ((∫ m in Set.Ioc 0 s, ‖M s m • g₁ (ω (m - r))‖) + ρ ‖ω (s - r)‖)
  have hφ₀_int : IntegrableOn φ₀ (Set.Ioc p.sLast T) volume :=
    ((hmem_int ω hω.1).add ((integrableOn_rho_comp_shift hr.le hω.1 hρ_cont).mono_set
      (Set.Ioc_subset_Ioc_left p.sLast_nonneg))).const_mul K
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in t..T, φ₀ s) (Set.Icc p.sLast T) :=
    (show ContinuousOn (fun t : ℝ ↦ ∫ s in T..t, φ₀ s) (Set.Icc p.sLast T) from by
      rw [← uIcc_of_le p.sLast_lt_T.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le p.sLast_lt_T.le).mpr hφ₀_int)
        right_mem_uIcc).neg.congr fun t _ ↦ intervalIntegral.integral_symm T t
  have hprim_tendsto : Tendsto (fun l : ℝ ↦ ∫ s in (T - l)..T, φ₀ s) (𝓝[>] 0) (𝓝 0) := by
    have hcont_at : Tendsto (fun t : ℝ ↦ ∫ s in t..T, φ₀ s) (𝓝[Set.Icc p.sLast T] T) (𝓝 0) := by
      simpa only [intervalIntegral.integral_same] using (hprim T ⟨p.sLast_lt_T.le, le_rfl⟩).tendsto
    have hlim0 : Tendsto (fun l : ℝ ↦ T - l) (𝓝[>] 0) (𝓝 T) := by
      simpa using (tendsto_const_nhds (x := T)).sub
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    refine hcont_at.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim0, ?_⟩)
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0)
      (isOpen_Iio.mem_nhds (sub_pos.mpr p.sLast_lt_T))] with l hl
    exact ⟨by linarith [Set.mem_Iio.mp hl.2], by linarith [Set.mem_Ioi.mp hl.1]⟩
  have hl_ev1 : ∀ᶠ l : ℝ in 𝓝[>] 0, l < min (T - p.sLast) r :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (lt_min (sub_pos.mpr p.sLast_lt_T) hr))
  have hl_ev2 : ∀ᶠ l : ℝ in 𝓝[>] 0, ∫ s in (T - l)..T, φ₀ s < ε / 2 :=
    hprim_tendsto.eventually (isOpen_Iio.mem_nhds (half_pos hε))
  obtain ⟨l, ⟨hl_lt, hl_int⟩, hl_pos⟩ := ((hl_ev1.and hl_ev2).and self_mem_nhdsWithin).exists
  have hl_pos' : (0 : ℝ) < l := hl_pos
  have hsLast_lt : p.sLast < T - l := by linarith [lt_of_lt_of_le hl_lt (min_le_left _ _)]
  have hl_lt_r : l < r := lt_of_lt_of_le hl_lt (min_le_right _ _)
  have hTl_nonneg : 0 ≤ T - l := p.sLast_nonneg.trans hsLast_lt.le
  have hTl_lt : T - l < T := sub_lt_self T hl_pos'
  have hdense : DenseRange (abstractControlMap S B (T - l) T) :=
    (isApproxControllableLinearOn_iff_denseRange S B hTl_nonneg).mp (hlin l hl_pos' hl_lt)
  obtain ⟨α, hdist_lin, hα⟩ := ((Metric.tendsto_nhds.mp
    (tendsto_linearMildSolution_linearSteeringControl S B (T - l) T hdense (ω (T - l)) ω₁)
      (ε / 2) (half_pos hε)).and self_mem_nhdsWithin).exists
  have hα_pos : (0 : ℝ) < α := hα
  rw [dite_eq_left hα_pos, dist_eq_norm] at hdist_lin
  let v : ControlL2 U (T - l) T := linearSteeringControl S B (T - l) T hα_pos (ω (T - l)) ω₁
  let u_mod : ℝ → U := (Set.Ioi (T - l)).indicator (extendControlL2 hTl_nonneg v)
  have hu_mod_mem : MemLp u_mod 2 (volume.restrict (Set.Ioc 0 T)) :=
    (Lp.memLp (extendControlL2 hTl_nonneg v)).indicator measurableSet_Ioi.nullMeasurableSet
  obtain ⟨ω_tilde, hω_tilde, hω_tilde_eq⟩ := pullback_isImpulsiveMildSolution S B p M g₁ f₁ G₁
    hω hl_pos' hl_lt hu_mod_mem (fun s hs ↦ Set.indicator_of_notMem (not_lt_of_ge hs) _)
    (hforcing_int ω hω.1 u_mod hu_mod_mem)
  obtain ⟨ω_mod, hω_mod⟩ := (huniq h hh u_mod hu_mod_mem).1
  have hω_eq : Set.EqOn ω ω_mod (Set.Icc (-r) (T - l)) := fun t ht ↦
    (hω_tilde_eq ht).trans ((huniq h hh u_mod hu_mod_mem).2 ω_mod ω_tilde hω_mod hω_tilde
      ⟨ht.1, ht.2.trans hTl_lt.le⟩).symm
  have hω_Tl : ω_mod (T - l) = ω (T - l) :=
    (hω_eq ⟨(neg_nonpos.mpr hr.le).trans hTl_nonneg, le_rfl⟩).symm
  have hpull := hω_mod.eq_add_integral_of_sLast_lt hl_pos'.le hsLast_lt hu_mod_mem
    (hforcing_int ω_mod hω_mod.1 u_mod hu_mod_mem)
  have hBu_int : IntegrableOn (fun s ↦ S.realOperator (T - s) (B (u_mod s)))
      (Set.Ioc (T - l) T) volume := (integrableOn_realOperator_comp S B (T - l) T v).congr
    (by filter_upwards [extendControlL2_ae_Ioc hTl_nonneg v, ae_restrict_mem measurableSet_Ioc]
          with s hs hm; simp [u_mod, Set.indicator_of_mem (show s ∈ Set.Ioi (T - l) from hm.1), hs])
  have hF_int : IntegrableOn (fun s ↦ S.realOperator (T - s)
      (memoryDelayForcing M g₁ f₁ r ω_mod u_mod s)) (Set.Ioc (T - l) T) volume :=
    (integrableOn_realOperator_sub_apply S T
      (hforcing_int ω_mod hω_mod.1 u_mod hu_mod_mem)).mono_set
      (Set.Ioc_subset_Ioc_left hsLast_lt.le)
  have hlin_eq : linearMildSolution S B (T - l) (ω (T - l)) v T = S.realOperator l (ω_mod (T - l)) +
      ∫ s in Set.Ioc (T - l) T, S.realOperator (T - s) (B (u_mod s)) := by
    rw [linearMildSolution_apply, hω_Tl, show T - (T - l) = l by ring]; congr 1
    refine integral_congr_ae (by
      filter_upwards [extendControlL2_ae_Ioc hTl_nonneg v, ae_restrict_mem measurableSet_Ioc]
        with s hs hm
      simp only [u_mod, Set.indicator_of_mem (show s ∈ Set.Ioi (T - l) from hm.1), hs])
  have hdiff_eq : ω_mod T - linearMildSolution S B (T - l) (ω (T - l)) v T =
      ∫ s in Set.Ioc (T - l) T,
        S.realOperator (T - s) (memoryDelayForcing M g₁ f₁ r ω_mod u_mod s) := by
    rw [hpull, show (∫ s in Set.Ioc (T - l) T, S.realOperator (T - s) (B (u_mod s) +
          memoryDelayForcing M g₁ f₁ r ω_mod u_mod s)) = (∫ s in Set.Ioc (T - l) T,
        S.realOperator (T - s) (B (u_mod s))) + ∫ s in Set.Ioc (T - l) T,
        S.realOperator (T - s) (memoryDelayForcing M g₁ f₁ r ω_mod u_mod s) by
      simp_rw [map_add]; exact integral_add hBu_int hF_int, hlin_eq]; abel
  have hdiff_bound : ‖ω_mod T - linearMildSolution S B (T - l) (ω (T - l)) v T‖ ≤
      ∫ s in Set.Ioc (T - l) T, φ₀ s := by
    rw [hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hF_int.norm
      (hφ₀_int.mono_set (Set.Ioc_subset_Ioc_left hsLast_lt.le)) measurableSet_Ioc fun s hs ↦ ?_)
    have hs0T : s ∈ Set.Icc 0 T := ⟨hTl_nonneg.trans hs.1.le, hs.2⟩
    have hS : ‖S.realOperator (T - s)‖ ≤ K := hb.norm_le_mul_exp_max_zero_mul_of_le
      (sub_nonneg.mpr hs.2) (by simpa using sub_le_sub_left hs0T.1 T)
    have hmem_eq : (∫ m in Set.Ioc 0 s, M s m • g₁ (ω_mod (m - r))) =
        ∫ m in Set.Ioc 0 s, M s m • g₁ (ω (m - r)) :=
      setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
        rw [hω_eq ⟨by linarith [hm.1], by linarith [hm.2, hs.2, hl_lt_r]⟩]
    have hforce_le : ‖memoryDelayForcing M g₁ f₁ r ω_mod u_mod s‖ ≤
        (∫ m in Set.Ioc 0 s, ‖M s m • g₁ (ω (m - r))‖) + ρ ‖ω (s - r)‖ := by
      rw [memoryDelayForcing_apply, hmem_eq,
        (hω_eq ⟨by linarith [hs0T.1], by linarith [hs.2, hl_lt_r]⟩).symm]
      exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
        (hρ_bound s hs0T (ω (s - r)) (u_mod s)))
    exact ((S.realOperator (T - s)).le_opNorm _).trans (mul_le_mul hS hforce_le (norm_nonneg _) hK)
  rw [intervalIntegral.integral_of_le hTl_lt.le] at hl_int
  refine ⟨u_mod, hu_mod_mem, ω_mod, hω_mod,
    (norm_sub_le_norm_sub_add_norm_sub _ (linearMildSolution S B (T - l) (ω (T - l)) v T) _
      |>.trans_lt (by linarith [hdiff_bound.trans_lt hl_int]))⟩

/-- Corollary of the pullback theorem under bounded measurable memory kernel `M ∈ L^∞`,
continuous `g₁`, and a.e. strongly measurable reaction `f₁`. -/
theorem isApproxControllableImpulsive_of_bounded_memory
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) {r : ℝ} (hr : 0 < r)
    (M : ℝ → ℝ → ℝ) (g₁ : X → X) (f₁ : ℝ → X → U → X) (G₁ : Fin N → ℝ → X → U → X)
    (huniq : HasUniqueImpulsiveMildSolution S B p r M g₁ f₁ G₁)
    (hM_meas : AEStronglyMeasurable (Function.uncurry M)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hM_bound : ∃ C : ℝ, ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 T)).prod
      (volume.restrict (Set.Ioc 0 T))), |M q.1 q.2| ≤ C)
    (hg₁ : Continuous g₁)
    (hf₁_meas : ∀ (ω : ℝ → X) (u : ℝ → U), IsImpulsiveTrajectory p r ω →
      MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
      AEStronglyMeasurable (fun s ↦ f₁ s (ω (s - r)) (u s)) (volume.restrict (Set.Ioc p.sLast T)))
    (hgrowth : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Set.Ici 0) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z : X, ∀ v : U, ‖f₁ t z v‖ ≤ ρ ‖z‖)
    (hlin : ∀ l : ℝ, 0 < l → l < min (T - p.sLast) r → IsApproxControllableLinearOn S B (T - l) T) :
    IsApproxControllableImpulsive S B p r M g₁ f₁ G₁ := by
  obtain ⟨ρ, hρ_cont, hρ_bound⟩ := hgrowth
  refine isApproxControllableImpulsive_of_pointDelay S B p hr M g₁ f₁ G₁ huniq
    (fun ω hω u hu ↦ ?_) (fun ω hω ↦ ?_) ⟨ρ, hρ_cont, hρ_bound⟩ hlin
  · have hmem := (integrableOn_memory_of_bounded hr.le hM_meas hM_bound hg₁
      (hω.isPiecewiseContinuousOn hr.le)).1.mono_set (Set.Ioc_subset_Ioc_left p.sLast_nonneg)
    have hf_dom := (integrableOn_rho_comp_shift hr.le hω hρ_cont).mono_set
      (Set.Ioc_subset_Ioc_left p.sLast_nonneg)
    refine hmem.add (hf_dom.mono' (hf₁_meas ω u hω hu) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hρ_bound s ⟨p.sLast_nonneg.trans hs.1.le, hs.2⟩ (ω (s - r)) (u s)))
  · exact (integrableOn_memory_of_bounded hr.le hM_meas hM_bound hg₁
      (hω.isPiecewiseContinuousOn hr.le)).2.mono_set (Set.Ioc_subset_Ioc_left p.sLast_nonneg)

/-- Power-plus-constant growth envelope `ξ ↦ e * ξ ^ β + η` is continuous and nonnegative on
`[0, ∞)` whenever `0 ≤ e`, `0 ≤ η`, and `1 ≤ β`. -/
theorem continuousOn_pow_add_const {e η β : ℝ} (he : 0 ≤ e) (hη : 0 ≤ η) (hβ : 1 ≤ β) :
    ContinuousOn (fun ξ : ℝ ↦ e * ξ ^ β + η) (Set.Ici 0) ∧
      ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ e * ξ ^ β + η :=
  ⟨((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).add
      continuous_const).continuousOn,
    fun ξ hξ ↦ add_nonneg (mul_nonneg he (Real.rpow_nonneg hξ β)) hη⟩

end BoundedMemoryAndMainTheorem

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Concrete `N = 1`, `T = 2` non-instantaneous impulsive partition with `t = [0, 1/2, 2]` and
`s = [0, 1]`. -/
def witnessPartition : ImpulsivePartition 1 2 where
  t := ![0, 1 / 2, 2]
  s := ![0, 1]
  t_zero := by simp
  s_zero := by simp
  t_last := by simp
  s_lt_t_succ := fun i ↦ by fin_cases i <;> norm_num
  t_succ_le_s_succ := fun i ↦ by fin_cases i; norm_num

private def witnessForcing (u φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  u s + (∫ m in Set.Ioc 0 s, Real.sin (φ (m - 1 / 2))) + Real.sin (φ (s - 1 / 2))
private def witnessHExt (h : ℝ → ℝ) (τ : ℝ) : ℝ := if τ ≤ 0 then h τ else h 0
private def witnessω₀ (h u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  h 0 + ∫ s in Set.Ioc 0 τ, witnessForcing u (witnessHExt h) s
private def witnessω₁ (h u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ 0 then h τ else if τ ≤ 1 / 2 then witnessω₀ h u τ else 1
private def witnessω₂Mid (h u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  1 + ∫ s in Set.Ioc 1 τ, witnessForcing u (witnessω₁ h u) s
private def witnessω₂ (h u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ 1 then witnessω₁ h u τ else witnessω₂Mid h u τ
private def witnessωTail (h u : ℝ → ℝ) (τ : ℝ) : ℝ :=
  1 + ∫ s in Set.Ioc 1 τ, witnessForcing u (witnessω₂ h u) s
private def witnessSol (h u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then witnessω₁ h u t else witnessωTail h u t

private lemma realOp_id (t x : ℝ) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).realOperator t x = x := by
  simp [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]

private lemma integrableOn_sin_comp_of_piecewise {b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPiecewiseContinuousOn φ (-(1 / 2 : ℝ)) b) :
    IntegrableOn (fun m : ℝ ↦ Real.sin (φ (m - 1 / 2))) (Set.Ioc 0 b) volume := by
  have hpre : (fun m : ℝ ↦ m - 1 / 2) ⁻¹' Set.Ioc (-(1 / 2 : ℝ)) (b - 1 / 2) = Set.Ioc 0 b := by
    ext m; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmp := hpre ▸ (measurePreserving_sub_right volume (1 / 2 : ℝ)).restrict_preimage
    (s := Set.Ioc (-(1 / 2 : ℝ)) (b - 1 / 2)) measurableSet_Ioc
  have hshift := (hφ.aestronglyMeasurable.mono_measure (Measure.restrict_mono
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith)))
    le_rfl)).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  exact Integrable.of_bound (Real.continuous_sin.comp_aestronglyMeasurable hshift) 1
    (Eventually.of_forall fun m ↦ by simpa using Real.abs_sin_le_one _)

private lemma continuousOn_integral_sin_comp {b : ℝ} (hb : 0 ≤ b) {φ : ℝ → ℝ}
    (hφ : IsPiecewiseContinuousOn φ (-(1 / 2 : ℝ)) b) :
    ContinuousOn (fun s : ℝ ↦ ∫ m in Set.Ioc 0 s, Real.sin (φ (m - 1 / 2))) (Set.Icc 0 b) := by
  simpa [realOp_id] using continuousOn_duhamel_integral
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ) hb 0
    (integrableOn_sin_comp_of_piecewise hφ)

private lemma continuousOn_witnessDuhamel (a b z : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 2)
    {u φ : ℝ → ℝ} (hu1 : IntegrableOn u (Set.Ioc 0 2) volume)
    (hφ : IsPiecewiseContinuousOn φ (-(1 / 2 : ℝ)) 2) :
    ContinuousOn (fun τ ↦ z + ∫ s in Set.Ioc a τ, witnessForcing u φ s) (Set.Icc a b) := by
  have hF : IntegrableOn (witnessForcing u φ) (Set.Ioc a b) volume :=
    ((hu1.mono_set (Set.Ioc_subset_Ioc ha hb)).add
      (((continuousOn_integral_sin_comp (by norm_num) hφ).integrableOn_Icc).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))).add
      ((integrableOn_sin_comp_of_piecewise hφ).mono_set (Set.Ioc_subset_Ioc ha hb))
  simpa [realOp_id] using continuousOn_duhamel_integral
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ) hab z hF

private lemma witnessSol_isMild (h : ℝ → ℝ) (hh : IsPiecewiseHistory h (1 / 2))
    (u : ℝ → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 2))) :
    IsImpulsiveMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
      (ContinuousLinearMap.id ℝ ℝ) witnessPartition (1 / 2) (fun _ _ ↦ 1) Real.sin
      (fun _ z _ ↦ Real.sin z) (fun _ _ _ _ ↦ 1) h u (witnessSol h u) := by
  have hu1 := memLp_one_iff_integrable.mp (hu.mono_exponent one_le_two)
  have hh_ext_pw : IsPiecewiseContinuousOn (witnessHExt h) (-(1 / 2 : ℝ)) 2 :=
    (hh.congr (fun τ hτ ↦ by simp [witnessHExt, hτ.2])).piecewise_join (by norm_num) (by norm_num)
      (isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc (continuousOn_const (c := h 0))
        (fun τ hτ ↦ by simp [witnessHExt, not_le.mpr hτ.1]))
  have hω₀_cont : ContinuousOn (witnessω₀ h u) (Set.Icc 0 (1 / 2)) :=
    continuousOn_witnessDuhamel 0 (1 / 2) (h 0) (by norm_num) le_rfl (by norm_num) hu1 hh_ext_pw
  have hω₁_pw : IsPiecewiseContinuousOn (witnessω₁ h u) (-(1 / 2 : ℝ)) 2 :=
    (hh.congr fun τ hτ ↦ by simp [witnessω₁, hτ.2]).piecewise_join (by norm_num) (by norm_num)
      (((ContinuousOn.isPiecewiseContinuousOn hω₀_cont).congr fun τ hτ ↦ by
        rcases hτ.1.eq_or_lt with rfl | _
        · simp [witnessω₁, witnessω₀]
        · dsimp only [witnessω₁]; split_ifs <;> linarith [hτ.2]).piecewise_join
        (by norm_num) (by norm_num)
        (isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc (continuousOn_const (c := 1))
          fun τ hτ ↦ by dsimp only [witnessω₁]; split_ifs <;> linarith [hτ.1]))
  have hω₂_cont : ContinuousOn (witnessω₂Mid h u) (Set.Icc 1 2) :=
    continuousOn_witnessDuhamel 1 2 1 (by norm_num) (by norm_num) le_rfl hu1 hω₁_pw
  have hω₂_pw : IsPiecewiseContinuousOn (witnessω₂ h u) (-(1 / 2 : ℝ)) 2 :=
    ((hω₁_pw.mono le_rfl (by norm_num)).congr fun τ hτ ↦ by simp [witnessω₂, hτ.2]).piecewise_join
      (by norm_num) (by norm_num) (isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc hω₂_cont
        fun τ hτ ↦ by simp [witnessω₂, not_le.mpr hτ.1])
  have hω_tail_cont : ContinuousOn (witnessωTail h u) (Set.Icc 1 2) :=
    continuousOn_witnessDuhamel 1 2 1 (by norm_num) (by norm_num) le_rfl hu1 hω₂_pw
  have hω_le1 : ∀ τ ≤ (1 : ℝ), witnessSol h u τ = witnessω₁ h u τ := fun τ hτ ↦ by
    simp [witnessSol, hτ]
  have hω_gt1 : ∀ τ > (1 : ℝ), witnessSol h u τ = witnessωTail h u τ := fun τ hτ ↦ by
    simp [witnessSol, not_le.mpr hτ]
  have hω_eq_ω₀ : Set.EqOn (witnessSol h u) (witnessω₀ h u) (Set.Icc 0 (1 / 2)) := fun τ hτ ↦ by
    rw [hω_le1 τ (hτ.2.trans (by norm_num))]
    rcases hτ.1.eq_or_lt with rfl | _
    · simp [witnessω₁, witnessω₀]
    · dsimp only [witnessω₁]; split_ifs <;> linarith [hτ.2]
  have hω_eq_ω₂ : Set.EqOn (witnessSol h u) (witnessω₂ h u) (Set.Icc (-(1 / 2)) (3 / 2)) :=
    fun τ hτ ↦ by
      rcases le_or_gt τ 1 with h1 | h1
      · simp [hω_le1 τ h1, witnessω₂, h1]
      · have hF_eq : ∀ s ∈ Set.Ioc 1 τ,
            witnessForcing u (witnessω₂ h u) s = witnessForcing u (witnessω₁ h u) s := fun s hs ↦ by
          rw [witnessForcing, witnessForcing, show (∫ m in Set.Ioc 0 s,
              Real.sin (witnessω₂ h u (m - 1 / 2))) =
              ∫ m in Set.Ioc 0 s, Real.sin (witnessω₁ h u (m - 1 / 2)) from
            setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
              dsimp only [witnessω₂]; split_ifs <;> linarith [hm.2, hs.2, hτ.2]]
          dsimp only [witnessω₂]; split_ifs <;> linarith [hs.2, hτ.2]
        rw [witnessω₂, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h1)),
          hω_gt1 τ h1, witnessωTail, witnessω₂Mid]
        exact congrArg (1 + ·) (setIntegral_congr_fun measurableSet_Ioc hF_eq)
  have htp : witnessPartition.t ((0 : Fin 1).succ.castSucc) = 1 / 2 := by simp [witnessPartition]
  have htraj : IsImpulsiveTrajectory witnessPartition (1 / 2) (witnessSol h u) := by
    have hpts : (Finset.image (fun i : Fin 1 ↦ witnessPartition.t i.succ.castSucc)
        Finset.univ : Set ℝ) = {1 / 2} := by ext x; simp [witnessPartition, Fin.eq_zero]
    refine ⟨hh.congr (fun τ hτ ↦ by simp [hω_le1 τ (hτ.2.trans zero_le_one), witnessω₁, hτ.2]),
      ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hpts]; intro x hx
      rcases (show x ≠ 1 / 2 from fun h ↦ hx.2 (by simp [h])).lt_or_gt with hlt | hgt
      · exact (((hω₀_cont x ⟨hx.1.1, hlt.le⟩).congr (fun y hy ↦ hω_eq_ω₀ hy)
          (hω_eq_ω₀ ⟨hx.1.1, hlt.le⟩)).mono (fun y hy ↦ ⟨hy.1.1.1, hy.2.le⟩ :
            (Set.Icc (0 : ℝ) 2 \ {1 / 2}) ∩ Set.Iio (1 / 2) ⊆ Set.Icc 0 (1 / 2))).mono_left
          (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt))))
      · let tailFn : ℝ → ℝ := fun τ ↦ if τ ≤ 1 then 1 else witnessωTail h u τ
        have h1 : ContinuousOn tailFn (Set.Icc (1 / 2) 1) :=
          (continuousOn_const (c := (1 : ℝ))).congr fun y hy ↦ by
            dsimp only [tailFn]; split_ifs <;> linarith [hy.2]
        have h2 : ContinuousOn tailFn (Set.Icc 1 2) := hω_tail_cont.congr fun y hy ↦ by
          rcases hy.1.eq_or_lt with rfl | _
          · simp [tailFn, witnessωTail]
          · dsimp only [tailFn]; split_ifs <;> linarith
        have htail_cont : ContinuousOn tailFn (Set.Icc (1 / 2) 2) := by
          simpa only [Set.Icc_union_Icc_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
            (by norm_num : (1 : ℝ) ≤ 2)] using h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        have hEq_tail : Set.EqOn (witnessSol h u) tailFn (Set.Ioc (1 / 2) 2) := fun y hy ↦ by
          rcases le_or_gt y 1 with hy1 | hy1
          · rw [hω_le1 y hy1]; dsimp only [witnessω₁, tailFn]; split_ifs <;> linarith [hy.1]
          · rw [hω_gt1 y hy1]; dsimp only [tailFn]; split_ifs <;> linarith
        exact (((htail_cont x ⟨hgt.le, hx.1.2⟩).mono (fun y hy ↦ ⟨hy.2.le, hy.1.1.2⟩ :
            (Set.Icc (0 : ℝ) 2 \ {1 / 2}) ∩ Set.Ioi (1 / 2) ⊆ Set.Icc (1 / 2) 2)).congr
          (fun y hy ↦ hEq_tail ⟨hy.2, hy.1.1.2⟩) (hEq_tail ⟨hgt, hx.1.2⟩)).mono_left
          (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt))))
    · rw [Fin.eq_zero i, htp]
      have hnb : Set.Iio (1 / 2 : ℝ) ∩ Set.Ioi 0 ∈ 𝓝[<] (1 / 2 : ℝ) :=
        inter_mem_nhdsWithin (Set.Iio (1 / 2)) (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hlim := (hω₀_cont (1 / 2) ⟨by norm_num, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset hnb fun s hs ↦ ⟨hs.2.le, hs.1.le⟩))
      rw [← hω_eq_ω₀ ⟨by norm_num, le_rfl⟩] at hlim
      exact hlim.congr' (by
        filter_upwards [hnb] with s hs; exact (hω_eq_ω₀ ⟨hs.2.le, hs.1.le⟩).symm)
    · rw [Fin.eq_zero i, htp]; refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem_nhdsWithin (Set.Ioi (1 / 2))
        (isOpen_Iio.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s hs
      rw [hω_le1 s hs.2.le]; dsimp only [witnessω₁]; split_ifs <;> linarith [Set.mem_Ioi.mp hs.1]
  refine ⟨htraj, fun t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · simp [hω_le1 t (ht.2.trans zero_le_one), witnessω₁, ht.2]
  · have ht12 : t ∈ Set.Icc 0 (1 / 2 : ℝ) := by simpa [witnessPartition] using ht
    rw [hω_eq_ω₀ ht12, witnessω₀, realOp_id]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [realOp_id, witnessForcing, ContinuousLinearMap.id_apply, memoryDelayForcing_apply]
    rw [show (∫ m in Set.Ioc 0 s, (1 : ℝ) • Real.sin (witnessSol h u (m - 1 / 2))) =
        ∫ m in Set.Ioc 0 s, Real.sin (witnessHExt h (m - 1 / 2)) from
      setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
        rw [one_smul, hω_le1 (m - 1 / 2) (by linarith [hm.2, hs.2, ht12.2])]
        dsimp only [witnessω₁, witnessHExt]; split_ifs <;> linarith [hm.2, hs.2, ht12.2],
      hω_le1 (s - 1 / 2) (by linarith [hs.2, ht12.2])]
    dsimp only [witnessω₁, witnessHExt]; split_ifs <;> linarith [hs.2, ht12.2]
  · obtain rfl := Fin.eq_zero i
    have ht_mem : t ∈ Set.Ioc (1 / 2 : ℝ) 1 := by simpa [witnessPartition] using ht
    rw [hω_le1 t ht_mem.2]; dsimp only [witnessω₁]; split_ifs <;> linarith [ht_mem.1]
  · have ht_mem : t ∈ Set.Ioc (1 : ℝ) 2 := by simpa [witnessPartition, Fin.eq_zero i] using ht
    rw [Fin.eq_zero i, show witnessPartition.s (Fin.succ 0) = 1 by simp [witnessPartition],
      hω_gt1 t ht_mem.1, witnessωTail, realOp_id]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [realOp_id, witnessForcing, ContinuousLinearMap.id_apply, memoryDelayForcing_apply]
    rw [show (∫ m in Set.Ioc 0 s, (1 : ℝ) • Real.sin (witnessSol h u (m - 1 / 2))) =
        ∫ m in Set.Ioc 0 s, Real.sin (witnessω₂ h u (m - 1 / 2)) from
      setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
        rw [one_smul, hω_eq_ω₂ ⟨by linarith [hm.1], by linarith [hm.2, hs.2, ht_mem.2]⟩],
      hω_eq_ω₂ ⟨by linarith [hs.1], by linarith [hs.2, ht_mem.2]⟩, add_assoc]

private lemma witness_prefix_step_integrand {u ω₁ ω₂ : ℝ → ℝ} (τ x : ℝ)
    (hprev : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (x - 1 / 2), y ≤ τ → ω₁ y = ω₂ y)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 x) (hsτ : s ≤ τ) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).realOperator (x - s)
        ((ContinuousLinearMap.id ℝ ℝ) (u s) +
          memoryDelayForcing (fun _ _ ↦ 1) Real.sin (fun _ z _ ↦ Real.sin z) (1 / 2) ω₁ u s) =
      (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).realOperator (x - s)
        ((ContinuousLinearMap.id ℝ ℝ) (u s) +
          memoryDelayForcing (fun _ _ ↦ 1) Real.sin (fun _ z _ ↦ Real.sin z) (1 / 2) ω₂ u s) := by
  congr 2; rw [memoryDelayForcing_apply, memoryDelayForcing_apply,
    show (∫ m in Set.Ioc 0 s, (1 : ℝ) • Real.sin (ω₁ (m - 1 / 2))) =
        ∫ m in Set.Ioc 0 s, (1 : ℝ) • Real.sin (ω₂ (m - 1 / 2)) from
      setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
        rw [hprev (m - 1 / 2) ⟨by linarith [hm.1], by linarith [hm.2, hs.2]⟩
          (by linarith [hm.2, hsτ])],
    hprev (s - 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hsτ])]

private lemma witness_prefix_unique :
    HasPrefixUniqueImpulsiveMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
      (ContinuousLinearMap.id ℝ ℝ) witnessPartition (1 / 2) (fun _ _ ↦ 1) Real.sin
      (fun _ z _ ↦ Real.sin z) (fun _ _ _ _ ↦ 1) := by
  intro τ hτ h hh u hu ω₁ ω₂ h1 h2 t ht
  have step0 : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) 0, x ≤ τ → ω₁ x = ω₂ x :=
    fun x hx hxt ↦ by rw [h1.1 x hx hxt, h2.1 x hx hxt]
  have step1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x ≤ τ → ω₁ x = ω₂ x := fun x hx hxt ↦ by
    have hx' : x ∈ Set.Icc 0 (witnessPartition.t (Fin.succ 0)) := by
      simpa [witnessPartition] using hx
    rw [h1.2.1 x hx' hxt, h2.2.1 x hx' hxt]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ witness_prefix_step_integrand τ x
      (fun y hy hyτ ↦ step0 y ⟨hy.1, by linarith [hy.2, hx.2]⟩ hyτ) hs (hs.2.trans hxt)
  have step012 : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) 1, x ≤ τ → ω₁ x = ω₂ x := fun x hx hxt ↦ by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact step0 x ⟨hx.1, hx0⟩ hxt
    · rcases le_or_gt x (1 / 2) with hx12 | hx12
      · exact step1 x ⟨hx0.le, hx12⟩ hxt
      · have hx' : x ∈ Set.Ioc (witnessPartition.t (Fin.castSucc (Fin.succ 0)))
            (witnessPartition.s (Fin.succ 0)) := by
          simpa [witnessPartition] using ⟨by linarith [hx12], hx.2⟩
        rw [h1.2.2.1 0 x hx' hxt, h2.2.2.1 0 x hx' hxt]
  have step_tail : ∀ x ∈ Set.Ioc (1 : ℝ) 2, x ≤ τ →
      (∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (x - 1 / 2), y ≤ τ → ω₁ y = ω₂ y) → ω₁ x = ω₂ x :=
    fun x hx hxt hprev ↦ by
      have hx' : x ∈ Set.Ioc (witnessPartition.s (Fin.succ 0))
          (witnessPartition.t (Fin.succ (Fin.succ 0))) := by simpa [witnessPartition] using hx
      rw [h1.2.2.2 0 x hx' hxt, h2.2.2.2 0 x hx' hxt,
        show witnessPartition.s (Fin.succ 0) = 1 by simp [witnessPartition]]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ witness_prefix_step_integrand τ x
        hprev ⟨by linarith [hs.1], hs.2⟩ (hs.2.trans hxt)
  have step0123 : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) (3 / 2), x ≤ τ → ω₁ x = ω₂ x := fun x hx hxt ↦
    (le_or_gt x 1).elim (fun h1' ↦ step012 x ⟨hx.1, h1'⟩ hxt) fun h1' ↦
      step_tail x ⟨h1', hx.2.trans (by norm_num)⟩ hxt
        fun y hy hyτ ↦ step012 y ⟨hy.1, by linarith [hy.2, hx.2]⟩ hyτ
  exact (le_or_gt t (3 / 2)).elim (fun ht32 ↦ step0123 t ⟨ht.1, ht32⟩ ht.2) fun ht32 ↦
    step_tail t ⟨by linarith [ht32], ht.2.trans hτ.2⟩ ht.2
      fun y hy hyτ ↦ step0123 y ⟨hy.1, by linarith [hy.2, ht.2.trans hτ.2]⟩ hyτ

/-- Non-vacuity witness on `ℝ`: all hypotheses of `isApproxControllableImpulsive_of_pointDelay`
and `isApproxControllableImpulsive_of_bounded_memory` hold jointly on the `N = 1`, `T = 2`,
`r = 1/2` impulsive system with nonzero memory `M = 1`, `g₁ = sin`, reaction `f₁ = sin`, and
impulse jump `G₁ = 1`, which is therefore approximately controllable on `[0, 2]`. -/
theorem exists_impulsiveSemilinear_approxControllable_witness :
    let S := TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ
    let B := ContinuousLinearMap.id ℝ ℝ
    let M : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g₁ : ℝ → ℝ := Real.sin
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun _ z _ ↦ Real.sin z
    let G₁ : Fin 1 → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
    HasUniqueImpulsiveMildSolution S B witnessPartition (1 / 2) M g₁ f₁ G₁ ∧
      IsApproxControllableImpulsive S B witnessPartition (1 / 2) M g₁ f₁ G₁ := by
  have huniq : HasUniqueImpulsiveMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
      (ContinuousLinearMap.id ℝ ℝ) witnessPartition (1 / 2) (fun _ _ ↦ 1) Real.sin
      (fun _ z _ ↦ Real.sin z) (fun _ _ _ _ ↦ 1) := fun h hh u hu ↦
    ⟨⟨witnessSol h u, witnessSol_isMild h hh u hu⟩, fun ω₁ ω₂ h1 h2 ↦
      witness_prefix_unique 2 ⟨by norm_num, le_rfl⟩ h hh u hu ω₁ ω₂
        ⟨fun t ht _ ↦ h1.2.1 t ht, fun t ht _ ↦ h1.2.2.1 t ht,
         fun i t ht _ ↦ h1.2.2.2.1 i t ht, fun i t ht _ ↦ h1.2.2.2.2 i t ht⟩
        ⟨fun t ht _ ↦ h2.2.1 t ht, fun t ht _ ↦ h2.2.2.1 t ht,
         fun i t ht _ ↦ h2.2.2.2.1 i t ht, fun i t ht _ ↦ h2.2.2.2.2 i t ht⟩⟩
  refine ⟨huniq, isApproxControllableImpulsive_of_bounded_memory _ _ witnessPartition (by norm_num)
    (fun _ _ ↦ 1) Real.sin (fun _ z _ ↦ Real.sin z) (fun _ _ _ _ ↦ 1) huniq
    aestronglyMeasurable_const ⟨1, Eventually.of_forall fun _ ↦ by norm_num⟩ Real.continuous_sin
    (fun ω _ hω _ ↦ (Real.continuous_sin.comp_aestronglyMeasurable
      (hω.shift_aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 1 / 2))).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_left witnessPartition.sLast_nonneg) le_rfl))
    ⟨fun _ ↦ 1, continuousOn_const, fun _ _ z _ ↦ by simpa using Real.abs_sin_le_one z⟩
    fun l _ hl_lt ↦ ?_⟩
  rw [show min (2 - witnessPartition.sLast) (1 / 2 : ℝ) = 1 / 2 by
    simp [ImpulsivePartition.sLast_def, witnessPartition]; norm_num] at hl_lt
  exact exists_approxControllable_real_id (by linarith) (by linarith)

/-- Sharpness witness: when `B = 0`, `M = 0`, `g₁ = 0`, `f₁ = 0`, and `G₁ = 0`, the impulsive
system is not approximately controllable on `[0, T]` for any partition `p` and delay `r`. -/
theorem not_isApproxControllableImpulsive_zero_control
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) (r : ℝ) :
    ¬ IsApproxControllableImpulsive (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ)
      (0 : ℝ →L[ℝ] ℝ) p r (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) := by
  intro hctrl
  obtain ⟨u, _, ω, hω, hdist⟩ := hctrl 0 (ContinuousOn.isPiecewiseContinuousOn
    (continuousOn_const (c := (0 : ℝ)))) 1 (1 / 2) (by norm_num)
  have hωT : ω T = 0 := by
    cases N with
    | zero =>
      simp [hω.2.2.1 T ⟨p.T_pos.le, (show p.t (Fin.succ 0) = T by simpa using p.t_last).symm.le⟩]
    | succ k =>
      let iLast : Fin (k + 1) := Fin.last k
      have hsi : p.s iLast.succ = p.sLast := by simp [iLast, p.sLast_def, Fin.succ_last]
      simp [hω.2.2.2.2 iLast T (by
        rw [hsi, show iLast.succ.succ = Fin.last (k + 2) by simp [iLast, Fin.succ_last], p.t_last]
        exact ⟨p.sLast_lt_T, le_rfl⟩)]
  rw [hωT, zero_sub, norm_neg, norm_one] at hdist; linarith

end Witnesses

end Papers.arxiv_2008_02094

end
