module

/- Source paper attribution (adapted work):
   Adapted from: Changjie Fang, Ruirui Zhang, and Shenglan Chen, "An inertial Tseng's
   extragradient method for solving multi-valued variational inequalities with one
   projection", arXiv:2011.12825 (v1), https://arxiv.org/abs/2011.12825.
   Copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_12825.Linesearch
public import Papers.arxiv_2011_12825.ProcedureA

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Inertial Tseng Extragradient Method and Strong Global Convergence

Inertial single-projection Tseng extragradient method, Lyapunov asymptotic regularity, and strong
global convergence for multi-valued variational inequalities $\mathrm{MVI}(A, C)$ on real inner
product, proper Hilbert, and finite-dimensional spaces, adapting Section 3 (lines 230–578) of Fang,
Zhang, and Chen (`arXiv:2011.12825v1`):

1. **Inertial parameter threshold**: `inertialThreshold μ = 1 - 4 / (√(8 * τ + 1) + 3)` with
   `τ = 2 / (μ + 1) - 1`, strict bounds `0 < inertialThreshold μ < 1 / 3`, and positivity of the
   quadratic Lyapunov gap `-(1 - τ) * α ^ 2 - (1 + 2 * τ) * α + τ` for
   `0 ≤ α < inertialThreshold μ`.
2. **Execution predicates and canonical sequences**: relational run predicates and coherent iterate
   generators for both concrete feasibility realizations: `IsInertialTsengProcedureARun` and
   `inertialTsengProcedureASeq` on `sublevelSet g` via `procedureA g`, and `IsInertialTsengProjRun`
   and `inertialTsengProjSeq` on any nonempty closed convex `C` via `Metric.nearestPointProj C`.
3. **Fejér-residual contraction and Lyapunov regularity**: one-step squared-norm contraction,
   summability of `‖x (n + 1) - x n‖ ^ 2`, vanishing `‖x (n + 1) - x n‖`, `‖w n - x n‖`, and
   `‖projResidual ... (γ ^ m n) (w n) (u n)‖`, and existence of `lim_{n → ∞} ‖x n - xStar‖`.
4. **Strong global convergence**: norm convergence of `x` (and `w`) to a solution in
   `mviSolutionSet ... A` under hemicontinuity, set-valued continuity, and pseudomonotonicity.

## Main declarations

- `inertialThreshold`, `inertialThreshold_def`, `inertialThreshold_apply`,
  `inertialThreshold_pos_and_lt_one_third`, `inertialLyapunovGap_pos`.
- `opSelector`, `opSelector_def`, `opSelector_mem`, `IsInertialTsengProcedureARun`,
  `isInertialTsengProcedureARun_def`, `isInertialTsengProcedureARun_iff`, `IsInertialTsengProjRun`,
  `isInertialTsengProjRun_def`, `isInertialTsengProjRun_iff`, `inertialTsengProcedureAAux`,
  `inertialTsengProcedureAAux_zero`, `inertialTsengProcedureAAux_one`,
  `inertialTsengProcedureASeq`, `inertialTsengProcedureASeq_def`, `inertialTsengProcedureASeq_zero`,
  `inertialTsengProcedureASeq_one`,
  `exists_isInertialTsengProcedureARun_inertialTsengProcedureASeq`, `inertialTsengProjAux`,
  `inertialTsengProjAux_zero`, `inertialTsengProjAux_one`, `inertialTsengProjSeq`,
  `inertialTsengProjSeq_def`, `inertialTsengProjSeq_zero`, `inertialTsengProjSeq_one`,
  `exists_isInertialTsengProjRun_inertialTsengProjSeq`.
- `IsInertialTsengProcedureARun.norm_sub_sq_le`, `IsInertialTsengProjRun.norm_sub_sq_le`,
  `IsInertialTsengProcedureARun.summable_norm_succ_sub_sq`,
  `IsInertialTsengProcedureARun.tendsto_norm_succ_sub_zero`,
  `IsInertialTsengProcedureARun.tendsto_norm_extrapolated_sub_zero`,
  `IsInertialTsengProcedureARun.exists_tendsto_norm_sub`,
  `IsInertialTsengProcedureARun.exists_tendsto_norm_sub_and_tendsto_extrapolated`,
  `IsInertialTsengProcedureARun.tendsto_norm_projResidual_zero`,
  `IsInertialTsengProjRun.summable_norm_succ_sub_sq`,
  `IsInertialTsengProjRun.tendsto_norm_succ_sub_zero`,
  `IsInertialTsengProjRun.tendsto_norm_extrapolated_sub_zero`,
  `IsInertialTsengProjRun.exists_tendsto_norm_sub`,
  `IsInertialTsengProjRun.exists_tendsto_norm_sub_and_tendsto_extrapolated`,
  `IsInertialTsengProjRun.tendsto_norm_projResidual_zero`.
- `IsInertialTsengProcedureARun.exists_sol_and_tendsto_of_hemicontinuous`,
  `IsInertialTsengProcedureARun.exists_mem_mviSolutionSet_and_tendsto`,
  `IsInertialTsengProcedureARun.exists_sol_and_tendsto_of_pseudomonotone`,
  `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProcedureASeq`,
  `exists_sol_and_tendsto_inertialTsengProcedureASeq_of_pseudomonotone`,
  `IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto_of_hemicontinuous`,
  `IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto`,
  `IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto_of_pseudomonotone`,
  `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq`,
  `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq_of_pseudomonotone`.

## Source correspondence

Anchored to `An_inertial_Tseng_method.tex` (`arXiv:2011.12825v1`):

- Algorithm 3.1 (lines 230–255) and Lemma 3.1 (lines 256–288): `opSelector`,
  `IsInertialTsengProcedureARun`, `IsInertialTsengProjRun`, `inertialTsengProcedureAAux`,
  `inertialTsengProcedureASeq`, `exists_isInertialTsengProcedureARun_inertialTsengProcedureASeq`,
  `inertialTsengProjAux`, `inertialTsengProjSeq`,
  `exists_isInertialTsengProjRun_inertialTsengProjSeq`.
- Lemma 3.3 (Eq. (3.7), lines 299–351):
  `IsInertialTsengProcedureARun.norm_sub_sq_le`, `IsInertialTsengProjRun.norm_sub_sq_le`.
- Lemma 3.4 (Eqs. (3.12)–(3.25), lines 353–521) and Eq. (3.26)
  (lines 525–533): `inertialThreshold`, `inertialThreshold_pos_and_lt_one_third`,
  `inertialLyapunovGap_pos`, `summable_norm_succ_sub_sq`, `tendsto_norm_succ_sub_zero`,
  `tendsto_norm_extrapolated_sub_zero`, `exists_tendsto_norm_sub`,
  `exists_tendsto_norm_sub_and_tendsto_extrapolated`, `tendsto_norm_projResidual_zero`.
- Theorem 3.1 (Eqs. (3.26)–(3.28), lines 522–577):
  `IsInertialTsengProcedureARun.exists_sol_and_tendsto_of_hemicontinuous`,
  `IsInertialTsengProcedureARun.exists_mem_mviSolutionSet_and_tendsto`,
  `IsInertialTsengProcedureARun.exists_sol_and_tendsto_of_pseudomonotone`,
  `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProcedureASeq`,
  `exists_sol_and_tendsto_inertialTsengProcedureASeq_of_pseudomonotone`,
  `IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto_of_hemicontinuous`,
  `IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto`,
  `IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto_of_pseudomonotone`,
  `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq`,
  `exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq_of_pseudomonotone`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.«arxiv_2011_12825»

/-! ### 1. Inertial Parameter Threshold and Quadratic Lyapunov Gap -/

section InertialThreshold

/-- Upper bound threshold $1 - \frac{4}{\sqrt{8 (2 / (\mu + 1) - 1) + 1} + 3}$ for inertial
extrapolation factors associated with Armijo–Tseng parameter `μ : ℝ`. -/
noncomputable def inertialThreshold (μ : ℝ) : ℝ :=
  1 - 4 / (Real.sqrt (8 * (2 / (μ + 1) - 1) + 1) + 3)

theorem inertialThreshold_def (μ : ℝ) :
    inertialThreshold μ = 1 - 4 / (Real.sqrt (8 * (2 / (μ + 1) - 1) + 1) + 3) := rfl

@[simp, grind =] theorem inertialThreshold_apply (μ : ℝ) :
    inertialThreshold μ = 1 - 4 / (Real.sqrt (8 * (2 / (μ + 1) - 1) + 1) + 3) := rfl

/-- For every `μ ∈ (0, 1)`, `0 < inertialThreshold μ` and `inertialThreshold μ < 1 / 3`. -/
theorem inertialThreshold_pos_and_lt_one_third {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 < inertialThreshold μ ∧ inertialThreshold μ < 1 / 3 := by
  set τ : ℝ := 2 / (μ + 1) - 1
  set s : ℝ := Real.sqrt (8 * τ + 1)
  have h1μ : 0 < μ + 1 := by linarith
  have hτ0 : 0 < τ := by dsimp only [τ]; rw [sub_pos, lt_div_iff₀ h1μ]; linarith
  have hτ1 : τ < 1 := by dsimp only [τ]; rw [sub_lt_iff_lt_add, div_lt_iff₀ h1μ]; linarith
  have hs_gt1 : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_lt3 : s < 3 := by
    have h3 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hs3_pos : 0 < s + 3 := by linarith
  rw [inertialThreshold_apply]
  change 0 < 1 - 4 / (s + 3) ∧ 1 - 4 / (s + 3) < 1 / 3
  refine ⟨by rw [sub_pos, div_lt_one hs3_pos]; linarith, ?_⟩
  have hdiv : 2 / 3 < 4 / (s + 3) := by rw [div_lt_div_iff₀ (by norm_num) hs3_pos]; linarith
  linarith

/-- Strict positivity of the quadratic Lyapunov descent gap: if `0 < μ < 1`, `0 ≤ α`, and
`α < inertialThreshold μ`, then setting `τ := 2 / (μ + 1) - 1`, one has `0 < τ`, `τ < 1`, and
`0 < -(1 - τ) * α ^ 2 - (1 + 2 * τ) * α + τ`. -/
theorem inertialLyapunovGap_pos {μ α : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα0 : 0 ≤ α)
    (hα : α < inertialThreshold μ) :
    let τ := 2 / (μ + 1) - 1
    0 < τ ∧ τ < 1 ∧ 0 < -(1 - τ) * α ^ 2 - (1 + 2 * τ) * α + τ := by
  dsimp only
  set τ : ℝ := 2 / (μ + 1) - 1
  set s : ℝ := Real.sqrt (8 * τ + 1)
  have h1μ : 0 < μ + 1 := by linarith
  have hτ0 : 0 < τ := by dsimp only [τ]; rw [sub_pos, lt_div_iff₀ h1μ]; linarith
  have hτ1 : τ < 1 := by dsimp only [τ]; rw [sub_lt_iff_lt_add, div_lt_iff₀ h1μ]; linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs3_pos : 0 < s + 3 := by linarith
  have hs_sq : s ^ 2 = 8 * τ + 1 := Real.sq_sqrt (by linarith)
  have hα_lt : α < 1 - 4 / (s + 3) := by simpa only [inertialThreshold_apply] using hα
  have hmul_s3 : α * (s + 3) < s - 1 := by
    linarith [(div_lt_iff₀ hs3_pos).mp (show 4 / (s + 3) < 1 - α by linarith)]
  have hid_root : (s - 1) * (2 * (1 - τ)) = (s + 3) * (s - (1 + 2 * τ)) := by
    calc (s - 1) * (2 * (1 - τ)) = (8 * τ + 1) + 2 * (1 - τ) * s - 3 - 6 * τ := by ring
      _ = s ^ 2 + 2 * (1 - τ) * s - 3 - 6 * τ := by rw [hs_sq]
      _ = (s + 3) * (s - (1 + 2 * τ)) := by ring
  have hlin_s3 : (s + 3) * (2 * (1 - τ) * α) < (s + 3) * (s - (1 + 2 * τ)) := by
    calc (s + 3) * (2 * (1 - τ) * α) = (α * (s + 3)) * (2 * (1 - τ)) := by ring
      _ < (s - 1) * (2 * (1 - τ)) := mul_lt_mul_of_pos_right hmul_s3 (by linarith)
      _ = (s + 3) * (s - (1 + 2 * τ)) := hid_root
  have hlin : 2 * (1 - τ) * α + (1 + 2 * τ) < s := by
    linarith [lt_of_mul_lt_mul_left hlin_s3 hs3_pos.le]
  have hlhs_nonneg : 0 ≤ 2 * (1 - τ) * α + (1 + 2 * τ) := by nlinarith
  have hsq_lt : (2 * (1 - τ) * α + (1 + 2 * τ)) ^ 2 < 8 * τ + 1 := by
    have hlt : (2 * (1 - τ) * α + (1 + 2 * τ)) ^ 2 < s ^ 2 := by nlinarith
    rwa [hs_sq] at hlt
  have hquad_id : (8 * τ + 1) - (2 * (1 - τ) * α + (1 + 2 * τ)) ^ 2 =
      4 * (1 - τ) * (-(1 - τ) * α ^ 2 - (1 + 2 * τ) * α + τ) := by ring
  exact ⟨hτ0, hτ1, by nlinarith⟩

end InertialThreshold

/-! ### 2. Execution Predicates and Coherent Canonical Sequences -/

section ExecutionDefs

/-- Canonical operator value selector returning an element of `A z` when `(A z).Nonempty` and `0`
otherwise. -/
noncomputable def opSelector {E : Type*} [Zero E] (A : E → Set E) (z : E) : E := by
  classical exact if h : (A z).Nonempty then h.some else 0

theorem opSelector_def {E : Type*} [Zero E] (A : E → Set E) (z : E) :
    opSelector A z =
      @dite E (A z).Nonempty (Classical.propDecidable _) (fun h ↦ h.some) (fun _ ↦ 0) := rfl

/-- Whenever `A z` is nonempty, `opSelector A z` belongs to `A z`. -/
theorem opSelector_mem {E : Type*} [Zero E] {A : E → Set E} {z : E} (h : (A z).Nonempty) :
    opSelector A z ∈ A z := by rw [opSelector_def, dite_eq_left h]; exact h.some_mem

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def IsInertialTsengRetractRun (C : Set E) (R : E → E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (x xTilde w u v : ℕ → E) (m : ℕ → ℕ) : Prop :=
  (∀ n, x n = R (xTilde n)) ∧ ∀ n ≥ 1,
    w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
      IsMinimalLinesearchStep C A μ γ (w n) (u n) (m n) (v n) ∧
      xTilde (n + 1) = tsengExtragradStep C (γ ^ m n) (w n) (u n) (v n)

private noncomputable def retractOrbit (C : Set E) (R : E → E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) : ℕ → E
  | 0 => xTilde₀
  | 1 => xTilde₁
  | k + 2 =>
    let xPrev := R (retractOrbit C R A μ γ αSeq xTilde₀ xTilde₁ k)
    let xCurr := R (retractOrbit C R A μ γ αSeq xTilde₀ xTilde₁ (k + 1))
    let wCurr := xCurr + αSeq (k + 1) • (xCurr - xPrev)
    let uCurr := opSelector A wCurr
    tsengExtragradStep C (γ ^ linesearchExponent C A μ γ wCurr uCurr) wCurr uCurr
      (linesearchCert C A μ γ wCurr uCurr)

private lemma exists_isInertialTsengRetractRun_retractOrbit [CompleteSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (R : E → E)
    {A : E → Set E} (hA_ne : ∀ z, (A z).Nonempty) (hA_lhc : LowerHemicontinuousOn A C)
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    let xTilde := retractOrbit C R A μ γ αSeq xTilde₀ xTilde₁
    ∃ (w u v : ℕ → E) (m : ℕ → ℕ),
      xTilde 0 = xTilde₀ ∧ xTilde 1 = xTilde₁ ∧
        IsInertialTsengRetractRun C R A μ γ αSeq (fun n ↦ R (xTilde n)) xTilde w u v m := by
  dsimp only
  set xTilde : ℕ → E := retractOrbit C R A μ γ αSeq xTilde₀ xTilde₁
  set x : ℕ → E := fun n ↦ R (xTilde n)
  set w : ℕ → E := fun n ↦ x n + αSeq n • (x n - x (n - 1))
  set u : ℕ → E := fun n ↦ opSelector A (w n)
  refine ⟨w, u, fun n ↦ linesearchCert C A μ γ (w n) (u n),
    fun n ↦ linesearchExponent C A μ γ (w n) (u n), rfl, rfl, fun _ ↦ rfl, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hu_mem : u (k + 1) ∈ A (w (k + 1)) := opSelector_mem (hA_ne (w (k + 1)))
  exact ⟨rfl, hu_mem, isMinimalLinesearchStep_linesearchExponent_of_lowerHemicontinuousOn hC_ne
    hC_closed hC_conv (fun y _ ↦ hA_ne y) hA_lhc hμ hγ0 hγ1 hu_mem, rfl⟩

/-- Relational specification of a trajectory `(x, xTilde, w, u, v, m)` of the inertial Tseng
extragradient method using `procedureA g` on `sublevelSet g`. -/
def IsInertialTsengProcedureARun (g : E → ℝ) (A : E → Set E) (μ γ : ℝ) (αSeq : ℕ → ℝ)
    (x xTilde w u v : ℕ → E) (m : ℕ → ℕ) : Prop :=
  (∀ n, x n = procedureA g (xTilde n)) ∧ ∀ n ≥ 1,
    w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
      IsMinimalLinesearchStep (sublevelSet g) A μ γ (w n) (u n) (m n) (v n) ∧
      xTilde (n + 1) = tsengExtragradStep (sublevelSet g) (γ ^ m n) (w n) (u n) (v n)

theorem isInertialTsengProcedureARun_def (g : E → ℝ) (A : E → Set E) (μ γ : ℝ) (αSeq : ℕ → ℝ)
    (x xTilde w u v : ℕ → E) (m : ℕ → ℕ) :
    IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m =
      ((∀ n, x n = procedureA g (xTilde n)) ∧ ∀ n ≥ 1,
        w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
          IsMinimalLinesearchStep (sublevelSet g) A μ γ (w n) (u n) (m n) (v n) ∧
          xTilde (n + 1) = tsengExtragradStep (sublevelSet g) (γ ^ m n) (w n) (u n) (v n)) := rfl

@[simp, grind =] theorem isInertialTsengProcedureARun_iff {g : E → ℝ} {A : E → Set E} {μ γ : ℝ}
    {αSeq : ℕ → ℝ} {x xTilde w u v : ℕ → E} {m : ℕ → ℕ} :
    IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m ↔
      (∀ n, x n = procedureA g (xTilde n)) ∧ ∀ n ≥ 1,
        w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
          IsMinimalLinesearchStep (sublevelSet g) A μ γ (w n) (u n) (m n) (v n) ∧
          xTilde (n + 1) = tsengExtragradStep (sublevelSet g) (γ ^ m n) (w n) (u n) (v n) := Iff.rfl

/-- Relational specification of a trajectory `(x, xTilde, w, u, v, m)` of the inertial Tseng
extragradient method using `Metric.nearestPointProj C` on `C : Set E`. -/
def IsInertialTsengProjRun (C : Set E) (A : E → Set E) (μ γ : ℝ) (αSeq : ℕ → ℝ)
    (x xTilde w u v : ℕ → E) (m : ℕ → ℕ) : Prop :=
  (∀ n, x n = Metric.nearestPointProj C (xTilde n)) ∧ ∀ n ≥ 1,
    w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
      IsMinimalLinesearchStep C A μ γ (w n) (u n) (m n) (v n) ∧
      xTilde (n + 1) = tsengExtragradStep C (γ ^ m n) (w n) (u n) (v n)

theorem isInertialTsengProjRun_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (αSeq : ℕ → ℝ)
    (x xTilde w u v : ℕ → E) (m : ℕ → ℕ) :
    IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m =
      ((∀ n, x n = Metric.nearestPointProj C (xTilde n)) ∧ ∀ n ≥ 1,
        w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
          IsMinimalLinesearchStep C A μ γ (w n) (u n) (m n) (v n) ∧
          xTilde (n + 1) = tsengExtragradStep C (γ ^ m n) (w n) (u n) (v n)) := rfl

@[simp, grind =] theorem isInertialTsengProjRun_iff {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {αSeq : ℕ → ℝ} {x xTilde w u v : ℕ → E} {m : ℕ → ℕ} :
    IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m ↔
      (∀ n, x n = Metric.nearestPointProj C (xTilde n)) ∧ ∀ n ≥ 1,
        w n = x n + αSeq n • (x n - x (n - 1)) ∧ u n ∈ A (w n) ∧
          IsMinimalLinesearchStep C A μ γ (w n) (u n) (m n) (v n) ∧
          xTilde (n + 1) = tsengExtragradStep C (γ ^ m n) (w n) (u n) (v n) := Iff.rfl

/-- Canonical pre-retraction auxiliary sequence `xTilde` of the inertial Tseng method with
`procedureA g` started from `xTilde₀` and `xTilde₁`. -/
noncomputable def inertialTsengProcedureAAux (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) : ℕ → E
  | 0 => xTilde₀
  | 1 => xTilde₁
  | k + 2 =>
    let xPrev := procedureA g (inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ k)
    let xCurr := procedureA g (inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ (k + 1))
    let wCurr := xCurr + αSeq (k + 1) • (xCurr - xPrev)
    let uCurr := opSelector A wCurr
    tsengExtragradStep (sublevelSet g) (γ ^ linesearchExponent (sublevelSet g) A μ γ wCurr uCurr)
      wCurr uCurr (linesearchCert (sublevelSet g) A μ γ wCurr uCurr)

@[simp, grind =] theorem inertialTsengProcedureAAux_zero (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ 0 = xTilde₀ := rfl

@[simp, grind =] theorem inertialTsengProcedureAAux_one (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ 1 = xTilde₁ := rfl

private lemma inertialTsengProcedureAAux_eq_retractOrbit (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    ∀ n, inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ n =
      retractOrbit (sublevelSet g) (procedureA g) A μ γ αSeq xTilde₀ xTilde₁ n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [inertialTsengProcedureAAux, retractOrbit,
      inertialTsengProcedureAAux_eq_retractOrbit g A μ γ αSeq xTilde₀ xTilde₁ k,
      inertialTsengProcedureAAux_eq_retractOrbit g A μ γ αSeq xTilde₀ xTilde₁ (k + 1)]

/-- Canonical feasible iterate sequence `x n = procedureA g (inertialTsengProcedureAAux ... n)`
started from `xTilde₀` and `xTilde₁`. -/
noncomputable def inertialTsengProcedureASeq (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) (n : ℕ) : E :=
  procedureA g (inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ n)

theorem inertialTsengProcedureASeq_def (g : E → ℝ) (A : E → Set E) (μ γ : ℝ) (αSeq : ℕ → ℝ)
    (xTilde₀ xTilde₁ : E) (n : ℕ) :
    inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁ n =
      procedureA g (inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁ n) := rfl

@[simp, grind =] theorem inertialTsengProcedureASeq_zero (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁ 0 = procedureA g xTilde₀ := rfl

@[simp, grind =] theorem inertialTsengProcedureASeq_one (g : E → ℝ) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁ 1 = procedureA g xTilde₁ := rfl

/-- Well-definedness of `inertialTsengProcedureASeq` on a finite-dimensional real inner product
space under global convexity of `g`, Slater strict feasibility, nonempty values of `A`, lower
hemicontinuity of `A` on `sublevelSet g`, `0 < μ`, and `0 < γ < 1`. -/
theorem exists_isInertialTsengProcedureARun_inertialTsengProcedureASeq [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) {A : E → Set E}
    (hA_ne : ∀ z, (A z).Nonempty) (hA_lhc : LowerHemicontinuousOn A (sublevelSet g))
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    ∃ (xTilde w u v : ℕ → E) (m : ℕ → ℕ),
      xTilde 0 = xTilde₀ ∧ xTilde 1 = xTilde₁ ∧
        IsInertialTsengProcedureARun g A μ γ αSeq
          (inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁) xTilde w u v m := by
  obtain ⟨z₀, hz₀⟩ := hslater
  obtain ⟨w, u, v, m, -, -, hrun⟩ := exists_isInertialTsengRetractRun_retractOrbit
    ⟨z₀, mem_sublevelSet_iff.mpr hz₀.le⟩ (isClosed_sublevelSet_of_convexOn_univ hg)
    (convex_sublevelSet hg) (procedureA g) hA_ne hA_lhc hμ hγ0 hγ1 αSeq xTilde₀ xTilde₁
  have heq_aux := funext (inertialTsengProcedureAAux_eq_retractOrbit g A μ γ αSeq xTilde₀ xTilde₁)
  have heq_seq : inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁ =
      fun n ↦ procedureA g
        (retractOrbit (sublevelSet g) (procedureA g) A μ γ αSeq xTilde₀ xTilde₁ n) :=
    funext fun n ↦ by rw [inertialTsengProcedureASeq_def, heq_aux]
  refine ⟨inertialTsengProcedureAAux g A μ γ αSeq xTilde₀ xTilde₁, w, u, v, m, rfl, rfl, ?_⟩
  rwa [heq_aux, heq_seq]

/-- Canonical pre-projection auxiliary sequence `xTilde` of the inertial Tseng method with
`Metric.nearestPointProj C` started from `xTilde₀` and `xTilde₁`. -/
noncomputable def inertialTsengProjAux (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) : ℕ → E
  | 0 => xTilde₀
  | 1 => xTilde₁
  | k + 2 =>
    let xPrev := Metric.nearestPointProj C (inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ k)
    let xCurr :=
      Metric.nearestPointProj C (inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ (k + 1))
    let wCurr := xCurr + αSeq (k + 1) • (xCurr - xPrev)
    let uCurr := opSelector A wCurr
    tsengExtragradStep C (γ ^ linesearchExponent C A μ γ wCurr uCurr) wCurr uCurr
      (linesearchCert C A μ γ wCurr uCurr)

@[simp, grind =] theorem inertialTsengProjAux_zero (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ 0 = xTilde₀ := rfl

@[simp, grind =] theorem inertialTsengProjAux_one (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ 1 = xTilde₁ := rfl

private lemma inertialTsengProjAux_eq_retractOrbit (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    ∀ n, inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ n =
      retractOrbit C (Metric.nearestPointProj C) A μ γ αSeq xTilde₀ xTilde₁ n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [inertialTsengProjAux, retractOrbit,
      inertialTsengProjAux_eq_retractOrbit C A μ γ αSeq xTilde₀ xTilde₁ k,
      inertialTsengProjAux_eq_retractOrbit C A μ γ αSeq xTilde₀ xTilde₁ (k + 1)]

/-- Canonical feasible iterate sequence `x n = Metric.nearestPointProj C (inertialTsengProjAux ...
n)` started from `xTilde₀` and `xTilde₁`. -/
noncomputable def inertialTsengProjSeq (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) (n : ℕ) : E :=
  Metric.nearestPointProj C (inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ n)

theorem inertialTsengProjSeq_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (αSeq : ℕ → ℝ)
    (xTilde₀ xTilde₁ : E) (n : ℕ) :
    inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁ n =
      Metric.nearestPointProj C (inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁ n) := rfl

@[simp, grind =] theorem inertialTsengProjSeq_zero (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁ 0 = Metric.nearestPointProj C xTilde₀ := rfl

@[simp, grind =] theorem inertialTsengProjSeq_one (C : Set E) (A : E → Set E) (μ γ : ℝ)
    (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁ 1 = Metric.nearestPointProj C xTilde₁ := rfl

/-- Well-definedness of `inertialTsengProjSeq` in a complete real inner product space for a
nonempty closed convex set `C`, nonempty-valued `A` lower hemicontinuous on `C`, `0 < μ`, and
`0 < γ < 1`. -/
theorem exists_isInertialTsengProjRun_inertialTsengProjSeq [CompleteSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ z, (A z).Nonempty) (hA_lhc : LowerHemicontinuousOn A C)
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (αSeq : ℕ → ℝ) (xTilde₀ xTilde₁ : E) :
    ∃ (xTilde w u v : ℕ → E) (m : ℕ → ℕ),
      xTilde 0 = xTilde₀ ∧ xTilde 1 = xTilde₁ ∧
        IsInertialTsengProjRun C A μ γ αSeq
          (inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁) xTilde w u v m := by
  obtain ⟨w, u, v, m, -, -, hrun⟩ := exists_isInertialTsengRetractRun_retractOrbit hC_ne hC_closed
    hC_conv (Metric.nearestPointProj C) hA_ne hA_lhc hμ hγ0 hγ1 αSeq xTilde₀ xTilde₁
  have heq_aux := funext (inertialTsengProjAux_eq_retractOrbit C A μ γ αSeq xTilde₀ xTilde₁)
  have heq_seq : inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁ =
      fun n ↦ Metric.nearestPointProj C
        (retractOrbit C (Metric.nearestPointProj C) A μ γ αSeq xTilde₀ xTilde₁ n) :=
    funext fun n ↦ by rw [inertialTsengProjSeq_def, heq_aux]
  refine ⟨inertialTsengProjAux C A μ γ αSeq xTilde₀ xTilde₁, w, u, v, m, rfl, rfl, ?_⟩
  rwa [heq_aux, heq_seq]

end InnerProductDefs

end ExecutionDefs

/-! ### 3. One-Step Fejér-Residual Contraction -/

section FejerResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_nearestPointProj_sub_le_of_mem [CompleteSpace E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (z : E) {y : E} (hy : y ∈ C) :
    ‖Metric.nearestPointProj C z - y‖ ≤ ‖z - y‖ := by
  have hC_ne : C.Nonempty := ⟨y, hy⟩
  have hy_eq : y = Metric.nearestPointProj C y :=
    (eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mpr ⟨hy, fun _ _ ↦ by simp⟩
  have hlip := (lipschitzWith_one_nearestPointProj hC_ne hC_closed hC_conv).dist_le_mul z y
  simpa only [← hy_eq, NNReal.coe_one, one_mul, dist_eq_norm] using hlip

private lemma retractRun_norm_sub_sq_le [CompleteSpace E] {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {R : E → E} (hR_le : ∀ z, ∀ y ∈ C, ‖R z - y‖ ≤ ‖z - y‖)
    {A : E → Set E} (hMinty : HasMintySolutionProperty C A) {μ γ : ℝ} (hγ : 0 ≤ γ)
    {αSeq : ℕ → ℝ} {x xTilde w u v : ℕ → E} {m : ℕ → ℕ}
    (hrun : IsInertialTsengRetractRun C R A μ γ αSeq x xTilde w u v m)
    {xStar : E} (hxStar : xStar ∈ mviSolutionSet C A) {n : ℕ} (hn : 1 ≤ n) :
    ‖x (n + 1) - xStar‖ ^ 2 ≤
      ‖w n - xStar‖ ^ 2 - (1 - μ ^ 2) * ‖projResidual C (γ ^ m n) (w n) (u n)‖ ^ 2 := by
  have hxStarC : xStar ∈ C := mviSolutionSet_subset C A hxStar
  obtain ⟨_, _, hmin, hxTilde_succ⟩ := hrun.2 n hn
  have hret_sq : ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖xTilde (n + 1) - xStar‖ ^ 2 := by
    rw [hrun.1 (n + 1)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR_le (xTilde (n + 1)) xStar hxStarC) 2
  rw [hxTilde_succ] at hret_sq
  exact hret_sq.trans (hmin.isLinesearchCandidate.norm_tsengExtragradStep_sub_sq_le ⟨xStar, hxStarC⟩
    hC_closed hC_conv hMinty hγ hxStar)

/-- One-step Fejér-residual inequality for `IsInertialTsengProcedureARun` relative to any solution
`xStar ∈ mviSolutionSet (sublevelSet g) A`. -/
theorem IsInertialTsengProcedureARun.norm_sub_sq_le [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {A : E → Set E}
    (hMinty : HasMintySolutionProperty (sublevelSet g) A) {μ γ : ℝ} (hγ : 0 ≤ γ)
    {αSeq : ℕ → ℝ} {x xTilde w u v : ℕ → E} {m : ℕ → ℕ}
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    {xStar : E} (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) {n : ℕ} (hn : 1 ≤ n) :
    ‖x (n + 1) - xStar‖ ^ 2 ≤
      ‖w n - xStar‖ ^ 2 -
        (1 - μ ^ 2) * ‖projResidual (sublevelSet g) (γ ^ m n) (w n) (u n)‖ ^ 2 :=
  retractRun_norm_sub_sq_le (isClosed_sublevelSet_of_convexOn_univ hg) (convex_sublevelSet hg)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hγ hrun hxStar hn

/-- One-step Fejér-residual inequality for `IsInertialTsengProjRun` relative to any solution
`xStar ∈ mviSolutionSet C A`. -/
theorem IsInertialTsengProjRun.norm_sub_sq_le [CompleteSpace E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hMinty : HasMintySolutionProperty C A) {μ γ : ℝ} (hγ : 0 ≤ γ)
    {αSeq : ℕ → ℝ} {x xTilde w u v : ℕ → E} {m : ℕ → ℕ}
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    {xStar : E} (hxStar : xStar ∈ mviSolutionSet C A) {n : ℕ} (hn : 1 ≤ n) :
    ‖x (n + 1) - xStar‖ ^ 2 ≤
      ‖w n - xStar‖ ^ 2 - (1 - μ ^ 2) * ‖projResidual C (γ ^ m n) (w n) (u n)‖ ^ 2 :=
  retractRun_norm_sub_sq_le hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hγ hrun hxStar hn

end FejerResidual

/-! ### 4. Inertial Lyapunov Analysis and Asymptotic Regularity -/

section LyapunovRegularity

private lemma summable_of_inertial_lyapunov_step {a d αSeq : ℕ → ℝ} {α τ ξ : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hd_nn : ∀ n, 0 ≤ d n)
    (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα0 : 0 ≤ α) (hα_lt1 : α < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hξ_pos : 0 < ξ)
    (hξ_eq : ξ = -(1 - τ) * α ^ 2 - (1 + 2 * τ) * α + τ)
    (hstep : ∀ n ≥ 1, a (n + 1) ≤ (1 + αSeq n) * a n - αSeq n * a (n - 1) -
      τ * (1 - αSeq n) * d (n + 1) +
      (αSeq n * (1 + αSeq n) - τ * (αSeq n ^ 2 - αSeq n)) * d n) :
    Summable (fun n ↦ d (n + 1)) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  set σ : ℕ → ℝ := fun n ↦ τ * (1 - αSeq n)
  set δ : ℕ → ℝ := fun n ↦ αSeq n * (1 + αSeq n) - τ * (αSeq n ^ 2 - αSeq n)
  set Φ : ℕ → ℝ := fun n ↦ a n - αSeq n * a (n - 1) + δ n * d n
  have hδ_nn : ∀ n ≥ 1, 0 ≤ δ n := fun n hn ↦ by
    have hαn0 := hα_nonneg n hn; have hαn1 := (hα_le n hn).trans hα_lt1.le
    dsimp only [δ]; nlinarith
  have hZ19 : ∀ n ≥ 1, Φ (n + 1) - Φ n ≤ -ξ * d (n + 1) := by
    intro n hn
    have h16 : a (n + 1) ≤
        (1 + αSeq n) * a n - αSeq n * a (n - 1) - σ n * d (n + 1) + δ n * d n := hstep n hn
    have hmono_n := hα_mono n hn
    have hβ0 := hα_nonneg (n + 1) (by omega)
    have hβ_le := hα_le (n + 1) (by omega)
    have hgap_step : ξ ≤ σ n - δ (n + 1) := by
      have hdiff : (-(1 - τ) * αSeq (n + 1) ^ 2 - (1 + 2 * τ) * αSeq (n + 1) + τ) - ξ =
          (α - αSeq (n + 1)) * ((1 - τ) * (α + αSeq (n + 1)) + (1 + 2 * τ)) := by
        rw [hξ_eq]; ring
      have hquad : ξ ≤ -(1 - τ) * αSeq (n + 1) ^ 2 - (1 + 2 * τ) * αSeq (n + 1) + τ := by
        have hf2 : 0 ≤ (1 - τ) * (α + αSeq (n + 1)) + (1 + 2 * τ) := by nlinarith
        linarith [mul_nonneg (sub_nonneg.mpr hβ_le) hf2]
      dsimp only [σ, δ]; nlinarith
    have hΦ_succ : Φ (n + 1) = a (n + 1) - αSeq (n + 1) * a n + δ (n + 1) * d (n + 1) := rfl
    rw [hΦ_succ]; dsimp only [Φ]; nlinarith [ha_nn n, hd_nn (n + 1)]
  have hΦ_le_one : ∀ n ≥ 1, Φ n ≤ Φ 1 := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => nlinarith [hZ19 k hk, hd_nn (k + 1)]
  set M : ℝ := max (Φ 1) 0
  set B : ℝ := a 0 + M / (1 - α)
  have ha_le_B : ∀ n, a n ≤ B := fun n ↦ by
    induction n with
    | zero => dsimp only [B]; linarith [div_nonneg (le_max_right (Φ 1) 0) h1α_pos.le]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hΦ_k : Φ (k + 1) ≤ M := (hΦ_le_one (k + 1) hk1).trans (le_max_left _ _)
      have hΦ_def : Φ (k + 1) = a (k + 1) - αSeq (k + 1) * a k + δ (k + 1) * d (k + 1) := rfl
      have ha_rec : a (k + 1) ≤ α * a k + M := by
        linarith [mul_nonneg (hδ_nn (k + 1) hk1) (hd_nn (k + 1)),
          mul_le_mul_of_nonneg_right (hα_le (k + 1) hk1) (ha_nn k)]
      have hB_step : α * B + M ≤ B := by
        have hdiv_id : α * (M / (1 - α)) + M = M / (1 - α) := by field_simp [h1α_pos.ne']; ring
        dsimp only [B]; nlinarith [ha_nn 0]
      exact ha_rec.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih hα0) M).trans hB_step)
  have hΦ_low : ∀ k, -α * B ≤ Φ (k + 1) := fun k ↦ by
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hΦ_def : Φ (k + 1) = a (k + 1) - αSeq (k + 1) * a k + δ (k + 1) * d (k + 1) := rfl
    have hαk_B : αSeq (k + 1) * a k ≤ α * B :=
      (mul_le_mul_of_nonneg_right (hα_le (k + 1) hk1) (ha_nn k)).trans
        (mul_le_mul_of_nonneg_left (ha_le_B k) hα0)
    linarith [ha_nn (k + 1), mul_nonneg (hδ_nn (k + 1) hk1) (hd_nn (k + 1))]
  have hd_shift : Summable (fun k ↦ d (k + 2)) := by
    refine summable_of_sum_range_le (fun k ↦ hd_nn (k + 2)) (c := (Φ 1 + α * B) / ξ) fun N ↦ ?_
    have htele : ∑ k ∈ Finset.range N, (Φ (k + 1) - Φ (k + 2)) = Φ 1 - Φ (N + 1) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_step : ξ * ∑ k ∈ Finset.range N, d (k + 2) ≤ Φ 1 - Φ (N + 1) := by
      rw [Finset.mul_sum, ← htele]
      exact Finset.sum_le_sum fun k _ ↦ by linarith [hZ19 (k + 1) (Nat.le_add_left 1 k)]
    rw [le_div_iff₀ hξ_pos, mul_comm]; linarith [hΦ_low N]
  exact (summable_nat_add_iff (f := fun n ↦ d (n + 1)) 1).mp hd_shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma retractRun_lyapunov_regularity [CompleteSpace E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {R : E → E}
    (hR_le : ∀ z, ∀ y ∈ C, ‖R z - y‖ ≤ ‖z - y‖) {A : E → Set E}
    (hMinty : HasMintySolutionProperty C A) {μ γ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 ≤ γ)
    {αSeq : ℕ → ℝ} {α : ℝ} (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ) {x xTilde w u v : ℕ → E} {m : ℕ → ℕ}
    (hrun : IsInertialTsengRetractRun C R A μ γ αSeq x xTilde w u v m)
    {xStar : E} (hxStar : xStar ∈ mviSolutionSet C A) :
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) ∧
      (∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ ‖projResidual C (γ ^ m n) (w n) (u n)‖) atTop (𝓝 0) := by
  have hxStarC : xStar ∈ C := mviSolutionSet_subset C A hxStar
  have hC_ne : C.Nonempty := ⟨xStar, hxStarC⟩
  have hα0 : 0 ≤ α := (hα_nonneg 1 le_rfl).trans (hα_le 1 le_rfl)
  have hα_lt1 : α < 1 := by
    linarith [hα_lt.trans (inertialThreshold_pos_and_lt_one_third hμ0 hμ1).2]
  obtain ⟨hτ0, hτ1, hξ_pos⟩ := inertialLyapunovGap_pos hμ0 hμ1 hα0 hα_lt
  set τ : ℝ := 2 / (μ + 1) - 1
  set ξ : ℝ := -(1 - τ) * α ^ 2 - (1 + 2 * τ) * α + τ
  have hZ12 : ∀ n ≥ 1,
      ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖w n - xStar‖ ^ 2 - τ * ‖x (n + 1) - w n‖ ^ 2 := by
    intro n hn
    obtain ⟨_, _, hmin, hxTilde_succ⟩ := hrun.2 n hn
    set yn : E := Metric.nearestPointProj C (w n - (γ ^ m n) • u n)
    set rn : E := projResidual C (γ ^ m n) (w n) (u n)
    have hynC : yn ∈ C :=
      nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv (w n - (γ ^ m n) • u n)
    have hx_yn : ‖x (n + 1) - yn‖ ≤ μ * ‖rn‖ := by
      rw [hrun.1 (n + 1)]
      exact (hR_le (xTilde (n + 1)) yn hynC).trans
        (hxTilde_succ ▸ hmin.isLinesearchCandidate.norm_tsengExtragradStep_sub_proj_le hγ0)
    have hyn_w : ‖yn - w n‖ = ‖rn‖ := by dsimp only [rn]; rw [projResidual_apply, norm_sub_rev]
    have hdisp : ‖x (n + 1) - w n‖ ≤ (1 + μ) * ‖rn‖ := by
      have hsplit : x (n + 1) - w n = (x (n + 1) - yn) + (yn - w n) := by abel
      linarith [hsplit ▸ norm_add_le (x (n + 1) - yn) (yn - w n)]
    have hdisp_sq : ‖x (n + 1) - w n‖ ^ 2 ≤ (1 + μ) ^ 2 * ‖rn‖ ^ 2 := by
      nlinarith [norm_nonneg (x (n + 1) - w n)]
    have h1μ_pos : 0 < μ + 1 := by linarith
    have htau_eq : τ * (1 + μ) ^ 2 = 1 - μ ^ 2 := by dsimp only [τ]; field_simp [h1μ_pos.ne']; ring
    have htau_term : τ * ‖x (n + 1) - w n‖ ^ 2 ≤ (1 - μ ^ 2) * ‖rn‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hdisp_sq hτ0.le).trans_eq (by rw [← mul_assoc, htau_eq])
    linarith [retractRun_norm_sub_sq_le hC_closed hC_conv hR_le hMinty hγ0 hrun hxStar hn]
  set a : ℕ → ℝ := fun n ↦ ‖x n - xStar‖ ^ 2
  set d : ℕ → ℝ := fun n ↦ ‖x n - x (n - 1)‖ ^ 2
  have ha_nn : ∀ n, 0 ≤ a n := fun _ ↦ sq_nonneg _
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ sq_nonneg _
  have hZ13 : ∀ n ≥ 1, ‖w n - xStar‖ ^ 2 =
      (1 + αSeq n) * a n - αSeq n * a (n - 1) + αSeq n * (1 + αSeq n) * d n := fun n hn ↦ by
    rw [(hrun.2 n hn).1]; exact norm_add_smul_sub_sub_sq (αSeq n) (x n) (x (n - 1)) xStar
  have hZ15 : ∀ n ≥ 1,
      (1 - αSeq n) * d (n + 1) + (αSeq n ^ 2 - αSeq n) * d n ≤ ‖x (n + 1) - w n‖ ^ 2 := by
    intro n hn
    have hsub : x (n + 1) - w n = (x (n + 1) - x n) - αSeq n • (x n - x (n - 1)) := by
      rw [(hrun.2 n hn).1]; abel
    have hexp : ‖x (n + 1) - w n‖ ^ 2 = ‖x (n + 1) - x n‖ ^ 2 -
        2 * αSeq n * inner ℝ (x (n + 1) - x n) (x n - x (n - 1)) +
        αSeq n ^ 2 * ‖x n - x (n - 1)‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    have hcs := real_inner_le_norm (x (n + 1) - x n) (x n - x (n - 1))
    have hαn0 := hα_nonneg n hn
    have hd_succ : d (n + 1) = ‖x (n + 1) - x n‖ ^ 2 := rfl
    rw [hexp, hd_succ]; dsimp only [d]
    nlinarith [sq_nonneg (‖x (n + 1) - x n‖ - ‖x n - x (n - 1)‖)]
  have hsum_sq : Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) :=
    summable_of_inertial_lyapunov_step ha_nn hd_nn hα_nonneg hα_mono hα_le hα0 hα_lt1
      hτ0 hτ1 hξ_pos rfl fun n hn ↦ by
        have h15 := mul_le_mul_of_nonneg_left (hZ15 n hn) hτ0.le
        dsimp only [a]; linarith [hZ12 n hn, hZ13 n hn]
  have hnorm_succ_zero : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hwx_zero : Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) := by
    have hprev : Tendsto (fun n ↦ α * ‖x n - x (n - 1)‖) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k ↦ ‖x (k + 1) - x ((k + 1) - 1)‖) atTop (𝓝 0) := hnorm_succ_zero
      simpa only [mul_zero] using
        ((tendsto_add_atTop_iff_nat (f := fun n ↦ ‖x n - x (n - 1)‖) 1).mp hshift).const_mul α
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprev
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : w n - x n = αSeq n • (x n - x (n - 1)) := by
      rw [(hrun.2 n hn).1, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg (hα_nonneg n hn)]
    exact mul_le_mul_of_nonneg_right (hα_le n hn) (norm_nonneg _)
  set αSeq' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else αSeq n
  set θ : ℕ → ℝ := fun n ↦ 2 * α * d n
  have hα'_nn : ∀ n, 0 ≤ αSeq' n := fun n ↦ by
    dsimp only [αSeq']; split_ifs with hn0
    · exact le_rfl
    · exact hα_nonneg n (Nat.one_le_iff_ne_zero.mpr hn0)
  have hα'_le : ∀ n, αSeq' n ≤ α := fun n ↦ by
    dsimp only [αSeq']; split_ifs with hn0
    · exact hα0
    · exact hα_le n (Nat.one_le_iff_ne_zero.mpr hn0)
  have hrec : ∀ n ≥ 1, a (n + 1) ≤ a n + αSeq' n * (a n - a (n - 1)) + θ n := fun n hn ↦ by
    have hα'_eq : αSeq' n = αSeq n := ite_eq_right (Nat.ne_of_gt hn)
    have hαn0 := hα_nonneg n hn; have hαn_le := hα_le n hn
    have hd_bound : αSeq n * (1 + αSeq n) * d n ≤ 2 * α * d n :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hd_nn n)
    rw [hα'_eq]; dsimp only [a, θ] at *
    nlinarith [hZ12 n hn, hZ13 n hn, sq_nonneg ‖x (n + 1) - w n‖]
  obtain ⟨aStar, haStar_nn, ha_lim⟩ := exists_tendsto_of_inertial_rec ha_nn
    (fun n ↦ mul_nonneg (by linarith) (hd_nn n)) hα'_nn hα'_le hα_lt1 hrec
    (hsum_sq.mul_left (2 * α))
  have hx_norm_lim : Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 (Real.sqrt aStar)) :=
    ((Real.continuous_sqrt.tendsto aStar).comp ha_lim).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hw_sq_lim : Tendsto (fun n ↦ ‖w n - xStar‖ ^ 2) atTop (𝓝 aStar) := by
    have hdiff : Tendsto (fun n ↦ ‖w n - xStar‖ - ‖x n - xStar‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hwx_zero
      rw [Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
    have hw_lim : Tendsto (fun n ↦ ‖w n - xStar‖) atTop (𝓝 (Real.sqrt aStar)) := by
      have hadd := hdiff.add hx_norm_lim; rw [zero_add] at hadd
      exact hadd.congr fun _ ↦ sub_add_cancel _ _
    have hpow := hw_lim.pow 2; rwa [Real.sq_sqrt haStar_nn] at hpow
  have h1μ2_pos : 0 < 1 - μ ^ 2 := by nlinarith
  have hres_sq_zero :
      Tendsto (fun n ↦ ‖projResidual C (γ ^ m n) (w n) (u n)‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦ (‖w n - xStar‖ ^ 2 - ‖x (n + 1) - xStar‖ ^ 2) / (1 - μ ^ 2))
        atTop (𝓝 0) := by
      have hsub := hw_sq_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr ha_lim)
      rw [sub_self] at hsub; simpa only [zero_div] using hsub.div_const (1 - μ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [le_div_iff₀ h1μ2_pos, mul_comm]
    linarith [retractRun_norm_sub_sq_le hC_closed hC_conv hR_le hMinty hγ0 hrun hxStar hn]
  have hres_zero : Tendsto (fun n ↦ ‖projResidual C (γ ^ m n) (w n) (u n)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hres_sq_zero
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsum_sq, hnorm_succ_zero, hwx_zero, ⟨Real.sqrt aStar, Real.sqrt_nonneg _, hx_norm_lim⟩,
    hres_zero⟩

section ProcedureARegularity

variable [FiniteDimensional ℝ E] {g : E → ℝ} {A : E → Set E} {μ γ : ℝ} {αSeq : ℕ → ℝ} {α : ℝ}
  {x xTilde w u v : ℕ → E} {m : ℕ → ℕ} {xStar : E}

/-- Summability of squared step displacements along any `IsInertialTsengProcedureARun` under
`α < inertialThreshold μ`. -/
theorem IsInertialTsengProcedureARun.summable_norm_succ_sub_sq (hg : ConvexOn ℝ Set.univ g)
    (hMinty : HasMintySolutionProperty (sublevelSet g) A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) :
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) :=
  (retractRun_lyapunov_regularity (isClosed_sublevelSet_of_convexOn_univ hg) (convex_sublevelSet hg)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le
    hα_lt hrun hxStar).1

/-- Asymptotic step regularity `lim_{n → ∞} ‖x (n + 1) - x n‖ = 0` along any
`IsInertialTsengProcedureARun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProcedureARun.tendsto_norm_succ_sub_zero (hg : ConvexOn ℝ Set.univ g)
    (hMinty : HasMintySolutionProperty (sublevelSet g) A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) :
    Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) :=
  (retractRun_lyapunov_regularity (isClosed_sublevelSet_of_convexOn_univ hg) (convex_sublevelSet hg)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le
    hα_lt hrun hxStar).2.1

/-- Vanishing inertial extrapolation displacement `lim_{n → ∞} ‖w n - x n‖ = 0` along any
`IsInertialTsengProcedureARun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProcedureARun.tendsto_norm_extrapolated_sub_zero (hg : ConvexOn ℝ Set.univ g)
    (hMinty : HasMintySolutionProperty (sublevelSet g) A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) :
    Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) :=
  (retractRun_lyapunov_regularity (isClosed_sublevelSet_of_convexOn_univ hg) (convex_sublevelSet hg)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le
    hα_lt hrun hxStar).2.2.1

/-- Existence of the anchored distance limit `lim_{n → ∞} ‖x n - xStar‖` along any
`IsInertialTsengProcedureARun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProcedureARun.exists_tendsto_norm_sub (hg : ConvexOn ℝ Set.univ g)
    (hMinty : HasMintySolutionProperty (sublevelSet g) A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) :
    ∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l) :=
  (retractRun_lyapunov_regularity (isClosed_sublevelSet_of_convexOn_univ hg) (convex_sublevelSet hg)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le
    hα_lt hrun hxStar).2.2.2.1

/-- Combined anchored distance convergence and vanishing inertial extrapolation displacement along
any `IsInertialTsengProcedureARun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProcedureARun.exists_tendsto_norm_sub_and_tendsto_extrapolated
    (hg : ConvexOn ℝ Set.univ g) (hMinty : HasMintySolutionProperty (sublevelSet g) A)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) :
    (∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) := by
  have h := retractRun_lyapunov_regularity (isClosed_sublevelSet_of_convexOn_univ hg)
    (convex_sublevelSet hg) (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hμ0 hμ1 hγ0
    hα_nonneg hα_mono hα_le hα_lt hrun hxStar
  exact ⟨h.2.2.2.1, h.2.2.1⟩

/-- Vanishing Armijo–Tseng projected residual along any `IsInertialTsengProcedureARun` under
`α < inertialThreshold μ`. -/
theorem IsInertialTsengProcedureARun.tendsto_norm_projResidual_zero (hg : ConvexOn ℝ Set.univ g)
    (hMinty : HasMintySolutionProperty (sublevelSet g) A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet (sublevelSet g) A) :
    Tendsto (fun n ↦ ‖projResidual (sublevelSet g) (γ ^ m n) (w n) (u n)‖) atTop (𝓝 0) :=
  (retractRun_lyapunov_regularity (isClosed_sublevelSet_of_convexOn_univ hg) (convex_sublevelSet hg)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le
    hα_lt hrun hxStar).2.2.2.2

end ProcedureARegularity

section ProjRegularity

variable [CompleteSpace E] {C : Set E} {A : E → Set E} {μ γ : ℝ} {αSeq : ℕ → ℝ} {α : ℝ}
  {x xTilde w u v : ℕ → E} {m : ℕ → ℕ} {xStar : E}

/-- Summability of squared step displacements along any `IsInertialTsengProjRun` under
`α < inertialThreshold μ`. -/
theorem IsInertialTsengProjRun.summable_norm_succ_sub_sq (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hMinty : HasMintySolutionProperty C A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet C A) : Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) :=
  (retractRun_lyapunov_regularity hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le hα_lt hrun hxStar).1

/-- Asymptotic step regularity `lim_{n → ∞} ‖x (n + 1) - x n‖ = 0` along any
`IsInertialTsengProjRun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProjRun.tendsto_norm_succ_sub_zero (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hMinty : HasMintySolutionProperty C A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet C A) : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) :=
  (retractRun_lyapunov_regularity hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le hα_lt hrun hxStar).2.1

/-- Vanishing inertial extrapolation displacement `lim_{n → ∞} ‖w n - x n‖ = 0` along any
`IsInertialTsengProjRun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProjRun.tendsto_norm_extrapolated_sub_zero (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hMinty : HasMintySolutionProperty C A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet C A) : Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) :=
  (retractRun_lyapunov_regularity hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le hα_lt hrun hxStar).2.2.1

/-- Existence of the anchored distance limit `lim_{n → ∞} ‖x n - xStar‖` along any
`IsInertialTsengProjRun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProjRun.exists_tendsto_norm_sub (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hMinty : HasMintySolutionProperty C A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet C A) :
    ∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l) :=
  (retractRun_lyapunov_regularity hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le hα_lt hrun hxStar).2.2.2.1

/-- Combined anchored distance convergence and vanishing inertial extrapolation displacement along
any `IsInertialTsengProjRun` under `α < inertialThreshold μ`. -/
theorem IsInertialTsengProjRun.exists_tendsto_norm_sub_and_tendsto_extrapolated
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hMinty : HasMintySolutionProperty C A)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ) (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet C A) :
    (∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) := by
  have h := retractRun_lyapunov_regularity hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le hα_lt hrun hxStar
  exact ⟨h.2.2.2.1, h.2.2.1⟩

/-- Vanishing Armijo–Tseng projected residual along any `IsInertialTsengProjRun` under
`α < inertialThreshold μ`. -/
theorem IsInertialTsengProjRun.tendsto_norm_projResidual_zero (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hMinty : HasMintySolutionProperty C A) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ0 : 0 ≤ γ) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m)
    (hxStar : xStar ∈ mviSolutionSet C A) :
    Tendsto (fun n ↦ ‖projResidual C (γ ^ m n) (w n) (u n)‖) atTop (𝓝 0) :=
  (retractRun_lyapunov_regularity hC_closed hC_conv
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hMinty hμ0 hμ1 hγ0 hα_nonneg hα_mono hα_le hα_lt hrun hxStar).2.2.2.2

end ProjRegularity

end LyapunovRegularity

/-! ### 5. Strong Global Convergence -/

section GlobalConvergence

private lemma exists_strictMono_subseq_ge_of_not_bddAbove {f : ℕ → ℕ}
    (hf : ¬ BddAbove (Set.range f)) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ r, r + 1 ≤ f (τ r) := by
  classical
  have hex : ∀ j₀ K : ℕ, ∃ j : ℕ, j₀ < j ∧ K + 1 ≤ f j := fun j₀ K ↦ by
    set M : ℕ := max K (∑ i ∈ Finset.range (j₀ + 1), f i)
    obtain ⟨_, ⟨j, rfl⟩, hjM⟩ := not_bddAbove_iff.mp hf M
    refine ⟨j, ?_, by have := le_max_left K (∑ i ∈ Finset.range (j₀ + 1), f i); omega⟩
    by_contra! hle
    have hfj_le : f j ≤ ∑ i ∈ Finset.range (j₀ + 1), f i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hsum_le : ∑ i ∈ Finset.range (j₀ + 1), f i ≤ M := le_max_right _ _
    omega
  let τ : ℕ → ℕ := Nat.rec (hex 0 0).choose fun r prev ↦ (hex prev (r + 1)).choose
  refine ⟨τ, strictMono_nat_of_lt_succ fun r ↦ (hex (τ r) (r + 1)).choose_spec.1, fun r ↦ ?_⟩
  cases r with
  | zero => exact (hex 0 0).choose_spec.2
  | succ r => exact (hex (τ r) (r + 1)).choose_spec.2

section ProperSpaceCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {C : Set E} {A : E → Set E} {μ γ : ℝ} {αSeq : ℕ → ℝ} {α : ℝ}
  {x xTilde w u v : ℕ → E} {m : ℕ → ℕ}

private lemma exists_mem_mviSolutionSet_and_tendsto_retract (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {R : E → E} (hR_mem : ∀ z, R z ∈ C)
    (hR_le : ∀ z, ∀ y ∈ C, ‖R z - y‖ ≤ ‖z - y‖) (hA_uhc : ∀ z ∈ C, UpperHemicontinuousAt A z)
    (hA_lhc : LowerHemicontinuousOn A C) (hA_comp : ∀ z ∈ C, IsCompact (A z))
    (hMinty : HasMintySolutionProperty C A) (hS : (mviSolutionSet C A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengRetractRun C R A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet C A, Tendsto x atTop (𝓝 xBar) ∧ Tendsto w atTop (𝓝 xBar) := by
  have ⟨xStar₀, hxStar₀⟩ := hS
  have hC_ne : C.Nonempty := ⟨xStar₀, mviSolutionSet_subset C A hxStar₀⟩
  have hreg₀ := retractRun_lyapunov_regularity hC_closed hC_conv hR_le hMinty hμ0 hμ1 hγ0.le
    hα_nonneg hα_mono hα_le hα_lt hrun hxStar₀
  have hwx_zero : Tendsto (fun n ↦ ‖w n - x n‖) atTop (𝓝 0) := hreg₀.2.2.1
  have hres_zero : Tendsto (fun n ↦ ‖projResidual C (γ ^ m n) (w n) (u n)‖) atTop (𝓝 0) :=
    hreg₀.2.2.2.2
  have hlim : ∀ z ∈ mviSolutionSet C A, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l) := by
    intro z hz
    obtain ⟨l, _, hl⟩ := (retractRun_lyapunov_regularity hC_closed hC_conv hR_le hMinty hμ0 hμ1
      hγ0.le hα_nonneg hα_mono hα_le hα_lt hrun hz).2.2.2.1
    exact ⟨l, hl⟩
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ xBar : E,
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar) → xBar ∈ mviSolutionSet C A := by
    intro φ hφ xBar hx_sub
    have hxBarC : xBar ∈ C := hC_closed.mem_of_tendsto hx_sub
      (Eventually.of_forall fun k ↦ hrun.1 (φ k) ▸ hR_mem (xTilde (φ k)))
    have hw_sub : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 xBar) := by
      have hadd := (tendsto_zero_iff_norm_tendsto_zero.mpr (hwx_zero.comp hφ.tendsto_atTop)).add
        hx_sub
      rw [zero_add] at hadd; exact hadd.congr fun _ ↦ sub_add_cancel _ _
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (hA_comp xBar hxBarC).isBounded
    set B₀ : ℝ := max R₀ 0 + 1
    have hAxBar_ball : A xBar ⊆ Metric.ball 0 B₀ := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [B₀]
      linarith [hR₀ y hy, le_max_left R₀ 0]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hw_sub.eventually
      (upperHemicontinuousAt_iff_forall_isOpen.mp (hA_uhc xBar hxBarC) (Metric.ball 0 B₀)
        Metric.isOpen_ball hAxBar_ball))
    let shift : ℕ → ℕ := fun k ↦ k + K₀ + 1
    have hshift_mono : StrictMono shift :=
      fun _ _ hab ↦ Nat.add_lt_add_right (Nat.add_lt_add_right hab K₀) 1
    let φ₁ : ℕ → ℕ := fun k ↦ φ (shift k)
    have hφ₁_ge : ∀ k, 1 ≤ φ₁ k := fun k ↦ (Nat.le_add_left 1 (k + K₀)).trans (hφ.id_le (shift k))
    have hu_φ₁_ball : ∀ k, u (φ₁ k) ∈ Metric.closedBall (0 : E) B₀ := fun k ↦
      Metric.ball_subset_closedBall
        (hK₀ (shift k) (by dsimp only [shift]; omega) (hrun.2 (φ₁ k) (hφ₁_ge k)).2.1)
    obtain ⟨uBar, -, ψ, hψ, hu_idx⟩ :=
      (isCompact_closedBall (0 : E) B₀).tendsto_subseq hu_φ₁_ball
    let idx : ℕ → ℕ := fun j ↦ φ₁ (ψ j)
    have hidx_mono : StrictMono idx := (hφ.comp hshift_mono).comp hψ
    have hidx_ge : ∀ j, 1 ≤ idx j := fun j ↦ hφ₁_ge (ψ j)
    have hw_idx : Tendsto (fun j ↦ w (idx j)) atTop (𝓝 xBar) :=
      hw_sub.comp (hshift_mono.comp hψ).tendsto_atTop
    have hu_mem : ∀ j, u (idx j) ∈ A (w (idx j)) := fun j ↦ (hrun.2 (idx j) (hidx_ge j)).2.1
    have hmin_idx : ∀ j,
        IsMinimalLinesearchStep C A μ γ (w (idx j)) (u (idx j)) (m (idx j)) (v (idx j)) :=
      fun j ↦ (hrun.2 (idx j) (hidx_ge j)).2.2.1
    have huBar : uBar ∈ A xBar := mem_of_upperHemicontinuousAt_of_isCompact_of_tendsto
      (hA_uhc xBar hxBarC) (hA_comp xBar hxBarC) hw_idx hu_idx hu_mem
    have hres1_cont := continuous_projResidual hC_ne hC_closed hC_conv 1
    by_cases hbdd : BddAbove (Set.range (fun j ↦ m (idx j)))
    · obtain ⟨M, hM⟩ := hbdd
      have hlhs_lim : Tendsto (fun j ↦ γ ^ M * ‖projResidual C 1 (w (idx j)) (u (idx j))‖) atTop
          (𝓝 (γ ^ M * ‖projResidual C 1 xBar uBar‖)) :=
        ((hres1_cont.tendsto (xBar, uBar)).comp (hw_idx.prodMk_nhds hu_idx)).norm.const_mul (γ ^ M)
      have hle_j : ∀ j, γ ^ M * ‖projResidual C 1 (w (idx j)) (u (idx j))‖ ≤
          ‖projResidual C (γ ^ m (idx j)) (w (idx j)) (u (idx j))‖ := fun j ↦ by
        have hpow_ge := pow_le_pow_of_le_one hγ0.le hγ1.le (hM (Set.mem_range_self j))
        have hscale := min_mul_norm_projResidual_one_le hC_ne hC_closed hC_conv
          (w (idx j)) (u (idx j)) (pow_pos hγ0 (m (idx j)))
        rw [min_eq_right (pow_le_one₀ hγ0.le hγ1.le)] at hscale
        exact (mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)).trans hscale
      have hprod_nonpos := le_of_tendsto_of_tendsto' hlhs_lim
        (hres_zero.comp hidx_mono.tendsto_atTop) hle_j
      have hres1_zero : projResidual C 1 xBar uBar = 0 :=
        norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hprod_nonpos (pow_pos hγ0 M))
      exact mem_mviSolutionSet_iff.mpr
        (isMVISolution_of_projResidual_eq_zero hC_ne hC_closed hC_conv huBar zero_lt_one hres1_zero)
    · obtain ⟨τ, hτ_mono, hτ_ge⟩ := exists_strictMono_subseq_ge_of_not_bddAbove hbdd
      let ν : ℕ → ℕ := fun r ↦ idx (τ r)
      have hw_ν : Tendsto (fun r ↦ w (ν r)) atTop (𝓝 xBar) := hw_idx.comp hτ_mono.tendsto_atTop
      have hu_ν : Tendsto (fun r ↦ u (ν r)) atTop (𝓝 uBar) := hu_idx.comp hτ_mono.tendsto_atTop
      have hpow_zero : Tendsto (fun r ↦ γ ^ (m (ν r) - 1)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ pow_nonneg hγ0.le _)
          (fun r ↦ pow_le_pow_of_le_one hγ0.le hγ1.le (by have := hτ_ge r; dsimp only [ν]; omega))
          (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1)
      have hstep_lim :
          Tendsto (fun r ↦ w (ν r) - (γ ^ (m (ν r) - 1)) • u (ν r)) atTop (𝓝 xBar) := by
        have hsmul := hpow_zero.smul hu_ν; rw [zero_smul] at hsmul
        simpa only [sub_zero] using hw_ν.sub hsmul
      let zSeq : ℕ → E := fun r ↦
        Metric.nearestPointProj C (w (ν r) - (γ ^ (m (ν r) - 1)) • u (ν r))
      have hxBar_proj : xBar = Metric.nearestPointProj C xBar :=
        (eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mpr ⟨hxBarC, fun _ _ ↦ by simp⟩
      have hzSeq_lim : Tendsto zSeq atTop (𝓝 xBar) :=
        hxBar_proj.symm ▸ ((continuous_nearestPointProj hC_ne hC_closed hC_conv).tendsto xBar).comp
          hstep_lim
      obtain ⟨vSeq, hvSeq_ev, hvSeq_lim⟩ :=
        (lowerHemicontinuousWithinAt_iff_eventually_seq.mp (hA_lhc xBar hxBarC))
          zSeq (fun _ ↦ nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv _)
          hzSeq_lim uBar huBar
      have hlhs_lim : Tendsto (fun r ↦ μ * ‖projResidual C 1 (w (ν r)) (u (ν r))‖) atTop
          (𝓝 (μ * ‖projResidual C 1 xBar uBar‖)) :=
        ((hres1_cont.tendsto (xBar, uBar)).comp (hw_ν.prodMk_nhds hu_ν)).norm.const_mul μ
      have hrhs_lim : Tendsto (fun r ↦ ‖u (ν r) - vSeq r‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (hu_ν.sub hvSeq_lim).norm
      have hev_le : ∀ᶠ r in atTop,
          μ * ‖projResidual C 1 (w (ν r)) (u (ν r))‖ ≤ ‖u (ν r) - vSeq r‖ := by
        filter_upwards [hvSeq_ev] with r hr_mem
        exact ((hmin_idx (τ r)).mul_norm_projResidual_one_lt hC_ne hC_closed hC_conv hγ0 hγ1
          (by have := hτ_ge r; omega) hr_mem).le
      have hres1_zero : projResidual C 1 xBar uBar = 0 := norm_le_zero_iff.mp
        (nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_le) hμ0)
      exact mem_mviSolutionSet_iff.mpr
        (isMVISolution_of_projResidual_eq_zero hC_ne hC_closed hC_conv huBar zero_lt_one hres1_zero)
  obtain ⟨xBar, hxBar_sol, hx_lim⟩ := exists_mem_and_tendsto_of_forall_norm_tendsto hS hlim hcluster
  have hw_lim : Tendsto w atTop (𝓝 xBar) := by
    have hadd := (tendsto_zero_iff_norm_tendsto_zero.mpr hwx_zero).add hx_lim
    rw [zero_add] at hadd; exact hadd.congr fun _ ↦ sub_add_cancel _ _
  exact ⟨xBar, hxBar_sol, hx_lim, hw_lim⟩

/-- Strong global convergence of `IsInertialTsengProjRun` under minimal hemicontinuity hypotheses
in a proper real inner product space. -/
theorem IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto_of_hemicontinuous
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA_uhc : ∀ z ∈ C, UpperHemicontinuousAt A z)
    (hA_lhc : LowerHemicontinuousOn A C) (hA_comp : ∀ z ∈ C, IsCompact (A z))
    (hMinty : HasMintySolutionProperty C A) (hS : (mviSolutionSet C A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet C A, Tendsto x atTop (𝓝 xBar) ∧ Tendsto w atTop (𝓝 xBar) := by
  have ⟨xStar₀, hxStar₀⟩ := hS
  have hC_ne : C.Nonempty := ⟨xStar₀, mviSolutionSet_subset C A hxStar₀⟩
  exact exists_mem_mviSolutionSet_and_tendsto_retract hC_closed hC_conv
    (nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv)
    (fun z _ hy ↦ norm_nearestPointProj_sub_le_of_mem hC_closed hC_conv z hy)
    hA_uhc hA_lhc hA_comp hMinty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt hrun

/-- Strong global convergence of `IsInertialTsengProjRun` for a globally continuous compact-valued
correspondence `A` satisfying `HasMintySolutionProperty C A`. -/
theorem IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hA_cont : IsSetValuedContinuous A) (hA_comp : ∀ z ∈ C, IsCompact (A z))
    (hMinty : HasMintySolutionProperty C A) (hS : (mviSolutionSet C A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet C A, Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨hA_uhc, hA_lhc⟩ := isSetValuedContinuous_iff.mp hA_cont
  obtain ⟨xBar, hxBar, hx_lim, -⟩ :=
    hrun.exists_mem_mviSolutionSet_and_tendsto_of_hemicontinuous hC_closed hC_conv
      (fun z _ ↦ hA_uhc.upperHemicontinuousAt z) (hA_lhc.lowerHemicontinuousOn C)
      hA_comp hMinty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt
  exact ⟨xBar, hxBar, hx_lim⟩

/-- Strong global convergence of `IsInertialTsengProjRun` for a globally continuous compact-valued
correspondence `A` pseudomonotone on `C` (`IsSetPseudomonotoneOn C A`). -/
theorem IsInertialTsengProjRun.exists_mem_mviSolutionSet_and_tendsto_of_pseudomonotone
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA_cont : IsSetValuedContinuous A)
    (hA_comp : ∀ z ∈ C, IsCompact (A z)) (hPseudo : IsSetPseudomonotoneOn C A)
    (hS : (mviSolutionSet C A).Nonempty) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProjRun C A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet C A, Tendsto x atTop (𝓝 xBar) :=
  hrun.exists_mem_mviSolutionSet_and_tendsto hC_closed hC_conv hA_cont hA_comp
    hPseudo.hasMintySolutionProperty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt

/-- Constructive end-to-end global convergence of `inertialTsengProjSeq` from arbitrary initial
points `xTilde₀, xTilde₁ : E` under `HasMintySolutionProperty C A`. -/
theorem exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hA_cont : IsSetValuedContinuous A) (hA_ne : ∀ z, (A z).Nonempty)
    (hA_comp : ∀ z ∈ C, IsCompact (A z)) (hMinty : HasMintySolutionProperty C A)
    (hS : (mviSolutionSet C A).Nonempty) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n) (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1))
    (hα_le : ∀ n ≥ 1, αSeq n ≤ α) (hα_lt : α < inertialThreshold μ) (xTilde₀ xTilde₁ : E) :
    ∃ xBar ∈ mviSolutionSet C A,
      Tendsto (inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁) atTop (𝓝 xBar) := by
  have ⟨xStar₀, hxStar₀⟩ := hS
  have hC_ne : C.Nonempty := ⟨xStar₀, mviSolutionSet_subset C A hxStar₀⟩
  obtain ⟨xTilde, w, u, v, m, -, -, hrun⟩ :=
    exists_isInertialTsengProjRun_inertialTsengProjSeq hC_ne hC_closed hC_conv hA_ne
      ((isSetValuedContinuous_iff.mp hA_cont).2.lowerHemicontinuousOn C)
      hμ0 hγ0 hγ1 αSeq xTilde₀ xTilde₁
  exact hrun.exists_mem_mviSolutionSet_and_tendsto hC_closed hC_conv hA_cont hA_comp hMinty hS
    hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt

/-- Constructive end-to-end global convergence of `inertialTsengProjSeq` from arbitrary initial
points `xTilde₀, xTilde₁ : E` under `IsSetPseudomonotoneOn C A`. -/
theorem exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq_of_pseudomonotone
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA_cont : IsSetValuedContinuous A)
    (hA_ne : ∀ z, (A z).Nonempty) (hA_comp : ∀ z ∈ C, IsCompact (A z))
    (hPseudo : IsSetPseudomonotoneOn C A) (hS : (mviSolutionSet C A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ) (xTilde₀ xTilde₁ : E) :
    ∃ xBar ∈ mviSolutionSet C A,
      Tendsto (inertialTsengProjSeq C A μ γ αSeq xTilde₀ xTilde₁) atTop (𝓝 xBar) :=
  exists_mem_mviSolutionSet_and_tendsto_inertialTsengProjSeq hC_closed hC_conv hA_cont hA_ne
    hA_comp hPseudo.hasMintySolutionProperty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt
    xTilde₀ xTilde₁

end ProperSpaceCore

section ProcedureAGlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {A : E → Set E} {μ γ : ℝ} {αSeq : ℕ → ℝ} {α : ℝ}
  {x xTilde w u v : ℕ → E} {m : ℕ → ℕ}

/-- Strong global convergence of `IsInertialTsengProcedureARun` under minimal hemicontinuity
hypotheses on a finite-dimensional real inner product space. -/
theorem IsInertialTsengProcedureARun.exists_sol_and_tendsto_of_hemicontinuous
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0)
    (hA_uhc : ∀ z ∈ sublevelSet g, UpperHemicontinuousAt A z)
    (hA_lhc : LowerHemicontinuousOn A (sublevelSet g))
    (hA_comp : ∀ z ∈ sublevelSet g, IsCompact (A z))
    (hMinty : HasMintySolutionProperty (sublevelSet g) A)
    (hS : (mviSolutionSet (sublevelSet g) A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet (sublevelSet g) A,
      Tendsto x atTop (𝓝 xBar) ∧ Tendsto w atTop (𝓝 xBar) :=
  exists_mem_mviSolutionSet_and_tendsto_retract (isClosed_sublevelSet_of_convexOn_univ hg)
    (convex_sublevelSet hg) (procedureA_mem_sublevelSet hg hslater)
    (fun z _ hy ↦ norm_procedureA_sub_le hg z hy) hA_uhc hA_lhc hA_comp hMinty hS hμ0 hμ1 hγ0 hγ1
    hα_nonneg hα_mono hα_le hα_lt hrun

/-- Strong global convergence of `IsInertialTsengProcedureARun` for a globally continuous
compact-valued correspondence `A` satisfying `HasMintySolutionProperty (sublevelSet g) A`. -/
theorem IsInertialTsengProcedureARun.exists_mem_mviSolutionSet_and_tendsto
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (hA_cont : IsSetValuedContinuous A)
    (hA_comp : ∀ z ∈ sublevelSet g, IsCompact (A z))
    (hMinty : HasMintySolutionProperty (sublevelSet g) A)
    (hS : (mviSolutionSet (sublevelSet g) A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet (sublevelSet g) A, Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨hA_uhc, hA_lhc⟩ := isSetValuedContinuous_iff.mp hA_cont
  obtain ⟨xBar, hxBar, hx_lim, -⟩ :=
    hrun.exists_sol_and_tendsto_of_hemicontinuous hg hslater
      (fun z _ ↦ hA_uhc.upperHemicontinuousAt z) (hA_lhc.lowerHemicontinuousOn (sublevelSet g))
      hA_comp hMinty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt
  exact ⟨xBar, hxBar, hx_lim⟩

/-- Strong global convergence of `IsInertialTsengProcedureARun` for a globally continuous
compact-valued correspondence `A` pseudomonotone on `sublevelSet g`. -/
theorem IsInertialTsengProcedureARun.exists_sol_and_tendsto_of_pseudomonotone
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (hA_cont : IsSetValuedContinuous A)
    (hA_comp : ∀ z ∈ sublevelSet g, IsCompact (A z))
    (hPseudo : IsSetPseudomonotoneOn (sublevelSet g) A)
    (hS : (mviSolutionSet (sublevelSet g) A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ)
    (hrun : IsInertialTsengProcedureARun g A μ γ αSeq x xTilde w u v m) :
    ∃ xBar ∈ mviSolutionSet (sublevelSet g) A, Tendsto x atTop (𝓝 xBar) :=
  hrun.exists_mem_mviSolutionSet_and_tendsto hg hslater hA_cont hA_comp
    hPseudo.hasMintySolutionProperty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt

/-- Constructive end-to-end global convergence of `inertialTsengProcedureASeq` from arbitrary
initial points `xTilde₀, xTilde₁ : E` under `HasMintySolutionProperty (sublevelSet g) A`. -/
theorem exists_mem_mviSolutionSet_and_tendsto_inertialTsengProcedureASeq
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (hA_cont : IsSetValuedContinuous A)
    (hA_ne : ∀ z, (A z).Nonempty) (hA_comp : ∀ z ∈ sublevelSet g, IsCompact (A z))
    (hMinty : HasMintySolutionProperty (sublevelSet g) A)
    (hS : (mviSolutionSet (sublevelSet g) A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ) (xTilde₀ xTilde₁ : E) :
    ∃ xBar ∈ mviSolutionSet (sublevelSet g) A,
      Tendsto (inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁) atTop (𝓝 xBar) := by
  obtain ⟨xTilde, w, u, v, m, -, -, hrun⟩ :=
    exists_isInertialTsengProcedureARun_inertialTsengProcedureASeq hg hslater hA_ne
      ((isSetValuedContinuous_iff.mp hA_cont).2.lowerHemicontinuousOn (sublevelSet g))
      hμ0 hγ0 hγ1 αSeq xTilde₀ xTilde₁
  exact hrun.exists_mem_mviSolutionSet_and_tendsto hg hslater hA_cont hA_comp hMinty hS
    hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt

/-- Constructive end-to-end global convergence of `inertialTsengProcedureASeq` from arbitrary
initial points `xTilde₀, xTilde₁ : E` under `IsSetPseudomonotoneOn (sublevelSet g) A`. -/
theorem exists_sol_and_tendsto_inertialTsengProcedureASeq_of_pseudomonotone
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (hA_cont : IsSetValuedContinuous A)
    (hA_ne : ∀ z, (A z).Nonempty) (hA_comp : ∀ z ∈ sublevelSet g, IsCompact (A z))
    (hPseudo : IsSetPseudomonotoneOn (sublevelSet g) A)
    (hS : (mviSolutionSet (sublevelSet g) A).Nonempty)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα_nonneg : ∀ n ≥ 1, 0 ≤ αSeq n)
    (hα_mono : ∀ n ≥ 1, αSeq n ≤ αSeq (n + 1)) (hα_le : ∀ n ≥ 1, αSeq n ≤ α)
    (hα_lt : α < inertialThreshold μ) (xTilde₀ xTilde₁ : E) :
    ∃ xBar ∈ mviSolutionSet (sublevelSet g) A,
      Tendsto (inertialTsengProcedureASeq g A μ γ αSeq xTilde₀ xTilde₁) atTop (𝓝 xBar) :=
  exists_mem_mviSolutionSet_and_tendsto_inertialTsengProcedureASeq hg hslater hA_cont hA_ne
    hA_comp hPseudo.hasMintySolutionProperty hS hμ0 hμ1 hγ0 hγ1 hα_nonneg hα_mono hα_le hα_lt
    xTilde₀ xTilde₁

end ProcedureAGlobalConvergence

end GlobalConvergence

end Papers.«arxiv_2011_12825»
