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

public import Papers.arxiv_2011_10022.SwitchedAdjoint

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Feedback Reduction, State Regularity, Backward Costates, and Case 2 Coupled Carriers

State-time and state-costate feedback vector fields, switched and generalized Hamiltonians,
single-switch schedule perturbations, extended state-time tubes, the Banach-space State Regularity
property, uniform extended-tube Lipschitz and norm bounds, Case 1 backward dual costates, and
Case 2 coupled state-costate and generalized costate carriers (`arXiv:2011.10022`, Sections 2–3)
under standard Lean axioms.

## Main declarations

* `feedbackField`, `switchedHamiltonian`, `perturbSwitch`, `isSwitchSchedule_perturbSwitch_iff`,
  `eventually_isSwitchSchedule_perturbSwitch`.
* `stateTube`, `IsExtendedTubeBounds`, `exists_isExtendedTubeBounds`, `HasStateRegularity`,
  `hasStateRegularity_of_contDiff`, `exists_uniform_tube_bounds`.
* `case1Linearization`, `IsCase1CostateSol`, `continuousOn_case1Linearization`,
  `exists_case1CostateSol`.
* `case2FeedbackField`, `case2FeedbackJacobian`, `case2CoupledField`, `IsCase2CoupledSol`,
  `generalizedHamiltonian`, `switchedHamiltonian_case2CoupledField`, `IsCase2GenCostateSol`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 2 (`\label{dscase1}`,
  `\label{IVP}`, State Regularity lines 683–700, `\label{spa1}`, `\label{p-case1}`, lines 522–540,
  683–726) and Section 3 (`\label{coupled}`, `\label{case2-x}`, `\label{case2-p}`, lines 964–1070).

## Formalization notes

None. (Line 699 writes `[s_j^-, s_j^+]` for `[s_j^-, s_{j+1}^+]` matching `\C{T}_j` on line 691;
`IsExtendedTubeBounds` indexes the `k + 1` extended subinterval endpoints directly as
`s_minus, s_plus : Fin (k + 1) → ℝ`.)
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Feedback reduction, switched Hamiltonians, and single-switch perturbations -/

section FeedbackAndHamiltonian

/-- Piece-indexed state-time feedback vector field `f_j(x, t) = f(x, φ_j(x, t))`. -/
def feedbackField {k : ℕ} {E U : Type*} (f : E → U → E) (φ : Fin (k + 1) → E → ℝ → U)
    (j : Fin (k + 1)) (x : E) (t : ℝ) : E := f x (φ j x t)

/-- Definitional unfolding of `feedbackField`. -/
theorem feedbackField_def {k : ℕ} {E U : Type*} (f : E → U → E) (φ : Fin (k + 1) → E → ℝ → U) :
    feedbackField f φ = fun j x t ↦ f x (φ j x t) := by rfl

@[simp, grind =] theorem feedbackField_apply {k : ℕ} {E U : Type*} (f : E → U → E)
    (φ : Fin (k + 1) → E → ℝ → U) (j : Fin (k + 1)) (x : E) (t : ℝ) :
    feedbackField f φ j x t = f x (φ j x t) := by rfl

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mode-`j` switched Hamiltonian `H_j(x, p, t) = p (f_j(x, t))`. -/
def switchedHamiltonian (f : Fin (k + 1) → E → ℝ → E) (j : Fin (k + 1))
    (x : E) (p : E →L[ℝ] ℝ) (t : ℝ) : ℝ := p (f j x t)

/-- Definitional unfolding of `switchedHamiltonian`. -/
theorem switchedHamiltonian_def (f : Fin (k + 1) → E → ℝ → E) :
    switchedHamiltonian f = fun j x p t ↦ p (f j x t) := by rfl

@[simp, grind =] theorem switchedHamiltonian_apply (f : Fin (k + 1) → E → ℝ → E)
    (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ) (t : ℝ) :
    switchedHamiltonian f j x p t = p (f j x t) := by rfl

/-- Zero-costate evaluation of `switchedHamiltonian`. -/
theorem switchedHamiltonian_zero_right (f : Fin (k + 1) → E → ℝ → E) (j : Fin (k + 1)) (x : E)
    (t : ℝ) : switchedHamiltonian f j x 0 t = 0 := by simp

/-- Additivity of `switchedHamiltonian` in the costate argument. -/
theorem switchedHamiltonian_add_right (f : Fin (k + 1) → E → ℝ → E) (j : Fin (k + 1)) (x : E)
    (p q : E →L[ℝ] ℝ) (t : ℝ) : switchedHamiltonian f j x (p + q) t =
      switchedHamiltonian f j x p t + switchedHamiltonian f j x q t := by simp

/-- Subtraction linearity of `switchedHamiltonian` in the costate argument. -/
theorem switchedHamiltonian_sub_right (f : Fin (k + 1) → E → ℝ → E) (j : Fin (k + 1)) (x : E)
    (p q : E →L[ℝ] ℝ) (t : ℝ) : switchedHamiltonian f j x (p - q) t =
      switchedHamiltonian f j x p t - switchedHamiltonian f j x q t := by simp

/-- Scalar homogeneity of `switchedHamiltonian` in the costate argument. -/
theorem switchedHamiltonian_smul_right (f : Fin (k + 1) → E → ℝ → E) (j : Fin (k + 1)) (x : E)
    (c : ℝ) (p : E →L[ℝ] ℝ) (t : ℝ) :
    switchedHamiltonian f j x (c • p) t = c * switchedHamiltonian f j x p t := by simp

/-- Negation linearity of `switchedHamiltonian` in the costate argument. -/
theorem switchedHamiltonian_neg_right (f : Fin (k + 1) → E → ℝ → E) (j : Fin (k + 1)) (x : E)
    (p : E →L[ℝ] ℝ) (t : ℝ) :
    switchedHamiltonian f j x (-p) t = -switchedHamiltonian f j x p t := by simp

/-- Evaluating `switchedHamiltonian` on `feedbackField f φ` coincides with `mayerHamiltonian`. -/
theorem switchedHamiltonian_feedbackField {U : Type*} (f : E → U → E)
    (φ : Fin (k + 1) → E → ℝ → U) (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ) (t : ℝ) :
    switchedHamiltonian (feedbackField f φ) j x p t = mayerHamiltonian f x (φ j x t) p := by simp

end FeedbackAndHamiltonian

section PerturbSwitch

/-- Single-switch perturbation shifting the interior switch point `s i.castSucc.succ` by `Δ`. -/
def perturbSwitch {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k) (Δ : ℝ) : Fin (k + 2) → ℝ :=
  Function.update s i.castSucc.succ (s i.castSucc.succ + Δ)

/-- Definitional unfolding of `perturbSwitch`. -/
theorem perturbSwitch_def {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k) (Δ : ℝ) :
    perturbSwitch s i Δ = Function.update s i.castSucc.succ (s i.castSucc.succ + Δ) := by rfl

@[simp, grind =] theorem perturbSwitch_self {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k) (Δ : ℝ) :
    perturbSwitch s i Δ i.castSucc.succ = s i.castSucc.succ + Δ := by simp [perturbSwitch]

@[grind =] theorem perturbSwitch_of_ne {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k) (Δ : ℝ)
    {j : Fin (k + 2)} (hj : j ≠ i.castSucc.succ) :
    perturbSwitch s i Δ j = s j := by simp [perturbSwitch, hj]

@[simp, grind =] theorem perturbSwitch_zero {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k) :
    perturbSwitch s i 0 = s := by simp [perturbSwitch]

@[simp, grind =] theorem perturbSwitch_zero_idx {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k)
    (Δ : ℝ) : perturbSwitch s i Δ 0 = s 0 :=
  perturbSwitch_of_ne s i Δ (Fin.succ_ne_zero _).symm

@[simp, grind =] theorem perturbSwitch_last_idx {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k)
    (Δ : ℝ) : perturbSwitch s i Δ (Fin.last (k + 1)) = s (Fin.last (k + 1)) :=
  perturbSwitch_of_ne s i Δ (Fin.ne_of_gt (by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    exact Nat.succ_lt_succ i.isLt))

/-- Clamping `perturbSwitch s i Δ` at `t₀ ≥ max s_{i+1} (s_{i+1} + Δ)` agrees with clamping `s`. -/
theorem clampSchedule_perturbSwitch_of_ge {k : ℕ} (s : Fin (k + 2) → ℝ) (i : Fin k) (Δ : ℝ)
    {t₀ : ℝ} (ht₀ : max (s i.castSucc.succ) (s i.castSucc.succ + Δ) ≤ t₀) :
    clampSchedule t₀ (perturbSwitch s i Δ) = clampSchedule t₀ s := by
  ext r; simp only [clampSchedule_apply]; by_cases hr : r = i.castSucc.succ
  · subst hr; rw [perturbSwitch_self, max_eq_left ((le_max_right _ _).trans ht₀),
      max_eq_left ((le_max_left _ _).trans ht₀)]
  · rw [perturbSwitch_of_ne s i Δ hr]

@[simp, grind =] theorem clampSchedule_max_perturbSwitch {k : ℕ} (s : Fin (k + 2) → ℝ)
    (i : Fin k) (Δ : ℝ) :
    clampSchedule (max (s i.castSucc.succ) (s i.castSucc.succ + Δ)) (perturbSwitch s i Δ) =
      clampSchedule (max (s i.castSucc.succ) (s i.castSucc.succ + Δ)) s :=
  clampSchedule_perturbSwitch_of_ge s i Δ le_rfl

/-- `perturbSwitch s i Δ` is a valid switch schedule iff `s_{i+1} + Δ ∈ (s_i, s_{i+2})`. -/
theorem isSwitchSchedule_perturbSwitch_iff {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsSwitchSchedule T s) (i : Fin k) (Δ : ℝ) :
    IsSwitchSchedule T (perturbSwitch s i Δ) ↔
      s i.castSucc.succ + Δ ∈ Ioo (s i.castSucc.castSucc) (s i.succ.succ) := by
  have hlt_prev : i.castSucc.castSucc < i.castSucc.succ := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
  have hlt_next : i.castSucc.succ < i.succ.succ := by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
  rw [isSwitchSchedule_iff, perturbSwitch_zero_idx, perturbSwitch_last_idx]
  refine ⟨fun ⟨_, _, hsm⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hs.zero_eq, hs.last_eq, fun a b hab ↦ ?_⟩⟩
  · have h1 := hsm hlt_prev; rwa [perturbSwitch_of_ne s i Δ hlt_prev.ne, perturbSwitch_self] at h1
  · have h2 := hsm hlt_next; rwa [perturbSwitch_self, perturbSwitch_of_ne s i Δ hlt_next.ne'] at h2
  · by_cases ha : a = i.castSucc.succ
    · subst ha; rw [perturbSwitch_self, perturbSwitch_of_ne s i Δ hab.ne']
      exact hhi.trans_le (hs.strictMono.monotone (by
        simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hab ⊢; omega))
    · by_cases hb : b = i.castSucc.succ
      · subst hb; rw [perturbSwitch_of_ne s i Δ ha, perturbSwitch_self]
        exact (hs.strictMono.monotone (by
          simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hab ⊢; omega
          )).trans_lt hlo
      · rw [perturbSwitch_of_ne s i Δ ha, perturbSwitch_of_ne s i Δ hb]; exact hs.strictMono hab

/-- Small perturbations of any interior switch point preserve `IsSwitchSchedule T`. -/
theorem eventually_isSwitchSchedule_perturbSwitch {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsSwitchSchedule T s) (i : Fin k) :
    ∀ᶠ Δ in 𝓝 0, IsSwitchSchedule T (perturbSwitch s i Δ) := by
  have hmem : s i.castSucc.succ + (0 : ℝ) ∈ Ioo (s i.castSucc.castSucc) (s i.succ.succ) := by
    rw [add_zero]
    exact ⟨hs.strictMono (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
      hs.strictMono (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)⟩
  filter_upwards [(continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds hmem.1 hmem.2)] with Δ hΔ
  exact (isSwitchSchedule_perturbSwitch_iff hs i Δ).mpr hΔ

end PerturbSwitch

/-! ### Extended state-time tubes and the State Regularity property -/

section StateTube

variable {E : Type*} [PseudoMetricSpace E]

/-- Closed `ρ`-tube around a reference trajectory `x : ℝ → E` over `[a, b]`. -/
def stateTube (x : ℝ → E) (ρ a b : ℝ) : Set (E × ℝ) :=
  {q : E × ℝ | q.2 ∈ Icc a b ∧ q.1 ∈ Metric.closedBall (x q.2) ρ}

/-- Definitional unfolding of `stateTube`. -/
theorem stateTube_def (x : ℝ → E) (ρ a b : ℝ) :
    stateTube x ρ a b = {q : E × ℝ | q.2 ∈ Icc a b ∧ q.1 ∈ Metric.closedBall (x q.2) ρ} := by rfl

@[simp, grind =] theorem mem_stateTube_iff {x : ℝ → E} {ρ a b : ℝ} {q : E × ℝ} :
    q ∈ stateTube x ρ a b ↔ q.2 ∈ Icc a b ∧ q.1 ∈ Metric.closedBall (x q.2) ρ := Iff.rfl

/-- Monotonicity of `stateTube` in time interval and ball radius. -/
theorem stateTube_mono {x : ℝ → E} {ρ₁ ρ₂ a₁ b₁ a₂ b₂ : ℝ} (hab : Icc a₁ b₁ ⊆ Icc a₂ b₂)
    (hρ : ρ₁ ≤ ρ₂) : stateTube x ρ₁ a₁ b₁ ⊆ stateTube x ρ₂ a₂ b₂ :=
  fun _ ⟨ht, hχ⟩ ↦ ⟨hab ht, Metric.closedBall_subset_closedBall hρ hχ⟩

end StateTube

section StateRegularity

/-- Extended subinterval tube bounds `(s_minus, s_plus)` around a `(k + 2)`-point schedule `s`. -/
def IsExtendedTubeBounds {k : ℕ} (s : Fin (k + 2) → ℝ)
    (s_minus s_plus : Fin (k + 1) → ℝ) : Prop :=
  s_minus 0 = s 0 ∧ s_plus (Fin.last k) = s (Fin.last (k + 1)) ∧
    ∀ i : Fin k, s_minus i.succ ∈ Ioo (s i.castSucc.castSucc) (s i.castSucc.succ) ∧
      s_plus i.castSucc ∈ Ioo (s i.castSucc.succ) (s i.succ.succ)

/-- Definitional unfolding of `IsExtendedTubeBounds`. -/
theorem isExtendedTubeBounds_def {k : ℕ} (s : Fin (k + 2) → ℝ)
    (s_minus s_plus : Fin (k + 1) → ℝ) : IsExtendedTubeBounds s s_minus s_plus =
      (s_minus 0 = s 0 ∧ s_plus (Fin.last k) = s (Fin.last (k + 1)) ∧
        ∀ i : Fin k, s_minus i.succ ∈ Ioo (s i.castSucc.castSucc) (s i.castSucc.succ) ∧
          s_plus i.castSucc ∈ Ioo (s i.castSucc.succ) (s i.succ.succ)) := by rfl

@[simp, grind =] theorem isExtendedTubeBounds_iff {k : ℕ} {s : Fin (k + 2) → ℝ}
    {s_minus s_plus : Fin (k + 1) → ℝ} : IsExtendedTubeBounds s s_minus s_plus ↔
      s_minus 0 = s 0 ∧ s_plus (Fin.last k) = s (Fin.last (k + 1)) ∧
        ∀ i : Fin k, s_minus i.succ ∈ Ioo (s i.castSucc.castSucc) (s i.castSucc.succ) ∧
          s_plus i.castSucc ∈ Ioo (s i.castSucc.succ) (s i.succ.succ) := Iff.rfl

section ExtendedTubeAccessors

variable {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ} {s_minus s_plus : Fin (k + 1) → ℝ}

theorem IsExtendedTubeBounds.le_castSucc (hb : IsExtendedTubeBounds s s_minus s_plus)
    (j : Fin (k + 1)) : s_minus j ≤ s j.castSucc :=
  Fin.cases (by simp [hb.1]) (fun i ↦ (hb.2.2 i).1.2.le) j

theorem IsExtendedTubeBounds.succ_le (hb : IsExtendedTubeBounds s s_minus s_plus)
    (j : Fin (k + 1)) : s j.succ ≤ s_plus j :=
  Fin.lastCases (by simp [hb.2.1]) (fun i ↦ (hb.2.2 i).2.1.le) j

theorem IsExtendedTubeBounds.subinterval_subset (hb : IsExtendedTubeBounds s s_minus s_plus)
    (j : Fin (k + 1)) : Icc (s j.castSucc) (s j.succ) ⊆ Icc (s_minus j) (s_plus j) :=
  Icc_subset_Icc (hb.le_castSucc j) (hb.succ_le j)

theorem IsExtendedTubeBounds.Icc_subset (hb : IsExtendedTubeBounds s s_minus s_plus)
    (hs : IsSwitchSchedule T s) (j : Fin (k + 1)) : Icc (s_minus j) (s_plus j) ⊆ Icc 0 T :=
  Icc_subset_Icc
    (Fin.cases (by simp [hb.1, hs.zero_eq]) (fun i ↦ (hs.mem_Icc _).1.trans (hb.2.2 i).1.1.le) j)
    (Fin.lastCases (by simp [hb.2.1, hs.last_eq])
      (fun i ↦ (hb.2.2 i).2.2.le.trans (hs.mem_Icc _).2) j)

theorem IsExtendedTubeBounds.interior_mem_Ioo_castSucc (hb : IsExtendedTubeBounds s s_minus s_plus)
    (hs : IsSwitchSchedule T s) (i : Fin k) :
    s i.castSucc.succ ∈ Ioo (s_minus i.castSucc) (s_plus i.castSucc) :=
  ⟨(hb.le_castSucc i.castSucc).trans_lt (hs.castSucc_lt_succ i.castSucc), (hb.2.2 i).2.1⟩

theorem IsExtendedTubeBounds.interior_mem_Ioo_succ (hb : IsExtendedTubeBounds s s_minus s_plus)
    (hs : IsSwitchSchedule T s) (i : Fin k) :
    s i.castSucc.succ ∈ Ioo (s_minus i.succ) (s_plus i.succ) := by
  have heq : s i.succ.castSucc = s i.castSucc.succ := by congr 1
  exact ⟨(hb.2.2 i).1.2, heq ▸ (hs.castSucc_lt_succ i.succ).trans_le (hb.succ_le i.succ)⟩

end ExtendedTubeAccessors

/-- Every valid switch schedule admits canonical midpoint extended tube bounds. -/
theorem exists_isExtendedTubeBounds {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsSwitchSchedule T s) :
    ∃ s_minus s_plus : Fin (k + 1) → ℝ, IsExtendedTubeBounds s s_minus s_plus := by
  refine ⟨Fin.cases (s 0) (fun i ↦ (s i.castSucc.castSucc + s i.castSucc.succ) / 2),
    Fin.lastCases (s (Fin.last (k + 1))) (fun i ↦ (s i.castSucc.succ + s i.succ.succ) / 2),
    by simp, by simp, fun i ↦ ?_⟩
  have h1 := hs.strictMono (a := i.castSucc.castSucc) (b := i.castSucc.succ)
    (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
  have h2 := hs.strictMono (a := i.castSucc.succ) (b := i.succ.succ)
    (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)
  simp only [Fin.cases_succ, Fin.lastCases_castSucc, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **State Regularity property:** `C¹` regularity and uniform Lipschitz state derivatives on
extended tubes `stateTube x ρ (s_minus j) (s_plus j)`. -/
def HasStateRegularity {k : ℕ} (s : Fin (k + 2) → ℝ) (f : Fin (k + 1) → E → ℝ → E)
    (x : ℝ → E) : Prop :=
  ∃ (ρ L : ℝ) (s_minus s_plus : Fin (k + 1) → ℝ),
    0 < ρ ∧ 0 ≤ L ∧ IsExtendedTubeBounds s s_minus s_plus ∧
    (∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j),
      ContDiffAt ℝ 1 (fun p : E × ℝ ↦ f j p.1 p.2) q) ∧
    (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ fderiv ℝ (fun z ↦ f j z t) χ)
        (Metric.closedBall (x t) ρ))

/-- Definitional unfolding of `HasStateRegularity`. -/
theorem hasStateRegularity_def {k : ℕ} (s : Fin (k + 2) → ℝ) (f : Fin (k + 1) → E → ℝ → E)
    (x : ℝ → E) : HasStateRegularity s f x =
      (∃ (ρ L : ℝ) (s_minus s_plus : Fin (k + 1) → ℝ),
        0 < ρ ∧ 0 ≤ L ∧ IsExtendedTubeBounds s s_minus s_plus ∧
        (∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j),
          ContDiffAt ℝ 1 (fun p : E × ℝ ↦ f j p.1 p.2) q) ∧
        (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
          LipschitzOnWith (Real.toNNReal L) (fun χ ↦ fderiv ℝ (fun z ↦ f j z t) χ)
            (Metric.closedBall (x t) ρ))) := by rfl

@[simp, grind =] theorem hasStateRegularity_iff {k : ℕ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x : ℝ → E} : HasStateRegularity s f x ↔
      ∃ (ρ L : ℝ) (s_minus s_plus : Fin (k + 1) → ℝ),
        0 < ρ ∧ 0 ≤ L ∧ IsExtendedTubeBounds s s_minus s_plus ∧
        (∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j),
          ContDiffAt ℝ 1 (fun p : E × ℝ ↦ f j p.1 p.2) q) ∧
        (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
          LipschitzOnWith (Real.toNNReal L) (fun χ ↦ fderiv ℝ (fun z ↦ f j z t) χ)
            (Metric.closedBall (x t) ρ)) := Iff.rfl

/-- Constructor for `HasStateRegularity` from bounds on the global tube `stateTube x ρ 0 T`. -/
theorem hasStateRegularity_of_contDiff {k : ℕ} {T ρ L : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x : ℝ → E} (hs : IsSwitchSchedule T s) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcd : ∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ 0 T,
      ContDiffAt ℝ 1 (fun p : E × ℝ ↦ f j p.1 p.2) q)
    (hlip : ∀ j : Fin (k + 1), ∀ t ∈ Icc 0 T,
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ fderiv ℝ (fun z ↦ f j z t) χ)
        (Metric.closedBall (x t) ρ)) : HasStateRegularity s f x := by
  obtain ⟨s_minus, s_plus, hb⟩ := exists_isExtendedTubeBounds hs
  exact ⟨ρ, L, s_minus, s_plus, hρ, hL, hb,
    fun j q hq ↦ hcd j q (stateTube_mono (hb.Icc_subset hs j) le_rfl hq),
    fun j t ht ↦ hlip j t (hb.Icc_subset hs j ht)⟩

end StateRegularity

/-! ### Case 1 backward linear dual costate equation and uniform tube bounds -/

section Case1Costate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- State Fréchet derivative `∇_x f_j(x(t), t)` along `x : ℝ → E`. -/
noncomputable def case1Linearization {k : ℕ} (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E)
    (j : Fin (k + 1)) (t : ℝ) : E →L[ℝ] E := fderiv ℝ (fun z ↦ f j z t) (x t)

/-- Definitional unfolding of `case1Linearization`. -/
theorem case1Linearization_def {k : ℕ} (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E) :
    case1Linearization f x = fun j t ↦ fderiv ℝ (fun z ↦ f j z t) (x t) := by rfl

@[simp, grind =] theorem case1Linearization_apply {k : ℕ} (f : Fin (k + 1) → E → ℝ → E)
    (x : ℝ → E) (j : Fin (k + 1)) (t : ℝ) :
    case1Linearization f x j t = fderiv ℝ (fun z ↦ f j z t) (x t) := by rfl

/-- Solution predicate for the Case 1 backward linear dual costate equation. -/
def IsCase1CostateSol {k : ℕ} (s : Fin (k + 2) → ℝ) (C : E → ℝ)
    (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  IsSwitchedDualCostateSol s (case1Linearization f x) (fderiv ℝ C (x (s (Fin.last (k + 1))))) p

/-- Definitional unfolding of `IsCase1CostateSol`. -/
theorem isCase1CostateSol_def {k : ℕ} (s : Fin (k + 2) → ℝ) (C : E → ℝ)
    (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) :
    IsCase1CostateSol s C f x p = IsSwitchedDualCostateSol s (case1Linearization f x)
      (fderiv ℝ C (x (s (Fin.last (k + 1))))) p := by rfl

@[simp, grind =] theorem isCase1CostateSol_iff {k : ℕ} {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)} :
    IsCase1CostateSol s C f x p ↔ IsSwitchedDualCostateSol s (case1Linearization f x)
      (fderiv ℝ C (x (s (Fin.last (k + 1))))) p := Iff.rfl

private lemma partial_fderiv_eq_comp_inl {g : E → ℝ → E} {χ : E} {t : ℝ}
    (hd : DifferentiableAt ℝ (fun q : E × ℝ ↦ g q.1 q.2) (χ, t)) : fderiv ℝ (fun z ↦ g z t) χ =
      (fderiv ℝ (fun q : E × ℝ ↦ g q.1 q.2) (χ, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  change fderiv ℝ ((fun q : E × ℝ ↦ g q.1 q.2) ∘ fun z : E ↦ (z, t)) χ = _
  exact (hd.hasFDerivAt.comp χ ((hasFDerivAt_id χ).prodMk (hasFDerivAt_const t χ))).fderiv

private lemma differentiableAt_state_of_contDiffAt {g : E → ℝ → E} {χ : E} {t : ℝ}
    (hcd : ContDiffAt ℝ 1 (fun q : E × ℝ ↦ g q.1 q.2) (χ, t)) :
    DifferentiableAt ℝ (fun z ↦ g z t) χ := by
  change DifferentiableAt ℝ ((fun q : E × ℝ ↦ g q.1 q.2) ∘ fun z : E ↦ (z, t)) χ
  exact (hcd.differentiableAt one_ne_zero).comp χ
    (differentiableAt_id.prodMk (differentiableAt_const t))

private lemma continuousOn_fderiv_state_along_curve {a b ρ : ℝ} {g : E → ℝ → E} {x : ℝ → E}
    (hρ : 0 < ρ) (hx : ContinuousOn x (Icc a b))
    (hcd : ∀ q ∈ stateTube x ρ a b, ContDiffAt ℝ 1 (fun p : E × ℝ ↦ g p.1 p.2) q) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun z ↦ g z t) (x t)) (Icc a b) := by
  let L_inl : (E × ℝ →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hfd_c : ContinuousOn (fderiv ℝ fun p : E × ℝ ↦ g p.1 p.2) ((fun t ↦ (x t, t)) '' Icc a b) :=
    fun _ ⟨t, ht, hq⟩ ↦ hq ▸ ((hcd (x t, t) ⟨ht, Metric.mem_closedBall_self hρ.le⟩
      ).continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact (L_inl.continuous.comp_continuousOn (hfd_c.comp (hx.prodMk continuousOn_id)
    (mapsTo_image _ _))).congr fun t ht ↦ partial_fderiv_eq_comp_inl
      ((hcd (x t, t) ⟨ht, Metric.mem_closedBall_self hρ.le⟩).differentiableAt one_ne_zero)

/-- Uniform Banach-space Lipschitz, state-differentiability, operator-norm, and vector-field norm
bounds on the extended tubes `stateTube x ρ (s_minus j) (s_plus j)`. -/
theorem exists_uniform_tube_bounds {k : ℕ} {T ρ L : ℝ} {s : Fin (k + 2) → ℝ}
    {s_minus s_plus : Fin (k + 1) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hb : IsExtendedTubeBounds s s_minus s_plus)
    (hcd : ∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j),
      ContDiffAt ℝ 1 (fun p : E × ℝ ↦ f j p.1 p.2) q)
    (hlip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ fderiv ℝ (fun z ↦ f j z t) χ)
        (Metric.closedBall (x t) ρ)) :
    ∃ K_lip M_tube : ℝ, 0 ≤ K_lip ∧ 0 ≤ M_tube ∧
      (∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
        (stateTube x ρ (s_minus j) (s_plus j))) ∧
      (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
        ∀ χ ∈ Metric.closedBall (x t) ρ, DifferentiableAt ℝ (fun z ↦ f j z t) χ) ∧
      (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
        ∀ χ ∈ Metric.closedBall (x t) ρ, ‖fderiv ℝ (fun z ↦ f j z t) χ‖ ≤ K_lip) ∧
      (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
        LipschitzOnWith (Real.toNNReal K_lip) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ)) ∧
      (∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j), ‖f j q.1 q.2‖ ≤ M_tube) := by
  have hx_c := hx.continuousOn hs.isOrderedPartition
  have hf_cont : ∀ j, ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
      (stateTube x ρ (s_minus j) (s_plus j)) :=
    fun j q hq ↦ (hcd j q hq).continuousAt.continuousWithinAt
  have hf_diff : ∀ j, ∀ t ∈ Icc (s_minus j) (s_plus j), ∀ χ ∈ Metric.closedBall (x t) ρ,
      DifferentiableAt ℝ (fun z ↦ f j z t) χ :=
    fun j t ht χ hχ ↦ differentiableAt_state_of_contDiffAt (hcd j (χ, t) ⟨ht, hχ⟩)
  have hfd_j : ∀ j, ∃ a ≥ 0, ∀ t ∈ Icc (s_minus j) (s_plus j),
      ‖fderiv ℝ (fun z ↦ f j z t) (x t)‖ ≤ a := fun j ↦ by
    obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_fderiv_state_along_curve hρ (hx_c.mono (hb.Icc_subset hs j)) (hcd j))
    exact ⟨max a 0, le_max_right _ _, fun t ht ↦ (ha t ht).trans (le_max_left _ _)⟩
  have hf0_j : ∀ j, ∃ m ≥ 0, ∀ t ∈ Icc (s_minus j) (s_plus j), ‖f j (x t) t‖ ≤ m := fun j ↦ by
    obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hf_cont j).comp ((hx_c.mono (hb.Icc_subset hs j)).prodMk continuousOn_id)
        fun t ht ↦ ⟨ht, Metric.mem_closedBall_self hρ.le⟩)
    exact ⟨max m 0, le_max_right _ _, fun t ht ↦ (hm t ht).trans (le_max_left _ _)⟩
  let a_max : ℝ := ∑ j : Fin (k + 1), Classical.choose (hfd_j j)
  let m_max : ℝ := ∑ j : Fin (k + 1), Classical.choose (hf0_j j)
  let K_lip : ℝ := a_max + L * ρ; let M_tube : ℝ := m_max + K_lip * ρ
  have ha0 : 0 ≤ a_max := Finset.sum_nonneg fun j _ ↦ (Classical.choose_spec (hfd_j j)).1
  have hm0 : 0 ≤ m_max := Finset.sum_nonneg fun j _ ↦ (Classical.choose_spec (hf0_j j)).1
  have hK : 0 ≤ K_lip := add_nonneg ha0 (mul_nonneg hL hρ.le)
  have hfd_le : ∀ j, ∀ t ∈ Icc (s_minus j) (s_plus j), ∀ χ ∈ Metric.closedBall (x t) ρ,
      ‖fderiv ℝ (fun z ↦ f j z t) χ‖ ≤ K_lip := fun j t ht χ hχ ↦ by
    have ha_le := Finset.single_le_sum (fun r _ ↦ (Classical.choose_spec (hfd_j r)).1)
      (Finset.mem_univ j)
    have hld := (hlip j t ht).dist_le_mul χ hχ (x t) (Metric.mem_closedBall_self hρ.le)
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hld
    rw [Metric.mem_closedBall, dist_eq_norm] at hχ
    exact (norm_le_norm_add_norm_sub' _ (fderiv ℝ (fun z ↦ f j z t) (x t))).trans
      (add_le_add (((Classical.choose_spec (hfd_j j)).2 t ht).trans ha_le)
        (hld.trans (mul_le_mul_of_nonneg_left hχ hL)))
  have hf_lip : ∀ j, ∀ t ∈ Icc (s_minus j) (s_plus j),
      LipschitzOnWith (Real.toNNReal K_lip) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ) :=
    fun j t ht ↦ (convex_closedBall (x t) ρ).lipschitzOnWith_of_nnNorm_fderiv_le
      (hf_diff j t ht) fun χ hχ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K_lip hK]; exact hfd_le j t ht χ hχ
  refine ⟨K_lip, M_tube, hK, add_nonneg hm0 (mul_nonneg hK hρ.le), hf_cont, hf_diff, hfd_le, hf_lip,
    fun j q ⟨ht, hχ⟩ ↦ ?_⟩
  have hm_le := Finset.single_le_sum (fun r _ ↦ (Classical.choose_spec (hf0_j r)).1)
    (Finset.mem_univ j)
  have hlf := (hf_lip j q.2 ht).dist_le_mul q.1 hχ (x q.2) (Metric.mem_closedBall_self hρ.le)
  rw [Real.coe_toNNReal K_lip hK, dist_eq_norm, dist_eq_norm] at hlf
  rw [Metric.mem_closedBall, dist_eq_norm] at hχ
  exact (norm_le_norm_add_norm_sub' _ (f j (x q.2) q.2)).trans
    (add_le_add (((Classical.choose_spec (hf0_j j)).2 q.2 ht).trans hm_le)
      (hlf.trans (mul_le_mul_of_nonneg_left hχ hK)))

/-- Subinterval continuity of `case1Linearization f x j` in any real normed space `E`. -/
theorem continuousOn_case1Linearization {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E} (hs : IsSwitchSchedule T s)
    (hx : IsSwitchedIVPSol s f x₀ x) (hreg : HasStateRegularity s f x) (j : Fin (k + 1)) :
    ContinuousOn (case1Linearization f x j) (Icc (s j.castSucc) (s j.succ)) := by
  obtain ⟨ρ, _, s_minus, s_plus, hρ, _, hb, hcd, _⟩ := hreg
  have hcont := continuousOn_fderiv_state_along_curve hρ
    ((hx.continuousOn hs.isOrderedPartition).mono (hb.Icc_subset hs j)) (hcd j)
  exact (hcont.congr fun t _ ↦ (case1Linearization_apply f x j t).symm).mono
    (hb.subinterval_subset j)

/-- **Global existence and uniqueness of the Case 1 costate on `[0, T]`.** -/
theorem exists_case1CostateSol {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ} (C : E → ℝ)
    {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x) (hreg : HasStateRegularity s f x) :
    ∃ p : ℝ → (E →L[ℝ] ℝ), IsCase1CostateSol s C f x p ∧
      ∀ q : ℝ → (E →L[ℝ] ℝ), IsCase1CostateSol s C f x q → EqOn q p (Icc 0 T) := by
  simpa only [isCase1CostateSol_iff] using exists_switchedDualCostateSol_of_continuousOn
    hs.isOrderedPartition (continuousOn_case1Linearization hs hx hreg)
    (fderiv ℝ C (x (s (Fin.last (k + 1)))))

end Case1Costate

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `IsExtendedTubeBounds` on `uniformSwitchSchedule 1 1`. -/
theorem witness_isExtendedTubeBounds :
    ∃ s_minus s_plus : Fin 2 → ℝ, IsExtendedTubeBounds (uniformSwitchSchedule 1 1) s_minus s_plus :=
  exists_isExtendedTubeBounds (isSwitchSchedule_uniformSwitchSchedule zero_lt_one)

/-- Negative witness showing `IsExtendedTubeBounds` is non-tautological. -/
theorem witness_not_isExtendedTubeBounds :
    ¬ IsExtendedTubeBounds (uniformSwitchSchedule 1 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [isExtendedTubeBounds_iff]; rintro ⟨h0, -⟩
  have hs0 : uniformSwitchSchedule 1 1 0 = 0 := by simp
  linarith

/-- Positive witness for `HasStateRegularity` on `ℝ` with distinct modes `±1`. -/
theorem witness_hasStateRegularity :
    HasStateRegularity (uniformSwitchSchedule 1 1)
      (fun (j : Fin 2) (_ _ : ℝ) ↦ if j = 0 then (1 : ℝ) else -1)
      (fun t ↦ if t ≤ 1 / 2 then t else 1 - t) := by
  refine hasStateRegularity_of_contDiff (T := 1) (ρ := 1) (L := 0)
    (isSwitchSchedule_uniformSwitchSchedule zero_lt_one) zero_lt_one le_rfl
    (fun _ _ _ ↦ contDiffAt_const) fun j _ _ ↦ ?_
  have hfd : (fun χ : ℝ ↦ fderiv ℝ (fun _ : ℝ ↦ if j = 0 then (1 : ℝ) else -1) χ) = fun _ ↦ 0 := by
    ext; simp
  rw [hfd, Real.toNNReal_zero]; exact (LipschitzWith.const 0).lipschitzOnWith

/-- Negative witness showing `HasStateRegularity` is refuted by `z ↦ |z|` on `ℝ`. -/
theorem witness_not_hasStateRegularity :
    ¬ HasStateRegularity (uniformSwitchSchedule 0 1)
      (fun (_ : Fin 1) (z _ : ℝ) ↦ |z|) (fun _ ↦ 0) := by
  rintro ⟨ρ, _, s_minus, s_plus, hρ, _, hb, hcd, _⟩
  have hs0 : s_minus 0 = 0 := by simpa using hb.1
  have hs1 : s_plus 0 = 1 := by simpa using hb.2.1
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ stateTube (fun _ : ℝ ↦ (0 : ℝ)) ρ (s_minus 0) (s_plus 0) := by
    rw [hs0, hs1, mem_stateTube_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self hρ.le⟩
  exact not_differentiableAt_abs_zero
    (differentiableAt_state_of_contDiffAt (g := fun z _ ↦ |z|) (hcd 0 (0, 0) hmem))

/-- Positive witness for `IsCase1CostateSol` on `ℝ`. -/
theorem witness_isCase1CostateSol :
    IsCase1CostateSol (uniformSwitchSchedule 1 1) (fun z : ℝ ↦ z)
      (fun (j : Fin 2) (_ _ : ℝ) ↦ if j = 0 then (1 : ℝ) else -1)
      (fun t ↦ if t ≤ 1 / 2 then t else 1 - t) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) := by
  rw [isCase1CostateSol_iff, isSwitchedDualCostateSol_iff]
  refine ⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval, by simp,
    fun j ↦ Eventually.of_forall fun t ↦ ?_⟩
  have h0 : -(ContinuousLinearMap.id ℝ ℝ).comp
      (case1Linearization (fun (j : Fin 2) (_ _ : ℝ) ↦ if j = 0 then (1 : ℝ) else -1)
        (fun r ↦ if r ≤ 1 / 2 then r else 1 - r) j t) = 0 := by
    ext; simp [case1Linearization_apply]
  rw [h0]; exact hasDerivAt_const t _

/-- Negative witness showing `IsCase1CostateSol` is non-tautological on `ℝ`. -/
theorem witness_not_isCase1CostateSol :
    ¬ IsCase1CostateSol (uniformSwitchSchedule 1 1) (fun z : ℝ ↦ z)
      (fun (j : Fin 2) (_ _ : ℝ) ↦ if j = 0 then (1 : ℝ) else -1)
      (fun t ↦ if t ≤ 1 / 2 then t else 1 - t) (fun _ ↦ 0) := by
  rw [isCase1CostateSol_iff, isSwitchedDualCostateSol_iff]
  rintro ⟨_, hT, _⟩; have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hT; simp at h1

end Witnesses

/-! ### Case 2 state-costate feedback, coupled ODE, and generalized Hamiltonian carriers -/

section Case2Carriers

variable {k : ℕ} {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piece-indexed state-costate feedback vector field `f_j(x, p, t) = f(x, φ_j(x, p, t))`. -/
def case2FeedbackField (f : E → U → E) (φ : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → U)
    (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ) (t : ℝ) : E := f x (φ j x p t)

/-- Definitional unfolding of `case2FeedbackField`. -/
theorem case2FeedbackField_def (f : E → U → E) (φ : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → U) :
    case2FeedbackField f φ = fun j x p t ↦ f x (φ j x p t) := by rfl

@[simp, grind =] theorem case2FeedbackField_apply (f : E → U → E)
    (φ : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → U) (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ)
    (t : ℝ) : case2FeedbackField f φ j x p t = f x (φ j x p t) := by rfl

/-- Frozen-control state Jacobian `f_{jx}(x, p, t) = ∇_x f(x, u)|_{u = φ_j(x, p, t)}`. -/
noncomputable def case2FeedbackJacobian (f : E → U → E)
    (φ : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → U) (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ)
    (t : ℝ) : E →L[ℝ] E := fderiv ℝ (fun z ↦ f z (φ j x p t)) x

/-- Definitional unfolding of `case2FeedbackJacobian`. -/
theorem case2FeedbackJacobian_def (f : E → U → E)
    (φ : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → U) :
    case2FeedbackJacobian f φ = fun j x p t ↦ fderiv ℝ (fun z ↦ f z (φ j x p t)) x := by rfl

@[simp, grind =] theorem case2FeedbackJacobian_apply (f : E → U → E)
    (φ : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → U) (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ)
    (t : ℝ) : case2FeedbackJacobian f φ j x p t = fderiv ℝ (fun z ↦ f z (φ j x p t)) x := by rfl

/-- Coupled forward state-costate vector field `(f_j(x, p, t), -p ∘ f_{jx}(x, p, t))`
(`\label{coupled}`). -/
def case2CoupledField (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (j : Fin (k + 1))
    (q : E × (E →L[ℝ] ℝ)) (t : ℝ) : E × (E →L[ℝ] ℝ) :=
  (f j q.1 q.2 t, -q.2.comp (f_x j q.1 q.2 t))

/-- Definitional unfolding of `case2CoupledField`. -/
theorem case2CoupledField_def (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) :
    case2CoupledField f f_x = fun j q t ↦ (f j q.1 q.2 t, -q.2.comp (f_x j q.1 q.2 t)) := by rfl

@[simp, grind =] theorem case2CoupledField_apply (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (j : Fin (k + 1))
    (q : E × (E →L[ℝ] ℝ)) (t : ℝ) :
    case2CoupledField f f_x j q t = (f j q.1 q.2 t, -q.2.comp (f_x j q.1 q.2 t)) := by rfl

/-- Solution predicate for the Case 2 forward coupled system `(3.1)` (`\label{coupled}`). -/
def IsCase2CoupledSol (s : Fin (k + 2) → ℝ) (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (x₀ : E) (p₀ : E →L[ℝ] ℝ)
    (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  IsSwitchedIVPSol s (case2CoupledField f f_x) (x₀, p₀) (fun t ↦ (x t, p t))

/-- Definitional unfolding of `IsCase2CoupledSol`. -/
theorem isCase2CoupledSol_def (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (x₀ : E) (p₀ : E →L[ℝ] ℝ)
    (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) : IsCase2CoupledSol s f f_x x₀ p₀ x p =
      IsSwitchedIVPSol s (case2CoupledField f f_x) (x₀, p₀) (fun t ↦ (x t, p t)) := by rfl

@[simp, grind =] theorem isCase2CoupledSol_iff {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)} {x₀ : E} {p₀ : E →L[ℝ] ℝ}
    {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)} : IsCase2CoupledSol s f f_x x₀ p₀ x p ↔
      IsSwitchedIVPSol s (case2CoupledField f f_x) (x₀, p₀) (fun t ↦ (x t, p t)) := Iff.rfl

/-- Mode-`j` generalized Hamiltonian
`𝓗_j(x, p, y, t) = y₁(f_j(x, p, t)) - y₂(p ∘ f_{jx}(x, p, t))`. -/
def generalizedHamiltonian (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (j : Fin (k + 1))
    (x : E) (p y₁ : E →L[ℝ] ℝ) (y₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  y₁ (f j x p t) - y₂ (p.comp (f_x j x p t))

/-- Definitional unfolding of `generalizedHamiltonian`. -/
theorem generalizedHamiltonian_def (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) :
    generalizedHamiltonian f f_x =
      fun j x p y₁ y₂ t ↦ y₁ (f j x p t) - y₂ (p.comp (f_x j x p t)) := by rfl

@[simp, grind =] theorem generalizedHamiltonian_apply (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (j : Fin (k + 1))
    (x : E) (p y₁ : E →L[ℝ] ℝ) (y₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) (t : ℝ) :
    generalizedHamiltonian f f_x j x p y₁ y₂ t = y₁ (f j x p t) - y₂ (p.comp (f_x j x p t)) := by
  rfl

/-- Evaluating `switchedHamiltonian` on `case2CoupledField f f_x` at `y₁.coprod y₂` yields
`generalizedHamiltonian`. -/
theorem switchedHamiltonian_case2CoupledField
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (j : Fin (k + 1))
    (x : E) (p y₁ : E →L[ℝ] ℝ) (y₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) (t : ℝ) :
    switchedHamiltonian (case2CoupledField f f_x) j (x, p) (y₁.coprod y₂) t =
      generalizedHamiltonian f f_x j x p y₁ y₂ t := by
  simp [sub_eq_add_neg]

/-- Canonical evaluation bridge matching `y₁ f_j(x, p, t) - p f_{jx}(x, p, t) y₂ᵀ` on vectors
`v : E` embedded into `(E →L[ℝ] ℝ) →L[ℝ] ℝ` via `ContinuousLinearMap.apply ℝ ℝ v`. -/
theorem generalizedHamiltonian_apply_eval
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (j : Fin (k + 1))
    (x v : E) (p y₁ : E →L[ℝ] ℝ) (t : ℝ) :
    generalizedHamiltonian f f_x j x p y₁ (ContinuousLinearMap.apply ℝ ℝ v) t =
      y₁ (f j x p t) - p (f_x j x p t v) := by
  simp

/-- Solution predicate for the Case 2 generalized costate ODE system `(3.2)`–`(3.3)`
(`\label{case2-x}`, `\label{case2-p}`). -/
def IsCase2GenCostateSol (s : Fin (k + 2) → ℝ) (C : E → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) : Prop :=
  AbsolutelyContinuousOnInterval y₁ (s 0) (s (Fin.last (k + 1))) ∧
    AbsolutelyContinuousOnInterval y₂ (s 0) (s (Fin.last (k + 1))) ∧
    y₁ (s (Fin.last (k + 1))) = fderiv ℝ C (x (s (Fin.last (k + 1)))) ∧
    y₂ (s (Fin.last (k + 1))) = 0 ∧
    ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt y₁ (-fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p t) (y₁ t) (y₂ t) t)
        (x t)) t ∧
      HasDerivAt y₂ (-fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x t) q (y₁ t) (y₂ t) t)
        (p t)) t

/-- Definitional unfolding of `IsCase2GenCostateSol`. -/
theorem isCase2GenCostateSol_def (s : Fin (k + 2) → ℝ) (C : E → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) :
    IsCase2GenCostateSol s C f f_x x p y₁ y₂ =
      (AbsolutelyContinuousOnInterval y₁ (s 0) (s (Fin.last (k + 1))) ∧
        AbsolutelyContinuousOnInterval y₂ (s 0) (s (Fin.last (k + 1))) ∧
        y₁ (s (Fin.last (k + 1))) = fderiv ℝ C (x (s (Fin.last (k + 1)))) ∧
        y₂ (s (Fin.last (k + 1))) = 0 ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt y₁ (-fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p t) (y₁ t) (y₂ t) t)
            (x t)) t ∧
          HasDerivAt y₂ (-fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x t) q (y₁ t) (y₂ t) t)
            (p t)) t) := by rfl

@[simp, grind =] theorem isCase2GenCostateSol_iff {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)} {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)} :
    IsCase2GenCostateSol s C f f_x x p y₁ y₂ ↔
      AbsolutelyContinuousOnInterval y₁ (s 0) (s (Fin.last (k + 1))) ∧
        AbsolutelyContinuousOnInterval y₂ (s 0) (s (Fin.last (k + 1))) ∧
        y₁ (s (Fin.last (k + 1))) = fderiv ℝ C (x (s (Fin.last (k + 1)))) ∧
        y₂ (s (Fin.last (k + 1))) = 0 ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt y₁ (-fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p t) (y₁ t) (y₂ t) t)
            (x t)) t ∧
          HasDerivAt y₂ (-fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x t) q (y₁ t) (y₂ t) t)
            (p t)) t := Iff.rfl

end Case2Carriers

end Papers.arxiv_2011_10022
