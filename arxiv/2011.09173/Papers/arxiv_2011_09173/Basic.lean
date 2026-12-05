module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziliang Lyu, Xiangru Xu, Yiguang Hong,
   "Small-Gain Theorem for Safety Verification of Interconnected Systems", arXiv:2011.09173
   (v1), https://arxiv.org/abs/2011.09173v1, DOI:
   https://doi.org/10.1016/j.automatica.2022.110178. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.DiniComparison
public import Papers.arxiv_2011_09173.ComparisonFunctions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled Systems, Safety Sets, Dini Minima, and Comparison Foundations

Core foundations for the formalization of *Small-Gain Theorem for Safety Verification of
Interconnected Systems* (`arXiv:2011.09173v1`):

1. **Controlled ODE trajectories and input supremum norms**:
   `IsControlledODESolOn`, `IsBoundedInputOn`, `supNormOn`, `supNorm`, and canonical bridges to
   `ODE.IsGlobalODESolutionIci` and `ODE.IsGlobalForwardODESol`.
2. **Forward robust invariance and Input-to-State Safety (Definitions 1–2)**:
   `ForwardRobustInvariant`, `IsInvariantUnderInputOn`, `safetySet`, `InputToStateSafe`, and
   `IsISSfUnderAllInputs`.
3. **Nonsmooth minimum Dini calculus and comparison (Lemmas 1–2)**:
   `locallyLipschitz_min_prod`, `lowerRightDini_min_traj_eq`,
   `lowerRightDini_min_traj_of_hasFDerivAt`, and `dini_comparison_on_Ico`.
4. **Class-$\mathcal{KL}$ barrier comparison lemma**:
   `exists_classKL_of_barrier_decay` via explicit quadrature
   $\eta(r) = \int_r^1 (\min(s, -\alpha(-s)))^{-1}\,ds$.

## Source correspondence (`arXiv:2011.09173v1`,
`main-source-arxiv.tex`)

- Notations & Eq. (`eq:single-system`): `supNorm`, `IsBoundedInputOn`, `IsControlledODESolOn`.
- Definition 1 (`Forward Robust Invariance`): `ForwardRobustInvariant`, `IsInvariantUnderInputOn`.
- Definition 2 (`Input-to-State Safety`, Eq. `eq:ISSfset`): `safetySet`, `InputToStateSafe`,
  `IsISSfUnderAllInputs`.
- Definition 3 (`Dini Derivative`) & Lemma 1: `Real.upperRightDini`,
  `Real.lowerRightDini`, `locallyLipschitz_min_prod`, `lowerRightDini_min_traj_eq`,
  `lowerRightDini_min_traj_of_hasFDerivAt`.
- Lemma 2: `dini_comparison_on_Ico`.
- Cited comparison tool for Theorem 1(ii) (Sontag & Wang 1995 Lemma 2.14 / Khalil Lemma 4.4):
  `exists_classKL_of_barrier_decay`.

## Formalization notes

None in this module; see `Papers/arxiv_2011_09173/README.md#formalization-notes`.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2011_09173

/-! ## 1. Controlled ODE Trajectories and Input Supremum Norms -/

section ControlledODE

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` solves $\dot{x}(t) = f(x(t), u(t))$ on an interval `I : Set ℝ` with
initial state `x t₀ = x₀`. -/
@[expose] def IsControlledODESolOn (f : E → U → E) (u : ℝ → U) (t₀ : ℝ) (I : Set ℝ)
    (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x I ∧ x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (f (x t) (u t)) I t

/-- Definitional equality for `IsControlledODESolOn`. -/
theorem isControlledODESolOn_def (f : E → U → E) (u : ℝ → U) (t₀ : ℝ) (I : Set ℝ)
    (x₀ : E) (x : ℝ → E) :
    IsControlledODESolOn f u t₀ I x₀ x =
      (ContinuousOn x I ∧ x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (f (x t) (u t)) I t) := rfl

/-- Unfolding equivalence for `IsControlledODESolOn`. -/
@[simp, grind =]
theorem isControlledODESolOn_iff {f : E → U → E} {u : ℝ → U} {t₀ : ℝ} {I : Set ℝ}
    {x₀ : E} {x : ℝ → E} :
    IsControlledODESolOn f u t₀ I x₀ x ↔
      ContinuousOn x I ∧ x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (f (x t) (u t)) I t := Iff.rfl

/-- Restriction of a controlled ODE solution to a subinterval containing `t₀`. -/
theorem IsControlledODESolOn.mono {f : E → U → E} {u : ℝ → U} {t₀ : ℝ} {I J : Set ℝ}
    {x₀ : E} {x : ℝ → E} (hx : IsControlledODESolOn f u t₀ I x₀ x) (hJI : J ⊆ I) :
    IsControlledODESolOn f u t₀ J x₀ x :=
  ⟨hx.1.mono hJI, hx.2.1, fun t ht ↦ (hx.2.2 t (hJI ht)).mono hJI⟩

/-- Equivalence with `ODE.IsGlobalODESolutionIci` when `t₀ = 0` and `I = Ici 0`. -/
theorem isControlledODESolOn_ici_zero_iff {f : E → U → E} {u : ℝ → U} {x₀ : E} {x : ℝ → E} :
    IsControlledODESolOn f u 0 (Ici 0) x₀ x ↔
      ODE.IsGlobalODESolutionIci (fun t z ↦ f z (u t)) x₀ x := by
  rw [isControlledODESolOn_iff, ODE.isGlobalODESolutionIci_iff]

/-- Equivalence with `ODE.IsGlobalForwardODESol` for a constant input at `t₀ = 0`. -/
theorem isControlledODESolOn_const_ici_zero_iff {f : E → U → E} {u₀ : U} {x₀ : E} {x : ℝ → E} :
    IsControlledODESolOn f (fun _ ↦ u₀) 0 (Ici 0) x₀ x ↔
      ODE.IsGlobalForwardODESol (fun z ↦ f z u₀) univ x₀ x := by
  rw [isControlledODESolOn_ici_zero_iff, ← ODE.isGlobalForwardODESol_univ_iff]

end ControlledODE

section InputSupNorm

variable {U : Type*} [NormedAddCommGroup U]

/-- Boundedness of the input signal `t ↦ ‖u t‖` on a time set `I : Set ℝ`. -/
@[expose] def IsBoundedInputOn (I : Set ℝ) (u : ℝ → U) : Prop :=
  BddAbove ((fun t ↦ ‖u t‖) '' I)

/-- Definitional equality for `IsBoundedInputOn`. -/
theorem isBoundedInputOn_def (I : Set ℝ) (u : ℝ → U) :
    IsBoundedInputOn I u = BddAbove ((fun t ↦ ‖u t‖) '' I) := rfl

/-- Unfolding equivalence for `IsBoundedInputOn`. -/
@[simp, grind =]
theorem isBoundedInputOn_iff {I : Set ℝ} {u : ℝ → U} :
    IsBoundedInputOn I u ↔ BddAbove ((fun t ↦ ‖u t‖) '' I) := Iff.rfl

/-- Supremum norm of `u : ℝ → U` over `I : Set ℝ`. -/
@[expose] noncomputable def supNormOn (I : Set ℝ) (u : ℝ → U) : ℝ :=
  sSup ((fun t ↦ ‖u t‖) '' I)

/-- Definitional equality for `supNormOn`. -/
theorem supNormOn_def (I : Set ℝ) (u : ℝ → U) :
    supNormOn I u = sSup ((fun t ↦ ‖u t‖) '' I) := rfl

/-- Forward supremum norm `‖u‖ = sup_{t ≥ t₀} ‖u t‖`. -/
@[expose] noncomputable def supNorm (t₀ : ℝ) (u : ℝ → U) : ℝ :=
  supNormOn (Ici t₀) u

/-- Definitional equality for `supNorm`. -/
theorem supNorm_def (t₀ : ℝ) (u : ℝ → U) : supNorm t₀ u = supNormOn (Ici t₀) u := rfl

/-- Monotonicity of `IsBoundedInputOn` under subset inclusion. -/
theorem IsBoundedInputOn.mono {I J : Set ℝ} {u : ℝ → U} (hu : IsBoundedInputOn I u)
    (hJI : J ⊆ I) : IsBoundedInputOn J u :=
  BddAbove.mono (Set.image_mono hJI) hu

/-- Constant inputs are bounded on every time set. -/
theorem isBoundedInputOn_const (I : Set ℝ) (u₀ : U) : IsBoundedInputOn I (fun _ ↦ u₀) :=
  ⟨‖u₀‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩

/-- Pointwise bound `‖u t‖ ≤ supNormOn I u` when `t ∈ I` and `u` is bounded on `I`. -/
theorem norm_le_supNormOn {I : Set ℝ} {u : ℝ → U} (hu : IsBoundedInputOn I u) {t : ℝ}
    (ht : t ∈ I) : ‖u t‖ ≤ supNormOn I u :=
  le_csSup hu (Set.mem_image_of_mem _ ht)

/-- Pointwise bound `‖u t‖ ≤ supNorm t₀ u` for `t₀ ≤ t` under boundedness on `[t₀, ∞)`. -/
theorem norm_le_supNorm {t₀ t : ℝ} {u : ℝ → U} (hu : IsBoundedInputOn (Ici t₀) u)
    (ht : t₀ ≤ t) : ‖u t‖ ≤ supNorm t₀ u :=
  norm_le_supNormOn hu ht

/-- Nonnegativity of `supNormOn` on any nonempty interval. -/
theorem supNormOn_nonneg {I : Set ℝ} (hI : I.Nonempty) (u : ℝ → U) : 0 ≤ supNormOn I u := by
  by_cases hb : IsBoundedInputOn I u
  · obtain ⟨t, ht⟩ := hI
    exact (norm_nonneg (u t)).trans (norm_le_supNormOn hb ht)
  · simp [supNormOn_def, Real.sSup_of_not_bddAbove hb]

/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg (t₀ : ℝ) (u : ℝ → U) : 0 ≤ supNorm t₀ u :=
  supNormOn_nonneg ⟨t₀, le_rfl⟩ u

/-- `supNormOn` of a constant input on a nonempty interval equals its norm. -/
@[simp] theorem supNormOn_const {I : Set ℝ} (hI : I.Nonempty) (u₀ : U) :
    supNormOn I (fun _ ↦ u₀) = ‖u₀‖ := by
  refine le_antisymm ?_ (norm_le_supNormOn (isBoundedInputOn_const I u₀) hI.some_mem)
  exact csSup_le (hI.image _) (by rintro _ ⟨_, _, rfl⟩; exact le_rfl)

/-- `supNorm` of the zero input vanishes. -/
@[simp] theorem supNorm_zero (t₀ : ℝ) : supNorm t₀ (fun _ : ℝ ↦ (0 : U)) = 0 := by
  simp [supNorm_def]

/-- Upper bound for `supNorm` from a uniform pointwise norm bound on `[t₀, ∞)`. -/
theorem supNorm_le_of_forall_le {t₀ C : ℝ} {u : ℝ → U} (hu : ∀ t ≥ t₀, ‖u t‖ ≤ C) :
    supNorm t₀ u ≤ C :=
  csSup_le (Set.Nonempty.image _ ⟨t₀, le_rfl⟩)
    (by rintro _ ⟨t, ht, rfl⟩; exact hu t ht)

end InputSupNorm

/-! ## 2. Forward Robust Invariance and Input-to-State Safety (Definitions 1–2) -/

section SafetySets

variable {E : Type*}

/-- Zero-superlevel thickened safety set $\mathcal{S}_c = \{x \mid h(x) + c \ge 0\}$. -/
@[expose] def safetySet (h : E → ℝ) (c : ℝ) : Set E :=
  {x | 0 ≤ h x + c}

/-- Definitional equality for `safetySet`. -/
theorem safetySet_def (h : E → ℝ) (c : ℝ) : safetySet h c = {x | 0 ≤ h x + c} := rfl

/-- Membership characterization of `safetySet`. -/
@[simp, grind =]
theorem mem_safetySet_iff {h : E → ℝ} {c : ℝ} {x : E} : x ∈ safetySet h c ↔ 0 ≤ h x + c :=
  Iff.rfl

/-- Exact bridge to `ODE.barrierSafeSet` via `-h - c`. -/
theorem safetySet_eq_barrierSafeSet (h : E → ℝ) (c : ℝ) :
    safetySet h c = ODE.barrierSafeSet (fun (_ : Unit) x ↦ -h x - c) Empty.elim := by
  ext x; simp only [mem_safetySet_iff, ODE.mem_barrierSafeSet_iff]
  constructor
  · intro hx; exact ⟨fun _ ↦ by linarith, fun j ↦ j.elim⟩
  · intro ⟨h1, _⟩; linarith [h1 ()]

end SafetySets

section SafetyDefinitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 1 (Forward Robust Invariance)**: `S` is forward robustly invariant for `f` from
`t₀` if for every `x₀ ∈ S`, there exist an input `u` and a controlled trajectory `x` on `[t₀, ∞)`
starting at `x₀` that remains in `S` for all `t ≥ t₀`. -/
@[expose] def ForwardRobustInvariant (f : E → U → E) (t₀ : ℝ) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∃ (u : ℝ → U) (x : ℝ → E),
    IsControlledODESolOn f u t₀ (Ici t₀) x₀ x ∧ ∀ t ≥ t₀, x t ∈ S

/-- Definitional equality for `ForwardRobustInvariant`. -/
theorem forwardRobustInvariant_def (f : E → U → E) (t₀ : ℝ) (S : Set E) :
    ForwardRobustInvariant f t₀ S =
      (∀ x₀ ∈ S, ∃ (u : ℝ → U) (x : ℝ → E),
        IsControlledODESolOn f u t₀ (Ici t₀) x₀ x ∧ ∀ t ≥ t₀, x t ∈ S) := rfl

/-- Unfolding equivalence for `ForwardRobustInvariant`. -/
@[simp, grind =]
theorem forwardRobustInvariant_iff {f : E → U → E} {t₀ : ℝ} {S : Set E} :
    ForwardRobustInvariant f t₀ S ↔
      ∀ x₀ ∈ S, ∃ (u : ℝ → U) (x : ℝ → E),
        IsControlledODESolOn f u t₀ (Ici t₀) x₀ x ∧ ∀ t ≥ t₀, x t ∈ S := Iff.rfl

/-- Fixed-input forward invariance of `S` on an interval `I` starting at `t₀`: every controlled
solution `x` starting in `S` under `u` stays in `S` throughout `I`. -/
@[expose] def IsInvariantUnderInputOn (f : E → U → E) (u : ℝ → U) (t₀ : ℝ) (I : Set ℝ)
    (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → E, IsControlledODESolOn f u t₀ I x₀ x → ∀ t ∈ I, x t ∈ S

/-- Definitional equality for `IsInvariantUnderInputOn`. -/
theorem isInvariantUnderInputOn_def (f : E → U → E) (u : ℝ → U) (t₀ : ℝ) (I : Set ℝ)
    (S : Set E) :
    IsInvariantUnderInputOn f u t₀ I S =
      (∀ x₀ ∈ S, ∀ x : ℝ → E, IsControlledODESolOn f u t₀ I x₀ x → ∀ t ∈ I, x t ∈ S) := rfl

/-- Unfolding equivalence for `IsInvariantUnderInputOn`. -/
@[simp, grind =]
theorem isInvariantUnderInputOn_iff {f : E → U → E} {u : ℝ → U} {t₀ : ℝ} {I : Set ℝ}
    {S : Set E} :
    IsInvariantUnderInputOn f u t₀ I S ↔
      ∀ x₀ ∈ S, ∀ x : ℝ → E, IsControlledODESolOn f u t₀ I x₀ x → ∀ t ∈ I, x t ∈ S := Iff.rfl

/-- **Definition 2 (Input-to-State Safety)**: system `f` is ISSf on the family
`safetySet h (γ (supNorm t₀ u))` with `C^1` barrier `h` and class-`K_∞` gain `γ` if each such set
is forward robustly invariant. -/
@[expose] def InputToStateSafe [NormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (γ : ℝ → ℝ)
    (t₀ : ℝ) : Prop :=
  ODE.IsClassKInf γ ∧ ContDiff ℝ 1 h ∧
    ∀ u : ℝ → U, IsBoundedInputOn (Ici t₀) u →
      ForwardRobustInvariant f t₀ (safetySet h (γ (supNorm t₀ u)))

/-- Definitional equality for `InputToStateSafe`. -/
theorem inputToStateSafe_def [NormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (γ : ℝ → ℝ)
    (t₀ : ℝ) :
    InputToStateSafe f h γ t₀ =
      (ODE.IsClassKInf γ ∧ ContDiff ℝ 1 h ∧
        ∀ u : ℝ → U, IsBoundedInputOn (Ici t₀) u →
          ForwardRobustInvariant f t₀ (safetySet h (γ (supNorm t₀ u)))) := rfl

/-- Universal-input ISSf invariance: for every bounded input `u`, every trajectory starting in
`safetySet h (γ (supNorm t₀ u))` stays inside it on `[t₀, ∞)`. -/
@[expose] def IsISSfUnderAllInputs [NormedAddCommGroup U] (f : E → U → E) (h : E → ℝ)
    (γ : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ODE.IsClassK γ ∧ ContDiff ℝ 1 h ∧
    ∀ u : ℝ → U, IsBoundedInputOn (Ici t₀) u →
      IsInvariantUnderInputOn f u t₀ (Ici t₀) (safetySet h (γ (supNorm t₀ u)))

/-- Definitional equality for `IsISSfUnderAllInputs`. -/
theorem isISSfUnderAllInputs_def [NormedAddCommGroup U] (f : E → U → E) (h : E → ℝ)
    (γ : ℝ → ℝ) (t₀ : ℝ) :
    IsISSfUnderAllInputs f h γ t₀ =
      (ODE.IsClassK γ ∧ ContDiff ℝ 1 h ∧
        ∀ u : ℝ → U, IsBoundedInputOn (Ici t₀) u →
          IsInvariantUnderInputOn f u t₀ (Ici t₀) (safetySet h (γ (supNorm t₀ u)))) := rfl

end SafetyDefinitions

/-! ## 3. Dini Calculus for Pointwise Minima and Comparison Principle (Lemmas 1–2) -/

section DiniLemmas

/-- **Lemma 1 (Local Lipschitzness of Pointwise Minimum)**: if `h₁ : E₁ → ℝ` and `h₂ : E₂ → ℝ` are
locally Lipschitz, then `(x₁, x₂) ↦ min (h₁ x₁) (h₂ x₂)` is locally Lipschitz on `E₁ × E₂`. -/
theorem locallyLipschitz_min_prod {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} (hh₁ : LocallyLipschitz h₁) (hh₂ : LocallyLipschitz h₂) :
    LocallyLipschitz (fun x : E₁ × E₂ ↦ min (h₁ x.1) (h₂ x.2)) := by
  intro ⟨x₁, x₂⟩
  obtain ⟨K₁, U₁, hU₁, hLip₁⟩ := hh₁ x₁
  obtain ⟨K₂, U₂, hU₂, hLip₂⟩ := hh₂ x₂
  let K : ℝ≥0 := max K₁ K₂
  refine ⟨K, U₁ ×ˢ U₂, prod_mem_nhds hU₁ hU₂,
    fun a ha b hb ↦ ?_⟩
  have hd₁ : dist (h₁ a.1) (h₁ b.1) ≤ (K : ℝ) * dist a b := by
    have h := hLip₁.dist_le_mul a.1 ha.1 b.1 hb.1
    exact h.trans (mul_le_mul (by exact_mod_cast le_max_left K₁ K₂)
      (le_max_left _ _) dist_nonneg (by positivity))
  have hd₂ : dist (h₂ a.2) (h₂ b.2) ≤ (K : ℝ) * dist a b := by
    have h := hLip₂.dist_le_mul a.2 ha.2 b.2 hb.2
    exact h.trans (mul_le_mul (by exact_mod_cast le_max_right K₁ K₂)
      (le_max_right _ _) dist_nonneg (by positivity))
  have hdist : dist (min (h₁ a.1) (h₂ a.2)) (min (h₁ b.1) (h₂ b.2)) ≤ (K : ℝ) * dist a b := by
    rw [Real.dist_eq] at hd₁ hd₂ ⊢
    have h1 := abs_le.mp hd₁
    have h2 := abs_le.mp hd₂
    have hup : min (h₁ a.1) (h₂ a.2) ≤ min (h₁ b.1) (h₂ b.2) + (K : ℝ) * dist a b := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith [h1.2]) (by linarith [h2.2])
    have hlo : min (h₁ b.1) (h₂ b.2) ≤ min (h₁ a.1) (h₂ a.2) + (K : ℝ) * dist a b := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith [h1.1]) (by linarith [h2.1])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using ENNReal.ofReal_le_ofReal hdist

/-- **Lemma 1 (Trajectory Dini Formula, Lipschitz Form)**: along trajectories `x₁, x₂` continuous
within `Ici t` at `t` with locally Lipschitz `h₁, h₂`, `Real.lowerRightDini` of
`s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))` satisfies the three-branch minimum formula. -/
theorem lowerRightDini_min_traj_eq {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ} (hh₁ : LocallyLipschitz h₁) (hh₂ : LocallyLipschitz h₂)
    {x₁ : ℝ → E₁} {x₂ : ℝ → E₂} {t : ℝ}
    (hx₁ : ContinuousWithinAt x₁ (Ici t) t) (hx₂ : ContinuousWithinAt x₂ (Ici t) t) :
    (h₁ (x₁ t) < h₂ (x₂ t) →
      Real.lowerRightDini (fun s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))) t =
        Real.lowerRightDini (h₁ ∘ x₁) t) ∧
    (h₂ (x₂ t) < h₁ (x₁ t) →
      Real.lowerRightDini (fun s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))) t =
        Real.lowerRightDini (h₂ ∘ x₂) t) ∧
    (h₁ (x₁ t) = h₂ (x₂ t) →
      Real.lowerRightDini (fun s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))) t =
        min (Real.lowerRightDini (h₁ ∘ x₁) t) (Real.lowerRightDini (h₂ ∘ x₂) t)) :=
  Real.lowerRightDini_min_eq
    (hh₁.continuous.continuousAt.comp_continuousWithinAt hx₁)
    (hh₂.continuous.continuousAt.comp_continuousWithinAt hx₂)

/-- **Lemma 1 (Trajectory Dini Formula, Differentiable Form)**: when `h₁, h₂` are Fréchet
differentiable at `x₁ t`, `x₂ t` and `x₁, x₂` have right derivatives `v₁, v₂` within `Ici t` at
`t`, `Real.lowerRightDini` of `s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))` matches `∇hᵢ(xᵢ t) · vᵢ` and
their minimum. -/
theorem lowerRightDini_min_traj_of_hasFDerivAt {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {h₁ : E₁ → ℝ} {h₂ : E₂ → ℝ}
    {x₁ : ℝ → E₁} {x₂ : ℝ → E₂} {v₁ : E₁} {v₂ : E₂} {t : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ (x₁ t)) (hh₂ : DifferentiableAt ℝ h₂ (x₂ t))
    (hx₁ : HasDerivWithinAt x₁ v₁ (Ici t) t) (hx₂ : HasDerivWithinAt x₂ v₂ (Ici t) t) :
    (h₁ (x₁ t) < h₂ (x₂ t) →
      Real.lowerRightDini (fun s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))) t =
        (fderiv ℝ h₁ (x₁ t) v₁ : ℝ)) ∧
    (h₂ (x₂ t) < h₁ (x₁ t) →
      Real.lowerRightDini (fun s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))) t =
        (fderiv ℝ h₂ (x₂ t) v₂ : ℝ)) ∧
    (h₁ (x₁ t) = h₂ (x₂ t) →
      Real.lowerRightDini (fun s ↦ min (h₁ (x₁ s)) (h₂ (x₂ s))) t =
        ((min (fderiv ℝ h₁ (x₁ t) v₁) (fderiv ℝ h₂ (x₂ t) v₂) : ℝ) : EReal)) :=
  Real.lowerRightDini_min_of_hasDerivWithinAt
    (hh₁.hasFDerivAt.comp_hasDerivWithinAt t hx₁)
    (hh₂.hasFDerivAt.comp_hasDerivWithinAt t hx₂)

/-- **Lemma 2 (Scalar Comparison Principle)**: if `F : ℝ → ℝ` is locally Lipschitz, `x` solves
`x'(t) = F (x t)` on `[t₀, T)`, and continuous `y` satisfies `F (y t) ≤ D_+ y(t)` on `[t₀, T)` with
`x t₀ ≤ y t₀`, then `x t ≤ y t` for all `t ∈ [t₀, T)`. -/
theorem dini_comparison_on_Ico {F : ℝ → ℝ} {t₀ T : ℝ} {x y : ℝ → ℝ}
    (hF : LocallyLipschitz F) (ht₀T : t₀ ≤ T) (hx_cont : ContinuousOn x (Ico t₀ T))
    (hy_cont : ContinuousOn y (Ico t₀ T)) (hinit : x t₀ ≤ y t₀)
    (hx_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt x (F (x t)) (Ico t₀ T) t)
    (hy_dini : ∀ t ∈ Ico t₀ T, (F (y t) : EReal) ≤ Real.lowerRightDini y t) :
    ∀ t ∈ Ico t₀ T, x t ≤ y t :=
  ODE.le_of_lowerRightDini_ge_of_hasDerivWithinAt hF ht₀T hx_cont hy_cont hinit hx_deriv hy_dini

end DiniLemmas

/-! ## 4. Class-$\mathcal{KL}$ Barrier Comparison via Quadrature -/

section ClassKLComparison

private lemma classK_min_id {α : ℝ → ℝ} (hα : IsExtendedClassK α) :
    ODE.IsClassK (fun s ↦ min s (-α (-s))) := by
  have hneg : IsExtendedClassK (fun r ↦ -α (-r)) := hα.neg_conj
  refine ⟨(continuous_id.min hneg.continuous).continuousOn, by simp [hα.map_zero],
    fun a ha b hb hab ↦ ?_⟩
  dsimp only
  rcases le_or_gt a (-α (-a)) with ha1 | ha1 <;> rcases le_or_gt b (-α (-b)) with hb1 | hb1
  · rwa [min_eq_left ha1, min_eq_left hb1]
  · rw [min_eq_left ha1, min_eq_right hb1.le]; exact ha1.trans_lt (hneg.strictMono hab)
  · rw [min_eq_right ha1.le, min_eq_left hb1]; exact lt_of_le_of_lt ha1.le hab
  · rw [min_eq_right ha1.le, min_eq_right hb1.le]; exact hneg.strictMono hab

private noncomputable def etaQuad (α₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..Real.exp u, (α₁ s)⁻¹

private lemma mem_uIcc_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ uIcc a b) :
    0 < s := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hs; exact ha.trans_le hs.1
  · rw [uIcc_of_ge h] at hs; exact hb.trans_le hs.1

private lemma integrable_inv_on_Icc {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s ↦ (α₁ s)⁻¹) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.inv₀
    (hα₁.continuousOn.mono fun s hs ↦ (mem_uIcc_pos ha hb hs).le)
    fun s hs ↦ (hα₁.pos (mem_uIcc_pos ha hb hs)).ne'

private lemma etaQuad_strictMono {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁) :
    StrictMono (etaQuad α₁) := fun a b hab ↦ by
  have hea : 0 < Real.exp a := Real.exp_pos a
  have heb : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (integrable_inv_on_Icc hα₁ one_pos hea)
    (integrable_inv_on_Icc hα₁ hea (hea.trans heb))
  rw [etaQuad, etaQuad, ← hadj, lt_add_iff_pos_right]
  refine intervalIntegral.integral_pos heb ?_ (fun s hs ↦ ?_)
    ⟨Real.exp a, left_mem_Icc.mpr heb.le, inv_pos.mpr (hα₁.pos hea)⟩
  · refine ContinuousOn.inv₀ (hα₁.continuousOn.mono fun s hs ↦ (hea.trans_le hs.1).le)
      fun s hs ↦ (hα₁.pos (hea.trans_le hs.1)).ne'
  · exact (inv_pos.mpr (hα₁.pos (hea.trans hs.1))).le

private lemma hasDerivAt_etaQuad_aux {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    HasDerivAt (fun r ↦ ∫ s in (1 : ℝ)..r, (α₁ s)⁻¹) (α₁ r₀)⁻¹ r₀ := by
  let a : ℝ := r₀ / 2
  have ha : 0 < a := half_pos hr₀
  have ha_lt : a < r₀ := by dsimp [a]; linarith
  let fExt : ℝ → ℝ := fun s ↦ (α₁ (max s a))⁻¹
  have hfExt_cont : Continuous fExt := by
    refine Continuous.inv₀ ?_ fun s ↦ (hα₁.pos (ha.trans_le (le_max_right s a))).ne'
    have hcomp : Continuous (fun s : ℝ ↦ max s a) := continuous_id.max continuous_const
    exact hα₁.continuousOn.comp_continuous hcomp fun s ↦ ha.le.trans (le_max_right s a)
  have hfExt_deriv : HasDerivAt (fun r ↦ ∫ s in a..r, fExt s) (fExt r₀) r₀ :=
    intervalIntegral.integral_hasDerivAt_right (hfExt_cont.intervalIntegrable a r₀)
      (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
  have hfExt_eq : fExt r₀ = (α₁ r₀)⁻¹ := by
    dsimp [fExt]; rw [max_eq_left ha_lt.le]
  rw [hfExt_eq] at hfExt_deriv
  let C : ℝ := ∫ s in (1 : ℝ)..a, (α₁ s)⁻¹
  have hshift := hfExt_deriv.const_add C
  refine hshift.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ha_lt] with r (hr : a < r)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (integrable_inv_on_Icc hα₁ one_pos ha) (integrable_inv_on_Icc hα₁ ha (ha.trans hr))
  have hcongr : ∫ s in a..r, fExt s = ∫ s in a..r, (α₁ s)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.le] at hs
    dsimp [fExt]; rw [max_eq_left hs.1]
  rw [← hcongr] at hadj; exact hadj.symm

private lemma hasDerivAt_etaQuad {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁) (u : ℝ) :
    HasDerivAt (etaQuad α₁) ((α₁ (Real.exp u))⁻¹ * Real.exp u) u :=
  (hasDerivAt_etaQuad_aux hα₁ (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)

private lemma isExtendedClassKInf_etaQuad {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁)
    (hα₁_le : ∀ s, 0 ≤ s → α₁ s ≤ s) :
    IsExtendedClassKInf (etaQuad α₁) := by
  have hcont : Continuous (etaQuad α₁) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_etaQuad hα₁ u).continuousAt
  have h0 : etaQuad α₁ 0 = 0 := by simp [etaQuad]
  have htop : Tendsto (etaQuad α₁) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ ?_)
      tendsto_id
    have h1eu : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu
    have h0_not : (0 : ℝ) ∉ uIcc 1 (Real.exp u) := fun h ↦ by
      rw [uIcc_of_le h1eu] at h; linarith [h.1]
    have hle : ∫ s in (1 : ℝ)..Real.exp u, s⁻¹ ≤ etaQuad α₁ u := by
      refine intervalIntegral.integral_mono_on h1eu
        (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id
          fun s hs ↦ (zero_lt_one.trans_le (uIcc_of_le h1eu ▸ hs).1).ne'))
        (integrable_inv_on_Icc hα₁ one_pos (Real.exp_pos u)) fun s hs ↦ ?_
      have hs0 : 0 < s := zero_lt_one.trans_le hs.1
      exact inv_anti₀ (hα₁.pos hs0) (hα₁_le s hs0.le)
    simpa [integral_inv h0_not, Real.log_exp] using hle
  have hbot : Tendsto (etaQuad α₁) atBot atBot := by
    refine tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono fun u hu ↦ ?_)
      tendsto_id
    have heu1 : Real.exp u ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr hu
    have heu_pos : 0 < Real.exp u := Real.exp_pos u
    have h0_not : (0 : ℝ) ∉ uIcc (Real.exp u) 1 := fun h ↦ by
      rw [uIcc_of_le heu1] at h; linarith [h.1]
    have hle : ∫ s in Real.exp u..1, s⁻¹ ≤ ∫ s in Real.exp u..1, (α₁ s)⁻¹ := by
      refine intervalIntegral.integral_mono_on heu1
        (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id
          fun s hs ↦ (heu_pos.trans_le (uIcc_of_le heu1 ▸ hs).1).ne'))
        (integrable_inv_on_Icc hα₁ heu_pos one_pos) fun s hs ↦ ?_
      have hs0 : 0 < s := heu_pos.trans_le hs.1
      exact inv_anti₀ (hα₁.pos hs0) (hα₁_le s hs0.le)
    rw [integral_inv h0_not, one_div, Real.log_inv, Real.log_exp,
      intervalIntegral.integral_symm (1 : ℝ) (Real.exp u)] at hle
    exact (le_neg.mp hle).trans_eq (neg_neg u)
  exact ⟨⟨hcont, h0, etaQuad_strictMono hα₁⟩, htop, hbot⟩

private lemma exists_first_le_and_gt_on_Icc {V : ℝ → ℝ} {t₀ t c : ℝ}
    (hV : ContinuousOn V (Icc t₀ t)) (hVt : c < V t) :
    (∀ s ∈ Icc t₀ t, c < V s) ∨
      ∃ t₁ ∈ Ico t₀ t, V t₁ ≤ c ∧ ∀ s ∈ Ioc t₁ t, c < V s := by
  by_cases hA : ({s ∈ Icc t₀ t | V s ≤ c}).Nonempty
  · right
    let A : Set ℝ := {s ∈ Icc t₀ t | V s ≤ c}
    let t₁ : ℝ := sSup A
    have hA_closed : IsClosed A := hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
    have ht₁_mem : t₁ ∈ A := hA_closed.csSup_mem hA hA_bdd
    have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by linarith [h ▸ ht₁_mem.2]
    refine ⟨t₁, ⟨ht₁_mem.1.1, ht₁_lt⟩, ht₁_mem.2, fun s hs ↦ ?_⟩
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (le_csSup hA_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hnot⟩) hs.1
  · left; intro s hs
    by_contra hnot; push Not at hnot
    exact hA ⟨s, hs, hnot⟩

private lemma antitone_etaQuad_log_add {α α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁)
    (hα₁_le_neg : ∀ s, 0 ≤ s → α₁ s ≤ -α (-s)) {t₀ T s₀ t c : ℝ}
    (hs₀t : s₀ ≤ t) (htT : t < T) (hIcc_sub : Icc s₀ t ⊆ Ico t₀ T)
    {V : ℝ → ℝ} (hV_Icc : ContinuousOn V (Icc s₀ t))
    (hV_gt : ∀ τ ∈ Icc s₀ t, c < V τ) (hc : 0 ≤ c)
    (hV_dec : ∀ τ ∈ Ico t₀ T, c < V τ →
      ∃ d : ℝ, HasDerivWithinAt V d (Ico t₀ T) τ ∧ d ≤ α (-V τ)) :
    etaQuad α₁ (Real.log (V t)) + (t - t₀) ≤
      etaQuad α₁ (Real.log (V s₀)) + (s₀ - t₀) := by
  let W : ℝ → ℝ := fun τ ↦ etaQuad α₁ (Real.log (V τ)) + (τ - t₀)
  have hη_cont : Continuous (etaQuad α₁) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_etaQuad hα₁ u).continuousAt
  have hW_cont : ContinuousOn W (Icc s₀ t) :=
    (hη_cont.continuousOn.comp
      (ContinuousOn.log hV_Icc fun τ hτ ↦ (hc.trans_lt (hV_gt τ hτ)).ne')
      (mapsTo_univ _ _)).add (continuousOn_id.sub continuousOn_const)
  have hW_anti : AntitoneOn W (Icc s₀ t) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc s₀ t)
      hW_cont (countable_singleton t) fun τ hτ ↦ ?_
    have hτ_ico : τ ∈ Ico s₀ t := ⟨hτ.1.1, lt_of_le_of_ne hτ.1.2 (by simpa using hτ.2)⟩
    have hτ_gt : c < V τ := hV_gt τ (Ico_subset_Icc_self hτ_ico)
    have hVτ_pos : 0 < V τ := hc.trans_lt hτ_gt
    have hτ_IcoT : τ ∈ Ico t₀ T := hIcc_sub (Ico_subset_Icc_self hτ_ico)
    obtain ⟨d, hd, hdle⟩ := hV_dec τ hτ_IcoT hτ_gt
    have hd_Ici : HasDerivWithinAt V d (Ici τ) τ :=
      (hd.mono (Ico_subset_Ico_left hτ_IcoT.1)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici τ) (Iio_mem_nhds (hτ_ico.2.trans htT)))
          fun _ hs ↦ ⟨hs.1, hs.2⟩)
    have hlog_deriv : HasDerivAt (fun r ↦ etaQuad α₁ (Real.log r))
        ((α₁ (V τ))⁻¹ * V τ * (V τ)⁻¹) (V τ) := by
      have h1 := (hasDerivAt_etaQuad hα₁ (Real.log (V τ))).comp (V τ)
        (Real.hasDerivAt_log hVτ_pos.ne')
      change HasDerivAt (fun r ↦ etaQuad α₁ (Real.log r))
        ((α₁ (Real.exp (Real.log (V τ))))⁻¹ * Real.exp (Real.log (V τ)) * (V τ)⁻¹)
        (V τ) at h1
      simpa only [Real.exp_log hVτ_pos] using h1
    have hW_deriv : HasDerivWithinAt W
        ((α₁ (V τ))⁻¹ * V τ * (V τ)⁻¹ * d + 1) (Ici τ) τ :=
      (hlog_deriv.comp_hasDerivWithinAt τ hd_Ici).add
        ((hasDerivAt_id τ).sub_const t₀).hasDerivWithinAt
    have hdini_eq := (Real.hasDerivWithinAt_Ioi_iff_dini.mp
      (hW_deriv.mono Ioi_subset_Ici_self)).2
    rw [hdini_eq, EReal.coe_nonpos]
    have hα₁_pos : 0 < α₁ (V τ) := hα₁.pos hVτ_pos
    have hd_le_neg : d ≤ -α₁ (V τ) := hdle.trans (by linarith [hα₁_le_neg (V τ) hVτ_pos.le])
    have hcoef : (α₁ (V τ))⁻¹ * V τ * (V τ)⁻¹ = (α₁ (V τ))⁻¹ := by
      field_simp [hVτ_pos.ne']
    rw [hcoef]
    nlinarith [mul_le_mul_of_nonneg_left hd_le_neg (inv_pos.mpr hα₁_pos).le,
      mul_inv_cancel₀ hα₁_pos.ne']
  exact hW_anti (left_mem_Icc.mpr hs₀t) (right_mem_Icc.mpr hs₀t) hs₀t

/-- **Class-$\mathcal{KL}$ Barrier Comparison Lemma** (Khalil Lemma 4.4 / Sontag–Wang Lemma 2.14):
for any extended class-$\mathcal{K}$ function `α`, there exists a class-$\mathcal{KL}$ function `β`
such that any nonnegative continuous function `V` on `[t₀, T)` satisfying `V'(t) ≤ α(-V(t))`
whenever `V(t) > c` (for `c ≥ 0`) satisfies `V(t) ≤ max (β (V t₀) (t - t₀)) c` (and in
particular `V(t) ≤ β (V t₀) (t - t₀) + c`) for all `t ∈ [t₀, T)`. -/
theorem exists_classKL_of_barrier_decay {α : ℝ → ℝ} (hα : IsExtendedClassK α) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ {t₀ T : ℝ} {V : ℝ → ℝ} {c : ℝ}, t₀ ≤ T → 0 ≤ c → ContinuousOn V (Ico t₀ T) →
        (∀ t ∈ Ico t₀ T, 0 ≤ V t) →
        (∀ t ∈ Ico t₀ T, c < V t →
          ∃ d : ℝ, HasDerivWithinAt V d (Ico t₀ T) t ∧ d ≤ α (-V t)) →
        ∀ t ∈ Ico t₀ T, V t ≤ max (β (V t₀) (t - t₀)) c := by
  let α₁ : ℝ → ℝ := fun s ↦ min s (-α (-s))
  have hα₁ : ODE.IsClassK α₁ := classK_min_id hα
  have hα₁_le : ∀ s, 0 ≤ s → α₁ s ≤ s := fun s _ ↦ min_le_left s _
  have hα₁_le_neg : ∀ s, 0 ≤ s → α₁ s ≤ -α (-s) := fun s _ ↦ min_le_right s _
  have hη : IsExtendedClassKInf (etaQuad α₁) := isExtendedClassKInf_etaQuad hα₁ hα₁_le
  let invEta : ℝ → ℝ := fun y ↦ Real.exp (hη.orderIso.symm y)
  have hinvEta_cont : Continuous invEta :=
    Real.continuous_exp.comp hη.homeomorph.continuous_symm
  have hinvEta_strictMono : StrictMono invEta :=
    Real.exp_strictMono.comp hη.orderIso.symm.strictMono
  have hinvEta_bot : Tendsto invEta atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hη.symm_isExtendedClassKInf.tendsto_atBot
  let β : ℝ → ℝ → ℝ := fun r t ↦ if r ≤ 0 then 0 else invEta (etaQuad α₁ (Real.log r) - t)
  have hβ_pos : ∀ r > 0, ∀ t : ℝ, β r t = invEta (etaQuad α₁ (Real.log r) - t) :=
    fun r hr t ↦ by dsimp [β]; exact ite_eq_right_iff.mpr fun h ↦ absurd hr h.not_gt
  have hβ_zero : ∀ t : ℝ, β 0 t = 0 := fun t ↦ by dsimp [β]; simp
  have hβ_classKL : ODE.IsClassKL β := by
    refine ⟨fun t _ ↦ ⟨?_, hβ_zero t, fun a ha b hb hab ↦ ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
    · rw [Metric.continuousOn_iff]
      intro r hr ε hε
      rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
      · obtain ⟨B, hB⟩ := (hinvEta_bot.eventually (Iio_mem_nhds hε)).exists_forall_of_atBot
        obtain ⟨M, hM⟩ := (hη.tendsto_atBot.eventually_le_atBot (B - 1 + t)).exists_forall_of_atBot
        refine ⟨Real.exp M, Real.exp_pos M, fun s hs hdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.mp hs)] at hdist
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
        · simpa [hβ_zero t, Real.dist_eq] using hε
        · have hlog : Real.log s < M := (Real.log_lt_iff_lt_exp hs_pos).mpr hdist
          have hval_lt : β s t < ε := by
            rw [hβ_pos s hs_pos t]; exact hB _ (by linarith [hM (Real.log s) hlog.le])
          have hval_pos : 0 < β s t := by rw [hβ_pos s hs_pos t]; exact Real.exp_pos _
          rw [hβ_zero t, Real.dist_eq, sub_zero, abs_of_pos hval_pos]; exact hval_lt
      · have hcont_pos : ContinuousAt (fun y ↦ invEta (etaQuad α₁ (Real.log y) - t)) r :=
          hinvEta_cont.continuousAt.comp
            ((hη.isExtendedClassK.continuous.continuousAt.comp
              (Real.continuousAt_log hr_pos.ne')).sub continuousAt_const)
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_pos ε hε
        refine ⟨min δ (r / 2), lt_min hδ (half_pos hr_pos), fun s _ hdist ↦ ?_⟩
        have hs_pos : 0 < s := by
          have := (abs_lt.mp (Real.dist_eq s r ▸ hdist.trans_le (min_le_right _ _))).1
          linarith
        rw [hβ_pos s hs_pos t, hβ_pos r hr_pos t]
        exact hball (hdist.trans_le (min_le_left _ _))
    · rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | ha_pos
      · have hb_pos : 0 < b := hab
        dsimp only; rw [hβ_zero t, hβ_pos b hb_pos t]; exact Real.exp_pos _
      · have hb_pos : 0 < b := ha_pos.trans hab
        dsimp only; rw [hβ_pos a ha_pos t, hβ_pos b hb_pos t]
        exact hinvEta_strictMono (sub_lt_sub_right
          (hη.isExtendedClassK.strictMono (Real.log_lt_log ha_pos hab)) t)
    · intro t₁ _ t₂ _ ht₁₂
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · dsimp only; simp [hβ_zero]
      · dsimp only; rw [hβ_pos r hr_pos t₁, hβ_pos r hr_pos t₂]
        exact hinvEta_strictMono.monotone (sub_le_sub_left ht₁₂ _)
    · rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [hβ_zero]
      · have heq : (fun t ↦ β r t) = fun t ↦ invEta (etaQuad α₁ (Real.log r) - t) :=
          funext (hβ_pos r hr_pos)
        rw [heq]
        exact hinvEta_bot.comp
          (tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr
            ⟨etaQuad α₁ (Real.log r) - B, fun t ht ↦ by linarith⟩)
  refine ⟨β, hβ_classKL, fun {t₀ T V c} _ hc hV_cont _ hV_dec t ht ↦ ?_⟩
  rcases le_or_gt (V t) c with hle | hgt
  · exact hle.trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    have hIcc_sub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
    have hV_Icc : ContinuousOn V (Icc t₀ t) := hV_cont.mono hIcc_sub
    have h_all_gt : ∀ s ∈ Icc t₀ t, c < V s := by
      rcases exists_first_le_and_gt_on_Icc hV_Icc hgt with h_all | ⟨t₁, ht₁, ht₁_le, ht₁_gt⟩
      · exact h_all
      · exfalso
        have h_mono : ∀ s₀ ∈ Ioo t₁ t, V t ≤ V s₀ := fun s₀ hs₀ ↦ by
          have hIcc_s₀ : Icc s₀ t ⊆ Ico t₀ T :=
            (Icc_subset_Icc_left (ht₁.1.trans hs₀.1.le)).trans hIcc_sub
          have hWt := antitone_etaQuad_log_add hα₁ hα₁_le_neg hs₀.2.le ht.2 hIcc_s₀
            (hV_cont.mono hIcc_s₀) (fun τ hτ ↦ ht₁_gt τ ⟨hs₀.1.trans_le hτ.1, hτ.2⟩) hc hV_dec
          have heta_le : etaQuad α₁ (Real.log (V t)) ≤ etaQuad α₁ (Real.log (V s₀)) := by
            linarith [hs₀.2]
          have hlog_le : Real.log (V t) ≤ Real.log (V s₀) :=
            hη.isExtendedClassK.le_iff_le.mp heta_le
          exact (Real.log_le_log_iff (hc.trans_lt hgt)
            (hc.trans_lt (ht₁_gt s₀ ⟨hs₀.1, hs₀.2.le⟩))).mp hlog_le
        have ht₁_nhds : ContinuousWithinAt V (Ioo t₁ t) t₁ :=
          (hV_Icc t₁ (Ico_subset_Icc_self ht₁)).mono fun _ hs ↦
            ⟨ht₁.1.trans hs.1.le, hs.2.le⟩
        have hne : (𝓝[Ioo t₁ t] t₁).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsGT ht₁.2]; infer_instance
        have hV_le : V t ≤ V t₁ :=
          ge_of_tendsto ht₁_nhds (eventually_nhdsWithin_of_forall fun s₀ hs₀ ↦ h_mono s₀ hs₀)
        linarith
    have hVt₀_pos : 0 < V t₀ := hc.trans_lt (h_all_gt t₀ (left_mem_Icc.mpr ht.1))
    have hWt := antitone_etaQuad_log_add hα₁ hα₁_le_neg ht.1 ht.2 hIcc_sub hV_Icc h_all_gt hc
      hV_dec
    have heta_bound :
        etaQuad α₁ (Real.log (V t)) ≤ etaQuad α₁ (Real.log (V t₀)) - (t - t₀) := by linarith
    have hlog_bound :
        Real.log (V t) ≤ hη.orderIso.symm (etaQuad α₁ (Real.log (V t₀)) - (t - t₀)) := by
      have := hη.orderIso.symm.monotone heta_bound
      rwa [hη.symm_apply_apply] at this
    have hexp_bound := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_log (hc.trans_lt hgt)] at hexp_bound
    rw [hβ_pos (V t₀) hVt₀_pos (t - t₀)]
    exact hexp_bound

end ClassKLComparison

end Papers.arxiv_2011_09173
