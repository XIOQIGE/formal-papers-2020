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

public import Papers.arxiv_2011_12825.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Armijo–Tseng Multi-Valued Linesearch, Stopping Criterion, and Extragradient Step

Armijo–Tseng backtracking linesearch predicates and canonical step-size selectors, well-definedness
under lower hemicontinuity, validity of the zero-residual stopping criterion, and fundamental norm
and Fejér-type descent estimates for Tseng's single-projection extragradient update in real inner
product and Hilbert spaces (including `EuclideanSpace ℝ (Fin n)`), adapting Section 3 of Fang,
Zhang, and Chen, *An inertial Tseng's extragradient method for solving multi-valued variational
inequalities with one projection* (`arXiv:2011.12825v1`):

1. **Armijo–Tseng linesearch predicates and canonical selectors**: candidate step pairs
   (`IsLinesearchCandidate`), minimal backtracking step pairs (`IsMinimalLinesearchStep`),
   uniqueness of the minimal backtracking exponent, equivalence between candidate existence and
   minimal-step existence, canonical classical selectors (`linesearchExponent`, `linesearchStep`,
   `linesearchCert`), immediate acceptance at exponent `0` when the unit projected residual
   vanishes, and the predecessor-step lower bound `μ * ‖projResidual C 1 w u‖ < ‖u - v'‖` for
   positive minimal exponents `m ≥ 1`.
2. **Well-definedness under lower hemicontinuity**: finite termination of the Armijo–Tseng
   backtracking linesearch (`exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`) whenever
   `C` is nonempty, closed, and convex, `A` has nonempty values on `C` and is lower hemicontinuous
   on `C`, `0 < μ`, `0 < γ < 1`, and `u ∈ A w`, together with specializations to set-valued
   continuity on `C` and global set-valued continuity.
3. **Necessity of lower hemicontinuity**: explicit counterexample
   (`linesearch_not_terminating_without_lhc`) on `EuclideanSpace ℝ (Fin 1)` satisfying Slater
   strict feasibility, monotonicity, pseudomonotonicity, the Minty solution property, nonempty
   compact convex values, and solution-set nonemptiness where no linesearch candidate exists at
   `w = e₀ ∈ C` and `u = e₀ ∈ A e₀` without lower hemicontinuity.
4. **Zero-residual stopping criterion and Tseng extragradient step**: validity of the stopping test
   `projResidual C (γ ^ m) w u = 0` (`isMVISolutionPair_of_projResidual_linesearch_eq_zero`,
   `mem_mviSolutionSet_of_projResidual_linesearch_eq_zero`), the single-projection Tseng update
   `tsengExtragradStep C lam w u v = P_C(w - lam • u) - lam • (v - u)`, step-displacement norm
   bounds, and the core squared-norm contraction inequality relative to `mviSolutionSet C A` under
   `HasMintySolutionProperty C A`.

## Main declarations

- `IsLinesearchCandidate`, `IsMinimalLinesearchStep`,
  `IsMinimalLinesearchStep.eq_of_isMinimalLinesearchStep`,
  `exists_isMinimalLinesearchStep_iff_exists_candidate`,
  `isMinimalLinesearchStep_zero_of_projResidual_one_eq_zero`,
  `isLinesearchCandidate_of_projResidual_one_eq_zero`.
- `linesearchExponent`, `linesearchStep`, `linesearchStep_pos`, `linesearchStep_le_one`,
  `linesearchCert`, `isMinimalLinesearchStep_linesearchExponent`,
  `IsMinimalLinesearchStep.eq_linesearchExponent`,
  `linesearchExponent_eq_zero_of_projResidual_one_eq_zero`,
  `IsMinimalLinesearchStep.mul_norm_projResidual_one_lt`.
- `exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`,
  `isMinimalLinesearchStep_linesearchExponent_of_lowerHemicontinuousOn`,
  `exists_isMinimalLinesearchStep_of_isSetValuedContinuousOn`,
  `isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuousOn`,
  `exists_isMinimalLinesearchStep_of_isSetValuedContinuous`,
  `isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuous`,
  `linesearch_not_terminating_without_lhc`.
- `isMVISolutionPair_of_projResidual_linesearch_eq_zero`,
  `mem_mviSolutionSet_of_projResidual_linesearch_eq_zero`, `tsengExtragradStep`,
  `tsengExtragradStep_eq_self_of_projResidual_eq_zero`, `norm_tsengExtragradStep_sub_proj_le`,
  `norm_tsengExtragradStep_sub_le`, `norm_tsengExtragradStep_sub_sq_le`,
  `norm_tsengExtragradStep_sub_sq_le_sub_self`,
  `IsLinesearchCandidate.norm_tsengExtragradStep_sub_proj_le`,
  `IsLinesearchCandidate.norm_tsengExtragradStep_sub_le`,
  `IsLinesearchCandidate.norm_tsengExtragradStep_sub_sq_le`.

## Source correspondence

Anchored to `An_inertial_Tseng_method.tex` (`arXiv:2011.12825v1`):

- Section 3, Algorithm 3.1, Step 3 (Eqs. (3.1)–(3.2), lines 237–248) and Theorem 3.1
  (Eq. (3.27), lines 539–555):
  `IsLinesearchCandidate`, `isLinesearchCandidate_def`, `isLinesearchCandidate_iff`,
  `IsLinesearchCandidate.mem_op`, `IsLinesearchCandidate.mul_norm_sub_le`,
  `IsMinimalLinesearchStep`, `isMinimalLinesearchStep_def`, `isMinimalLinesearchStep_iff`,
  `IsMinimalLinesearchStep.isLinesearchCandidate`, `IsMinimalLinesearchStep.mem_op`,
  `IsMinimalLinesearchStep.mul_norm_sub_le`, `IsMinimalLinesearchStep.lt_of_lt`,
  `IsMinimalLinesearchStep.eq_of_isMinimalLinesearchStep`,
  `exists_isMinimalLinesearchStep_iff_exists_candidate`,
  `isMinimalLinesearchStep_zero_of_projResidual_one_eq_zero`,
  `isLinesearchCandidate_of_projResidual_one_eq_zero`, `linesearchExponent`,
  `linesearchExponent_def`, `linesearchStep`, `linesearchStep_def`, `linesearchStep_apply`,
  `linesearchStep_pos`, `linesearchStep_le_one`, `linesearchCert`, `linesearchCert_def`,
  `isMinimalLinesearchStep_linesearchExponent`, `IsMinimalLinesearchStep.eq_linesearchExponent`,
  `linesearchExponent_eq_zero_of_projResidual_one_eq_zero`,
  `IsMinimalLinesearchStep.mul_norm_projResidual_one_lt`.
- Section 3, Lemma 3.1 (unlabelled linesearch well-definedness lemma, Eqs.
  (3.4)–(3.6), lines 258–288):
  `exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`,
  `isMinimalLinesearchStep_linesearchExponent_of_lowerHemicontinuousOn`,
  `exists_isMinimalLinesearchStep_of_isSetValuedContinuousOn`,
  `isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuousOn`,
  `exists_isMinimalLinesearchStep_of_isSetValuedContinuous`,
  `isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuous`,
  `linesearch_not_terminating_without_lhc`.
- Section 3, Lemma 3.2 (lines 291–294):
  `isMVISolutionPair_of_projResidual_linesearch_eq_zero`,
  `mem_mviSolutionSet_of_projResidual_linesearch_eq_zero`.
- Section 3, Algorithm 3.1, Step 4 (Eq. (3.3), lines 250–253), Lemma 3.3
  (Eqs. (3.8)–(3.11), lines 299–345), and Lemma 3.4 (Eqs. (3.13)–(3.15), lines 365–393):
  `tsengExtragradStep`, `tsengExtragradStep_def`,
  `tsengExtragradStep_apply`, `tsengExtragradStep_eq_self_of_projResidual_eq_zero`,
  `norm_tsengExtragradStep_sub_proj_le`, `norm_tsengExtragradStep_sub_le`,
  `norm_tsengExtragradStep_sub_sq_le`, `norm_tsengExtragradStep_sub_sq_le_sub_self`,
  `IsLinesearchCandidate.norm_tsengExtragradStep_sub_proj_le`,
  `IsLinesearchCandidate.norm_tsengExtragradStep_sub_le`,
  `IsLinesearchCandidate.norm_tsengExtragradStep_sub_sq_le`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.«arxiv_2011_12825»

/-! ### 1. Armijo–Tseng Linesearch Predicates and Canonical Step-Size Selector -/

section LinesearchDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Armijo–Tseng linesearch candidate predicate at iterate `(w, u)` with parameters `(μ, γ)`:
an exponent `m : ℕ` and certificate `v : E` form a candidate step if
`v ∈ A (P_C (w - (γ ^ m) • u))` and `γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖`. -/
def IsLinesearchCandidate (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) (m : ℕ) (v : E) :
    Prop :=
  v ∈ A (Metric.nearestPointProj C (w - (γ ^ m) • u)) ∧
    γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖

theorem isLinesearchCandidate_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) (m : ℕ)
    (v : E) :
    IsLinesearchCandidate C A μ γ w u m v =
      (v ∈ A (Metric.nearestPointProj C (w - (γ ^ m) • u)) ∧
        γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖) := rfl

@[simp, grind =] theorem isLinesearchCandidate_iff {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {w u : E} {m : ℕ} {v : E} :
    IsLinesearchCandidate C A μ γ w u m v ↔
      v ∈ A (Metric.nearestPointProj C (w - (γ ^ m) • u)) ∧
        γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖ := Iff.rfl

/-- First projection of `IsLinesearchCandidate`: the certificate `v` belongs to
`A (Metric.nearestPointProj C (w - (γ ^ m) • u))`. -/
theorem IsLinesearchCandidate.mem_op {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E} {m : ℕ}
    {v : E} (h : IsLinesearchCandidate C A μ γ w u m v) :
    v ∈ A (Metric.nearestPointProj C (w - (γ ^ m) • u)) := h.1

/-- Second projection of `IsLinesearchCandidate`: the Armijo–Tseng residual bound
`γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖`. -/
theorem IsLinesearchCandidate.mul_norm_sub_le {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E}
    {m : ℕ} {v : E} (h : IsLinesearchCandidate C A μ γ w u m v) :
    γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖ := h.2

/-- Minimal Armijo–Tseng backtracking step predicate: `(m, v)` is a candidate step and every
strictly smaller exponent `k < m` fails the Armijo–Tseng inequality for all certificates
`v' ∈ A (P_C (w - (γ ^ k) • u))`. -/
def IsMinimalLinesearchStep (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) (m : ℕ) (v : E) :
    Prop :=
  IsLinesearchCandidate C A μ γ w u m v ∧
    ∀ k < m, ∀ v' ∈ A (Metric.nearestPointProj C (w - (γ ^ k) • u)),
      μ * ‖projResidual C (γ ^ k) w u‖ < γ ^ k * ‖u - v'‖

theorem isMinimalLinesearchStep_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) (m : ℕ)
    (v : E) :
    IsMinimalLinesearchStep C A μ γ w u m v =
      (IsLinesearchCandidate C A μ γ w u m v ∧
        ∀ k < m, ∀ v' ∈ A (Metric.nearestPointProj C (w - (γ ^ k) • u)),
          μ * ‖projResidual C (γ ^ k) w u‖ < γ ^ k * ‖u - v'‖) := rfl

@[simp, grind =] theorem isMinimalLinesearchStep_iff {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {w u : E} {m : ℕ} {v : E} :
    IsMinimalLinesearchStep C A μ γ w u m v ↔
      IsLinesearchCandidate C A μ γ w u m v ∧
        ∀ k < m, ∀ v' ∈ A (Metric.nearestPointProj C (w - (γ ^ k) • u)),
          μ * ‖projResidual C (γ ^ k) w u‖ < γ ^ k * ‖u - v'‖ := Iff.rfl

/-- Every minimal linesearch step is in particular a linesearch candidate. -/
theorem IsMinimalLinesearchStep.isLinesearchCandidate {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {w u : E} {m : ℕ} {v : E} (h : IsMinimalLinesearchStep C A μ γ w u m v) :
    IsLinesearchCandidate C A μ γ w u m v := h.1

/-- Certificate membership for `IsMinimalLinesearchStep`. -/
theorem IsMinimalLinesearchStep.mem_op {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E} {m : ℕ}
    {v : E} (h : IsMinimalLinesearchStep C A μ γ w u m v) :
    v ∈ A (Metric.nearestPointProj C (w - (γ ^ m) • u)) := h.1.1

/-- Armijo–Tseng residual bound at the minimal exponent `m`. -/
theorem IsMinimalLinesearchStep.mul_norm_sub_le {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E}
    {m : ℕ} {v : E} (h : IsMinimalLinesearchStep C A μ γ w u m v) :
    γ ^ m * ‖u - v‖ ≤ μ * ‖projResidual C (γ ^ m) w u‖ := h.1.2

/-- Strict failure of the Armijo–Tseng bound at every smaller exponent `k < m`. -/
theorem IsMinimalLinesearchStep.lt_of_lt {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E}
    {m k : ℕ} {v v' : E} (h : IsMinimalLinesearchStep C A μ γ w u m v) (hk : k < m)
    (hv' : v' ∈ A (Metric.nearestPointProj C (w - (γ ^ k) • u))) :
    μ * ‖projResidual C (γ ^ k) w u‖ < γ ^ k * ‖u - v'‖ :=
  h.2 k hk v' hv'

/-- Uniqueness of the minimal Armijo–Tseng backtracking exponent: if both `(m₁, v₁)` and `(m₂, v₂)`
satisfy `IsMinimalLinesearchStep C A μ γ w u`, then `m₁ = m₂`. -/
theorem IsMinimalLinesearchStep.eq_of_isMinimalLinesearchStep {C : Set E} {A : E → Set E}
    {μ γ : ℝ} {w u : E} {m₁ m₂ : ℕ} {v₁ v₂ : E}
    (h₁ : IsMinimalLinesearchStep C A μ γ w u m₁ v₁)
    (h₂ : IsMinimalLinesearchStep C A μ γ w u m₂ v₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd h₁.1.2 (not_le_of_gt (h₂.2 m₁ hlt v₁ h₁.1.1))
  · rfl
  · exact absurd h₂.1.2 (not_le_of_gt (h₁.2 m₂ hgt v₂ h₂.1.1))

/-- A minimal Armijo–Tseng linesearch step exists if and only if at least one linesearch candidate
exists. -/
theorem exists_isMinimalLinesearchStep_iff_exists_candidate {C : Set E} {A : E → Set E}
    {μ γ : ℝ} {w u : E} :
    (∃ m v, IsMinimalLinesearchStep C A μ γ w u m v) ↔
      ∃ m v, IsLinesearchCandidate C A μ γ w u m v := by
  refine ⟨fun ⟨m, v, h, _⟩ ↦ ⟨m, v, h⟩, fun h ↦ ?_⟩
  classical
  obtain ⟨v, hv⟩ := Nat.find_spec h
  refine ⟨Nat.find h, v, hv, fun k hk v' hv' ↦ ?_⟩
  have hnot := Nat.find_min h hk
  by_contra! hle
  exact hnot ⟨v', hv', hle⟩

/-- When `u ∈ A w` and the unit-step projected residual `projResidual C 1 w u` vanishes, exponent
`m = 0` with certificate `v = u` immediately satisfies `IsMinimalLinesearchStep C A μ γ w u 0 u`. -/
theorem isMinimalLinesearchStep_zero_of_projResidual_one_eq_zero {C : Set E} {A : E → Set E}
    {μ γ : ℝ} {w u : E} (hu : u ∈ A w) (hres : projResidual C 1 w u = 0) :
    IsMinimalLinesearchStep C A μ γ w u 0 u := by
  have hproj : Metric.nearestPointProj C (w - (1 : ℝ) • u) = w :=
    (sub_eq_zero.mp (projResidual_apply C 1 w u ▸ hres)).symm
  refine ⟨⟨?_, ?_⟩, fun k hk _ _ ↦ absurd hk (Nat.not_lt_zero k)⟩
  · simpa only [pow_zero, hproj] using hu
  · rw [pow_zero, sub_self, norm_zero, mul_zero, hres, norm_zero, mul_zero]

/-- Canonical smallest nonnegative integer `m` for which an Armijo–Tseng linesearch certificate
`v` exists (defaulting to `0` if no candidate exists). -/
noncomputable def linesearchExponent (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) : ℕ := by
  classical
  exact if h : ∃ m, ∃ v, IsLinesearchCandidate C A μ γ w u m v then Nat.find h else 0

theorem linesearchExponent_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) :
    linesearchExponent C A μ γ w u = by
      classical
      exact if h : ∃ m, ∃ v, IsLinesearchCandidate C A μ γ w u m v then Nat.find h else 0 := rfl

/-- Canonical Armijo–Tseng step size `λ = γ ^ linesearchExponent C A μ γ w u`. -/
noncomputable def linesearchStep (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) : ℝ :=
  γ ^ linesearchExponent C A μ γ w u

theorem linesearchStep_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) :
    linesearchStep C A μ γ w u = γ ^ linesearchExponent C A μ γ w u := rfl

@[simp, grind =] theorem linesearchStep_apply (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) :
    linesearchStep C A μ γ w u = γ ^ linesearchExponent C A μ γ w u := rfl

/-- Whenever `0 < γ`, the canonical Armijo–Tseng step size `linesearchStep C A μ γ w u` is
strictly positive. -/
theorem linesearchStep_pos {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E} (hγ : 0 < γ) :
    0 < linesearchStep C A μ γ w u :=
  pow_pos hγ _

/-- Whenever `0 ≤ γ ≤ 1`, the canonical Armijo–Tseng step size satisfies
`linesearchStep C A μ γ w u ≤ 1`. -/
theorem linesearchStep_le_one {C : Set E} {A : E → Set E} {μ γ : ℝ} {w u : E}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : linesearchStep C A μ γ w u ≤ 1 :=
  pow_le_one₀ hγ0 hγ1

/-- Canonical certificate `v ∈ A (P_C (w - linesearchStep C A μ γ w u • u))` associated with
`linesearchExponent C A μ γ w u` (defaulting to `u` if no candidate exists). -/
noncomputable def linesearchCert (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) : E := by
  classical
  exact if h : ∃ m, ∃ v, IsLinesearchCandidate C A μ γ w u m v then
    (Nat.find_spec h).choose
  else u

theorem linesearchCert_def (C : Set E) (A : E → Set E) (μ γ : ℝ) (w u : E) :
    linesearchCert C A μ γ w u = by
      classical
      exact if h : ∃ m, ∃ v, IsLinesearchCandidate C A μ γ w u m v then
        (Nat.find_spec h).choose
      else u := rfl

/-- Whenever a linesearch candidate exists, the canonical pair
`(linesearchExponent C A μ γ w u, linesearchCert C A μ γ w u)` satisfies
`IsMinimalLinesearchStep`. -/
theorem isMinimalLinesearchStep_linesearchExponent {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {w u : E} (h : ∃ m v, IsLinesearchCandidate C A μ γ w u m v) :
    IsMinimalLinesearchStep C A μ γ w u
      (linesearchExponent C A μ γ w u) (linesearchCert C A μ γ w u) := by
  classical
  simp only [linesearchExponent_def, linesearchCert_def, h, ↓reduceDIte]
  refine ⟨(Nat.find_spec h).choose_spec, fun k hk v' hv' ↦ ?_⟩
  have hnot := Nat.find_min h hk
  by_contra! hle
  exact hnot ⟨v', hv', hle⟩

/-- Any exponent `m` witnessing `IsMinimalLinesearchStep C A μ γ w u m v` coincides with
`linesearchExponent C A μ γ w u`. -/
theorem IsMinimalLinesearchStep.eq_linesearchExponent {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {w u : E} {m : ℕ} {v : E} (h : IsMinimalLinesearchStep C A μ γ w u m v) :
    m = linesearchExponent C A μ γ w u :=
  h.eq_of_isMinimalLinesearchStep (isMinimalLinesearchStep_linesearchExponent ⟨m, v, h.1⟩)

/-- If `u ∈ A w` and `projResidual C 1 w u = 0`, then `linesearchExponent C A μ γ w u = 0`. -/
theorem linesearchExponent_eq_zero_of_projResidual_one_eq_zero {C : Set E} {A : E → Set E}
    {μ γ : ℝ} {w u : E} (hu : u ∈ A w) (hres : projResidual C 1 w u = 0) :
    linesearchExponent C A μ γ w u = 0 :=
  (isMinimalLinesearchStep_zero_of_projResidual_one_eq_zero hu hres).eq_linesearchExponent.symm

end LinesearchDefs

/-! ### 2. Linesearch Well-Definedness Under Lower Hemicontinuity and Stopping Criterion -/

section LinesearchHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `C` is nonempty, closed, and convex, `0 < γ`, `u ∈ A w`, and `projResidual C 1 w u = 0`,
then for every `m : ℕ` one has `projResidual C (γ ^ m) w u = 0` and
`IsLinesearchCandidate C A μ γ w u m u`. -/
theorem isLinesearchCandidate_of_projResidual_one_eq_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} (μ : ℝ) {γ : ℝ}
    (hγ : 0 < γ) {w u : E} (hu : u ∈ A w) (hres : projResidual C 1 w u = 0) (m : ℕ) :
    projResidual C (γ ^ m) w u = 0 ∧ IsLinesearchCandidate C A μ γ w u m u := by
  have hle := norm_projResidual_le_max_mul_one hC_ne hC_closed hC_conv w u (pow_pos hγ m)
  rw [hres, norm_zero, mul_zero] at hle
  have hres_m : projResidual C (γ ^ m) w u = 0 :=
    norm_le_zero_iff.mp hle
  have hproj_m : Metric.nearestPointProj C (w - (γ ^ m) • u) = w :=
    (sub_eq_zero.mp (projResidual_apply C (γ ^ m) w u ▸ hres_m)).symm
  refine ⟨hres_m, ?_, ?_⟩
  · simpa only [hproj_m] using hu
  · rw [sub_self, norm_zero, mul_zero, hres_m, norm_zero, mul_zero]

/-- Predecessor-step lower bound for positive minimal backtracking exponents: if `C` is nonempty,
closed, and convex, `0 < γ < 1`, `1 ≤ m`, `IsMinimalLinesearchStep C A μ γ w u m v`, and
`v' ∈ A (P_C (w - (γ ^ (m - 1)) • u))`, then `μ * ‖projResidual C 1 w u‖ < ‖u - v'‖`. -/
theorem IsMinimalLinesearchStep.mul_norm_projResidual_one_lt {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} {μ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} {m : ℕ} {v v' : E} (hm : 1 ≤ m)
    (hstep : IsMinimalLinesearchStep C A μ γ w u m v)
    (hv' : v' ∈ A (Metric.nearestPointProj C (w - (γ ^ (m - 1)) • u))) :
    μ * ‖projResidual C 1 w u‖ < ‖u - v'‖ := by
  have hk_lt : m - 1 < m := Nat.sub_lt hm zero_lt_one
  have hfail := hstep.2 (m - 1) hk_lt v' hv'
  have hpow_pos : 0 < γ ^ (m - 1) := pow_pos hγ0 (m - 1)
  have hpow_le : γ ^ (m - 1) ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
  have hscale := min_mul_norm_projResidual_one_le hC_ne hC_closed hC_conv w u hpow_pos
  rw [min_eq_right hpow_le] at hscale
  rcases le_or_gt 0 μ with hμ | hμ
  · have hmul : γ ^ (m - 1) * (μ * ‖projResidual C 1 w u‖) ≤
        μ * ‖projResidual C (γ ^ (m - 1)) w u‖ := by
      calc γ ^ (m - 1) * (μ * ‖projResidual C 1 w u‖)
          = μ * (γ ^ (m - 1) * ‖projResidual C 1 w u‖) := by ring
        _ ≤ μ * ‖projResidual C (γ ^ (m - 1)) w u‖ := mul_le_mul_of_nonneg_left hscale hμ
    exact lt_of_mul_lt_mul_left (hmul.trans_lt hfail) hpow_pos.le
  · have hcand_nonneg : 0 ≤ μ * ‖projResidual C (γ ^ m) w u‖ :=
      (mul_nonneg (pow_pos hγ0 m).le (norm_nonneg _)).trans hstep.1.2
    have hres_m_zero : ‖projResidual C (γ ^ m) w u‖ = 0 := by
      nlinarith [norm_nonneg (projResidual C (γ ^ m) w u)]
    have hmin_pos : 0 < min 1 (γ ^ m) := lt_min zero_lt_one (pow_pos hγ0 m)
    have hscale_m := min_mul_norm_projResidual_one_le hC_ne hC_closed hC_conv w u (pow_pos hγ0 m)
    have hres1_zero : ‖projResidual C 1 w u‖ = 0 := by
      nlinarith [norm_nonneg (projResidual C 1 w u)]
    have hupper_k := norm_projResidual_le_max_mul_one hC_ne hC_closed hC_conv w u hpow_pos
    rw [hres1_zero, mul_zero] at hupper_k
    have hres_k_zero : ‖projResidual C (γ ^ (m - 1)) w u‖ = 0 :=
      le_antisymm hupper_k (norm_nonneg _)
    rw [hres_k_zero, mul_zero] at hfail
    have huv_pos : 0 < ‖u - v'‖ := pos_of_mul_pos_right hfail hpow_pos.le
    simpa only [hres1_zero, mul_zero] using huv_pos

/-- Finite termination of the Armijo–Tseng multi-valued linesearch under lower hemicontinuity:
in a complete real inner product space, if `C` is nonempty, closed, and convex, `A` has nonempty
values on `C` and is lower hemicontinuous on `C`, `0 < μ`, `0 < γ < 1`, and `u ∈ A w`, then there
exist `m : ℕ` and `v : E` satisfying `IsMinimalLinesearchStep C A μ γ w u m v`. -/
theorem exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ y ∈ C, (A y).Nonempty) (hA_lhc : LowerHemicontinuousOn A C) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} (hu : u ∈ A w) :
    ∃ m v, IsMinimalLinesearchStep C A μ γ w u m v := by
  by_cases hres0 : projResidual C 1 w u = 0
  · exact ⟨0, u, isMinimalLinesearchStep_zero_of_projResidual_one_eq_zero hu hres0⟩
  rw [exists_isMinimalLinesearchStep_iff_exists_candidate]
  have hres_pos : 0 < ‖projResidual C 1 w u‖ := norm_pos_iff.mpr hres0
  let ySeq : ℕ → E := fun m ↦ Metric.nearestPointProj C (w - (γ ^ m) • u)
  have hySeq_mem (m : ℕ) : ySeq m ∈ C :=
    nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv (w - (γ ^ m) • u)
  have hγ_tendsto : Tendsto (fun m : ℕ ↦ γ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
  have hw_tendsto : Tendsto (fun m : ℕ ↦ w - (γ ^ m) • u) atTop (𝓝 w) := by
    simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hγ_tendsto.smul_const u)
  have hySeq_tendsto : Tendsto ySeq atTop (𝓝 (Metric.nearestPointProj C w)) :=
    ((continuous_nearestPointProj hC_ne hC_closed hC_conv).tendsto w).comp hw_tendsto
  by_cases hwC : w ∈ C
  · have hproj_w : w = Metric.nearestPointProj C w :=
      (eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mpr ⟨hwC, fun z _ ↦ by simp⟩
    have hySeq_w : Tendsto ySeq atTop (𝓝 w) := hproj_w.symm ▸ hySeq_tendsto
    obtain ⟨vSeq, hvSeq_ev, hvSeq_lim⟩ :=
      (lowerHemicontinuousWithinAt_iff_eventually_seq.mp (hA_lhc w hwC)) ySeq hySeq_mem hySeq_w u hu
    have hnorm_tendsto : Tendsto (fun m ↦ ‖u - vSeq m‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := u)).sub hvSeq_lim).norm
    have hev_lt : ∀ᶠ m in atTop, ‖u - vSeq m‖ < μ * ‖projResidual C 1 w u‖ :=
      hnorm_tendsto.eventually (Iio_mem_nhds (mul_pos hμ hres_pos))
    obtain ⟨m, hvm_mem, hvm_lt⟩ := (hvSeq_ev.and hev_lt).exists
    refine ⟨m, vSeq m, hvm_mem, ?_⟩
    have hγm_pos : 0 < γ ^ m := pow_pos hγ0 m
    have hγm_le1 : γ ^ m ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have hscale := min_mul_norm_projResidual_one_le hC_ne hC_closed hC_conv w u hγm_pos
    rw [min_eq_right hγm_le1] at hscale
    calc γ ^ m * ‖u - vSeq m‖
        ≤ γ ^ m * (μ * ‖projResidual C 1 w u‖) := mul_le_mul_of_nonneg_left hvm_lt.le hγm_pos.le
      _ = μ * (γ ^ m * ‖projResidual C 1 w u‖) := by ring
      _ ≤ μ * ‖projResidual C (γ ^ m) w u‖ := mul_le_mul_of_nonneg_left hscale hμ.le
  · set z : E := Metric.nearestPointProj C w
    have hzC : z ∈ C := nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv w
    have hwz_pos : 0 < ‖w - z‖ :=
      norm_sub_pos_iff.mpr fun heq ↦ hwC (heq ▸ hzC)
    obtain ⟨v₀, hv₀⟩ := hA_ne z hzC
    obtain ⟨vSeq, hvSeq_ev, hvSeq_lim⟩ :=
      (lowerHemicontinuousWithinAt_iff_eventually_seq.mp (hA_lhc z hzC))
        ySeq hySeq_mem hySeq_tendsto v₀ hv₀
    have hlhs : Tendsto (fun m ↦ γ ^ m * ‖u - vSeq m‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        hγ_tendsto.mul (((tendsto_const_nhds (x := u)).sub hvSeq_lim).norm)
    have hrhs : Tendsto (fun m ↦ μ * ‖projResidual C (γ ^ m) w u‖) atTop (𝓝 (μ * ‖w - z‖)) := by
      have hres_eq :
          (fun m ↦ μ * ‖projResidual C (γ ^ m) w u‖) = fun m ↦ μ * ‖w - ySeq m‖ :=
        funext fun m ↦ by rw [projResidual_apply]
      rw [hres_eq]
      exact tendsto_const_nhds.mul (((tendsto_const_nhds (x := w)).sub hySeq_tendsto).norm)
    have hdiff : Tendsto (fun m ↦ μ * ‖projResidual C (γ ^ m) w u‖ - γ ^ m * ‖u - vSeq m‖)
        atTop (𝓝 (μ * ‖w - z‖)) := by
      simpa only [sub_zero] using hrhs.sub hlhs
    have hev_pos :
        ∀ᶠ m in atTop, 0 < μ * ‖projResidual C (γ ^ m) w u‖ - γ ^ m * ‖u - vSeq m‖ :=
      hdiff.eventually (Ioi_mem_nhds (mul_pos hμ hwz_pos))
    obtain ⟨m, hvm_mem, hvm_pos⟩ := (hvSeq_ev.and hev_pos).exists
    exact ⟨m, vSeq m, hvm_mem, (sub_pos.mp hvm_pos).le⟩

/-- Canonical selector form of `exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`: under
lower hemicontinuity of `A` on `C`, `(linesearchExponent C A μ γ w u, linesearchCert C A μ γ w u)`
is a minimal Armijo–Tseng linesearch step. -/
theorem isMinimalLinesearchStep_linesearchExponent_of_lowerHemicontinuousOn {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ y ∈ C, (A y).Nonempty) (hA_lhc : LowerHemicontinuousOn A C) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} (hu : u ∈ A w) :
    IsMinimalLinesearchStep C A μ γ w u
      (linesearchExponent C A μ γ w u) (linesearchCert C A μ γ w u) :=
  isMinimalLinesearchStep_linesearchExponent
    (exists_isMinimalLinesearchStep_iff_exists_candidate.mp
      (exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn hC_ne hC_closed hC_conv hA_ne hA_lhc
        hμ hγ0 hγ1 hu))

/-- Finite termination of the Armijo–Tseng multi-valued linesearch when `A` is continuous on `C`
(`IsSetValuedContinuousOn A C`) with nonempty values on `C`. -/
theorem exists_isMinimalLinesearchStep_of_isSetValuedContinuousOn {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ y ∈ C, (A y).Nonempty) (hA_cont : IsSetValuedContinuousOn A C) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} (hu : u ∈ A w) :
    ∃ m v, IsMinimalLinesearchStep C A μ γ w u m v :=
  exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn hC_ne hC_closed hC_conv hA_ne
    (isSetValuedContinuousOn_iff.mp hA_cont).2 hμ hγ0 hγ1 hu

/-- Canonical selector form of `exists_isMinimalLinesearchStep_of_isSetValuedContinuousOn`. -/
theorem isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuousOn {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ y ∈ C, (A y).Nonempty) (hA_cont : IsSetValuedContinuousOn A C) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} (hu : u ∈ A w) :
    IsMinimalLinesearchStep C A μ γ w u
      (linesearchExponent C A μ γ w u) (linesearchCert C A μ γ w u) :=
  isMinimalLinesearchStep_linesearchExponent_of_lowerHemicontinuousOn hC_ne hC_closed hC_conv hA_ne
    (isSetValuedContinuousOn_iff.mp hA_cont).2 hμ hγ0 hγ1 hu

/-- Finite termination of the Armijo–Tseng multi-valued linesearch when `A` is globally continuous
(`IsSetValuedContinuous A`) with nonempty values. -/
theorem exists_isMinimalLinesearchStep_of_isSetValuedContinuous {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ y, (A y).Nonempty) (hA_cont : IsSetValuedContinuous A) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} (hu : u ∈ A w) :
    ∃ m v, IsMinimalLinesearchStep C A μ γ w u m v :=
  exists_isMinimalLinesearchStep_of_isSetValuedContinuousOn hC_ne hC_closed hC_conv
    (fun y _ ↦ hA_ne y) (hA_cont.isSetValuedContinuousOn C) hμ hγ0 hγ1 hu

/-- Canonical selector form of `exists_isMinimalLinesearchStep_of_isSetValuedContinuous`. -/
theorem isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuous {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hA_ne : ∀ y, (A y).Nonempty) (hA_cont : IsSetValuedContinuous A) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {w u : E} (hu : u ∈ A w) :
    IsMinimalLinesearchStep C A μ γ w u
      (linesearchExponent C A μ γ w u) (linesearchCert C A μ γ w u) :=
  isMinimalLinesearchStep_linesearchExponent_of_isSetValuedContinuousOn hC_ne hC_closed hC_conv
    (fun y _ ↦ hA_ne y) (hA_cont.isSetValuedContinuousOn C) hμ hγ0 hγ1 hu

/-- Validity of the linesearch stopping criterion (pair form): if `C` is nonempty, closed, and
convex, `0 < γ`, `u ∈ A w`, and `projResidual C (γ ^ m) w u = 0`, then `(w, u)` solves
$\mathrm{MVI}(A, C)$. -/
theorem isMVISolutionPair_of_projResidual_linesearch_eq_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} {γ : ℝ} (hγ : 0 < γ)
    {m : ℕ} {w u : E} (hu : u ∈ A w) (hres : projResidual C (γ ^ m) w u = 0) :
    IsMVISolutionPair C A w u :=
  isMVISolutionPair_of_projResidual_eq_zero hC_ne hC_closed hC_conv hu (pow_pos hγ m) hres

/-- Validity of the linesearch stopping criterion (solution-set form): if `C` is nonempty, closed,
and convex, `0 < γ`, `u ∈ A w`, and `projResidual C (γ ^ m) w u = 0`, then
`w ∈ mviSolutionSet C A`. -/
theorem mem_mviSolutionSet_of_projResidual_linesearch_eq_zero {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E} {γ : ℝ} (hγ : 0 < γ)
    {m : ℕ} {w u : E} (hu : u ∈ A w) (hres : projResidual C (γ ^ m) w u = 0) :
    w ∈ mviSolutionSet C A :=
  mem_mviSolutionSet_iff.mpr
    (isMVISolutionPair_of_projResidual_linesearch_eq_zero hC_ne hC_closed hC_conv hγ hu
      hres).isMVISolution

end LinesearchHilbert

/-! ### 3. Counterexample to Linesearch Termination Without Lower Hemicontinuity -/

section LinesearchCounterexample

/-- Sharpness of `LowerHemicontinuousOn A C` in
`exists_isMinimalLinesearchStep_of_lowerHemicontinuousOn`: on `EuclideanSpace ℝ (Fin 1)` with
`g z = max (-z 0) (z 0 - 1)`, `C = sublevelSet g = [0, 1]`, `e₀ = EuclideanSpace.single 0 1`, and
`A z = if z 0 < 1 then {0} else {e₀}`, `g` is globally convex with a strict Slater point, `C` is
nonempty, closed, and convex, `A` is monotone and pseudomonotone on `C` with
`HasMintySolutionProperty C A` and nonempty compact convex values, `mviSolutionSet C A` is
nonempty, `e₀ ∈ C`, and `e₀ ∈ A e₀`, yet no `(m, v)` satisfies
`IsLinesearchCandidate C A (1 / 2) (1 / 2) e₀ e₀ m v`. -/
theorem linesearch_not_terminating_without_lhc :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ max (-z 0) (z 0 - 1)
    let C : Set (EuclideanSpace ℝ (Fin 1)) := sublevelSet g
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun z ↦ if z 0 < 1 then {0} else {e₀}
    ConvexOn ℝ Set.univ g ∧ (∃ z₀, g z₀ < 0) ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      IsSetMonotoneOn C A ∧ IsSetPseudomonotoneOn C A ∧ HasMintySolutionProperty C A ∧
      (∀ z, (A z).Nonempty ∧ IsCompact (A z) ∧ Convex ℝ (A z)) ∧
      (mviSolutionSet C A).Nonempty ∧ e₀ ∈ C ∧ e₀ ∈ A e₀ ∧
      ∀ m : ℕ, ∀ v : EuclideanSpace ℝ (Fin 1),
        ¬IsLinesearchCandidate C A (1 / 2) (1 / 2) e₀ e₀ m v := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ max (-z 0) (z 0 - 1)
  set C : Set (EuclideanSpace ℝ (Fin 1)) := sublevelSet g
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun z ↦ if z 0 < 1 then {0} else {e₀}
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ max_le ?_ ?_⟩
    · have hx : -x 0 ≤ g x := le_max_left _ _
      have hy : -y 0 ≤ g y := le_max_left _ _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · have hx : x 0 - 1 ≤ g x := le_max_right _ _
      have hy : y 0 - 1 ≤ g y := le_max_right _ _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  have he₀_coord : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hslater : ∃ z₀, g z₀ < 0 := by
    refine ⟨(1 / 2 : ℝ) • e₀, ?_⟩
    simp only [g, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
    norm_num
  have hC_closed : IsClosed C := isClosed_sublevelSet_of_convexOn_univ hg_conv
  have hC_conv : Convex ℝ C := convex_sublevelSet hg_conv
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C, g, mem_sublevelSet_iff]
  have he₀_mem : e₀ ∈ C := by simp [C, g, mem_sublevelSet_iff, he₀_coord]
  have hC_iff (z : EuclideanSpace ℝ (Fin 1)) : z ∈ C ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 := by
    simp only [C, g, mem_sublevelSet_iff, max_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmono : IsSetMonotoneOn C A := by
    rw [isSetMonotoneOn_iff]
    intro x hx y hy u hu v hv
    obtain ⟨_, hx1⟩ := (hC_iff x).mp hx
    obtain ⟨_, hy1⟩ := (hC_iff y).mp hy
    dsimp only [A] at hu hv
    split_ifs at hu hv with hxlt hylt hylt
    · rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, sub_self, inner_zero_left]
    · rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, zero_sub, inner_neg_left]
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply, he₀_coord, RCLike.inner_apply, conj_trivial]
      nlinarith
    · rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, sub_zero]
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply, he₀_coord, RCLike.inner_apply, conj_trivial]
      nlinarith
    · rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, sub_self, inner_zero_left]
  have hpseudo : IsSetPseudomonotoneOn C A := hmono.isSetPseudomonotoneOn
  have hminty : HasMintySolutionProperty C A := hpseudo.hasMintySolutionProperty
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      (A z).Nonempty ∧ IsCompact (A z) ∧ Convex ℝ (A z) := by
    dsimp only [A]
    split_ifs
    · exact ⟨⟨0, rfl⟩, isCompact_singleton, convex_singleton 0⟩
    · exact ⟨⟨e₀, rfl⟩, isCompact_singleton, convex_singleton e₀⟩
  have hsol0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ mviSolutionSet C A := by
    rw [mem_mviSolutionSet_iff, isMVISolution_iff]
    refine ⟨0, isMVISolutionPair_iff.mpr ⟨h0_mem, ?_, fun y _ ↦ by simp⟩⟩
    dsimp only [A]
    simp
  have he₀_op : e₀ ∈ A e₀ := by
    dsimp only [A]
    simp [he₀_coord]
  have hno_cand (m : ℕ) (v : EuclideanSpace ℝ (Fin 1)) :
      ¬IsLinesearchCandidate C A (1 / 2) (1 / 2) e₀ e₀ m v := by
    rintro ⟨hv_mem, hbound⟩
    set t : ℝ := (1 / 2 : ℝ) ^ m
    have ht_pos : 0 < t := pow_pos (by norm_num) m
    have ht_le1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpt_mem : e₀ - t • e₀ ∈ C := by
      rw [hC_iff]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
      exact ⟨by linarith, by linarith⟩
    have hproj : e₀ - t • e₀ = Metric.nearestPointProj C (e₀ - t • e₀) :=
      (eq_nearestPointProj_iff ⟨0, h0_mem⟩ hC_closed hC_conv).mpr
        ⟨hpt_mem, fun z _ ↦ by simp⟩
    have hpt_lt : (Metric.nearestPointProj C (e₀ - t • e₀)) 0 < 1 := by
      rw [← hproj]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
      linarith
    have hv_zero : v = 0 := by
      dsimp only [A] at hv_mem
      rw [ite_eq_left hpt_lt] at hv_mem
      exact mem_singleton_iff.mp hv_mem
    have hres_eq : projResidual C t e₀ e₀ = t • e₀ := by
      rw [projResidual_apply, ← hproj]
      abel
    have hres_norm : ‖projResidual C t e₀ e₀‖ = t := by
      rw [hres_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
    rw [hv_zero, sub_zero, he₀_norm, mul_one, hres_norm] at hbound
    linarith
  exact ⟨hg_conv, hslater, ⟨0, h0_mem⟩, hC_closed, hC_conv, hmono, hpseudo, hminty, hval,
    ⟨0, hsol0⟩, he₀_mem, he₀_op, hno_cand⟩

end LinesearchCounterexample

/-! ### 4. Tseng Single-Projection Extragradient Step and Squared-Norm Contraction -/

section TsengStepDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tseng's single-projection extragradient update
`tsengExtragradStep C lam w u v = P_C (w - lam • u) - lam • (v - u)`. -/
noncomputable def tsengExtragradStep (C : Set E) (lam : ℝ) (w u v : E) : E :=
  Metric.nearestPointProj C (w - lam • u) - lam • (v - u)

theorem tsengExtragradStep_def (C : Set E) (lam : ℝ) (w u v : E) :
    tsengExtragradStep C lam w u v = Metric.nearestPointProj C (w - lam • u) - lam • (v - u) := rfl

@[simp, grind =] theorem tsengExtragradStep_apply (C : Set E) (lam : ℝ) (w u v : E) :
    tsengExtragradStep C lam w u v = Metric.nearestPointProj C (w - lam • u) - lam • (v - u) := rfl

/-- Fixed-point collapse of `tsengExtragradStep` when the projected residual vanishes: if `0 < lam`,
`lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖`, and `projResidual C lam w u = 0`, then `v = u`,
`Metric.nearestPointProj C (w - lam • u) = w`, and `tsengExtragradStep C lam w u v = w`. -/
theorem tsengExtragradStep_eq_self_of_projResidual_eq_zero {C : Set E} {lam μ : ℝ} {w u v : E}
    (hlam : 0 < lam) (hbound : lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖)
    (hres : projResidual C lam w u = 0) :
    v = u ∧ Metric.nearestPointProj C (w - lam • u) = w ∧
      tsengExtragradStep C lam w u v = w := by
  have hbound0 : lam * ‖u - v‖ ≤ 0 := by
    simpa only [hres, norm_zero, mul_zero] using hbound
  have huv_le : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right hbound0 hlam
  have hv : v = u := (sub_eq_zero.mp (norm_le_zero_iff.mp huv_le)).symm
  have hproj : Metric.nearestPointProj C (w - lam • u) = w :=
    (sub_eq_zero.mp (projResidual_apply C lam w u ▸ hres)).symm
  refine ⟨hv, hproj, ?_⟩
  rw [tsengExtragradStep_apply, hproj, hv, sub_self, smul_zero, sub_zero]

/-- Distance bound between `tsengExtragradStep` and `P_C (w - lam • u)`: if `0 ≤ lam` and
`lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖`, then
`‖tsengExtragradStep C lam w u v - P_C (w - lam • u)‖ ≤ μ * ‖projResidual C lam w u‖`. -/
theorem norm_tsengExtragradStep_sub_proj_le {C : Set E} {lam μ : ℝ} {w u v : E}
    (hlam : 0 ≤ lam) (hbound : lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖) :
    ‖tsengExtragradStep C lam w u v - Metric.nearestPointProj C (w - lam • u)‖ ≤
      μ * ‖projResidual C lam w u‖ := by
  have hsub : tsengExtragradStep C lam w u v - Metric.nearestPointProj C (w - lam • u) =
      -(lam • (v - u)) := by
    rw [tsengExtragradStep_apply]
    abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hlam, norm_sub_rev]
  exact hbound

/-- Total step-displacement bound from `w` to `tsengExtragradStep C lam w u v`: if `0 ≤ lam` and
`lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖`, then
`‖tsengExtragradStep C lam w u v - w‖ ≤ (1 + μ) * ‖projResidual C lam w u‖`. -/
theorem norm_tsengExtragradStep_sub_le {C : Set E} {lam μ : ℝ} {w u v : E}
    (hlam : 0 ≤ lam) (hbound : lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖) :
    ‖tsengExtragradStep C lam w u v - w‖ ≤ (1 + μ) * ‖projResidual C lam w u‖ := by
  set y := Metric.nearestPointProj C (w - lam • u)
  have hyw : ‖y - w‖ = ‖projResidual C lam w u‖ := by
    rw [projResidual_apply, norm_sub_rev]
  have hsplit : tsengExtragradStep C lam w u v - w =
      (tsengExtragradStep C lam w u v - y) + (y - w) := by abel
  calc ‖tsengExtragradStep C lam w u v - w‖
      ≤ ‖tsengExtragradStep C lam w u v - y‖ + ‖y - w‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ μ * ‖projResidual C lam w u‖ + ‖projResidual C lam w u‖ := by
        linarith [norm_tsengExtragradStep_sub_proj_le hlam hbound, hyw]
    _ = (1 + μ) * ‖projResidual C lam w u‖ := by ring

/-- Specialization of `norm_tsengExtragradStep_sub_proj_le` to an `IsLinesearchCandidate` with
`0 ≤ γ`. -/
theorem IsLinesearchCandidate.norm_tsengExtragradStep_sub_proj_le {C : Set E} {A : E → Set E}
    {μ γ : ℝ} {w u : E} {m : ℕ} {v : E} (hγ : 0 ≤ γ)
    (hcand : IsLinesearchCandidate C A μ γ w u m v) :
    ‖tsengExtragradStep C (γ ^ m) w u v - Metric.nearestPointProj C (w - (γ ^ m) • u)‖ ≤
      μ * ‖projResidual C (γ ^ m) w u‖ :=
  Papers.«arxiv_2011_12825».norm_tsengExtragradStep_sub_proj_le (pow_nonneg hγ m) hcand.2

/-- Specialization of `norm_tsengExtragradStep_sub_le` to an `IsLinesearchCandidate` with
`0 ≤ γ`. -/
theorem IsLinesearchCandidate.norm_tsengExtragradStep_sub_le {C : Set E} {A : E → Set E} {μ γ : ℝ}
    {w u : E} {m : ℕ} {v : E} (hγ : 0 ≤ γ) (hcand : IsLinesearchCandidate C A μ γ w u m v) :
    ‖tsengExtragradStep C (γ ^ m) w u v - w‖ ≤ (1 + μ) * ‖projResidual C (γ ^ m) w u‖ :=
  Papers.«arxiv_2011_12825».norm_tsengExtragradStep_sub_le (pow_nonneg hγ m) hcand.2

end TsengStepDefs

section TsengStepHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fundamental squared-norm contraction inequality for Tseng's single-projection extragradient
step: in a complete real inner product space, if `C` is nonempty, closed, and convex,
`HasMintySolutionProperty C A`, `0 ≤ lam`, `v ∈ A (P_C (w - lam • u))`,
`lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖`, and `xStar ∈ mviSolutionSet C A`, then
`‖tsengExtragradStep C lam w u v - xStar‖ ^ 2 ≤
  ‖w - xStar‖ ^ 2 - (1 - μ ^ 2) * ‖projResidual C lam w u‖ ^ 2`. -/
theorem norm_tsengExtragradStep_sub_sq_le {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {A : E → Set E} (hMinty : HasMintySolutionProperty C A) {lam μ : ℝ}
    (hlam : 0 ≤ lam) {w u v xStar : E}
    (hv : v ∈ A (Metric.nearestPointProj C (w - lam • u)))
    (hbound : lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖)
    (hxStar : xStar ∈ mviSolutionSet C A) :
    ‖tsengExtragradStep C lam w u v - xStar‖ ^ 2 ≤
      ‖w - xStar‖ ^ 2 - (1 - μ ^ 2) * ‖projResidual C lam w u‖ ^ 2 := by
  set y : E := Metric.nearestPointProj C (w - lam • u)
  set r : E := projResidual C lam w u
  have hyC : y ∈ C := nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv (w - lam • u)
  have hxStarC : xStar ∈ C := mviSolutionSet_subset C A hxStar
  have hr_eq : w - y = r := (projResidual_apply C lam w u).symm
  have hexp_step : ‖tsengExtragradStep C lam w u v - xStar‖ ^ 2 =
      ‖y - xStar‖ ^ 2 - 2 * lam * inner ℝ (v - u) (y - xStar) + lam ^ 2 * ‖u - v‖ ^ 2 := by
    have hsub : tsengExtragradStep C lam w u v - xStar = (y - xStar) - lam • (v - u) := by
      rw [tsengExtragradStep_apply]
      abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, norm_sub_rev v u, real_inner_comm (y - xStar) (v - u)]
    ring
  have hexp_three : ‖y - xStar‖ ^ 2 =
      ‖w - xStar‖ ^ 2 - ‖r‖ ^ 2 + 2 * inner ℝ (y - w) (y - xStar) := by
    have hsplit : w - xStar = r + (y - xStar) := by rw [← hr_eq]; abel
    have hsq := norm_add_sq_real r (y - xStar)
    have hinner_neg : inner ℝ r (y - xStar) = -inner ℝ (y - w) (y - xStar) := by
      rw [← hr_eq, ← inner_neg_left, neg_sub]
    rw [← hsplit, hinner_neg] at hsq
    linarith
  have hproj_ineq : inner ℝ (y - w) (y - xStar) ≤ -lam * inner ℝ u (y - xStar) := by
    have h0 := inner_sub_nearestPointProj_le_zero hC_ne hC_closed hC_conv (w - lam • u) hxStarC
    change inner ℝ ((w - lam • u) - y) (xStar - y) ≤ 0 at h0
    have h1 : (w - lam • u) - y = -((y - w) + lam • u) := by abel
    have h2 : xStar - y = -(y - xStar) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
      real_inner_smul_left] at h0
    linarith
  have hminty_ineq : 0 ≤ inner ℝ v (y - xStar) :=
    hasMintySolutionProperty_iff.mp hMinty y hyC v hv xStar hxStar
  have hlam_minty : 0 ≤ lam * inner ℝ v (y - xStar) := mul_nonneg hlam hminty_ineq
  have hbound_sq : lam ^ 2 * ‖u - v‖ ^ 2 ≤ μ ^ 2 * ‖r‖ ^ 2 := by
    have hnonneg : 0 ≤ lam * ‖u - v‖ := mul_nonneg hlam (norm_nonneg _)
    nlinarith
  have hinner_sub : inner ℝ (v - u) (y - xStar) =
      inner ℝ v (y - xStar) - inner ℝ u (y - xStar) := inner_sub_left v u (y - xStar)
  rw [hexp_step, hexp_three, hinner_sub]
  nlinarith

/-- Step-displacement squared-norm contraction for `tsengExtragradStep`: under the hypotheses of
`norm_tsengExtragradStep_sub_sq_le` together with `-1 < μ` and `μ ≤ 1`,
`‖tsengExtragradStep C lam w u v - xStar‖ ^ 2 ≤
  ‖w - xStar‖ ^ 2 - (2 / (μ + 1) - 1) * ‖tsengExtragradStep C lam w u v - w‖ ^ 2`. -/
theorem norm_tsengExtragradStep_sub_sq_le_sub_self {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hMinty : HasMintySolutionProperty C A) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ0 : -1 < μ)
    (hμ1 : μ ≤ 1) {w u v xStar : E}
    (hv : v ∈ A (Metric.nearestPointProj C (w - lam • u)))
    (hbound : lam * ‖u - v‖ ≤ μ * ‖projResidual C lam w u‖)
    (hxStar : xStar ∈ mviSolutionSet C A) :
    ‖tsengExtragradStep C lam w u v - xStar‖ ^ 2 ≤
      ‖w - xStar‖ ^ 2 - (2 / (μ + 1) - 1) * ‖tsengExtragradStep C lam w u v - w‖ ^ 2 := by
  have hsq := norm_tsengExtragradStep_sub_sq_le hC_ne hC_closed hC_conv hMinty hlam hv hbound hxStar
  have hdisp := norm_tsengExtragradStep_sub_le hlam hbound
  have hdisp_sq : ‖tsengExtragradStep C lam w u v - w‖ ^ 2 ≤
      (1 + μ) ^ 2 * ‖projResidual C lam w u‖ ^ 2 := by
    have hnn : 0 ≤ ‖tsengExtragradStep C lam w u v - w‖ := norm_nonneg _
    nlinarith
  have h1μ_pos : 0 < μ + 1 := by linarith
  have hcoeff_nn : 0 ≤ 2 / (μ + 1) - 1 := by
    rw [sub_nonneg, le_div_iff₀ h1μ_pos]
    linarith
  have htau_eq : (2 / (μ + 1) - 1) * (1 + μ) ^ 2 = 1 - μ ^ 2 := by
    field_simp [h1μ_pos.ne']
    ring
  have hterm : (2 / (μ + 1) - 1) * ‖tsengExtragradStep C lam w u v - w‖ ^ 2 ≤
      (1 - μ ^ 2) * ‖projResidual C lam w u‖ ^ 2 := by
    calc (2 / (μ + 1) - 1) * ‖tsengExtragradStep C lam w u v - w‖ ^ 2
        ≤ (2 / (μ + 1) - 1) * ((1 + μ) ^ 2 * ‖projResidual C lam w u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdisp_sq hcoeff_nn
      _ = (1 - μ ^ 2) * ‖projResidual C lam w u‖ ^ 2 := by rw [← mul_assoc, htau_eq]
  linarith

/-- Specialization of `norm_tsengExtragradStep_sub_sq_le` to an `IsLinesearchCandidate` with
`0 ≤ γ`. -/
theorem IsLinesearchCandidate.norm_tsengExtragradStep_sub_sq_le {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : E → Set E}
    (hMinty : HasMintySolutionProperty C A) {μ γ : ℝ} (hγ : 0 ≤ γ) {w u : E} {m : ℕ} {v xStar : E}
    (hcand : IsLinesearchCandidate C A μ γ w u m v) (hxStar : xStar ∈ mviSolutionSet C A) :
    ‖tsengExtragradStep C (γ ^ m) w u v - xStar‖ ^ 2 ≤
      ‖w - xStar‖ ^ 2 - (1 - μ ^ 2) * ‖projResidual C (γ ^ m) w u‖ ^ 2 :=
  Papers.«arxiv_2011_12825».norm_tsengExtragradStep_sub_sq_le hC_ne hC_closed hC_conv hMinty
    (pow_nonneg hγ m) hcand.1 hcand.2 hxStar

end TsengStepHilbert

end Papers.«arxiv_2011_12825»
