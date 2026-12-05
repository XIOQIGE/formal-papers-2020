module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Salim, Anna Korba, Giulia Luise, "The
   Wasserstein Proximal Gradient Algorithm", arXiv:2002.03035v3, https://arxiv.org/abs/2002.03035.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Convex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.EulerLagrange

/-!
# Preliminaries on Optimal Transport, Euclidean Proximity Operators, and JKO Steps

Formalization under standard Lean axioms of the optimal transport, convex-analytic, and
Wasserstein variational preliminaries on `EuclideanSpace ℝ (Fin d)` and its quadratic Wasserstein
space `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`.

## Main declarations

* `Papers.arxiv_2002_03035.IsRegularWasserstein` and `Papers.arxiv_2002_03035.RegularWasserstein`:
  Lebesgue-absolutely continuous laws `μ ∈ P₂(ℝᵈ)`.
* `Papers.arxiv_2002_03035.memLp_id_wasserstein`, `Papers.arxiv_2002_03035.l2Inner`,
  `Papers.arxiv_2002_03035.l2NormSq`, and `Papers.arxiv_2002_03035.l2Norm`: square integrability of
  the identity and `L²(μ)` inner product and norm algebra.
* `Papers.arxiv_2002_03035.pushforwardL2` and transfer lemmas `integral_pushforwardL2`,
  `l2Inner_pushforwardL2`, and `l2NormSq_pushforwardL2`.
* `Papers.arxiv_2002_03035.dist_sq_eq_sInf_couplings` and `Papers.arxiv_2002_03035.otMap`:
  Kantorovich coupling formulation of `W₂²(μ, ν)` and the canonical Borel-measurable Brenier
  optimal transport map `T_μ^ν`.
* `Papers.arxiv_2002_03035.brenier_theorem`,
  `Papers.arxiv_2002_03035.brenier_potential_real_of_bounded_support`,
  `Papers.arxiv_2002_03035.not_exists_real_convex_brenier_potential`,
  `Papers.arxiv_2002_03035.brenier_formula`,
  `Papers.arxiv_2002_03035.otMap_ae_eq_gradient_of_convex`, and
  `Papers.arxiv_2002_03035.otMap_comp_otMap_ae_eq_id`: Brenier's existence, uniqueness, Monge
  minimization formula, converse optimality of convex gradients, and almost-everywhere inversion.
* `Papers.arxiv_2002_03035.euclidDomain` and `Papers.arxiv_2002_03035.euclidProx`: Euclidean
  effective domain, proximity operator, subdifferential optimality condition, and equivalence of
  the forward-backward Euler inclusion with the proximal-gradient step.
* `Papers.arxiv_2002_03035.effectiveDomain`, `Papers.arxiv_2002_03035.IsGenGeodesicallyConvex`,
  `Papers.arxiv_2002_03035.strongSubdiff`, and `Papers.arxiv_2002_03035.jko`: convexity along
  generalized geodesics, strong Fréchet subdifferentials in `P₂(ℝᵈ)`, and the JKO operator.

## Source correspondence

Read against `Preliminaries.tex` (Section 2 of `arXiv:2002.03035v3`):

* Subsection 2.1 (`Preliminaries.tex:6–11`): `wassersteinSpace_ext`, `IsRegularWasserstein`,
  `RegularWasserstein`, `memLp_id_wasserstein`, `l2Inner`, `l2NormSq`, `l2Norm`.
* Subsection 2.2 (`Preliminaries.tex:12–45`):
  - Transfer formula (`Preliminaries.tex:15–17`, Eq. (2)): `pushforwardL2`,
    `integral_pushforwardL2`, `l2Inner_pushforwardL2`, `l2NormSq_pushforwardL2`.
  - Coupling formulation (`Preliminaries.tex:19–22`, Eq. (3)): `couplings_nonempty`,
    `bddBelow_coupling_cost`, `isLeast_coupling_cost`, `dist_sq_eq_sInf_couplings`.
  - Brenier's theorem (Theorem 1 and Eq. (4), `Preliminaries.tex:29–43`): `otMap`,
    `brenier_theorem`, `brenier_potential_real_of_bounded_support`,
    `not_exists_real_convex_brenier_potential`, `brenier_formula`,
    `otMap_ae_eq_gradient_of_convex`, `otMap_ae_eq_of_convexOn_hasGradientAt`,
    `otMap_comp_otMap_ae_eq_id`.
* Subsection 2.3.1 (`Preliminaries.tex:51–113`, Eqs. (5), (7)–(11)): `euclidDomain`,
  `subdifferential_coe_eq_singleton_gradient`, `euclidProx`, `isMinOn_euclidProx`,
  `eq_euclidProx_iff_isMinOn`, `eq_euclidProx_iff_mem_subdifferential`, `forward_euler_iff`,
  `forward_backward_iff_euclidProx`.
* Subsection 2.3.2 (`Preliminaries.tex:115–190`, Eqs. (12)–(14)): `effectiveDomain`,
  `IsGenGeodesicallyConvex`, `IsGenGeodesicallyConvex.generalizedGeodesicallyConvex_zero`,
  `strongSubdiff`, `jko`, `jko_eq_moreauYosidaResolvent`,
  `subsingleton_jko_of_isGenGeodesicallyConvex`, `mem_strongSubdiff_of_mem_jko`.

## Formalization Notes

* In Theorem 1(1) (`Preliminaries.tex:31`), the Brenier potential is written as a globally finite
  convex function `f : ℝᵈ → ℝ` rather than a proper lower semicontinuous convex function
  `f : ℝᵈ → (-∞, +∞]` finite `μ`-almost everywhere (as in the cited reference
  Ambrosio–Gigli–Savaré, Section 6.2.3). When `μ` has bounded support and `ν` has unbounded
  support in `P₂(ℝ)` (`μ` uniform on `(0, 1)` pushed forward by `t ↦ -t^{-1/3}`), no globally
  real-valued convex function `f : ℝ → ℝ` satisfies `T_μ^ν = ∇f` `μ`-almost everywhere; see
  `not_exists_real_convex_brenier_potential`. The exact extended-real statement is proved in
  `brenier_theorem`, and global real-valuedness holds whenever `ν` has bounded support
  (`brenier_potential_real_of_bounded_support`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

namespace Papers.arxiv_2002_03035

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "P2[" d "]" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "meas[" d ", " μ "]" =>
  ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### Regular Wasserstein measures and `L²(μ)` calculus -/

/-- Extensionality for `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))` at the level of
underlying Borel measures. -/
theorem wassersteinSpace_ext {d : ℕ} {μ ν : P2[d]} (h : meas[d, μ] = meas[d, ν]) : μ = ν :=
  TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

/-- A distribution `μ` in the quadratic Wasserstein space over `ℝᵈ` is regular (`μ ∈ P₂ʳ(ℝᵈ)`) if
it is absolutely continuous with respect to Lebesgue measure `volume`. -/
def IsRegularWasserstein {d : ℕ} (μ : P2[d]) : Prop := meas[d, μ] ≪ volume

/-- Defining condition of `IsRegularWasserstein`. -/
theorem isRegularWasserstein_def {d : ℕ} (μ : P2[d]) :
    IsRegularWasserstein μ ↔ meas[d, μ] ≪ volume := by rfl

/-- Characterization of `IsRegularWasserstein` via absolute continuity with respect to `volume`. -/
@[grind =]
theorem isRegularWasserstein_iff {d : ℕ} {μ : P2[d]} :
    IsRegularWasserstein μ ↔ meas[d, μ] ≪ volume := by rfl

/-- Extract the underlying absolute continuity condition from `IsRegularWasserstein`. -/
theorem IsRegularWasserstein.absolutelyContinuous {d : ℕ} {μ : P2[d]}
    (hμ : IsRegularWasserstein μ) : meas[d, μ] ≪ volume := by exact hμ

/-- The set `P₂ʳ(ℝᵈ)` of regular probability distributions with finite second moment. -/
def RegularWasserstein (d : ℕ) : Set P2[d] := {μ | IsRegularWasserstein μ}

/-- Defining equation for `RegularWasserstein`. -/
theorem regularWasserstein_def (d : ℕ) :
    RegularWasserstein d = {μ | IsRegularWasserstein μ} := by rfl

/-- Membership in `RegularWasserstein d` is equivalent to `IsRegularWasserstein`. -/
@[simp, grind =]
theorem mem_regularWasserstein_iff {d : ℕ} {μ : P2[d]} :
    μ ∈ RegularWasserstein d ↔ IsRegularWasserstein μ := by rfl

/-- For every `μ ∈ P₂(ℝᵈ)`, the identity map belongs to `L²(μ)`. -/
theorem memLp_id_wasserstein {d : ℕ} (μ : P2[d]) : MemLp id 2 meas[d, μ] :=
  μ.hasFiniteMoment.memLp_id

/-- Lambda-form `MemLp` membership of the identity map `fun x ↦ x` for `μ ∈ P₂(ℝᵈ)`. -/
theorem memLp_fun_id_wasserstein {d : ℕ} (μ : P2[d]) : MemLp (fun x ↦ x) 2 meas[d, μ] :=
  memLp_id_wasserstein μ

/-- The `L²(μ)` inner product `⟨f, g⟩_μ = ∫ ⟪f x, g x⟫ dμ(x)` of vector fields on `ℝᵈ`. -/
def l2Inner {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) : ℝ := ∫ x, ⟪f x, g x⟫ ∂(meas[d, μ])

/-- The squared `L²(μ)` norm `‖f‖_μ² = ∫ ‖f x‖² dμ(x)` of a vector field on `ℝᵈ`. -/
def l2NormSq {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂(meas[d, μ])

/-- The `L²(μ)` norm `‖f‖_μ = √(∫ ‖f x‖² dμ(x))` of a vector field on `ℝᵈ`. -/
def l2Norm {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) : ℝ := Real.sqrt (l2NormSq μ f)

/-- Defining integral formula for `l2Inner`. -/
theorem l2Inner_def {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) :
    l2Inner μ f g = ∫ x, ⟪f x, g x⟫ ∂(meas[d, μ]) := by rfl

/-- Defining integral formula for `l2NormSq`. -/
theorem l2NormSq_def {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) :
    l2NormSq μ f = ∫ x, ‖f x‖ ^ 2 ∂(meas[d, μ]) := by rfl

/-- Defining square-root formula for `l2Norm`. -/
theorem l2Norm_def {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) :
    l2Norm μ f = Real.sqrt (l2NormSq μ f) := by rfl

/-- Nonnegativity of the squared `L²(μ)` norm. -/
theorem l2NormSq_nonneg {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) : 0 ≤ l2NormSq μ f := by
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of the `L²(μ)` norm. -/
theorem l2Norm_nonneg {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) : 0 ≤ l2Norm μ f := by
  exact Real.sqrt_nonneg _

/-- Squaring `l2Norm μ f` recovers `l2NormSq μ f`. -/
@[simp]
theorem l2Norm_sq {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) : l2Norm μ f ^ 2 = l2NormSq μ f := by
  exact Real.sq_sqrt (l2NormSq_nonneg μ f)

/-- The `L²(μ)` inner product of a vector field with itself equals `l2NormSq μ f`. -/
theorem l2Inner_self_eq_l2NormSq {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) :
    l2Inner μ f f = l2NormSq μ f := by
  simp only [l2Inner_def, l2NormSq_def, real_inner_self_eq_norm_sq]

/-- Symmetry of the `L²(μ)` inner product. -/
theorem l2Inner_comm {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) : l2Inner μ f g = l2Inner μ g f := by
  simp only [l2Inner_def, real_inner_comm]

/-- Left zero law for `l2Inner`. -/
@[simp]
theorem l2Inner_zero_left {d : ℕ} (μ : P2[d]) (g : E[d] → E[d]) : l2Inner μ 0 g = 0 := by
  simp [l2Inner_def]

/-- Right zero law for `l2Inner`. -/
@[simp]
theorem l2Inner_zero_right {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) : l2Inner μ f 0 = 0 := by
  simp [l2Inner_def]

/-- Squared `L²(μ)` norm of the zero vector field. -/
@[simp]
theorem l2NormSq_zero {d : ℕ} (μ : P2[d]) : l2NormSq μ 0 = 0 := by simp [l2NormSq_def]

/-- `L²(μ)` norm of the zero vector field. -/
@[simp]
theorem l2Norm_zero {d : ℕ} (μ : P2[d]) : l2Norm μ 0 = 0 := by simp [l2Norm_def]

/-- Almost-everywhere congruence of `l2Inner` in both arguments. -/
theorem l2Inner_congr_ae {d : ℕ} {μ : P2[d]} {f₁ f₂ g₁ g₂ : E[d] → E[d]}
    (hf : f₁ =ᵐ[meas[d, μ]] f₂) (hg : g₁ =ᵐ[meas[d, μ]] g₂) :
    l2Inner μ f₁ g₁ = l2Inner μ f₂ g₂ := by
  rw [l2Inner_def, l2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

/-- Almost-everywhere congruence of `l2NormSq`. -/
theorem l2NormSq_congr_ae {d : ℕ} {μ : P2[d]} {f₁ f₂ : E[d] → E[d]}
    (hf : f₁ =ᵐ[meas[d, μ]] f₂) : l2NormSq μ f₁ = l2NormSq μ f₂ := by
  rw [l2NormSq_def, l2NormSq_def]
  exact integral_congr_ae (hf.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere congruence of `l2Norm`. -/
theorem l2Norm_congr_ae {d : ℕ} {μ : P2[d]} {f₁ f₂ : E[d] → E[d]}
    (hf : f₁ =ᵐ[meas[d, μ]] f₂) : l2Norm μ f₁ = l2Norm μ f₂ := by
  rw [l2Norm_def, l2Norm_def, l2NormSq_congr_ae hf]

/-- A vector field in `MemLp f 2 m` has integrable squared norm. -/
theorem integrable_norm_sq_of_memLp {d : ℕ} {m : Measure E[d]} {f : E[d] → E[d]}
    (hf : MemLp f 2 m) : Integrable (fun x ↦ ‖f x‖ ^ 2) m :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- Two vector fields in `MemLp · 2 m` have integrable pointwise inner product. -/
theorem integrable_inner_of_memLp {d : ℕ} {m : Measure E[d]} {f g : E[d] → E[d]}
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) : Integrable (fun x ↦ ⟪f x, g x⟫) m := by
  refine ((integrable_norm_sq_of_memLp hf).add (integrable_norm_sq_of_memLp hg)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (f x) (g x), sq_nonneg (‖f x‖ - ‖g x‖)]

/-- Left additivity of `l2Inner` on `L²(μ)` vector fields (pointwise lambda form). -/
theorem l2Inner_fun_add_left {d : ℕ} {μ : P2[d]} {f₁ f₂ g : E[d] → E[d]}
    (hf₁ : MemLp f₁ 2 meas[d, μ]) (hf₂ : MemLp f₂ 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2Inner μ (fun x ↦ f₁ x + f₂ x) g = l2Inner μ f₁ g + l2Inner μ f₂ g := by
  simp only [l2Inner_def, inner_add_left]
  exact integral_add (integrable_inner_of_memLp hf₁ hg) (integrable_inner_of_memLp hf₂ hg)

/-- Left additivity of `l2Inner` on `L²(μ)` vector fields. -/
theorem l2Inner_add_left {d : ℕ} {μ : P2[d]} {f₁ f₂ g : E[d] → E[d]}
    (hf₁ : MemLp f₁ 2 meas[d, μ]) (hf₂ : MemLp f₂ 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2Inner μ (f₁ + f₂) g = l2Inner μ f₁ g + l2Inner μ f₂ g :=
  l2Inner_fun_add_left hf₁ hf₂ hg

/-- Right additivity of `l2Inner` on `L²(μ)` vector fields (pointwise lambda form). -/
theorem l2Inner_fun_add_right {d : ℕ} {μ : P2[d]} {f g₁ g₂ : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg₁ : MemLp g₁ 2 meas[d, μ]) (hg₂ : MemLp g₂ 2 meas[d, μ]) :
    l2Inner μ f (fun x ↦ g₁ x + g₂ x) = l2Inner μ f g₁ + l2Inner μ f g₂ := by
  rw [l2Inner_comm, l2Inner_fun_add_left hg₁ hg₂ hf, l2Inner_comm μ g₁, l2Inner_comm μ g₂]

/-- Right additivity of `l2Inner` on `L²(μ)` vector fields. -/
theorem l2Inner_add_right {d : ℕ} {μ : P2[d]} {f g₁ g₂ : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg₁ : MemLp g₁ 2 meas[d, μ]) (hg₂ : MemLp g₂ 2 meas[d, μ]) :
    l2Inner μ f (g₁ + g₂) = l2Inner μ f g₁ + l2Inner μ f g₂ :=
  l2Inner_fun_add_right hf hg₁ hg₂

/-- Left negation law for `l2Inner` (pointwise lambda form). -/
theorem l2Inner_fun_neg_left {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) :
    l2Inner μ (fun x ↦ -f x) g = -l2Inner μ f g := by
  simp only [l2Inner_def, inner_neg_left, integral_neg]

/-- Left negation law for `l2Inner`. -/
theorem l2Inner_neg_left {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) :
    l2Inner μ (-f) g = -l2Inner μ f g := l2Inner_fun_neg_left μ f g

/-- Right negation law for `l2Inner` (pointwise lambda form). -/
theorem l2Inner_fun_neg_right {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) :
    l2Inner μ f (fun x ↦ -g x) = -l2Inner μ f g := by
  simp only [l2Inner_def, inner_neg_right, integral_neg]

/-- Right negation law for `l2Inner`. -/
theorem l2Inner_neg_right {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) :
    l2Inner μ f (-g) = -l2Inner μ f g := l2Inner_fun_neg_right μ f g

/-- Left subtraction law for `l2Inner` on `L²(μ)` vector fields (pointwise lambda form). -/
theorem l2Inner_fun_sub_left {d : ℕ} {μ : P2[d]} {f₁ f₂ g : E[d] → E[d]}
    (hf₁ : MemLp f₁ 2 meas[d, μ]) (hf₂ : MemLp f₂ 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2Inner μ (fun x ↦ f₁ x - f₂ x) g = l2Inner μ f₁ g - l2Inner μ f₂ g := by
  simp only [l2Inner_def, inner_sub_left]
  exact integral_sub (integrable_inner_of_memLp hf₁ hg) (integrable_inner_of_memLp hf₂ hg)

/-- Left subtraction law for `l2Inner` on `L²(μ)` vector fields. -/
theorem l2Inner_sub_left {d : ℕ} {μ : P2[d]} {f₁ f₂ g : E[d] → E[d]}
    (hf₁ : MemLp f₁ 2 meas[d, μ]) (hf₂ : MemLp f₂ 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2Inner μ (f₁ - f₂) g = l2Inner μ f₁ g - l2Inner μ f₂ g :=
  l2Inner_fun_sub_left hf₁ hf₂ hg

/-- Right subtraction law for `l2Inner` on `L²(μ)` vector fields (pointwise lambda form). -/
theorem l2Inner_fun_sub_right {d : ℕ} {μ : P2[d]} {f g₁ g₂ : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg₁ : MemLp g₁ 2 meas[d, μ]) (hg₂ : MemLp g₂ 2 meas[d, μ]) :
    l2Inner μ f (fun x ↦ g₁ x - g₂ x) = l2Inner μ f g₁ - l2Inner μ f g₂ := by
  rw [l2Inner_comm, l2Inner_fun_sub_left hg₁ hg₂ hf, l2Inner_comm μ g₁, l2Inner_comm μ g₂]

/-- Right subtraction law for `l2Inner` on `L²(μ)` vector fields. -/
theorem l2Inner_sub_right {d : ℕ} {μ : P2[d]} {f g₁ g₂ : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg₁ : MemLp g₁ 2 meas[d, μ]) (hg₂ : MemLp g₂ 2 meas[d, μ]) :
    l2Inner μ f (g₁ - g₂) = l2Inner μ f g₁ - l2Inner μ f g₂ :=
  l2Inner_fun_sub_right hf hg₁ hg₂

/-- Left scalar-multiplication law for `l2Inner` (pointwise lambda form). -/
theorem l2Inner_fun_smul_left {d : ℕ} (μ : P2[d]) (c : ℝ) (f g : E[d] → E[d]) :
    l2Inner μ (fun x ↦ c • f x) g = c * l2Inner μ f g := by
  simp only [l2Inner_def, real_inner_smul_left, integral_const_mul]

/-- Left scalar-multiplication law for `l2Inner`. -/
theorem l2Inner_smul_left {d : ℕ} (μ : P2[d]) (c : ℝ) (f g : E[d] → E[d]) :
    l2Inner μ (c • f) g = c * l2Inner μ f g := l2Inner_fun_smul_left μ c f g

/-- Right scalar-multiplication law for `l2Inner` (pointwise lambda form). -/
theorem l2Inner_fun_smul_right {d : ℕ} (μ : P2[d]) (c : ℝ) (f g : E[d] → E[d]) :
    l2Inner μ f (fun x ↦ c • g x) = c * l2Inner μ f g := by
  simp only [l2Inner_def, real_inner_smul_right, integral_const_mul]

/-- Right scalar-multiplication law for `l2Inner`. -/
theorem l2Inner_smul_right {d : ℕ} (μ : P2[d]) (c : ℝ) (f g : E[d] → E[d]) :
    l2Inner μ f (c • g) = c * l2Inner μ f g := l2Inner_fun_smul_right μ c f g

/-- Quadratic expansion of `l2NormSq μ (fun x ↦ f x + g x)` for `f, g ∈ L²(μ)`. -/
theorem l2NormSq_fun_add {d : ℕ} {μ : P2[d]} {f g : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2NormSq μ (fun x ↦ f x + g x) = l2NormSq μ f + 2 * l2Inner μ f g + l2NormSq μ g := by
  have hfg : MemLp (fun x ↦ f x + g x) 2 meas[d, μ] := hf.add hg
  rw [← l2Inner_self_eq_l2NormSq, l2Inner_fun_add_left hf hg hfg,
    l2Inner_fun_add_right hf hf hg, l2Inner_fun_add_right hg hf hg,
    l2Inner_comm μ g f, l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq]
  ring

/-- Quadratic expansion of `l2NormSq μ (f + g)` for `f, g ∈ L²(μ)`. -/
theorem l2NormSq_add {d : ℕ} {μ : P2[d]} {f g : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2NormSq μ (f + g) = l2NormSq μ f + 2 * l2Inner μ f g + l2NormSq μ g :=
  l2NormSq_fun_add hf hg

/-- Quadratic expansion of `l2NormSq μ (fun x ↦ f x - g x)` for `f, g ∈ L²(μ)`. -/
theorem l2NormSq_fun_sub {d : ℕ} {μ : P2[d]} {f g : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2NormSq μ (fun x ↦ f x - g x) = l2NormSq μ f - 2 * l2Inner μ f g + l2NormSq μ g := by
  have hfg : MemLp (fun x ↦ f x - g x) 2 meas[d, μ] := hf.sub hg
  rw [← l2Inner_self_eq_l2NormSq, l2Inner_fun_sub_left hf hg hfg,
    l2Inner_fun_sub_right hf hf hg, l2Inner_fun_sub_right hg hf hg,
    l2Inner_comm μ g f, l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq]
  ring

/-- Quadratic expansion of `l2NormSq μ (f - g)` for `f, g ∈ L²(μ)`. -/
theorem l2NormSq_sub {d : ℕ} {μ : P2[d]} {f g : E[d] → E[d]}
    (hf : MemLp f 2 meas[d, μ]) (hg : MemLp g 2 meas[d, μ]) :
    l2NormSq μ (f - g) = l2NormSq μ f - 2 * l2Inner μ f g + l2NormSq μ g :=
  l2NormSq_fun_sub hf hg

/-- Negation invariance of `l2NormSq` (pointwise lambda form). -/
theorem l2NormSq_fun_neg {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) :
    l2NormSq μ (fun x ↦ -f x) = l2NormSq μ f := by
  simp only [l2NormSq_def, norm_neg]

/-- Negation invariance of `l2NormSq`. -/
theorem l2NormSq_neg {d : ℕ} (μ : P2[d]) (f : E[d] → E[d]) :
    l2NormSq μ (-f) = l2NormSq μ f := l2NormSq_fun_neg μ f

/-- Reversal symmetry `l2NormSq μ (fun x ↦ f x - g x) = l2NormSq μ (fun x ↦ g x - f x)`. -/
theorem l2NormSq_fun_sub_comm {d : ℕ} (μ : P2[d]) (f g : E[d] → E[d]) :
    l2NormSq μ (fun x ↦ f x - g x) = l2NormSq μ (fun x ↦ g x - f x) := by
  simp only [l2NormSq_def, norm_sub_rev]

/-- Homogeneity of `l2NormSq` under scalar multiplication (pointwise lambda form). -/
theorem l2NormSq_fun_smul {d : ℕ} (μ : P2[d]) (c : ℝ) (f : E[d] → E[d]) :
    l2NormSq μ (fun x ↦ c • f x) = c ^ 2 * l2NormSq μ f := by
  simp only [l2NormSq_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]

/-- Homogeneity of `l2NormSq` under scalar multiplication. -/
theorem l2NormSq_smul {d : ℕ} (μ : P2[d]) (c : ℝ) (f : E[d] → E[d]) :
    l2NormSq μ (c • f) = c ^ 2 * l2NormSq μ f := l2NormSq_fun_smul μ c f

/-! ### Pushforward in `P₂(ℝᵈ)`, coupling formulation of `W₂`, and Brenier's theorem -/

/-- Pushforward `T_# μ ∈ P₂(ℝᵈ)` of `μ ∈ P₂(ℝᵈ)` by a square-integrable map `T ∈ L²(μ)`. -/
def pushforwardL2 {d : ℕ} (μ : P2[d]) (T : E[d] → E[d]) (hT : MemLp T 2 meas[d, μ]) : P2[d] :=
  (TauCeti.exists_coe_eq_map_of_memLp hT).choose

/-- The underlying Borel measure of `pushforwardL2 μ T hT` is `μ.map T`. -/
@[simp]
theorem coe_pushforwardL2 {d : ℕ} (μ : P2[d]) (T : E[d] → E[d]) (hT : MemLp T 2 meas[d, μ]) :
    meas[d, pushforwardL2 μ T hT] = meas[d, μ].map T := by
  exact (TauCeti.exists_coe_eq_map_of_memLp hT).choose_spec

/-- `pushforwardL2` depends on the transport map only up to `μ`-almost everywhere equality. -/
theorem pushforwardL2_congr {d : ℕ} {μ : P2[d]} {T₁ T₂ : E[d] → E[d]}
    (hT₁ : MemLp T₁ 2 meas[d, μ]) (hT₂ : MemLp T₂ 2 meas[d, μ]) (h : T₁ =ᵐ[meas[d, μ]] T₂) :
    pushforwardL2 μ T₁ hT₁ = pushforwardL2 μ T₂ hT₂ :=
  wassersteinSpace_ext (by rw [coe_pushforwardL2, coe_pushforwardL2, Measure.map_congr h])

/-- Pushing `μ` forward by `id` yields `μ`. -/
@[simp]
theorem pushforwardL2_id {d : ℕ} (μ : P2[d])
    (hid : MemLp id 2 meas[d, μ] := memLp_id_wasserstein μ) :
    pushforwardL2 μ id hid = μ :=
  wassersteinSpace_ext (by rw [coe_pushforwardL2, Measure.map_id])

/-- Pushing `μ` forward by `fun x ↦ x` yields `μ`. -/
@[simp]
theorem pushforwardL2_fun_id {d : ℕ} (μ : P2[d])
    (hid : MemLp (fun x ↦ x) 2 meas[d, μ] := memLp_fun_id_wasserstein μ) :
    pushforwardL2 μ (fun x ↦ x) hid = μ :=
  pushforwardL2_id μ hid

/-- Pullback of `MemLp · 2` along a measure pushforward `ν = μ.map T`. -/
theorem memLp_comp_iff_of_map_eq {d : ℕ} {μ ν : P2[d]} {T f : E[d] → E[d]}
    (hT : AEMeasurable T meas[d, μ]) (hmap : meas[d, ν] = meas[d, μ].map T)
    (hf : AEStronglyMeasurable f meas[d, ν]) :
    MemLp (f ∘ T) 2 meas[d, μ] ↔ MemLp f 2 meas[d, ν] := by
  rw [hmap] at hf ⊢
  exact (memLp_map_measure_iff hf hT).symm

/-- Composition closure for `MemLp · 2` along `pushforwardL2`. -/
theorem memLp_comp_of_memLp_pushforwardL2 {d : ℕ} {μ : P2[d]} {T₁ T₂ : E[d] → E[d]}
    (hT₁ : MemLp T₁ 2 meas[d, μ]) (hT₂ : MemLp T₂ 2 meas[d, pushforwardL2 μ T₁ hT₁]) :
    MemLp (T₂ ∘ T₁) 2 meas[d, μ] :=
  (memLp_comp_iff_of_map_eq hT₁.aestronglyMeasurable.aemeasurable
    (coe_pushforwardL2 μ T₁ hT₁) hT₂.aestronglyMeasurable).2 hT₂

/-- Functoriality of `pushforwardL2` under map composition. -/
theorem pushforwardL2_comp {d : ℕ} {μ : P2[d]} {T₁ T₂ : E[d] → E[d]}
    (hT₁ : MemLp T₁ 2 meas[d, μ]) (hT₂ : MemLp T₂ 2 meas[d, pushforwardL2 μ T₁ hT₁])
    (hcomp : MemLp (T₂ ∘ T₁) 2 meas[d, μ] := memLp_comp_of_memLp_pushforwardL2 hT₁ hT₂) :
    pushforwardL2 (pushforwardL2 μ T₁ hT₁) T₂ hT₂ = pushforwardL2 μ (T₂ ∘ T₁) hcomp := by
  apply wassersteinSpace_ext
  rw [coe_pushforwardL2, coe_pushforwardL2, coe_pushforwardL2]
  have hT₂m : AEMeasurable T₂ (meas[d, μ].map T₁) := by
    rw [← coe_pushforwardL2 μ T₁ hT₁]
    exact hT₂.aestronglyMeasurable.aemeasurable
  exact AEMeasurable.map_map_of_aemeasurable hT₂m hT₁.aestronglyMeasurable.aemeasurable

/-- Transfer formula for Bochner integration against `pushforwardL2 μ T hT`. -/
theorem integral_pushforwardL2 {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : P2[d]) {T : E[d] → E[d]} (hT : MemLp T 2 meas[d, μ]) {φ : E[d] → F}
    (hφ : AEStronglyMeasurable φ meas[d, pushforwardL2 μ T hT]) :
    ∫ y, φ y ∂(meas[d, pushforwardL2 μ T hT]) = ∫ x, φ (T x) ∂(meas[d, μ]) := by
  rw [coe_pushforwardL2] at hφ ⊢
  exact integral_map hT.aestronglyMeasurable.aemeasurable hφ

/-- Transfer formula for `l2Inner` along a measure pushforward `ν = μ.map T`. -/
theorem l2Inner_comp_eq_of_map_eq {d : ℕ} {μ ν : P2[d]} {T f g : E[d] → E[d]}
    (hT : AEMeasurable T meas[d, μ]) (hmap : meas[d, ν] = meas[d, μ].map T)
    (hf : AEStronglyMeasurable f meas[d, ν]) (hg : AEStronglyMeasurable g meas[d, ν]) :
    l2Inner μ (f ∘ T) (g ∘ T) = l2Inner ν f g := by
  have hfg : AEStronglyMeasurable (fun y ↦ ⟪f y, g y⟫) meas[d, ν] := hf.inner hg
  rw [l2Inner_def, l2Inner_def]
  rw [hmap] at hfg ⊢
  exact (integral_map hT hfg).symm

/-- Transfer formula for `l2Inner` on `pushforwardL2 μ T hT`. -/
theorem l2Inner_pushforwardL2 {d : ℕ} (μ : P2[d]) {T f g : E[d] → E[d]}
    (hT : MemLp T 2 meas[d, μ]) (hf : AEStronglyMeasurable f meas[d, pushforwardL2 μ T hT])
    (hg : AEStronglyMeasurable g meas[d, pushforwardL2 μ T hT]) :
    l2Inner (pushforwardL2 μ T hT) f g = l2Inner μ (f ∘ T) (g ∘ T) :=
  (l2Inner_comp_eq_of_map_eq hT.aestronglyMeasurable.aemeasurable
    (coe_pushforwardL2 μ T hT) hf hg).symm

/-- Transfer formula for `l2NormSq` along a measure pushforward `ν = μ.map T`. -/
theorem l2NormSq_comp_eq_of_map_eq {d : ℕ} {μ ν : P2[d]} {T f : E[d] → E[d]}
    (hT : AEMeasurable T meas[d, μ]) (hmap : meas[d, ν] = meas[d, μ].map T)
    (hf : AEStronglyMeasurable f meas[d, ν]) :
    l2NormSq μ (f ∘ T) = l2NormSq ν f := by
  rw [← l2Inner_self_eq_l2NormSq, ← l2Inner_self_eq_l2NormSq]
  exact l2Inner_comp_eq_of_map_eq hT hmap hf hf

/-- Transfer formula for `l2NormSq` on `pushforwardL2 μ T hT`. -/
theorem l2NormSq_pushforwardL2 {d : ℕ} (μ : P2[d]) {T f : E[d] → E[d]}
    (hT : MemLp T 2 meas[d, μ]) (hf : AEStronglyMeasurable f meas[d, pushforwardL2 μ T hT]) :
    l2NormSq (pushforwardL2 μ T hT) f = l2NormSq μ (f ∘ T) :=
  (l2NormSq_comp_eq_of_map_eq hT.aestronglyMeasurable.aemeasurable
    (coe_pushforwardL2 μ T hT) hf).symm

/-- Upper bound `W₂²(T₁_# μ, T₂_# μ) ≤ ‖T₁ - T₂‖_μ²` via the joint pushforward coupling
`(T₁, T₂)_# μ`. -/
theorem dist_sq_le_l2NormSq_of_map_eq {d : ℕ} {μ ν₁ ν₂ : P2[d]} {T₁ T₂ : E[d] → E[d]}
    (hT₁ : MemLp T₁ 2 meas[d, μ]) (hT₂ : MemLp T₂ 2 meas[d, μ])
    (hmap₁ : meas[d, ν₁] = meas[d, μ].map T₁) (hmap₂ : meas[d, ν₂] = meas[d, μ].map T₂) :
    dist ν₁ ν₂ ^ 2 ≤ l2NormSq μ (fun x ↦ T₁ x - T₂ x) := by
  have hT₁m : AEMeasurable T₁ meas[d, μ] := hT₁.aestronglyMeasurable.aemeasurable
  have hT₂m : AEMeasurable T₂ meas[d, μ] := hT₂.aestronglyMeasurable.aemeasurable
  have hcoupl : TauCeti.IsCoupling (meas[d, μ].map fun x ↦ (T₁ x, T₂ x))
      meas[d, ν₁] meas[d, ν₂] := by
    rw [hmap₁, hmap₂]
    exact ⟨Measure.fst_map_prodMk₀ hT₁m hT₂m, Measure.snd_map_prodMk₀ hT₁m hT₂m⟩
  refine (TauCeti.WassersteinSpace.dist_sq_le_integral hcoupl).trans_eq ?_
  have hmeas : AEStronglyMeasurable (fun z : E[d] × E[d] ↦ ‖z.1 - z.2‖ ^ 2)
      (meas[d, μ].map fun x ↦ (T₁ x, T₂ x)) := by fun_prop
  rw [l2NormSq_def, integral_map (hT₁m.prodMk hT₂m) hmeas]

/-- Upper bound `W₂²(pushforwardL2 μ T₁, pushforwardL2 μ T₂) ≤ ‖T₁ - T₂‖_μ²`. -/
theorem dist_sq_pushforwardL2_le_l2NormSq {d : ℕ} (μ : P2[d]) {T₁ T₂ : E[d] → E[d]}
    (hT₁ : MemLp T₁ 2 meas[d, μ]) (hT₂ : MemLp T₂ 2 meas[d, μ]) :
    dist (pushforwardL2 μ T₁ hT₁) (pushforwardL2 μ T₂ hT₂) ^ 2 ≤
      l2NormSq μ (fun x ↦ T₁ x - T₂ x) :=
  dist_sq_le_l2NormSq_of_map_eq hT₁ hT₂ (coe_pushforwardL2 μ T₁ hT₁) (coe_pushforwardL2 μ T₂ hT₂)

/-- The set `Γ(μ, ν)` of couplings between any two distributions `μ, ν ∈ P₂(ℝᵈ)` is nonempty. -/
theorem couplings_nonempty {d : ℕ} (μ ν : P2[d]) :
    {υ | TauCeti.IsCoupling υ meas[d, μ] meas[d, ν]}.Nonempty :=
  ⟨meas[d, μ].prod meas[d, ν], TauCeti.isCoupling_prod _ _⟩

/-- The set of quadratic coupling costs `{∫ ‖x - y‖² dυ | υ ∈ Γ(μ, ν)}` is bounded below. -/
theorem bddBelow_coupling_cost {d : ℕ} (μ ν : P2[d]) :
    BddBelow ((fun υ ↦ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂υ) ''
      {υ | TauCeti.IsCoupling υ meas[d, μ] meas[d, ν]}) :=
  ⟨0, by rintro _ ⟨υ, -, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- `W₂²(μ, ν)` is the least quadratic cost among all couplings `υ ∈ Γ(μ, ν)`. -/
theorem isLeast_coupling_cost {d : ℕ} (μ ν : P2[d]) :
    IsLeast ((fun υ ↦ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂υ) ''
      {υ | TauCeti.IsCoupling υ meas[d, μ] meas[d, ν]}) (dist μ ν ^ 2) := by
  obtain ⟨υ₀, hυ₀⟩ := TauCeti.exists_isOptimalCoupling meas[d, μ] meas[d, ν]
    TauCeti.continuous_ofReal_norm_sub_sq_div_two.lowerSemicontinuous
  have hopt := TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hυ₀
  refine ⟨⟨υ₀, hopt.toIsCoupling, (TauCeti.WassersteinSpace.dist_sq_eq_integral hopt).symm⟩, ?_⟩
  rintro _ ⟨υ, hυ, rfl⟩
  exact TauCeti.WassersteinSpace.dist_sq_le_integral hυ

/-- Kantorovich coupling formula `W₂²(μ, ν) = inf_{υ ∈ Γ(μ, ν)} ∫ ‖x - y‖² dυ(x, y)`. -/
theorem dist_sq_eq_sInf_couplings {d : ℕ} (μ ν : P2[d]) :
    dist μ ν ^ 2 = sInf ((fun υ ↦ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂υ) ''
      {υ | TauCeti.IsCoupling υ meas[d, μ] meas[d, ν]}) :=
  (isLeast_coupling_cost μ ν).csInf_eq.symm

/-- Chosen extended-real Brenier potential for a regular source `μ ∈ P₂ʳ(ℝᵈ)` and target
`ν ∈ P₂(ℝᵈ)`. -/
private def brenierPotential {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    E[d] → EReal :=
  (TauCeti.exists_isKantorovichOptimalTransportMap_gradient hμ
    (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)).choose

/-- Defining properties of `brenierPotential`. -/
private theorem brenierPotential_spec {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ)
    (ν : P2[d]) :
    let u := brenierPotential hμ ν
    Convex ℝ {p : E[d] × ℝ | u p.1 ≤ p.2} ∧
      LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂meas[d, μ], (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) meas[d, μ] meas[d, ν]
        (∇ fun x ↦ (u x).toReal) ∧
      (∀ π, TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π
          meas[d, μ] meas[d, ν] ↔
        π = TauCeti.graphPlan (∇ fun x ↦ (u x).toReal) meas[d, μ]) ∧
      ∀ S, TauCeti.IsKantorovichOptimalTransportMap
          (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) meas[d, μ] meas[d, ν] S →
        S =ᵐ[meas[d, μ]] ∇ fun x ↦ (u x).toReal :=
  (TauCeti.exists_isKantorovichOptimalTransportMap_gradient hμ
    (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)).choose_spec

/-- Canonical Borel-measurable optimal transport map `T_μ^ν : ℝᵈ → ℝᵈ` from `μ` to `ν`: when
`μ ∈ P₂ʳ(ℝᵈ)`, the gradient of the real representative of a Brenier potential, and `id`
otherwise. -/
def otMap {d : ℕ} (μ ν : P2[d]) : E[d] → E[d] := by
  classical
  exact if hμ : IsRegularWasserstein μ then ∇ (fun x ↦ (brenierPotential hμ ν x).toReal) else id

/-- When `μ ∈ P₂ʳ(ℝᵈ)`, `otMap μ ν` unfolds to `∇ (fun x ↦ (brenierPotential hμ ν x).toReal)`. -/
private theorem otMap_of_isRegularWasserstein {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ)
    (ν : P2[d]) : otMap μ ν = ∇ (fun x ↦ (brenierPotential hμ ν x).toReal) := by
  rw [otMap]
  split_ifs
  rfl

/-- `otMap μ ν` is Borel-measurable for all `μ, ν ∈ P₂(ℝᵈ)`. -/
theorem measurable_otMap {d : ℕ} (μ ν : P2[d]) : Measurable (otMap μ ν) := by
  rw [otMap]
  split_ifs with hμ
  · exact TauCeti.measurable_gradient _
  · exact measurable_id

/-- For `μ ∈ P₂ʳ(ℝᵈ)`, `otMap μ ν` is a Kantorovich-optimal transport map for the half-squared
displacement cost `‖x - y‖² / 2`. -/
theorem isKantorovichOptimalTransportMap_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ)
    (ν : P2[d]) :
    TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      meas[d, μ] meas[d, ν] (otMap μ ν) := by
  rw [otMap_of_isRegularWasserstein hμ ν]
  exact (brenierPotential_spec hμ ν).2.2.2.2.1

/-- For `μ ∈ P₂ʳ(ℝᵈ)`, `otMap μ ν` pushes `μ` forward to `ν` as a `HasLaw` witness. -/
theorem hasLaw_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    HasLaw (otMap μ ν) meas[d, ν] meas[d, μ] :=
  (isKantorovichOptimalTransportMap_otMap hμ ν).toHasLaw

/-- For `μ ∈ P₂ʳ(ℝᵈ)`, the pushforward of `μ` by `otMap μ ν` equals `ν`. -/
theorem map_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    meas[d, μ].map (otMap μ ν) = meas[d, ν] :=
  (hasLaw_otMap hμ ν).map_eq

/-- For `μ ∈ P₂ʳ(ℝᵈ)`, `otMap μ ν` is measure-preserving from `μ` to `ν`. -/
theorem measurePreserving_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    MeasurePreserving (otMap μ ν) meas[d, μ] meas[d, ν] :=
  ⟨measurable_otMap μ ν, map_otMap hμ ν⟩

/-- For `μ ∈ P₂ʳ(ℝᵈ)`, the graph plan `(I, otMap μ ν)_# μ` is an optimal coupling for `edist²`. -/
theorem isOptimalCoupling_graphPlan_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ)
    (ν : P2[d]) :
    TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan (otMap μ ν) meas[d, μ]) meas[d, μ] meas[d, ν] :=
  TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
    ((TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      (hasLaw_otMap hμ ν)
      TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).1
      (isKantorovichOptimalTransportMap_otMap hμ ν))

/-- For `μ ∈ P₂ʳ(ℝᵈ)` and `ν ∈ P₂(ℝᵈ)`, the optimal transport map `otMap μ ν` belongs to `L²(μ)`. -/
theorem memLp_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    MemLp (otMap μ ν) 2 meas[d, μ] :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_otMap μ ν).aemeasurable).1
    (by rw [map_otMap hμ ν]; exact memLp_id_wasserstein ν)

/-- Pushing `μ ∈ P₂ʳ(ℝᵈ)` forward in `P₂(ℝᵈ)` by `otMap μ ν` yields `ν`. -/
@[simp]
theorem pushforwardL2_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d])
    (hT : MemLp (otMap μ ν) 2 meas[d, μ] := memLp_otMap hμ ν) :
    pushforwardL2 μ (otMap μ ν) hT = ν :=
  wassersteinSpace_ext (by rw [coe_pushforwardL2, map_otMap hμ ν])

/-- For `μ ∈ P₂ʳ(ℝᵈ)`, `W₂²(μ, ν) = ‖I - T_μ^ν‖_μ²`. -/
theorem dist_sq_eq_l2NormSq_sub_otMap {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ)
    (ν : P2[d]) : dist μ ν ^ 2 = l2NormSq μ (fun x ↦ x - otMap μ ν x) := by
  have hmeas : AEStronglyMeasurable (fun z : E[d] × E[d] ↦ ‖z.1 - z.2‖ ^ 2)
      (TauCeti.graphPlan (otMap μ ν) meas[d, μ]) := by fun_prop
  rw [TauCeti.WassersteinSpace.dist_sq_eq_integral (isOptimalCoupling_graphPlan_otMap hμ ν),
    TauCeti.integral_graphPlan (measurable_otMap μ ν).aemeasurable hmeas, l2NormSq_def]

/-- **Brenier's existence and uniqueness theorem**: for `μ ∈ P₂ʳ(ℝᵈ)` and `ν ∈ P₂(ℝᵈ)`, the graph
plan `(I, otMap μ ν)_# μ` is the unique optimal coupling for `W₂²(μ, ν)`, `otMap μ ν` is unique up
to `μ`-almost everywhere equality among maps whose graph plan is optimal, and there is a proper
lower semicontinuous convex potential `f : ℝᵈ → (-∞, +∞]` finite and differentiable `μ`-almost
everywhere with `otMap μ ν = ∇f` `μ`-almost everywhere. -/
theorem brenier_theorem {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    (∀ υ, TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) υ meas[d, μ] meas[d, ν] ↔
      υ = TauCeti.graphPlan (otMap μ ν) meas[d, μ]) ∧
    (∀ S : E[d] → E[d], HasLaw S meas[d, ν] meas[d, μ] →
      l2NormSq μ (fun x ↦ x - S x) = dist μ ν ^ 2 → S =ᵐ[meas[d, μ]] otMap μ ν) ∧
    ∃ f : E[d] → EReal, Convex ℝ {p : E[d] × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
      (∀ x, f x ≠ ⊥) ∧
      (∀ᵐ x ∂meas[d, μ], (∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (f x').toReal) x) ∧
      otMap μ ν =ᵐ[meas[d, μ]] ∇ (fun x ↦ (f x).toReal) := by
  have hspec := brenierPotential_spec hμ ν
  have hot := otMap_of_isRegularWasserstein hμ ν
  refine ⟨fun υ ↦ ?_, fun S hSlaw hScost ↦ ?_, brenierPotential hμ ν, hspec.1, hspec.2.1,
    hspec.2.2.1, hspec.2.2.2.1, .of_forall fun x ↦ congrFun hot x⟩
  · rw [hot, ← hspec.2.2.2.2.2.1 υ]
    exact ⟨TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two,
      TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two⟩
  · have hcoupl := TauCeti.isCoupling_graphPlan hSlaw
    have hmeas : AEStronglyMeasurable (fun z : E[d] × E[d] ↦ ‖z.1 - z.2‖ ^ 2)
        (TauCeti.graphPlan S meas[d, μ]) := by fun_prop
    have hint : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂TauCeti.graphPlan S meas[d, μ] = dist μ ν ^ 2 := by
      rw [TauCeti.integral_graphPlan hSlaw.aemeasurable hmeas, ← l2NormSq_def, hScost]
    have hopt := TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two
      (TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq hcoupl hint.le)
    have hK := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hSlaw
      TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).2 hopt
    rw [hot]
    exact hspec.2.2.2.2.2.2 S hK

/-- **Globally finite Brenier potential for bounded-support targets**: when `μ ∈ P₂ʳ(ℝᵈ)` and the
target `ν ∈ P₂(ℝᵈ)` has bounded support, there exists a globally real-valued convex function
`f : ℝᵈ → ℝ` such that `otMap μ ν = ∇f` `μ`-almost everywhere. -/
theorem brenier_potential_real_of_bounded_support {d : ℕ} {μ ν : P2[d]}
    (hμ : IsRegularWasserstein μ) (hbdd : Bornology.IsBounded meas[d, ν].support) :
    ∃ f : E[d] → ℝ, ConvexOn ℝ univ f ∧ otMap μ ν =ᵐ[meas[d, μ]] ∇ f := by
  classical
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E[d])).1 hbdd
  set R : ℝ := max R₀ 0
  set K : Set E[d] := Metric.closedBall (0 : E[d]) R
  have hKsub : meas[d, ν].support ⊆ K :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hspec := brenierPotential_spec hμ ν
  set u := brenierPotential hμ ν
  set T := otMap μ ν
  have hTu : T = ∇ (fun x ↦ (u x).toReal) := otMap_of_isRegularWasserstein hμ ν
  have hTK : ∀ᵐ x ∂meas[d, μ], T x ∈ K := by
    refine ae_of_ae_map (measurable_otMap μ ν).aemeasurable ?_
    rw [map_otMap hμ ν]
    have hsupp : ∀ᵐ y ∂meas[d, ν], y ∈ meas[d, ν].support := ae_iff.2 meas[d, ν].support_mem_ae
    exact hsupp.mono fun y hy ↦ hKsub hy
  have hTsub_u : ∀ᵐ x ∂meas[d, μ], T x ∈ TauCeti.subdifferential (innerₗ E[d]) u x := by
    filter_upwards [hspec.2.2.2.1] with x hx
    rw [hTu]
    exact TauCeti.gradient_toReal_mem_subdifferential hspec.1 hspec.2.2.1 hx.1.self_of_nhds hx.2
  have : (ae meas[d, μ]).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero meas[d, μ])
  obtain ⟨x₀, hx₀u, hx₀K⟩ := (hTsub_u.and hTK).exists
  set φ : E[d] → EReal :=
    fun y ↦ if y ∈ K then TauCeti.fenchelConjugate (innerₗ E[d]) u y else ⊤
  have hφ_ge : TauCeti.fenchelConjugate (innerₗ E[d]) u ≤ φ := fun y ↦ by
    simp only [φ]; split_ifs <;> simp
  set v : E[d] → EReal := TauCeti.fenchelConjugate (innerₗ E[d]) φ
  have hvconv : Convex ℝ {p : E[d] × ℝ | v p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ E[d]) φ
  have hφx₀ : φ (T x₀) ≠ ⊤ := by
    simp only [φ, hx₀K, ↓reduceIte]
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E[d]) hx₀u
  have hvbot : ∀ x, v x ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ E[d]) hφx₀
  have hux₀_top : u x₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E[d]) hx₀u
  have hux₀_bot : u x₀ ≠ ⊥ := hspec.2.2.1 x₀
  set r₀ : ℝ := (u x₀).toReal
  have hvtop : ∀ x : E[d], v x ≠ ⊤ := fun x ↦ by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (R * ‖x - x₀‖ + r₀)) ?_
    refine TauCeti.fenchelConjugate_le (innerₗ E[d]) fun y ↦ ?_
    by_cases hyK : y ∈ K
    · have hy_norm : ‖y‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hyK
      have hconj := TauCeti.sub_le_fenchelConjugate (innerₗ E[d]) u x₀ y
      rw [← EReal.coe_toReal hux₀_top hux₀_bot, ← EReal.coe_sub] at hconj
      have hφy : ((innerₗ E[d] x₀ y - r₀ : ℝ) : EReal) ≤ φ y := by
        simpa only [φ, hyK, ↓reduceIte] using hconj
      refine (EReal.sub_le_sub le_rfl hφy).trans ?_
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      simp only [innerₗ_apply_apply]
      have hinner : ⟪y, x⟫ - ⟪x₀, y⟫ = ⟪y, x - x₀⟫ := by
        rw [real_inner_comm y x₀, ← inner_sub_right]
      have hcs : ⟪y, x - x₀⟫ ≤ R * ‖x - x₀‖ :=
        (real_inner_le_norm y (x - x₀)).trans
          (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
      linarith
    · simp [φ, hyK]
  have hflip : (innerₗ E[d]).flip = innerₗ E[d] := by
    ext x y; simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
  have hTsub_v : ∀ᵐ x ∂meas[d, μ], T x ∈ TauCeti.subdifferential (innerₗ E[d]) v x := by
    filter_upwards [hTsub_u, hTK] with x hxu hxK
    simpa only [hflip] using
      TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le (innerₗ E[d]) hφ_ge
        (by simp [φ, hxK]) hxu
  set f : E[d] → ℝ := fun x ↦ (v x).toReal
  have hf_conv : ConvexOn ℝ univ f := by
    have hdom : {x : E[d] | v x ≠ ⊤} = univ := eq_univ_of_forall hvtop
    simpa only [hdom] using TauCeti.convexOn_toReal hvconv hvbot
  refine ⟨f, hf_conv, ?_⟩
  filter_upwards [hμ.ae_le (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal hvconv hvbot),
    hTsub_v] with x hxd hxs
  exact (TauCeti.gradient_toReal_eq_of_mem_subdifferential hxs (.of_forall hvtop)
    (hxd (hvtop x)).2).symm

/-- Isometric linear equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
private def realEquivEuclid1 : ℝ ≃ₗᵢ[ℝ] E[1] where
  toFun t := WithLp.toLp 2 fun _ ↦ t
  invFun x := x 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' _ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- **Counterexample to globally finite real Brenier potentials**: in dimension `d = 1`, there
exist `μ ∈ P₂ʳ(ℝ¹)` (uniform on `(0, 1)`) and `ν ∈ P₂(ℝ¹)` (pushforward of `μ` by `t ↦ -t^{-1/3}`)
such that no globally real-valued convex function `f : ℝ¹ → ℝ` satisfies `otMap μ ν = ∇f`
`μ`-almost everywhere. -/
theorem not_exists_real_convex_brenier_potential :
    ∃ μ ν : P2[1], IsRegularWasserstein μ ∧
      ¬ ∃ f : E[1] → ℝ, ConvexOn ℝ univ f ∧ otMap μ ν =ᵐ[meas[1, μ]] ∇ f := by
  classical
  set e : ℝ ≃ₗᵢ[ℝ] E[1] := realEquivEuclid1
  have he_symm_mp : MeasurePreserving e.symm (volume : Measure E[1]) (volume : Measure ℝ) :=
    e.symm.measurePreserving
  have he_mp : MeasurePreserving e (volume : Measure ℝ) (volume : Measure E[1]) :=
    e.measurePreserving
  set s : Set E[1] := e.symm ⁻¹' Ioo (0 : ℝ) 1
  have hs_meas : MeasurableSet s := measurableSet_Ioo.preimage e.symm.continuous.measurable
  have hs_bdd : Bornology.IsBounded s := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    have hxI : x 0 ∈ Ioo (0 : ℝ) 1 := hx
    rw [Metric.mem_closedBall, dist_zero_right, ← e.symm.norm_map x]
    change |x 0| ≤ 1
    rw [abs_of_pos hxI.1]
    exact hxI.2.le
  have hs_vol : (volume : Measure E[1]) s = 1 := by
    rw [he_symm_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    norm_num
  obtain ⟨μ, hμ_coe, -, hμ_reg⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2)
    hs_meas hs_bdd (by rw [hs_vol]; exact one_ne_zero) (by rw [hs_vol]; exact ENNReal.one_ne_top)
  have hμ_restrict : meas[1, μ] = (volume : Measure E[1]).restrict s := by
    rw [hμ_coe]
    refine Measure.ext fun t ht ↦ ?_
    rw [cond_apply hs_meas, hs_vol, inv_one, one_mul, Measure.restrict_apply ht, inter_comm]
  set Ω : Set E[1] := {x : E[1] | 0 ≤ x 0}
  set uReal : E[1] → ℝ := fun x ↦ -(3 / 2 : ℝ) * (x 0) ^ (2 / 3 : ℝ)
  have huReal_conv : ConvexOn ℝ Ω uReal := by
    have hc1 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) :=
      Real.concaveOn_rpow (by norm_num) (by norm_num)
    have hc2 : ConcaveOn ℝ Ω (fun x : E[1] ↦ (x 0) ^ (2 / 3 : ℝ)) :=
      hc1.comp_linearMap e.symm.toLinearMap
    simpa [uReal, neg_mul, mul_neg] using hc2.neg.smul (c := (3 / 2 : ℝ)) (by positivity)
  set u : E[1] → EReal := fun x ↦ if x ∈ Ω then (uReal x : EReal) else ⊤
  have hu_conv : Convex ℝ {p : E[1] × ℝ | u p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 huReal_conv
  have hu_bot : ∀ x, u x ≠ ⊥ := TauCeti.ite_ne_bot
  have hu_grad : ∀ x : E[1], 0 < x 0 →
      (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧
      HasGradientAt (fun x' ↦ (u x').toReal) (e (-((x 0) ^ (-(1 / 3 : ℝ))))) x := by
    intro x hx0
    have hnhds : {x' : E[1] | 0 < x' 0} ∈ 𝓝 x :=
      (isOpen_Ioi.preimage e.symm.continuous).mem_nhds hx0
    have hne_top : ∀ᶠ x' in 𝓝 x, u x' ≠ ⊤ := by
      filter_upwards [hnhds] with x' hx'; have hx'Ω : x' ∈ Ω := le_of_lt hx'; simp [u, hx'Ω]
    have hev_eq : (fun x' : E[1] ↦ (u x').toReal) =ᶠ[𝓝 x] uReal := by
      filter_upwards [hnhds] with x' hx'; have hx'Ω : x' ∈ Ω := le_of_lt hx'; simp [u, hx'Ω]
    have hd_real : HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * t ^ (2 / 3 : ℝ))
        (-((x 0) ^ (-(1 / 3 : ℝ)))) (x 0) := by
      have hrpow := (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hx0.ne')).const_mul
        (-(3 / 2 : ℝ))
      convert hrpow using 1
      have hexp : (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) := by norm_num
      rw [hexp]; ring
    have hfderiv_uReal : HasFDerivAt uReal
        (InnerProductSpace.toDual ℝ E[1] (e (-((x 0) ^ (-(1 / 3 : ℝ)))))) x := by
      have hcomp := hd_real.comp_hasFDerivAt x e.symm.toContinuousLinearMap.hasFDerivAt
      change HasFDerivAt uReal
        ((-((x 0) ^ (-(1 / 3 : ℝ)))) • e.symm.toContinuousLinearMap) x at hcomp
      have hlin_eq : (-((x 0) ^ (-(1 / 3 : ℝ)))) • e.symm.toContinuousLinearMap =
          InnerProductSpace.toDual ℝ E[1] (e (-((x 0) ^ (-(1 / 3 : ℝ))))) := by
        ext v
        rw [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
          ← e.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
        change (-((x 0) ^ (-(1 / 3 : ℝ)))) * v 0 = v 0 * (-((x 0) ^ (-(1 / 3 : ℝ))))
        ring
      rwa [← hlin_eq]
    exact ⟨hne_top, hasGradientAt_iff_hasFDerivAt.2 (hfderiv_uReal.congr_of_eventuallyEq hev_eq)⟩
  set T : E[1] → E[1] := ∇ (fun x' ↦ (u x').toReal)
  have hTm : Measurable T := TauCeti.measurable_gradient _
  have hT_on_pos : ∀ x : E[1], 0 < x 0 → T x = e (-((x 0) ^ (-(1 / 3 : ℝ)))) :=
    fun x hx0 ↦ (hu_grad x hx0).2.gradient
  have hs_ae : ∀ᵐ x ∂meas[1, μ], x 0 ∈ Ioo (0 : ℝ) 1 := hμ_coe ▸ ae_cond_mem hs_meas
  have hT_sq_int : Integrable (fun x ↦ ‖T x‖ ^ 2) meas[1, μ] := by
    have h_rpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
    have hmap_res : ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).map e = meas[1, μ] := by
      rw [hμ_restrict, ← he_mp.map_eq, Measure.restrict_map e.continuous.measurable hs_meas]
      rfl
    rw [← hmap_res, integrable_map_measure (hTm.norm.pow_const 2).aestronglyMeasurable
      e.continuous.measurable.aemeasurable]
    refine h_rpow_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hte : (e t) 0 = t := rfl
    rw [Function.comp_apply, hT_on_pos (e t) (hte ▸ ht.1), hte, e.norm_map, Real.norm_eq_abs,
      sq_abs, neg_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.1.le]
    norm_num
  have hT_memLp : MemLp T 2 meas[1, μ] :=
    (memLp_two_iff_integrable_sq_norm hTm.aestronglyMeasurable).2 hT_sq_int
  set ν := pushforwardL2 μ T hT_memLp
  have hT_law : HasLaw T meas[1, ν] meas[1, μ] :=
    ⟨hTm.aemeasurable, (coe_pushforwardL2 μ T hT_memLp).symm⟩
  have hu_diff_ae : ∀ᵐ x ∂meas[1, μ], u x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x := by
    filter_upwards [hs_ae] with x hx
    exact ⟨(hu_grad x hx.1).1.self_of_nhds, (hu_grad x hx.1).2.differentiableAt⟩
  have hot_ae : otMap μ ν =ᵐ[meas[1, μ]] T := by
    have hspec := brenierPotential_spec hμ_reg ν
    rw [otMap_of_isRegularWasserstein hμ_reg ν]
    exact TauCeti.gradient_ae_eq_gradient_of_hasLaw (memLp_id_wasserstein μ)
      (memLp_id_wasserstein ν) hμ_reg hspec.1 hspec.2.2.1
      (hspec.2.2.2.1.mono fun x hx ↦ ⟨hx.1.self_of_nhds, hx.2⟩)
      hspec.2.2.2.2.1.toHasLaw hu_conv hu_bot hu_diff_ae hT_law
  refine ⟨μ, ν, hμ_reg, ?_⟩
  rintro ⟨f, hf_conv, hf_ae⟩
  have hf_T : ∇ f =ᵐ[meas[1, μ]] T := hf_ae.symm.trans hot_ae
  have hf_epi : Convex ℝ {p : E[1] × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hf_conv
  have hf_diff_ae : ∀ᵐ x ∂meas[1, μ], DifferentiableAt ℝ f x := by
    filter_upwards [hμ_reg.ae_le (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal hf_epi
      fun z ↦ EReal.coe_ne_bot (f z))] with x hx
    simpa only [EReal.toReal_coe] using (hx (EReal.coe_ne_top (f x))).2
  have hae_all : ∀ᵐ x ∂meas[1, μ], x 0 ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ f x ∧ ∇ f x = T x :=
    hs_ae.and (hf_diff_ae.and hf_T)
  have : (ae meas[1, μ]).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero meas[1, μ])
  obtain ⟨x₀, -, hx₀_diff, -⟩ := hae_all.exists
  set y : E[1] := e (-1)
  set M : ℝ := |f y - f x₀| + ‖∇ f x₀‖ * (1 + ‖x₀‖)
  set B : ℝ := max M 1 + 1
  have hB_gt_one : 1 < B := by simp only [B]; linarith [le_max_right M 1]
  have hB_gt_M : M < B := by simp only [B]; linarith [le_max_left M 1]
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt_one
  set δ : ℝ := min (1 / 2 : ℝ) (B ^ (-(3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos hB_pos _)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set sδ : Set E[1] := e.symm ⁻¹' Ioo (0 : ℝ) δ
  have hsδ_meas : MeasurableSet sδ := measurableSet_Ioo.preimage e.symm.continuous.measurable
  have hsδ_sub : sδ ⊆ s := fun x hx ↦ ⟨hx.1, hx.2.trans hδ_lt_one⟩
  have hsδ_pos : meas[1, μ] sδ ≠ 0 := by
    rw [hμ_restrict, Measure.restrict_apply hsδ_meas, inter_eq_self_of_subset_left hsδ_sub,
      he_symm_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.2 hδ_pos
  have hx_exists : ∃ x ∈ sδ, x 0 ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ f x ∧ ∇ f x = T x := by
    by_contra! hnone
    have hnull := ae_iff.1 hae_all
    refine hsδ_pos (measure_mono_null ?_ hnull)
    intro x hx hae
    exact hnone x hx hae.1 hae.2.1 hae.2.2
  obtain ⟨x, hx_sδ, hx_Ioo, hx_diff, hx_grad⟩ := hx_exists
  have hx0_pos : 0 < x 0 := hx_sδ.1
  have hx0_lt_B : x 0 < B ^ (-(3 : ℝ)) := hx_sδ.2.trans_le (min_le_right _ _)
  have h_large : B < (x 0) ^ (-(1 / 3 : ℝ)) := by
    have hlt := Real.rpow_lt_rpow_of_neg hx0_pos hx0_lt_B (by norm_num : -(1 / 3 : ℝ) < 0)
    rw [← Real.rpow_mul hB_pos.le] at hlt
    norm_num at hlt
    simpa using hlt
  have h_upper : f y - f x ≤ M := by
    have htan₀ := hf_conv.inner_gradient_sub_le hx₀_diff x
    have hcs : -⟪∇ f x₀, x - x₀⟫ ≤ ‖∇ f x₀‖ * (1 + ‖x₀‖) := by
      have h1 : -⟪∇ f x₀, x - x₀⟫ ≤ |⟪∇ f x₀, x - x₀⟫| := neg_le_abs _
      have h2 : |⟪∇ f x₀, x - x₀⟫| ≤ ‖∇ f x₀‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
      have hnorm_x : ‖x‖ ≤ 1 := by
        rw [← e.symm.norm_map x]; change |x 0| ≤ 1
        rw [abs_of_pos hx0_pos]; exact hx_Ioo.2.le
      have h3 : ‖x - x₀‖ ≤ 1 + ‖x₀‖ := (norm_sub_le x x₀).trans (by linarith)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
    have hfy0 : f y - f x₀ ≤ |f y - f x₀| := le_abs_self _
    simp only [M]; linarith
  have h_lower : (x 0) ^ (-(1 / 3 : ℝ)) ≤ f y - f x := by
    have htan := hf_conv.inner_gradient_sub_le hx_diff y
    rw [hx_grad, hT_on_pos x hx0_pos] at htan
    have hinner : ⟪e (-((x 0) ^ (-(1 / 3 : ℝ)))), y - x⟫ =
        (x 0) ^ (-(1 / 3 : ℝ)) * (1 + x 0) := by
      rw [← e.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, map_sub]
      change (e.symm y - e.symm x) * (-((x 0) ^ (-(1 / 3 : ℝ)))) =
        (x 0) ^ (-(1 / 3 : ℝ)) * (1 + x 0)
      have hy0 : e.symm y = -1 := rfl
      have hx0' : e.symm x = x 0 := rfl
      rw [hy0, hx0']; ring
    rw [hinner] at htan
    nlinarith [Real.rpow_nonneg hx0_pos.le (-(1 / 3 : ℝ))]
  linarith

/-- `W₂²(μ, ν)` is the least quadratic displacement cost among measurable pushforward maps
`T_# μ = ν` when `μ ∈ P₂ʳ(ℝᵈ)`. -/
theorem isLeast_brenier_formula {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    IsLeast ((fun T ↦ l2NormSq μ (fun x ↦ x - T x)) ''
      {T | Measurable T ∧ meas[d, μ].map T = meas[d, ν]}) (dist μ ν ^ 2) := by
  refine ⟨⟨otMap μ ν, ⟨measurable_otMap μ ν, map_otMap hμ ν⟩,
    (dist_sq_eq_l2NormSq_sub_otMap hμ ν).symm⟩, ?_⟩
  rintro _ ⟨T, ⟨hTm, hTmap⟩, rfl⟩
  have hcoupl := TauCeti.isCoupling_graphPlan (μ := meas[d, μ]) (ν := meas[d, ν])
    ⟨hTm.aemeasurable, hTmap⟩
  have hmeas : AEStronglyMeasurable (fun z : E[d] × E[d] ↦ ‖z.1 - z.2‖ ^ 2)
      (TauCeti.graphPlan T meas[d, μ]) := by fun_prop
  refine (TauCeti.WassersteinSpace.dist_sq_le_integral hcoupl).trans_eq ?_
  dsimp only
  rw [TauCeti.integral_graphPlan hTm.aemeasurable hmeas, l2NormSq_def]

/-- **Brenier–Monge formula**: for `μ ∈ P₂ʳ(ℝᵈ)` and `ν ∈ P₂(ℝᵈ)`,
`W₂²(μ, ν) = ∫ ‖x - T_μ^ν(x)‖² dμ(x) = inf_{T_# μ = ν} ∫ ‖x - T(x)‖² dμ(x)`. -/
theorem brenier_formula {d : ℕ} {μ : P2[d]} (hμ : IsRegularWasserstein μ) (ν : P2[d]) :
    dist μ ν ^ 2 = l2NormSq μ (fun x ↦ x - otMap μ ν x) ∧
    dist μ ν ^ 2 = sInf ((fun T ↦ l2NormSq μ (fun x ↦ x - T x)) ''
      {T | Measurable T ∧ meas[d, μ].map T = meas[d, ν]}) :=
  ⟨dist_sq_eq_l2NormSq_sub_otMap hμ ν, (isLeast_brenier_formula hμ ν).csInf_eq.symm⟩

/-- **Converse of Brenier's theorem**: if `μ ∈ P₂ʳ(ℝᵈ)` and `g : ℝᵈ → ℝ` is convex, then `g` is
differentiable `μ`-almost everywhere, and whenever `ν = (∇g)_# μ` in `P₂(ℝᵈ)`, `otMap μ ν = ∇g`
`μ`-almost everywhere. -/
theorem otMap_ae_eq_gradient_of_convex {d : ℕ} {μ ν : P2[d]} (hμ : IsRegularWasserstein μ)
    {g : E[d] → ℝ} (hg : ConvexOn ℝ univ g) :
    (∀ᵐ x ∂meas[d, μ], DifferentiableAt ℝ g x) ∧
    (meas[d, ν] = meas[d, μ].map (∇ g) → otMap μ ν =ᵐ[meas[d, μ]] ∇ g) := by
  set u : E[d] → EReal := fun x ↦ (g x : EReal)
  have hu_conv : Convex ℝ {p : E[d] × ℝ | u p.1 ≤ p.2} := by
    simpa only [u, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg
  have hu_bot : ∀ x, u x ≠ ⊥ := fun x ↦ EReal.coe_ne_bot (g x)
  have hu_toReal : (fun x' : E[d] ↦ (u x').toReal) = g := funext fun x ↦ EReal.toReal_coe (g x)
  have hdiff : ∀ᵐ x ∂meas[d, μ], DifferentiableAt ℝ g x := by
    filter_upwards [hμ.ae_le (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal hu_conv
      hu_bot)] with x hx
    simpa only [hu_toReal] using (hx (EReal.coe_ne_top (g x))).2
  refine ⟨hdiff, fun hmap ↦ ?_⟩
  have hspec := brenierPotential_spec hμ ν
  rw [otMap_of_isRegularWasserstein hμ ν]
  have hlaw : HasLaw (∇ fun x ↦ (u x).toReal) meas[d, ν] meas[d, μ] := by
    rw [hu_toReal]
    exact ⟨(TauCeti.measurable_gradient g).aemeasurable, hmap.symm⟩
  have hudiff : ∀ᵐ x ∂meas[d, μ], u x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x := by
    filter_upwards [hdiff] with x hx
    exact ⟨EReal.coe_ne_top (g x), by rwa [hu_toReal]⟩
  simpa only [hu_toReal] using
    TauCeti.gradient_ae_eq_gradient_of_hasLaw (memLp_id_wasserstein μ) (memLp_id_wasserstein ν)
      hμ hspec.1 hspec.2.2.1 (hspec.2.2.2.1.mono fun x hx ↦ ⟨hx.1.self_of_nhds, hx.2⟩)
      hspec.2.2.2.2.1.toHasLaw hu_conv hu_bot hudiff hlaw

/-- Explicit-gradient variant of `otMap_ae_eq_gradient_of_convex`: if `g : ℝᵈ → ℝ` is convex with
`HasGradientAt g (G x) x` everywhere and `ν = pushforwardL2 μ G hGLp`, then `otMap μ ν =ᵐ[μ] G`. -/
theorem otMap_ae_eq_of_convexOn_hasGradientAt {d : ℕ} {μ ν : P2[d]}
    (hμ : IsRegularWasserstein μ) {g : E[d] → ℝ} {G : E[d] → E[d]} (hg : ConvexOn ℝ univ g)
    (hG : ∀ x, HasGradientAt g (G x) x) (hGLp : MemLp G 2 meas[d, μ])
    (hν : ν = pushforwardL2 μ G hGLp) :
    otMap μ ν =ᵐ[meas[d, μ]] G := by
  have hgrad_eq : ∇ g = G := funext fun x ↦ (hG x).gradient
  have hmap : meas[d, ν] = meas[d, μ].map (∇ g) := by rw [hν, coe_pushforwardL2, hgrad_eq]
  simpa only [hgrad_eq] using (otMap_ae_eq_gradient_of_convex hμ hg).2 hmap

/-- One-sided almost-everywhere inversion `T_ν^μ ∘ T_μ^ν =ᵐ[μ] id` when `μ, ν ∈ P₂ʳ(ℝᵈ)`. -/
theorem otMap_comp_otMap_ae_eq_id_left {d : ℕ} {μ ν : P2[d]}
    (hμ : IsRegularWasserstein μ) (hν : IsRegularWasserstein ν) :
    (otMap ν μ ∘ otMap μ ν) =ᵐ[meas[d, μ]] id := by
  obtain ⟨u, -, -, -, -, -, hT₁, hT₂, hcomp, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient_and_gradient_fenchelConjugate hμ hν
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)
  set T₁ := ∇ fun x ↦ (u x).toReal
  set T₂ := ∇ fun y ↦ (TauCeti.fenchelConjugate (innerₗ E[d]) u y).toReal
  have h₁ : T₁ =ᵐ[meas[d, μ]] otMap μ ν := by
    rw [otMap_of_isRegularWasserstein hμ ν]
    exact (brenierPotential_spec hμ ν).2.2.2.2.2.2 T₁ hT₁
  have h₂ : T₂ =ᵐ[meas[d, ν]] otMap ν μ := by
    rw [otMap_of_isRegularWasserstein hν μ]
    exact (brenierPotential_spec hν μ).2.2.2.2.2.2 T₂ hT₂
  have hpull : (T₂ ∘ otMap μ ν) =ᵐ[meas[d, μ]] (otMap ν μ ∘ otMap μ ν) :=
    (measurePreserving_otMap hμ ν).quasiMeasurePreserving.ae_eq_comp h₂
  have hcongr : (T₂ ∘ otMap μ ν) =ᵐ[meas[d, μ]] (T₂ ∘ T₁) :=
    h₁.symm.mono fun x hx ↦ congrArg T₂ hx
  exact hpull.symm.trans (hcongr.trans hcomp)

/-- **Brenier map inversion**: when both `μ` and `ν` belong to `P₂ʳ(ℝᵈ)`,
`T_ν^μ ∘ T_μ^ν =ᵐ[μ] id` and `T_μ^ν ∘ T_ν^μ =ᵐ[ν] id`. -/
theorem otMap_comp_otMap_ae_eq_id {d : ℕ} {μ ν : P2[d]}
    (hμ : IsRegularWasserstein μ) (hν : IsRegularWasserstein ν) :
    ((otMap ν μ ∘ otMap μ ν) =ᵐ[meas[d, μ]] id) ∧ ((otMap μ ν ∘ otMap ν μ) =ᵐ[meas[d, ν]] id) :=
  ⟨otMap_comp_otMap_ae_eq_id_left hμ hν, otMap_comp_otMap_ae_eq_id_left hν hμ⟩

/-! ### Euclidean effective domain, proximity operator, and forward-backward scheme -/

/-- Effective domain `D(G) = {x ∈ ℝᵈ | G(x) < ∞}` of an extended-real Euclidean functional. -/
def euclidDomain {d : ℕ} (G : E[d] → EReal) : Set E[d] := {x | G x < ⊤}

/-- Defining equation for `euclidDomain`. -/
theorem euclidDomain_def {d : ℕ} (G : E[d] → EReal) : euclidDomain G = {x | G x < ⊤} := by rfl

/-- Membership in `euclidDomain G` holds if and only if `G x ≠ ⊤`. -/
@[simp, grind =]
theorem mem_euclidDomain_iff {d : ℕ} {G : E[d] → EReal} {x : E[d]} :
    x ∈ euclidDomain G ↔ G x ≠ ⊤ := by
  rw [euclidDomain_def, Set.mem_ofPred_eq, lt_top_iff_ne_top]

/-- For a convex function `G : ℝᵈ → ℝ` differentiable at `x`, its subdifferential at `x` is the
singleton `{∇G(x)}`. -/
theorem subdifferential_coe_eq_singleton_gradient {d : ℕ} {G : E[d] → ℝ} {x : E[d]}
    (hconv : ConvexOn ℝ univ G) (hdiff : DifferentiableAt ℝ G x) :
    TauCeti.subdifferential (innerₗ E[d]) (fun z ↦ (G z : EReal)) x = {∇ G x} := by
  have hepi : Convex ℝ {p : E[d] × ℝ | (G p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
  have htoReal : (fun z : E[d] ↦ (G z : EReal).toReal) = G := funext fun z ↦ EReal.toReal_coe (G z)
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    have heq := TauCeti.gradient_toReal_eq_of_mem_subdifferential hy
      (.of_forall fun z ↦ EReal.coe_ne_top (G z)) (by simpa only [htoReal] using hdiff)
    simpa only [htoReal] using heq.symm
  · rintro rfl
    simpa only [htoReal] using TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun z ↦ EReal.coe_ne_bot (G z)) (EReal.coe_ne_top (G x))
      (by simpa only [htoReal] using hdiff)

/-- Euclidean proximity operator `prox_{γ G}(x) = argmin_{y ∈ ℝᵈ} (G(y) + ‖y - x‖² / (2γ))`. -/
def euclidProx {d : ℕ} (γ : ℝ) (G : E[d] → EReal) (x : E[d]) : E[d] :=
  TauCeti.proximalMap G γ.toNNReal x

/-- Defining formula for `euclidProx` in terms of `TauCeti.proximalMap`. -/
theorem euclidProx_def {d : ℕ} (γ : ℝ) (G : E[d] → EReal) (x : E[d]) :
    euclidProx γ G x = TauCeti.proximalMap G γ.toNNReal x := by rfl

/-- Unique minimizer characterization of `euclidProx`: `y = euclidProx γ G x` if and only if `y`
minimizes `z ↦ G(z) + ‖z - x‖² / (2γ)` on `ℝᵈ`. -/
theorem eq_euclidProx_iff_isMinOn {d : ℕ} {γ : ℝ} {G : E[d] → EReal}
    (hγ : 0 < γ) (hG : TauCeti.IsProper G) (hconv : Convex ℝ {p : E[d] × ℝ | G p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous G) {x y : E[d]} :
    y = euclidProx γ G x ↔
      IsMinOn (fun z ↦ G z + ((‖z - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ y := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  rw [euclidProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hG hconv hlsc hγnn,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  have hfun : (fun z ↦ G z + ((edist x z ^ 2 / (2 * γ.toNNReal) : ℝ≥0∞) : EReal)) =
      (fun z ↦ G z + ((‖z - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)) := by
    ext z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγnn, Real.coe_toNNReal γ hγ.le,
      dist_comm x z, dist_eq_norm]
  rw [hfun]

/-- `euclidProx γ G x` minimizes `y ↦ G(y) + ‖y - x‖² / (2γ)` on `ℝᵈ` for proper lower
semicontinuous convex `G` and `0 < γ`. -/
theorem isMinOn_euclidProx {d : ℕ} {γ : ℝ} {G : E[d] → EReal}
    (hγ : 0 < γ) (hG : TauCeti.IsProper G) (hconv : Convex ℝ {p : E[d] × ℝ | G p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous G) (x : E[d]) :
    IsMinOn (fun y ↦ G y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)) univ (euclidProx γ G x) :=
  (eq_euclidProx_iff_isMinOn hγ hG hconv hlsc).1 rfl

/-- First-order subdifferential characterization of the Euclidean proximal step (backward Euler
discretization): `y = euclidProx γ G x ↔ γ⁻¹ • (x - y) ∈ ∂G(y)`. -/
theorem eq_euclidProx_iff_mem_subdifferential {d : ℕ} {γ : ℝ} {G : E[d] → EReal}
    (hγ : 0 < γ) (hG : TauCeti.IsProper G) (hconv : Convex ℝ {p : E[d] × ℝ | G p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous G) {x y : E[d]} :
    y = euclidProx γ G x ↔ (γ⁻¹ • (x - y)) ∈ TauCeti.subdifferential (innerₗ E[d]) G y := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  rw [euclidProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hG hconv hlsc hγnn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hG hconv hγnn,
    Real.coe_toNNReal γ hγ.le]

/-- At `y = euclidProx γ G x`, the backward-Euler slope `γ⁻¹ • (x - y)` belongs to `∂G(y)`. -/
theorem smul_sub_euclidProx_mem_subdifferential {d : ℕ} {γ : ℝ} {G : E[d] → EReal}
    (hγ : 0 < γ) (hG : TauCeti.IsProper G) (hconv : Convex ℝ {p : E[d] × ℝ | G p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous G) (x : E[d]) :
    (γ⁻¹ • (x - euclidProx γ G x)) ∈
      TauCeti.subdifferential (innerₗ E[d]) G (euclidProx γ G x) :=
  (eq_euclidProx_iff_mem_subdifferential hγ hG hconv hlsc).1 rfl

/-- Equivalence of the Euclidean forward Euler step and explicit gradient descent for `0 < γ`. -/
theorem forward_euler_iff {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (F : E[d] → ℝ) (x y : E[d]) :
    γ⁻¹ • (y - x) = -∇ F x ↔ y = x - γ • ∇ F x := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  constructor
  · intro h
    have h1 := congrArg (γ • ·) h
    rw [smul_smul, mul_inv_cancel₀ hγ0, one_smul, smul_neg, sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  · rintro rfl
    rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hγ0, one_smul]

/-- **Equivalence of the Euclidean forward-backward Euler inclusion and proximal-gradient step**:
for `0 < γ` and proper lower semicontinuous convex `H`,
`γ⁻¹ • (x - y) - ∇ F x ∈ ∂H(y) ↔ y = euclidProx γ H (x - γ • ∇ F x)`. -/
theorem forward_backward_iff_euclidProx {d : ℕ} {γ : ℝ} (F : E[d] → ℝ) {H : E[d] → EReal}
    (hγ : 0 < γ) (hH : TauCeti.IsProper H) (hconv : Convex ℝ {p : E[d] × ℝ | H p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous H) {x y : E[d]} :
    (γ⁻¹ • (x - y) - ∇ F x) ∈ TauCeti.subdifferential (innerₗ E[d]) H y ↔
      y = euclidProx γ H (x - γ • ∇ F x) := by
  rw [eq_euclidProx_iff_mem_subdifferential hγ hH hconv hlsc]
  have halg : γ⁻¹ • ((x - γ • ∇ F x) - y) = γ⁻¹ • (x - y) - ∇ F x := by
    rw [show (x - γ • ∇ F x) - y = (x - y) - γ • ∇ F x by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  rw [halg]

/-! ### Generalized geodesic convexity, strong Fréchet subdifferentials, and JKO steps -/

/-- Effective domain `D(G) = {μ ∈ P₂(ℝᵈ) | G(μ) < ∞}` of a functional on the Wasserstein space. -/
def effectiveDomain {d : ℕ} (G : P2[d] → EReal) : Set P2[d] := {μ | G μ < ⊤}

/-- Defining equation for `effectiveDomain`. -/
theorem effectiveDomain_def {d : ℕ} (G : P2[d] → EReal) :
    effectiveDomain G = {μ | G μ < ⊤} := by rfl

/-- Membership in `effectiveDomain G` holds if and only if `G μ ≠ ⊤`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]} :
    μ ∈ effectiveDomain G ↔ G μ ≠ ⊤ := by
  rw [effectiveDomain_def, Set.mem_ofPred_eq, lt_top_iff_ne_top]

/-- Convexity of `G : P₂(ℝᵈ) → (-∞, +∞]` along generalized geodesics anchored at regular measures:
for all `μ, π ∈ P₂(ℝᵈ)`, `ν ∈ P₂ʳ(ℝᵈ)`, and `ε ∈ [0, 1]`,
`G((ε T_ν^π + (1 - ε) T_ν^μ)_# ν) ≤ ε G(π) + (1 - ε) G(μ)`. -/
def IsGenGeodesicallyConvex {d : ℕ} (G : P2[d] → EReal) : Prop :=
  ∀ (μ π ν : P2[d]) (hν : IsRegularWasserstein ν), ∀ ε ∈ Icc (0 : ℝ) 1,
    G (pushforwardL2 ν (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x)
      (((memLp_otMap hν π).const_smul ε).add ((memLp_otMap hν μ).const_smul (1 - ε)))) ≤
      (ε : EReal) * G π + ((1 - ε : ℝ) : EReal) * G μ

/-- Defining condition of `IsGenGeodesicallyConvex`. -/
theorem isGenGeodesicallyConvex_def {d : ℕ} (G : P2[d] → EReal) :
    IsGenGeodesicallyConvex G ↔
      ∀ (μ π ν : P2[d]) (hν : IsRegularWasserstein ν), ∀ ε ∈ Icc (0 : ℝ) 1,
        G (pushforwardL2 ν (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x)
          (((memLp_otMap hν π).const_smul ε).add ((memLp_otMap hν μ).const_smul (1 - ε)))) ≤
          (ε : EReal) * G π + ((1 - ε : ℝ) : EReal) * G μ := by rfl

/-- Apply `IsGenGeodesicallyConvex` with an arbitrary `MemLp` witness for the interpolated map. -/
theorem IsGenGeodesicallyConvex.apply_le {d : ℕ} {G : P2[d] → EReal}
    (hG : IsGenGeodesicallyConvex G) (μ π : P2[d]) {ν : P2[d]} (hν : IsRegularWasserstein ν)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hT : MemLp (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x) 2 meas[d, ν] :=
      (((memLp_otMap hν π).const_smul ε).add ((memLp_otMap hν μ).const_smul (1 - ε)))) :
    G (pushforwardL2 ν (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x) hT) ≤
      (ε : EReal) * G π + ((1 - ε : ℝ) : EReal) * G μ := by
  exact hG μ π ν hν ε hε

/-- Apply `IsGenGeodesicallyConvex` written in the perturbation form
`x ↦ otMap ν μ x + ε • (otMap ν π x - otMap ν μ x)`. -/
theorem IsGenGeodesicallyConvex.apply_le_add_smul_sub {d : ℕ} {G : P2[d] → EReal}
    (hG : IsGenGeodesicallyConvex G) (μ π : P2[d]) {ν : P2[d]} (hν : IsRegularWasserstein ν)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hT : MemLp (fun x ↦ otMap ν μ x + ε • (otMap ν π x - otMap ν μ x)) 2 meas[d, ν] :=
      (memLp_otMap hν μ).add (((memLp_otMap hν π).sub (memLp_otMap hν μ)).const_smul ε)) :
    G (pushforwardL2 ν (fun x ↦ otMap ν μ x + ε • (otMap ν π x - otMap ν μ x)) hT) ≤
      (ε : EReal) * G π + ((1 - ε : ℝ) : EReal) * G μ := by
  have heq : pushforwardL2 ν (fun x ↦ otMap ν μ x + ε • (otMap ν π x - otMap ν μ x)) hT =
      pushforwardL2 ν (fun x ↦ ε • otMap ν π x + (1 - ε) • otMap ν μ x)
        (((memLp_otMap hν π).const_smul ε).add ((memLp_otMap hν μ).const_smul (1 - ε))) :=
    pushforwardL2_congr hT _ (.of_forall fun x ↦ by module)
  rw [heq]
  exact hG.apply_le μ π hν hε

/-- Bridge from `IsGenGeodesicallyConvex G` to `TauCeti.GeneralizedGeodesicallyConvex 0 G ν` at any
regular basepoint `ν ∈ P₂ʳ(ℝᵈ)`, via the deterministic three-plan `(I, T_ν^{ν₀}, T_ν^{ν₁})_# ν`. -/
theorem IsGenGeodesicallyConvex.generalizedGeodesicallyConvex_zero {d : ℕ} {G : P2[d] → EReal}
    (hG : IsGenGeodesicallyConvex G) {ν : P2[d]} (hν : IsRegularWasserstein ν) :
    TauCeti.GeneralizedGeodesicallyConvex 0 G ν := by
  rw [TauCeti.generalizedGeodesicallyConvex_def]
  intro ν₀ ν₁ _ _
  have htriple : Measurable (fun x : E[d] ↦ (x, otMap ν ν₀ x, otMap ν ν₁ x)) :=
    measurable_id.prodMk ((measurable_otMap ν ν₀).prodMk (measurable_otMap ν ν₁))
  set γ₃ : Measure (E[d] × E[d] × E[d]) := meas[d, ν].map (fun x ↦ (x, otMap ν ν₀ x, otMap ν ν₁ x))
  have hleft_eq : γ₃.map (Prod.map id Prod.fst) = TauCeti.graphPlan (otMap ν ν₀) meas[d, ν] := by
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) htriple, TauCeti.graphPlan_def]; rfl
  have hright_eq : γ₃.map (Prod.map id Prod.snd) = TauCeti.graphPlan (otMap ν ν₁) meas[d, ν] := by
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) htriple, TauCeti.graphPlan_def]; rfl
  have hopt₀ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (by simpa only [ENNReal.toReal_ofNat] using
      isOptimalCoupling_graphPlan_otMap hν ν₀)
  have hopt₁ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (by simpa only [ENNReal.toReal_ofNat] using
      isOptimalCoupling_graphPlan_otMap hν ν₁)
  have hplan : TauCeti.IsGeneralizedGeodesicPlan 2 γ₃ meas[d, ν] meas[d, ν₀] meas[d, ν₁] :=
    ⟨hleft_eq ▸ hopt₀.1, hleft_eq ▸ hopt₀.2, hright_eq ▸ hopt₁.1, hright_eq ▸ hopt₁.2⟩
  refine ⟨γ₃, hplan, TauCeti.convexAlongGeneralizedGeodesicPlan_def.2 fun t ht ρ hρ ↦ ?_⟩
  have hgeo : TauCeti.generalizedGeodesic γ₃ t =
      meas[d, ν].map (fun x ↦ t • otMap ν ν₁ x + (1 - t) • otMap ν ν₀ x) := by
    rw [TauCeti.generalizedGeodesic_def, Measure.map_map (by fun_prop) htriple]
    congr 1; ext x; simp only [Function.comp_apply, add_comm]
  have hρ_eq : ρ = pushforwardL2 ν (fun x ↦ t • otMap ν ν₁ x + (1 - t) • otMap ν ν₀ x)
      (((memLp_otMap hν ν₁).const_smul t).add ((memLp_otMap hν ν₀).const_smul (1 - t))) :=
    wassersteinSpace_ext (by rw [hρ, hgeo, coe_pushforwardL2])
  rw [hρ_eq]
  have hle := hG.apply_le ν₀ ν₁ hν ht
  simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
  simpa only [add_comm ((t : EReal) * G ν₁)] using hle

/-- Strong Fréchet subdifferential `∂G(μ)` of a functional `G : P₂(ℝᵈ) → (-∞, +∞]` at `μ`: the set
of vector fields `ξ ∈ L²(μ)` with `G(μ)` finite such that for every `φ ∈ L²(μ)`,
`G(μ) + ε ⟨ξ, φ⟩_μ + o(ε) ≤ G((I + ε φ)_# μ)` as `ε → 0`. -/
def strongSubdiff {d : ℕ} (G : P2[d] → EReal) (μ : P2[d]) : Set (E[d] → E[d]) :=
  {ξ | G μ ≠ ⊥ ∧ G μ ≠ ⊤ ∧ MemLp ξ 2 meas[d, μ] ∧
    ∀ ⦃φ : E[d] → E[d]⦄ (hφ : MemLp φ 2 meas[d, μ]),
      ∃ r : ℝ → ℝ, r =o[𝓝 0] id ∧
        ∀ᶠ ε in 𝓝 (0 : ℝ),
          G μ + ((ε * l2Inner μ ξ φ + r ε : ℝ) : EReal) ≤
            G (pushforwardL2 μ (fun x ↦ x + ε • φ x)
              ((memLp_id_wasserstein μ).add (hφ.const_smul ε)))}

/-- Defining equation for `strongSubdiff`. -/
theorem strongSubdiff_def {d : ℕ} (G : P2[d] → EReal) (μ : P2[d]) :
    strongSubdiff G μ =
      {ξ | G μ ≠ ⊥ ∧ G μ ≠ ⊤ ∧ MemLp ξ 2 meas[d, μ] ∧
        ∀ ⦃φ : E[d] → E[d]⦄ (hφ : MemLp φ 2 meas[d, μ]),
          ∃ r : ℝ → ℝ, r =o[𝓝 0] id ∧
            ∀ᶠ ε in 𝓝 (0 : ℝ),
              G μ + ((ε * l2Inner μ ξ φ + r ε : ℝ) : EReal) ≤
                G (pushforwardL2 μ (fun x ↦ x + ε • φ x)
                  ((memLp_id_wasserstein μ).add (hφ.const_smul ε)))} := by rfl

/-- Membership characterization for `strongSubdiff G μ`. -/
@[simp]
theorem mem_strongSubdiff_iff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]} {ξ : E[d] → E[d]} :
    ξ ∈ strongSubdiff G μ ↔
      G μ ≠ ⊥ ∧ G μ ≠ ⊤ ∧ MemLp ξ 2 meas[d, μ] ∧
      ∀ ⦃φ : E[d] → E[d]⦄ (hφ : MemLp φ 2 meas[d, μ]),
        ∃ r : ℝ → ℝ, r =o[𝓝 0] id ∧
          ∀ᶠ ε in 𝓝 (0 : ℝ),
            G μ + ((ε * l2Inner μ ξ φ + r ε : ℝ) : EReal) ≤
              G (pushforwardL2 μ (fun x ↦ x + ε • φ x)
                ((memLp_id_wasserstein μ).add (hφ.const_smul ε))) := by rfl

/-- If `ξ ∈ strongSubdiff G μ`, then `G μ ≠ ⊥`. -/
theorem ne_bot_of_mem_strongSubdiff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]} {ξ : E[d] → E[d]}
    (hξ : ξ ∈ strongSubdiff G μ) : G μ ≠ ⊥ := by exact hξ.1

/-- If `ξ ∈ strongSubdiff G μ`, then `G μ ≠ ⊤`. -/
theorem ne_top_of_mem_strongSubdiff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]} {ξ : E[d] → E[d]}
    (hξ : ξ ∈ strongSubdiff G μ) : G μ ≠ ⊤ := by exact hξ.2.1

/-- If `ξ ∈ strongSubdiff G μ`, then `μ` belongs to `effectiveDomain G`. -/
theorem mem_effectiveDomain_of_mem_strongSubdiff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]}
    {ξ : E[d] → E[d]} (hξ : ξ ∈ strongSubdiff G μ) : μ ∈ effectiveDomain G :=
  mem_effectiveDomain_iff.2 (ne_top_of_mem_strongSubdiff hξ)

/-- Every strong Fréchet subgradient `ξ ∈ strongSubdiff G μ` belongs to `L²(μ)`. -/
theorem memLp_of_mem_strongSubdiff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]} {ξ : E[d] → E[d]}
    (hξ : ξ ∈ strongSubdiff G μ) : MemLp ξ 2 meas[d, μ] := by exact hξ.2.2.1

/-- Membership in `strongSubdiff G μ` is invariant under `μ`-almost everywhere equality. -/
theorem mem_strongSubdiff_congr_ae {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]}
    {ξ₁ ξ₂ : E[d] → E[d]} (h : ξ₁ =ᵐ[meas[d, μ]] ξ₂) :
    ξ₁ ∈ strongSubdiff G μ ↔ ξ₂ ∈ strongSubdiff G μ := by
  have hinner (φ : E[d] → E[d]) : l2Inner μ ξ₁ φ = l2Inner μ ξ₂ φ := l2Inner_congr_ae h .rfl
  constructor
  · rintro ⟨hbot, htop, hLp, hexp⟩
    exact ⟨hbot, htop, hLp.ae_eq h, fun φ hφ ↦ by simpa only [← hinner φ] using hexp hφ⟩
  · rintro ⟨hbot, htop, hLp, hexp⟩
    exact ⟨hbot, htop, hLp.ae_eq h.symm, fun φ hφ ↦ by simpa only [hinner φ] using hexp hφ⟩

/-- Quantitative `δ * |ε|` lower bound near `ε = 0` from membership in `strongSubdiff G μ`. -/
theorem eventually_le_of_mem_strongSubdiff {d : ℕ} {G : P2[d] → EReal} {μ : P2[d]}
    {ξ : E[d] → E[d]} (hξ : ξ ∈ strongSubdiff G μ) {φ : E[d] → E[d]}
    (hφ : MemLp φ 2 meas[d, μ]) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      G μ + ((ε * l2Inner μ ξ φ - δ * |ε| : ℝ) : EReal) ≤
        G (pushforwardL2 μ (fun x ↦ x + ε • φ x)
          ((memLp_id_wasserstein μ).add (hφ.const_smul ε))) := by
  obtain ⟨r, hr, hev⟩ := hξ.2.2.2 hφ
  filter_upwards [hr.bound hδ, hev] with ε hrε hle
  simp only [Real.norm_eq_abs, id_eq] at hrε
  have hr_lo : -δ * |ε| ≤ r ε := by linarith [neg_le_of_abs_le hrε]
  refine (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)).trans hle
  linarith

/-- Jordan–Kinderlehrer–Otto (JKO) operator
`JKO_{γ G}(μ) = argmin_{ν ∈ P₂(ℝᵈ)} (G(ν) + W₂²(ν, μ) / (2γ))`. -/
def jko {d : ℕ} (γ : ℝ) (G : P2[d] → EReal) (μ : P2[d]) : Set P2[d] :=
  {ν | IsMinOn (fun ρ ↦ G ρ + ((dist ρ μ ^ 2 / (2 * γ) : ℝ) : EReal)) univ ν}

/-- Defining equation for `jko`. -/
theorem jko_def {d : ℕ} (γ : ℝ) (G : P2[d] → EReal) (μ : P2[d]) :
    jko γ G μ =
      {ν | IsMinOn (fun ρ ↦ G ρ + ((dist ρ μ ^ 2 / (2 * γ) : ℝ) : EReal)) univ ν} := by rfl

/-- Membership in `jko γ G μ` is global minimality of `ρ ↦ G(ρ) + W₂²(ρ, μ) / (2γ)` on `P₂(ℝᵈ)`. -/
@[simp, grind =]
theorem mem_jko_iff {d : ℕ} {γ : ℝ} {G : P2[d] → EReal} {μ ν : P2[d]} :
    ν ∈ jko γ G μ ↔
      IsMinOn (fun ρ ↦ G ρ + ((dist ρ μ ^ 2 / (2 * γ) : ℝ) : EReal)) univ ν := by rfl

/-- For `0 < γ`, `jko γ G μ` coincides with `TauCeti.moreauYosidaResolvent G γ.toNNReal μ`. -/
theorem jko_eq_moreauYosidaResolvent {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (G : P2[d] → EReal)
    (μ : P2[d]) : jko γ G μ = TauCeti.moreauYosidaResolvent G γ.toNNReal μ := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  ext ν
  rw [mem_jko_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  have hfun : (fun ρ ↦ G ρ + ((dist ρ μ ^ 2 / (2 * γ) : ℝ) : EReal)) =
      (fun ρ ↦ G ρ + ((edist μ ρ ^ 2 / (2 * γ.toNNReal) : ℝ≥0∞) : EReal)) := by
    ext ρ
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγnn, Real.coe_toNNReal γ hγ.le, dist_comm μ ρ]
  rw [hfun]

/-- Every JKO minimizer `ν ∈ jko γ G μ` of a proper functional `G` with `0 < γ` lies in the
effective domain `G ν ≠ ⊤`. -/
theorem apply_ne_top_of_mem_jko {d : ℕ} {γ : ℝ} {G : P2[d] → EReal} {μ ν : P2[d]}
    (hγ : 0 < γ) (hG : TauCeti.IsProper G) (hν : ν ∈ jko γ G μ) : G ν ≠ ⊤ := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  rw [jko_eq_moreauYosidaResolvent hγ] at hν
  obtain ⟨ρ₀, hρ₀⟩ := hG.exists_ne_top
  refine TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent hν ?_
  refine ne_top_of_le_ne_top ?_ (TauCeti.moreauYosida_le G γ.toNNReal (edist_ne_top μ ρ₀))
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγnn]
  exact EReal.add_ne_top hρ₀ (EReal.coe_ne_top _)

/-- Two JKO minimizers `ν₀, ν₁ ∈ jko γ G μ` at a regular basepoint `μ ∈ P₂ʳ(ℝᵈ)` for a functional
`G` convex along generalized geodesics coincide as soon as `G ν₀` is finite. -/
theorem eq_of_mem_jko_of_isGenGeodesicallyConvex {d : ℕ} {γ : ℝ} {G : P2[d] → EReal}
    {μ ν₀ ν₁ : P2[d]} (hγ : 0 < γ) (hconv : IsGenGeodesicallyConvex G)
    (hμ : IsRegularWasserstein μ) (h₀ : ν₀ ∈ jko γ G μ) (h₁ : ν₁ ∈ jko γ G μ)
    (htop : G ν₀ ≠ ⊤) (hbot : G ν₀ ≠ ⊥) : ν₀ = ν₁ := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  rw [jko_eq_moreauYosidaResolvent hγ] at h₀ h₁
  exact (hconv.generalizedGeodesicallyConvex_zero hμ).eq_of_mem_moreauYosidaResolvent
    hγnn (by norm_num) h₀ h₁ htop hbot

/-- **Uniqueness of the JKO step**: for `0 < γ`, a proper functional `G` convex along generalized
geodesics, and a regular basepoint `μ ∈ P₂ʳ(ℝᵈ)`, `jko γ G μ` has at most one element. -/
theorem subsingleton_jko_of_isGenGeodesicallyConvex {d : ℕ} {γ : ℝ} {G : P2[d] → EReal}
    {μ : P2[d]} (hγ : 0 < γ) (hG : TauCeti.IsProper G) (hconv : IsGenGeodesicallyConvex G)
    (hμ : IsRegularWasserstein μ) : (jko γ G μ).Subsingleton := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  rw [jko_eq_moreauYosidaResolvent hγ]
  exact (hconv.generalizedGeodesicallyConvex_zero hμ).subsingleton_moreauYosidaResolvent
    hγnn (by norm_num) hG.ne_bot hG.exists_ne_top

/-- Quadratic remainder helper `c * ε² = o(ε)` as `ε → 0`. -/
private theorem isLittleO_const_mul_sq_id (c : ℝ) :
    (fun ε : ℝ ↦ c * ε ^ 2) =o[𝓝 (0 : ℝ)] id := by
  refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
  by_cases hc : c = 0
  · exact .of_forall fun ε ↦ by rw [hc, zero_mul, norm_zero]; positivity
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hc_pos)] with ε hε
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, id_eq, abs_mul, abs_pow] at hε ⊢
    have hcε : |c| * |ε| ≤ δ := ((lt_div_iff₀' hc_pos).1 hε).le
    calc |c| * |ε| ^ 2 = (|c| * |ε|) * |ε| := by ring
      _ ≤ δ * |ε| := mul_le_mul_of_nonneg_right hcε (abs_nonneg ε)

/-- **First-order optimality condition for JKO steps**: if `0 < γ`, `ν ∈ jko γ G μ`, `G ν` is
finite, and `ν ∈ P₂ʳ(ℝᵈ)`, then the scaled optimal transport displacement
`x ↦ γ⁻¹ • (otMap ν μ x - x)` belongs to `strongSubdiff G ν`. -/
theorem mem_strongSubdiff_of_mem_jko {d : ℕ} {γ : ℝ} {G : P2[d] → EReal} {μ ν : P2[d]}
    (hγ : 0 < γ) (hν_jko : ν ∈ jko γ G μ) (hbot : G ν ≠ ⊥) (htop : G ν ≠ ⊤)
    (hν_reg : IsRegularWasserstein ν) :
    (fun x ↦ γ⁻¹ • (otMap ν μ x - x)) ∈ strongSubdiff G ν := by
  have hγnn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  have hres : ν ∈ TauCeti.moreauYosidaResolvent G γ.toNNReal μ := by
    rwa [← jko_eq_moreauYosidaResolvent hγ]
  have hopt := isOptimalCoupling_graphPlan_otMap hν_reg μ
  set ξ : E[d] → E[d] := fun x ↦ γ⁻¹ • (otMap ν μ x - x)
  have hξ_Lp : MemLp ξ 2 meas[d, ν] :=
    ((memLp_otMap hν_reg μ).sub (memLp_id_wasserstein ν)).const_smul γ⁻¹
  refine ⟨hbot, htop, hξ_Lp, fun φ hφ ↦ ?_⟩
  refine ⟨fun ε ↦ -(l2NormSq ν φ / (2 * γ)) * ε ^ 2, isLittleO_const_mul_sq_id _,
    .of_forall fun ε ↦ ?_⟩
  set ν_ε := pushforwardL2 ν (fun x ↦ x + ε • φ x)
    ((memLp_id_wasserstein ν).add (hφ.const_smul ε))
  have hvar := TauCeti.apply_le_apply_add_of_mem_moreauYosidaResolvent hγnn hres hopt hφ ε
    (coe_pushforwardL2 ν (fun x ↦ x + ε • φ x) ((memLp_id_wasserstein ν).add (hφ.const_smul ε)))
  have hgraph_int :
      ∫ z, ⟪z.1 - z.2, φ z.1⟫ ∂(TauCeti.graphPlan (otMap ν μ) meas[d, ν]) =
        -γ * l2Inner ν ξ φ := by
    have hmeas_inner : AEStronglyMeasurable (fun z : E[d] × E[d] ↦ ⟪z.1 - z.2, φ z.1⟫)
        (TauCeti.graphPlan (otMap ν μ) meas[d, ν]) :=
      (continuous_fst.sub continuous_snd).aestronglyMeasurable.inner
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          hopt.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving)
    rw [TauCeti.integral_graphPlan (measurable_otMap ν μ).aemeasurable hmeas_inner, l2Inner_def]
    have hpt : (fun x ↦ ⟪x - otMap ν μ x, φ x⟫) = (fun x ↦ -γ * ⟪ξ x, φ x⟫) := by
      ext x
      simp only [ξ, real_inner_smul_left]
      have : x - otMap ν μ x = -(otMap ν μ x - x) := by abel
      rw [this, inner_neg_left]
      field_simp [hγ.ne']
    rw [hpt, integral_const_mul]
  have halg :
      (ε * ∫ z, ⟪z.1 - z.2, φ z.1⟫ ∂(TauCeti.graphPlan (otMap ν μ) meas[d, ν]) +
          ε ^ 2 / 2 * ∫ x, ‖φ x‖ ^ 2 ∂(meas[d, ν])) / (γ.toNNReal : ℝ) =
        -(ε * l2Inner ν ξ φ + -(l2NormSq ν φ / (2 * γ)) * ε ^ 2) := by
    rw [hgraph_int, ← l2NormSq_def, Real.coe_toNNReal γ hγ.le]
    field_simp [hγ.ne']
    ring
  rw [halg] at hvar
  set C := ε * l2Inner ν ξ φ + -(l2NormSq ν φ / (2 * γ)) * ε ^ 2
  calc G ν + ((C : ℝ) : EReal)
      ≤ (G ν_ε + ((-C : ℝ) : EReal)) + ((C : ℝ) : EReal) := add_le_add hvar le_rfl
    _ = G ν_ε := by rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

end Papers.arxiv_2002_03035
