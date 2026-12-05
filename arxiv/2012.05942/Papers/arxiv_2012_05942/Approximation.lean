module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Wei Huang, Ricky T. Q. Chen, Christos
   Tsirigotis, Aaron Courville, "Convex Potential Flows: Universal Probability Distributions
   with Optimal Transport and Convex Optimization", arXiv:2012.05942 (v1),
   https://arxiv.org/abs/2012.05942. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05942.Defs
public import TauCeti.Analysis.Convex.EffectiveDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Potential Approximation and Gradient Convergence (`arXiv:2012.05942v1`)

Constructive universal approximation of convex functions by maxout units and Input Convex Neural
Networks (ICNNs) with ReLU or softplus-type activations, together with almost-everywhere gradient
convergence for pointwise convergent sequences of convex potentials under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05942.closedCube`, `Papers.arxiv_2012_05942.unitCube`, and
  `Papers.arxiv_2012_05942.convexContOn`: coordinate cubes `[a, b]^d` and `[0, 1]^d` in
  `EuclideanSpace ℝ (Fin d)` and the space of continuous convex functions on `Ω`.
- `Papers.arxiv_2012_05942.IsMaxout`, `Papers.arxiv_2012_05942.prop_maxout_closedCube`, and
  `Papers.arxiv_2012_05942.prop_maxout`: pointwise maxima of finite affine families and their
  uniform density from below on `[a, b]^d` and `[0, 1]^d`.
- `Papers.arxiv_2012_05942.IsMaxout.isIcnnPotential_relu`,
  `Papers.arxiv_2012_05942.prop_icnn_density_convex`, and
  `Papers.arxiv_2012_05942.exists_seq_icnnPotential_tendsto`: exact width-1 ReLU-ICNN ladder
  representation of maxout units, uniform density of ReLU and softplus-type ICNNs on compact
  cubes, and global pointwise approximation on `ℝ^d` via compact cube exhaustion.
- `Papers.arxiv_2012_05942.tendsto_gradient_of_convexOn_differentiableAt`,
  `Papers.arxiv_2012_05942.thm_diff_convex_converge`,
  `Papers.arxiv_2012_05942.ae_tendsto_gradient_of_convexOn_tendsto`, and
  `Papers.arxiv_2012_05942.ae_tendsto_gradient_toReal_of_mem_interior`: pointwise and Lebesgue
  almost-everywhere gradient convergence `∇ F_n(x) → ∇ G(x)` for convex potential sequences.
- `Papers.arxiv_2012_05942.exists_proper_ereal_convex_not_ae_differentiable`: extended-real
  counterexample showing that if `G : ℝ^d → (-∞, +∞]` takes `⊤` outside `[-1, 1]`, smooth convex
  approximants `F_n → G` need not have almost-everywhere finite or convergent gradients on `ℝ^d`.

## Source correspondence

- `appendix/universal_proof.tex` lines 3–41 (`prop:maxout`): `closedCube`, `unitCube`,
  `convexContOn`, `IsMaxout`, `prop_maxout_closedCube`, `prop_maxout`.
- `appendix/universal_proof.tex` lines 46–73 & 120–121 (`prop:icnn_density_convex`):
  `IsMaxout.isIcnnPotential_relu`, `rescaleFicnn`, `prop_icnn_density_convex_closedCube`,
  `prop_icnn_density_convex`, `prop_icnn_density_convex_relu`,
  `exists_seq_icnnPotential_tendsto`.
- `main.tex` lines 483–490 & `appendix/universal_proof.tex` lines 76–109
  (`thm:diff_convex_converge`): `tendsto_gradient_of_convexOn_differentiableAt`,
  `thm_diff_convex_converge`, `ae_tendsto_gradient_of_convexOn_tendsto`,
  `ae_tendsto_gradient_toReal_of_mem_interior`.

## Formalization Notes

None in this file (the real-valued gradient-convergence theorem holds as stated;
`ae_tendsto_gradient_toReal_of_mem_interior` and
`exists_proper_ereal_convex_not_ae_differentiable` record extended-real domain behavior).
-/

public section

namespace Papers.arxiv_2012_05942

open Filter Matrix MeasureTheory Metric Set Topology
open scoped InnerProductSpace ENNReal

/-! ### 1. Convex Continuous Function Spaces and Maxout Density (`prop:maxout`) -/

/-- Axis-aligned closed coordinate cube `[a, b]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedCube (d : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc a b}

theorem closedCube_def (d : ℕ) (a b : ℝ) :
    closedCube d a b = {x | ∀ i : Fin d, x i ∈ Set.Icc a b} := by
  rfl

@[simp, grind =]
theorem mem_closedCube_iff {d : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d a b ↔ ∀ i : Fin d, x i ∈ Set.Icc a b := by
  rfl

/-- Unit coordinate cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

theorem unitCube_eq_closedCube (d : ℕ) : unitCube d = closedCube d 0 1 := by
  rfl

/-- Every coordinate cube `[a, b]^d` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_closedCube (d : ℕ) (a b : ℝ) : Convex ℝ (closedCube d a b) :=
  fun _ hx _ hy _ _ hu hv huv i ↦ convex_Icc a b (hx i) (hy i) hu hv huv

/-- The unit cube `[0, 1]^d` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) :=
  convex_closedCube d 0 1

/-- Every coordinate cube `[a, b]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedCube (d : ℕ) (a b : ℝ) : IsCompact (closedCube d a b) := by
  have heq : closedCube d a b =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc a b) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨y, hy, h⟩ i ↦ h ▸ hy i (mem_univ i)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The unit cube `[0, 1]^d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_closedCube d 0 1

/-- Space of continuous convex real-valued functions on a domain `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
def convexContOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ContinuousOn f Ω ∧ ConvexOn ℝ Ω f}

theorem convexContOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    convexContOn Ω = {f | ContinuousOn f Ω ∧ ConvexOn ℝ Ω f} := by
  rfl

@[simp, grind =]
theorem mem_convexContOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ convexContOn Ω ↔ ContinuousOn f Ω ∧ ConvexOn ℝ Ω f := by
  rfl

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is a **maxout** unit if it is the pointwise
maximum of a nonempty finite family of affine functions `x ↦ ⟪a j, x⟫_ℝ + b j`. -/
def IsMaxout {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (k + 1) → ℝ),
    ∀ x, f x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪a j, x⟫_ℝ + b j)

theorem isMaxout_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMaxout f =
      ∃ (k : ℕ) (a : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (k + 1) → ℝ),
        ∀ x, f x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪a j, x⟫_ℝ + b j) := by
  rfl

@[simp, grind =]
theorem isMaxout_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMaxout f ↔
      ∃ (k : ℕ) (a : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (k + 1) → ℝ),
        ∀ x, f x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪a j, x⟫_ℝ + b j) := by
  rfl

/-- Every maxout function is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsMaxout.continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMaxout f) :
    Continuous f := by
  obtain ⟨k, a, b, hfeq⟩ := hf
  have hsup : Continuous (Finset.univ.sup' Finset.univ_nonempty
      fun j (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪a j, x⟫_ℝ + b j) :=
    Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦
      ((continuous_const (y := a j)).inner continuous_id).add (continuous_const (y := b j))
  exact hsup.congr fun x ↦ by simp [Finset.sup'_apply, hfeq x]

/-- Every maxout function is convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsMaxout.convexOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMaxout f) :
    ConvexOn ℝ Set.univ f := by
  obtain ⟨k, a, b, hfeq⟩ := hf
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  rw [hfeq, Finset.sup'_le_iff]
  intro j _
  have hjx : ⟪a j, x⟫_ℝ + b j ≤ f x :=
    (hfeq x).symm ▸ Finset.le_sup' (fun m ↦ ⟪a m, x⟫_ℝ + b m) (Finset.mem_univ j)
  have hjy : ⟪a j, y⟫_ℝ + b j ≤ f y :=
    (hfeq y).symm ▸ Finset.le_sup' (fun m ↦ ⟪a m, y⟫_ℝ + b m) (Finset.mem_univ j)
  have hlin : ⟪a j, u • x + v • y⟫_ℝ + b j =
      u * (⟪a j, x⟫_ℝ + b j) + v * (⟪a j, y⟫_ℝ + b j) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination b j * huv.symm
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hjx hu) (mul_le_mul_of_nonneg_left hjy hv)

private lemma abs_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : |x.ofLp i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x.ofLp i), norm_nonneg x]

private noncomputable def coordCLM (d : ℕ) (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

/-- **Maxout density on compact cubes**: any continuous convex function `f` on `[a, b]^d` (`a ≤ b`)
can be uniformly approximated from below within `ε > 0` by a finite maxout function. -/
theorem prop_maxout_closedCube {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (closedCube d a b))
    (hf_conv : ConvexOn ℝ (closedCube d a b) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsMaxout g ∧ (∀ x ∈ closedCube d a b, g x ≤ f x) ∧
        ∀ x ∈ closedCube d a b, |f x - g x| < ε := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · set x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ a)
    have hsing : ∀ x ∈ closedCube d a a, x = x₀ :=
      fun x hx ↦ by ext i; exact le_antisymm (hx i).2 (hx i).1
    refine ⟨fun _ ↦ f x₀, ⟨0, fun _ ↦ 0, fun _ ↦ f x₀, fun _ ↦ by simp⟩,
      fun x hx ↦ by rw [hsing x hx], fun x hx ↦ by rw [hsing x hx, sub_self, abs_zero]; exact hε⟩
  -- Contract `K = [a, b]^d` slightly toward its center `c` so `f ∘ T` extends to an open cube `Ω`.
  set K := closedCube d a b
  have hK_comp : IsCompact K := isCompact_closedCube d a b
  set c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (a + b) / 2)
  have hc_mem : c ∈ K := fun i ↦ by simp only [c, mem_Icc]; constructor <;> linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hf_cont)
      (ε / 4) (by linarith)
  obtain ⟨B_diam, hB_diam⟩ := hK_comp.isBounded.subset_closedBall c
  set B₁ := max B_diam 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B_diam 1)
  set δ := min (1 / 2 : ℝ) (δ₀ / (2 * B₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hδ₀_pos (by positivity))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (1 - δ) • x + δ • c
  have hT_mem_K : ∀ x ∈ K, T x ∈ K := fun x hx ↦
    @convex_closedCube d a b x hx c hc_mem (1 - δ) δ (by linarith) hδ_pos.le (by ring)
  have hT_approx : ∀ x ∈ K, |f (T x) - f x| < ε / 4 := by
    intro x hx
    apply hδ₀ (T x) (hT_mem_K x hx) x hx
    have hsub : T x - x = δ • (c - x) := by ext i; simp [T]; ring
    have hxc : ‖c - x‖ ≤ B₁ := by
      have hmem := hB_diam hx
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
      exact hmem.trans (le_max_left B_diam 1)
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    calc δ * ‖c - x‖
        ≤ (δ₀ / (2 * B₁)) * B₁ :=
          mul_le_mul (min_le_right _ _) hxc (norm_nonneg _) (by positivity)
      _ = δ₀ / 2 := by field_simp [hB₁_pos.ne']
      _ < δ₀ := half_lt_self hδ₀_pos
  set r := δ * (b - a) / (2 * (1 - δ))
  have hr_pos : 0 < r := div_pos (mul_pos hδ_pos (sub_pos.mpr hab_lt)) (by linarith)
  set Ω : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Ioo (a - r) (b + r)}
  have hΩ_open : IsOpen Ω := by
    have heq : Ω = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (a - r) (b + r)) := by ext x; simp [Ω]
    rw [heq]
    exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hT_Ω : ∀ x ∈ Ω, T x ∈ K := by
    intro x hx i
    have hr_eq : (1 - δ) * r = δ * (b - a) / 2 := by
      dsimp [r]; field_simp [(sub_pos.mpr hδ_lt_one).ne']
    have hTi : (T x) i = (1 - δ) * x i + δ * ((a + b) / 2) := by simp [T, c]
    rw [hTi]
    exact ⟨by nlinarith [(hx i).1, hr_eq], by nlinarith [(hx i).2, hr_eq]⟩
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f (T x)
  have hu_conv : ConvexOn ℝ Ω u := by
    refine ⟨fun x hx y hy α β hα hβ hαβ i ↦ convex_Ioo _ _ (hx i) (hy i) hα hβ hαβ,
      fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
    have haff : T (α • x + β • y) = α • T x + β • T y := by
      ext i; simp only [T, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c.ofLp i * δ) * hαβ.symm
    dsimp [u]; rw [haff]
    exact hf_conv.2 (hT_Ω x hx) (hT_Ω y hy) hα hβ hαβ
  -- Uniformly bound `|u|` on `Ω` and supporting subgradients on `K`.
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hf_cont
  set M := max M₀ 1
  have hu_bound : ∀ z ∈ Ω, |u z| ≤ M := fun z hz ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ (T z) (hT_Ω z hz)).trans (le_max_left M₀ 1)
  have hball_sub : ∀ y ∈ K, closedBall y (r / 2) ⊆ Ω := by
    intro y hy z hz i
    rw [mem_closedBall, dist_eq_norm] at hz
    have hcoord := abs_le.mp ((abs_ofLp_le_norm (z - y) i).trans hz)
    rw [PiLp.sub_apply] at hcoord
    exact ⟨by linarith [(hy i).1, hcoord.1], by linarith [(hy i).2, hcoord.2]⟩
  have hK_sub_Ω : K ⊆ Ω := fun y hy ↦ hball_sub y hy (mem_closedBall_self (by positivity))
  have hsubgrad : ∀ y : K, ∃ p : EuclideanSpace ℝ (Fin d),
      (∀ x ∈ Ω, u y.1 + ⟪x - y.1, p⟫_ℝ ≤ u x) ∧ ‖p‖ ≤ 4 * M / r := by
    intro y
    obtain ⟨p, hp⟩ := hu_conv.exists_forall_add_inner_le hΩ_open (hK_sub_Ω y.2)
    have hnorm := TauCeti.mul_norm_le_of_forall_add_inner_le (by positivity : 0 ≤ r / 2)
      (hball_sub y.1 y.2) (fun z hz ↦ hu_bound z (hball_sub y.1 y.2 hz)) hp
    exact ⟨p, hp, (le_div_iff₀ hr_pos).mpr (by linarith)⟩
  -- Cover `K` by finitely many `η`-balls and form the shifted supporting maxout `g`.
  have hu_cont : ContinuousOn u K := hf_cont.comp
    ((continuous_id.const_smul (1 - δ)).add (continuous_const (y := δ • c))).continuousOn hT_mem_K
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hu_cont)
      (ε / 4) (by linarith)
  set Lgrad := 4 * M / r + 1
  have hLgrad_pos : 0 < Lgrad := by
    have : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1); positivity
  set η := min η₁ (ε / (4 * Lgrad))
  have hη_pos : 0 < η := lt_min hη₁_pos (div_pos hε (by positivity))
  obtain ⟨S, hS_cov⟩ := hK_comp.elim_finite_subcover (fun y : K ↦ ball y.1 η)
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hη_pos⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hS_cov hc_mem)
    obtain ⟨hyS, _⟩ := mem_iUnion.mp hy
    exact ⟨y, hyS⟩
  set k := S.card - 1
  have hk : S.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS_ne)).symm
  let eqv : Fin (k + 1) ≃ S := (S.equivFin.trans (finCongr hk)).symm
  let ypt : Fin (k + 1) → K := fun j ↦ (eqv j).1
  let pgrad : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ (hsubgrad (ypt j)).choose
  have hp_supp : ∀ j, ∀ x ∈ Ω, u (ypt j).1 + ⟪x - (ypt j).1, pgrad j⟫_ℝ ≤ u x :=
    fun j ↦ (hsubgrad (ypt j)).choose_spec.1
  have hp_norm : ∀ j, ‖pgrad j‖ ≤ 4 * M / r := fun j ↦ (hsubgrad (ypt j)).choose_spec.2
  let bcoef : Fin (k + 1) → ℝ := fun j ↦ u (ypt j).1 - ⟪pgrad j, (ypt j).1⟫_ℝ - ε / 4
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪pgrad j, x⟫_ℝ + bcoef j)
  have hg_le_f : ∀ x ∈ K, g x ≤ f x := by
    intro x hx
    dsimp [g]; rw [Finset.sup'_le_iff]; intro j _
    have hcomm : ⟪x - (ypt j).1, pgrad j⟫_ℝ = ⟪pgrad j, x⟫_ℝ - ⟪pgrad j, (ypt j).1⟫_ℝ := by
      rw [real_inner_comm, inner_sub_right]
    have hlin : ⟪pgrad j, x⟫_ℝ + bcoef j = u (ypt j).1 + ⟪x - (ypt j).1, pgrad j⟫_ℝ - ε / 4 := by
      dsimp [bcoef]; linarith [hcomm]
    linarith [hp_supp j x (hK_sub_Ω hx), (abs_lt.mp (hT_approx x hx)).2]
  refine ⟨g, ⟨k, pgrad, bcoef, fun _ ↦ rfl⟩, hg_le_f, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hS_cov hx)
  obtain ⟨hyS, hxy⟩ := mem_iUnion.mp hy
  let j : Fin (k + 1) := eqv.symm ⟨y, hyS⟩
  have hyj : ypt j = y := by simp [ypt, j]
  rw [mem_ball, ← hyj] at hxy
  have hgj : ⟪pgrad j, x⟫_ℝ + bcoef j ≤ g x :=
    Finset.le_sup' (fun m ↦ ⟪pgrad m, x⟫_ℝ + bcoef m) (Finset.mem_univ j)
  have hcs : |⟪pgrad j, x - (ypt j).1⟫_ℝ| < ε / 4 := by
    calc |⟪pgrad j, x - (ypt j).1⟫_ℝ|
        ≤ ‖pgrad j‖ * ‖x - (ypt j).1‖ := abs_real_inner_le_norm _ _
      _ < Lgrad * η := by
          have hp_lt : ‖pgrad j‖ < Lgrad := by dsimp [Lgrad]; linarith [hp_norm j]
          have hdist : ‖x - (ypt j).1‖ < η := by rwa [← dist_eq_norm]
          rcases eq_or_lt_of_le (norm_nonneg (x - (ypt j).1)) with h0 | _
          · rw [← h0, mul_zero]; exact mul_pos hLgrad_pos hη_pos
          · exact mul_lt_mul'' hp_lt hdist (norm_nonneg _) (norm_nonneg _)
      _ ≤ Lgrad * (ε / (4 * Lgrad)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLgrad_pos.le
      _ = ε / 4 := by field_simp [hLgrad_pos.ne']
  have hu_diff : |u x - u (ypt j).1| < ε / 4 :=
    hη₁ x hx (ypt j).1 (ypt j).2 (hxy.trans_le (min_le_left _ _))
  have hlin : ⟪pgrad j, x⟫_ℝ + bcoef j = u (ypt j).1 + ⟪pgrad j, x - (ypt j).1⟫_ℝ - ε / 4 := by
    dsimp [bcoef]; rw [inner_sub_right]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr (hg_le_f x hx))]
  linarith [(abs_lt.mp (hT_approx x hx)).1, (abs_lt.mp hu_diff).2, (abs_lt.mp hcs).1]

/-- Pointwise maxima of finite families of affine functions are uniformly dense from below in the
space of continuous convex functions on `[0, 1]^d`. -/
theorem prop_maxout {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ convexContOn (unitCube d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsMaxout g ∧ (∀ x ∈ unitCube d, g x ≤ f x) ∧ ∀ x ∈ unitCube d, |f x - g x| < ε :=
  prop_maxout_closedCube zero_le_one hf.1 hf.2 hε

/-! ### 2. ICNN Representation of Maxout and Softplus-Type Density (`prop:icnn_density_convex`) -/

/-- `Real.relu` itself satisfies `IsSoftplusType`, unifying ReLU and softplus-type density. -/
theorem isSoftplusType_relu : IsSoftplusType Real.relu := by
  rw [isSoftplusType_iff]
  refine ⟨fun _ ↦ le_rfl, Optimization.convexOn_relu, ?_, ?_⟩ <;> simp [sub_self]

private lemma contDiff_evalHidden {d k nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d nOut width) {m : WithTop ℕ∞} {s : ℝ → ℝ} (hs : ContDiff ℝ m s)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦ net.evalHidden s x.ofLp l i) := by
  induction l using Fin.induction with
  | zero =>
    have hlin : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦
        (net.firstSkip *ᵥ x.ofLp + net.firstBias) i) := by
      simp only [Pi.add_apply, mulVec, dotProduct]
      exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (coordCLM d j).contDiff).add contDiff_const
    simpa [Optimization.Ficnn.evalHidden_zero, Function.comp_def] using hs.comp hlin
  | succ l ih =>
    have hlin : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦
        (net.interWeight l *ᵥ net.evalHidden s x.ofLp l.castSucc +
          net.interSkip l *ᵥ x.ofLp + net.interBias l) i) := by
      simp only [Pi.add_apply, mulVec, dotProduct]
      exact ((ContDiff.sum fun j _ ↦ contDiff_const.mul (ih j)).add
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (coordCLM d j).contDiff)).add contDiff_const
    simpa [Optimization.Ficnn.evalHidden_succ, Function.comp_def] using hs.comp hlin

/-- Every `ficnnPotential` with a `C^m` activation `s` is `C^m` on `ℝ^d`. -/
theorem contDiff_ficnnPotential {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) {m : WithTop ℕ∞} {s : ℝ → ℝ} (hs : ContDiff ℝ m s) :
    ContDiff ℝ m (ficnnPotential net s) := by
  rw [ficnnPotential_def]
  simp only [Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply, Pi.add_apply,
    mulVec, dotProduct]
  exact ((ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_evalHidden net hs (Fin.last k) j)).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (coordCLM d j).contDiff)).add contDiff_const

/-- Every `IsIcnnPotential s F` with `ContDiff ℝ m s` is `C^m` on `ℝ^d`. -/
theorem IsIcnnPotential.contDiff {d : ℕ} {m : WithTop ℕ∞} {s : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsIcnnPotential s F) (hs : ContDiff ℝ m s) :
    ContDiff ℝ m F := by
  rw [isIcnnPotential_iff] at hF
  obtain ⟨_, _, net, _, rfl⟩ := hF
  exact contDiff_ficnnPotential net hs

private lemma differentiable_evalHidden {d k nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d nOut width) {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ net.evalHidden s x.ofLp l i) := by
  induction l using Fin.induction with
  | zero =>
    have hlin : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
        (net.firstSkip *ᵥ x.ofLp + net.firstBias) i) := by
      simp only [Pi.add_apply, mulVec, dotProduct]
      exact (Differentiable.fun_sum fun j _ ↦
        (differentiable_const (net.firstSkip i j)).mul (coordCLM d j).differentiable).add_const
        (net.firstBias i)
    simpa [Optimization.Ficnn.evalHidden_zero, Function.comp_def] using hs.comp hlin
  | succ l ih =>
    have hlin : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
        (net.interWeight l *ᵥ net.evalHidden s x.ofLp l.castSucc +
          net.interSkip l *ᵥ x.ofLp + net.interBias l) i) := by
      simp only [Pi.add_apply, mulVec, dotProduct]
      exact ((Differentiable.fun_sum fun j _ ↦
          (differentiable_const (net.interWeight l i j)).mul (ih j)).add
        (Differentiable.fun_sum fun j _ ↦
          (differentiable_const (net.interSkip l i j)).mul
            (coordCLM d j).differentiable)).add_const
        (net.interBias l i)
    simpa [Optimization.Ficnn.evalHidden_succ, Function.comp_def] using hs.comp hlin

/-- Every `ficnnPotential` with a differentiable activation `s` is differentiable on `ℝ^d`. -/
theorem differentiable_ficnnPotential {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) {s : ℝ → ℝ} (hs : Differentiable ℝ s) :
    Differentiable ℝ (ficnnPotential net s) := by
  rw [ficnnPotential_def]
  simp only [Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply, Pi.add_apply,
    mulVec, dotProduct]
  exact ((Differentiable.fun_sum fun j _ ↦
      (differentiable_const (net.outWeight 0 j)).mul
        (differentiable_evalHidden net hs (Fin.last k) j)).add
    (Differentiable.fun_sum fun j _ ↦
      (differentiable_const (net.outSkip 0 j)).mul (coordCLM d j).differentiable)).add_const
    (net.outBias 0)

/-- Every `IsIcnnPotential s F` with `Differentiable ℝ s` is differentiable on `ℝ^d`. -/
theorem IsIcnnPotential.differentiable {d : ℕ} {s : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsIcnnPotential s F) (hs : Differentiable ℝ s) :
    Differentiable ℝ F := by
  rw [isIcnnPotential_iff] at hF
  obtain ⟨_, _, net, _, rfl⟩ := hF
  exact differentiable_ficnnPotential net hs

private lemma relu_sub_add_eq_max (u v : ℝ) : Real.relu (u - v) + v = max u v := by
  rw [Real.relu_def]
  rcases le_total v u with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), sub_add_cancel, max_eq_left h]
  · rw [max_eq_left (sub_nonpos.mpr h), zero_add, max_eq_right h]

private lemma inner_euclidean_eq_dotProduct {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    ⟪u, x⟫_ℝ = ∑ i : Fin d, u.ofLp i * x.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact ReLU-ICNN representation of maxout units: every maxout function
`x ↦ max_{1 ≤ j ≤ k+1} (⟪a_j, x⟫ + b_j)` is identically equal on `ℝ^d` to a width-`1` ReLU-ICNN
potential with nonnegative weights. -/
theorem IsMaxout.isIcnnPotential_relu {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMaxout f) : IsIcnnPotential Real.relu f := by
  obtain ⟨k, a, b, hfeq⟩ := hf
  rw [isIcnnPotential_iff]
  cases k with
  | zero =>
    let net : Optimization.Ficnn d 1 (fun _ : Fin 1 ↦ 1) :=
      { firstSkip := 0, firstBias := 0, interWeight := Fin.elim0, interSkip := Fin.elim0,
        interBias := Fin.elim0, outWeight := 0, outSkip := Matrix.of fun _ i ↦ (a 0).ofLp i,
        outBias := fun _ ↦ b 0 }
    refine ⟨0, fun _ ↦ 1, net, ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ le_rfl⟩, ?_⟩
    ext x
    rw [hfeq x, ficnnPotential_apply, Optimization.Ficnn.evalScalar_def,
      Optimization.Ficnn.eval_apply]
    simp [inner_euclidean_eq_dotProduct, net, mulVec, dotProduct]
  | succ m =>
    let L : Fin (m + 2) → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ ⟪a j, x⟫_ℝ + b j
    let net : Optimization.Ficnn d 1 (fun _ : Fin (m + 1) ↦ 1) :=
      { firstSkip := Matrix.of fun _ i ↦ (a 0).ofLp i - (a 1).ofLp i
        firstBias := fun _ ↦ b 0 - b 1
        interWeight := fun _ ↦ Matrix.of fun _ _ ↦ 1
        interSkip := fun l ↦ Matrix.of fun _ i ↦
          (a l.castSucc.succ).ofLp i - (a l.succ.succ).ofLp i
        interBias := fun l _ ↦ b l.castSucc.succ - b l.succ.succ
        outWeight := Matrix.of fun _ _ ↦ 1
        outSkip := Matrix.of fun _ i ↦ (a (Fin.last (m + 1))).ofLp i
        outBias := fun _ ↦ b (Fin.last (m + 1)) }
    refine ⟨m, fun _ ↦ 1, net, ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one⟩, ?_⟩
    ext x
    have hladder : ∀ l : Fin (m + 1),
        net.evalHidden Real.relu x.ofLp l 0 =
          (Finset.Iic l.succ).sup' ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩ (fun j ↦ L j x) -
            L l.succ x := by
      intro l
      induction l using Fin.induction with
      | zero =>
        rw [Optimization.Ficnn.evalHidden_zero]
        have hpre : (net.firstSkip *ᵥ x.ofLp + net.firstBias) 0 = L 0 x - L 1 x := by
          dsimp [net, L]; rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]
          simp only [mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]; ring
        have h01 : (0 : Fin (m + 1)).succ = 1 := rfl
        have hsup : (Finset.Iic (0 : Fin (m + 1)).succ).sup'
            ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩ (fun j ↦ L j x) = max (L 0 x) (L 1 x) := by
          refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (max_le ?_ ?_)
          · have hj' : j = 0 ∨ j = 1 := by
              rw [Finset.mem_Iic, h01, Fin.le_def] at hj
              simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at hj ⊢; omega
            rcases hj' with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          · exact Finset.le_sup' (fun j ↦ L j x) (Finset.mem_Iic.mpr (Fin.zero_le _))
          · exact Finset.le_sup' (fun j ↦ L j x) (by rw [Finset.mem_Iic, h01])
        dsimp only; rw [hpre, hsup, h01]; linarith [relu_sub_add_eq_max (L 0 x) (L 1 x)]
      | succ l ih =>
        rw [Optimization.Ficnn.evalHidden_succ]
        have hskip : (net.interSkip l *ᵥ x.ofLp + net.interBias l) 0 =
            L l.castSucc.succ x - L l.succ.succ x := by
          dsimp [net, L]; rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]
          simp only [mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]; ring
        have hw : (net.interWeight l *ᵥ net.evalHidden Real.relu x.ofLp l.castSucc) 0 =
            net.evalHidden Real.relu x.ofLp l.castSucc 0 := by simp [net, mulVec, dotProduct]
        have hpre : (net.interWeight l *ᵥ net.evalHidden Real.relu x.ofLp l.castSucc +
            net.interSkip l *ᵥ x.ofLp + net.interBias l) 0 =
            (Finset.Iic l.castSucc.succ).sup' ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩
              (fun j ↦ L j x) - L l.succ.succ x := by
          have hadd : (net.interWeight l *ᵥ net.evalHidden Real.relu x.ofLp l.castSucc +
              net.interSkip l *ᵥ x.ofLp + net.interBias l) 0 =
              (net.interWeight l *ᵥ net.evalHidden Real.relu x.ofLp l.castSucc) 0 +
                (net.interSkip l *ᵥ x.ofLp + net.interBias l) 0 := by simp [add_assoc]
          rw [hadd, hw, ih, hskip]; ring
        have hne : (Finset.Iic l.castSucc.succ).Nonempty := ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩
        have hsup : (Finset.Iic l.succ.succ).sup'
            ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩ (fun j ↦ L j x) =
            max ((Finset.Iic l.castSucc.succ).sup' hne (fun j ↦ L j x)) (L l.succ.succ x) := by
          refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (max_le ?_ ?_)
          · have hj' : j ≤ l.castSucc.succ ∨ j = l.succ.succ := by
              rw [Finset.mem_Iic, Fin.le_def] at hj
              simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hj ⊢; omega
            rcases hj' with hle | rfl
            · exact (Finset.le_sup' (fun j ↦ L j x) (Finset.mem_Iic.mpr hle)).trans
                (le_max_left _ _)
            · exact le_max_right _ _
          · refine Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' (fun j ↦ L j x) ?_
            rw [Finset.mem_Iic, Fin.le_def] at hj ⊢
            simp only [Fin.val_succ, Fin.val_castSucc] at hj ⊢; omega
          · exact Finset.le_sup' (fun j ↦ L j x) (Finset.mem_Iic.mpr le_rfl)
        dsimp only; rw [hpre, hsup]
        linarith [relu_sub_add_eq_max
          ((Finset.Iic l.castSucc.succ).sup' hne (fun j ↦ L j x)) (L l.succ.succ x)]
    rw [hfeq x, ficnnPotential_apply, Optimization.Ficnn.evalScalar_def,
      Optimization.Ficnn.eval_apply]
    have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    have hIic_univ : Finset.Iic (Fin.last (m + 1)) = Finset.univ := by ext j; simp [Fin.le_last]
    have hout_w : (net.outWeight *ᵥ net.evalHidden Real.relu x.ofLp (Fin.last m)) 0 =
        net.evalHidden Real.relu x.ofLp (Fin.last m) 0 := by simp [net, mulVec, dotProduct]
    have hout_s : (net.outSkip *ᵥ x.ofLp) 0 + net.outBias 0 = L (Fin.last (m + 1)) x := by
      dsimp [net, L]; rw [inner_euclidean_eq_dotProduct]; simp [mulVec, dotProduct]
    have htotal : (net.outWeight *ᵥ net.evalHidden Real.relu x.ofLp (Fin.last m) +
        net.outSkip *ᵥ x.ofLp + net.outBias) 0 =
        (net.outWeight *ᵥ net.evalHidden Real.relu x.ofLp (Fin.last m)) 0 +
          ((net.outSkip *ᵥ x.ofLp) 0 + net.outBias 0) := by simp [add_assoc]
    rw [htotal, hout_w, hladder (Fin.last m), hout_s, hlast_succ]
    have hsup_eq : (Finset.Iic (Fin.last (m + 1))).sup'
        ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩ (fun j ↦ L j x) =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ L j x) := by congr 1
    rw [hsup_eq, sub_add_cancel]

/-- Perspective weight rescaling of an `Optimization.Ficnn` by scale `a : ℝ`, used to approximate
`Real.relu` activations globally by any softplus-type activation `s`. -/
noncomputable def rescaleFicnn {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) (a : ℝ) : Optimization.Ficnn d 1 width where
  firstSkip := a • net.firstSkip
  firstBias := a • net.firstBias
  interWeight := net.interWeight
  interSkip l := a • net.interSkip l
  interBias l := a • net.interBias l
  outWeight := a⁻¹ • net.outWeight
  outSkip := net.outSkip
  outBias := net.outBias

/-- Perspective rescaling by `a > 0` preserves `Optimization.Ficnn.IsNonnegWeights`. -/
theorem isNonnegWeights_rescaleFicnn {d k : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn d 1 width} (hW : net.IsNonnegWeights) {a : ℝ} (ha : 0 < a) :
    (rescaleFicnn net a).IsNonnegWeights := by
  rw [Optimization.Ficnn.isNonnegWeights_iff] at hW ⊢
  exact ⟨hW.1, fun i j ↦ mul_nonneg (inv_nonneg.mpr ha.le) (hW.2 i j)⟩

private lemma exists_hidden_bound_rescaleFicnn {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) {s : ℝ → ℝ} {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ z : ℝ, |s z - Real.relu z| ≤ M) (l : Fin (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → ∀ (x : Fin d → ℝ) (i : Fin (width l)),
      |(rescaleFicnn net a).evalHidden s x l i / a - net.evalHidden Real.relu x l i| ≤ C / a := by
  induction l using Fin.induction with
  | zero =>
    refine ⟨M, hM_nonneg, fun {a} ha x i ↦ ?_⟩
    rw [Optimization.Ficnn.evalHidden_zero, Optimization.Ficnn.evalHidden_zero]
    dsimp only
    set u := (net.firstSkip *ᵥ x + net.firstBias) i
    have hpre : ((rescaleFicnn net a).firstSkip *ᵥ x + (rescaleFicnn net a).firstBias) i =
        a * u := by
      dsimp [rescaleFicnn, u]
      simp only [Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_add, Finset.mul_sum,
        mul_assoc]
    have hrelu : Real.relu u = Real.relu (a * u) / a := by
      rw [Real.relu_smul_of_nonneg ha.le, mul_div_cancel_left₀ _ ha.ne']
    rw [hpre, hrelu, ← sub_div, abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (hM (a * u)) ha.le
  | succ l ih =>
    obtain ⟨C, hC_nonneg, hC⟩ := ih
    set Wsum : ℝ := ∑ m : Fin (width l.succ), ∑ j : Fin (width l.castSucc), |net.interWeight l m j|
    have hWsum_nonneg : 0 ≤ Wsum :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨M + Wsum * C, by positivity, fun {a} ha x i ↦ ?_⟩
    rw [Optimization.Ficnn.evalHidden_succ, Optimization.Ficnn.evalHidden_succ]
    dsimp only
    set htilde := (rescaleFicnn net a).evalHidden s x l.castSucc
    set hrel := net.evalHidden Real.relu x l.castSucc
    set ua := ∑ j, net.interWeight l i j * (htilde j / a) +
      (net.interSkip l *ᵥ x) i + net.interBias l i
    set u := (net.interWeight l *ᵥ hrel + net.interSkip l *ᵥ x + net.interBias l) i
    have hpre : ((rescaleFicnn net a).interWeight l *ᵥ htilde +
        (rescaleFicnn net a).interSkip l *ᵥ x + (rescaleFicnn net a).interBias l) i = a * ua := by
      dsimp [rescaleFicnn, ua]
      simp only [Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_add, Finset.mul_sum,
        mul_assoc]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [ha.ne']
    have hdiff_u : |ua - u| ≤ (Wsum * C) / a := by
      have hsub : ua - u = ∑ j, net.interWeight l i j * (htilde j / a - hrel j) := by
        dsimp [ua, u]; simp only [mulVec, dotProduct]; ring_nf
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub]
      calc |∑ j, net.interWeight l i j * (htilde j / a - hrel j)|
          ≤ ∑ j, |net.interWeight l i j| * |htilde j / a - hrel j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ j, |net.interWeight l i j| * (C / a) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hC ha x j) (abs_nonneg _)
        _ = (∑ j, |net.interWeight l i j|) * (C / a) := (Finset.sum_mul _ _ _).symm
        _ ≤ Wsum * (C / a) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hC_nonneg ha.le)
            exact Finset.single_le_sum (f := fun m : Fin (width l.succ) ↦
              ∑ j : Fin (width l.castSucc), |net.interWeight l m j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        _ = (Wsum * C) / a := by ring
    have h1 : |s (a * ua) / a - Real.relu ua| ≤ M / a := by
      have hrelu : Real.relu ua = Real.relu (a * ua) / a := by
        rw [Real.relu_smul_of_nonneg ha.le, mul_div_cancel_left₀ _ ha.ne']
      rw [hrelu, ← sub_div, abs_div, abs_of_pos ha]
      exact div_le_div_of_nonneg_right (hM (a * ua)) ha.le
    have h2 : |Real.relu ua - Real.relu u| ≤ |ua - u| := Real.abs_relu_sub_relu_le ua u
    have htri := abs_sub_le (s (a * ua) / a) (Real.relu ua) (Real.relu u)
    rw [hpre]
    linarith [show M / a + (Wsum * C) / a = (M + Wsum * C) / a by ring]

/-- Global uniform approximation of any ReLU-ICNN potential on `ℝ^d` from below by an ICNN
potential with softplus-type activation `s`. -/
theorem exists_isIcnnPotential_approx_relu_global {d : ℕ} {s : ℝ → ℝ} (hs : IsSoftplusType s)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsIcnnPotential Real.relu F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      IsIcnnPotential s G ∧ (∀ x, G x ≤ F x) ∧ ∀ x, |F x - G x| < ε := by
  rw [isIcnnPotential_iff] at hF
  obtain ⟨k, width, net, hW, rfl⟩ := hF
  obtain ⟨M, hM_nonneg, hM⟩ := hs.exists_bound_sub_relu
  obtain ⟨C, hC_nonneg, hC⟩ := exists_hidden_bound_rescaleFicnn net hM_nonneg hM (Fin.last k)
  set Wout : ℝ := ∑ j : Fin (width (Fin.last k)), |net.outWeight 0 j|
  have hWout_nonneg : 0 ≤ Wout := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set Kbound := Wout * C + 1
  have hKbound_pos : 0 < Kbound := by positivity
  set a := 2 * Kbound / ε + 1
  have ha_pos : 0 < a := by positivity
  let net_s : Optimization.Ficnn d 1 width :=
    { rescaleFicnn net a with outBias := fun i ↦ net.outBias i - ε / 2 }
  have heval_eq : ∀ (x : Fin d → ℝ) (l : Fin (k + 1)),
      net_s.evalHidden s x l = (rescaleFicnn net a).evalHidden s x l := by
    intro x l; induction l using Fin.induction with
    | zero => rfl
    | succ l ih =>
      rw [Optimization.Ficnn.evalHidden_succ, Optimization.Ficnn.evalHidden_succ, ih]
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
      ficnnPotential net_s s x = ficnnPotential (rescaleFicnn net a) s x - ε / 2 := by
    intro x
    rw [ficnnPotential_apply, ficnnPotential_apply, Optimization.Ficnn.evalScalar_def,
      Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
      Optimization.Ficnn.eval_apply, heval_eq]
    dsimp [net_s, rescaleFicnn]; ring
  have herr : ∀ x : EuclideanSpace ℝ (Fin d),
      |ficnnPotential (rescaleFicnn net a) s x - ficnnPotential net Real.relu x| < ε / 2 := by
    intro x
    rw [ficnnPotential_apply, ficnnPotential_apply, Optimization.Ficnn.evalScalar_def,
      Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
      Optimization.Ficnn.eval_apply]
    set htilde := (rescaleFicnn net a).evalHidden s x.ofLp (Fin.last k)
    set hrel := net.evalHidden Real.relu x.ofLp (Fin.last k)
    have hdiff : ((rescaleFicnn net a).outWeight *ᵥ htilde +
        (rescaleFicnn net a).outSkip *ᵥ x.ofLp + (rescaleFicnn net a).outBias) 0 -
        (net.outWeight *ᵥ hrel + net.outSkip *ᵥ x.ofLp + net.outBias) 0 =
        ∑ j, net.outWeight 0 j * (htilde j / a - hrel j) := by
      dsimp [rescaleFicnn]
      simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      have hsum : ∑ j, a⁻¹ * net.outWeight 0 j * htilde j =
          ∑ j, net.outWeight 0 j * (htilde j / a) := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring_nf; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff]
    calc |∑ j, net.outWeight 0 j * (htilde j / a - hrel j)|
        ≤ ∑ j, |net.outWeight 0 j| * |htilde j / a - hrel j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ j, |net.outWeight 0 j| * (C / a) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hC ha_pos x.ofLp j) (abs_nonneg _)
      _ = (Wout * C) / a := by rw [← Finset.sum_mul]; ring
      _ < Kbound / a := div_lt_div_of_pos_right (by dsimp [Kbound]; linarith) ha_pos
      _ < ε / 2 := by
          rw [div_lt_iff₀ ha_pos]
          have ha_gt : 2 * Kbound / ε < a := by dsimp [a]; linarith
          linarith [(div_lt_iff₀ hε).mp ha_gt]
  refine ⟨ficnnPotential net_s s, (isIcnnPotential_iff s _).mpr
      ⟨k, width, net_s, isNonnegWeights_rescaleFicnn hW ha_pos, rfl⟩,
    fun x ↦ by linarith [hshift x, (abs_lt.mp (herr x)).2],
    fun x ↦ by
      have ⟨hlo, hhi⟩ := abs_lt.mp (herr x)
      rw [hshift x, abs_lt]
      exact ⟨by linarith, by linarith⟩⟩

/-- ICNN density on compact cubes: for any softplus-type activation `s` (including both
`Real.relu` and `Real.softplus`), ICNN potentials with activation `s` are uniformly dense from below
in the continuous convex functions on `[a, b]^d` (`a ≤ b`). -/
theorem prop_icnn_density_convex_closedCube {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {s : ℝ → ℝ} (hs : IsSoftplusType s) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (closedCube d a b))
    (hf_conv : ConvexOn ℝ (closedCube d a b) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsIcnnPotential s g ∧ (∀ x ∈ closedCube d a b, g x ≤ f x) ∧
        ∀ x ∈ closedCube d a b, |f x - g x| < ε := by
  obtain ⟨g_max, hg_max, hg_le, hg_err⟩ :=
    prop_maxout_closedCube hab hf_cont hf_conv (half_pos hε)
  obtain ⟨g, hg_icnn, hg_le_max, hg_err_max⟩ :=
    exists_isIcnnPotential_approx_relu_global hs hg_max.isIcnnPotential_relu (half_pos hε)
  refine ⟨g, hg_icnn, fun x hx ↦ (hg_le_max x).trans (hg_le x hx), fun x hx ↦ ?_⟩
  linarith [abs_sub_le (f x) (g_max x) (g x), hg_err x hx, hg_err_max x]

/-- ICNNs with any softplus-type activation `s` are uniformly dense from below in
`convexContOn (unitCube d)`. -/
theorem prop_icnn_density_convex {d : ℕ} {s : ℝ → ℝ} (hs : IsSoftplusType s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ convexContOn (unitCube d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsIcnnPotential s g ∧ (∀ x ∈ unitCube d, g x ≤ f x) ∧
        ∀ x ∈ unitCube d, |f x - g x| < ε :=
  prop_icnn_density_convex_closedCube zero_le_one hs hf.1 hf.2 hε

/-- ICNNs with `Real.relu` activation are uniformly dense from below in
`convexContOn (unitCube d)`. -/
theorem prop_icnn_density_convex_relu {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ convexContOn (unitCube d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsIcnnPotential Real.relu g ∧ (∀ x ∈ unitCube d, g x ≤ f x) ∧
        ∀ x ∈ unitCube d, |f x - g x| < ε :=
  prop_icnn_density_convex isSoftplusType_relu hf hε

/-- Global pointwise approximation by ICNN potentials via compact cube exhaustion: every convex
function `G : EuclideanSpace ℝ (Fin d) → ℝ` is the pointwise limit everywhere on `ℝ^d` of a
sequence of ICNN potentials with activation `s`. -/
theorem exists_seq_icnnPotential_tendsto {d : ℕ} {s : ℝ → ℝ} (hs : IsSoftplusType s)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : ConvexOn ℝ Set.univ G) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, IsIcnnPotential s (F n)) ∧ (∀ n, ConvexOn ℝ Set.univ (F n)) ∧
        ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) := by
  have hG_cont : Continuous G := continuousOn_univ.mp (hG.continuousOn isOpen_univ)
  obtain ⟨_, hs_conv, _, _⟩ := (isSoftplusType_iff s).mp hs
  have hstep : ∀ n : ℕ, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsIcnnPotential s g ∧
        ∀ x ∈ closedCube d (-(n : ℝ) - 1) ((n : ℝ) + 1),
          |G x - g x| < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hab : -(n : ℝ) - 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨g, hg_icnn, _, hg_err⟩ := prop_icnn_density_convex_closedCube hab hs
      hG_cont.continuousOn (hG.subset (subset_univ _) (convex_closedCube _ _ _))
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨g, hg_icnn, hg_err⟩
  choose F hF_icnn hF_err using hstep
  refine ⟨F, hF_icnn, fun n ↦ (hF_icnn n).convexOn hs_conv hs.monotone, fun x ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖x‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have hn₁ : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hn)
  have hn₂ : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
  have hx_mem : x ∈ closedCube d (-(n : ℝ) - 1) ((n : ℝ) + 1) := fun i ↦ by
    have hle : |x.ofLp i| ≤ (n : ℝ) + 1 := by linarith [abs_ofLp_le_norm x i]
    exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine (hF_err n x hx_mem).trans ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  linarith [(div_lt_iff₀ hε).mp (by linarith : 1 / ε < (n : ℝ) + 1)]

/-! ### 3. Gradient Convergence for Convex Potential Sequences (`thm:diff_convex_converge`) -/

private lemma hasDerivAt_line_gradient {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ u x)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ u (x + t • v)) ⟪gradient u x, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hgrad : HasFDerivAt u
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient u x))
      (x + (0 : ℝ) • v) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt
  simpa [Function.comp_def] using hgrad.comp_hasDerivAt (0 : ℝ) hline

private lemma inner_gradient_sub_le_of_convexOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ConvexOn ℝ Ω u)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hd : DifferentiableAt ℝ u x) :
    ⟪gradient u x, y - x⟫_ℝ ≤ u y - u x := by
  have hderiv := (hasDerivAt_line_gradient hd (y - x)).tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hderiv
  refine le_of_tendsto hderiv ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hconv_pt : x + t • (y - x) = (1 - t) • x + t • y := by
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hineq := @hu.2 x hx y hy (1 - t) t (by linarith [ht.2]) ht.1.le (by ring)
  rw [← hconv_pt] at hineq
  simp only [smul_eq_mul] at hineq
  calc t⁻¹ * (u (x + t • (y - x)) - u x)
      ≤ t⁻¹ * (t * (u y - u x)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
    _ = u y - u x := inv_mul_cancel_left₀ ht.1.ne' _

/-- **Pointwise gradient convergence for convex functions at a shared differentiability point**:
if convex functions `F_n` on an open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` converge pointwise on `Ω`
to `G`, and `G` as well as every `F_n` is differentiable at `x ∈ Ω`, then
`gradient (F n) x → gradient G x` as `n → ∞`. -/
theorem tendsto_gradient_of_convexOn_differentiableAt {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hF_conv : ∀ n, ConvexOn ℝ Ω (F n)) (hF_diff : ∀ n, DifferentiableAt ℝ (F n) x)
    (hG_diff : DifferentiableAt ℝ G x)
    (hFG : ∀ y ∈ Ω, Tendsto (fun n ↦ F n y) atTop (𝓝 (G y))) :
    Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x)) := by
  have hinner : ∀ v : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ ⟪gradient (F n) x, v⟫_ℝ) atTop (𝓝 ⟪gradient G x, v⟫_ℝ) := by
    intro v
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hline_pos : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    have hline_neg : ContinuousAt (fun t : ℝ ↦ x - t • v) 0 := by fun_prop
    have hmem_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω :=
      nhdsWithin_le_nhds (hline_pos.eventually (by simpa using hΩ.mem_nhds hx))
    have hmem_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • v ∈ Ω :=
      nhdsWithin_le_nhds (hline_neg.eventually (by simpa using hΩ.mem_nhds hx))
    have hsl_right : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (G (x + t • v) - G x) < ⟪gradient G x, v⟫_ℝ + ε / 2 := by
      have hr := (hasDerivAt_line_gradient hG_diff v).tendsto_slope_zero_right
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hr
      exact hr.eventually (gt_mem_nhds (by linarith : ⟪gradient G x, v⟫_ℝ <
        ⟪gradient G x, v⟫_ℝ + ε / 2))
    have hsl_left : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ⟪gradient G x, v⟫_ℝ - ε / 2 < t⁻¹ * (G x - G (x - t • v)) := by
      have hneg := (hasDerivAt_line_gradient hG_diff (-v)).tendsto_slope_zero_right
      simp only [zero_add, zero_smul, neg_zero, add_zero, smul_neg, inner_neg_right,
        smul_eq_mul] at hneg
      have hneg' := hneg.neg
      rw [neg_neg] at hneg'
      refine (hneg'.congr' ?_).eventually (lt_mem_nhds (by linarith :
        ⟪gradient G x, v⟫_ℝ - ε / 2 < ⟪gradient G x, v⟫_ℝ))
      exact Eventually.of_forall fun t ↦ by dsimp only; rw [← sub_eq_add_neg x (t • v)]; ring
    obtain ⟨t, ht_pos, hxt_pos, hxt_neg, hG_hi, hG_lo⟩ :=
      ((eventually_mem_nhdsWithin).and
        (hmem_pos.and (hmem_neg.and (hsl_right.and hsl_left)))).exists
    have hlim_hi : Tendsto (fun n ↦ t⁻¹ * (F n (x + t • v) - F n x)) atTop
        (𝓝 (t⁻¹ * (G (x + t • v) - G x))) :=
      tendsto_const_nhds.mul ((hFG _ hxt_pos).sub (hFG _ hx))
    have hlim_lo : Tendsto (fun n ↦ t⁻¹ * (F n x - F n (x - t • v))) atTop
        (𝓝 (t⁻¹ * (G x - G (x - t • v)))) :=
      tendsto_const_nhds.mul ((hFG _ hx).sub (hFG _ hxt_neg))
    filter_upwards [hlim_hi.eventually (gt_mem_nhds (by linarith :
        t⁻¹ * (G (x + t • v) - G x) < ⟪gradient G x, v⟫_ℝ + ε)),
      hlim_lo.eventually (lt_mem_nhds (by linarith :
        ⟪gradient G x, v⟫_ℝ - ε < t⁻¹ * (G x - G (x - t • v))))] with n hnhi hnlo
    have hsec_pos := inner_gradient_sub_le_of_convexOn (hF_conv n) hx hxt_pos (hF_diff n)
    have hsec_neg := inner_gradient_sub_le_of_convexOn (hF_conv n) hx hxt_neg (hF_diff n)
    rw [add_sub_cancel_left, inner_smul_right] at hsec_pos
    have hsub_neg : x - t • v - x = -(t • v) := by abel
    rw [hsub_neg, inner_neg_right, inner_smul_right] at hsec_neg
    have hgrad_le : ⟪gradient (F n) x, v⟫_ℝ ≤ t⁻¹ * (F n (x + t • v) - F n x) :=
      (inv_mul_cancel_left₀ ht_pos.ne' _).symm.trans_le
        (mul_le_mul_of_nonneg_left hsec_pos (inv_nonneg.mpr ht_pos.le))
    have hgrad_ge : t⁻¹ * (F n x - F n (x - t • v)) ≤ ⟪gradient (F n) x, v⟫_ℝ :=
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)).trans_eq
        (inv_mul_cancel_left₀ ht_pos.ne' _)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hpi : Tendsto (fun n ↦ (EuclideanSpace.equiv (Fin d) ℝ) (gradient (F n) x)) atTop
      (𝓝 ((EuclideanSpace.equiv (Fin d) ℝ) (gradient G x))) := by
    rw [tendsto_pi_nhds]; intro i
    have hi := hinner (EuclideanSpace.single i (1 : ℝ))
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hi
    exact hi
  simpa [Function.comp_def] using
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousAt.tendsto.comp hpi

/-- Almost-everywhere gradient convergence for differentiable convex potentials: if
`F_n : EuclideanSpace ℝ (Fin d) → ℝ` are differentiable convex functions converging pointwise
everywhere to a convex function `G`, then for Lebesgue-almost every `x ∈ ℝ^d`, `G` is
differentiable at `x` and `∇ F_n(x) → ∇ G(x)`. -/
theorem thm_diff_convex_converge {d : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_diff : ∀ n, Differentiable ℝ (F n)) (hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n))
    (hG_conv : ConvexOn ℝ Set.univ G)
    (hFG : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ G x ∧ Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x)) := by
  filter_upwards [hG_conv.ae_differentiableAt_of_mem (μ := volume)] with x hxG
  have hGx : DifferentiableAt ℝ G x := hxG (mem_univ x)
  exact ⟨hGx, tendsto_gradient_of_convexOn_differentiableAt isOpen_univ (mem_univ x) hF_conv
    (fun n ↦ hF_diff n x) hGx (fun y _ ↦ hFG y)⟩

/-- **General almost-everywhere gradient convergence for arbitrary convex sequences**: if
`F_n : EuclideanSpace ℝ (Fin d) → ℝ` are convex functions (not assumed everywhere differentiable,
e.g. ReLU-ICNN potentials) converging pointwise to a convex function `G`, then for Lebesgue-almost
every `x ∈ ℝ^d`, `G` and every `F_n` are differentiable at `x` and `∇ F_n(x) → ∇ G(x)`. -/
theorem ae_tendsto_gradient_of_convexOn_tendsto {d : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n)) (hG_conv : ConvexOn ℝ Set.univ G)
    (hFG : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ G x ∧ (∀ n, DifferentiableAt ℝ (F n) x) ∧
        Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x)) := by
  have hF_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ n, DifferentiableAt ℝ (F n) x := by
    rw [ae_all_iff]; intro n
    filter_upwards [(hF_conv n).ae_differentiableAt_of_mem (μ := volume)] with x hx
    exact hx (mem_univ x)
  filter_upwards [hG_conv.ae_differentiableAt_of_mem (μ := volume), hF_ae] with x hxG hxF
  have hGx : DifferentiableAt ℝ G x := hxG (mem_univ x)
  exact ⟨hGx, hxF, tendsto_gradient_of_convexOn_differentiableAt isOpen_univ (mem_univ x) hF_conv
    hxF hGx (fun y _ ↦ hFG y)⟩

/-- Extended-real gradient convergence on the interior of the effective domain: if
`G : EuclideanSpace ℝ (Fin d) → EReal` has convex epigraph and never takes `⊥`, and differentiable
convex potentials `F_n` converge pointwise to `(G x).toReal` on `interior {x | G x ≠ ⊤}`, then for
Lebesgue-almost every `x ∈ interior {x | G x ≠ ⊤}`, `G.toReal` is differentiable at `x` and
`∇ F_n(x) → ∇ (G.toReal)(x)`. -/
theorem ae_tendsto_gradient_toReal_of_mem_interior {d : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {G : EuclideanSpace ℝ (Fin d) → EReal}
    (hF_diff : ∀ n, Differentiable ℝ (F n)) (hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n))
    (hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | G p.1 ≤ p.2})
    (hG_bot : ∀ x, G x ≠ ⊥)
    (hFG : ∀ x ∈ interior {x | G x ≠ ⊤}, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x).toReal)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∈ interior {x | G x ≠ ⊤} →
      DifferentiableAt ℝ (fun z ↦ (G z).toReal) x ∧
        Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient (fun z ↦ (G z).toReal) x)) := by
  have hG_conv : ConvexOn ℝ (interior {x | G x ≠ ⊤}) (fun z ↦ (G z).toReal) :=
    (TauCeti.convexOn_toReal hG_epi hG_bot).subset interior_subset
      (TauCeti.convex_setOf_ne_top hG_epi).interior
  filter_upwards [hG_conv.ae_differentiableAt_of_mem (μ := volume)] with x hxG hx_mem
  have hGx := hxG hx_mem
  exact ⟨hGx, tendsto_gradient_of_convexOn_differentiableAt isOpen_interior hx_mem
    (fun n ↦ (hF_conv n).subset (subset_univ _) (TauCeti.convex_setOf_ne_top hG_epi).interior)
    (fun n ↦ hF_diff n x) hGx hFG⟩

private lemma hasDerivAt_sq_relu (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.relu s ^ 2) (2 * Real.relu t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.relu_of_nonpos ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [Real.relu_of_nonpos hs.le, sq, zero_mul]
  · rw [Real.relu_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs hs_ne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [zero_add, Real.relu_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, Real.dist_eq]
    have hr : |Real.relu s| ≤ |s| :=
      (abs_of_nonneg (Real.relu_nonneg s)).trans_le (Real.relu_le_abs s)
    have habs : |s⁻¹ * Real.relu s ^ 2| ≤ |s| := by
      rw [abs_mul, abs_inv, abs_pow]
      calc |s|⁻¹ * |Real.relu s| ^ 2
          ≤ |s|⁻¹ * |s| ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr 2)
              (inv_nonneg.mpr (abs_nonneg s))
        _ = |s| := by have hs_pos : |s| ≠ 0 := abs_ne_zero.mpr hs_ne; field_simp [hs_pos]
    exact habs.trans_lt hs
  · rw [Real.relu_of_nonneg ht.le]
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
    rw [pow_one] at hpow
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [Real.relu_of_nonneg hs.le]

private lemma convexOn_sq_relu : ConvexOn ℝ Set.univ (fun s : ℝ ↦ Real.relu s ^ 2) := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.relu s ^ 2) :=
    fun t ↦ (hasDerivAt_sq_relu t).differentiableAt
  have hderiv : deriv (fun s : ℝ ↦ Real.relu s ^ 2) = fun t ↦ 2 * Real.relu t :=
    funext fun t ↦ (hasDerivAt_sq_relu t).deriv
  apply MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [hderiv]; intro _ _ _ _ hxy; exact mul_le_mul_of_nonneg_left (Real.relu_mono hxy) zero_le_two

/-- **Extended-real proper-convex counterexample (`README.md#formalization-notes`)**: for the proper
extended-real
convex indicator `G(x) = 0` on `[-1, 1]` and `⊤` outside `[-1, 1]` on `EuclideanSpace ℝ (Fin 1)`,
smooth convex functions `F_n(x) = n * (relu(x_0 - 1)^2 + relu(-x_0 - 1)^2)` satisfy `F_n(x) → G(x)`
in `EReal` everywhere, yet `G = ⊤` and `‖∇ F_n(x)‖ → +∞` on a set of positive Lebesgue measure. -/
theorem exists_proper_ereal_convex_not_ae_differentiable :
    ∃ (F : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (G : EuclideanSpace ℝ (Fin 1) → EReal),
      (∀ n, Differentiable ℝ (F n)) ∧ (∀ n, ConvexOn ℝ Set.univ (F n)) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | G p.1 ≤ p.2} ∧
      G 0 ≠ ⊤ ∧ (∀ x, G x ≠ ⊥) ∧
      (∀ x, Tendsto (fun n ↦ (F n x : EReal)) atTop (𝓝 (G x))) ∧
      ¬ (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), G x ≠ ⊤) ∧
      ¬ (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
          ∃ v, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 v)) := by
  classical
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ Real.relu (x 0 - 1) ^ 2 + Real.relu (-x 0 - 1) ^ 2
  let F : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n x ↦ (n : ℝ) * φ x
  let G : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ if |x 0| ≤ 1 then 0 else ⊤
  have hproj : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (coordCLM 1 0).differentiable
  have hsq_diff : Differentiable ℝ (fun s : ℝ ↦ Real.relu s ^ 2) :=
    fun t ↦ (hasDerivAt_sq_relu t).differentiableAt
  have hφ_diff : Differentiable ℝ φ :=
    (hsq_diff.comp (hproj.sub_const 1)).add (hsq_diff.comp (hproj.neg.sub_const 1))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    have h1 : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.relu (x 0 - 1) ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hlin : (a • x + b • y) 0 - 1 = a * (x 0 - 1) + b * (y 0 - 1) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      dsimp only
      rw [hlin]
      exact @convexOn_sq_relu.2 _ (mem_univ _) _ (mem_univ _) a b ha hb hab
    have h2 : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.relu (-x 0 - 1) ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hlin : -(a • x + b • y) 0 - 1 = a * (-x 0 - 1) + b * (-y 0 - 1) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      dsimp only
      rw [hlin]
      exact @convexOn_sq_relu.2 _ (mem_univ _) _ (mem_univ _) a b ha hb hab
    exact h1.add h2
  have hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | G p.1 ≤ p.2} := by
    have hconv_dom : ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ 1} (fun _ ↦ (0 : ℝ)) := by
      refine convexOn_const 0 (fun x hx y hy a b ha hb hab ↦ ?_)
      simp only [Set.mem_ofPred, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc |a * x 0 + b * y 0|
          ≤ a * |x 0| + b * |y 0| := (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = 1 := by linarith
    simpa [G] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_dom
  set U : Set (EuclideanSpace ℝ (Fin 1)) := {x | (1 : ℝ) < x 0}
  have hU_open : IsOpen U := isOpen_Ioi.preimage (coordCLM 1 0).continuous
  have hU_ne : U.Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)), show (1 : ℝ) < 2 by norm_num⟩
  have hU_meas : (volume : Measure (EuclideanSpace ℝ (Fin 1))) U ≠ 0 :=
    hU_open.measure_ne_zero volume hU_ne
  refine ⟨F, G, fun n ↦ (differentiable_const (n : ℝ)).mul hφ_diff,
    fun n ↦ hφ_conv.smul (Nat.cast_nonneg n), hG_epi, by simp [G],
    fun x ↦ by dsimp [G]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · intro x
    dsimp [G, F, φ]
    split_ifs with hx
    · rw [abs_le] at hx
      simp [Real.relu_of_nonpos (by linarith : x 0 - 1 ≤ 0),
        Real.relu_of_nonpos (by linarith : -x 0 - 1 ≤ 0)]
    · push Not at hx
      have hpos : 0 < Real.relu (x 0 - 1) ^ 2 + Real.relu (-x 0 - 1) ^ 2 := by
        rcases lt_abs.mp hx with hx1 | hx2
        · rw [Real.relu_of_nonneg (by linarith : 0 ≤ x 0 - 1)]
          have hsq : 0 < (x 0 - 1) ^ 2 := sq_pos_of_pos (by linarith)
          positivity
        · rw [Real.relu_of_nonneg (by linarith : 0 ≤ -x 0 - 1)]
          have hsq : 0 < (-x 0 - 1) ^ 2 := sq_pos_of_pos (by linarith)
          positivity
      exact EReal.tendsto_coe_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
  · intro hae
    have hsub : U ⊆ {x | ¬ G x ≠ ⊤} := fun x hx hne ↦ by
      have hx1 : (1 : ℝ) < x.ofLp 0 := hx
      have habs : ¬ |x.ofLp 0| ≤ 1 := fun hle ↦ by linarith [(abs_le.mp hle).2]
      exact hne (ite_eq_right_iff.mpr fun h ↦ (habs h).elim)
    exact hU_meas (measure_mono_null hsub (ae_iff.mp hae))
  · intro hae
    have hsub : U ⊆ {x | ¬ ∃ v, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 v)} := by
      intro x hx ⟨v, hv⟩
      have hx1 : (1 : ℝ) < x.ofLp 0 := hx
      have hcoord : ∀ n : ℕ, gradient (F n) x 0 = (n : ℝ) * (2 * (x 0 - 1)) := by
        intro n
        let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
        have hd1 := hasDerivAt_line_gradient ((hφ_diff.const_mul (n : ℝ)) x) e₀
        have heq_fn : (fun t : ℝ ↦ F n (x + t • e₀)) =ᶠ[𝓝 0]
            fun t : ℝ ↦ (n : ℝ) * (x 0 + t - 1) ^ 2 := by
          have hcont : ContinuousAt (fun t : ℝ ↦ x 0 + t) 0 := by fun_prop
          filter_upwards [hcont.eventually (lt_mem_nhds (by simpa using hx1))] with t ht
          have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
          dsimp [F, φ]
          rw [he0, mul_one, Real.relu_of_nonneg (by linarith),
            Real.relu_of_nonpos (by linarith)]
          ring
        have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (x 0 + t - 1) ^ 2)
            ((n : ℝ) * (2 * (x 0 - 1))) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ x 0 + t - 1) 1 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).sub_const 1
          simpa using ((hasDerivAt_pow 2 (x 0 + 0 - 1)).comp (0 : ℝ) hlin).const_mul (n : ℝ)
        have hinner_eq := hd1.unique (hd2.congr_of_eventuallyEq heq_fn)
        rwa [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hinner_eq
      have hconv0 : Tendsto (fun n ↦ gradient (F n) x 0) atTop (𝓝 (v 0)) :=
        (coordCLM 1 0).continuous.continuousAt.tendsto.comp hv
      simp_rw [hcoord] at hconv0
      exact not_tendsto_nhds_of_tendsto_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith : 0 < 2 * (x 0 - 1)))
        (v 0) hconv0
    exact hU_meas (measure_mono_null hsub (ae_iff.mp hae))

end Papers.arxiv_2012_05942
