module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2012_06961.MeasurableSelection

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Problem Formulation, Offline Benchmark, Causal Policies, and Regret

Shared model foundation for Jiashuo Jiang, Xiaocheng Li, and Jiawei Zhang,
*Online Stochastic Optimization with Wasserstein Based Non-stationarity*, `arXiv:2012.06961`.

## Main declarations

* Functional metric and standing assumptions: `pointSupDiff`, `rhoDist`, `AssumptionOne`,
  `ZeroActionNonneg`, `AssumptionOne.secondCountableTopology`, and `AssumptionOne.measurable_edist`.
* Offline benchmark and measurable optimal selection: `offlineFeasible`, `policyReward`,
  `offlineOptVal`, `isCompact_offlineFeasible`, `exists_offlineOptimal`,
  `upperSemicontinuous_offlineOptVal`, `measurable_offlineOptVal`, `integrable_offlineOptVal`,
  and `exists_measurable_offlineOptimal`.
* Causal online policies and regret: `CausalPolicy`, `expectedRegret`, `worstCaseRegret`,
  and `measure_pi_map_update`.

## Source correspondence

Formalizes Section 2 (`\eqref{rho_dist}`, , `\eqref{PCP}`, `\eqref{policy}`,
`\eqref{regDef}`) of `arXiv:2012.06961`.

## Formalization Notes

Assumption 1 in `arXiv:2012.06961` omits the condition `f(0; θ) ≥ 0` used
implicitly when clamping dual variables and establishing dual price boundedness; this condition is
isolated explicitly as `ZeroActionNonneg`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Functional Metric and Assumption 1 -/

/-- Pointwise `\ell_\infty` discrepancy between `(f(x; θ₁), g(x; θ₁))` and
`(f(x; θ₂), g(x; θ₂))` at an action `x ∈ ℝ^k`. -/
def pointSupDiff {k m : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (θ₁ θ₂ : Θ) (x : Fin k → ℝ) : ℝ :=
  max |f x θ₁ - f x θ₂| ((Finset.univ.sup fun i : Fin m ↦ ‖g x θ₁ i - g x θ₂ i‖₊ : ℝ≥0) : ℝ)

lemma pointSupDiff_def {k m : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (θ₁ θ₂ : Θ) (x : Fin k → ℝ) :
    pointSupDiff f g θ₁ θ₂ x =
      max |f x θ₁ - f x θ₂|
        ((Finset.univ.sup fun i : Fin m ↦ ‖g x θ₁ i - g x θ₂ i‖₊ : ℝ≥0) : ℝ) := by rfl

private lemma pointSupDiff_eq_dist {k m : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (θ₁ θ₂ : Θ) (x : Fin k → ℝ) :
    pointSupDiff f g θ₁ θ₂ x = dist (f x θ₁, g x θ₁) (f x θ₂, g x θ₂) := by
  rw [pointSupDiff_def, Prod.dist_eq, Real.dist_eq, ← coe_nndist, nndist_pi_def]
  simp only [nnDist_eq_nnNorm]

lemma pointSupDiff_nonneg {k m : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (θ₁ θ₂ : Θ) (x : Fin k → ℝ) :
    0 ≤ pointSupDiff f g θ₁ θ₂ x := by
  rw [pointSupDiff_eq_dist]; exact dist_nonneg

/-- Functional supremum metric `\rho(θ₁, θ₂)` induced by `(f, g)` over the action set `X`. -/
noncomputable def rhoDist {k m : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (X : Set (Fin k → ℝ)) (θ₁ θ₂ : Θ) : ℝ :=
  sSup (pointSupDiff f g θ₁ θ₂ '' X)

lemma rhoDist_def {k m : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (X : Set (Fin k → ℝ)) (θ₁ θ₂ : Θ) :
    rhoDist f g X θ₁ θ₂ = sSup (pointSupDiff f g θ₁ θ₂ '' X) := by rfl

/-- Standing structural, boundedness, ratio, and convexity assumptions on the action set `X`,
reward function `f`, consumption functions `g`, and parameter metric space `Θ`. -/
structure AssumptionOne {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (q : ℝ) : Prop where
  /-- The action set `X` is compact. -/
  compact_X : IsCompact X
  /-- The action set `X` is convex. -/
  convex_X : Convex ℝ X
  /-- The zero action belongs to `X`. -/
  zero_mem_X : (0 : Fin k → ℝ) ∈ X
  /-- For each parameter `θ`, `x ↦ f x θ` is continuous on `X`. -/
  cont_f : ∀ θ, ContinuousOn (fun x ↦ f x θ) X
  /-- For each parameter `θ` and resource `i`, `x ↦ g x θ i` is continuous on `X`. -/
  cont_g : ∀ θ i, ContinuousOn (fun x ↦ g x θ i) X
  /-- The metric on `Θ` coincides with the functional supremum distance `rhoDist`. -/
  dist_eq_rho : ∀ θ₁ θ₂ : Θ, dist θ₁ θ₂ = rhoDist f g X θ₁ θ₂
  /-- The reward is uniformly bounded in absolute value by `1` on `X`. -/
  abs_f_le_one : ∀ x ∈ X, ∀ θ, |f x θ| ≤ 1
  /-- Resource consumption is nonnegative on `X`. -/
  g_nonneg : ∀ x ∈ X, ∀ θ i, 0 ≤ g x θ i
  /-- Resource consumption is bounded above by `1` on `X`. -/
  g_le_one : ∀ x ∈ X, ∀ θ i, g x θ i ≤ 1
  /-- The zero action consumes zero of every resource. -/
  g_zero : ∀ θ i, g 0 θ i = 0
  /-- The reward-to-consumption ratio bound `q` is strictly positive. -/
  q_pos : 0 < q
  /-- Reward is bounded by `q` times any positive resource consumption. -/
  f_le_q_mul_g : ∀ x ∈ X, ∀ θ i, 0 < g x θ i → f x θ ≤ q * g x θ i
  /-- For each `θ`, the reward `x ↦ f x θ` is concave on `X`. -/
  concave_f : ∀ θ, ConcaveOn ℝ X (fun x ↦ f x θ)
  /-- For each `θ` and `i`, the consumption `x ↦ g x θ i` is convex on `X`. -/
  convex_g : ∀ θ i, ConvexOn ℝ X (fun x ↦ g x θ i)

/-- Nonnegativity of the reward at the zero action for every parameter `θ`. -/
def ZeroActionNonneg {k : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ) : Prop :=
  ∀ θ, 0 ≤ f 0 θ

@[simp]
lemma zeroActionNonneg_iff {k : ℕ} {Θ : Type*} {f : (Fin k → ℝ) → Θ → ℝ} :
    ZeroActionNonneg f ↔ ∀ θ, 0 ≤ f 0 θ := Iff.rfl

section AssumptionOneProps

variable {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

/-- The action set `X` is nonempty under `AssumptionOne`. -/
lemma AssumptionOne.nonempty_X (h : AssumptionOne X f g q) : X.Nonempty :=
  ⟨0, h.zero_mem_X⟩

/-- The action set `X` is closed under `AssumptionOne`. -/
lemma AssumptionOne.isClosed_X (h : AssumptionOne X f g q) : IsClosed X :=
  h.compact_X.isClosed

/-- Pointwise `\ell_\infty` discrepancy on `X` is bounded by `2`. -/
theorem AssumptionOne.pointSupDiff_le_two (h : AssumptionOne X f g q)
    {x : Fin k → ℝ} (hx : x ∈ X) (θ₁ θ₂ : Θ) :
    pointSupDiff f g θ₁ θ₂ x ≤ 2 := by
  rw [pointSupDiff_def]
  refine max_le ?_ ?_
  · calc |f x θ₁ - f x θ₂| ≤ |f x θ₁| + |f x θ₂| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (h.abs_f_le_one x hx θ₁) (h.abs_f_le_one x hx θ₂)
      _ = 2 := by norm_num
  · have hsup : (Finset.univ.sup fun i : Fin m ↦ ‖g x θ₁ i - g x θ₂ i‖₊) ≤ (2 : ℝ≥0) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
      have h1 := h.g_nonneg x hx θ₁ i; have h2 := h.g_le_one x hx θ₁ i
      have h3 := h.g_nonneg x hx θ₂ i; have h4 := h.g_le_one x hx θ₂ i
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast hsup

private lemma AssumptionOne.bddAbove_pointSupDiff (h : AssumptionOne X f g q) (θ₁ θ₂ : Θ) :
    BddAbove (pointSupDiff f g θ₁ θ₂ '' X) :=
  ⟨2, by rintro _ ⟨x, hx, rfl⟩; exact h.pointSupDiff_le_two hx θ₁ θ₂⟩

/-- The functional metric `rhoDist` is bounded above by `2`. -/
theorem AssumptionOne.rhoDist_le_two (h : AssumptionOne X f g q) (θ₁ θ₂ : Θ) :
    rhoDist f g X θ₁ θ₂ ≤ 2 :=
  csSup_le (h.nonempty_X.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h.pointSupDiff_le_two hx θ₁ θ₂)

/-- The parameter space `Θ` has diameter at most `2`. -/
theorem AssumptionOne.dist_le_two (h : AssumptionOne X f g q) (θ₁ θ₂ : Θ) :
    dist θ₁ θ₂ ≤ 2 :=
  h.dist_eq_rho θ₁ θ₂ ▸ h.rhoDist_le_two θ₁ θ₂

private lemma AssumptionOne.pointSupDiff_le_dist (h : AssumptionOne X f g q)
    {x : Fin k → ℝ} (hx : x ∈ X) (θ₁ θ₂ : Θ) :
    pointSupDiff f g θ₁ θ₂ x ≤ dist θ₁ θ₂ := by
  rw [h.dist_eq_rho, rhoDist_def]
  exact le_csSup (h.bddAbove_pointSupDiff θ₁ θ₂) ⟨x, hx, rfl⟩

/-- For fixed `x ∈ X`, the reward is `1`-Lipschitz in `θ`. -/
theorem AssumptionOne.abs_f_sub_le_dist (h : AssumptionOne X f g q)
    {x : Fin k → ℝ} (hx : x ∈ X) (θ₁ θ₂ : Θ) :
    |f x θ₁ - f x θ₂| ≤ dist θ₁ θ₂ :=
  (le_max_left _ _).trans (h.pointSupDiff_le_dist hx θ₁ θ₂)

/-- For fixed `x ∈ X` and `i`, the cost function `g_i` is `1`-Lipschitz in `θ`. -/
theorem AssumptionOne.abs_g_sub_le_dist (h : AssumptionOne X f g q)
    {x : Fin k → ℝ} (hx : x ∈ X) (θ₁ θ₂ : Θ) (i : Fin m) :
    |g x θ₁ i - g x θ₂ i| ≤ dist θ₁ θ₂ := by
  have hi : |g x θ₁ i - g x θ₂ i| ≤
      ((Finset.univ.sup fun j : Fin m ↦ ‖g x θ₁ j - g x θ₂ j‖₊ : ℝ≥0) : ℝ) := by
    have hle := Finset.le_sup (f := fun j : Fin m ↦ ‖g x θ₁ j - g x θ₂ j‖₊) (Finset.mem_univ i)
    have hcoe : (‖g x θ₁ i - g x θ₂ i‖₊ : ℝ) ≤
        ((Finset.univ.sup fun j : Fin m ↦ ‖g x θ₁ j - g x θ₂ j‖₊ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hle
    simpa [coe_nnNorm, Real.norm_eq_abs] using hcoe
  exact hi.trans ((le_max_right _ _).trans (h.pointSupDiff_le_dist hx θ₁ θ₂))

/-- For fixed `x ∈ X`, `θ ↦ f x θ` is continuous on `Θ`. -/
theorem AssumptionOne.continuous_f_snd (h : AssumptionOne X f g q)
    {x : Fin k → ℝ} (hx : x ∈ X) : Continuous (fun θ ↦ f x θ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ ↦ by
    simpa [Real.dist_eq] using h.abs_f_sub_le_dist hx θ₁ θ₂).continuous

/-- For fixed `x ∈ X` and `i`, `θ ↦ g x θ i` is continuous on `Θ`. -/
theorem AssumptionOne.continuous_g_snd (h : AssumptionOne X f g q)
    {x : Fin k → ℝ} (hx : x ∈ X) (i : Fin m) : Continuous (fun θ ↦ g x θ i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ ↦ by
    simpa [Real.dist_eq] using h.abs_g_sub_le_dist hx θ₁ θ₂ i).continuous

private lemma continuousOn_prod_of_continuousOn_fst_of_lipschitz
    {u : (Fin k → ℝ) → Θ → ℝ} (hcont : ∀ θ, ContinuousOn (fun x ↦ u x θ) X)
    (hlip : ∀ x ∈ X, ∀ θ₁ θ₂, |u x θ₁ - u x θ₂| ≤ dist θ₁ θ₂) :
    ContinuousOn (fun p : (Fin k → ℝ) × Θ ↦ u p.1 p.2) (X ×ˢ Set.univ) := by
  intro ⟨x₀, θ₀⟩ ⟨hx₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδx⟩ := Metric.continuousWithinAt_iff.mp (hcont θ₀ x₀ hx₀) (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨x, θ⟩ ⟨hx, _⟩ hdist
  have hdx : dist x x₀ < δ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdθ : dist θ θ₀ < ε / 2 := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : |u x θ₀ - u x₀ θ₀| < ε / 2 := by simpa [Real.dist_eq] using hδx hx hdx
  have h2 : |u x θ - u x θ₀| ≤ dist θ θ₀ := hlip x hx θ θ₀
  rw [Real.dist_eq]
  calc |u x θ - u x₀ θ₀| = |(u x θ - u x θ₀) + (u x θ₀ - u x₀ θ₀)| := by ring_nf
    _ ≤ |u x θ - u x θ₀| + |u x θ₀ - u x₀ θ₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h2.trans_lt hdθ) h1
    _ = ε := add_halves ε

/-- Joint continuity of `(x, θ) ↦ f x θ` on `X × Θ`. -/
theorem AssumptionOne.continuousOn_f_prod (h : AssumptionOne X f g q) :
    ContinuousOn (fun p : (Fin k → ℝ) × Θ ↦ f p.1 p.2) (X ×ˢ Set.univ) :=
  continuousOn_prod_of_continuousOn_fst_of_lipschitz h.cont_f (fun _ hx ↦ h.abs_f_sub_le_dist hx)

/-- Joint continuity of `(x, θ) ↦ g x θ i` on `X × Θ`. -/
theorem AssumptionOne.continuousOn_g_prod (h : AssumptionOne X f g q) (i : Fin m) :
    ContinuousOn (fun p : (Fin k → ℝ) × Θ ↦ g p.1 p.2 i) (X ×ˢ Set.univ) :=
  continuousOn_prod_of_continuousOn_fst_of_lipschitz (fun θ ↦ h.cont_g θ i)
    (fun _ hx θ₁ θ₂ ↦ h.abs_g_sub_le_dist hx θ₁ θ₂ i)

/-- Under `AssumptionOne`, `Θ` is second-countable via isometric embedding into
`C(X, ℝ × (Fin m → ℝ))`. -/
theorem AssumptionOne.secondCountableTopology (h : AssumptionOne X f g q) :
    SecondCountableTopology Θ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp h.compact_X
  let Φ : Θ → C(X, ℝ × (Fin m → ℝ)) := fun θ ↦
    ⟨fun x ↦ (f x.1 θ, g x.1 θ),
      (continuousOn_iff_continuous_domRestrict.mp (h.cont_f θ)).prodMk
        (continuous_pi fun i ↦ continuousOn_iff_continuous_domRestrict.mp (h.cont_g θ i))⟩
  have hΦ_eval : ∀ (θ : Θ) (x : X), Φ θ x = (f x.1 θ, g x.1 θ) := fun _ _ ↦ rfl
  have hΦ : Isometry Φ := Isometry.of_dist_eq fun θ₁ θ₂ ↦ by
    rw [ContinuousMap.dist_eq_iSup, h.dist_eq_rho, rhoDist_def]
    have hrange : Set.range (fun x : X ↦ dist (Φ θ₁ x) (Φ θ₂ x)) =
        pointSupDiff f g θ₁ θ₂ '' X := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Subtype.exists]
      refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
      · simpa [hΦ_eval, pointSupDiff_eq_dist] using hy
      · simpa [hΦ_eval, pointSupDiff_eq_dist] using hy
    rw [← sSup_range, hrange]
  exact hΦ.isEmbedding.secondCountableTopology

/-- Under `AssumptionOne` and `[BorelSpace Θ]`, the extended ground distance on `Θ × Θ` is
jointly measurable. -/
theorem AssumptionOne.measurable_edist [MeasurableSpace Θ] [BorelSpace Θ]
    (h : AssumptionOne X f g q) :
    Measurable (fun z : Θ × Θ ↦ edist z.1 z.2) := by
  have := h.secondCountableTopology
  exact continuous_edist.measurable

/-- Composing a function continuous on a closed subset `s` with a measurable map landing in `s`
yields a measurable map. -/
theorem measurable_comp_continuousOn_closed {Ω α β : Type*}
    [MeasurableSpace Ω] [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {s : Set α} {u : α → β} (hu : ContinuousOn u s)
    {φ : Ω → α} (hφ : Measurable φ) (hmem : ∀ ω, φ ω ∈ s) :
    Measurable (fun ω ↦ u (φ ω)) := by
  have hsub : Measurable (fun ω ↦ (⟨φ ω, hmem ω⟩ : s)) := hφ.subtype_mk
  exact (continuousOn_iff_continuous_domRestrict.mp hu).measurable.comp hsub

end AssumptionOneProps

/-! ### 2. Offline Problem `(PCP)` -/

/-- Offline feasibility of an action profile `xs` under realized parameter profile `H` and
capacity vector `c`. -/
def offlineFeasible {k m T : ℕ} {Θ : Type*} (X : Set (Fin k → ℝ))
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (H : Fin T → Θ) (xs : Fin T → Fin k → ℝ) : Prop :=
  (∀ t, xs t ∈ X) ∧ ∀ i, ∑ t, g (xs t) (H t) i ≤ c i

@[simp]
lemma offlineFeasible_iff {k m T : ℕ} {Θ : Type*} {X : Set (Fin k → ℝ)}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
    {H : Fin T → Θ} {xs : Fin T → Fin k → ℝ} :
    offlineFeasible X g c H xs ↔ (∀ t, xs t ∈ X) ∧ ∀ i, ∑ t, g (xs t) (H t) i ≤ c i := Iff.rfl

lemma offlineFeasible.mem_X {k m T : ℕ} {Θ : Type*} {X : Set (Fin k → ℝ)}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
    {H : Fin T → Θ} {xs : Fin T → Fin k → ℝ}
    (hxs : offlineFeasible X g c H xs) (t : Fin T) : xs t ∈ X :=
  (offlineFeasible_iff.mp hxs).1 t

lemma offlineFeasible.sum_g_le {k m T : ℕ} {Θ : Type*} {X : Set (Fin k → ℝ)}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
    {H : Fin T → Θ} {xs : Fin T → Fin k → ℝ}
    (hxs : offlineFeasible X g c H xs) (i : Fin m) : ∑ t, g (xs t) (H t) i ≤ c i :=
  (offlineFeasible_iff.mp hxs).2 i

/-- Total reward collected by an action profile `xs` on realized parameter profile `H`. -/
def policyReward {k T : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (H : Fin T → Θ) (xs : Fin T → Fin k → ℝ) : ℝ :=
  ∑ t, f (xs t) (H t)

lemma policyReward_def {k T : ℕ} {Θ : Type*} (f : (Fin k → ℝ) → Θ → ℝ)
    (H : Fin T → Θ) (xs : Fin T → Fin k → ℝ) :
    policyReward f H xs = ∑ t, f (xs t) (H t) := by rfl

/-- Offline optimal objective value `R_T^*(H)` of the parameterized convex program. -/
noncomputable def offlineOptVal {k m T : ℕ} {Θ : Type*} (X : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (c : Fin m → ℝ) (H : Fin T → Θ) : ℝ :=
  sSup (policyReward f H '' {xs | offlineFeasible X g c H xs})

lemma offlineOptVal_def {k m T : ℕ} {Θ : Type*} (X : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (c : Fin m → ℝ) (H : Fin T → Θ) :
    offlineOptVal X f g c H = sSup (policyReward f H '' {xs | offlineFeasible X g c H xs}) := by rfl

section OfflineProps

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

/-- The zero action sequence is offline feasible whenever capacities are nonnegative. -/
lemma offlineFeasible_zero (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) (H : Fin T → Θ) :
    offlineFeasible X g c H (fun _ ↦ 0) :=
  ⟨fun _ ↦ h.zero_mem_X, fun i ↦ by simpa [h.g_zero] using hc i⟩

/-- Any action profile inside `X` collects reward bounded in absolute value by `T`. -/
lemma abs_policyReward_le (h : AssumptionOne X f g q) {H : Fin T → Θ} {xs : Fin T → Fin k → ℝ}
    (hxs : ∀ t, xs t ∈ X) :
    |policyReward f H xs| ≤ (T : ℝ) := by
  rw [policyReward_def]
  calc |∑ t : Fin T, f (xs t) (H t)|
      ≤ ∑ t : Fin T, |f (xs t) (H t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ h.abs_f_le_one _ (hxs t) _
    _ = (T : ℝ) := by simp

private lemma bddAbove_policyReward (h : AssumptionOne X f g q) (H : Fin T → Θ) :
    BddAbove (policyReward f H '' {xs | offlineFeasible X g c H xs}) :=
  ⟨(T : ℝ), by
    rintro _ ⟨xs, hxs, rfl⟩
    exact (le_abs_self _).trans (abs_policyReward_le h hxs.1)⟩

/-- Every offline feasible action profile has reward at most `offlineOptVal`. -/
theorem offlineOptVal_ge_of_feasible (h : AssumptionOne X f g q) {H : Fin T → Θ}
    {xs : Fin T → Fin k → ℝ} (hxs : offlineFeasible X g c H xs) :
    policyReward f H xs ≤ offlineOptVal X f g c H := by
  rw [offlineOptVal_def]
  exact le_csSup (bddAbove_policyReward h H) ⟨xs, hxs, rfl⟩

/-- The offline feasible set `{xs | offlineFeasible X g c H xs}` is compact. -/
theorem isCompact_offlineFeasible (h : AssumptionOne X f g q) (H : Fin T → Θ) :
    IsCompact {xs : Fin T → Fin k → ℝ | offlineFeasible X g c H xs} := by
  let B : Set (Fin T → Fin k → ℝ) := Set.univ.pi fun _ : Fin T ↦ X
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ h.compact_X
  have hB_closed : IsClosed B := hB_comp.isClosed
  have hF_eq : {xs : Fin T → Fin k → ℝ | offlineFeasible X g c H xs} =
      B ∩ ⋂ i : Fin m, (B ∩
        (fun xs : Fin T → Fin k → ℝ ↦ ∑ t, g (xs t) (H t) i) ⁻¹' Iic (c i)) := by
    ext xs
    simp only [mem_ofPred_eq, offlineFeasible_iff, mem_inter_iff, mem_iInter, mem_preimage,
      mem_Iic, Set.mem_pi, mem_univ, forall_true_left, B]
    exact ⟨fun ⟨hx, hg⟩ ↦ ⟨hx, fun i ↦ ⟨hx, hg i⟩⟩, fun ⟨hx, hg⟩ ↦ ⟨hx, fun i ↦ (hg i).2⟩⟩
  rw [hF_eq]
  refine hB_comp.inter_right (isClosed_iInter fun i ↦ ?_)
  have hci : ContinuousOn (fun xs : Fin T → Fin k → ℝ ↦ ∑ t, g (xs t) (H t) i) B :=
    continuousOn_finsetSum _ fun t _ ↦
      (h.cont_g (H t) i).comp (continuous_apply t).continuousOn fun xs hxs ↦ hxs t (mem_univ t)
  exact hci.preimage_isClosed_of_isClosed hB_closed isClosed_Iic

/-- Attainment of the offline optimum on the compact feasible set. -/
theorem exists_offlineOptimal (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) (H : Fin T → Θ) :
    ∃ xs : Fin T → Fin k → ℝ,
      offlineFeasible X g c H xs ∧ policyReward f H xs = offlineOptVal X f g c H := by
  have hcont : ContinuousOn (policyReward f H) {xs | offlineFeasible X g c H xs} :=
    continuousOn_finsetSum _ fun t _ ↦
      (h.cont_f (H t)).comp (continuous_apply t).continuousOn fun xs hxs ↦ hxs.1 t
  obtain ⟨xs, hxs_mem, hxs_max⟩ := (isCompact_offlineFeasible h H).exists_isMaxOn
    ⟨fun _ ↦ 0, offlineFeasible_zero h hc H⟩ hcont
  refine ⟨xs, hxs_mem, ?_⟩
  exact (show IsGreatest (policyReward f H '' {xs' | offlineFeasible X g c H xs'})
    (policyReward f H xs) from
    ⟨⟨xs, hxs_mem, rfl⟩, by rintro _ ⟨xs', hxs', rfl⟩; exact hxs_max hxs'⟩).csSup_eq.symm

/-- The offline optimal value is bounded in absolute value by `T`. -/
theorem abs_offlineOptVal_le (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) (H : Fin T → Θ) :
    |offlineOptVal X f g c H| ≤ (T : ℝ) := by
  obtain ⟨xs, hxs, hval⟩ := exists_offlineOptimal h hc H
  rw [← hval]
  exact abs_policyReward_le h hxs.1

private lemma isCompact_offlineFeasible_inter (h : AssumptionOne X f g q)
    {K : Set (Fin T → Fin k → ℝ)} (hK : IsClosed K) (H : Fin T → Θ) :
    IsCompact ({xs : Fin T → Fin k → ℝ | offlineFeasible X g c H xs} ∩ K) :=
  (isCompact_offlineFeasible h H).inter_right hK

private lemma isClosed_nonempty_offlineFeasible_inter (h : AssumptionOne X f g q)
    {K : Set (Fin T → Fin k → ℝ)} (hK : IsClosed K) :
    IsClosed {H : Fin T → Θ |
      ({xs : Fin T → Fin k → ℝ | offlineFeasible X g c H xs} ∩ K).Nonempty} := by
  refine isSeqClosed_iff_isClosed.mp fun Hn H hHn hlim ↦ ?_
  let B : Set (Fin T → Fin k → ℝ) := Set.univ.pi fun _ : Fin T ↦ X
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ h.compact_X
  choose xsn hxsn_feas hxsn_K using hHn
  obtain ⟨xs, hxs_B, φ, hφ_mono, hφ_lim⟩ :=
    hB_comp.isSeqCompact (fun n t _ ↦ (hxsn_feas n).1 t)
  have hxs_K : xs ∈ K := hK.isSeqClosed (fun n ↦ hxsn_K (φ n)) hφ_lim
  have hlim_φ : Tendsto (fun n ↦ Hn (φ n)) atTop (𝓝 H) := hlim.comp hφ_mono.tendsto_atTop
  have hxs_cap : ∀ i : Fin m, ∑ t, g (xs t) (H t) i ≤ c i := fun i ↦ by
    have hgt : ∀ t : Fin T,
        Tendsto (fun n ↦ g (xsn (φ n) t) (Hn (φ n) t) i) atTop (𝓝 (g (xs t) (H t) i)) :=
      fun t ↦ by
        have hpair : Tendsto (fun n ↦ (xsn (φ n) t, Hn (φ n) t)) atTop (𝓝 (xs t, H t)) :=
          ((continuous_apply t).tendsto xs |>.comp hφ_lim).prodMk_nhds
            ((continuous_apply t).tendsto H |>.comp hlim_φ)
        exact (h.continuousOn_g_prod i (xs t, H t)
          ⟨hxs_B t (mem_univ t), mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
            (Eventually.of_forall fun n ↦ ⟨(hxsn_feas (φ n)).1 t, mem_univ _⟩))
    exact le_of_tendsto (tendsto_finsetSum Finset.univ fun t _ ↦ hgt t)
      (Eventually.of_forall fun n ↦ (hxsn_feas (φ n)).2 i)
  exact ⟨xs, ⟨fun t ↦ hxs_B t (mem_univ t), hxs_cap⟩, hxs_K⟩

private noncomputable def restrictedOptVal (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (K : Set (Fin T → Fin k → ℝ)) (H : Fin T → Θ) : ℝ := by
  classical
  exact if ({xs | offlineFeasible X g c H xs} ∩ K).Nonempty then
    sSup (policyReward f H '' ({xs | offlineFeasible X g c H xs} ∩ K))
  else -(T : ℝ) - 1

omit [MetricSpace Θ] in
private lemma restrictedOptVal_of_nonempty {K : Set (Fin T → Fin k → ℝ)} {H : Fin T → Θ}
    (hne : ({xs | offlineFeasible X g c H xs} ∩ K).Nonempty) :
    restrictedOptVal X f g c K H =
      sSup (policyReward f H '' ({xs | offlineFeasible X g c H xs} ∩ K)) := by
  classical
  dsimp only [restrictedOptVal]
  simp only [hne, ↓reduceIte]

omit [MetricSpace Θ] in
private lemma restrictedOptVal_of_not_nonempty {K : Set (Fin T → Fin k → ℝ)} {H : Fin T → Θ}
    (hne : ¬ ({xs | offlineFeasible X g c H xs} ∩ K).Nonempty) :
    restrictedOptVal X f g c K H = -(T : ℝ) - 1 := by
  classical
  dsimp only [restrictedOptVal]
  simp only [hne, ↓reduceIte]

private lemma upperSemicontinuous_offlineOptVal_inter (h : AssumptionOne X f g q)
    {K : Set (Fin T → Fin k → ℝ)} (hK : IsClosed K) :
    UpperSemicontinuous (restrictedOptVal X f g c K) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro a
  refine isSeqClosed_iff_isClosed.mp fun Hn H hHn hlim ↦ ?_
  by_cases ha : a ≤ -(T : ℝ) - 1
  · by_cases hne : ({xs | offlineFeasible X g c H xs} ∩ K).Nonempty
    · obtain ⟨xs, hxs_feas, hxs_K⟩ := hne
      have hbdd : BddAbove (policyReward f H '' ({xs | offlineFeasible X g c H xs} ∩ K)) :=
        (bddAbove_policyReward h H).mono (Set.image_mono Set.inter_subset_left)
      have hval_ge : -(T : ℝ) ≤ policyReward f H xs :=
        neg_le_of_abs_le (abs_policyReward_le h hxs_feas.1)
      have hsup : policyReward f H xs ≤
          sSup (policyReward f H '' ({xs | offlineFeasible X g c H xs} ∩ K)) :=
        le_csSup hbdd ⟨xs, ⟨hxs_feas, hxs_K⟩, rfl⟩
      simp only [mem_preimage, mem_Ici, restrictedOptVal_of_nonempty ⟨xs, hxs_feas, hxs_K⟩]
      linarith
    · simp only [mem_preimage, mem_Ici, restrictedOptVal_of_not_nonempty hne]
      exact ha
  · push Not at ha
    have hne_n : ∀ n, ({xs | offlineFeasible X g c (Hn n) xs} ∩ K).Nonempty := fun n ↦ by
      by_contra h0
      have hval : restrictedOptVal X f g c K (Hn n) = -(T : ℝ) - 1 :=
        restrictedOptVal_of_not_nonempty h0
      have hle : a ≤ restrictedOptVal X f g c K (Hn n) := hHn n
      linarith
    have hopt_n : ∀ n, ∃ xs ∈ {xs | offlineFeasible X g c (Hn n) xs} ∩ K,
        policyReward f (Hn n) xs = restrictedOptVal X f g c K (Hn n) := fun n ↦ by
      have hcont : ContinuousOn (policyReward f (Hn n))
          ({xs | offlineFeasible X g c (Hn n) xs} ∩ K) :=
        continuousOn_finsetSum _ fun t _ ↦
          (h.cont_f (Hn n t)).comp (continuous_apply t).continuousOn fun xs hxs ↦ hxs.1.1 t
      obtain ⟨xs, hxs_mem, hxs_max⟩ :=
        (isCompact_offlineFeasible_inter h hK (Hn n)).exists_isMaxOn (hne_n n) hcont
      refine ⟨xs, hxs_mem, ?_⟩
      rw [restrictedOptVal_of_nonempty (hne_n n)]
      exact (show IsGreatest (policyReward f (Hn n) ''
          ({xs' | offlineFeasible X g c (Hn n) xs'} ∩ K)) (policyReward f (Hn n) xs) from
        ⟨⟨xs, hxs_mem, rfl⟩, by rintro _ ⟨xs', hxs', rfl⟩; exact hxs_max hxs'⟩).csSup_eq.symm
    choose xsn hxsn_mem hxsn_eq using hopt_n
    let B : Set (Fin T → Fin k → ℝ) := Set.univ.pi fun _ : Fin T ↦ X
    have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ h.compact_X
    obtain ⟨xs, hxs_B, φ, hφ_mono, hφ_lim⟩ :=
      hB_comp.isSeqCompact (fun n t _ ↦ (hxsn_mem n).1.1 t)
    have hxs_K : xs ∈ K := hK.isSeqClosed (fun n ↦ (hxsn_mem (φ n)).2) hφ_lim
    have hlim_φ : Tendsto (fun n ↦ Hn (φ n)) atTop (𝓝 H) := hlim.comp hφ_mono.tendsto_atTop
    have hxs_cap : ∀ i : Fin m, ∑ t, g (xs t) (H t) i ≤ c i := fun i ↦ by
      have hgt : ∀ t : Fin T,
          Tendsto (fun n ↦ g (xsn (φ n) t) (Hn (φ n) t) i) atTop (𝓝 (g (xs t) (H t) i)) :=
        fun t ↦ by
          have hpair : Tendsto (fun n ↦ (xsn (φ n) t, Hn (φ n) t)) atTop (𝓝 (xs t, H t)) :=
            ((continuous_apply t).tendsto xs |>.comp hφ_lim).prodMk_nhds
              ((continuous_apply t).tendsto H |>.comp hlim_φ)
          exact (h.continuousOn_g_prod i (xs t, H t)
            ⟨hxs_B t (mem_univ t), mem_univ _⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
              (Eventually.of_forall fun n ↦ ⟨(hxsn_mem (φ n)).1.1 t, mem_univ _⟩))
      exact le_of_tendsto (tendsto_finsetSum Finset.univ fun t _ ↦ hgt t)
        (Eventually.of_forall fun n ↦ (hxsn_mem (φ n)).1.2 i)
    have hxs_feas : offlineFeasible X g c H xs := ⟨fun t ↦ hxs_B t (mem_univ t), hxs_cap⟩
    have hrew_lim : Tendsto (fun n ↦ policyReward f (Hn (φ n)) (xsn (φ n))) atTop
        (𝓝 (policyReward f H xs)) := by
      refine tendsto_finsetSum Finset.univ fun t _ ↦ ?_
      have hpair : Tendsto (fun n ↦ (xsn (φ n) t, Hn (φ n) t)) atTop (𝓝 (xs t, H t)) :=
        ((continuous_apply t).tendsto xs |>.comp hφ_lim).prodMk_nhds
          ((continuous_apply t).tendsto H |>.comp hlim_φ)
      exact (h.continuousOn_f_prod (xs t, H t) ⟨hxs_B t (mem_univ t), mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
          (Eventually.of_forall fun n ↦ ⟨(hxsn_mem (φ n)).1.1 t, mem_univ _⟩))
    have hge_a : a ≤ policyReward f H xs :=
      ge_of_tendsto hrew_lim (Eventually.of_forall fun n ↦ by
        rw [hxsn_eq (φ n)]; exact hHn (φ n))
    have hbdd : BddAbove (policyReward f H '' ({xs | offlineFeasible X g c H xs} ∩ K)) :=
      (bddAbove_policyReward h H).mono (Set.image_mono Set.inter_subset_left)
    simp only [mem_preimage, mem_Ici, restrictedOptVal_of_nonempty ⟨xs, hxs_feas, hxs_K⟩]
    exact hge_a.trans (le_csSup hbdd ⟨xs, ⟨hxs_feas, hxs_K⟩, rfl⟩)

/-- The offline optimal value `H ↦ offlineOptVal X f g c H` is upper semicontinuous. -/
theorem upperSemicontinuous_offlineOptVal (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) :
    UpperSemicontinuous (offlineOptVal X f g c (T := T)) := by
  have h1 := upperSemicontinuous_offlineOptVal_inter (c := c) (T := T) h isClosed_univ
  have heq : restrictedOptVal X f g c (Set.univ : Set (Fin T → Fin k → ℝ)) =
      offlineOptVal X f g c := by
    ext H
    have hne : ({xs | offlineFeasible X g c H xs} ∩ Set.univ).Nonempty :=
      ⟨fun _ ↦ 0, offlineFeasible_zero h hc H, mem_univ _⟩
    rw [restrictedOptVal_of_nonempty hne, Set.inter_univ, offlineOptVal_def]
  rwa [heq] at h1

/-- The offline optimal value `H ↦ offlineOptVal X f g c H` is Borel measurable. -/
theorem measurable_offlineOptVal [MeasurableSpace Θ] [BorelSpace Θ]
    (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) :
    Measurable (offlineOptVal X f g c (T := T)) := by
  have := h.secondCountableTopology
  exact (upperSemicontinuous_offlineOptVal h hc).measurable

/-- The offline optimal value is integrable under any product probability measure. -/
theorem integrable_offlineOptVal [MeasurableSpace Θ] [BorelSpace Θ]
    (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    Integrable (offlineOptVal X f g c) (Measure.pi P) :=
  Integrable.of_bound (measurable_offlineOptVal h hc).aestronglyMeasurable (T : ℝ)
    (Eventually.of_forall fun H ↦ by simpa [Real.norm_eq_abs] using abs_offlineOptVal_le h hc H)

/-- Existence of a Borel measurable selector choosing an offline optimal action sequence `xs^*(H)`
for every realized parameter profile `H : Fin T → Θ`. -/
theorem exists_measurable_offlineOptimal [MeasurableSpace Θ] [BorelSpace Θ]
    (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) :
    ∃ xs : (Fin T → Θ) → Fin T → Fin k → ℝ, Measurable xs ∧
      ∀ H, offlineFeasible X g c H (xs H) ∧
        policyReward f H (xs H) = offlineOptVal X f g c H := by
  have := h.secondCountableTopology
  let e : (Fin T × Fin k) ≃ Fin (T * k) := finProdFinEquiv
  let flat : (Fin T → Fin k → ℝ) ≃ₜ (Fin (T * k) → ℝ) :=
    { toFun := fun xs j ↦ xs (e.symm j).1 (e.symm j).2
      invFun := fun z t i ↦ z (e (t, i))
      left_inv := fun xs ↦ by ext t i; simp
      right_inv := fun z ↦ by ext j; simp
      continuous_toFun := continuous_pi fun j ↦ (continuous_apply _).comp (continuous_apply _)
      continuous_invFun := continuous_pi fun t ↦ continuous_pi fun i ↦ continuous_apply _ }
  obtain ⟨R, hR_nonneg, hR_X⟩ : ∃ R ≥ 0, ∀ x ∈ X, ∀ j : Fin k, x j ∈ Icc (-R) R := by
    obtain ⟨R, hR⟩ := h.compact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
    refine ⟨max R 0, le_max_right _ _, fun x hx j ↦ ?_⟩
    have hdx : dist x 0 ≤ max R 0 := (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left _ _)
    have hj : |x j| ≤ max R 0 := by
      simpa [Real.dist_eq] using (dist_le_pi_dist x 0 j).trans hdx
    exact abs_le.mp hj
  let F : (Fin T → Θ) → Set (Fin (T * k) → ℝ) :=
    fun H ↦ flat '' {xs | offlineFeasible X g c H xs}
  let u : (Fin (T * k) → ℝ) → (Fin T → Θ) → ℝ := fun z H ↦ policyReward f H (flat.symm z)
  have hF_ne : ∀ H, (F H).Nonempty := fun H ↦
    ⟨flat (fun _ ↦ 0), fun _ ↦ 0, offlineFeasible_zero h hc H, rfl⟩
  have hF_comp : ∀ H, IsCompact (F H) := fun H ↦
    (isCompact_offlineFeasible h H).image flat.continuous
  have hF_box : ∀ H, ∀ z ∈ F H, ∀ j : Fin (T * k), z j ∈ Icc (-R) R := by
    rintro H _ ⟨xs, hxs, rfl⟩ j
    exact hR_X (xs (e.symm j).1) (hxs.1 _) (e.symm j).2
  have hu_cont : ∀ H, ContinuousOn (fun z ↦ u z H) (F H) := fun H ↦ by
    have hcont_orig : ContinuousOn (policyReward f H) {xs | offlineFeasible X g c H xs} :=
      continuousOn_finsetSum _ fun t _ ↦
        (h.cont_f (H t)).comp (continuous_apply t).continuousOn fun xs hxs ↦ hxs.1 t
    exact hcont_orig.comp flat.symm.continuous.continuousOn fun z hz ↦ by
      rcases hz with ⟨xs, hxs, rfl⟩
      simpa using hxs
  have hbox_pre : ∀ (a b : Fin (T * k) → ℝ),
      IsClosed (flat ⁻¹' Set.univ.pi fun j ↦ Icc (a j) (b j)) := fun a b ↦
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage flat.continuous
  have hF_inter : ∀ (a b : Fin (T * k) → ℝ) (H : Fin T → Θ),
      F H ∩ (Set.univ.pi fun j ↦ Icc (a j) (b j)) =
        flat '' ({xs | offlineFeasible X g c H xs} ∩
          flat ⁻¹' Set.univ.pi fun j ↦ Icc (a j) (b j)) := fun a b H ↦ by
    ext z
    constructor
    · rintro ⟨⟨xs, hxs, rfl⟩, hz⟩; exact ⟨xs, ⟨hxs, hz⟩, rfl⟩
    · rintro ⟨xs, ⟨hxs, hz⟩, rfl⟩; exact ⟨⟨xs, hxs, rfl⟩, hz⟩
  have hmeas_ne : ∀ (a b : Fin (T * k) → ℝ),
      MeasurableSet {H | (F H ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty} := fun a b ↦ by
    have hset : {H | (F H ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty} =
        {H | ({xs | offlineFeasible X g c H xs} ∩
          flat ⁻¹' Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty} := by
      ext H; simp only [mem_ofPred_eq]; rw [hF_inter, Set.image_nonempty]
    rw [hset]
    exact (isClosed_nonempty_offlineFeasible_inter h (hbox_pre a b)).measurableSet
  have hmeas_val : ∀ (a b : Fin (T * k) → ℝ),
      Measurable fun H ↦ sSup ((fun z ↦ u z H) '' (F H ∩ Set.univ.pi fun j ↦ Icc (a j) (b j))) :=
    fun a b ↦ by
      classical
      have hraw : Measurable (restrictedOptVal X f g c
          (flat ⁻¹' Set.univ.pi fun j ↦ Icc (a j) (b j))) :=
        (upperSemicontinuous_offlineOptVal_inter h (hbox_pre a b)).measurable
      have heq : (fun H ↦ sSup ((fun z ↦ u z H) '' (F H ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)))) =
          fun H ↦ if H ∈ {H' | (F H' ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty} then
            restrictedOptVal X f g c (flat ⁻¹' Set.univ.pi fun j ↦ Icc (a j) (b j)) H
          else (0 : ℝ) := by
        ext H
        have hcomp : (fun z ↦ u z H) ∘ flat = policyReward f H := by ext xs; simp [u]
        by_cases hne : (F H ∩ Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty
        · have hne' : ({xs | offlineFeasible X g c H xs} ∩
              flat ⁻¹' Set.univ.pi fun j ↦ Icc (a j) (b j)).Nonempty := by
            rwa [hF_inter, Set.image_nonempty] at hne
          simp only [mem_ofPred_eq, hne, ↓reduceIte, restrictedOptVal_of_nonempty hne']
          rw [hF_inter, ← Set.image_comp, hcomp]
        · have hempty : F H ∩ Set.univ.pi (fun j ↦ Icc (a j) (b j)) = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hne
          simp only [mem_ofPred_eq, hne, ↓reduceIte]
          rw [hempty, Set.image_empty, Real.sSup_empty]
      rw [heq]
      exact Measurable.ite (hmeas_ne a b) hraw measurable_const
  obtain ⟨s, hs_meas, hs_opt⟩ := exists_measurable_argmax_compact_box hR_nonneg
    hF_ne hF_comp hF_box hu_cont hmeas_ne hmeas_val
  refine ⟨fun H ↦ flat.symm (s H), flat.symm.continuous.measurable.comp hs_meas, fun H ↦ ?_⟩
  obtain ⟨⟨xs₀, hxs₀, hxs₀_eq⟩, hmax⟩ := hs_opt H
  have hfeas : offlineFeasible X g c H (flat.symm (s H)) := by
    rw [← hxs₀_eq]; simpa using hxs₀
  refine ⟨hfeas, le_antisymm (offlineOptVal_ge_of_feasible h hfeas) ?_⟩
  obtain ⟨xsStar, hxsStar_feas, hxsStar_val⟩ := exists_offlineOptimal h hc H
  rw [← hxsStar_val]
  simpa [u] using hmax (flat xsStar) ⟨xsStar, hxsStar_feas, rfl⟩

end OfflineProps

/-! ### 3. Causal Policies, Expected Regret, Worst-Case Regret, and Product Update Identity -/

/-- A deterministic causal online policy `π` choosing feasible actions `x_t` measurable in and
depending only on `(θ_1, ..., θ_t)`. -/
structure CausalPolicy {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) where
  /-- Action sequence produced on parameter realization `H`. -/
  act : (Fin T → Θ) → Fin T → Fin k → ℝ
  /-- Measurability of the period-`t` decision in the parameter sequence. -/
  measurable_act : ∀ t, Measurable (fun H ↦ act H t)
  /-- Causality (non-anticipativity): `act H t` depends only on `H s` for `s ≤ t`. -/
  causal : ∀ t (H₁ H₂ : Fin T → Θ), (∀ s : Fin T, s ≤ t → H₁ s = H₂ s) → act H₁ t = act H₂ t
  /-- Every realized action sequence satisfies the offline constraints. -/
  feasible : ∀ H, offlineFeasible X g c H (act H)

/-- Expected regret `E_{H ~ P}[R_T^*(H) - R_T(H, π)]` under distribution profile `P`. -/
noncomputable def expectedRegret {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (P : Fin T → Measure Θ)
    (π : CausalPolicy X g c (T := T)) : ℝ :=
  ∫ H, (offlineOptVal X f g c H - policyReward f H (π.act H)) ∂(Measure.pi P)

lemma expectedRegret_def {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) (P : Fin T → Measure Θ)
    (π : CausalPolicy X g c (T := T)) :
    expectedRegret X f g c P π =
      ∫ H, (offlineOptVal X f g c H - policyReward f H (π.act H)) ∂(Measure.pi P) := by rfl

/-- Worst-case regret `sup_{P ∈ Ξ} E_{H ~ P}[R_T^*(H) - R_T(H, π)]` over a class of distribution
profiles `Ξ`. -/
noncomputable def worstCaseRegret {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (Ξ : Set (Fin T → Measure Θ)) (π : CausalPolicy X g c (T := T)) : ℝ :=
  sSup ((fun P ↦ expectedRegret X f g c P π) '' Ξ)

lemma worstCaseRegret_def {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (Ξ : Set (Fin T → Measure Θ)) (π : CausalPolicy X g c (T := T)) :
    worstCaseRegret X f g c Ξ π = sSup ((fun P ↦ expectedRegret X f g c P π) '' Ξ) := by rfl

/-- Upper bound on `worstCaseRegret` from a uniform bound over `P ∈ Ξ`. -/
theorem worstCaseRegret_le {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
    {Ξ : Set (Fin T → Measure Θ)} (hΞ : Ξ.Nonempty)
    {π : CausalPolicy X g c (T := T)} {B : ℝ}
    (hB : ∀ P ∈ Ξ, expectedRegret X f g c P π ≤ B) :
    worstCaseRegret X f g c Ξ π ≤ B :=
  csSup_le (hΞ.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hB P hP)

/-- Product-measure update identity: replacing coordinate `t` of `H' ~ Measure.pi P` by
`θ ~ P t` preserves the distribution `Measure.pi P`. -/
theorem measure_pi_map_update {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T) :
    ((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ ↦ Function.update z.1 t z.2) =
      Measure.pi P := by
  classical
  have hmeas : Measurable (fun z : (Fin T → Θ) × Θ ↦ Function.update z.1 t z.2) :=
    Measurable.of_eval fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa using measurable_snd
      · simp only [Function.update_of_ne hst]
        exact (measurable_pi_apply s).comp measurable_fst
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : (Fin T → Θ) × Θ ↦ Function.update z.1 t z.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s t Set.univ)) ×ˢ s t := by
    ext ⟨H', θ⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro hH
      refine ⟨fun j ↦ ?_, by simpa using hH t⟩
      by_cases hjt : j = t
      · subst hjt; simp
      · simpa [Function.update_of_ne hjt] using hH j
    · rintro ⟨h1, h2⟩ j
      by_cases hjt : j = t
      · subst hjt; simpa using h2
      · simpa [Function.update_of_ne hjt] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ j : Fin T, P j (Function.update s t Set.univ j) =
      ∏ j ∈ Finset.univ.erase t, P j (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ P j (s j)) (Finset.mem_univ t)]

section RegretProps

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

/-- The realized reward `H ↦ policyReward f H (π.act H)` of any causal policy is measurable. -/
theorem CausalPolicy.measurable_policyReward (h : AssumptionOne X f g q)
    (π : CausalPolicy X g c (T := T)) :
    Measurable (fun H : Fin T → Θ ↦ policyReward f H (π.act H)) := by
  have := h.secondCountableTopology
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  exact measurable_comp_continuousOn_closed h.continuousOn_f_prod
    ((π.measurable_act t).prodMk (measurable_pi_apply t))
    fun H ↦ ⟨(π.feasible H).1 t, mem_univ _⟩

/-- The realized reward of any causal policy is integrable under any product probability measure. -/
theorem CausalPolicy.integrable_policyReward (h : AssumptionOne X f g q)
    (π : CausalPolicy X g c (T := T)) (P : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (P t)] :
    Integrable (fun H : Fin T → Θ ↦ policyReward f H (π.act H)) (Measure.pi P) :=
  Integrable.of_bound (π.measurable_policyReward h).aestronglyMeasurable (T : ℝ)
    (Eventually.of_forall fun H ↦ by
      simpa [Real.norm_eq_abs] using abs_policyReward_le h (π.feasible H).1)

/-- Expected regret equals `E[R_T^*] - E[R_T(π)]`. -/
theorem expectedRegret_eq_sub (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (π : CausalPolicy X g c (T := T)) :
    expectedRegret X f g c P π =
      (∫ H, offlineOptVal X f g c H ∂(Measure.pi P)) -
        ∫ H, policyReward f H (π.act H) ∂(Measure.pi P) :=
  integral_sub (integrable_offlineOptVal h hc P) (π.integrable_policyReward h P)

omit [BorelSpace Θ] in
/-- Expected regret is always nonnegative. -/
theorem expectedRegret_nonneg (h : AssumptionOne X f g q)
    (P : Fin T → Measure Θ) (π : CausalPolicy X g c (T := T)) :
    0 ≤ expectedRegret X f g c P π :=
  integral_nonneg fun H ↦ sub_nonneg.mpr (offlineOptVal_ge_of_feasible h (π.feasible H))

/-- Expected regret is bounded above by `2 * T`. -/
theorem expectedRegret_le_two_mul (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (π : CausalPolicy X g c (T := T)) :
    expectedRegret X f g c P π ≤ 2 * (T : ℝ) := by
  rw [expectedRegret_eq_sub h hc P π]
  have h1 : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤ (T : ℝ) := by
    have := integral_mono (integrable_offlineOptVal h hc P)
      (integrable_const (μ := Measure.pi P) (T : ℝ))
      (fun H ↦ (le_abs_self _).trans (abs_offlineOptVal_le h hc H))
    simpa using this
  have h2 : -(T : ℝ) ≤ ∫ H, policyReward f H (π.act H) ∂(Measure.pi P) := by
    have := integral_mono (integrable_const (μ := Measure.pi P) (-(T : ℝ)))
      (π.integrable_policyReward h P)
      (fun H ↦ neg_le_of_abs_le (abs_policyReward_le h (π.feasible H).1))
    simpa using this
  linarith

/-- Lower bound on `worstCaseRegret` from any single distribution `P ∈ Ξ`. -/
theorem le_worstCaseRegret (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    {Ξ : Set (Fin T → Measure Θ)} (hprob : ∀ P ∈ Ξ, ∀ t, IsProbabilityMeasure (P t))
    {P : Fin T → Measure Θ} (hP : P ∈ Ξ) {π : CausalPolicy X g c (T := T)} :
    expectedRegret X f g c P π ≤ worstCaseRegret X f g c Ξ π := by
  have hbdd : BddAbove ((fun P' ↦ expectedRegret X f g c P' π) '' Ξ) :=
    ⟨2 * (T : ℝ), by
      rintro _ ⟨P', hP', rfl⟩
      have := hprob P' hP'
      exact expectedRegret_le_two_mul h hc P' π⟩
  exact le_csSup hbdd ⟨P, hP, rfl⟩

end RegretProps

end Papers.arxiv_2012_06961
