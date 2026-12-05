module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Sun, Tiantian Fang, Alex Schwing,
   "Towards a Better Global Loss Landscape of GANs", arXiv:2011.04926 (v1),
   https://arxiv.org/abs/2011.04926. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2011_04926.RelativisticLandscape

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Population vs. Empirical GAN Landscapes, 2-Point & 2-Cluster Analysis, and W-GAN LP

This module formalizes the foundational comparison between population and empirical GAN objectives,
the complete 2-point global landscape of JS-GAN and RS-GAN, the imbalanced 2-cluster landscape and
basin-depth analysis for JS-GAN, and the finite-dimensional linear programming equivalence for the
2-point empirical Wasserstein GAN from Ruoyu Sun, Tiantian Fang, and Alex Schwing,
*Towards a Better Global Loss Landscape of GANs*, arXiv:2011.04926v1.

All results are proved under standard Lean axioms.

## Main declarations

- `popExpectation`, `popExpectation_add`, `popExpectation_smul`, `popExpectationLM`,
  `convexOn_popExpectation`: linearity and convexity of population expectation in the generator
  density.
- `validJSDiscSet`, `popJSDiscObj`, `popJSLoss`, `popJSLossEReal`, `popJSDiscObj_combo`,
  `popJSLoss_combo_le`, `convexOn_popJSLoss`,
  `mem_validPopJSDensitySet_of_continuous_hasCompactSupport`, `popJSLossEReal_combo_le`: population
  JS-GAN objective, its convexity in the generator density, and non-vacuity of the density domain
  on continuous compactly supported densities.
- `empJSDiscObj`, `empJSLoss`, `empJSLoss_eq_empSepLoss_jsScalarLoss`: empirical JS-GAN
  discriminator objective, outer loss over $D \in C_{(0,1)}(\mathbb{R}^d)$, and exact equivalence
  with the logit-parameterized `empSepLoss jsScalarLoss jsScalarLoss`.
- `IsTwoPointS2`, `IsTwoPointS1a`, `IsTwoPointS1b`, `IsTwoPointS0`, `twoPointState_trichotomy`,
  `twoPointState_partition`: the four 2-point configuration states and their mutual exclusivity.
- `empJSLoss_twoPoint_of_s2`, `empJSLoss_twoPoint_of_s1b`, `empJSLoss_twoPoint_of_s1a`,
  `empJSLoss_twoPoint_of_s0`, `empJSLoss_twoPoint_bounds`, `empJSLoss_twoPoint_eq_min_iff`,
  `isStrictLocalMin_empJSLoss_twoPoint_modeCollapse`: exact 2-point JS-GAN landscape values,
  strict hierarchy, and sub-optimal strict local minimum at mode collapse.
- `empRSDiscObj`, `empRSLoss`, `empRSLoss_eq_empRpLoss_jsScalarLoss`, `empRSLoss_twoPoint_of_s2`,
  `empRSLoss_twoPoint_of_single_aligned`, `empRSLoss_twoPoint_of_s1a`,
  `empRSLoss_twoPoint_of_unaligned`, `empRSLoss_twoPoint_bounds`, `empRSLoss_twoPoint_eq_min_iff`,
  `empRSLoss_twoPoint_crossed_modeDrop_counterexample`: exact 2-point RS-GAN landscape values,
  equivalence with `empRpLoss jsScalarLoss`, absence of mode-collapse bad basin, and counterexample
  to the unindexed middle-branch condition in the printed display.
- `imbalanceQ`, `clusterCount`, `empJSLoss_twoCluster_eq`, `empJSLoss_twoCluster_ge_neg_log_two`,
  `empJSLoss_twoCluster_eq_neg_log_two_iff`, `strictAnti_imbalanceQ`,
  `isStrictLocalMin_empJSLoss_twoCluster`, `suboptimal_strictLocalMin_empJSLoss_twoCluster`,
  `imbalanceQ_self_eq`, `strictAntiOn_imbalanceModeCollapseVal`,
  `optimalModeCollapseDisc_unique`: imbalanced 2-cluster JS-GAN landscape, strict local minima,
  basin depth monotonicity, and optimal mode-collapse discriminator value
  $d_1^* = \alpha/(\alpha+1)$.
- `empWGANLoss`, `wganPoints`, `wganLPFeasible`, `empWGANLoss_twoPoint_eq_lp`,
  `two_mul_empWGANLoss_twoPoint_eq_lp`, `empWGANLoss_twoPoint_ne_unnormalized_lp_counterexample`:
  2-point empirical Wasserstein GAN linear programming reduction via McShane 1-Lipschitz extension
  and counterexample to the omitted $1/2$ factor in Claim L.1.

## Source correspondence

- Section 2, Claim 2.1 (`sec2.1_empirical.tex:29-32`):
  `popJSDiscObj_combo`, `popJSLoss_combo_le`, `convexOn_popJSLoss`, `popJSLossEReal_combo_le`.
- Section 2, Claim 2.2 (`sec2.1_empirical.tex:38-42`):
  `popExpectation_add`, `popExpectation_smul`, `popExpectationLM`, `convexOn_popExpectation`.
- Section 3, Claim 3.1 (`sec2.2_toy_results.tex:186-200`, `append4_a_toy_proof.tex:14-71`):
  `empJSLoss_twoPoint_of_s2`, `empJSLoss_twoPoint_of_s1b`, `empJSLoss_twoPoint_of_s1a`,
  `empJSLoss_twoPoint_of_s0`, `empJSLoss_twoPoint_bounds`, `empJSLoss_twoPoint_eq_min_iff`.
- Section 3, Corollary 3.1 (`sec2.2_toy_results.tex:203-205`, `append4_a_toy_proof.tex:82-106`):
  `isStrictLocalMin_empJSLoss_twoPoint_modeCollapse`, `empJSLoss_twoPoint_modeCollapse_gt_min`.
- Section 3, Claim 3.2 (`sec2.2_toy_results.tex:210-219`, `append4_a_toy_proof.tex:112-169`):
  `empRSLoss_twoPoint_of_s2`, `empRSLoss_twoPoint_of_single_aligned`, `empRSLoss_twoPoint_of_s1a`,
  `empRSLoss_twoPoint_of_unaligned`, `empRSLoss_twoPoint_bounds`, `empRSLoss_twoPoint_eq_min_iff`.
- Section 5 (`sec4_2cluster_study.tex:33`): `optimalModeCollapseDisc_unique`,
  `optimalModeCollapseDisc_half`.
- Appendix C.1 & H.3, Claim C.1 & Corollary C.1 (`append2a_imbalancedata.tex:22-110`,
  `append4_a_toy_proof.tex:176-260`): `empJSLoss_twoCluster_eq`,
  `empJSLoss_twoCluster_ge_neg_log_two`, `empJSLoss_twoCluster_eq_neg_log_two_iff`,
  `strictAnti_imbalanceQ`, `isStrictLocalMin_empJSLoss_twoCluster`,
  `suboptimal_strictLocalMin_empJSLoss_twoCluster`, `imbalanceQ_self_eq`,
  `strictAntiOn_imbalanceModeCollapseVal`.
- Appendix L, Claim L.1 (`append5_discuss_WGAN.tex:28-36`): `empWGANLoss_twoPoint_eq_lp`,
  `two_mul_empWGANLoss_twoPoint_eq_lp`, `empWGANLoss_twoPoint_ne_unnormalized_lp_counterexample`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the full package-wide notes. Specifically for this
module:

- In Section 3, Claim 3.2 (`sec2.2_toy_results.tex:215`), the printed middle branch condition is
  written unindexed as $|\{i : \exists j,\; x_i = y_j\}| = 1$, whereas the proof in Appendix H.2
  (`append4_a_toy_proof.tex:118-151`) defines the aligned index match counts
  $m_i = |\{y_i\} \cap \{x_i\}|$ for $i \in \{1, 2\}$ and proves that $\phi_{\mathrm{RS}}(Y, X) =
  -\frac{1}{2}\log 2$ holds when $\{m_1, m_2\} = \{0, 1\}$ (aligned single match). For a crossed
  mode-dropping configuration $y_1 = x_2$ and $y_2 \notin \{x_1, x_2\}$ with $x_1 \neq x_2$,
  one has $|\{i : \exists j,\; x_i = y_j\}| = 1$, yet $\phi_{\mathrm{RS}}(Y, X) = 0 \neq
  -\frac{1}{2}\log 2$ (`empRSLoss_twoPoint_crossed_modeDrop_counterexample`).
- In Appendix L, Claim L.1 (`append5_discuss_WGAN.tex:15-16, 28-36`), $\phi_{\mathrm{W}}(Y, X)$ is
  defined with the $\frac{1}{n}$ normalization factor ($\frac{1}{2}$ for $n = 2$), whereas the
  displayed linear program objective omits the $\frac{1}{2}$ prefactor and writes
  $u_1 + u_2 - u_3 - u_4$. Both the $\frac{1}{2}$-normalized identity
  (`empWGANLoss_twoPoint_eq_lp`), the $2 \cdot \phi_{\mathrm{W}}$ identity
  (`two_mul_empWGANLoss_twoPoint_eq_lp`), and a counterexample to equality without the $\frac{1}{2}$
  factor (`empWGANLoss_twoPoint_ne_unnormalized_lp_counterexample`) are formalized.
-/

public section
namespace Papers.arxiv_2011_04926
open MeasureTheory Filter Topology

/-! ### Section 1: Population Loss vs. Empirical Loss -/
/-- Population expectation $\mathbb{E}_{y \sim p_g}[f(y)] = \int p_g(y) f(y)\,d\mu(y)$ of a test
  function $f$ with respect to a density $p_g$ and reference measure $\mu$. -/
noncomputable def popExpectation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (pg : α → ℝ) : ℝ :=
  ∫ y, pg y * f y ∂μ
theorem popExpectation_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (pg : α → ℝ) : popExpectation μ f pg = ∫ y, pg y * f y ∂μ := by rfl
@[simp, grind =]
theorem popExpectation_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    popExpectation μ f 0 = 0 := by
  simp [popExpectation]
/-- Scalar homogeneity of population expectation in the generator density $p_g$. -/
@[simp, grind =]
theorem popExpectation_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (c : ℝ) (pg : α → ℝ) :
    popExpectation μ f (c • pg) = c * popExpectation μ f pg := by
  unfold popExpectation; have h : (fun y ↦ (c • pg) y * f y) = fun y ↦ c * (pg y * f y) := by
    ext y
    simp [Pi.smul_apply, mul_assoc]
  rw [h, integral_const_mul]
/-- Additivity of population expectation in the generator density $p_g$ on integrable densities. -/
theorem popExpectation_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (pg₁ pg₂ : α → ℝ) (h₁ : Integrable (fun y ↦ pg₁ y * f y) μ)
    (h₂ : Integrable (fun y ↦ pg₂ y * f y) μ) :
    popExpectation μ f (pg₁ + pg₂) = popExpectation μ f pg₁ + popExpectation μ f pg₂ := by
  unfold popExpectation
  have h : (fun y ↦ (pg₁ + pg₂) y * f y) = fun y ↦ pg₁ y * f y + pg₂ y * f y := by
    ext y
    simp [Pi.add_apply, add_mul]
  rw [h, integral_add h₁ h₂]
/-- Submodule of densities $p_g : \alpha \to \mathbb{R}$ against which a given test function $f$ is
  $\mu$-integrable. -/
def integrableDensitySubmodule {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : Submodule ℝ (α → ℝ) where
  carrier := {pg : α → ℝ | Integrable (fun y ↦ pg y * f y) μ}
  zero_mem' := by change Integrable (fun y ↦ (0 : ℝ) * f y) μ; simp
  add_mem' {pg₁ pg₂} h₁ h₂ := by
    change Integrable (fun y ↦ (pg₁ y + pg₂ y) * f y) μ
    have h : (fun y ↦ (pg₁ y + pg₂ y) * f y) = fun y ↦ pg₁ y * f y + pg₂ y * f y := (by ext y; ring)
    rw [h]; exact h₁.add h₂
  smul_mem' c {pg} h := by
    change Integrable (fun y ↦ (c * pg y) * f y) μ
    have h' : (fun y ↦ (c * pg y) * f y) = fun y ↦ c * (pg y * f y) := (by ext y; ring)
    rw [h']; exact h.const_mul c
/-- Bundled linear map $p_g \mapsto \mathbb{E}_{y \sim p_g}[f(y)]$ on the submodule of
  $f$-integrable densities. -/
noncomputable def popExpectationLM {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : integrableDensitySubmodule μ f →ₗ[ℝ] ℝ where
  toFun pg := popExpectation μ f pg.1
  map_add' pg₁ pg₂ := popExpectation_add μ f pg₁.1 pg₂.1 pg₁.2 pg₂.2
  map_smul' c pg := by simp [popExpectation_smul]
@[simp, grind =]
theorem popExpectationLM_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (pg : integrableDensitySubmodule μ f) :
    popExpectationLM μ f pg = popExpectation μ f pg.1 := by rfl
/-- Convexity of the population expectation $p_g \mapsto \mathbb{E}_{y \sim p_g}[f(y)]$ on the
  domain of $f$-integrable densities. -/
theorem convexOn_popExpectation {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    ConvexOn ℝ {pg : α → ℝ | Integrable (fun y ↦ pg y * f y) μ} (popExpectation μ f) := by
  refine ⟨(integrableDensitySubmodule μ f).convex, ?_⟩
  intro pg₁ h₁ pg₂ h₂ a b _ _ _; have ha := (integrableDensitySubmodule μ f).smul_mem a h₁
  have hb := (integrableDensitySubmodule μ f).smul_mem b h₂
  rw [popExpectation_add μ f (a • pg₁) (b • pg₂) ha hb,
    popExpectation_smul, popExpectation_smul, smul_eq_mul, smul_eq_mul]
/-- The set $C_{(0,1)}(\mathbb{R}^d)$ of continuous discriminator functions $D : \mathbb{R}^d \to
  \mathbb{R}$ taking values strictly in $(0, 1)$. -/
def validJSDiscSet (d : ℕ) : Set C(EuclideanSpace ℝ (Fin d), ℝ) :=
  {D | ∀ x, D x ∈ Set.Ioo (0 : ℝ) 1}
@[simp, grind =]
theorem mem_validJSDiscSet_iff {d : ℕ} (D : C(EuclideanSpace ℝ (Fin d), ℝ)) :
    D ∈ validJSDiscSet d ↔ ∀ x, 0 < D x ∧ D x < 1 := Iff.rfl
/-- The constant discriminator $D(x) = 1/2$ belongs to $C_{(0,1)}(\mathbb{R}^d)$. -/
theorem const_half_mem_validJSDiscSet (d : ℕ) :
    ContinuousMap.const (EuclideanSpace ℝ (Fin d)) (1 / 2 : ℝ) ∈ validJSDiscSet d := by
  intro x; simp only [ContinuousMap.const_apply, Set.mem_Ioo]; constructor <;> norm_num
theorem validJSDiscSet_nonempty (d : ℕ) : (validJSDiscSet d).Nonempty :=
  ⟨ContinuousMap.const _ (1 / 2 : ℝ), const_half_mem_validJSDiscSet d⟩
/-- Pointwise population JS-GAN objective for a fixed discriminator $D$: $\int
  p_{\mathrm{data}}(x)\log D(x)\,d\mu(x) + \int p_g(y)\log(1 - D(y))\,d\mu(y)$. -/
noncomputable def popJSDiscObj {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg : EuclideanSpace ℝ (Fin d) → ℝ) (D : C(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  (∫ x, pdata x * Real.log (D x) ∂μ) + (∫ y, pg y * Real.log (1 - D y) ∂μ)
theorem popJSDiscObj_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg : EuclideanSpace ℝ (Fin d) → ℝ) (D : C(EuclideanSpace ℝ (Fin d), ℝ)) :
    popJSDiscObj μ pdata pg D = (∫ x, pdata x * Real.log (D x) ∂μ) +
    popExpectation μ (fun y ↦ Real.log (1 - D y)) pg := by rfl
/-- Affinity of the fixed-discriminator population JS-GAN objective in the generator density
  $p_g$. -/
theorem popJSDiscObj_combo {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg₁ pg₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : C(EuclideanSpace ℝ (Fin d), ℝ)) {a b : ℝ} (hab : a + b = 1)
    (h₁ : Integrable (fun y ↦ pg₁ y * Real.log (1 - D y)) μ)
    (h₂ : Integrable (fun y ↦ pg₂ y * Real.log (1 - D y)) μ) :
    popJSDiscObj μ pdata (a • pg₁ + b • pg₂) D =
    a * popJSDiscObj μ pdata pg₁ D + b * popJSDiscObj μ pdata pg₂ D := by
  simp only [popJSDiscObj_def]
  have ha := (integrableDensitySubmodule μ (fun y ↦ Real.log (1 - D y))).smul_mem a h₁
  have hb := (integrableDensitySubmodule μ (fun y ↦ Real.log (1 - D y))).smul_mem b h₂
  rw [popExpectation_add μ _ (a • pg₁) (b • pg₂) ha hb, popExpectation_smul, popExpectation_smul]
  have h1 : ∫ x, pdata x * Real.log (D x) ∂μ =
      (a + b) * ∫ x, pdata x * Real.log (D x) ∂μ := by rw [hab, one_mul]
  linarith
/-- Population JS-GAN loss $\phi_{\mathrm{JS}}(p_g; p_{\mathrm{data}})$ as a real supremum over
  continuous discriminators $D \in C_{(0,1)}(\mathbb{R}^d)$. -/
noncomputable def popJSLoss {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (popJSDiscObj μ pdata pg '' validJSDiscSet d)
/-- Extended-real population JS-GAN loss $\phi_{\mathrm{JS}}(p_g; p_{\mathrm{data}}) \in
  \overline{\mathbb{R}}$ over $D \in C_{(0,1)}(\mathbb{R}^d)$. -/
noncomputable def popJSLossEReal {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  sSup ((fun D ↦ (popJSDiscObj μ pdata pg D : EReal)) '' validJSDiscSet d)
/-- Convexity inequality for the extended-real population JS-GAN objective in $p_g$, requiring no
  upper-boundedness assumption on the supremum. -/
theorem popJSLossEReal_combo_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg₁ pg₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : ∀ D ∈ validJSDiscSet d, Integrable (fun y ↦ pg₁ y * Real.log (1 - D y)) μ)
    (h₂ : ∀ D ∈ validJSDiscSet d, Integrable (fun y ↦ pg₂ y * Real.log (1 - D y)) μ) :
    popJSLossEReal μ pdata (a • pg₁ + b • pg₂) ≤
    (a : EReal) * popJSLossEReal μ pdata pg₁ + (b : EReal) * popJSLossEReal μ pdata pg₂ := by
  unfold popJSLossEReal
  refine sSup_le ?_
  rintro _ ⟨D, hD, rfl⟩; dsimp only
  rw [popJSDiscObj_combo μ pdata pg₁ pg₂ D hab (h₁ D hD) (h₂ D hD)]; push_cast; gcongr
  · exact le_sSup ⟨D, hD, rfl⟩
  · exact le_sSup ⟨D, hD, rfl⟩
/-- Convexity inequality for the real-valued population JS-GAN loss $\phi_{\mathrm{JS}}(p_g;
  p_{\mathrm{data}})$ in the generator density $p_g$. -/
theorem popJSLoss_combo_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata pg₁ pg₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : ∀ D ∈ validJSDiscSet d, Integrable (fun y ↦ pg₁ y * Real.log (1 - D y)) μ)
    (h₂ : ∀ D ∈ validJSDiscSet d, Integrable (fun y ↦ pg₂ y * Real.log (1 - D y)) μ)
    (hbdd₁ : BddAbove (popJSDiscObj μ pdata pg₁ '' validJSDiscSet d))
    (hbdd₂ : BddAbove (popJSDiscObj μ pdata pg₂ '' validJSDiscSet d)) :
    popJSLoss μ pdata (a • pg₁ + b • pg₂) ≤
    a * popJSLoss μ pdata pg₁ + b * popJSLoss μ pdata pg₂ := by
  unfold popJSLoss
  refine csSup_le ((validJSDiscSet_nonempty d).image _) ?_
  rintro _ ⟨D, hD, rfl⟩; rw [popJSDiscObj_combo μ pdata pg₁ pg₂ D hab (h₁ D hD) (h₂ D hD)]
  have hle₁ := le_csSup hbdd₁ ⟨D, hD, rfl⟩; have hle₂ := le_csSup hbdd₂ ⟨D, hD, rfl⟩; nlinarith
/-- Domain of generator densities $p_g$ on which every discriminator $D \in C_{(0,1)}(\mathbb{R}^d)$
  has integrable log-loss $p_g \log(1 - D)$ and finite supremum loss. -/
def validPopJSDensitySet {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {pg | (∀ D ∈ validJSDiscSet d, Integrable (fun y ↦ pg y * Real.log (1 - D y)) μ) ∧
    BddAbove (popJSDiscObj μ pdata pg '' validJSDiscSet d)}
/-- The population JS-GAN loss $\phi_{\mathrm{JS}}(p_g; p_{\mathrm{data}})$ is convex in $p_g$ on
  `validPopJSDensitySet`. -/
theorem convexOn_popJSLoss {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (pdata : EuclideanSpace ℝ (Fin d) → ℝ) :
    ConvexOn ℝ (validPopJSDensitySet μ pdata) (popJSLoss μ pdata) := by
  refine ⟨?_, ?_⟩
  · intro pg₁ hpg₁ pg₂ hpg₂ a b ha hb hab
    rcases hpg₁ with ⟨h₁, hbdd₁⟩; rcases hpg₂ with ⟨h₂, hbdd₂⟩
    refine ⟨fun D hD ↦ ?_, ⟨a * popJSLoss μ pdata pg₁ + b * popJSLoss μ pdata pg₂, ?_⟩⟩
    · have ha' := (integrableDensitySubmodule μ (fun y ↦ Real.log (1 - D y))).smul_mem a (h₁ D hD)
      have hb' := (integrableDensitySubmodule μ (fun y ↦ Real.log (1 - D y))).smul_mem b (h₂ D hD)
      exact (integrableDensitySubmodule μ (fun y ↦ Real.log (1 - D y))).add_mem ha' hb'
    · rintro _ ⟨D, hD, rfl⟩
      rw [popJSDiscObj_combo μ pdata pg₁ pg₂ D hab (h₁ D hD) (h₂ D hD)]
      have hle₁ : popJSDiscObj μ pdata pg₁ D ≤ popJSLoss μ pdata pg₁ := le_csSup hbdd₁ ⟨D, hD, rfl⟩
      have hle₂ : popJSDiscObj μ pdata pg₂ D ≤ popJSLoss μ pdata pg₂ := le_csSup hbdd₂ ⟨D, hD, rfl⟩
      nlinarith
  · intro pg₁ hpg₁ pg₂ hpg₂ a b ha hb hab
    rcases hpg₁ with ⟨h₁, hbdd₁⟩; rcases hpg₂ with ⟨h₂, hbdd₂⟩
    simpa [smul_eq_mul] using popJSLoss_combo_le μ pdata pg₁ pg₂ ha hb hab h₁ h₂ hbdd₁ hbdd₂
/-- Non-vacuity of `validPopJSDensitySet`: any nonnegative continuous density $p_g$ with compact
  support lies in `validPopJSDensitySet μ pdata` whenever $p_{\mathrm{data}} \ge 0$ and $\mu$ is
  finite on compacts (in particular, Lebesgue measure `volume` on $\mathbb{R}^d$). -/
theorem mem_validPopJSDensitySet_of_continuous_hasCompactSupport {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ]
    {pdata pg : EuclideanSpace ℝ (Fin d) → ℝ} (hpdata : ∀ x, 0 ≤ pdata x)
    (hpg_nonneg : ∀ y, 0 ≤ pg y) (hpg_cont : Continuous pg) (hpg_supp : HasCompactSupport pg) :
    pg ∈ validPopJSDensitySet μ pdata := by
  refine ⟨fun D hD ↦ ?_, ⟨0, ?_⟩⟩
  · have hcont : Continuous (fun y ↦ pg y * Real.log (1 - D y)) :=
      hpg_cont.mul ((continuous_const.sub D.continuous).log
        fun y ↦ sub_ne_zero.mpr (hD y).2.ne')
    exact hcont.integrable_of_hasCompactSupport hpg_supp.mul_right
  · rintro _ ⟨D, hD, rfl⟩
    unfold popJSDiscObj
    have h1 : ∫ x, pdata x * Real.log (D x) ∂μ ≤ 0 :=
      integral_nonpos fun x ↦ mul_nonpos_of_nonneg_of_nonpos (hpdata x)
        (Real.log_nonpos (hD x).1.le (hD x).2.le)
    have h2 : ∫ y, pg y * Real.log (1 - D y) ∂μ ≤ 0 :=
      integral_nonpos fun y ↦ mul_nonpos_of_nonneg_of_nonpos (hpg_nonneg y)
        (Real.log_nonpos (sub_nonneg.mpr (hD y).2.le) (by linarith [(hD y).1]))
    linarith
/-- Empirical JS-GAN discriminator objective for fixed true data $X$, generated data $Y$, and
  discriminator $D$: $\frac{1}{2n}\sum_{i=1}^n (\log D(x_i) + \log(1 - D(y_i)))$. -/
noncomputable def empJSDiscObj {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    (D : C(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (Real.log (D (X i)) + Real.log (1 - D (Y i)))
/-- Empirical JS-GAN outer objective $\phi_{\mathrm{JS}}(Y, X) = \sup_{D \in
  C_{(0,1)}(\mathbb{R}^d)} \frac{1}{2n}\sum_{i=1}^n (\log D(x_i) + \log(1 - D(y_i)))$. -/
noncomputable def empJSLoss {n d : ℕ} (Y X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (empJSDiscObj X Y '' validJSDiscSet d)
/-- Exact equivalence between the probability-valued empirical JS-GAN loss `empJSLoss Y X` over
  $D \in C_{(0,1)}(\mathbb{R}^d)$ and the logit-parameterized separable-GAN loss
  `empSepLoss jsScalarLoss jsScalarLoss X Y` over $f \in C(\mathbb{R}^d, \mathbb{R})$ via the
  logistic homeomorphism $D(x) = (1 + e^{-f(x)})^{-1}$. -/
theorem empJSLoss_eq_empSepLoss_jsScalarLoss {n d : ℕ}
    (Y X : Fin n → EuclideanSpace ℝ (Fin d)) :
    empJSLoss Y X = empSepLoss jsScalarLoss jsScalarLoss X Y := by
  rw [empJSLoss, empSepLoss_def]; congr 1; ext v; simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨D, hD, rfl⟩
    let f : C(EuclideanSpace ℝ (Fin d), ℝ) :=
      ⟨fun x ↦ Real.log (D x / (1 - D x)),
        (D.continuous.div (continuous_const.sub D.continuous)
          fun x ↦ sub_ne_zero.mpr (hD x).2.ne').log fun x ↦
          div_ne_zero (hD x).1.ne' (sub_ne_zero.mpr (hD x).2.ne')⟩
    refine ⟨f, ?_⟩; rw [empSepDiscObj_def, empJSDiscObj]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hX0 := (hD (X i)).1; have hX1 : 0 < 1 - D (X i) := sub_pos.mpr (hD (X i)).2
    have hY0 := (hD (Y i)).1; have hY1 : 0 < 1 - D (Y i) := sub_pos.mpr (hD (Y i)).2
    have h1 : jsScalarLoss (f (X i)) = Real.log (D (X i)) := by
      rw [jsScalarLoss_def]
      change -Real.log (1 + Real.exp (-Real.log (D (X i) / (1 - D (X i))))) = _
      rw [Real.exp_neg, Real.exp_log (div_pos hX0 hX1), inv_div,
        show 1 + (1 - D (X i)) / D (X i) = (D (X i))⁻¹ by field_simp [hX0.ne']; ring,
        Real.log_inv, neg_neg]
    have h2 : jsScalarLoss (-(f (Y i))) = Real.log (1 - D (Y i)) := by
      rw [jsScalarLoss_def, neg_neg]
      change -Real.log (1 + Real.exp (Real.log (D (Y i) / (1 - D (Y i))))) = _
      rw [Real.exp_log (div_pos hY0 hY1),
        show 1 + D (Y i) / (1 - D (Y i)) = (1 - D (Y i))⁻¹ by field_simp [hY1.ne']; ring,
        Real.log_inv, neg_neg]
    rw [h1, h2]
  · rintro ⟨f, rfl⟩
    let D : C(EuclideanSpace ℝ (Fin d), ℝ) :=
      ⟨fun x ↦ (1 + Real.exp (-f x))⁻¹,
        (continuous_const.add (Real.continuous_exp.comp f.continuous.neg)).inv₀
          fun x ↦ ne_of_gt (by dsimp; linarith [Real.exp_pos (-f x)])⟩
    refine ⟨D, fun x ↦ ⟨inv_pos.mpr (by linarith [Real.exp_pos (-f x)]),
      inv_lt_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos (-f x)]))⟩, ?_⟩
    rw [empSepDiscObj_def, empJSDiscObj]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : Real.log (D (X i)) = jsScalarLoss (f (X i)) := by
      change Real.log (1 + Real.exp (-f (X i)))⁻¹ = _; rw [Real.log_inv, jsScalarLoss_def]
    have h2 : Real.log (1 - D (Y i)) = jsScalarLoss (-f (Y i)) := by
      change Real.log (1 - (1 + Real.exp (-f (Y i)))⁻¹) = _
      have hexp : Real.exp (-f (Y i)) * Real.exp (f (Y i)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hp1 : 1 + Real.exp (-f (Y i)) ≠ 0 := by linarith [Real.exp_pos (-f (Y i))]
      have hp2 : 1 + Real.exp (f (Y i)) ≠ 0 := by linarith [Real.exp_pos (f (Y i))]
      rw [show 1 - (1 + Real.exp (-f (Y i)))⁻¹ = (1 + Real.exp (f (Y i)))⁻¹ by
        field_simp [hp1, hp2]; linear_combination hexp, Real.log_inv, jsScalarLoss_def, neg_neg]
    rw [h1, h2]

/-! ### Continuous 2-Bump Interpolation and Variational Log-Sum Helpers -/
private noncomputable def tentBump {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    C(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun x := max 0 (1 - dist x c / r)
  continuous_toFun :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
private theorem tentBump_self {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    tentBump c r c = 1 := by simp [tentBump]
private theorem tentBump_nonneg {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ tentBump c r x := le_max_left 0 _
private theorem tentBump_le_one {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) : tentBump c r x ≤ 1 := by
  simp only [tentBump, ContinuousMap.coe_mk, max_le_iff, zero_le_one, true_and]
  have h0 : 0 ≤ dist x c / r := div_nonneg dist_nonneg hr.le; linarith
private theorem tentBump_eq_zero_of_le_dist {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (h : r ≤ dist x c) : tentBump c r x = 0 := by
  simp only [tentBump, ContinuousMap.coe_mk, max_eq_left_iff]
  have h1 : 1 ≤ dist x c / r := (one_le_div hr).mpr h; linarith
private noncomputable def twoBump {d : ℕ} (c₁ c₂ : EuclideanSpace ℝ (Fin d)) (r v₀ v₁ v₂ : ℝ) :
    C(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun x := v₀ + (v₁ - v₀) * tentBump c₁ r x + (v₂ - v₀) * tentBump c₂ r x
  continuous_toFun := by fun_prop
private theorem twoBump_apply_first {d : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hdist : 2 * r ≤ dist c₁ c₂) (v₀ v₁ v₂ : ℝ) :
    twoBump c₁ c₂ r v₀ v₁ v₂ c₁ = v₁ := by
  have h2 : tentBump c₂ r c₁ = 0 := tentBump_eq_zero_of_le_dist c₂ hr (by linarith)
  simp [twoBump, tentBump_self, h2]
private theorem twoBump_apply_second {d : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hdist : 2 * r ≤ dist c₁ c₂) (v₀ v₁ v₂ : ℝ) :
    twoBump c₁ c₂ r v₀ v₁ v₂ c₂ = v₂ := by
  have h1 : tentBump c₁ r c₂ = 0 := by
    rw [dist_comm] at hdist; exact tentBump_eq_zero_of_le_dist c₁ hr (by linarith)
  simp [twoBump, tentBump_self, h1]
private theorem twoBump_apply_outside {d : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (v₀ v₁ v₂ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : r ≤ dist x c₁) (hx₂ : r ≤ dist x c₂) : twoBump c₁ c₂ r v₀ v₁ v₂ x = v₀ := by
  simp [twoBump, tentBump_eq_zero_of_le_dist c₁ hr hx₁, tentBump_eq_zero_of_le_dist c₂ hr hx₂]
private theorem convex_combo_mem_Ioo {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) * a + t * b ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩; rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [ha0, ha1]
  · have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 - t) * a := mul_nonneg h1t ha0.le
      have : 0 < t * b := mul_pos ht0' hb0; linarith
    · have : 0 ≤ (1 - t) * (1 - a) := mul_nonneg h1t (by linarith)
      have : 0 < t * (1 - b) := mul_pos ht0' (by linarith); linarith
private theorem twoBump_mem_validJSDiscSet {d : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hdist : 2 * r ≤ dist c₁ c₂) {v₀ v₁ v₂ : ℝ} (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1) :
    twoBump c₁ c₂ r v₀ v₁ v₂ ∈ validJSDiscSet d := by
  intro x; rcases le_or_gt r (dist x c₁) with hx₁ | hx₁
  · have h1 : tentBump c₁ r x = 0 := tentBump_eq_zero_of_le_dist c₁ hr hx₁
    have hval : twoBump c₁ c₂ r v₀ v₁ v₂ x = (1 - tentBump c₂ r x) * v₀ + tentBump c₂ r x * v₂ := by
      simp only [twoBump, ContinuousMap.coe_mk, h1]; ring
    rw [hval]; exact convex_combo_mem_Ioo (tentBump_nonneg c₂ r x) (tentBump_le_one c₂ hr x) hv₀ hv₂
  · have hx₂ : r ≤ dist x c₂ := by
      have htri : dist c₁ c₂ ≤ dist x c₁ + dist x c₂ := dist_triangle_left c₁ c₂ x; linarith
    have h2 : tentBump c₂ r x = 0 := tentBump_eq_zero_of_le_dist c₂ hr hx₂
    have hval : twoBump c₁ c₂ r v₀ v₁ v₂ x = (1 - tentBump c₁ r x) * v₀ + tentBump c₁ r x * v₁ := by
      simp only [twoBump, ContinuousMap.coe_mk, h2]; ring
    rw [hval]; exact convex_combo_mem_Ioo (tentBump_nonneg c₁ r x) (tentBump_le_one c₁ hr x) hv₀ hv₁
private theorem exists_sep_radius {n d : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) : ∃ r : ℝ, 0 < r ∧ 2 * r ≤ dist c₁ c₂ ∧
    (∀ j : Fin n, Y j ≠ c₁ → r ≤ dist (Y j) c₁) ∧ (∀ j : Fin n, Y j ≠ c₂ → r ≤ dist (Y j) c₂) := by
  classical
  let S : Finset ℝ := {dist c₁ c₂ / 2} ∪
      (Finset.univ.filter (fun j : Fin n ↦ Y j ≠ c₁)).image (fun j ↦ dist (Y j) c₁) ∪
      (Finset.univ.filter (fun j : Fin n ↦ Y j ≠ c₂)).image (fun j ↦ dist (Y j) c₂)
  have hne : S.Nonempty := ⟨dist c₁ c₂ / 2, by simp [S]⟩
  refine ⟨S.min' hne, ?_, ?_, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro z hz; simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with (rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact half_pos (dist_pos.mpr hc)
    · exact dist_pos.mpr hj
    · exact dist_pos.mpr hj
  · have hle := Finset.min'_le S (dist c₁ c₂ / 2) (by simp [S]); linarith
  · intro j hj
    refine Finset.min'_le S (dist (Y j) c₁) ?_
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  · intro j hj
    refine Finset.min'_le S (dist (Y j) c₂) ?_
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨j, hj, rfl⟩
private noncomputable def binaryKLMax (a b : ℝ) : ℝ :=
  a * Real.log a + b * Real.log b - (a + b) * Real.log (a + b)
private theorem binaryKLMax_zero_right (a : ℝ) : binaryKLMax a 0 = 0 := by simp [binaryKLMax]
private theorem binaryKLMax_eq_at_opt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / (a + b)) + b * Real.log (1 - a / (a + b)) = binaryKLMax a b := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 : 1 - a / (a + b) = b / (a + b) := (by field_simp [hab.ne']; ring)
  rw [h1, Real.log_div ha.ne' hab.ne', Real.log_div hb.ne' hab.ne']; unfold binaryKLMax; ring
private theorem le_binaryKLMax {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd0 : 0 < d) (hd1 : d < 1) :
    a * Real.log d + b * Real.log (1 - d) ≤ binaryKLMax a b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [binaryKLMax_zero_right, zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (Real.log_nonpos hd0.le hd1.le)
  · have hab : 0 < a + b := add_pos ha hb_pos
    have h1d : 0 < 1 - d := sub_pos.mpr hd1
    rw [← binaryKLMax_eq_at_opt ha hb_pos]; have hdopt0 : 0 < a / (a + b) := div_pos ha hab
    have h1dopt : 1 - a / (a + b) = b / (a + b) := (by field_simp [hab.ne']; ring)
    have hdopt1 : 0 < 1 - a / (a + b) := (by rw [h1dopt]; exact div_pos hb_pos hab)
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hd0 hdopt0)
    have hlog2 := Real.log_le_sub_one_of_pos (div_pos h1d hdopt1)
    rw [Real.log_div hd0.ne' hdopt0.ne'] at hlog1; rw [Real.log_div h1d.ne' hdopt1.ne'] at hlog2
    have hm1 := mul_le_mul_of_nonneg_left hlog1 ha.le
    have hm2 := mul_le_mul_of_nonneg_left hlog2 hb_pos.le
    have hsum : a * (d / (a / (a + b)) - 1) + b * ((1 - d) / (1 - a / (a + b)) - 1) = 0 := by
      rw [h1dopt]; field_simp [ha.ne', hb_pos.ne', hab.ne']; ring
    linarith
private theorem eq_binaryKLMax_iff {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd0 : 0 < d) (hd1 : d < 1) :
    a * Real.log d + b * Real.log (1 - d) = binaryKLMax a b ↔ d * (a + b) = a := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [binaryKLMax_zero_right, zero_mul, add_zero, add_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : a * Real.log d < 0 := mul_neg_of_pos_of_neg ha (Real.log_neg hd0 hd1); linarith
    · nlinarith
  · have hab : 0 < a + b := add_pos ha hb_pos
    have h1d : 0 < 1 - d := sub_pos.mpr hd1; have hdopt0 : 0 < a / (a + b) := div_pos ha hab
    have h1dopt : 1 - a / (a + b) = b / (a + b) := (by field_simp [hab.ne']; ring)
    have hdopt1 : 0 < 1 - a / (a + b) := (by rw [h1dopt]; exact div_pos hb_pos hab)
    refine ⟨fun heq ↦ ?_, fun hd_eq ↦ ?_⟩
    · by_contra hne
      have hd_ne : d ≠ a / (a + b) := fun h ↦ hne (by rw [h, div_mul_cancel₀ a hab.ne'])
      have hlog1 := Real.log_lt_sub_one_of_pos (div_pos hd0 hdopt0) (div_ne_one_of_ne hd_ne)
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos h1d hdopt1)
      rw [Real.log_div hd0.ne' hdopt0.ne'] at hlog1; rw [Real.log_div h1d.ne' hdopt1.ne'] at hlog2
      have hm1 := mul_lt_mul_of_pos_left hlog1 ha
      have hm2 := mul_le_mul_of_nonneg_left hlog2 hb_pos.le
      have hsum : a * (d / (a / (a + b)) - 1) + b * ((1 - d) / (1 - a / (a + b)) - 1) = 0 := by
        rw [h1dopt]; field_simp [ha.ne', hb_pos.ne', hab.ne']; ring
      have hopt := binaryKLMax_eq_at_opt ha hb_pos; linarith
    · rw [(eq_div_iff hab.ne').mpr hd_eq]; exact binaryKLMax_eq_at_opt ha hb_pos
private theorem binaryKLMax_strictAnti_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 ≤ b₁)
    (h : b₁ < b₂) : binaryKLMax a b₂ < binaryKLMax a b₁ := by
  have hb₂ : 0 < b₂ := lt_of_le_of_lt hb₁ h; have hab₂ : 0 < a + b₂ := add_pos ha hb₂
  let d₂ : ℝ := a / (a + b₂); have hd₂0 : 0 < d₂ := div_pos ha hab₂
  have hd₂1 : d₂ < 1 := (div_lt_one hab₂).mpr (by linarith)
  have hlog : Real.log (1 - d₂) < 0 := Real.log_neg (sub_pos.mpr hd₂1) (sub_lt_self 1 hd₂0)
  have hlt : b₂ * Real.log (1 - d₂) < b₁ * Real.log (1 - d₂) := mul_lt_mul_of_neg_right h hlog
  calc binaryKLMax a b₂ = a * Real.log d₂ + b₂ * Real.log (1 - d₂) :=
      (binaryKLMax_eq_at_opt ha hb₂).symm
    _ < a * Real.log d₂ + b₁ * Real.log (1 - d₂) := by linarith
    _ ≤ binaryKLMax a b₁ := le_binaryKLMax ha hb₁ hd₂0 hd₂1

/-! ### Section 2: Imbalanced 2-Cluster JS-GAN Landscape and Basin Depth -/
/-- The single-cluster contribution function $q_\alpha(m) = \frac{\alpha}{2}\log(\alpha n) +
  \frac{m}{2n}\log m - \frac{\alpha n + m}{2n} \log(\alpha n + m)$ for a cluster of true proportion
  $\alpha$ and generated count $m$. -/
noncomputable def imbalanceQ (n : ℕ) (α : ℝ) (m : ℕ) : ℝ :=
  (α / 2) * Real.log (α * n) + ((m : ℝ) / (2 * n)) * Real.log m -
    ((α * n + m) / (2 * n)) * Real.log (α * n + m)
theorem imbalanceQ_def (n : ℕ) (α : ℝ) (m : ℕ) : imbalanceQ n α m =
    (α / 2) * Real.log (α * n) + ((m : ℝ) / (2 * n)) * Real.log m -
    ((α * n + m) / (2 * n)) * Real.log (α * n + m) := by rfl
private theorem imbalanceQ_eq_binaryKLMax {n : ℕ} (hn : n ≠ 0) (α : ℝ) (m : ℕ) :
    imbalanceQ n α m = (1 / (2 * (n : ℝ))) * binaryKLMax (α * n) m := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; unfold imbalanceQ binaryKLMax; field_simp [hn']
@[simp, grind =]
theorem imbalanceQ_zero {n : ℕ} (hn : n ≠ 0) (α : ℝ) : imbalanceQ n α 0 = 0 := by
  rw [imbalanceQ_eq_binaryKLMax hn, Nat.cast_zero, binaryKLMax_zero_right, mul_zero]
/-- For $n > 0$ and $\alpha > 0$, the single-cluster loss function $m \mapsto q_\alpha(m)$ is
  strictly decreasing in $m \in \mathbb{N}$. -/
theorem strictAnti_imbalanceQ {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    StrictAnti (imbalanceQ n α) := by
  intro m₁ m₂ hlt; have hn' : (n : ℝ) > 0 := Nat.cast_pos.mpr hn
  have ha : 0 < α * (n : ℝ) := mul_pos hα hn'
  rw [imbalanceQ_eq_binaryKLMax hn.ne', imbalanceQ_eq_binaryKLMax hn.ne']
  exact mul_lt_mul_of_pos_left
    (binaryKLMax_strictAnti_right ha (Nat.cast_nonneg m₁) (Nat.cast_lt.mpr hlt)) (by positivity)
/-- Number of indices $i \in \mathrm{Fin}\,n$ at which sample tuple $Z$ coincides with cluster
  center $c$. -/
noncomputable def clusterCount {n d : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (@Finset.filter (Fin n) (fun i ↦ Z i = c) (fun _ ↦ Classical.propDecidable _) Finset.univ).card
private theorem clusterCount_eq_filter_card {n d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    clusterCount Z c = (Finset.univ.filter (fun i : Fin n ↦ Z i = c)).card := by
  unfold clusterCount; congr
/-- For distinct cluster centers $c_1 \neq c_2$, the sum of counts of samples at $c_1$ and $c_2$ is
  at most $n$. -/
theorem clusterCount_add_le {n d : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂) :
    clusterCount Z c₁ + clusterCount Z c₂ ≤ n := by
  classical
  rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ Z i = c₁))
      (Finset.univ.filter (fun i : Fin n ↦ Z i = c₂)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hc (h1.symm.trans h2)
  rw [← Finset.card_union_of_disjoint hdisj]; exact (Finset.card_le_univ _).trans (by simp)
/-- For distinct cluster centers $c_1 \neq c_2$, the counts at $c_1$ and $c_2$ sum to $n$ if and
  only if every sample lies in $\{c_1, c_2\}$. -/
theorem clusterCount_add_eq_iff {n d : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂) :
    clusterCount Z c₁ + clusterCount Z c₂ = n ↔ ∀ i : Fin n, Z i = c₁ ∨ Z i = c₂ := by
  classical
  rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]
  let S₁ := Finset.univ.filter (fun i : Fin n ↦ Z i = c₁)
  let S₂ := Finset.univ.filter (fun i : Fin n ↦ Z i = c₂)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hc (h1.symm.trans h2)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hiff : (S₁ ∪ S₂).card = (Finset.univ : Finset (Fin n)).card ↔ S₁ ∪ S₂ = Finset.univ :=
    Finset.card_eq_iff_eq_univ (S₁ ∪ S₂)
  rw [Finset.card_univ, Fintype.card_fin n] at hiff; rw [hiff, Finset.eq_univ_iff_forall]
  simp [S₁, S₂]
private theorem sum_twoCluster_split {n d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (Z : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i : Fin n, g (Z i) = (clusterCount Z c₁ : ℝ) * g c₁ + (clusterCount Z c₂ : ℝ) * g c₂ +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Z i ≠ c₁ ∧ Z i ≠ c₂), g (Z i) := by
  rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]
  let S₁ := Finset.univ.filter (fun i : Fin n ↦ Z i = c₁)
  let S₂ := Finset.univ.filter (fun i : Fin n ↦ Z i = c₂)
  let S₀ := Finset.univ.filter (fun i : Fin n ↦ Z i ≠ c₁ ∧ Z i ≠ c₂)
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ ha hb ↦ hc (ha.symm.trans hb)
  have hd120 : Disjoint (S₁ ∪ S₂) S₀ := by
    rw [Finset.disjoint_left]; intro i hi h0
    simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0
    rcases hi with h | h <;> tauto
  have huniv : (Finset.univ : Finset (Fin n)) = S₁ ∪ S₂ ∪ S₀ := by
    ext i
    simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    tauto
  conv_lhs => rw [huniv]; rw [Finset.sum_union hd120, Finset.sum_union hd12]
  have hs1 : ∑ i ∈ S₁, g (Z i) = (S₁.card : ℝ) * g c₁ := by
    trans ∑ _i ∈ S₁, g c₁
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    · simp
  have hs2 : ∑ i ∈ S₂, g (Z i) = (S₂.card : ℝ) * g c₂ := by
    trans ∑ _i ∈ S₂, g c₂
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    · simp
  rw [hs1, hs2]
/-- Exact empirical JS-GAN loss formula for 2-cluster data $X$ supported on $\{c_1, c_2\}$ ($c_1
  \neq c_2$) with positive cluster counts $n_1, n_2 > 0$, $n_1 + n_2 = n$, and proportion $\alpha =
  n_1 / n$: $\phi_{\mathrm{JS}}(Y, X) = q_\alpha(m_1) + q_{1 - \alpha}(m_2)$. -/
theorem empJSLoss_twoCluster_eq {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂)
    (hX₁ : 0 < clusterCount X c₁) (hX₂ : 0 < clusterCount X c₂)
    (hX : clusterCount X c₁ + clusterCount X c₂ = n) :
    let α : ℝ := (clusterCount X c₁ : ℝ) / (n : ℝ)
    empJSLoss Y X =
    imbalanceQ n α (clusterCount Y c₁) + imbalanceQ n (1 - α) (clusterCount Y c₂) := by
  classical
  intro α; let n₁ := clusterCount X c₁; let n₂ := clusterCount X c₂
  let m₁ := clusterCount Y c₁; let m₂ := clusterCount Y c₂; have hn : 0 < n := (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn₁_pos : 0 < (n₁ : ℝ) := Nat.cast_pos.mpr hX₁
  have hn₂_pos : 0 < (n₂ : ℝ) := Nat.cast_pos.mpr hX₂
  have hαn : α * (n : ℝ) = (n₁ : ℝ) := div_mul_cancel₀ (n₁ : ℝ) hn_ne
  have h1αn : (1 - α) * (n : ℝ) = (n₂ : ℝ) := by
    have hsum : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := (by exact_mod_cast hX); linarith
  have hq₁ : imbalanceQ n α m₁ = (1 / (2 * (n : ℝ))) * binaryKLMax (n₁ : ℝ) (m₁ : ℝ) := by
    rw [imbalanceQ_eq_binaryKLMax hn.ne', hαn]
  have hq₂ : imbalanceQ n (1 - α) m₂ = (1 / (2 * (n : ℝ))) * binaryKLMax (n₂ : ℝ) (m₂ : ℝ) := by
    rw [imbalanceQ_eq_binaryKLMax hn.ne', h1αn]
  let S₀X := Finset.univ.filter (fun i : Fin n ↦ X i ≠ c₁ ∧ X i ≠ c₂)
  have hS₀X_empty : S₀X = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _; have hall := (clusterCount_add_eq_iff X hc).mp hX i
    tauto
  let S₀Y := Finset.univ.filter (fun i : Fin n ↦ Y i ≠ c₁ ∧ Y i ≠ c₂)
  have hObj_eq : ∀ D : C(EuclideanSpace ℝ (Fin d), ℝ), empJSDiscObj X Y D = (1 / (2 * (n : ℝ))) *
          (((n₁ : ℝ) * Real.log (D c₁) + (m₁ : ℝ) * Real.log (1 - D c₁)) +
           ((n₂ : ℝ) * Real.log (D c₂) + (m₂ : ℝ) * Real.log (1 - D c₂)) +
           ∑ j ∈ S₀Y, Real.log (1 - D (Y j))) := by
    intro D; unfold empJSDiscObj
    rw [Finset.sum_add_distrib, sum_twoCluster_split X hc (fun x ↦ Real.log (D x)),
      sum_twoCluster_split Y hc (fun y ↦ Real.log (1 - D y))]
    change (1 / (2 * (n : ℝ))) * (((n₁ : ℝ) * Real.log (D c₁) + (n₂ : ℝ) * Real.log (D c₂) +
          ∑ i ∈ S₀X, Real.log (D (X i))) +
        ((m₁ : ℝ) * Real.log (1 - D c₁) + (m₂ : ℝ) * Real.log (1 - D c₂) +
          ∑ j ∈ S₀Y, Real.log (1 - D (Y j)))) = _
    rw [hS₀X_empty, Finset.sum_empty]; ring
  have hUpper : ∀ D ∈ validJSDiscSet d,
      empJSDiscObj X Y D ≤ imbalanceQ n α m₁ + imbalanceQ n (1 - α) m₂ := by
    intro D hD; rw [hObj_eq D, hq₁, hq₂]
    have h1 := le_binaryKLMax hn₁_pos (Nat.cast_nonneg m₁) (hD c₁).1 (hD c₁).2
    have h2 := le_binaryKLMax hn₂_pos (Nat.cast_nonneg m₂) (hD c₂).1 (hD c₂).2
    have h3 : ∑ j ∈ S₀Y, Real.log (1 - D (Y j)) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ Real.log_nonpos (by linarith [(hD (Y j)).2])
        (by linarith [(hD (Y j)).1])
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        ((n₁ : ℝ) * Real.log (D c₁) + (m₁ : ℝ) * Real.log (1 - D c₁)) +
        ((n₂ : ℝ) * Real.log (D c₂) + (m₂ : ℝ) * Real.log (1 - D c₂)) +
        ∑ j ∈ S₀Y, Real.log (1 - D (Y j)) ≤
        binaryKLMax (n₁ : ℝ) (m₁ : ℝ) + binaryKLMax (n₂ : ℝ) (m₂ : ℝ))
      (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
    linarith
  have hBdd : BddAbove (empJSDiscObj X Y '' validJSDiscSet d) :=
    ⟨imbalanceQ n α m₁ + imbalanceQ n (1 - α) m₂, by rintro _ ⟨D, hD, rfl⟩; exact hUpper D hD⟩
  refine le_antisymm (csSup_le ((validJSDiscSet_nonempty d).image _)
    (by rintro _ ⟨D, hD, rfl⟩; exact hUpper D hD)) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_sep_radius hc Y with ⟨r, hr, hdist, hsep₁, hsep₂⟩
  have hexists_opt : ∀ (a : ℝ) (m : ℕ), 0 < a → ∃ d₀ ∈ Set.Ioo (0 : ℝ) 1,
        binaryKLMax a (m : ℝ) - 2 * (n : ℝ) * ε / 3 ≤
          a * Real.log d₀ + (m : ℝ) * Real.log (1 - d₀) := by
    intro a m ha; rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨Real.exp (-(2 * (n : ℝ) * ε / (3 * a))),
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩, ?_⟩
      · have : 0 < 2 * (n : ℝ) * ε / (3 * a) := (by positivity); linarith
      · rw [Nat.cast_zero, binaryKLMax_zero_right, zero_mul, add_zero, Real.log_exp]
        have : a * -(2 * (n : ℝ) * ε / (3 * a)) = -(2 * (n : ℝ) * ε / 3) := by field_simp [ha.ne']
        linarith
    · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      have hab : 0 < a + (m : ℝ) := add_pos ha hm_pos
      have hδ : 0 < 2 * (n : ℝ) * ε / 3 := (by positivity)
      refine ⟨a / (a + (m : ℝ)), ⟨div_pos ha hab, (div_lt_one hab).mpr (by linarith)⟩, ?_⟩
      rw [binaryKLMax_eq_at_opt ha hm_pos]; linarith
  rcases hexists_opt (n₁ : ℝ) m₁ hn₁_pos with ⟨d₁, hd₁, hval₁⟩
  rcases hexists_opt (n₂ : ℝ) m₂ hn₂_pos with ⟨d₂, hd₂, hval₂⟩
  let δ₀ : ℝ := 2 * (n : ℝ) * ε / (3 * ((n : ℝ) + 1)); have hδ₀ : 0 < δ₀ := (by positivity)
  let v₀ : ℝ := 1 - Real.exp (-δ₀); have hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [Real.exp_lt_one_iff.mpr (by linarith : -δ₀ < 0)],
     by linarith [Real.exp_pos (-δ₀)]⟩
  let D := twoBump c₁ c₂ r v₀ d₁ d₂
  have hD_mem : D ∈ validJSDiscSet d := twoBump_mem_validJSDiscSet hr hdist hv₀ hd₁ hd₂
  have hDc₁ : D c₁ = d₁ := twoBump_apply_first hr hdist v₀ d₁ d₂
  have hDc₂ : D c₂ = d₂ := twoBump_apply_second hr hdist v₀ d₁ d₂
  have hsumS₀ : ∑ j ∈ S₀Y, Real.log (1 - D (Y j)) ≥ -(2 * (n : ℝ) * ε / 3) := by
    have hrewrite : ∑ j ∈ S₀Y, Real.log (1 - D (Y j)) = (S₀Y.card : ℝ) * (-δ₀) := by
      trans ∑ _j ∈ S₀Y, (-δ₀)
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := (Finset.mem_filter.mp hj).2
        rw [twoBump_apply_outside hr v₀ d₁ d₂ (hsep₁ j hj'.1) (hsep₂ j hj'.2)]
        simp [v₀, Real.log_exp]
      · simp
    rw [hrewrite]; have hcard_le : (S₀Y.card : ℝ) ≤ (n : ℝ) + 1 := by
      have : (S₀Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ S₀Y).trans (by simp)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcard_le hδ₀.le
    have h2 : ((n : ℝ) + 1) * δ₀ = 2 * (n : ℝ) * ε / 3 := by
      dsimp [δ₀]; have : (n : ℝ) + 1 ≠ 0 := (by positivity); field_simp [this]
    linarith
  have hObjD : imbalanceQ n α m₁ + imbalanceQ n (1 - α) m₂ - ε ≤ empJSDiscObj X Y D := by
    rw [hObj_eq D, hDc₁, hDc₂, hq₁, hq₂]
    have hcomb : binaryKLMax (n₁ : ℝ) (m₁ : ℝ) + binaryKLMax (n₂ : ℝ) (m₂ : ℝ) - 2 * (n : ℝ) * ε ≤
          ((n₁ : ℝ) * Real.log d₁ + (m₁ : ℝ) * Real.log (1 - d₁)) +
          ((n₂ : ℝ) * Real.log d₂ + (m₂ : ℝ) * Real.log (1 - d₂)) +
          ∑ j ∈ S₀Y, Real.log (1 - D (Y j)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
    have h_lhs : (1 / (2 * (n : ℝ))) *
            (binaryKLMax (n₁ : ℝ) (m₁ : ℝ) + binaryKLMax (n₂ : ℝ) (m₂ : ℝ) - 2 * (n : ℝ) * ε) =
          (1 / (2 * (n : ℝ))) * binaryKLMax (n₁ : ℝ) (m₁ : ℝ) +
            (1 / (2 * (n : ℝ))) * binaryKLMax (n₂ : ℝ) (m₂ : ℝ) - ε := by
      field_simp [hn_ne]
    linarith
  have hle_sup : empJSDiscObj X Y D ≤ empJSLoss Y X := le_csSup hBdd ⟨D, hD_mem, rfl⟩; linarith
/-- For 2-cluster data $X$ supported on $\{c_1, c_2\}$ ($c_1 \neq c_2$) with $n_1, n_2 > 0$ and $n_1
  + n_2 = n$, the empirical JS-GAN loss satisfies $\phi_{\mathrm{JS}}(Y, X) \ge -\log 2$ for every
  $Y$. -/
theorem empJSLoss_twoCluster_ge_neg_log_two {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂)
    (hX₁ : 0 < clusterCount X c₁) (hX₂ : 0 < clusterCount X c₂)
    (hX : clusterCount X c₁ + clusterCount X c₂ = n) : -Real.log 2 ≤ empJSLoss Y X := by
  let n₁ := clusterCount X c₁; let n₂ := clusterCount X c₂; let m₁ := clusterCount Y c₁
  let m₂ := clusterCount Y c₂; let α : ℝ := (n₁ : ℝ) / (n : ℝ); have hn : 0 < n := (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hαn : α * (n : ℝ) = (n₁ : ℝ) := div_mul_cancel₀ (n₁ : ℝ) hn_ne
  have h1αn : (1 - α) * (n : ℝ) = (n₂ : ℝ) := by
    have hsum : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := (by exact_mod_cast hX); linarith
  rw [empJSLoss_twoCluster_eq X Y hc hX₁ hX₂ hX]
  change -Real.log 2 ≤ imbalanceQ n α m₁ + imbalanceQ n (1 - α) m₂
  rw [imbalanceQ_eq_binaryKLMax hn.ne', imbalanceQ_eq_binaryKLMax hn.ne', hαn, h1αn]
  have h1 := le_binaryKLMax (Nat.cast_pos.mpr hX₁) (Nat.cast_nonneg m₁)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := le_binaryKLMax (Nat.cast_pos.mpr hX₂) (Nat.cast_nonneg m₂)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := (by rw [one_div, Real.log_inv])
  have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := (by norm_num); rw [h1half, hhalf] at h1 h2
  have hm_le : (m₁ : ℝ) + (m₂ : ℝ) ≤ (n : ℝ) := (by exact_mod_cast clusterCount_add_le Y hc)
  have hn_eq : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := (by exact_mod_cast hX)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; have hsum : -(2 * (n : ℝ)) * Real.log 2 ≤
      binaryKLMax (n₁ : ℝ) (m₁ : ℝ) + binaryKLMax (n₂ : ℝ) (m₂ : ℝ) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
  have hlhs : (1 / (2 * (n : ℝ))) * (-(2 * (n : ℝ)) * Real.log 2) = -Real.log 2 := by
    field_simp [hn_ne]
  linarith
/-- For 2-cluster data $X$ supported on $\{c_1, c_2\}$ ($c_1 \neq c_2$) with $n_1, n_2 > 0$ and $n_1
  + n_2 = n$, the global minimum $\phi_{\mathrm{JS}}(Y, X) = -\log 2$ is achieved if and only if the
  generated cluster counts match the true cluster counts: $m_1(Y) = n_1$ and $m_2(Y) = n_2$. -/
theorem empJSLoss_twoCluster_eq_neg_log_two_iff {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂)
    (hX₁ : 0 < clusterCount X c₁) (hX₂ : 0 < clusterCount X c₂)
    (hX : clusterCount X c₁ + clusterCount X c₂ = n) : empJSLoss Y X = -Real.log 2 ↔
    clusterCount Y c₁ = clusterCount X c₁ ∧ clusterCount Y c₂ = clusterCount X c₂ := by
  let n₁ := clusterCount X c₁; let n₂ := clusterCount X c₂; let m₁ := clusterCount Y c₁
  let m₂ := clusterCount Y c₂; let α : ℝ := (n₁ : ℝ) / (n : ℝ); have hn : 0 < n := (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn₁_pos : 0 < (n₁ : ℝ) := Nat.cast_pos.mpr hX₁
  have hn₂_pos : 0 < (n₂ : ℝ) := Nat.cast_pos.mpr hX₂
  have hαn : α * (n : ℝ) = (n₁ : ℝ) := div_mul_cancel₀ (n₁ : ℝ) hn_ne
  have h1αn : (1 - α) * (n : ℝ) = (n₂ : ℝ) := by
    have hsum : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := (by exact_mod_cast hX); linarith
  rw [empJSLoss_twoCluster_eq X Y hc hX₁ hX₂ hX]
  change imbalanceQ n α m₁ + imbalanceQ n (1 - α) m₂ = -Real.log 2 ↔ m₁ = n₁ ∧ m₂ = n₂
  rw [imbalanceQ_eq_binaryKLMax hn.ne', imbalanceQ_eq_binaryKLMax hn.ne', hαn, h1αn]
  have h1 := le_binaryKLMax hn₁_pos (Nat.cast_nonneg m₁)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := le_binaryKLMax hn₂_pos (Nat.cast_nonneg m₂)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have heq1_iff := eq_binaryKLMax_iff hn₁_pos (Nat.cast_nonneg m₁)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have heq2_iff := eq_binaryKLMax_iff hn₂_pos (Nat.cast_nonneg m₂)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := (by rw [one_div, Real.log_inv])
  have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := (by norm_num)
  have hm_le : (m₁ : ℝ) + (m₂ : ℝ) ≤ (n : ℝ) := (by exact_mod_cast clusterCount_add_le Y hc)
  have hn_eq : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := (by exact_mod_cast hX)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; constructor
  · intro h
    have hsum_eq : binaryKLMax (n₁ : ℝ) (m₁ : ℝ) + binaryKLMax (n₂ : ℝ) (m₂ : ℝ) =
          -(2 * (n : ℝ)) * Real.log 2 := by
      have hmul := congrArg (fun t ↦ (2 * (n : ℝ)) * t) h; field_simp [hn_ne] at hmul; linarith
    have h1' := h1; have h2' := h2; rw [h1half, hhalf] at h1' h2'
    have heq1 : (n₁ : ℝ) * Real.log (1 / 2) + (m₁ : ℝ) * Real.log (1 - 1 / 2) =
        binaryKLMax (n₁ : ℝ) (m₁ : ℝ) := by rw [h1half, hhalf]; nlinarith
    have heq2 : (n₂ : ℝ) * Real.log (1 / 2) + (m₂ : ℝ) * Real.log (1 - 1 / 2) =
        binaryKLMax (n₂ : ℝ) (m₂ : ℝ) := by rw [h1half, hhalf]; nlinarith
    have hm1 := heq1_iff.mp heq1; have hm2 := heq2_iff.mp heq2
    exact ⟨Nat.cast_injective (by linarith : (m₁ : ℝ) = (n₁ : ℝ)),
      Nat.cast_injective (by linarith : (m₂ : ℝ) = (n₂ : ℝ))⟩
  · rintro ⟨hm1, hm2⟩
    have hm1' : (m₁ : ℝ) = (n₁ : ℝ) := (by exact_mod_cast hm1)
    have hm2' : (m₂ : ℝ) = (n₂ : ℝ) := (by exact_mod_cast hm2)
    have heq1 := heq1_iff.mpr (by linarith); have heq2 := heq2_iff.mpr (by linarith)
    rw [← heq1, ← heq2, h1half, hhalf, hm1', hm2']; field_simp [hn_ne]; nlinarith
/-- Any generated configuration $\hat{Y}$ whose points all lie in $\{c_1, c_2\}$ (i.e. $m_1(\hat{Y})
  + m_2(\hat{Y}) = n$) is a strict local minimum of $Y \mapsto \phi_{\mathrm{JS}}(Y, X)$. -/
theorem isStrictLocalMin_empJSLoss_twoCluster {n d : ℕ} (X Yhat : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂)
    (hX₁ : 0 < clusterCount X c₁) (hX₂ : 0 < clusterCount X c₂)
    (hX : clusterCount X c₁ + clusterCount X c₂ = n)
    (hYhat : clusterCount Yhat c₁ + clusterCount Yhat c₂ = n) :
    IsStrictLocalMin (fun Y ↦ empJSLoss Y X) Yhat := by
  classical
  rw [isStrictLocalMin_iff]
  filter_upwards [Metric.ball_mem_nhds Yhat (dist_pos.mpr hc)] with Y hY_ball hY_ne
  rw [Metric.mem_ball] at hY_ball; let n₁ := clusterCount X c₁; let n₂ := clusterCount X c₂
  let α : ℝ := (n₁ : ℝ) / (n : ℝ); have hn : 0 < n := (by omega)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hX₁) hn_pos; have h1α_pos : 0 < 1 - α := by
    have hsum : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := (by exact_mod_cast hX)
    have : 1 - α = (n₂ : ℝ) / (n : ℝ) := by dsimp [α]; field_simp [hn_pos.ne']; linarith
    rw [this]; exact div_pos (Nat.cast_pos.mpr hX₂) hn_pos
  have hall_Yhat := (clusterCount_add_eq_iff Yhat hc).mp hYhat
  let S₁Y := Finset.univ.filter (fun j : Fin n ↦ Y j = c₁)
  let S₁Yhat := Finset.univ.filter (fun j : Fin n ↦ Yhat j = c₁)
  let S₂Y := Finset.univ.filter (fun j : Fin n ↦ Y j = c₂)
  let S₂Yhat := Finset.univ.filter (fun j : Fin n ↦ Yhat j = c₂); have hsub₁ : S₁Y ⊆ S₁Yhat := by
    intro j hj; simp only [S₁Y, S₁Yhat, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hall_Yhat j with h1 | h2
    · exact h1
    · exfalso
      have hdj := dist_le_pi_dist Y Yhat j; rw [hj, h2] at hdj; linarith
  have hsub₂ : S₂Y ⊆ S₂Yhat := by
    intro j hj; simp only [S₂Y, S₂Yhat, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hall_Yhat j with h1 | h2
    · exfalso
      have hdj := dist_le_pi_dist Y Yhat j; rw [hj, h1, dist_comm] at hdj; linarith
    · exact h2
  have hle₁ : clusterCount Y c₁ ≤ clusterCount Yhat c₁ := by
    rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]; exact Finset.card_le_card hsub₁
  have hle₂ : clusterCount Y c₂ ≤ clusterCount Yhat c₂ := by
    rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]; exact Finset.card_le_card hsub₂
  rcases Function.ne_iff.mp hY_ne with ⟨j₀, hj₀⟩
  have hstrict : clusterCount Y c₁ < clusterCount Yhat c₁ ∨
      clusterCount Y c₂ < clusterCount Yhat c₂ := by
    rcases hall_Yhat j₀ with h1 | h2
    · left
      rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]
      refine Finset.card_lt_card ⟨hsub₁, fun hrev ↦ ?_⟩
      have hj₀_in := hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h1⟩)
      exact hj₀ ((Finset.mem_filter.mp hj₀_in).2.trans h1.symm)
    · right
      rw [clusterCount_eq_filter_card, clusterCount_eq_filter_card]
      refine Finset.card_lt_card ⟨hsub₂, fun hrev ↦ ?_⟩
      have hj₀_in := hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h2⟩)
      exact hj₀ ((Finset.mem_filter.mp hj₀_in).2.trans h2.symm)
  rw [empJSLoss_twoCluster_eq X Yhat hc hX₁ hX₂ hX, empJSLoss_twoCluster_eq X Y hc hX₁ hX₂ hX]
  have hanti₁ := strictAnti_imbalanceQ hn hα_pos; have hanti₂ := strictAnti_imbalanceQ hn h1α_pos
  have hqle₁ := hanti₁.antitone hle₁; have hqle₂ := hanti₂.antitone hle₂
  rcases hstrict with hlt₁ | hlt₂
  · have := hanti₁ hlt₁; linarith
  · have := hanti₂ hlt₂; linarith
/-- If $\hat{Y}$ is supported on $\{c_1, c_2\}$ ($m_1(\hat{Y}) + m_2(\hat{Y}) = n$) with
  $m_1(\hat{Y}) \neq n_1$, then $\hat{Y}$ is a strictly sub-optimal strict local minimum of $Y
  \mapsto \phi_{\mathrm{JS}}(Y, X)$. -/
theorem suboptimal_strictLocalMin_empJSLoss_twoCluster {n d : ℕ}
    (X Yhat : Fin n → EuclideanSpace ℝ (Fin d)) {c₁ c₂ : EuclideanSpace ℝ (Fin d)} (hc : c₁ ≠ c₂)
    (hX₁ : 0 < clusterCount X c₁) (hX₂ : 0 < clusterCount X c₂)
    (hX : clusterCount X c₁ + clusterCount X c₂ = n)
    (hYhat : clusterCount Yhat c₁ + clusterCount Yhat c₂ = n)
    (hne : clusterCount Yhat c₁ ≠ clusterCount X c₁) :
    IsStrictLocalMin (fun Y ↦ empJSLoss Y X) Yhat ∧ -Real.log 2 < empJSLoss Yhat X := by
  refine ⟨isStrictLocalMin_empJSLoss_twoCluster X Yhat hc hX₁ hX₂ hX hYhat, ?_⟩
  have hge := empJSLoss_twoCluster_ge_neg_log_two X Yhat hc hX₁ hX₂ hX
  have hne_val : empJSLoss Yhat X ≠ -Real.log 2 := fun heq ↦
    hne ((empJSLoss_twoCluster_eq_neg_log_two_iff X Yhat hc hX₁ hX₂ hX).mp heq).1
  exact lt_of_le_of_ne hge hne_val.symm
/-- Closed-form expression for the single-mode collapse value $q_\alpha(n) =
  \frac{\alpha}{2}\log\frac{\alpha}{\alpha + 1} + \frac{1}{2}\log\frac{1}{\alpha + 1}$ as a function
  of the cluster proportion $\alpha$. -/
noncomputable def imbalanceModeCollapseVal (α : ℝ) : ℝ :=
  (α / 2) * Real.log (α / (α + 1)) + (1 / 2) * Real.log (1 / (α + 1))
private theorem imbalanceModeCollapseVal_eq_binaryKLMax {α : ℝ} (hα : 0 < α) :
    imbalanceModeCollapseVal α = binaryKLMax (α / 2) (1 / 2) := by
  have ha : 0 < α / 2 := half_pos hα; have hb : 0 < (1 / 2 : ℝ) := (by norm_num)
  have hα1 : α + 1 ≠ 0 := (by linarith)
  have h1 : (α / 2) / (α / 2 + 1 / 2) = α / (α + 1) := (by field_simp [hα1])
  have h2 : 1 - α / (α + 1) = 1 / (α + 1) := (by field_simp [hα1]; ring)
  rw [← binaryKLMax_eq_at_opt ha hb, h1, h2]
  rfl
/-- For any sample size $n > 0$ and proportion $\alpha > 0$, $q_\alpha(n)$ is independent of $n$ and
  equals $\frac{\alpha}{2}\log\frac{\alpha}{\alpha + 1} + \frac{1}{2}\log\frac{1}{\alpha + 1}$. -/
theorem imbalanceQ_self_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) : imbalanceQ n α n =
    (α / 2) * Real.log (α / (α + 1)) + (1 / 2) * Real.log (1 / (α + 1)) := by
  have hn' : (n : ℝ) > 0 := Nat.cast_pos.mpr hn; have ha : 0 < α * (n : ℝ) := mul_pos hα hn'
  have hα1 : α + 1 ≠ 0 := (by linarith)
  rw [imbalanceQ_eq_binaryKLMax hn.ne', ← binaryKLMax_eq_at_opt ha hn']
  have h1 : α * (n : ℝ) / (α * (n : ℝ) + (n : ℝ)) = α / (α + 1) := by field_simp [hn'.ne', hα1]
  have h2 : 1 - α / (α + 1) = 1 / (α + 1) := (by field_simp [hα1]; ring); rw [h1, h2]
  field_simp [hn'.ne']
/-- The single-mode collapse loss $\alpha \mapsto \frac{\alpha}{2}\log\frac{\alpha}{\alpha + 1} +
  \frac{1}{2}\log\frac{1}{\alpha + 1}$ is strictly decreasing on $(0, 1)$, showing that greater
  cluster imbalance produces a deeper mode-collapse basin. -/
theorem strictAntiOn_imbalanceModeCollapseVal :
    StrictAntiOn imbalanceModeCollapseVal (Set.Ioo (0 : ℝ) 1) := by
  rintro α₁ ⟨hα₁0, _⟩ α₂ ⟨hα₂0, _⟩ hlt; have ha₁ : 0 < α₁ / 2 := half_pos hα₁0
  let d₂ : ℝ := α₂ / (α₂ + 1); have hd₂0 : 0 < d₂ := div_pos hα₂0 (by linarith)
  have hd₂1 : d₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog : Real.log d₂ < 0 := Real.log_neg hd₂0 hd₂1
  have hmul : (α₂ / 2) * Real.log d₂ < (α₁ / 2) * Real.log d₂ :=
    mul_lt_mul_of_neg_right (by linarith) hlog
  have h1d₂ : 1 - d₂ = 1 / (α₂ + 1) := by
    dsimp [d₂]; have : α₂ + 1 ≠ 0 := (by linarith); field_simp [this]; ring
  calc imbalanceModeCollapseVal α₂
      = (α₂ / 2) * Real.log d₂ + (1 / 2) * Real.log (1 - d₂) := by rw [h1d₂]; rfl
    _ < (α₁ / 2) * Real.log d₂ + (1 / 2) * Real.log (1 - d₂) := by linarith
    _ ≤ binaryKLMax (α₁ / 2) (1 / 2) := le_binaryKLMax ha₁ (by norm_num) hd₂0 hd₂1
    _ = imbalanceModeCollapseVal α₁ := (imbalanceModeCollapseVal_eq_binaryKLMax hα₁0).symm
/-- At the single-mode collapse configuration ($m_1 = n, m_2 = 0$), the unique discriminator value
  $d_1 \in (0, 1)$ at the collapsed cluster $c_1$ maximizing $\frac{\alpha}{2}\log d_1 +
  \frac{1}{2}\log(1 - d_1)$ is $d_1^* = \frac{\alpha}{\alpha + 1}$. -/
theorem optimalModeCollapseDisc_unique {α d₁ : ℝ} (hα : 0 < α) (hd₁0 : 0 < d₁) (hd₁1 : d₁ < 1) :
    (α / 2) * Real.log d₁ + (1 / 2) * Real.log (1 - d₁) ≤ imbalanceModeCollapseVal α ∧
    ((α / 2) * Real.log d₁ + (1 / 2) * Real.log (1 - d₁) =
    imbalanceModeCollapseVal α ↔ d₁ = α / (α + 1)) := by
  rw [imbalanceModeCollapseVal_eq_binaryKLMax hα]; have ha : 0 < α / 2 := half_pos hα
  have hb : 0 ≤ (1 / 2 : ℝ) := (by norm_num)
  refine ⟨le_binaryKLMax ha hb hd₁0 hd₁1, ?_⟩
  rw [eq_binaryKLMax_iff ha hb hd₁0 hd₁1]; have hα1 : 0 < α + 1 := (by linarith)
  refine ⟨fun h ↦ (eq_div_iff hα1.ne').mpr (by linarith), fun h ↦ ?_⟩
  rw [h]; field_simp [hα1.ne']
/-- For balanced clusters ($\alpha = 1/2$), the optimal discriminator value at the mode-collapsed
  cluster is $\frac{1/2}{1/2 + 1} = \frac{1}{3}$. -/
theorem optimalModeCollapseDisc_half : (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1) = 1 / 3 := by norm_num

/-! ### Section 3: 2-Point Global Landscape for JS-GAN and RS-GAN -/
/-- State $s_2$ (perfect recovery) for 2-point generation: $\{y_0, y_1\} = \{x_0, x_1\}$. -/
def IsTwoPointS2 {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) : Prop :=
  ({Y 0, Y 1} : Set (EuclideanSpace ℝ (Fin d))) = {X 0, X 1}
/-- State $s_{1\mathrm{a}}$ (mode collapse) for 2-point generation: $y_0 = y_1 \in \{x_0, x_1\}$. -/
def IsTwoPointS1a {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) : Prop :=
  Y 0 = Y 1 ∧ Y 0 ∈ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d)))
/-- State $s_{1\mathrm{b}}$ (mode dropping) for 2-point generation: exactly one generated point
  $y_j$ lies in $\{x_0, x_1\}$. -/
def IsTwoPointS1b {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) : Prop :=
  (Y 0 ∈ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d))) ∧
    Y 1 ∉ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d)))) ∨
  (Y 0 ∉ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d))) ∧
    Y 1 ∈ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d))))
/-- State $s_0$ (no recovery) for 2-point generation: neither $y_0$ nor $y_1$ lies in $\{x_0,
  x_1\}$. -/
def IsTwoPointS0 {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) : Prop :=
  Y 0 ∉ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d))) ∧
  Y 1 ∉ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d)))
@[simp, grind =]
theorem isTwoPointS2_iff {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    IsTwoPointS2 X Y ↔ (Y 0 = X 0 ∧ Y 1 = X 1) ∨ (Y 0 = X 1 ∧ Y 1 = X 0) := by
  unfold IsTwoPointS2; constructor
  · intro h
    have h0 : X 0 ∈ ({Y 0, Y 1} : Set _) := (by rw [h]; simp)
    have h1 : X 1 ∈ ({Y 0, Y 1} : Set _) := (by rw [h]; simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hX
    · exact Or.inl ⟨h0.symm, h1.symm⟩
    · exact Or.inr ⟨h1.symm, h0.symm⟩
    · exact absurd (h0.trans h1.symm) hX
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [h0, h1]
    · rw [h0, h1, Set.pair_comm]
/-- Exhaustiveness of the four 2-point states $s_2, s_{1\mathrm{a}}, s_{1\mathrm{b}}, s_0$. -/
theorem twoPointState_trichotomy {d : ℕ} {X : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    IsTwoPointS2 X Y ∨ IsTwoPointS1a X Y ∨ IsTwoPointS1b X Y ∨ IsTwoPointS0 X Y := by
  by_cases h0 : Y 0 ∈ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d))) <;>
    by_cases h1 : Y 1 ∈ ({X 0, X 1} : Set (EuclideanSpace ℝ (Fin d)))
  · by_cases heq : Y 0 = Y 1
    · exact Or.inr (Or.inl ⟨heq, h0⟩)
    · left
      rw [isTwoPointS2_iff hX]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) heq
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact absurd (h0.trans h1.symm) heq
  · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h0, h1⟩)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h0, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1⟩))
/-- Mutual exclusivity of the four 2-point states $s_2, s_{1\mathrm{a}}, s_{1\mathrm{b}}, s_0$ when
  $x_0 \neq x_1$. -/
theorem twoPointState_partition {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    ¬(IsTwoPointS2 X Y ∧ IsTwoPointS1a X Y) ∧ ¬(IsTwoPointS2 X Y ∧ IsTwoPointS1b X Y) ∧
    ¬(IsTwoPointS2 X Y ∧ IsTwoPointS0 X Y) ∧ ¬(IsTwoPointS1a X Y ∧ IsTwoPointS1b X Y) ∧
    ¬(IsTwoPointS1a X Y ∧ IsTwoPointS0 X Y) ∧ ¬(IsTwoPointS1b X Y ∧ IsTwoPointS0 X Y) := by
  rw [isTwoPointS2_iff hX]; unfold IsTwoPointS1a IsTwoPointS1b IsTwoPointS0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h0, h1⟩ | ⟨h0, h1⟩, heq, _⟩
    · exact hX (h0.symm.trans (heq.trans h1))
    · exact hX (h1.symm.trans (heq.symm.trans h0))
  · rintro ⟨⟨h0, h1⟩ | ⟨h0, h1⟩, ⟨_, hn1⟩ | ⟨hn0, _⟩⟩ <;> tauto
  · rintro ⟨⟨h0, h1⟩ | ⟨h0, h1⟩, hn0, _⟩ <;> tauto
  · rintro ⟨⟨heq, h0⟩, ⟨_, hn1⟩ | ⟨hn0, _⟩⟩
    · exact hn1 (heq ▸ h0)
    · exact hn0 h0
  · rintro ⟨⟨_, h0⟩, hn0, _⟩; exact hn0 h0
  · rintro ⟨⟨h0, _⟩ | ⟨_, h1⟩, hn0, hn1⟩ <;> tauto
private theorem clusterCount_fin2_eq {d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (Z : Fin 2 → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    clusterCount Z c = (if Z 0 = c then 1 else 0) + (if Z 1 = c then 1 else 0) := by
  rw [clusterCount_eq_filter_card]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := (by ext i; fin_cases i <;> simp)
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]; split_ifs <;> simp
private theorem empJSLoss_twoPoint_eq_imbalanceQ {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) : empJSLoss Y X = imbalanceQ 2 (1 / 2) (clusterCount Y (X 0)) +
    imbalanceQ 2 (1 / 2) (clusterCount Y (X 1)) := by
  classical
  have hX0 : clusterCount X (X 0) = 1 := (by rw [clusterCount_fin2_eq]; simp [hX.symm])
  have hX1 : clusterCount X (X 1) = 1 := (by rw [clusterCount_fin2_eq]; simp [hX])
  have heq := empJSLoss_twoCluster_eq X Y hX (by omega) (by omega) (by omega); dsimp at heq
  rw [hX0] at heq; norm_num at heq; exact heq
private theorem imbalanceQ_two_half_one : imbalanceQ 2 (1 / 2) 1 = -Real.log 2 / 2 := by
  unfold imbalanceQ; norm_num; ring
private theorem imbalanceQ_two_half_two :
    imbalanceQ 2 (1 / 2) 2 = (2 * Real.log 2 - 3 * Real.log 3) / 4 := by
  unfold imbalanceQ; norm_num; ring
/-- In state $s_2$ ($\{y_0, y_1\} = \{x_0, x_1\}$ with $x_0 \neq x_1$), the 2-point empirical JS-GAN
  loss equals $-\log 2$. -/
theorem empJSLoss_twoPoint_of_s2 {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : IsTwoPointS2 X Y) : empJSLoss Y X = -Real.log 2 := by
  classical
  rw [empJSLoss_twoPoint_eq_imbalanceQ hX]; rw [isTwoPointS2_iff hX] at hY
  have hY0 : clusterCount Y (X 0) = 1 := by
    rw [clusterCount_fin2_eq]; rcases hY with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, hX.symm]
  have hY1 : clusterCount Y (X 1) = 1 := by
    rw [clusterCount_fin2_eq]; rcases hY with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, hX]
  rw [hY0, hY1, imbalanceQ_two_half_one]; ring
/-- In state $s_{1\mathrm{b}}$ (mode dropping), the 2-point empirical JS-GAN loss equals $-(\log 2)
  / 2$. -/
theorem empJSLoss_twoPoint_of_s1b {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : IsTwoPointS1b X Y) : empJSLoss Y X = -Real.log 2 / 2 := by
  classical
  rw [empJSLoss_twoPoint_eq_imbalanceQ hX]; unfold IsTwoPointS1b at hY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hY
  have hcounts : (clusterCount Y (X 0) = 1 ∧ clusterCount Y (X 1) = 0) ∨
      (clusterCount Y (X 0) = 0 ∧ clusterCount Y (X 1) = 1) := by
    rw [clusterCount_fin2_eq, clusterCount_fin2_eq]
    rcases hY with ⟨h0 | h0, hn10, hn11⟩ | ⟨⟨hn00, hn01⟩, h1 | h1⟩
    · left; simp [h0, hX, hn10, hn11]
    · right; simp [h0, hX.symm, hn10, hn11]
    · left; simp [h1, hX, hn00, hn01]
    · right; simp [h1, hX.symm, hn00, hn01]
  rcases hcounts with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
  · rw [hc0, hc1, imbalanceQ_two_half_one, imbalanceQ_zero (by decide), add_zero]
  · rw [hc0, hc1, imbalanceQ_zero (by decide), imbalanceQ_two_half_one, zero_add]
/-- In state $s_{1\mathrm{a}}$ (mode collapse, $y_0 = y_1 \in \{x_0, x_1\}$), the 2-point empirical
  JS-GAN loss equals $(2\log 2 - 3\log 3) / 4$. -/
theorem empJSLoss_twoPoint_of_s1a {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : IsTwoPointS1a X Y) :
    empJSLoss Y X = (2 * Real.log 2 - 3 * Real.log 3) / 4 := by
  classical
  rw [empJSLoss_twoPoint_eq_imbalanceQ hX]; rcases hY with ⟨heqY, h0 | h0⟩
  · have hc0 : clusterCount Y (X 0) = 2 := (by rw [clusterCount_fin2_eq, ← heqY, h0]; simp)
    have hc1 : clusterCount Y (X 1) = 0 := (by rw [clusterCount_fin2_eq, ← heqY, h0]; simp [hX])
    rw [hc0, hc1, imbalanceQ_two_half_two, imbalanceQ_zero (by decide), add_zero]
  · rw [Set.mem_singleton_iff] at h0
    have hc0 : clusterCount Y (X 0) = 0 := by
      rw [clusterCount_fin2_eq, ← heqY, h0]; simp [hX.symm]
    have hc1 : clusterCount Y (X 1) = 2 := (by rw [clusterCount_fin2_eq, ← heqY, h0]; simp)
    rw [hc0, hc1, imbalanceQ_zero (by decide), imbalanceQ_two_half_two, zero_add]
/-- In state $s_0$ (no recovery, $y_0, y_1 \notin \{x_0, x_1\}$), the 2-point empirical JS-GAN loss
  equals $0$. -/
theorem empJSLoss_twoPoint_of_s0 {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : IsTwoPointS0 X Y) : empJSLoss Y X = 0 := by
  classical
  rw [empJSLoss_twoPoint_eq_imbalanceQ hX]; rcases hY with ⟨hn0, hn1⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn0 hn1
  have hc0 : clusterCount Y (X 0) = 0 := (by rw [clusterCount_fin2_eq]; simp [hn0.1, hn1.1])
  have hc1 : clusterCount Y (X 1) = 0 := (by rw [clusterCount_fin2_eq]; simp [hn0.2, hn1.2])
  rw [hc0, hc1, imbalanceQ_zero (by decide), add_zero]
/-- Strict inequality between the perfect-recovery JS-GAN value $-\log 2$ (state $s_2$) and the
  mode-collapse value $(2\log 2 - 3\log 3)/4$ (state $s_{1\mathrm{a}}$), corresponding to $3^3 = 27
  < 64 = 2^6$. -/
theorem twoPointJS_s2_lt_s1a : -Real.log 2 < (2 * Real.log 2 - 3 * Real.log 3) / 4 := by
  have hlog : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 6) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
/-- Strict inequality between the mode-collapse JS-GAN value $(2\log 2 - 3\log 3)/4$ (state
  $s_{1\mathrm{a}}$) and the mode-dropping value $-(\log 2)/2$ (state $s_{1\mathrm{b}}$),
  corresponding to $2^4 = 16 < 27 = 3^3$. -/
theorem twoPointJS_s1a_lt_s1b : (2 * Real.log 2 - 3 * Real.log 3) / 4 < -Real.log 2 / 2 := by
  have hlog : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
/-- Strict inequality between the mode-dropping JS-GAN value $-(\log 2)/2$ (state $s_{1\mathrm{b}}$)
  and the no-recovery value $0$ (state $s_0$). -/
theorem twoPointJS_s1b_lt_s0 : -Real.log 2 / 2 < 0 := by
  have h : 0 < Real.log 2 := Real.log_pos one_lt_two; linarith
/-- For all 2-point generated configurations $Y$ (with $x_0 \neq x_1$), the empirical JS-GAN loss
  lies in $[-\log 2, 0]$. -/
theorem empJSLoss_twoPoint_bounds {d : ℕ} {X : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    -Real.log 2 ≤ empJSLoss Y X ∧ empJSLoss Y X ≤ 0 := by
  have h1 := twoPointJS_s2_lt_s1a; have h2 := twoPointJS_s1a_lt_s1b; have h3 := twoPointJS_s1b_lt_s0
  rcases twoPointState_trichotomy hX Y with hs2 | hs1a | hs1b | hs0
  · rw [empJSLoss_twoPoint_of_s2 hX hs2]; exact ⟨le_rfl, by linarith⟩
  · rw [empJSLoss_twoPoint_of_s1a hX hs1a]; exact ⟨by linarith, by linarith⟩
  · rw [empJSLoss_twoPoint_of_s1b hX hs1b]; exact ⟨by linarith, by linarith⟩
  · rw [empJSLoss_twoPoint_of_s0 hX hs0]; exact ⟨by linarith, le_rfl⟩
/-- The 2-point empirical JS-GAN loss attains its global minimum $-\log 2$ if and only if $Y$ is in
  the perfect-recovery state $s_2$ ($\{y_0, y_1\} = \{x_0, x_1\}$). -/
theorem empJSLoss_twoPoint_eq_min_iff {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) : empJSLoss Y X = -Real.log 2 ↔ IsTwoPointS2 X Y := by
  have h1 := twoPointJS_s2_lt_s1a; have h2 := twoPointJS_s1a_lt_s1b; have h3 := twoPointJS_s1b_lt_s0
  refine ⟨fun h ↦ ?_, empJSLoss_twoPoint_of_s2 hX⟩
  rcases twoPointState_trichotomy hX Y with hs2 | hs1a | hs1b | hs0
  · exact hs2
  · rw [empJSLoss_twoPoint_of_s1a hX hs1a] at h; linarith
  · rw [empJSLoss_twoPoint_of_s1b hX hs1b] at h; linarith
  · rw [empJSLoss_twoPoint_of_s0 hX hs0] at h; linarith
/-- The mode-collapsed configuration $\bar{Y} = (x_0, x_0)$ is a strict local minimum of $Y \mapsto
  \phi_{\mathrm{JS}}(Y, X)$. -/
theorem isStrictLocalMin_empJSLoss_twoPoint_modeCollapse {d : ℕ}
    {X : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    IsStrictLocalMin (fun Y ↦ empJSLoss Y X) (fun _ ↦ X 0) := by
  classical
  have hX0 : clusterCount X (X 0) = 1 := (by rw [clusterCount_fin2_eq]; simp [hX.symm])
  have hX1 : clusterCount X (X 1) = 1 := (by rw [clusterCount_fin2_eq]; simp [hX])
  have hY0 : clusterCount (fun _ : Fin 2 ↦ X 0) (X 0) = 2 := (by rw [clusterCount_fin2_eq]; simp)
  have hY1 : clusterCount (fun _ : Fin 2 ↦ X 0) (X 1) = 0 := by rw [clusterCount_fin2_eq]; simp [hX]
  exact isStrictLocalMin_empJSLoss_twoCluster X (fun _ ↦ X 0) hX
    (by omega) (by omega) (by omega) (by omega)
/-- The mode-collapsed strict local minimum $\bar{Y} = (x_0, x_0)$ has strictly larger JS-GAN loss
  than the global minimum $-\log 2$. -/
theorem empJSLoss_twoPoint_modeCollapse_gt_min {d : ℕ}
    {X : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    -Real.log 2 < empJSLoss (fun _ ↦ X 0) X := by
  rw [empJSLoss_twoPoint_of_s1a hX ⟨rfl, by simp⟩]; exact twoPointJS_s2_lt_s1a

/-! ### Empirical RS-GAN 2-Point Landscape and Crossed Mode-Drop Counterexample -/
/-- Empirical RS-GAN discriminator objective for fixed true data $X$, generated data $Y$, and
  continuous critic $f$: $\frac{1}{n}\sum_{i=1}^n (-\log(1 + \exp(f(y_i) - f(x_i))))$. -/
noncomputable def empRSDiscObj {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (-Real.log (1 + Real.exp (f (Y i) - f (X i))))
/-- Empirical RS-GAN outer objective $\phi_{\mathrm{RS}}(Y, X) = \sup_{f \in C(\mathbb{R}^d)}
  \frac{1}{n}\sum_{i=1}^n (-\log(1 + \exp(f(y_i) - f(x_i))))$. -/
noncomputable def empRSLoss {n d : ℕ} (Y X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range (empRSDiscObj X Y))
/-- Exact identity equating `empRSLoss Y X` with the general relativistic-pairing loss
  `empRpLoss jsScalarLoss X Y`. -/
theorem empRSLoss_eq_empRpLoss_jsScalarLoss {n d : ℕ}
    (Y X : Fin n → EuclideanSpace ℝ (Fin d)) :
    empRSLoss Y X = empRpLoss jsScalarLoss X Y := by
  rw [empRSLoss, empRpLoss_def]; congr 1; ext v; simp only [Set.mem_range]
  refine exists_congr fun f ↦ ?_
  have heq : empRSDiscObj X Y f = empRpDiscObj jsScalarLoss X Y f := by
    rw [empRSDiscObj, empRpDiscObj_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jsScalarLoss_def, neg_sub]
  rw [heq]
private theorem empRSDiscObj_fin2 {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) : empRSDiscObj X Y f = (1 / 2 : ℝ) *
    (-Real.log (1 + Real.exp (f (Y 0) - f (X 0))) +
    -Real.log (1 + Real.exp (f (Y 1) - f (X 1)))) := by
  unfold empRSDiscObj; rw [Fin.sum_univ_two]; norm_num
private theorem neg_log_one_add_exp_nonpos (t : ℝ) : -Real.log (1 + Real.exp t) ≤ 0 := by
  have h2 : 0 ≤ Real.log (1 + Real.exp t) := Real.log_nonneg (by linarith [Real.exp_pos t])
  linarith
private theorem empRSDiscObj_fin2_nonpos {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) : empRSDiscObj X Y f ≤ 0 := by
  rw [empRSDiscObj_fin2]; linarith [neg_log_one_add_exp_nonpos (f (Y 0) - f (X 0)),
    neg_log_one_add_exp_nonpos (f (Y 1) - f (X 1))]
private theorem empRSDiscObj_fin2_bddAbove {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    BddAbove (Set.range (empRSDiscObj X Y)) :=
  ⟨0, by rintro _ ⟨f, rfl⟩; exact empRSDiscObj_fin2_nonpos X Y f⟩
private theorem neg_log_one_add_exp_ge_neg_exp (t : ℝ) :
    -Real.exp t ≤ -Real.log (1 + Real.exp t) := by
  linarith [Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos t] : 0 < 1 + Real.exp t)]
private theorem symm_neg_log_one_add_exp_le (t : ℝ) :
    -Real.log (1 + Real.exp t) + -Real.log (1 + Real.exp (-t)) ≤ -2 * Real.log 2 := by
  have hpos1 : 0 < 1 + Real.exp t := (by linarith [Real.exp_pos t])
  have hpos2 : 0 < 1 + Real.exp (-t) := (by linarith [Real.exp_pos (-t)])
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ Real.exp (-t) * (Real.exp t - 1) ^ 2 :=
    mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg _)
  have hid : (1 + Real.exp t) * (1 + Real.exp (-t)) - 4 = Real.exp (-t) * (Real.exp t - 1) ^ 2 := by
    calc (1 + Real.exp t) * (1 + Real.exp (-t)) - 4
        = Real.exp t + Real.exp (-t) + Real.exp t * Real.exp (-t) - 3 := by ring
      _ = Real.exp t + Real.exp (-t) - 2 := by rw [hexp]; ring
      _ = Real.exp (-t) * (Real.exp t * Real.exp t) -
            2 * (Real.exp t * Real.exp (-t)) + Real.exp (-t) := by
          rw [← mul_assoc, mul_comm (Real.exp (-t)) (Real.exp t), hexp]; ring
      _ = Real.exp (-t) * (Real.exp t - 1) ^ 2 := by ring
  have hlog := Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ (1 + Real.exp t) *
    (1 + Real.exp (-t)))
  rw [Real.log_mul hpos1.ne' hpos2.ne'] at hlog; have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := (by norm_num); rw [this, Real.log_pow]; norm_num
  linarith
/-- In state $s_2$ ($\{y_0, y_1\} = \{x_0, x_1\}$ with $x_0 \neq x_1$), the 2-point empirical RS-GAN
  loss equals $-\log 2$. -/
theorem empRSLoss_twoPoint_of_s2 {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : IsTwoPointS2 X Y) : empRSLoss Y X = -Real.log 2 := by
  rw [isTwoPointS2_iff hX] at hY
  have hUpper : ∀ f : C(EuclideanSpace ℝ (Fin d), ℝ), empRSDiscObj X Y f ≤ -Real.log 2 := by
    intro f; rw [empRSDiscObj_fin2]; rcases hY with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, sub_self, sub_self, Real.exp_zero]; norm_num; linarith
    · rw [h0, h1]
      have hneg : f (X 0) - f (X 1) = -(f (X 1) - f (X 0)) := (by ring)
      rw [hneg]; linarith [symm_neg_log_one_add_exp_le (f (X 1) - f (X 0))]
  refine le_antisymm (csSup_le ⟨empRSDiscObj X Y 0, ⟨0, rfl⟩⟩
    (by rintro _ ⟨f, rfl⟩; exact hUpper f)) ?_
  have h0 : empRSDiscObj X Y 0 = -Real.log 2 := by
    rw [empRSDiscObj_fin2]; simp only [ContinuousMap.zero_apply, sub_self, Real.exp_zero]
    norm_num; ring
  rw [← h0]; exact le_csSup (empRSDiscObj_fin2_bddAbove X Y) ⟨0, rfl⟩
/-- When exactly one index $i \in \mathrm{Fin}\,2$ is aligned ($y_0 = x_0 \wedge y_1 \neq x_1$, or
  $y_0 \neq x_0 \wedge y_1 = x_1$), the 2-point empirical RS-GAN loss equals $-(\log 2) / 2$. -/
theorem empRSLoss_twoPoint_of_single_aligned {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : (Y 0 = X 0 ∧ Y 1 ≠ X 1) ∨ (Y 0 ≠ X 0 ∧ Y 1 = X 1)) :
    empRSLoss Y X = -Real.log 2 / 2 := by
  have hUpper : ∀ f : C(EuclideanSpace ℝ (Fin d), ℝ), empRSDiscObj X Y f ≤ -Real.log 2 / 2 := by
    intro f; rw [empRSDiscObj_fin2]; have h11 : (1 : ℝ) + 1 = 2 := (by norm_num)
    rcases hY with ⟨h0, _⟩ | ⟨_, h1⟩
    · rw [h0, sub_self, Real.exp_zero, h11]
      linarith [neg_log_one_add_exp_nonpos (f (Y 1) - f (X 1))]
    · rw [h1, sub_self, Real.exp_zero, h11]
      linarith [neg_log_one_add_exp_nonpos (f (Y 0) - f (X 0))]
  have hBdd : BddAbove (Set.range (empRSDiscObj X Y)) :=
    ⟨-Real.log 2 / 2, by rintro _ ⟨f, rfl⟩; exact hUpper f⟩
  refine le_antisymm (csSup_le ⟨empRSDiscObj X Y 0, ⟨0, rfl⟩⟩
    (by rintro _ ⟨f, rfl⟩; exact hUpper f)) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_sep_radius hX Y with ⟨r, hr, hdist, hsep₀, hsep₁⟩; let M : ℝ := -Real.log (2 * ε)
  have hexpM : Real.exp (-M) = 2 * ε := by dsimp [M]; rw [neg_neg, Real.exp_log (by positivity)]
  have h11 : (1 : ℝ) + 1 = 2 := (by norm_num); rcases hY with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · let f := twoBump (X 0) (X 1) r 0 0 M
    have hfX1 : f (X 1) = M := twoBump_apply_second hr hdist 0 0 M; have hfY1 : f (Y 1) = 0 := by
      by_cases hy10 : Y 1 = X 0
      · rw [hy10]; exact twoBump_apply_first hr hdist 0 0 M
      · exact twoBump_apply_outside hr 0 0 M (hsep₀ 1 hy10) (hsep₁ 1 h1)
    have hObj : -Real.log 2 / 2 - ε ≤ empRSDiscObj X Y f := by
      rw [empRSDiscObj_fin2, h0, sub_self, Real.exp_zero, hfY1, hfX1, zero_sub, h11]
      linarith [neg_log_one_add_exp_ge_neg_exp (-M)]
    have hle_sup : empRSDiscObj X Y f ≤ empRSLoss Y X := le_csSup hBdd ⟨f, rfl⟩; linarith
  · let f := twoBump (X 0) (X 1) r 0 M 0
    have hfX0 : f (X 0) = M := twoBump_apply_first hr hdist 0 M 0; have hfY0 : f (Y 0) = 0 := by
      by_cases hy01 : Y 0 = X 1
      · rw [hy01]; exact twoBump_apply_second hr hdist 0 M 0
      · exact twoBump_apply_outside hr 0 M 0 (hsep₀ 0 h0) (hsep₁ 0 hy01)
    have hObj : -Real.log 2 / 2 - ε ≤ empRSDiscObj X Y f := by
      rw [empRSDiscObj_fin2, h1, sub_self, Real.exp_zero, hfY0, hfX0, zero_sub, h11]
      linarith [neg_log_one_add_exp_ge_neg_exp (-M)]
    have hle_sup : empRSDiscObj X Y f ≤ empRSLoss Y X := le_csSup hBdd ⟨f, rfl⟩; linarith
/-- In the mode-collapse state $s_{1\mathrm{a}}$ ($y_0 = y_1 \in \{x_0, x_1\}$ with $x_0 \neq x_1$),
  the 2-point empirical RS-GAN loss equals $-(\log 2) / 2$, avoiding the irregular mode-collapse
  basin of JS-GAN. -/
theorem empRSLoss_twoPoint_of_s1a {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (hY : IsTwoPointS1a X Y) : empRSLoss Y X = -Real.log 2 / 2 := by
  rcases hY with ⟨heq, h0 | h0⟩
  · exact empRSLoss_twoPoint_of_single_aligned hX (Or.inl ⟨h0, by rw [← heq, h0]; exact hX⟩)
  · rw [Set.mem_singleton_iff] at h0
    exact empRSLoss_twoPoint_of_single_aligned hX
      (Or.inr ⟨by rw [h0]; exact hX.symm, heq.symm.trans h0⟩)
/-- When neither index is aligned ($y_0 \neq x_0 \wedge y_1 \neq x_1$) and $Y$ is not the swapped
  recovery configuration ($\{y_0, y_1\} \neq \{x_0, x_1\}$), the 2-point empirical RS-GAN loss
  equals $0$. -/
theorem empRSLoss_twoPoint_of_unaligned {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (h0 : Y 0 ≠ X 0) (h1 : Y 1 ≠ X 1) (hnS2 : ¬IsTwoPointS2 X Y) :
    empRSLoss Y X = 0 := by
  rw [isTwoPointS2_iff hX] at hnS2
  refine le_antisymm (csSup_le ⟨empRSDiscObj X Y 0, ⟨0, rfl⟩⟩
    (by rintro _ ⟨f, rfl⟩; exact empRSDiscObj_fin2_nonpos X Y f)) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_sep_radius hX Y with ⟨r, hr, hdist, hsep₀, hsep₁⟩; let M : ℝ := -Real.log ε
  have hexpM : Real.exp (-M) = ε := (by dsimp [M]; rw [neg_neg, Real.exp_log hε])
  have hexists_f : ∃ f : C(EuclideanSpace ℝ (Fin d), ℝ),
      f (Y 0) - f (X 0) = -M ∧ f (Y 1) - f (X 1) = -M := by
    by_cases hy01 : Y 0 = X 1
    · have hy10 : Y 1 ≠ X 0 := fun h ↦ hnS2 (Or.inr ⟨hy01, h⟩)
      refine ⟨twoBump (X 0) (X 1) r 0 (2 * M) M, ?_, ?_⟩
      · rw [hy01, twoBump_apply_second hr hdist, twoBump_apply_first hr hdist]; ring
      · rw [twoBump_apply_outside hr 0 (2 * M) M (hsep₀ 1 hy10) (hsep₁ 1 h1),
          twoBump_apply_second hr hdist]; ring
    · by_cases hy10 : Y 1 = X 0
      · refine ⟨twoBump (X 0) (X 1) r 0 M (2 * M), ?_, ?_⟩
        · rw [twoBump_apply_outside hr 0 M (2 * M) (hsep₀ 0 h0) (hsep₁ 0 hy01),
            twoBump_apply_first hr hdist]; ring
        · rw [hy10, twoBump_apply_first hr hdist, twoBump_apply_second hr hdist]; ring
      · refine ⟨twoBump (X 0) (X 1) r 0 M M, ?_, ?_⟩
        · rw [twoBump_apply_outside hr 0 M M (hsep₀ 0 h0) (hsep₁ 0 hy01),
            twoBump_apply_first hr hdist]; ring
        · rw [twoBump_apply_outside hr 0 M M (hsep₀ 1 hy10) (hsep₁ 1 h1),
            twoBump_apply_second hr hdist]; ring
  rcases hexists_f with ⟨f, hf0, hf1⟩; have hObj : 0 - ε ≤ empRSDiscObj X Y f := by
    rw [empRSDiscObj_fin2, hf0, hf1]; linarith [neg_log_one_add_exp_ge_neg_exp (-M)]
  have hle_sup : empRSDiscObj X Y f ≤ empRSLoss Y X :=
    le_csSup (empRSDiscObj_fin2_bddAbove X Y) ⟨f, rfl⟩
  linarith
private theorem twoPointRS_trichotomy {d : ℕ} {X : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (Y : Fin 2 → EuclideanSpace ℝ (Fin d)) : IsTwoPointS2 X Y ∨
    ((Y 0 = X 0 ∧ Y 1 ≠ X 1) ∨ (Y 0 ≠ X 0 ∧ Y 1 = X 1)) ∨
    (Y 0 ≠ X 0 ∧ Y 1 ≠ X 1 ∧ ¬IsTwoPointS2 X Y) := by
  by_cases h0 : Y 0 = X 0 <;> by_cases h1 : Y 1 = X 1
  · exact Or.inl ((isTwoPointS2_iff hX).mpr (Or.inl ⟨h0, h1⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨h0, h1⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨h0, h1⟩))
  · by_cases hs2 : IsTwoPointS2 X Y
    · exact Or.inl hs2
    · exact Or.inr (Or.inr ⟨h0, h1, hs2⟩)
/-- For all 2-point generated configurations $Y$ (with $x_0 \neq x_1$), the empirical RS-GAN loss
  lies in $[-\log 2, 0]$. -/
theorem empRSLoss_twoPoint_bounds {d : ℕ} {X : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) (Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    -Real.log 2 ≤ empRSLoss Y X ∧ empRSLoss Y X ≤ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases twoPointRS_trichotomy hX Y with hs2 | h1 | ⟨h0, h1, hnS2⟩
  · rw [empRSLoss_twoPoint_of_s2 hX hs2]; exact ⟨le_rfl, by linarith⟩
  · rw [empRSLoss_twoPoint_of_single_aligned hX h1]; exact ⟨by linarith, by linarith⟩
  · rw [empRSLoss_twoPoint_of_unaligned hX h0 h1 hnS2]; exact ⟨by linarith, le_rfl⟩
/-- The 2-point empirical RS-GAN loss attains its global minimum $-\log 2$ if and only if $Y$ is in
  the perfect-recovery state $s_2$ ($\{y_0, y_1\} = \{x_0, x_1\}$). -/
theorem empRSLoss_twoPoint_eq_min_iff {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : X 0 ≠ X 1) : empRSLoss Y X = -Real.log 2 ↔ IsTwoPointS2 X Y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun h ↦ ?_, empRSLoss_twoPoint_of_s2 hX⟩
  rcases twoPointRS_trichotomy hX Y with hs2 | h1 | ⟨h0, h1, hnS2⟩
  · exact hs2
  · rw [empRSLoss_twoPoint_of_single_aligned hX h1] at h; linarith
  · rw [empRSLoss_twoPoint_of_unaligned hX h0 h1 hnS2] at h; linarith
/-- Counterexample to the unindexed middle-branch condition $|\{i : \exists j,\; x_i = y_j\}| = 1$
  printed in Section 3: when $x_0 \neq x_1$, $y_0 = x_1$, and $y_1 \notin \{x_0, x_1\}$ (crossed
  mode-dropping), $\{i : \exists j,\; x_i = y_j\} = \{1\}$ has cardinality $1$, yet
  $\phi_{\mathrm{RS}}(Y, X) = 0 \neq -(\log 2) / 2$. -/
theorem empRSLoss_twoPoint_crossed_modeDrop_counterexample {d : ℕ}
    {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) (hY0 : Y 0 = X 1)
    (hY1_0 : Y 1 ≠ X 0) (hY1_1 : Y 1 ≠ X 1) :
    {i : Fin 2 | ∃ j : Fin 2, X i = Y j} = ({1} : Set (Fin 2)) ∧ IsTwoPointS1b X Y ∧
    empRSLoss Y X = 0 ∧ empRSLoss Y X ≠ -Real.log 2 / 2 := by
  have hnS2 : ¬IsTwoPointS2 X Y := by
    rw [isTwoPointS2_iff hX]; rintro (⟨_, h1⟩ | ⟨_, h1⟩)
    · exact hY1_1 h1
    · exact hY1_0 h1
  have hval : empRSLoss Y X = 0 :=
    empRSLoss_twoPoint_of_unaligned hX (by rw [hY0]; exact hX.symm) hY1_1 hnS2
  refine ⟨?_, Or.inl (by simp [hY0, hY1_0, hY1_1]), hval, ?_⟩
  · ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false, not_exists]
      intro j; fin_cases j
      · change X 0 ≠ Y 0; rw [hY0]; exact hX
      · change X 0 ≠ Y 1; exact hY1_0.symm
    · simp only [Fin.mk_one, Fin.isValue, iff_true]; exact ⟨0, hY0.symm⟩
  · rw [hval]; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; linarith

/-! ### Section 4: Empirical Wasserstein GAN 2-Point Linear Program Equivalence -/
/-- Empirical Wasserstein GAN loss $\phi_{\mathrm{W}}(Y, X) = \sup_{\|f\|_L \le 1}
  \frac{1}{n}\sum_{i=1}^n (f(x_i) - f(y_i))$. -/
noncomputable def empWGANLoss {n d : ℕ} (Y X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
    (1 / (n : ℝ)) * ∑ i : Fin n, (f (X i) - f (Y i))) '' {f | LipschitzWith 1 f})
/-- Concatenated 4-point tuple $a = (x_0, x_1, y_0, y_1) : \mathrm{Fin}\,4 \to \mathbb{R}^d$ for the
  2-point empirical W-GAN linear program. -/
def wganPoints {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    Fin 4 → EuclideanSpace ℝ (Fin d) :=
  ![X 0, X 1, Y 0, Y 1]
/-- Feasible set of the 2-point W-GAN linear program: $\{u \in \mathbb{R}^4 : \forall i, j \in
  \mathrm{Fin}\,4,\; |u_i - u_j| \le \|a_i - a_j\|\}$. -/
def wganLPFeasible {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) : Set (Fin 4 → ℝ) :=
  {u | ∀ i j : Fin 4, |u i - u j| ≤ ‖wganPoints X Y i - wganPoints X Y j‖}
private theorem zero_mem_wganLPFeasible {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    (0 : Fin 4 → ℝ) ∈ wganLPFeasible X Y := by
  intro i j; simp
private noncomputable def wganMcShaneExt {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d))
    (u : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ u j + ‖x - wganPoints X Y j‖)
private theorem wganMcShaneExt_apply_point {d : ℕ} {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {u : Fin 4 → ℝ} (hu : u ∈ wganLPFeasible X Y) (i : Fin 4) :
    wganMcShaneExt X Y u (wganPoints X Y i) = u i := by
  unfold wganMcShaneExt
  refine le_antisymm ?_ ?_
  · have hle := Finset.inf'_le (f := fun j : Fin 4 ↦ u j + ‖wganPoints X Y i - wganPoints X Y j‖)
      (Finset.mem_univ i)
    simpa only [sub_self, norm_zero, add_zero] using hle
  · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    linarith [(abs_le.mp (hu i j)).2]
private theorem lipschitzWith_wganMcShaneExt {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d))
    (u : Fin 4 → ℝ) : LipschitzWith 1 (wganMcShaneExt X Y u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, abs_le]
  have hle_dir : ∀ z w : EuclideanSpace ℝ (Fin d),
      wganMcShaneExt X Y u z - wganMcShaneExt X Y u w ≤ ‖z - w‖ := by
    intro z w; have hsub : wganMcShaneExt X Y u z - ‖z - w‖ ≤ wganMcShaneExt X Y u w := by
      unfold wganMcShaneExt
      refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj := Finset.inf'_le (f := fun k : Fin 4 ↦ u k + ‖z - wganPoints X Y k‖)
        (Finset.mem_univ j)
      have htri := norm_sub_le_norm_sub_add_norm_sub z w (wganPoints X Y j); linarith
    linarith
  refine ⟨?_, hle_dir x y⟩
  have h := hle_dir y x; rw [norm_sub_rev] at h; linarith
/-- Exact equality of the set of 1-Lipschitz critic objective values and the set of 4-variable
  linear program objective values for $n = 2$. -/
theorem empWGANObjSet_twoPoint_eq_lpSet {d : ℕ} (X Y : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
    (1 / (2 : ℝ)) * ∑ i : Fin 2, (f (X i) - f (Y i))) '' {f | LipschitzWith 1 f}) =
    ((fun u : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * (u 0 + u 1 - u 2 - u 3)) '' wganLPFeasible X Y) := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i ↦ f (wganPoints X Y i), fun i j ↦ ?_, ?_⟩
    · simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (wganPoints X Y i) (wganPoints X Y j)
    · rw [Fin.sum_univ_two]; dsimp [wganPoints]; ring
  · rintro ⟨u, hu, rfl⟩
    refine ⟨wganMcShaneExt X Y u, lipschitzWith_wganMcShaneExt X Y u, ?_⟩
    have h0 := wganMcShaneExt_apply_point hu 0; have h1 := wganMcShaneExt_apply_point hu 1
    have h2 := wganMcShaneExt_apply_point hu 2; have h3 := wganMcShaneExt_apply_point hu 3
    dsimp [wganPoints] at h0 h1 h2 h3; rw [Fin.sum_univ_two, h0, h1, h2, h3]; ring
/-- For $n = 2$, the empirical Wasserstein GAN loss $\phi_{\mathrm{W}}(Y, X)$ equals the supremum of
  $\frac{1}{2}(u_0 + u_1 - u_2 - u_3)$ subject to $|u_i - u_j| \le \|a_i - a_j\|$ for all $i, j \in
  \mathrm{Fin}\,4$. -/
theorem empWGANLoss_twoPoint_eq_lp {d : ℕ} (Y X : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    empWGANLoss Y X = sSup ((fun u : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * (u 0 + u 1 - u 2 - u 3)) ''
    wganLPFeasible X Y) := by
  unfold empWGANLoss; push_cast; rw [empWGANObjSet_twoPoint_eq_lpSet X Y]
/-- Unnormalized form of the 2-point empirical W-GAN linear program identity:
  $2\,\phi_{\mathrm{W}}(Y, X) = \sup \{u_0 + u_1 - u_2 - u_3 \mid u \in \mathrm{wganLPFeasible}(X,
  Y)\}$. -/
theorem two_mul_empWGANLoss_twoPoint_eq_lp {d : ℕ} (Y X : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    2 * empWGANLoss Y X =
    sSup ((fun u : Fin 4 → ℝ ↦ u 0 + u 1 - u 2 - u 3) '' wganLPFeasible X Y) := by
  rw [empWGANLoss_twoPoint_eq_lp]
  let g₁ : (Fin 4 → ℝ) → ℝ := fun u ↦ (1 / 2 : ℝ) * (u 0 + u 1 - u 2 - u 3)
  let g₂ : (Fin 4 → ℝ) → ℝ := fun u ↦ u 0 + u 1 - u 2 - u 3
  have hne : (wganLPFeasible X Y).Nonempty := ⟨0, zero_mem_wganLPFeasible X Y⟩
  have hub : ∀ u ∈ wganLPFeasible X Y,
      g₂ u ≤ ‖wganPoints X Y 0 - wganPoints X Y 2‖ + ‖wganPoints X Y 1 - wganPoints X Y 3‖ := by
    intro u hu; have h02 := (abs_le.mp (hu 0 2)).2; have h13 := (abs_le.mp (hu 1 3)).2
    dsimp [g₂]; linarith
  have hbdd₂ : BddAbove (g₂ '' wganLPFeasible X Y) := by
    refine ⟨‖wganPoints X Y 0 - wganPoints X Y 2‖ + ‖wganPoints X Y 1 - wganPoints X Y 3‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩; exact hub u hu
  have hbdd₁ : BddAbove (g₁ '' wganLPFeasible X Y) := by
    refine ⟨(1 / 2 : ℝ) *
      (‖wganPoints X Y 0 - wganPoints X Y 2‖ + ‖wganPoints X Y 1 - wganPoints X Y 3‖), ?_⟩
    rintro _ ⟨u, hu, rfl⟩; have := hub u hu; dsimp [g₁, g₂] at this ⊢; linarith
  refine le_antisymm ?_ ?_
  · have hle : sSup (g₁ '' wganLPFeasible X Y) ≤ sSup (g₂ '' wganLPFeasible X Y) / 2 := by
      refine csSup_le (hne.image g₁) ?_
      rintro _ ⟨u, hu, rfl⟩; have h2 := le_csSup hbdd₂ ⟨u, hu, rfl⟩
      dsimp [g₁, g₂] at h2 ⊢; linarith
    linarith
  · refine csSup_le (hne.image g₂) ?_
    rintro _ ⟨u, hu, rfl⟩; have h1 := le_csSup hbdd₁ ⟨u, hu, rfl⟩; dsimp [g₁, g₂] at h1 ⊢; linarith
/-- Counterexample to the omitted $1/2$ normalization factor in Claim L.1
  (`append5_discuss_WGAN.tex:28-36`): whenever $x_0 = x_1$, $y_0 = y_1$, and $x_0 \neq y_0$,
  $\phi_{\mathrm{W}}(Y, X) = \|x_0 - y_0\| > 0$, whereas the unnormalized LP supremum equals
  $2\|x_0 - y_0\| \neq \phi_{\mathrm{W}}(Y, X)$. -/
theorem empWGANLoss_twoPoint_ne_unnormalized_lp_counterexample {d : ℕ}
    {X Y : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 = X 1) (hY : Y 0 = Y 1)
    (hne : X 0 ≠ Y 0) :
    empWGANLoss Y X = ‖X 0 - Y 0‖ ∧
    sSup ((fun u : Fin 4 → ℝ ↦ u 0 + u 1 - u 2 - u 3) '' wganLPFeasible X Y) = 2 * ‖X 0 - Y 0‖ ∧
    empWGANLoss Y X ≠
      sSup ((fun u : Fin 4 → ℝ ↦ u 0 + u 1 - u 2 - u 3) '' wganLPFeasible X Y) := by
  let g₂ : (Fin 4 → ℝ) → ℝ := fun u ↦ u 0 + u 1 - u 2 - u 3
  let u₀ : Fin 4 → ℝ := ![‖X 0 - Y 0‖, ‖X 0 - Y 0‖, 0, 0]
  have hu₀ : u₀ ∈ wganLPFeasible X Y := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u₀, wganPoints, hX, hY, norm_sub_rev]
  have hub : ∀ u ∈ wganLPFeasible X Y, g₂ u ≤ 2 * ‖X 0 - Y 0‖ := fun u hu ↦ by
    have h02 := (abs_le.mp (hu 0 2)).2; have h13 := (abs_le.mp (hu 1 3)).2
    dsimp [g₂, wganPoints] at h02 h13 ⊢; rw [← hX, ← hY] at h13; linarith
  have hsup : sSup (g₂ '' wganLPFeasible X Y) = 2 * ‖X 0 - Y 0‖ :=
    le_antisymm (csSup_le ⟨g₂ u₀, ⟨u₀, hu₀, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hub u hu))
      (le_trans (by dsimp [g₂, u₀]; linarith) (le_csSup ⟨2 * ‖X 0 - Y 0‖,
        by rintro _ ⟨u, hu, rfl⟩; exact hub u hu⟩ ⟨u₀, hu₀, rfl⟩))
  have h2 := two_mul_empWGANLoss_twoPoint_eq_lp Y X
  have hpos : 0 < ‖X 0 - Y 0‖ := norm_sub_pos_iff.mpr hne
  refine ⟨by linarith, hsup, by linarith⟩
end Papers.arxiv_2011_04926
