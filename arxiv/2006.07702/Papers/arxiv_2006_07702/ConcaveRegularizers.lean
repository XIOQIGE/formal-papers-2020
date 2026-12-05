module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: April Sagan, John E. Mitchell, "Low-Rank
   Factorization for Rank Minimization with Nonconvex Regularizers", arXiv:2006.07702,
   https://arxiv.org/abs/2006.07702. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2006_07702.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.Monotone

/-!
# Concave Regularizers and Scalar Dual Penalty Calculus

Scalar convex-analytic theory of concave regularizers $\rho : [0, \infty) \to [0, \infty)$,
inverse slopes $q(t)$, and dual penalties $g(w) = \int_w^\kappa q(t)\,dt$ (`arXiv:2006.07702v1`),
under standard Lean axioms.

## Source correspondence

* Assumptions 1--3 (`manuscript.tex:160-180`): superdifferential structure on $[0, \infty)$,
  `concaveSubdiffIci_zero`, `concaveSubdiffIci_zero_nonempty_iff`,
  `strictMonoOn_of_isStrictConcaveRegularizer`, `regSubdiff_eq_singleton_derivWithin`.
* Lemma 1 (`\label{lemma:convex}`, `manuscript.tex:369-374, 492-522`):
  `antitoneOn_dualPenaltyScalar`, `convexOn_dualPenaltyScalar`,
  `strictConvexOn_dualPenaltyScalar_of_diff`, `hasDerivAt_dualPenaltyScalar_of_strict`,
  `differentiableAt_dualPenaltyScalar_of_strict`, `contDiffOn_dualPenaltyScalar_of_strict`.
* Lemma 2 (`\label{lemma:inverse}`, `manuscript.tex:376-390, 524-560`):
  `convexSubdiffOn_dualPenaltyScalar_eq`, `exists_mem_regSubdiff_neg_mem_convexSubdiffOn`,
  `eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci`, `le_mul_add_dualPenaltyScalar`,
  `eq_mul_add_dualPenaltyScalar_iff`, `regInvSlope_derivWithin_eq`,
  `deriv_dualPenaltyScalar_derivWithin`.
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

local notation "∂₊" => concaveSubdiffIci
local notation "∂₀" => regSubdiff
local notation "J_" => regInvSlopeDom
local notation "J̄_" => regInvSlopeBarDom
local notation "q_" => regInvSlope
local notation "g_" => dualPenaltyScalar
local notation "κ_" => regKappa
local notation "β_" => regBeta
local notation "∂c" => convexSubdiffOn

private lemma combo_sub {a b x₁ x₂ c : ℝ} (hab : a + b = 1) :
    a * (c * (x₁ - (a * x₁ + b * x₂))) + b * (c * (x₂ - (a * x₁ + b * x₂))) = 0 := by
  linear_combination -c * (a * x₁ + b * x₂) * hab
private lemma sub_x0 {ρ : ℝ → ℝ} {x w : ℝ} (h : w ∈ ∂₊ ρ x) : 0 ≤ x :=
  (mem_concaveSubdiffIci_iff.mp h).1
private lemma sub_le {ρ : ℝ → ℝ} {x w y : ℝ} (h : w ∈ ∂₊ ρ x) (hy : 0 ≤ y) :
    ρ y ≤ ρ x + w * (y - x) := (mem_concaveSubdiffIci_iff.mp h).2 y hy
private lemma mk_sub {ρ : ℝ → ℝ} {x w : ℝ} (hx : 0 ≤ x)
    (h : ∀ y, 0 ≤ y → ρ y ≤ ρ x + w * (y - x)) : w ∈ ∂₊ ρ x :=
  mem_concaveSubdiffIci_iff.mpr ⟨hx, h⟩
private lemma mk_dom {ρ : ℝ → ℝ} {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ ∂₊ ρ x) : t ∈ J_ ρ :=
  mem_regInvSlopeDom_iff.mpr ⟨x, hx, ht⟩
private lemma hρ_conc {ρ : ℝ → ℝ} (h : IsConcaveRegularizer ρ) : ConcaveOn ℝ (Ici 0) ρ :=
  (isConcaveRegularizer_iff.mp h).2.1
private lemma hρ_mono {ρ : ℝ → ℝ} (h : IsConcaveRegularizer ρ) : MonotoneOn ρ (Ici 0) :=
  (isConcaveRegularizer_iff.mp h).2.2.1
private lemma hρ_zero {ρ : ℝ → ℝ} (h : IsConcaveRegularizer ρ) : ρ 0 = 0 :=
  (isConcaveRegularizer_iff.mp h).2.2.2.1

/-! ### Section 1.1: Structural Theory of Concave Regularizers -/

/-- Secant-slope monotonicity between supergradients on $[0, \infty)$. -/
theorem subgradient_le_slope_and_slope_le {ρ : ℝ → ℝ} {x₁ x₂ w₁ w₂ : ℝ} (hx₁ : 0 ≤ x₁)
    (hx : x₁ < x₂) (hw₁ : w₁ ∈ concaveSubdiffIci ρ x₁) (hw₂ : w₂ ∈ concaveSubdiffIci ρ x₂) :
    w₂ ≤ (ρ x₂ - ρ x₁) / (x₂ - x₁) ∧ (ρ x₂ - ρ x₁) / (x₂ - x₁) ≤ w₁ :=
  ⟨(le_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith [sub_le hw₂ hx₁]),
    (div_le_iff₀ (sub_pos.mpr hx)).mpr (by linarith [sub_le hw₁ (hx₁.trans hx.le)])⟩

private lemma sub_anti {ρ : ℝ → ℝ} {x₁ x₂ w₁ w₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂)
    (hw₁ : w₁ ∈ ∂₊ ρ x₁) (hw₂ : w₂ ∈ ∂₊ ρ x₂) : w₂ ≤ w₁ :=
  (subgradient_le_slope_and_slope_le hx₁ hx hw₁ hw₂).1.trans
    (subgradient_le_slope_and_slope_le hx₁ hx hw₁ hw₂).2

/-- Nonnegativity of supergradients of a monotone regularizer on $[0, \infty)$. -/
theorem nonneg_of_mem_concaveSubdiffIci {ρ : ℝ → ℝ} (hmono : MonotoneOn ρ (Ici 0)) {x w : ℝ}
    (hw : w ∈ concaveSubdiffIci ρ x) : 0 ≤ w := by
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith [sub_x0 hw]
  linarith [hmono (sub_x0 hw) hx1 (by linarith), sub_le hw hx1]

private lemma sSup_sub_mem {ρ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ρ) {x : ℝ} (hx : 0 < x) :
    sSup (∂₊ ρ x) ∈ ∂₊ ρ x := by
  have hne : ((fun u ↦ (ρ x - ρ u) / (x - u)) '' Ico 0 x).Nonempty := .image _ ⟨0, le_rfl, hx⟩
  have hbdd : BddBelow ((fun u ↦ (ρ x - ρ u) / (x - u)) '' Ico 0 x) :=
    ⟨(ρ (x + 1) - ρ x) / (x + 1 - x), forall_mem_image.mpr fun u hu ↦
      hconc.slope_anti_adjacent hu.1 (mem_Ici.mpr (by positivity)) hu.2 (lt_add_one x)⟩
  set b := sInf ((fun u ↦ (ρ x - ρ u) / (x - u)) '' Ico 0 x)
  have hb_mem : b ∈ ∂₊ ρ x := mk_sub hx.le fun y hy ↦ by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · linarith [(le_div_iff₀ (sub_pos.mpr hyx)).mp (csInf_le hbdd (mem_image_of_mem _ ⟨hy, hyx⟩))]
    · simp
    · linarith [(div_le_iff₀ (sub_pos.mpr hxy)).mp (le_csInf hne (forall_mem_image.mpr fun u hu ↦
        hconc.slope_anti_adjacent hu.1 (hx.trans hxy).le hu.2 hxy))]
  have hb_ub : ∀ w ∈ ∂₊ ρ x, w ≤ b := fun w hw ↦ le_csInf hne (forall_mem_image.mpr fun u hu ↦
    (le_div_iff₀ (sub_pos.mpr hu.2)).mpr (by linarith [sub_le hw hu.1]))
  exact le_antisymm (csSup_le ⟨b, hb_mem⟩ hb_ub) (le_csSup ⟨b, hb_ub⟩ hb_mem) ▸ hb_mem

/-- Nonemptiness of $\partial \rho(x)$ at every $x > 0$. -/
theorem concaveSubdiffIci_nonempty_of_pos {ρ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ρ) {x : ℝ}
    (hx : 0 < x) : (concaveSubdiffIci ρ x).Nonempty := ⟨_, sSup_sub_mem hconc hx⟩

/-- Superdifferential at $0$ equals $[\kappa, \infty)$ under Assumption 1. -/
theorem concaveSubdiffIci_zero {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    concaveSubdiffIci ρ 0 = Ici (regKappa ρ) := by
  rcases isConcaveRegularizer_iff.mp hρ with ⟨_, _, hmono, h0, hne⟩; ext w
  rw [mem_Ici, regKappa_def]
  refine ⟨csInf_le ⟨0, fun _ hw ↦ nonneg_of_mem_concaveSubdiffIci hmono hw⟩,
    fun hw ↦ mk_sub le_rfl fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy with rfl | hypos; · simp [h0]
  have hdiv : ρ y / y ≤ sInf (∂₊ ρ 0) :=
    le_csInf hne fun u hu ↦ (div_le_iff₀ hypos).mpr (by linarith [sub_le hu hy, h0])
  linarith [(div_le_iff₀ hypos).mp hdiv, mul_le_mul_of_nonneg_right hw hy, h0]

private lemma κ_mem_zero {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) : κ_ ρ ∈ ∂₊ ρ 0 := by
  rw [concaveSubdiffIci_zero hρ]; exact le_rfl

/-- Nonnegativity $\kappa \ge 0$ of the right-hand slope threshold. -/
theorem regKappa_nonneg {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) : 0 ≤ regKappa ρ :=
  nonneg_of_mem_concaveSubdiffIci (hρ_mono hρ) (κ_mem_zero hρ)

/-- Continuity of $\rho$ on $[0, \infty)$ under Assumption 1. -/
theorem continuousOn_of_isConcaveRegularizer {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    ContinuousOn ρ (Ici 0) := by
  rcases isConcaveRegularizer_iff.mp hρ with ⟨hnn, hconc, _, h0, _⟩
  have hlim : Tendsto (fun x ↦ κ_ ρ * x) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := κ_ ρ)).mul (continuousWithinAt_id (s := Ici 0) (x := 0))
  refine hconc.continuousOn_Ici ?_; rw [ContinuousWithinAt, h0]
  exact squeeze_zero' (eventually_nhdsWithin_of_forall hnn)
    (eventually_nhdsWithin_of_forall fun x hx ↦ by linarith [sub_le (κ_mem_zero hρ) hx, h0]) hlim

/-- Upper bound $w \le \kappa$ for any $w \in \partial \rho(x)$ with $x > 0$. -/
theorem le_regKappa_of_pos_of_mem_concaveSubdiffIci {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {x w : ℝ} (hx : 0 < x) (hw : w ∈ concaveSubdiffIci ρ x) : w ≤ regKappa ρ :=
  sub_anti le_rfl hx (κ_mem_zero hρ) hw

private lemma mem_zero_of_tendsto_sSup {ρ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ρ) (h0 : ρ 0 = 0)
    (hc0 : ContinuousWithinAt ρ (Ici 0) 0) {κ : ℝ}
    (hlim : Tendsto (fun x ↦ sSup (∂₊ ρ x)) (𝓝[>] 0) (𝓝 κ)) : κ ∈ ∂₊ ρ 0 :=
  mk_sub le_rfl fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hypos; · simp [h0]
    have hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt, h0] using hc0.mono Ioi_subset_Ici_self
    linarith [ge_of_tendsto (hρ0.add (hlim.mul ((tendsto_const_nhds (x := y)).sub
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))))
      (Eventually.mono (Ioo_mem_nhdsGT hypos) fun x hx ↦ sub_le (sSup_sub_mem hconc hx.1) hy)]

/-- Right-hand limit $\lim_{x \to 0^+} \sup \partial \rho(x) = \kappa$. -/
theorem tendsto_sSup_concaveSubdiffIci_zero {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    Tendsto (fun x ↦ sSup (concaveSubdiffIci ρ x)) (𝓝[>] 0) (𝓝 (regKappa ρ)) := by
  have hanti : AntitoneOn (fun x ↦ sSup (∂₊ ρ x)) (Ioi 0) := fun x hx _ _ hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
    exact sub_anti hx.le hlt (sSup_sub_mem (hρ_conc hρ) hx)
      (sSup_sub_mem (hρ_conc hρ) (hx.trans hlt))
  have hub : ∀ z ∈ (fun x ↦ sSup (∂₊ ρ x)) '' Ioi 0, z ≤ κ_ ρ := forall_mem_image.mpr fun _ hx ↦
    le_regKappa_of_pos_of_mem_concaveSubdiffIci hρ hx (sSup_sub_mem (hρ_conc hρ) hx)
  have ht := hanti.tendsto_nhdsGT ⟨κ_ ρ, hub⟩
  have hm := mem_zero_of_tendsto_sSup (hρ_conc hρ) (hρ_zero hρ)
    (continuousOn_of_isConcaveRegularizer hρ 0 le_rfl) ht
  rw [concaveSubdiffIci_zero hρ, mem_Ici] at hm
  rwa [le_antisymm (csSup_le (.image _ nonempty_Ioi) hub) hm] at ht

/-- Characterization of $(\partial \rho(0)).\mathrm{Nonempty}$ (`\label{As:concave}`). -/
theorem concaveSubdiffIci_zero_nonempty_iff {ρ : ℝ → ℝ} (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (hconc : ConcaveOn ℝ (Ici 0) ρ) (hmono : MonotoneOn ρ (Ici 0)) (h0 : ρ 0 = 0) :
    (concaveSubdiffIci ρ 0).Nonempty ↔ ContinuousWithinAt ρ (Ici 0) 0 ∧
      ∃ κ : ℝ, Tendsto (fun x ↦ sSup (concaveSubdiffIci ρ x)) (𝓝[>] 0) (𝓝 κ) :=
  ⟨fun hne ↦ let hρ := isConcaveRegularizer_iff.mpr ⟨hnn, hconc, hmono, h0, hne⟩
    ⟨continuousOn_of_isConcaveRegularizer hρ 0 le_rfl, _, tendsto_sSup_concaveSubdiffIci_zero hρ⟩,
    fun ⟨hc0, κ, hlim⟩ ↦ ⟨κ, mem_zero_of_tendsto_sSup hconc h0 hc0 hlim⟩⟩

/-- Counterexample $\rho = \mathbf{1}_{(0, \infty)}$ with $\partial\rho(0)=\emptyset$. -/
theorem exists_indicator_pos_counterexample_subdiff_zero_empty :
    let ρ : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
    (∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) ∧ ConcaveOn ℝ (Ici 0) ρ ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
      (∀ x : ℝ, 0 < x → concaveSubdiffIci ρ x = {0}) ∧
      Tendsto (fun x ↦ sSup (concaveSubdiffIci ρ x)) (𝓝[>] 0) (𝓝 0) ∧
      concaveSubdiffIci ρ 0 = ∅ := by
  dsimp only; have hsub : ∀ x : ℝ, 0 < x → ∂₊ (fun z ↦ if 0 < z then 1 else 0) x = {0} :=
    fun x hx ↦ Set.ext fun w ↦ mem_concaveSubdiffIci_iff.trans <| by
      rw [mem_singleton_iff]; refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun h ↦ ?_⟩
      · have h1 := hw (x + 1) (by linarith); have h2 := hw (x / 2) (half_pos hx).le
        simp only [hx, show 0 < x + 1 by linarith, half_pos hx, ↓reduceIte] at h1 h2
        linarith [nonpos_of_mul_nonpos_left (by linarith : w * (x / 2) ≤ 0) (half_pos hx)]
      · subst h; exact ⟨hx.le, fun _ _ ↦ by split_ifs <;> linarith⟩
  refine ⟨fun _ _ ↦ by split_ifs <;> norm_num, ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
    simp only [smul_eq_mul]; by_cases hsum : 0 < a * x + b * y
    · simp only [hsum, ↓reduceIte]; split_ifs <;> nlinarith
    · have hax : a * x = 0 := by nlinarith [mem_Ici.mp hx, mul_nonneg hb (mem_Ici.mp hy)]
      have hby : b * y = 0 := by nlinarith [mem_Ici.mp hy, mul_nonneg ha (mem_Ici.mp hx)]
      simp only [hsum, ↓reduceIte]
      rcases mul_eq_zero.mp hax with rfl | rfl <;> rcases mul_eq_zero.mp hby with rfl | rfl <;>
        simp_all⟩,
    fun _ _ _ _ _ ↦ by dsimp only; split_ifs <;> linarith, by norm_num, hsub,
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
      dsimp only; rw [hsub x hx, csSup_singleton]), Set.ext fun w ↦ ?_⟩
  rw [mem_concaveSubdiffIci_iff]; simp only [mem_empty_iff_false, iff_false, not_and, not_forall]
  refine fun _ ↦ ⟨1 / (max w 0 + 1), by positivity, ?_⟩
  have hy : 0 < 1 / (max w 0 + 1) := by positivity
  simp only [lt_irrefl, ↓reduceIte, hy, sub_zero, zero_add, not_le]
  exact ((mul_one_div w _).trans_le (div_le_div_of_nonneg_right (le_max_left w 0)
    (by positivity))).trans_lt ((div_lt_one (by positivity)).mpr (by linarith))

/-- Canonical bounded superdifferential at $0$ equals $\{\kappa\}$. -/
theorem regSubdiff_zero {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    regSubdiff ρ 0 = {regKappa ρ} := Set.ext fun _ ↦ by
  rw [mem_regSubdiff_iff, concaveSubdiffIci_zero hρ, mem_Ici, mem_singleton_iff]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Supremum of `regSubdiff ρ 0` equals $\kappa$. -/
theorem sSup_regSubdiff_zero {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    sSup (regSubdiff ρ 0) = regKappa ρ := by rw [regSubdiff_zero hρ, csSup_singleton]

/-- For $x > 0$, `regSubdiff ρ x = concaveSubdiffIci ρ x`. -/
theorem regSubdiff_eq_concaveSubdiffIci_of_pos {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {x : ℝ}
    (hx : 0 < x) : regSubdiff ρ x = concaveSubdiffIci ρ x := Set.ext fun _ ↦
  mem_regSubdiff_iff.trans
    ⟨And.left, fun h ↦ ⟨h, le_regKappa_of_pos_of_mem_concaveSubdiffIci hρ hx h⟩⟩

/-- Nonemptiness of `regSubdiff ρ x` for every $x \ge 0$. -/
theorem regSubdiff_nonempty {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {x : ℝ} (hx : 0 ≤ x) :
    (regSubdiff ρ x).Nonempty := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact (regSubdiff_zero hρ).symm ▸ singleton_nonempty _
  · exact (regSubdiff_eq_concaveSubdiffIci_of_pos hρ hxpos).symm ▸
      concaveSubdiffIci_nonempty_of_pos (hρ_conc hρ) hxpos

/-- Every $w \in \mathrm{regSubdiff}\,\rho(x)$ belongs to $\bar{J}$. -/
theorem mem_regInvSlopeBarDom_of_mem_regSubdiff {ρ : ℝ → ℝ} {x w : ℝ} (hw : w ∈ regSubdiff ρ x) :
    w ∈ regInvSlopeBarDom ρ :=
  mem_regInvSlopeBarDom_iff.mpr ⟨mk_dom (sub_x0 (mem_regSubdiff_iff.mp hw).1)
    (mem_regSubdiff_iff.mp hw).1, (mem_regSubdiff_iff.mp hw).2⟩

private lemma convex_sub_fiber {ρ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) ρ) (w : ℝ) :
    Convex ℝ {x : ℝ | w ∈ ∂₊ ρ x} := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
  rw [mem_ofPred_eq, mem_concaveSubdiffIci_iff] at hx₁ hx₂ ⊢; simp only [smul_eq_mul]
  refine ⟨by nlinarith [hx₁.1, hx₂.1], fun y hy ↦ ?_⟩
  have hmid := hconc.2 hx₁.1 hx₂.1 ha hb hab; simp only [smul_eq_mul] at hmid
  have hy1 : a * ρ y + b * ρ y = ρ y := by linear_combination ρ y * hab
  have hw1 : a * (w * (y - x₁)) + b * (w * (y - x₂)) = w * (y - (a * x₁ + b * x₂)) := by
    linear_combination w * y * hab
  linarith [mul_le_mul_of_nonneg_left (hx₁.2 y hy) ha, mul_le_mul_of_nonneg_left (hx₂.2 y hy) hb]

private lemma exists_le_mem_sub_of_le {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {x₁ t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ ∂₊ ρ x₁) (hle : t₁ ≤ t₂) : ∃ x₂ ∈ Icc 0 x₁, t₂ ∈ ∂₊ ρ x₂ := by
  have hcont : ContinuousOn (fun y ↦ ρ y - t₂ * y) (Icc 0 x₁) :=
    ((continuousOn_of_isConcaveRegularizer hρ).mono Icc_subset_Ici_self).sub
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (sub_x0 ht₁)) hcont
  refine ⟨x₂, hx₂, mk_sub hx₂.1 fun y hy ↦ ?_⟩; by_cases hyx : y ≤ x₁
  · linarith [isMaxOn_iff.mp hmax y ⟨hy, hyx⟩]
  · linarith [isMaxOn_iff.mp hmax x₁ ⟨sub_x0 ht₁, le_rfl⟩, sub_le ht₁ hy,
      mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ y - x₁)]

/-- Inclusion $[\kappa, \infty) \subseteq J$. -/
theorem Ici_regKappa_subset_regInvSlopeDom {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    Ici (regKappa ρ) ⊆ regInvSlopeDom ρ := fun _ ht ↦
  mk_dom le_rfl (by rwa [concaveSubdiffIci_zero hρ])

/-- Upward-closedness of $J$: if $t_1 \in J$ and $t_1 \le t_2$, then $t_2 \in J$. -/
theorem regInvSlopeDom_upward {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ regInvSlopeDom ρ) (hle : t₁ ≤ t₂) : t₂ ∈ regInvSlopeDom ρ := by
  rcases mem_regInvSlopeDom_iff.mp ht₁ with ⟨_, _, hx₁⟩
  obtain ⟨x₂, hx₂, hmem⟩ := exists_le_mem_sub_of_le hρ hx₁ hle; exact mk_dom hx₂.1 hmem

private lemma bddBelow_J {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) : BddBelow (J_ ρ) :=
  ⟨0, fun _ ht ↦ by
    rcases mem_regInvSlopeDom_iff.mp ht with ⟨_, _, hx⟩
    exact nonneg_of_mem_concaveSubdiffIci (hρ_mono hρ) hx⟩

/-- Nonnegativity $\beta \ge 0$. -/
theorem regBeta_nonneg {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) : 0 ≤ regBeta ρ :=
  regBeta_def ρ ▸ le_csInf ⟨κ_ ρ, Ici_regKappa_subset_regInvSlopeDom hρ le_rfl⟩ fun _ ht ↦ by
    rcases mem_regInvSlopeDom_iff.mp ht with ⟨_, _, hx⟩
    exact nonneg_of_mem_concaveSubdiffIci (hρ_mono hρ) hx

/-- Ordering $\beta \le \kappa$. -/
theorem regBeta_le_regKappa {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    regBeta ρ ≤ regKappa ρ :=
  regBeta_def ρ ▸ csInf_le (bddBelow_J hρ) (Ici_regKappa_subset_regInvSlopeDom hρ le_rfl)

/-- Inclusion $(\beta, \infty) \subseteq J$. -/
theorem Ioi_regBeta_subset_regInvSlopeDom {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    Ioi (regBeta ρ) ⊆ regInvSlopeDom ρ := fun _ ht ↦ by
  rw [mem_Ioi, regBeta_def] at ht
  obtain ⟨t₁, ht₁, hlt⟩ := (csInf_lt_iff (bddBelow_J hρ)
    ⟨κ_ ρ, Ici_regKappa_subset_regInvSlopeDom hρ le_rfl⟩).mp ht
  exact regInvSlopeDom_upward hρ ht₁ hlt.le

/-- Inclusion $J \subseteq [\beta, \infty)$. -/
theorem regInvSlopeDom_subset_Ici_regBeta {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    regInvSlopeDom ρ ⊆ Ici (regBeta ρ) := fun _ ht ↦ regBeta_def ρ ▸ csInf_le (bddBelow_J hρ) ht

/-- Convexity of the inverse-slope domain $J$. -/
theorem convex_regInvSlopeDom {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    Convex ℝ (regInvSlopeDom ρ) := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
  simp only [smul_eq_mul]; rcases le_total t₁ t₂ with hle | hle
  · have : a * t₁ + b * t₂ - t₁ = b * (t₂ - t₁) := by linear_combination t₁ * hab
    exact regInvSlopeDom_upward hρ ht₁ (by linarith [mul_nonneg hb (sub_nonneg.mpr hle)])
  · have : a * t₁ + b * t₂ - t₂ = a * (t₁ - t₂) := by linear_combination t₂ * hab
    exact regInvSlopeDom_upward hρ ht₂ (by linarith [mul_nonneg ha (sub_nonneg.mpr hle)])

/-- Convexity of the truncated dual domain $\bar{J}$. -/
theorem convex_regInvSlopeBarDom {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    Convex ℝ (regInvSlopeBarDom ρ) := by
  have heq : J̄_ ρ = J_ ρ ∩ Iic (κ_ ρ) := by ext; simp [mem_regInvSlopeBarDom_iff]
  exact heq ▸ (convex_regInvSlopeDom hρ).inter (convex_Iic _)

/-- Nonnegativity $q(t) \ge 0$ of the inverse slope on $J$. -/
theorem regInvSlope_nonneg {ρ : ℝ → ℝ} {t : ℝ} (ht : t ∈ regInvSlopeDom ρ) :
    0 ≤ regInvSlope ρ t :=
  regInvSlope_def ρ t ▸ le_csInf (mem_regInvSlopeDom_iff.mp ht) fun _ hx ↦ hx.1

/-- Attainment $t \in \partial \rho(q(t))$ for every $t \in J$. -/
theorem mem_concaveSubdiffIci_regInvSlope {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {t : ℝ}
    (ht : t ∈ regInvSlopeDom ρ) : t ∈ concaveSubdiffIci ρ (regInvSlope ρ t) := by
  have hq0 : 0 ≤ q_ ρ t := regInvSlope_nonneg ht
  have hbddS : BddBelow {x : ℝ | 0 ≤ x ∧ t ∈ ∂₊ ρ x} := ⟨0, fun _ h ↦ h.1⟩
  refine mk_sub hq0 fun y hy ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcw : ContinuousWithinAt (fun z ↦ ρ z + t * (y - z)) (Ici 0) (q_ ρ t) :=
    (continuousOn_of_isConcaveRegularizer hρ _ hq0).add
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id))
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcw ε hε
  obtain ⟨x, ⟨hx0, hxt⟩, hxd⟩ := (csInf_lt_iff hbddS (mem_regInvSlopeDom_iff.mp ht)).mp
    (lt_add_of_pos_right (sInf {x | 0 ≤ x ∧ t ∈ ∂₊ ρ x}) hδ)
  rw [← regInvSlope_def] at hxd
  have hqle : q_ ρ t ≤ x := regInvSlope_def ρ t ▸ csInf_le hbddS ⟨hx0, hxt⟩
  have hdist : dist x (q_ ρ t) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqle)]; linarith
  have hc : |(ρ x + t * (y - x)) - (ρ (q_ ρ t) + t * (y - q_ ρ t))| < ε := by
    simpa [Real.dist_eq] using hclose hx0 hdist
  linarith [sub_le hxt hy, (abs_lt.mp hc).1, (abs_lt.mp hc).2]

/-- Minimality $q(t) \le x$ whenever $t \in \partial \rho(x)$. -/
theorem regInvSlope_le_of_mem_concaveSubdiffIci {ρ : ℝ → ℝ} {t x : ℝ}
    (ht : t ∈ concaveSubdiffIci ρ x) : regInvSlope ρ t ≤ x :=
  regInvSlope_def ρ t ▸ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨sub_x0 ht, ht⟩

/-- Vanishing $q(t) = 0$ for all $t \ge \kappa$. -/
theorem regInvSlope_eq_zero_of_ge {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {t : ℝ}
    (ht : regKappa ρ ≤ t) : regInvSlope ρ t = 0 :=
  le_antisymm (regInvSlope_le_of_mem_concaveSubdiffIci (by rwa [concaveSubdiffIci_zero hρ]))
    (regInvSlope_nonneg (Ici_regKappa_subset_regInvSlopeDom hρ ht))

/-- Strict positivity $q(t) > 0$ for $t \in J$ with $t < \kappa$. -/
theorem regInvSlope_pos_of_lt {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {t : ℝ}
    (ht : t ∈ regInvSlopeDom ρ) (hlt : t < regKappa ρ) : 0 < regInvSlope ρ t := by
  refine lt_of_le_of_ne (regInvSlope_nonneg ht) fun h0 ↦ ?_
  have hmem := mem_concaveSubdiffIci_regInvSlope hρ ht
  rw [← h0, concaveSubdiffIci_zero hρ, mem_Ici] at hmem; linarith

/-- Antitonicity of the generalized inverse slope $q$ on $J$. -/
theorem antitoneOn_regInvSlope {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    AntitoneOn (regInvSlope ρ) (regInvSlopeDom ρ) := fun _ ht₁ _ _ hle ↦ by
  obtain ⟨x₂, hx₂, hmem⟩ := exists_le_mem_sub_of_le hρ
    (mem_concaveSubdiffIci_regInvSlope hρ ht₁) hle
  exact (regInvSlope_le_of_mem_concaveSubdiffIci hmem).trans hx₂.2

private lemma mem_sub_of_tendsto_q {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {s : Set ℝ} {w L : ℝ}
    [(𝓝[s] w).NeBot] (hL0 : 0 ≤ L) (htend : Tendsto (q_ ρ) (𝓝[s] w) (𝓝 L))
    (hdom : ∀ᶠ t in 𝓝[s] w, t ∈ J_ ρ) : w ∈ ∂₊ ρ L :=
  mk_sub hL0 fun y hy ↦ by
    have hqt : Tendsto (q_ ρ) (𝓝[s] w) (𝓝[Ici 0] L) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, hdom.mono fun _ ht ↦ regInvSlope_nonneg ht⟩
    exact ge_of_tendsto (((continuousOn_of_isConcaveRegularizer hρ L hL0).tendsto.comp hqt).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        ((tendsto_const_nhds (x := y)).sub htend)))
      (hdom.mono fun _ ht ↦ sub_le (mem_concaveSubdiffIci_regInvSlope hρ ht) hy)

/-- Right-continuity of the generalized inverse slope $q$ at every $w \in J$. -/
theorem tendsto_regInvSlope_nhdsGT {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w : ℝ}
    (hw : w ∈ regInvSlopeDom ρ) : Tendsto (regInvSlope ρ) (𝓝[>] w) (𝓝 (regInvSlope ρ w)) := by
  have hsub : Ioi w ⊆ J_ ρ := fun _ ht ↦ regInvSlopeDom_upward hρ hw ht.le
  have hub : ∀ z ∈ q_ ρ '' Ioi w, z ≤ q_ ρ w :=
    forall_mem_image.mpr fun _ ht ↦ antitoneOn_regInvSlope hρ hw (hsub ht) ht.le
  have htend := ((antitoneOn_regInvSlope hρ).mono hsub).tendsto_nhdsGT ⟨q_ ρ w, hub⟩
  have hL0 : 0 ≤ sSup (q_ ρ '' Ioi w) := (regInvSlope_nonneg (hsub (lt_add_one w))).trans
    (le_csSup ⟨q_ ρ w, hub⟩ (mem_image_of_mem _ (lt_add_one w)))
  rwa [le_antisymm (csSup_le (.image _ nonempty_Ioi) hub)
    (regInvSlope_le_of_mem_concaveSubdiffIci (mem_sub_of_tendsto_q hρ hL0 htend
      (eventually_nhdsWithin_of_forall fun _ ht ↦ hsub ht)))] at htend

private lemma exists_leftLimit_q {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) (u₀ w : ℝ)
    (hu₀ : u₀ ∈ J_ ρ) (huw : u₀ < w) :
    ∃ L, q_ ρ w ≤ L ∧ w ∈ ∂₊ ρ L ∧ Tendsto (q_ ρ) (𝓝[<] w) (𝓝 L) := by
  have hsub : Ioo u₀ w ⊆ J_ ρ := fun _ ht ↦ regInvSlopeDom_upward hρ hu₀ ht.1.le
  have hwJ : w ∈ J_ ρ := regInvSlopeDom_upward hρ hu₀ huw.le
  have hlb : ∀ z ∈ q_ ρ '' Ioo u₀ w, q_ ρ w ≤ z :=
    forall_mem_image.mpr fun _ ht ↦ antitoneOn_regInvSlope hρ (hsub ht) hwJ ht.2.le
  have htend := ((antitoneOn_regInvSlope hρ).mono hsub).tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.mpr huw) ⟨q_ ρ w, hlb⟩
  have hqwL := le_csInf (.image _ (nonempty_Ioo.mpr huw)) hlb
  exact ⟨_, hqwL, mem_sub_of_tendsto_q hρ ((regInvSlope_nonneg hwJ).trans hqwL) htend
    (Eventually.mono (Ioo_mem_nhdsLT huw) fun _ ht ↦ hsub ht), htend⟩

/-- Interval integrability of $q$ across any two points in $J$. -/
theorem intervalIntegrable_regInvSlope {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {a b : ℝ}
    (ha : a ∈ regInvSlopeDom ρ) (hb : b ∈ regInvSlopeDom ρ) :
    IntervalIntegrable (regInvSlope ρ) volume a b := by
  have hmin : min a b ∈ J_ ρ := by rcases min_choice a b with h | h <;> simp [h, ha, hb]
  exact ((antitoneOn_regInvSlope hρ).mono fun _ ht ↦
    regInvSlopeDom_upward hρ hmin (by rw [uIcc] at ht; exact ht.1)).intervalIntegrable

private lemma int_q_bounds {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {a b : ℝ} (ha : a ∈ J_ ρ)
    (hab : a ≤ b) : (b - a) * q_ ρ b ≤ ∫ t in a..b, q_ ρ t ∧
      ∫ t in a..b, q_ ρ t ≤ (b - a) * q_ ρ a := by
  have hb : b ∈ J_ ρ := regInvSlopeDom_upward hρ ha hab
  exact ⟨by simpa using (intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_regInvSlope hρ ha hb)
      fun _ ht ↦ antitoneOn_regInvSlope hρ (regInvSlopeDom_upward hρ ha ht.1) hb ht.2),
    by simpa using (intervalIntegral.integral_mono_on hab
      (intervalIntegrable_regInvSlope hρ ha hb) intervalIntegrable_const
      fun _ ht ↦ antitoneOn_regInvSlope hρ ha (regInvSlopeDom_upward hρ ha ht.1) ht.1)⟩

/-! ### Section 2: Lemma 1 — Monotonicity, Convexity, and Smoothness of $g(w)$ -/

private lemma g_sub {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ J_ ρ)
    (hw₂ : w₂ ∈ J_ ρ) : g_ ρ w₂ - g_ ρ w₁ = -∫ t in w₁..w₂, q_ ρ t := by
  rw [dualPenaltyScalar_def, dualPenaltyScalar_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_regInvSlope hρ hw₁ hw₂)
    (intervalIntegrable_regInvSlope hρ hw₂ (Ici_regKappa_subset_regInvSlopeDom hρ le_rfl))]

private lemma g_tan_le {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w u : ℝ} (hw : w ∈ J_ ρ)
    (hu : u ∈ J_ ρ) : g_ ρ w - q_ ρ w * (u - w) ≤ g_ ρ u := by
  have hdiff := g_sub hρ hw hu; rcases le_total w u with hwu | huw
  · linarith [(int_q_bounds hρ hw hwu).2]
  · linarith [(int_q_bounds hρ hu huw).1,
      intervalIntegral.integral_symm w u (f := q_ ρ) (μ := volume)]

/-- Vanishing $g(w) = 0$ of the scalar dual penalty for $w \ge \kappa$. -/
theorem dualPenaltyScalar_eq_zero_of_ge {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w : ℝ}
    (hw : regKappa ρ ≤ w) : dualPenaltyScalar ρ w = 0 := by
  rw [dualPenaltyScalar_def, intervalIntegral.integral_congr fun t ht ↦
    regInvSlope_eq_zero_of_ge hρ (by rw [uIcc_comm, uIcc_of_le hw] at ht; exact ht.1),
    intervalIntegral.integral_zero]

/-- Nonnegativity $g(w) \ge 0$ of the scalar dual penalty on $J$. -/
theorem dualPenaltyScalar_nonneg {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w : ℝ}
    (hw : w ∈ regInvSlopeDom ρ) : 0 ≤ dualPenaltyScalar ρ w := by
  rcases le_total (κ_ ρ) w with hge | hle
  · simp [dualPenaltyScalar_eq_zero_of_ge hρ hge]
  · exact dualPenaltyScalar_def ρ w ▸ intervalIntegral.integral_nonneg hle fun _ ht ↦
      regInvSlope_nonneg (regInvSlopeDom_upward hρ hw ht.1)

/-- Strict positivity $g(w) > 0$ for $w \in J$ with $w < \kappa$. -/
theorem dualPenaltyScalar_pos_of_lt {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w : ℝ}
    (hw : w ∈ regInvSlopeDom ρ) (hlt : w < regKappa ρ) : 0 < dualPenaltyScalar ρ w := by
  set m := (w + κ_ ρ) / 2; have hwm : w < m := by dsimp [m]; linarith
  have hmκ : m < κ_ ρ := by dsimp [m]; linarith
  have hmJ : m ∈ J_ ρ := regInvSlopeDom_upward hρ hw hwm.le
  have hκJ : κ_ ρ ∈ J_ ρ := Ici_regKappa_subset_regInvSlopeDom hρ le_rfl
  rw [dualPenaltyScalar_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_regInvSlope hρ hw hmJ) (intervalIntegrable_regInvSlope hρ hmJ hκJ)]
  linarith [(int_q_bounds hρ hw hwm.le).1, (int_q_bounds hρ hmJ hmκ.le).1,
    mul_nonneg (sub_nonneg.mpr hmκ.le) (regInvSlope_nonneg hκJ),
    mul_pos (sub_pos.mpr hwm) (regInvSlope_pos_of_lt hρ hmJ hmκ)]

/-- Monotone decreasing property of $g(w)$ on $J$. -/
theorem antitoneOn_dualPenaltyScalar {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    AntitoneOn (dualPenaltyScalar ρ) (regInvSlopeDom ρ) := fun w₁ hw₁ w₂ hw₂ hle ↦ by
  linarith [g_sub hρ hw₁ hw₂, (int_q_bounds hρ hw₁ hle).1,
    mul_nonneg (sub_nonneg.mpr hle) (regInvSlope_nonneg hw₂)]

/-- Convexity of the scalar dual penalty $g(w)$ on $J$. -/
theorem convexOn_dualPenaltyScalar {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    ConvexOn ℝ (regInvSlopeDom ρ) (dualPenaltyScalar ρ) :=
  ⟨convex_regInvSlopeDom hρ, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    simp only [smul_eq_mul]; set w := a * w₁ + b * w₂
    have hw : w ∈ J_ ρ := (convex_regInvSlopeDom hρ) hw₁ hw₂ ha hb hab
    have hgw : a * g_ ρ w + b * g_ ρ w = g_ ρ w := by linear_combination g_ ρ w * hab
    linarith [mul_le_mul_of_nonneg_left (g_tan_le hρ hw hw₁) ha,
      mul_le_mul_of_nonneg_left (g_tan_le hρ hw hw₂) hb,
      combo_sub (x₁ := w₁) (x₂ := w₂) (c := q_ ρ w) hab]⟩

/-- Under Assumption 3, `regSubdiff ρ x = {derivWithin ρ (Ici 0) x}` for every $x \ge 0$. -/
theorem regSubdiff_eq_singleton_derivWithin {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) {x : ℝ} (hx : 0 ≤ x) :
    regSubdiff ρ x = {derivWithin ρ (Ici 0) x} := by
  have hfd := (isDiffConcaveRegularizer_iff.mp hdiff) x hx
  have hd_mem : derivWithin ρ (Ici 0) x ∈ ∂₊ ρ x := mk_sub hx fun y hy ↦ by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hsl := (hρ_conc hρ).derivWithin_le_slope hy hx hyx hfd
      rw [slope_def_field] at hsl; linarith [(le_div_iff₀ (sub_pos.mpr hyx)).mp hsl]
    · simp
    · have hsl := (hρ_conc hρ).slope_le_derivWithin hx hy hxy hfd
      rw [slope_def_field] at hsl; linarith [(div_le_iff₀ (sub_pos.mpr hxy)).mp hsl]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hκle : κ_ ρ ≤ derivWithin ρ (Ici 0) 0 := by
      rwa [concaveSubdiffIci_zero hρ, mem_Ici] at hd_mem
    have hgt : Tendsto (slope ρ 0) (𝓝[>] 0) (𝓝 (derivWithin ρ (Ici 0) 0)) := by
      simpa [sdiff_eq_left.mpr (disjoint_singleton_right.mpr (notMem_Ioi.mpr le_rfl))] using
        hasDerivWithinAt_iff_tendsto_slope.mp (hfd.hasDerivWithinAt.mono Ioi_subset_Ici_self)
    have hleκ : derivWithin ρ (Ici 0) 0 ≤ κ_ ρ := le_of_tendsto hgt
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by
        rw [slope_def_field]
        exact (div_le_iff₀ (sub_pos.mpr hy)).mpr (by linarith [sub_le (κ_mem_zero hρ) hy.le]))
    rw [regSubdiff_zero hρ, le_antisymm hκle hleκ]
  · rw [regSubdiff_eq_concaveSubdiffIci_of_pos hρ hxpos]
    refine Set.ext fun w ↦ ⟨fun hw ↦ mem_singleton_iff.mpr ?_, fun h ↦ h ▸ hd_mem⟩
    have hda : DifferentiableAt ℝ ρ x := hfd.differentiableAt (Ici_mem_nhds hxpos)
    have hmax : IsLocalMax (fun y ↦ ρ y - w * y) x :=
      Eventually.mono (Ici_mem_nhds hxpos) fun y hy ↦ by dsimp; linarith [sub_le hw hy]
    linarith [hmax.hasDerivAt_eq_zero (hda.hasDerivAt.sub ((hasDerivAt_id x).const_mul w)),
      derivWithin_of_mem_nhds (Ici_mem_nhds hxpos) (f := ρ)]

/-- Under Assumption 3, $q$ is strictly decreasing on $\bar{J}$. -/
theorem strictAntiOn_regInvSlope_of_diff {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) :
    StrictAntiOn (regInvSlope ρ) (regInvSlopeBarDom ρ) := fun w₁ hw₁ w₂ hw₂ hlt ↦ by
  rcases mem_regInvSlopeBarDom_iff.mp hw₁ with ⟨hw₁J, _⟩
  rcases mem_regInvSlopeBarDom_iff.mp hw₂ with ⟨hw₂J, hw₂κ⟩
  refine lt_of_le_of_ne (antitoneOn_regInvSlope hρ hw₁J hw₂J hlt.le) fun heq ↦ ?_
  have hxpos : 0 < q_ ρ w₁ := regInvSlope_pos_of_lt hρ hw₁J (hlt.trans_le hw₂κ)
  have hm₁ : w₁ ∈ ∂₀ ρ (q_ ρ w₁) := by
    rw [regSubdiff_eq_concaveSubdiffIci_of_pos hρ hxpos]
    exact mem_concaveSubdiffIci_regInvSlope hρ hw₁J
  have hm₂ : w₂ ∈ ∂₀ ρ (q_ ρ w₁) := by
    rw [regSubdiff_eq_concaveSubdiffIci_of_pos hρ hxpos, ← heq]
    exact mem_concaveSubdiffIci_regInvSlope hρ hw₂J
  rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hxpos.le, mem_singleton_iff] at hm₁ hm₂
  linarith

/-- Under Assumption 3, the scalar dual penalty $g$ is strictly convex on $\bar{J}$. -/
theorem strictConvexOn_dualPenaltyScalar_of_diff {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) :
    StrictConvexOn ℝ (regInvSlopeBarDom ρ) (dualPenaltyScalar ρ) := by
  have htan : ∀ w ∈ J̄_ ρ, ∀ u ∈ J̄_ ρ, w ≠ u → g_ ρ w - q_ ρ w * (u - w) < g_ ρ u :=
    fun w hw u hu hne ↦ by
      rcases mem_regInvSlopeBarDom_iff.mp hw with ⟨hwJ, _⟩
      rcases mem_regInvSlopeBarDom_iff.mp hu with ⟨huJ, _⟩
      set m := (w + u) / 2
      have hm : m ∈ J̄_ ρ := by
        convert (convex_regInvSlopeBarDom hρ) hw hu (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
        simp [m, smul_eq_mul]; ring
      have hmJ := (mem_regInvSlopeBarDom_iff.mp hm).1; have hmu := g_tan_le hρ hmJ huJ
      rcases lt_or_gt_of_ne hne with hwu | huw
      · have hwm : w < m := by dsimp [m]; linarith
        nlinarith [strictAntiOn_regInvSlope_of_diff hρ hdiff hw hm hwm, g_sub hρ hwJ hmJ,
          (int_q_bounds hρ hwJ hwm.le).2, show u - m = m - w by dsimp [m]; ring]
      · have hmw : m < w := by dsimp [m]; linarith
        nlinarith [strictAntiOn_regInvSlope_of_diff hρ hdiff hm hw hmw, g_sub hρ hmJ hwJ,
          (int_q_bounds hρ hmJ hmw.le).1, show m - u = w - m by dsimp [m]; ring]
  refine ⟨convex_regInvSlopeBarDom hρ, fun w₁ hw₁ w₂ hw₂ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set w := a * w₁ + b * w₂
  have hw : w ∈ J̄_ ρ := (convex_regInvSlopeBarDom hρ) hw₁ hw₂ ha.le hb.le hab
  have hne₁ : w ≠ w₁ := fun h ↦ hne (sub_eq_zero.mp
    ((mul_eq_zero.mp (by dsimp [w] at h; linear_combination w₁ * hab - h)).resolve_left hb.ne'))
  have hne₂ : w ≠ w₂ := fun h ↦ hne (sub_eq_zero.mp
    ((mul_eq_zero.mp (by dsimp [w] at h; linear_combination h - w₂ * hab)).resolve_left ha.ne'))
  have hgw : a * g_ ρ w + b * g_ ρ w = g_ ρ w := by linear_combination g_ ρ w * hab
  linarith [mul_lt_mul_of_pos_left (htan w hw w₁ hw₁ hne₁) ha,
    mul_lt_mul_of_pos_left (htan w hw w₂ hw₂ hne₂) hb,
    combo_sub (x₁ := w₁) (x₂ := w₂) (c := q_ ρ w) hab]

private lemma sub_lt_of_strict {ρ : ℝ → ℝ} (hstrict : IsStrictConcaveRegularizer ρ)
    {x₁ x₂ w₁ w₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) (hw₁ : w₁ ∈ ∂₊ ρ x₁) (hw₂ : w₂ ∈ ∂₊ ρ x₂) :
    w₂ < w₁ := by
  set m := (x₁ + x₂) / 2; have hxm₁ : x₁ < m := by dsimp [m]; linarith
  have hxm₂ : m < x₂ := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  exact ((le_div_iff₀ (sub_pos.mpr hxm₂)).mpr (by linarith [sub_le hw₂ hm0])).trans_lt
    (((isStrictConcaveRegularizer_iff.mp hstrict).slope_anti_adjacent hx₁ (hx₁.trans hx.le)
      hxm₁ hxm₂).trans_le ((div_le_iff₀ (sub_pos.mpr hxm₁)).mpr (by linarith [sub_le hw₁ hm0])))

/-- Under Assumption 2, $\rho$ is strictly increasing and $0 \notin \partial \rho(x)$. -/
theorem strictMonoOn_of_isStrictConcaveRegularizer {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) :
    StrictMonoOn ρ (Ici 0) ∧ ∀ x : ℝ, 0 ≤ x → 0 ∉ concaveSubdiffIci ρ x := by
  have hsm : StrictMonoOn ρ (Ici 0) := fun x₁ hx₁ x₂ hx₂ hx ↦ by
    rw [mem_Ici] at hx₁ hx₂; refine lt_of_le_of_ne (hρ_mono hρ hx₁ hx₂ hx.le) fun heq ↦ ?_
    have hlt := (isStrictConcaveRegularizer_iff.mp hstrict).slope_anti_adjacent
      hx₁ (by linarith : (0 : ℝ) ≤ x₂ + 1) hx (lt_add_one x₂)
    rw [heq, sub_self, zero_div] at hlt
    linarith [hρ_mono hρ hx₂ (by linarith : (0 : ℝ) ≤ x₂ + 1) (by linarith),
      (div_lt_iff₀ (by linarith : (0 : ℝ) < (x₂ + 1) - x₂)).mp hlt]
  exact ⟨hsm, fun x hx h0 ↦ by
    have hle := sub_le h0 (by linarith : (0 : ℝ) ≤ x + 1); simp only [zero_mul, add_zero] at hle
    linarith [hsm hx (by linarith : (0 : ℝ) ≤ x + 1) (lt_add_one x)]⟩

private lemma eq_q_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) {x t : ℝ} (ht : t ∈ ∂₊ ρ x) : x = q_ ρ t := by
  have htJ : t ∈ J_ ρ := mk_dom (sub_x0 ht) ht
  have hqt := mem_concaveSubdiffIci_regInvSlope hρ htJ
  rcases lt_trichotomy x (q_ ρ t) with hlt | heq | hgt
  · exact absurd (sub_lt_of_strict hstrict (sub_x0 ht) hlt ht hqt) (lt_irrefl t)
  · exact heq
  · exact absurd (sub_lt_of_strict hstrict (regInvSlope_nonneg htJ) hgt hqt ht) (lt_irrefl t)

/-- Under Assumption 2, $J = (\beta, \infty)$ is open and $q$ is continuous on $J$. -/
theorem isOpen_regInvSlopeDom_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) :
    regInvSlopeDom ρ = Ioi (regBeta ρ) ∧ IsOpen (regInvSlopeDom ρ) ∧
      ContinuousOn (regInvSlope ρ) (regInvSlopeDom ρ) := by
  have hdom : J_ ρ = Ioi (β_ ρ) := Subset.antisymm (fun w hw ↦
    lt_of_le_of_ne (regInvSlopeDom_subset_Ici_regBeta hρ hw) fun hβ ↦ by
      rw [← hβ] at hw; rcases mem_regInvSlopeDom_iff.mp hw with ⟨x, hx0, hxβ⟩
      obtain ⟨w', hw'⟩ := concaveSubdiffIci_nonempty_of_pos (hρ_conc hρ) (by linarith : 0 < x + 1)
      linarith [mem_Ici.mp (regInvSlopeDom_subset_Ici_regBeta hρ (mk_dom (by linarith) hw')),
        sub_lt_of_strict hstrict hx0 (lt_add_one x) hxβ hw'])
    (Ioi_regBeta_subset_regInvSlopeDom hρ)
  refine ⟨hdom, hdom ▸ isOpen_Ioi, fun w hw ↦ ContinuousAt.continuousWithinAt ?_⟩
  rw [continuousAt_iff_continuous_left'_right']
  have hw' : β_ ρ < w := by rwa [hdom, mem_Ioi] at hw
  have hu₀J : (β_ ρ + w) / 2 ∈ J_ ρ := by rw [hdom, mem_Ioi]; linarith
  obtain ⟨L, _, hwL, htend⟩ := exists_leftLimit_q hρ _ w hu₀J (by linarith)
  exact ⟨by rwa [ContinuousWithinAt, ← eq_q_of_strict hρ hstrict hwL],
    tendsto_regInvSlope_nhdsGT hρ hw⟩

/-- Under Assumption 2, $g$ has derivative $-q(w)$ at every $w \in J$. -/
theorem hasDerivAt_dualPenaltyScalar_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) {w : ℝ} (hw : w ∈ regInvSlopeDom ρ) :
    HasDerivAt (dualPenaltyScalar ρ) (-regInvSlope ρ w) w := by
  obtain ⟨_, hopen, hcont⟩ := isOpen_regInvSlopeDom_of_strict hρ hstrict
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_regInvSlope hρ (Ici_regKappa_subset_regInvSlopeDom hρ le_rfl) hw)
    (hcont.stronglyMeasurableAtFilter hopen w hw) (hcont.continuousAt (hopen.mem_nhds hw))
  have heq : g_ ρ = fun u ↦ -∫ t in (κ_ ρ)..u, q_ ρ t := by
    ext u; rw [dualPenaltyScalar_def, intervalIntegral.integral_symm]
  exact heq ▸ hftc.neg

/-- Under Assumption 2, $g$ is differentiable at every $w \in J$. -/
theorem differentiableAt_dualPenaltyScalar_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) {w : ℝ} (hw : w ∈ regInvSlopeDom ρ) :
    DifferentiableAt ℝ (dualPenaltyScalar ρ) w :=
  (hasDerivAt_dualPenaltyScalar_of_strict hρ hstrict hw).differentiableAt

/-- Under Assumptions 1 and 2, the scalar dual penalty $g$ is $C^1$ on the open domain $J$. -/
theorem contDiffOn_dualPenaltyScalar_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) :
    ContDiffOn ℝ 1 (dualPenaltyScalar ρ) (regInvSlopeDom ρ) := by
  obtain ⟨_, hopen, hcont⟩ := isOpen_regInvSlopeDom_of_strict hρ hstrict
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
  exact ⟨fun w hw ↦ (differentiableAt_dualPenaltyScalar_of_strict hρ hstrict
    hw).differentiableWithinAt, by simp, contDiffOn_zero.mpr (hcont.neg.congr fun w hw ↦
    (hasDerivAt_dualPenaltyScalar_of_strict hρ hstrict hw).deriv)⟩

/-! ### Section 2: Lemma 2 — Subdifferential Duality and Fenchel--Young Identity -/

/-- Characterization $\partial_J g(w) = \{-x : x \ge 0,\; w \in \partial \rho(x)\}$ on $J$. -/
theorem convexSubdiffOn_dualPenaltyScalar_eq {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {w : ℝ}
    (hw : w ∈ regInvSlopeDom ρ) :
    convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) w =
      {ξ : ℝ | ∃ x : ℝ, 0 ≤ x ∧ w ∈ concaveSubdiffIci ρ x ∧ ξ = -x} := by
  ext ξ; rw [mem_convexSubdiffOn_iff, mem_ofPred_eq]; refine ⟨fun ⟨_, hsub⟩ ↦ ?_, ?_⟩
  · set x := -ξ; have hξ : ξ = -x := by simp [x]
    have hright : ∀ t ∈ Ioi w, q_ ρ t ≤ x := fun t ht ↦ by
      have htJ := regInvSlopeDom_upward hρ hw ht.le
      have h1 : (-x) * (t - w) ≤ g_ ρ t - g_ ρ w := by linarith [hsub t htJ, hξ]
      rw [g_sub hρ hw htJ] at h1
      exact le_of_mul_le_mul_left (by nlinarith [(int_q_bounds hρ hw ht.le).1]) (sub_pos.mpr ht)
    have hx0 : 0 ≤ x := (regInvSlope_nonneg (regInvSlopeDom_upward hρ hw (lt_add_one w).le)).trans
      (hright (w + 1) (lt_add_one w))
    have hqwx : q_ ρ w ≤ x := le_of_tendsto (tendsto_regInvSlope_nhdsGT hρ hw)
      (eventually_nhdsWithin_of_forall fun t ht ↦ hright t ht)
    refine ⟨x, hx0, ?_, hξ⟩; by_cases hleft : ∃ u₀ ∈ J_ ρ, u₀ < w
    · obtain ⟨u₀, hu₀J, hu₀w⟩ := hleft
      obtain ⟨L, _, hwL, htendL⟩ := exists_leftLimit_q hρ u₀ w hu₀J hu₀w
      have hxL : x ≤ L := ge_of_tendsto htendL
        (Eventually.mono (Ioo_mem_nhdsLT hu₀w) fun u hu ↦ by
          have huJ := regInvSlopeDom_upward hρ hu₀J hu.1.le
          have h1 : (-x) * (u - w) ≤ g_ ρ u - g_ ρ w := by linarith [hsub u huJ, hξ]
          rw [g_sub hρ hw huJ, intervalIntegral.integral_symm, neg_neg] at h1
          exact le_of_mul_le_mul_left (by nlinarith [(int_q_bounds hρ huJ hu.2.le).2])
            (sub_pos.mpr hu.2))
      exact (convex_sub_fiber (hρ_conc hρ) w).ordConnected.out
        (mem_concaveSubdiffIci_regInvSlope hρ hw) hwL ⟨hqwx, hxL⟩
    · push Not at hleft; rcases eq_or_lt_of_le hqwx with hxeq | hxgt
      · exact hxeq ▸ mem_concaveSubdiffIci_regInvSlope hρ hw
      · obtain ⟨wz, hwz⟩ := concaveSubdiffIci_nonempty_of_pos (hρ_conc hρ)
          ((regInvSlope_nonneg hw).trans_lt hxgt)
        rwa [le_antisymm (hleft wz (mk_dom hx0 hwz))
          (sub_anti (regInvSlope_nonneg hw) hxgt (mem_concaveSubdiffIci_regInvSlope hρ hw) hwz)]
  · rintro ⟨x, _, hwx, rfl⟩; refine ⟨hw, fun u hu ↦ ?_⟩
    have hdiff := g_sub hρ hw hu; rcases lt_trichotomy w u with hwu | rfl | huw
    · linarith [(int_q_bounds hρ hw hwu.le).2.trans
        (mul_le_mul_of_nonneg_left (regInvSlope_le_of_mem_concaveSubdiffIci hwx)
          (sub_nonneg.mpr hwu.le))]
    · simp
    · have hbd : (w - u) * x ≤ ∫ t in u..w, q_ ρ t := by
        simpa using intervalIntegral.integral_mono_on_of_le_Ioo huw.le intervalIntegrable_const
          (intervalIntegrable_regInvSlope hρ hu hw) fun t ht ↦ by
            by_contra hlt; push Not at hlt
            have htJ := regInvSlopeDom_upward hρ hu ht.1.le
            linarith [ht.2, sub_anti (regInvSlope_nonneg htJ) hlt
              (mem_concaveSubdiffIci_regInvSlope hρ htJ) hwx]
      linarith [intervalIntegral.integral_symm w u (f := q_ ρ) (μ := volume)]

/-- For every $x \ge 0$, some $w \in \mathrm{regSubdiff}\,\rho(x)$ gives
$-x \in \partial_J g(w)$. -/
theorem exists_mem_regSubdiff_neg_mem_convexSubdiffOn {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ w ∈ regSubdiff ρ x, -x ∈ convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) w := by
  obtain ⟨w, hw⟩ := regSubdiff_nonempty hρ hx
  have hwJ := (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff hw)).1
  exact ⟨w, hw, (convexSubdiffOn_dualPenaltyScalar_eq hρ hwJ).symm ▸
    ⟨x, hx, (mem_regSubdiff_iff.mp hw).1, rfl⟩⟩

private lemma g_sub_bound {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {z u v : ℝ} (hu : u ∈ ∂₊ ρ z)
    (hv : v ∈ J_ ρ) : g_ ρ u - z * (v - u) ≤ g_ ρ v := by
  have hm : -z ∈ ∂c (J_ ρ) (g_ ρ) u :=
    (convexSubdiffOn_dualPenaltyScalar_eq hρ (mk_dom (sub_x0 hu) hu)).symm ▸
      ⟨z, sub_x0 hu, hu, rfl⟩
  linarith [(mem_convexSubdiffOn_iff.mp hm).2 v hv]

/-- Exact Fenchel--Young equality $\rho(x) = x w + g(w)$ whenever $w \in \partial \rho(x)$. -/
theorem eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {x w : ℝ} (hw : w ∈ concaveSubdiffIci ρ x) :
    ρ x = x * w + dualPenaltyScalar ρ w := by
  classical
  rcases eq_or_lt_of_le (sub_x0 hw) with rfl | hxpos
  · rw [concaveSubdiffIci_zero hρ, mem_Ici] at hw
    simp [hρ_zero hρ, dualPenaltyScalar_eq_zero_of_ge hρ hw]
  · refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (x * κ_ ρ / ε)
    set M := N + 1; have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos N)
    set s := x / M; have hspos : 0 < s := div_pos hxpos hMpos
    let z : ℕ → ℝ := fun k ↦ (k : ℝ) * s
    have hznn : ∀ k, 0 ≤ z k := fun k ↦ mul_nonneg (Nat.cast_nonneg k) hspos.le
    let u : ℕ → ℝ := fun k ↦ (regSubdiff_nonempty hρ (hznn k)).choose
    have hu_reg : ∀ k, u k ∈ ∂₀ ρ (z k) := fun k ↦ (regSubdiff_nonempty hρ (hznn k)).choose_spec
    have hu_mem : ∀ k, u k ∈ ∂₊ ρ (z k) := fun k ↦ (mem_regSubdiff_iff.mp (hu_reg k)).1
    have huJ : ∀ k, u k ∈ J_ ρ := fun k ↦ mk_dom (hznn k) (hu_mem k)
    let e : ℕ → ℝ := fun k ↦ ρ (z k) - (z k * u k + g_ ρ (u k))
    have hstep : ∀ k, |e (k + 1) - e k| ≤ u k * s - u (k + 1) * s := fun k ↦ by
      have hzk : z (k + 1) - z k = s := by simp [z]; ring
      have hb1 : ρ (z (k + 1)) ≤ ρ (z k) + u k * s := by
        simpa [hzk] using sub_le (hu_mem k) (hznn (k + 1))
      have hb2 : ρ (z k) ≤ ρ (z (k + 1)) - u (k + 1) * s := by
        have h := sub_le (hu_mem (k + 1)) (hznn k)
        rw [show z k - z (k + 1) = -s by linarith] at h; linarith
      have hid1 : z (k + 1) * u (k + 1) - z k * u k - u (k + 1) * s =
          z k * (u (k + 1) - u k) := by linear_combination u (k + 1) * hzk
      have hid2 : z (k + 1) * u (k + 1) - z k * u k - u k * s =
          -z (k + 1) * (u k - u (k + 1)) := by linear_combination u k * hzk
      dsimp [e]; exact abs_le.mpr ⟨by linarith [g_sub_bound hρ (hu_mem (k + 1)) (huJ k)],
        by linarith [g_sub_bound hρ (hu_mem k) (huJ (k + 1))]⟩
    have htel : ∑ k ∈ Finset.range M, (u k * s - u (k + 1) * s) = (u 0 - u M) * s := by
      linarith [Finset.sum_range_sub (fun k ↦ -u k * s) M,
        show ∑ k ∈ Finset.range M, (-u (k + 1) * s - -u k * s) =
          ∑ k ∈ Finset.range M, (u k * s - u (k + 1) * s) from
          Finset.sum_congr rfl fun _ _ ↦ by ring]
    have habs : |e M - e 0| ≤ (u 0 - u M) * s := by
      rw [← Finset.sum_range_sub e M, ← htel]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep k)
    have hu0 : u 0 = κ_ ρ := by
      have h0 := hu_reg 0; simp only [z, Nat.cast_zero, zero_mul, regSubdiff_zero hρ] at h0
      exact mem_singleton_iff.mp h0
    have hzM : z M = x := by simp [z, s, mul_div_cancel₀ _ hMpos.ne']
    have he0 : e 0 = 0 := by
      simp [e, z, hu0, hρ_zero hρ, dualPenaltyScalar_eq_zero_of_ge hρ le_rfl]
    have heM : e M = ρ x - (x * w + g_ ρ w) := by
      have h1 := g_sub_bound hρ (hzM ▸ hu_mem M) (mk_dom hxpos.le hw)
      have h2 := g_sub_bound hρ hw (mk_dom hxpos.le (hzM ▸ hu_mem M))
      dsimp [e]; rw [hzM]; linarith
    rw [Real.dist_eq, ← heM, ← sub_zero (e M), ← he0]
    have h1 : (u 0 - u M) * s ≤ x * κ_ ρ / M := by
      rw [hu0, show (κ_ ρ - u M) * s = x * (κ_ ρ - u M) / M by dsimp [s]; ring]
      exact div_le_div_of_nonneg_right
        (by nlinarith [nonneg_of_mem_concaveSubdiffIci (hρ_mono hρ) (hu_mem M)]) hMpos.le
    have hNM : x * κ_ ρ / ε < M := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    exact habs.trans (h1.trans ((div_le_iff₀ hMpos).mpr
      (((div_lt_iff₀ hε).mp hNM).le.trans_eq (mul_comm _ _))))

/-- Fenchel--Young inequality $\rho(x) \le x w + g(w)$ for all $x \ge 0$ and $w \in J$. -/
theorem le_mul_add_dualPenaltyScalar {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {x w : ℝ}
    (hx : 0 ≤ x) (hw : w ∈ regInvSlopeDom ρ) : ρ x ≤ x * w + dualPenaltyScalar ρ w := by
  obtain ⟨w₀, hw₀, hsd⟩ := exists_mem_regSubdiff_neg_mem_convexSubdiffOn hρ hx
  linarith [eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ
      (mem_regSubdiff_iff.mp hw₀).1, (mem_convexSubdiffOn_iff.mp hsd).2 w hw]

/-- Equality $\rho(x) = x w + g(w) \iff w \in \mathrm{regSubdiff}\,\rho(x)$ on $\bar{J}$. -/
theorem eq_mul_add_dualPenaltyScalar_iff {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {x w : ℝ}
    (hx : 0 ≤ x) (hw : w ∈ regInvSlopeBarDom ρ) :
    ρ x = x * w + dualPenaltyScalar ρ w ↔ w ∈ regSubdiff ρ x := by
  rcases mem_regInvSlopeBarDom_iff.mp hw with ⟨hwJ, hwκ⟩; refine ⟨fun heq ↦ ?_, fun hmem ↦
    eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ (mem_regSubdiff_iff.mp hmem).1⟩
  have hsd : -x ∈ ∂c (J_ ρ) (g_ ρ) w := mem_convexSubdiffOn_iff.mpr
    ⟨hwJ, fun u hu ↦ by linarith [le_mul_add_dualPenaltyScalar hρ hx hu]⟩
  rw [convexSubdiffOn_dualPenaltyScalar_eq hρ hwJ, mem_ofPred_eq] at hsd
  rcases hsd with ⟨z, _, hwz, hz⟩; exact mem_regSubdiff_iff.mpr ⟨(by linarith : z = x) ▸ hwz, hwκ⟩

/-- Under Assumptions 1--3, $q(\rho'(x)) = x$ for every $x \ge 0$. -/
theorem regInvSlope_derivWithin_eq {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ) {x : ℝ}
    (hx : 0 ≤ x) : regInvSlope ρ (derivWithin ρ (Ici 0) x) = x := by
  have hmem : derivWithin ρ (Ici 0) x ∈ ∂₀ ρ x := by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hx]; exact rfl
  exact (eq_q_of_strict hρ hstrict (mem_regSubdiff_iff.mp hmem).1).symm

/-- Inverse-derivative identity $g'(\rho'(x)) = -x$ for $x \ge 0$ under Assumptions 1--3. -/
theorem deriv_dualPenaltyScalar_derivWithin {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ) {x : ℝ}
    (hx : 0 ≤ x) : deriv (dualPenaltyScalar ρ) (derivWithin ρ (Ici 0) x) = -x := by
  have hmem : derivWithin ρ (Ici 0) x ∈ ∂₀ ρ x := by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hx]; exact rfl
  rw [(hasDerivAt_dualPenaltyScalar_of_strict hρ hstrict
    (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff hmem)).1).deriv,
    regInvSlope_derivWithin_eq hρ hstrict hdiff hx]

/-! ### Reusable Constructors and Strong Convexity Counterexample -/

/-- A function admitting a supergradient in $\partial\rho(x)$ at every $x \ge 0$ is concave on
$[0, \infty)$. -/
theorem concaveOn_Ici_zero_of_subdiff {ρ w : ℝ → ℝ}
    (hw : ∀ x : ℝ, 0 ≤ x → w x ∈ concaveSubdiffIci ρ x) : ConcaveOn ℝ (Ici 0) ρ :=
  ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
    rw [mem_Ici] at hx hy; simp only [smul_eq_mul]; set z := a * x + b * y
    have hz : 0 ≤ z := by dsimp [z]; nlinarith
    have hρz : a * ρ z + b * ρ z = ρ z := by linear_combination ρ z * hab
    linarith [mul_le_mul_of_nonneg_left (sub_le (hw z hz) hx) ha,
      mul_le_mul_of_nonneg_left (sub_le (hw z hz) hy) hb,
      combo_sub (x₁ := x) (x₂ := y) (c := w z) hab]⟩

/-- Sufficient condition for Assumptions 1 and 3 from a nonnegative antitone derivative on
$[0, \infty)$. -/
theorem isDiffConcaveRegularizer_of_hasDerivWithinAt {ρ d : ℝ → ℝ} (h0 : ρ 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt ρ (d x) (Ici 0) x)
    (hd_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ d x) (hd_anti : AntitoneOn d (Ici 0)) :
    IsConcaveRegularizer ρ ∧ IsDiffConcaveRegularizer ρ ∧
      regKappa ρ = d 0 ∧ ∀ x : ℝ, 0 ≤ x → derivWithin ρ (Ici 0) x = d x := by
  have hdiff : DifferentiableOn ℝ ρ (Ici 0) := fun x hx ↦ (hd x hx).differentiableWithinAt
  have hda : ∀ x, 0 < x → HasDerivAt ρ (d x) x := fun x hx ↦
    (hd x hx.le).hasDerivAt (Ici_mem_nhds hx)
  have hdi : DifferentiableOn ℝ ρ (interior (Ici 0)) := fun x hx ↦
    (hda x (by rwa [interior_Ici] at hx)).differentiableAt.differentiableWithinAt
  have hconc : ConcaveOn ℝ (Ici 0) ρ := AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    hdiff.continuousOn hdi fun x hx y hy hxy ↦ by
      rw [(hda x (by rwa [interior_Ici] at hx)).deriv,
        (hda y (by rwa [interior_Ici] at hy)).deriv]
      exact hd_anti (interior_subset hx) (interior_subset hy) hxy
  have hmono : MonotoneOn ρ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hdiff.continuousOn hdi fun x hx ↦ by
      rw [(hda x (by rwa [interior_Ici] at hx)).deriv]; exact hd_nn x (interior_subset hx)
  have hd0 : d 0 ∈ ∂₊ ρ 0 := mk_sub le_rfl fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hypos; · simp [h0]
    have hsl := hconc.slope_le_of_hasDerivWithinAt le_rfl hy hypos (hd 0 le_rfl)
    rw [slope_def_field] at hsl; linarith [(div_le_iff₀ (sub_pos.mpr hypos)).mp hsl, h0]
  have hρ := isConcaveRegularizer_iff.mpr
    ⟨fun x hx ↦ h0 ▸ hmono le_rfl hx hx, hconc, hmono, h0, d 0, hd0⟩
  have hdw : ∀ x, 0 ≤ x → derivWithin ρ (Ici 0) x = d x := fun x hx ↦
    (hd x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hmem : κ_ ρ ∈ ∂₀ ρ 0 := (regSubdiff_zero hρ).symm ▸ rfl
  rw [regSubdiff_eq_singleton_derivWithin hρ (isDiffConcaveRegularizer_iff.mpr hdiff) le_rfl,
    mem_singleton_iff, hdw 0 le_rfl] at hmem
  exact ⟨hρ, isDiffConcaveRegularizer_iff.mpr hdiff, hmem, hdw⟩

/-- Sufficient condition for Assumptions 1--3 and closed-form dual formulas on
$\bar{J} = (0, \kappa]$. -/
theorem isStrictDiffConcaveRegularizer_of_hasDerivAt {ρ d inv : ℝ → ℝ} (κ : ℝ) (h0 : ρ 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt ρ (d x) x) (hd_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ d x)
    (hd_sa : StrictAntiOn d (Ici 0)) (hκ0 : d 0 = κ)
    (hinv : ∀ w ∈ Ioc 0 κ, 0 ≤ inv w ∧ d (inv w) = w) :
    IsConcaveRegularizer ρ ∧ IsStrictConcaveRegularizer ρ ∧ IsDiffConcaveRegularizer ρ ∧
      regKappa ρ = κ ∧ (∀ x : ℝ, 0 ≤ x → derivWithin ρ (Ici 0) x = d x) ∧
      regInvSlopeBarDom ρ = Ioc 0 κ ∧
      ∀ w ∈ Ioc 0 κ, regInvSlope ρ w = inv w ∧ dualPenaltyScalar ρ w = ρ (inv w) - inv w * w := by
  obtain ⟨hρ, hdiff, hκ', hdw⟩ := isDiffConcaveRegularizer_of_hasDerivWithinAt h0
    (fun x hx ↦ (hd x hx).hasDerivWithinAt) hd_nn hd_sa.antitoneOn
  have hκ : κ_ ρ = κ := hκ'.trans hκ0
  have hstrict : IsStrictConcaveRegularizer ρ := isStrictConcaveRegularizer_iff.mpr <|
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (continuousOn_of_isConcaveRegularizer hρ)
      fun x hx y hy hxy ↦ by
        rw [interior_Ici] at hx hy; rw [(hd x hx.le).deriv, (hd y hy.le).deriv]
        exact hd_sa hx.le hy.le hxy
  have hmem : ∀ w ∈ Ioc 0 κ, w ∈ ∂₀ ρ (inv w) := fun w hw ↦ by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff (hinv w hw).1, hdw _ (hinv w hw).1,
      (hinv w hw).2]
    exact rfl
  have hbar : J̄_ ρ = Ioc 0 κ := Subset.antisymm
    (fun w hw ↦ by
      rcases mem_regInvSlopeBarDom_iff.mp hw with ⟨hwJ, hwκ⟩
      rcases mem_regInvSlopeDom_iff.mp hwJ with ⟨x, hx0, hwx⟩
      exact ⟨lt_of_le_of_ne (nonneg_of_mem_concaveSubdiffIci (hρ_mono hρ) hwx) fun hz ↦
        (strictMonoOn_of_isStrictConcaveRegularizer hρ hstrict).2 x hx0 (hz ▸ hwx), hκ ▸ hwκ⟩)
    (fun w hw ↦ mem_regInvSlopeBarDom_of_mem_regSubdiff (hmem w hw))
  refine ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, fun w hw ↦ ?_⟩
  have hm := (mem_regSubdiff_iff.mp (hmem w hw)).1
  exact ⟨(eq_q_of_strict hρ hstrict hm).symm,
    by linarith [eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ hm]⟩

/-- Sufficient derivative-gap condition for $\mu$-strong convexity of $g$ under Assumptions 1
and 2. -/
theorem strongConvexOn_dualPenaltyScalar_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) {S : Set ℝ} {μ : ℝ} (hS : Convex ℝ S)
    (hSJ : S ⊆ regInvSlopeDom ρ)
    (hgap : ∀ u ∈ interior S, ∀ v ∈ interior S, u ≤ v →
      μ * (v - u) ≤ regInvSlope ρ u - regInvSlope ρ v) :
    StrongConvexOn S μ (dualPenaltyScalar ρ) := by
  rw [strongConvexOn_iff_convex]
  let f : ℝ → ℝ := fun w ↦ g_ ρ w - μ / 2 * ‖w‖ ^ 2
  have hdf : ∀ w ∈ S, HasDerivAt f (-q_ ρ w - μ * w) w := fun w hw ↦ by
    have hg := hasDerivAt_dualPenaltyScalar_of_strict hρ hstrict (hSJ hw)
    exact ((hg.sub ((hasDerivAt_pow 2 w).const_mul (μ / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by
        simp only [f, Pi.sub_apply, Real.norm_eq_abs, sq_abs])).congr_deriv (by ring)
  refine MonotoneOn.convexOn_of_deriv hS
    (fun w hw ↦ (hdf w hw).continuousAt.continuousWithinAt)
    (fun w hw ↦ (hdf w (interior_subset hw)).differentiableAt.differentiableWithinAt)
    fun u hu v hv huv ↦ ?_
  rw [(hdf u (interior_subset hu)).deriv, (hdf v (interior_subset hv)).deriv]
  linarith [hgap u hu v hv huv]

/-- Smooth regularizer whose dual penalty $g(w)=\frac{1}{3}(1-w)^3$ is not strongly convex. -/
theorem exists_diff_not_strongConvex_dualPenaltyScalar :
    let ρ : ℝ → ℝ := fun x ↦ if x ≤ 1 then x - (2 / 3) * x ^ ((3 : ℝ) / 2) else 1 / 3
    IsConcaveRegularizer ρ ∧ IsDiffConcaveRegularizer ρ ∧ regInvSlopeBarDom ρ = Icc 0 1 ∧
      (∀ w ∈ Icc (0 : ℝ) 1, dualPenaltyScalar ρ w = (1 - w) ^ 3 / 3) ∧
      ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn (regInvSlopeBarDom ρ) μ (dualPenaltyScalar ρ) := by
  intro ρ; let d : ℝ → ℝ := fun x ↦ max (1 - √x) 0
  have hdc : Continuous d := (continuous_const.sub Real.continuous_sqrt).max continuous_const
  have hrpow : ∀ z : ℝ, 0 ≤ z → z ^ ((3 : ℝ) / 2) = z * √z := fun z hz ↦ by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add' hz (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  let φ : ℝ → ℝ := fun z ↦ z - (2 / 3) * (z * √z)
  have hφc : Continuous φ :=
    continuous_id.sub (continuous_const.mul (continuous_id.mul Real.continuous_sqrt))
  have hφd : ∀ z : ℝ, 0 < z → HasDerivAt φ (1 - √z) z := fun z hz ↦
    ((hasDerivAt_id' z).sub (((hasDerivAt_id' z).mul (Real.hasDerivAt_sqrt hz.ne')).const_mul
      ((2 : ℝ) / 3))).congr_deriv
      (by field_simp [(Real.sqrt_pos.mpr hz).ne']; nlinarith [Real.sq_sqrt hz.le])
  have hint_le : ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, d t = φ x := fun x hx ↦ by
    have hcongr : ∫ t in (0 : ℝ)..x, d t = ∫ t in (0 : ℝ)..x, (1 - √t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx.1] at ht
        exact max_eq_left (sub_nonneg.mpr (Real.sqrt_le_one.mpr (ht.2.trans hx.2)))
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hφc.continuousOn
      (fun z hz ↦ hφd z hz.1)
      ((continuous_const.sub Real.continuous_sqrt).intervalIntegrable 0 x)]
    simp [φ]
  have hFρ : EqOn ρ (fun x ↦ ∫ t in (0 : ℝ)..x, d t) (Ici 0) := fun x hx ↦ by
    by_cases hx1 : x ≤ 1
    · dsimp only [ρ]; simp [hx1, hint_le x ⟨hx, hx1⟩, φ, hrpow x hx]
    · have h1x : 1 ≤ x := le_of_not_ge hx1; dsimp only
      have hzero : ∫ t in (1 : ℝ)..x, d t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [uIcc_of_le h1x] at ht; exact max_eq_right
            (sub_nonpos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.1)),
          intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hdc.intervalIntegrable 0 1)
        (hdc.intervalIntegrable 1 x), hint_le 1 ⟨zero_le_one, le_rfl⟩, hzero]
      dsimp only [ρ, φ]; simp [hx1]; norm_num
  have hd_at : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt ρ (d x) (Ici 0) x := fun x hx ↦
    ((intervalIntegral.integral_hasDerivAt_right (hdc.intervalIntegrable 0 x)
      (hdc.stronglyMeasurableAtFilter volume (𝓝 x)) hdc.continuousAt).hasDerivWithinAt).congr
      hFρ (hFρ hx)
  obtain ⟨hρ, hdiff, hκ0, hdw⟩ := isDiffConcaveRegularizer_of_hasDerivWithinAt (by simp [ρ]) hd_at
    (fun _ _ ↦ le_max_right _ _)
    fun _ _ _ _ hxy ↦ max_le_max_right 0 (sub_le_sub_left (Real.sqrt_le_sqrt hxy) 1)
  have hκ : κ_ ρ = 1 := by rw [hκ0]; simp [d]
  have hmem_bar : ∀ w ∈ Icc (0 : ℝ) 1, w ∈ ∂₀ ρ ((1 - w) ^ 2) := fun w hw ↦ by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff (sq_nonneg _), hdw _ (sq_nonneg _)]
    simp [d, Real.sqrt_sq (sub_nonneg.mpr hw.2), max_eq_left hw.1]
  have hbar : J̄_ ρ = Icc 0 1 := Subset.antisymm
    (fun w hw ↦ by
      rcases mem_regInvSlopeBarDom_iff.mp hw with ⟨hwJ, hwκ⟩
      rcases mem_regInvSlopeDom_iff.mp hwJ with ⟨_, _, hwx⟩
      exact ⟨nonneg_of_mem_concaveSubdiffIci (hρ_mono hρ) hwx, hκ ▸ hwκ⟩)
    (fun w hw ↦ mem_regInvSlopeBarDom_of_mem_regSubdiff (hmem_bar w hw))
  have hg_val : ∀ w ∈ Icc (0 : ℝ) 1, g_ ρ w = (1 - w) ^ 3 / 3 := fun w hw ↦ by
    have heq := eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ
      (mem_regSubdiff_iff.mp (hmem_bar w hw)).1
    have hx1 : (1 - w) ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hp : ((1 - w) ^ 2) ^ ((3 : ℝ) / 2) = (1 - w) ^ 3 := by
      rw [hrpow _ (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hw.2)]; ring
    rw [show ρ ((1 - w) ^ 2) = (1 - w) ^ 2 - (2 / 3) * (1 - w) ^ 3 by simp [ρ, hx1, hp]] at heq
    linarith
  refine ⟨hρ, hdiff, hbar, hg_val, fun μ hμ hsc ↦ ?_⟩
  rw [hbar, strongConvexOn_iff_convex] at hsc; set δ := min (1 / 2) (μ / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hμ)
  have hw₁ : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 2) (μ / 2)], by linarith⟩
  have hw₂ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : 1 - δ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 2) (μ / 2)], by linarith⟩
  have hmid := hsc.2 hw₁ hw₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • (1 - δ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 - δ / 2 by
    simp [smul_eq_mul]; ring] at hmid
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, hg_val (1 - δ) hw₁, hg_val 1 hw₂,
    hg_val (1 - δ / 2) hm] at hmid
  nlinarith [pow_pos hδ 2, min_le_right (1 / 2) (μ / 2), hmid,
    show (1 / 2) * ((1 - (1 - δ)) ^ 3 / 3 - μ / 2 * (1 - δ) ^ 2) +
      (1 / 2) * ((1 - 1) ^ 3 / 3 - μ / 2 * 1 ^ 2) -
      ((1 - (1 - δ / 2)) ^ 3 / 3 - μ / 2 * (1 - δ / 2) ^ 2) = δ ^ 2 * (δ - μ) / 8 by ring]

end Papers.arxiv_2006_07702
