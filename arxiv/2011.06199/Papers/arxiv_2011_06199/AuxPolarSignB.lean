module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.AuxTrig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary Limits and Sign/Root Tables of the Polar Coefficient $b(\theta)$

Algebraic factorizations, boundary values and limits, and the complete sign and root table of
$b(\theta)$ on $I_0 = (0, \min(\pi, \pi/\kappa))$ for Hideto Nakashima and Piotr Graczyk,
*Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean
axioms.

## Main declarations

* `polarB_one`, `polarB_eq_mul_cos`, `polarB_pi_div_two`, `polarB_eq_sin_add`,
  `polarB_pi_of_lt_one`, `tendsto_polarB_nhdsLT_pi_div`: algebraic factorizations and boundary
  values/limits of $b(\theta)$ on $I_0$.
* `lemma_signature_b_le_half_gt`, `lemma_signature_b_le_half_mid`, `lemma_signature_b_le_half_lt`,
  `lemma_signature_b_lt_one_gt`, `lemma_signature_b_lt_one_above_crit`,
  `lemma_signature_b_lt_one_two_zeros`, `lemma_signature_b_lt_one_le_zero`,
  `lemma_signature_b_gt_one_ge_crit`, `lemma_signature_b_gt_one_mid`,
  `lemma_signature_b_gt_one_lt_any`,
  `lemma_signature_b_two_le_ge`, `lemma_signature_b_two_le_lt`: Lemma 1.8.
* `lemma_signature_b_lt_one_zero_boundary_counterexample`: witness at $\kappa = 3/4, a = 1/2$
  for the $2a - 1 = 0$ boundary row of Lemma 1.8.

## Source correspondence

* Section 1.3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 644–780): algebraic forms of
  $b(\theta)$ and Lemma 1.8.

## Formalization notes

* Lemma 1.8 (line 700 of `arXiv:2011.06199v1`): for $1/2 < \kappa < 1$ and $2a - 1 = 0$
  ($a = 1/2$), $b(\theta) = \sin\theta\cot(\kappa\theta)$ vanishes only at
  $\varphi = \pi/(2\kappa) \in (\pi/2, \pi)$ with sign `+ 0 -` rather than having two zeros with
  sign `+ 0 - 0 +` (`lemma_signature_b_lt_one_zero_boundary_counterexample`,
  `lemma_signature_b_lt_one_two_zeros`, `lemma_signature_b_lt_one_le_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology

private lemma sin_pos_of_mem_I0 {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Ioo 0 (min Real.pi (Real.pi / k))) : 0 < Real.sin θ ∧ 0 < Real.sin (k * θ) :=
  ⟨Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩, Real.sin_pos_of_mem_Ioo
    ⟨mul_pos hk hθ.1, mul_comm θ k ▸ (lt_div_iff₀ hk).mp (hθ.2.trans_le (min_le_right _ _))⟩⟩

private lemma lt_of_strictMonoOn_tendsto_left {f : ℝ → ℝ} {u v L : ℝ}
    (hm : StrictMonoOn f (Ioo u v)) (ht : Tendsto f (𝓝[>] u) (𝓝 L)) {x : ℝ} (hx : x ∈ Ioo u v) :
    L < f x := by
  obtain ⟨w, huw, hwx⟩ := exists_between hx.1; have hw : w ∈ Ioo u v := ⟨huw, hwx.trans hx.2⟩
  refine (le_of_tendsto ht ?_).trans_lt (hm hw hx hwx)
  filter_upwards [Ioo_mem_nhdsGT huw] with t ht' using (hm ⟨ht'.1, ht'.2.trans hw.2⟩ hw ht'.2).le

private lemma lt_of_strictAntiOn_tendsto_left {f : ℝ → ℝ} {u v L : ℝ}
    (ha : StrictAntiOn f (Ioo u v)) (ht : Tendsto f (𝓝[>] u) (𝓝 L)) {x : ℝ} (hx : x ∈ Ioo u v) :
    f x < L := neg_lt_neg_iff.mp (lt_of_strictMonoOn_tendsto_left ha.neg ht.neg hx)

private lemma strictMonoOn_Ioo_ivp {f : ℝ → ℝ} {u v c : ℝ} (huv : u < v)
    (hm : StrictMonoOn f (Ioo u v)) (hc : ContinuousOn f (Ioo u v))
    (hu : ∀ᶠ x in 𝓝[>] u, f x < c) (hv : ∀ᶠ x in 𝓝[<] v, c < f x) :
    ∃ φ ∈ Ioo u v, f φ = c ∧ (∀ x ∈ Ioo u φ, f x < c) ∧ ∀ x ∈ Ioo φ v, c < f x := by
  obtain ⟨m, hum, hmv⟩ := exists_between huv
  obtain ⟨x₁, hx₁_lt, hx₁_m⟩ := (hu.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hum))).exists
  obtain ⟨x₂, hx₂_gt, hx₂_m⟩ := (hv.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hmv))).exists
  have hsub : Icc x₁ x₂ ⊆ Ioo u v := fun t ht ↦ ⟨hx₁_m.1.trans_le ht.1, ht.2.trans_lt hx₂_m.2⟩
  obtain ⟨φ, hs, hc0⟩ := intermediate_value_Ioo (hx₁_m.2.trans hx₂_m.1).le (hc.mono hsub)
    ⟨hx₁_lt, hx₂_gt⟩
  have hφ : φ ∈ Ioo u v := hsub ⟨hs.1.le, hs.2.le⟩
  exact ⟨φ, hφ, hc0, fun x hx ↦ (hm ⟨hx.1, hx.2.trans hφ.2⟩ hφ hx.2).trans_eq hc0,
    fun x hx ↦ hc0 ▸ hm hφ ⟨hφ.1.trans hx.1, hx.2⟩ hx.1⟩

private lemma unique_zero_of_signs {f : ℝ → ℝ} {R φ : ℝ} (s : ℝ) (hφ : φ ∈ Ioo 0 R) (h0 : f φ = 0)
    (hp : ∀ θ ∈ Ioo 0 φ, 0 < s * f θ) (hn : ∀ θ ∈ Ioo φ R, s * f θ < 0) :
    ∃! θ, θ ∈ Ioo 0 R ∧ f θ = 0 := ⟨φ, ⟨hφ, h0⟩, fun θ ⟨hθ, hz⟩ ↦ le_antisymm
  (not_lt.mp fun h ↦ (hn θ ⟨h, hθ.2⟩).ne (by simp [hz]))
  (not_lt.mp fun h ↦ (hp θ ⟨hθ.1, h⟩).ne' (by simp [hz]))⟩

/-! ### Basic Identities and Boundary Limits of $b(\theta)$ -/

/-- At $\kappa = 1$, $b(\theta) = 2(1 - a)\cos\theta$ on $(0, \pi)$. -/
theorem polarB_one {a θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    polarB 1 a θ = 2 * (1 - a) * Real.cos θ := by
  rw [polarB_of_ne_zero hθ.1.ne', one_mul]; field_simp [(Real.sin_pos_of_mem_Ioo hθ).ne']; ring

/-- Factorization $b(\theta) = (1 - 2a + F_\kappa(\theta))\cos\theta$ away from poles. -/
theorem polarB_eq_mul_cos {k a θ : ℝ} (hθ : θ ≠ 0) (hcos : Real.cos θ ≠ 0) :
    polarB k a θ = (1 - 2 * a + funcF k θ) * Real.cos θ := by
  rw [polarB_of_ne_zero hθ, funcF_def, Real.tan_eq_sin_div_cos]; field_simp [hcos]

/-- Value $b(\pi/2) = \cot(\kappa\pi/2)$ and its strict sign on $(0, 1)$ and $(1, 2)$. -/
theorem polarB_pi_div_two (k a : ℝ) :
    polarB k a (Real.pi / 2) = Real.cos (k * (Real.pi / 2)) / Real.sin (k * (Real.pi / 2)) ∧
      (0 < k → k < 1 → 0 < polarB k a (Real.pi / 2)) ∧
      (1 < k → k < 2 → polarB k a (Real.pi / 2) < 0) := by
  have heq : polarB k a (Real.pi / 2) =
      Real.cos (k * (Real.pi / 2)) / Real.sin (k * (Real.pi / 2)) := by
    rw [polarB_of_ne_zero Real.pi_div_two_pos.ne', Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  exact ⟨heq, fun _ _ ↦ heq ▸ div_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],
    by nlinarith [Real.pi_pos]⟩) (Real.sin_pos_of_mem_Ioo ⟨by positivity,
    by nlinarith [Real.pi_pos]⟩), fun _ _ ↦ heq ▸ div_neg_of_neg_of_pos
    (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    (Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩)⟩

/-- Sine-addition form $b(\theta) = \sin((\kappa + 1)\theta)/\sin(\kappa\theta) - 2a\cos\theta$. -/
theorem polarB_eq_sin_add {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    polarB k a θ = Real.sin ((k + 1) * θ) / Real.sin (k * θ) - 2 * a * Real.cos θ := by
  rw [polarB_of_ne_zero (fun h ↦ hsin (by simp [h])), show (k + 1) * θ = k * θ + θ by ring,
    Real.sin_add]; field_simp [hsin]; ring

/-- For $0 < \kappa < 1$, $b(\pi) = 2a - 1$ and $b(\theta)$ is continuous on $[0, \pi]$. -/
theorem polarB_pi_of_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (a : ℝ) :
    polarB k a Real.pi = 2 * a - 1 ∧ ContinuousOn (polarB k a) (Icc 0 Real.pi) :=
  ⟨by rw [polarB_of_ne_zero Real.pi_ne_zero, Real.cos_pi, Real.sin_pi]; ring, fun θ hθ ↦
    (eq_or_lt_of_le hθ.1).elim (fun h ↦ h ▸ ContinuousAt.continuousWithinAt (by
      rw [ContinuousAt, polarB_zero]; exact tendsto_polarB_zero hk0.ne' a)) fun hp ↦
      (hasDerivAt_polarB (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hp,
        by nlinarith [hp, hθ.2, Real.pi_pos]⟩).ne').continuousAt.continuousWithinAt⟩

/-- For $\kappa > 1$, $\lim_{\theta \to (\pi/\kappa)^-} b(\theta) = -\infty$. -/
theorem tendsto_polarB_nhdsLT_pi_div {k : ℝ} (hk : 1 < k) (a : ℝ) :
    Tendsto (polarB k a) (𝓝[<] (Real.pi / k)) atBot := by
  have hk0 : 0 < k := by linarith
  have hct {f : ℝ → ℝ} (hf : Continuous f) :
      Tendsto f (𝓝[<] (Real.pi / k)) (𝓝 (f (Real.pi / k))) :=
    (hf.continuousWithinAt (x := Real.pi / k)).tendsto
  have hden := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [mul_div_cancel₀ _ hk0.ne'] using hct (f := fun θ ↦ Real.sin (k * θ)) (by fun_prop))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT (div_pos Real.pi_pos hk0)) fun θ hθ ↦
      Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ.1,
        mul_comm θ k ▸ (lt_div_iff₀ hk0).mp hθ.2⟩)).inv_tendsto_nhdsGT_zero
  have hs : Real.sin (Real.pi / k) * Real.cos (k * (Real.pi / k)) < 0 := by
    rw [mul_div_cancel₀ _ hk0.ne', Real.cos_pi]; nlinarith [Real.sin_pos_of_mem_Ioo
      ⟨div_pos Real.pi_pos hk0, (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])⟩]
  refine ((hct (f := fun θ ↦ (1 - 2 * a) * Real.cos θ) (by fun_prop)).add_atBot
    (hden.atTop_mul_neg hs
      (hct (f := fun θ ↦ Real.sin θ * Real.cos (k * θ)) (by fun_prop)))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (div_pos Real.pi_pos hk0)] with θ hθ
  rw [polarB_of_ne_zero hθ.1.ne']; dsimp only [Pi.inv_apply]; ring

/-! ### Sign and Root Table of $b(\theta)$ on $I_0$ -/

private lemma mul_pos_right_iff {x c : ℝ} (hc : 0 < c) :
    (x * c = 0 ↔ x = 0) ∧ (0 < x * c ↔ 0 < x) ∧ (x * c < 0 ↔ x < 0) :=
  ⟨⟨fun h ↦ (mul_eq_zero.mp h).resolve_right hc.ne', fun h ↦ by simp [h]⟩,
    mul_pos_iff_of_pos_right hc, ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hc⟩⟩

private lemma polarB_left_iff (k a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    (polarB k a θ = 0 ↔ funcF k θ = 2 * a - 1) ∧ (0 < polarB k a θ ↔ 2 * a - 1 < funcF k θ) ∧
      (polarB k a θ < 0 ↔ funcF k θ < 2 * a - 1) := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  simpa only [polarB_eq_mul_cos hθ.1.ne' hc.ne',
    show 1 - 2 * a + funcF k θ = funcF k θ - (2 * a - 1) by ring, sub_eq_zero, sub_pos, sub_neg]
    using mul_pos_right_iff (x := funcF k θ - (2 * a - 1)) hc

private lemma signed_polarB_right (k a s : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) :
    (s * polarB k a θ = 0 ↔ s * funcF k θ = s * (2 * a - 1)) ∧
      (0 < s * polarB k a θ ↔ s * funcF k θ < s * (2 * a - 1)) ∧
      (s * polarB k a θ < 0 ↔ s * (2 * a - 1) < s * funcF k θ) := by
  have hc : 0 < -Real.cos θ := neg_pos.mpr
    (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  rw [show s * polarB k a θ = (s * (2 * a - 1) - s * funcF k θ) * (-Real.cos θ) by
    rw [polarB_eq_mul_cos (by linarith [Real.pi_pos, hθ.1]) (neg_pos.mp hc).ne]; ring,
    (mul_pos_right_iff hc).1, (mul_pos_right_iff hc).2.1, (mul_pos_right_iff hc).2.2,
    sub_eq_zero, eq_comm, sub_pos, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

private lemma polarB_right_iff (k a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) :
    (polarB k a θ = 0 ↔ funcF k θ = 2 * a - 1) ∧ (0 < polarB k a θ ↔ funcF k θ < 2 * a - 1) ∧
      (polarB k a θ < 0 ↔ 2 * a - 1 < funcF k θ) := by simpa using signed_polarB_right k a 1 hθ

private lemma continuousOn_funcF_I0 {k : ℝ} (hk : 0 < k) :
    ContinuousOn (funcF k) (Ioo 0 (min (Real.pi / 2) (Real.pi / k))) ∧
      ContinuousOn (funcF k) (Ioo (Real.pi / 2) (min Real.pi (Real.pi / k))) := by
  have hc {s : Set ℝ} (hs : s ⊆ Ioo 0 (min Real.pi (Real.pi / k))) (h : ∀ x ∈ s, Real.cos x ≠ 0) :
      ContinuousOn (funcF k) s := fun x hx ↦
    (hasDerivAt_funcF (h x hx) (sin_pos_of_mem_I0 hk (hs hx)).2.ne').continuousAt.continuousWithinAt
  exact ⟨hc (fun _ hx ↦ ⟨hx.1, hx.2.trans_le (min_le_min_right _ (by linarith [Real.pi_pos]))⟩)
    fun _ hx ↦ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
      hx.2.trans_le (min_le_left _ _)⟩).ne',
    hc (fun _ hx ↦ ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩) fun _ hx ↦
      (Real.cos_neg_of_pi_div_two_lt_of_lt hx.1
        (by linarith [hx.2.trans_le (min_le_left _ _), Real.pi_pos])).ne⟩

private lemma funcF_lt_one_left_gt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMonoOn (funcF k) (Ioo 0 (Real.pi / 2)) ∧
      ∀ θ ∈ Ioo 0 (Real.pi / 2), 1 / k < funcF k θ := by
  have hm := (le_or_gt k (1 / 2)).elim (fun h ↦ (lemma_table_F_caseA hk0 h).2.2.1)
    fun h ↦ (lemma_table_F_caseB h hk1).2.2.2.2.1
  exact ⟨hm, fun _ hθ ↦ lt_of_strictMonoOn_tendsto_left hm (tendsto_funcF_nhdsGT_zero hk0) hθ⟩

private lemma polarB_pos_le_pi_div_two {k a θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha : 2 * a - 1 ≤ 1 / k) (h0 : 0 < θ) (hle : θ ≤ Real.pi / 2) : 0 < polarB k a θ :=
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ (polarB_pi_div_two k a).2.1 hk0 hk1) fun hlt ↦
    (polarB_left_iff k a ⟨h0, hlt⟩).2.1.mpr
      (ha.trans_lt ((funcF_lt_one_left_gt hk0 hk1).2 _ ⟨h0, hlt⟩))

private lemma polarB_neg_le_pi_div_two {k a θ : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (ha : 1 / k ≤ 2 * a - 1) (h0 : 0 < θ) (hle : θ ≤ Real.pi / 2) : polarB k a θ < 0 :=
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ (polarB_pi_div_two k a).2.2 hk1 hk2) fun hlt ↦
    (polarB_left_iff k a ⟨h0, hlt⟩).2.2.mpr ((lt_of_strictAntiOn_tendsto_left
      (lemma_table_F_caseC hk1 hk2).2.2.2.2.1 (tendsto_funcF_nhdsGT_zero (by linarith))
      ⟨h0, hlt⟩).trans_le ha)

private lemma funcF_le_crit_of_lt_one {k θ : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1)
    (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) : funcF k θ ≤ funcF k (funcFCritPt k) := by
  obtain ⟨hx, _, _, _, _⟩ := funcFCritPt_spec (Or.inl ⟨hk1, hk2⟩)
  obtain ⟨_, _, _, _, _, hm2, ha3⟩ := lemma_table_F_caseB hk1 hk2
  exact (le_or_gt θ (funcFCritPt k)).elim (fun h ↦ hm2.monotoneOn ⟨hθ.1, h⟩ ⟨hx.1, le_rfl⟩ h)
    fun h ↦ ha3.antitoneOn ⟨le_rfl, (hx.2.trans_le (min_le_right _ _)).le⟩ ⟨h.le, hθ.2.le⟩ h.le

private lemma funcF_ge_crit_of_gt_one {k θ : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (hθ : θ ∈ Ioo (Real.pi / 2) (Real.pi / k)) : funcF k (funcFCritPt k) ≤ funcF k θ := by
  obtain ⟨hx, _, _, _, _⟩ := funcFCritPt_spec (Or.inr ⟨hk1, hk2⟩)
  obtain ⟨_, _, _, _, _, ha2, hm3⟩ := lemma_table_F_caseC hk1 hk2
  exact (le_or_gt θ (funcFCritPt k)).elim (fun h ↦ ha2.antitoneOn ⟨hθ.1, h⟩ ⟨hx.1, le_rfl⟩ h)
    fun h ↦ hm3.monotoneOn ⟨le_rfl, hx.2.trans_le (min_le_left _ _)⟩ ⟨h.le, hθ.2⟩ h.le

private lemma signature_b_lt_one_gt_aux {k a : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha : 1 / k < 2 * a - 1) (hr : ∀ θ ∈ Ioo (Real.pi / 2) Real.pi, funcF k θ < 2 * a - 1) :
    (∃! φ, φ ∈ Ioo 0 Real.pi ∧ polarB k a φ = 0) ∧ ∃ φ ∈ Ioo 0 Real.pi, φ < Real.pi / 2 ∧
      polarB k a φ = 0 ∧ (∀ θ ∈ Ioo 0 φ, polarB k a θ < 0) ∧
      ∀ θ ∈ Ioo φ Real.pi, 0 < polarB k a θ := by
  obtain ⟨φ, hφ, hφc, hlt, hgt⟩ := strictMonoOn_Ioo_ivp Real.pi_div_two_pos
    (funcF_lt_one_left_gt hk0 hk1).1 ((continuousOn_funcF_I0 hk0).1.mono (Ioo_subset_Ioo_right
      (le_min le_rfl ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])))))
    ((tendsto_funcF_nhdsGT_zero hk0).eventually (gt_mem_nhds ha))
    ((tendsto_funcF_of_lt_one hk0 hk1).1.eventually_gt_atTop (2 * a - 1))
  have hφ_pi : φ ∈ Ioo 0 Real.pi := ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have h0 : polarB k a φ = 0 := (polarB_left_iff k a hφ).1.mpr hφc
  have hn : ∀ θ ∈ Ioo 0 φ, polarB k a θ < 0 :=
    fun θ hθ ↦ (polarB_left_iff k a ⟨hθ.1, hθ.2.trans hφ.2⟩).2.2.mpr (hlt θ hθ)
  have hp : ∀ θ ∈ Ioo φ Real.pi, 0 < polarB k a θ :=
    fun θ hθ ↦ (lt_trichotomy θ (Real.pi / 2)).elim
      (fun h1 ↦ (polarB_left_iff k a ⟨hφ.1.trans hθ.1, h1⟩).2.1.mpr (hgt θ ⟨hθ.1, h1⟩)) fun h ↦
        h.elim (· ▸ (polarB_pi_div_two k a).2.1 hk0 hk1)
          fun h2 ↦ (polarB_right_iff k a ⟨h2, hθ.2⟩).2.1.mpr (hr θ ⟨h2, hθ.2⟩)
  exact ⟨unique_zero_of_signs (-1) hφ_pi h0 (fun θ hθ ↦ by simpa using hn θ hθ)
    (fun θ hθ ↦ by simpa using hp θ hθ), φ, hφ_pi, hφ.2, h0, hn, hp⟩

private lemma signature_b_one_zero_right_aux {k a u : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hu : u ∈ Ioc (Real.pi / 2) Real.pi) (hm : StrictMonoOn (funcF k) (Ioo (Real.pi / 2) u))
    (hlim : ∀ᶠ θ in 𝓝[<] u, 2 * a - 1 < funcF k θ)
    (htail : ∀ θ ∈ Ico u Real.pi, 2 * a - 1 < funcF k θ) (ha_1k : 2 * a - 1 < 1 / k) :
    (∃! φ, φ ∈ Ioo 0 Real.pi ∧ polarB k a φ = 0) ∧ ∃ φ ∈ Ioo 0 Real.pi, Real.pi / 2 < φ ∧
      polarB k a φ = 0 ∧ (∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ) ∧
      ∀ θ ∈ Ioo φ Real.pi, polarB k a θ < 0 := by
  obtain ⟨φ, hφ, hφc, hlt, hgt⟩ := strictMonoOn_Ioo_ivp hu.1 hm ((continuousOn_funcF_I0 hk0).2.mono
    (Ioo_subset_Ioo_right (hu.2.trans (le_min le_rfl ((le_div_iff₀ hk0).mpr
      (by nlinarith [Real.pi_pos]))))))
    ((tendsto_funcF_of_lt_one hk0 hk1).2.1.eventually_lt_atBot (2 * a - 1)) hlim
  have hφ_pi : φ ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos, hφ.1], hφ.2.trans_le hu.2⟩
  have h0 : polarB k a φ = 0 := (polarB_right_iff k a ⟨hφ.1, hφ_pi.2⟩).1.mpr hφc
  have hp : ∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ := fun θ hθ ↦ (le_or_gt θ (Real.pi / 2)).elim
    (polarB_pos_le_pi_div_two hk0 hk1 ha_1k.le hθ.1)
    fun h2 ↦ (polarB_right_iff k a ⟨h2, hθ.2.trans hφ_pi.2⟩).2.1.mpr (hlt θ ⟨h2, hθ.2⟩)
  have hn : ∀ θ ∈ Ioo φ Real.pi, polarB k a θ < 0 := fun θ hθ ↦
    (polarB_right_iff k a ⟨hφ.1.trans hθ.1, hθ.2⟩).2.2.mpr
      ((lt_or_ge θ u).elim (fun h ↦ hgt θ ⟨hθ.1, h⟩) fun h ↦ htail θ ⟨h, hθ.2⟩)
  exact ⟨unique_zero_of_signs 1 hφ_pi h0 (fun θ hθ ↦ by simpa using hp θ hθ)
    (fun θ hθ ↦ by simpa using hn θ hθ), φ, hφ_pi, hφ.1, h0, hp, hn⟩

/-- Unique zero $\varphi < \pi/2$ (`- 0 +`) of $b$ for $0 < \kappa \le 1/2$, $2a - 1 > 1/\kappa$. -/
theorem lemma_signature_b_le_half_gt {k a : ℝ} (hk0 : 0 < k) (hk : k ≤ 1 / 2)
    (ha : 1 / k < 2 * a - 1) : (∃! φ, φ ∈ Ioo 0 Real.pi ∧ polarB k a φ = 0) ∧
      ∃ φ ∈ Ioo 0 Real.pi, φ < Real.pi / 2 ∧ polarB k a φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, polarB k a θ < 0) ∧ ∀ θ ∈ Ioo φ Real.pi, 0 < polarB k a θ :=
  signature_b_lt_one_gt_aux hk0 (by linarith) ha fun θ hθ ↦
    (funcF_pi k ▸ (lemma_table_F_caseA hk0 hk).2.2.2 ⟨hθ.1, hθ.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2).trans ((div_pos zero_lt_one hk0).trans ha)

/-- For $0 < \kappa \le 1/2$ and $0 \le 2a - 1 \le 1/\kappa$, $b(\theta) > 0$ on $(0, \pi)$. -/
theorem lemma_signature_b_le_half_mid {k a : ℝ} (hk0 : 0 < k) (hk : k ≤ 1 / 2)
    (ha0 : 0 ≤ 2 * a - 1) (ha1 : 2 * a - 1 ≤ 1 / k) : ∀ θ ∈ Ioo 0 Real.pi, 0 < polarB k a θ :=
  fun θ hθ ↦ (le_or_gt θ (Real.pi / 2)).elim (polarB_pos_le_pi_div_two hk0 (by linarith) ha1 hθ.1)
    fun h2 ↦ (polarB_right_iff k a ⟨h2, hθ.2⟩).2.1.mpr ((funcF_pi k ▸
      (lemma_table_F_caseA hk0 hk).2.2.2 ⟨h2, hθ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
        hθ.2).trans_le ha0)

/-- Unique zero $\varphi > \pi/2$ (`+ 0 -`) of $b$ for $0 < \kappa \le 1/2$, $2a - 1 < 0$. -/
theorem lemma_signature_b_le_half_lt {k a : ℝ} (hk0 : 0 < k) (hk : k ≤ 1 / 2) (ha : 2 * a - 1 < 0) :
    (∃! φ, φ ∈ Ioo 0 Real.pi ∧ polarB k a φ = 0) ∧ ∃ φ ∈ Ioo 0 Real.pi, Real.pi / 2 < φ ∧
      polarB k a φ = 0 ∧ (∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ) ∧
      ∀ θ ∈ Ioo φ Real.pi, polarB k a θ < 0 :=
  signature_b_one_zero_right_aux hk0 (by linarith) ⟨by linarith [Real.pi_pos], le_rfl⟩
    ((lemma_table_F_caseA hk0 hk).2.2.2.mono Ioo_subset_Ioc_self)
    ((tendsto_funcF_of_lt_one hk0 (by linarith)).2.2.2.eventually (lt_mem_nhds ha))
    (fun _ h ↦ absurd (h.1.trans_lt h.2) (lt_irrefl _)) (ha.trans (div_pos zero_lt_one hk0))

/-- Unique zero $\varphi < \pi/2$ (`- 0 +`) of $b$ for $1/2 < \kappa < 1$, $2a - 1 > 1/\kappa$. -/
theorem lemma_signature_b_lt_one_gt {k a : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1)
    (ha : 1 / k < 2 * a - 1) : (∃! φ, φ ∈ Ioo 0 Real.pi ∧ polarB k a φ = 0) ∧
      ∃ φ ∈ Ioo 0 Real.pi, φ < Real.pi / 2 ∧ polarB k a φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, polarB k a θ < 0) ∧ ∀ θ ∈ Ioo φ Real.pi, 0 < polarB k a θ :=
  signature_b_lt_one_gt_aux (by linarith) hk2 ha fun θ hθ ↦
    (funcF_le_crit_of_lt_one hk1 hk2 hθ).trans_lt
      ((funcF_funcFCritPt_pos_and_lt_one hk1 hk2).2.trans
        (((one_lt_div (by linarith)).mpr hk2).trans ha))

/-- For $1/2 < \kappa < 1$ and $F_\kappa(\theta_*) < 2a - 1 \le 1/\kappa$, $b > 0$ on $(0, \pi)$. -/
theorem lemma_signature_b_lt_one_above_crit {k a : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1)
    (ha0 : funcF k (funcFCritPt k) < 2 * a - 1) (ha1 : 2 * a - 1 ≤ 1 / k) :
    ∀ θ ∈ Ioo 0 Real.pi, 0 < polarB k a θ := fun θ hθ ↦
  (le_or_gt θ (Real.pi / 2)).elim (polarB_pos_le_pi_div_two (by linarith) hk2 ha1 hθ.1) fun h2 ↦
    (polarB_right_iff k a ⟨h2, hθ.2⟩).2.1.mpr
      ((funcF_le_crit_of_lt_one hk1 hk2 ⟨h2, hθ.2⟩).trans_lt ha0)

private def HasTwoZerosSigned (s k a R : ℝ) : Prop :=
  ∃ φ₁ φ₂, Real.pi / 2 < φ₁ ∧ φ₁ ≤ φ₂ ∧ φ₂ < R ∧
    (φ₁ = φ₂ ↔ 2 * a - 1 = funcF k (funcFCritPt k)) ∧ polarB k a φ₁ = 0 ∧ polarB k a φ₂ = 0 ∧
    (∀ θ ∈ Ioo 0 φ₁, 0 < s * polarB k a θ) ∧ (∀ θ ∈ Ioo φ₁ φ₂, s * polarB k a θ < 0) ∧
    (∀ θ ∈ Ioo φ₂ R, 0 < s * polarB k a θ) ∧
    ∀ θ ∈ Ioo 0 R, polarB k a θ = 0 ↔ θ = φ₁ ∨ θ = φ₂

private lemma signature_b_two_zeros_aux {k a R s : ℝ} (hs : s ≠ 0)
    (hk : (1 / 2 < k ∧ k < 1) ∨ (1 < k ∧ k < 2)) (hR : R = min (Real.pi / k) Real.pi)
    (hm : StrictMonoOn (fun θ ↦ s * funcF k θ) (Ioc (Real.pi / 2) (funcFCritPt k)))
    (ha_on : StrictAntiOn (fun θ ↦ s * funcF k θ) (Ico (funcFCritPt k) R))
    (hleft : ∀ θ ≤ Real.pi / 2, 0 < θ → 0 < s * polarB k a θ)
    (hle : s * (2 * a - 1) ≤ s * funcF k (funcFCritPt k))
    (hu : ∀ᶠ θ in 𝓝[>] (Real.pi / 2), s * funcF k θ < s * (2 * a - 1))
    (hv : s * (2 * a - 1) < s * funcF k (funcFCritPt k) →
      ∀ᶠ θ in 𝓝[<] R, s * funcF k θ < s * (2 * a - 1)) : HasTwoZerosSigned s k a R := by
  have hk0 : 0 < k := by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hx : funcFCritPt k ∈ Ioo (Real.pi / 2) R := hR ▸ (funcFCritPt_spec hk).1
  have hc : ContinuousOn (fun θ ↦ s * funcF k θ) (Ioo (Real.pi / 2) R) :=
    continuousOn_const.mul (hR.trans (min_comm _ _) ▸ (continuousOn_funcF_I0 hk0).2)
  have hsr {θ} (h : θ ∈ Ioo (Real.pi / 2) R) :=
    signed_polarB_right k a s ⟨h.1, h.2.trans_le (hR ▸ min_le_right _ _)⟩
  have hfin (φ₁ φ₂ : ℝ) (h1 : Real.pi / 2 < φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ < R)
      (heq : φ₁ = φ₂ ↔ s * (2 * a - 1) = s * funcF k (funcFCritPt k))
      (hc1 : s * funcF k φ₁ = s * (2 * a - 1)) (hc2 : s * funcF k φ₂ = s * (2 * a - 1))
      (hl1 : ∀ θ ∈ Ioo (Real.pi / 2) φ₁, s * funcF k θ < s * (2 * a - 1))
      (hgm : ∀ θ ∈ Ioo φ₁ φ₂, s * (2 * a - 1) < s * funcF k θ)
      (hl2 : ∀ θ ∈ Ioo φ₂ R, s * funcF k θ < s * (2 * a - 1)) : HasTwoZerosSigned s k a R := by
    have h01 := (mul_eq_zero.mp ((hsr ⟨h1, h12.trans_lt h2⟩).1.mpr hc1)).resolve_left hs
    have h02 := (mul_eq_zero.mp ((hsr ⟨h1.trans_le h12, h2⟩).1.mpr hc2)).resolve_left hs
    have hp1 : ∀ θ ∈ Ioo 0 φ₁, 0 < s * polarB k a θ := fun θ hθ ↦ (le_or_gt θ (Real.pi / 2)).elim
      (fun hle ↦ hleft θ hle hθ.1) fun hg ↦
        (hsr ⟨hg, hθ.2.trans (h12.trans_lt h2)⟩).2.1.mpr (hl1 θ ⟨hg, hθ.2⟩)
    have hn : ∀ θ ∈ Ioo φ₁ φ₂, s * polarB k a θ < 0 := fun θ hθ ↦
      (hsr ⟨h1.trans hθ.1, hθ.2.trans h2⟩).2.2.mpr (hgm θ hθ)
    have hp2 : ∀ θ ∈ Ioo φ₂ R, 0 < s * polarB k a θ := fun θ hθ ↦
      (hsr ⟨(h1.trans_le h12).trans hθ.1, hθ.2⟩).2.1.mpr (hl2 θ hθ)
    refine ⟨φ₁, φ₂, h1, h12, h2, heq.trans (mul_right_inj' hs), h01, h02, hp1, hn, hp2,
      fun θ hθ ↦ ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ h01) (· ▸ h02)⟩⟩
    have hsz : s * polarB k a θ = 0 := by simp [hz]
    exact (lt_trichotomy θ φ₁).elim (fun h ↦ absurd hsz (hp1 θ ⟨hθ.1, h⟩).ne') fun h ↦
      h.elim Or.inl fun hg ↦ (lt_trichotomy θ φ₂).elim (fun hl ↦ absurd hsz (hn θ ⟨hg, hl⟩).ne)
        fun h' ↦ h'.elim Or.inr fun hg' ↦ absurd hsz (hp2 θ ⟨hg', hθ.2⟩).ne'
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hfin _ _ hx.1 le_rfl hx.2 ⟨fun _ ↦ heq, fun _ ↦ rfl⟩ heq.symm heq.symm
      (fun x hx' ↦ heq.symm ▸ hm ⟨hx'.1, hx'.2.le⟩ ⟨hx.1, le_rfl⟩ hx'.2)
      (fun _ hx' ↦ absurd (hx'.1.trans hx'.2) (lt_irrefl _))
      (fun x hx' ↦ heq.symm ▸ ha_on ⟨le_rfl, hx.2⟩ ⟨hx'.1.le, hx'.2⟩ hx'.1)
  · have hcm := (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2)).tendsto
    obtain ⟨φ₁, h1, hc1, hl1, hg1⟩ := strictMonoOn_Ioo_ivp hx.1 (hm.mono Ioo_subset_Ioc_self)
      (hc.mono (Ioo_subset_Ioo_right hx.2.le)) hu
      ((hcm.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt))
    obtain ⟨φ₂, h2, hc2, hg2, hl2⟩ := strictMonoOn_Ioo_ivp hx.2 (ha_on.mono Ioo_subset_Ico_self).neg
      (hc.neg.mono (Ioo_subset_Ioo_left hx.1.le))
      (((hcm.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)).mono fun _ ↦ neg_lt_neg)
      ((hv hlt).mono fun _ ↦ neg_lt_neg)
    exact hfin φ₁ φ₂ h1.1 (h1.2.trans h2.1).le h2.2
      ⟨fun e ↦ absurd e (h1.2.trans h2.1).ne, fun e ↦ absurd e hlt.ne⟩ hc1 (neg_inj.mp hc2) hl1
      (fun x hx' ↦ (lt_trichotomy x (funcFCritPt k)).elim (fun h ↦ hg1 x ⟨hx'.1, h⟩) fun h ↦
        h.elim (· ▸ hlt) fun h ↦ neg_lt_neg_iff.mp (hg2 x ⟨h, hx'.2⟩))
      fun x hx' ↦ neg_lt_neg_iff.mp (hl2 x hx')

/-- Two zeros $\pi/2 < \varphi_1 \le \varphi_2 < \pi$ (`+ 0 - 0 +`) for $1/2 < \kappa < 1$,
$0 < 2a - 1 \le F_\kappa(\theta_*)$. -/
theorem lemma_signature_b_lt_one_two_zeros {k a : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1)
    (ha0 : 0 < 2 * a - 1) (ha1 : 2 * a - 1 ≤ funcF k (funcFCritPt k)) :
    ∃ φ₁ φ₂, Real.pi / 2 < φ₁ ∧ φ₁ ≤ φ₂ ∧ φ₂ < Real.pi ∧
      (φ₁ = φ₂ ↔ 2 * a - 1 = funcF k (funcFCritPt k)) ∧ polarB k a φ₁ = 0 ∧ polarB k a φ₂ = 0 ∧
      (∀ θ ∈ Ioo 0 φ₁, 0 < polarB k a θ) ∧ (∀ θ ∈ Ioo φ₁ φ₂, polarB k a θ < 0) ∧
      (∀ θ ∈ Ioo φ₂ Real.pi, 0 < polarB k a θ) ∧
      ∀ θ ∈ Ioo 0 Real.pi, polarB k a θ = 0 ↔ θ = φ₁ ∨ θ = φ₂ := by
  have hk0 : 0 < k := by linarith
  obtain ⟨_, _, _, _, _, hm2, ha3⟩ := lemma_table_F_caseB hk1 hk2
  obtain ⟨_, hbot, _, hpi0⟩ := tendsto_funcF_of_lt_one hk0 hk2
  have h1k := (ha1.trans_lt ((funcF_funcFCritPt_pos_and_lt_one hk1 hk2).2.trans
    ((one_lt_div hk0).mpr hk2))).le
  simpa only [HasTwoZerosSigned, one_mul] using signature_b_two_zeros_aux one_ne_zero
    (Or.inl ⟨hk1, hk2⟩) (min_eq_right ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))).symm
    (by simpa only [one_mul] using hm2) (by simpa only [one_mul] using ha3.mono Ico_subset_Icc_self)
    (fun θ hle h0θ ↦ by simpa using polarB_pos_le_pi_div_two hk0 hk2 h1k h0θ hle)
    (by linarith) (by simpa only [one_mul] using hbot.eventually_lt_atBot (2 * a - 1))
    (fun _ ↦ by simpa only [one_mul] using hpi0.eventually (gt_mem_nhds ha0))

/-- Unique zero $\varphi > \pi/2$ (`+ 0 -`) of $b$ for $1/2 < \kappa < 1$, $2a - 1 \le 0$. -/
theorem lemma_signature_b_lt_one_le_zero {k a : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1)
    (ha : 2 * a - 1 ≤ 0) : (∃! φ, φ ∈ Ioo 0 Real.pi ∧ polarB k a φ = 0) ∧
      ∃ φ ∈ Ioo 0 Real.pi, Real.pi / 2 < φ ∧ polarB k a φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ) ∧ ∀ θ ∈ Ioo φ Real.pi, polarB k a θ < 0 := by
  obtain ⟨hx, _, hcos_x, hsin_x, _⟩ := funcFCritPt_spec (Or.inl ⟨hk1, hk2⟩)
  have hx_pi : funcFCritPt k < Real.pi := hx.2.trans_le (min_le_right _ _)
  obtain ⟨_, _, _, _, _, hm2, ha3⟩ := lemma_table_F_caseB hk1 hk2
  exact signature_b_one_zero_right_aux (by linarith) hk2 ⟨hx.1, hx_pi.le⟩
    (hm2.mono Ioo_subset_Ioc_self)
    (((hasDerivAt_funcF hcos_x.ne hsin_x.ne').continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (ha.trans_lt (funcF_funcFCritPt_pos_and_lt_one hk1 hk2).1)))
    (fun θ hθ ↦ ha.trans_lt (funcF_pi k ▸ ha3 ⟨hθ.1, hθ.2.le⟩ ⟨hx_pi.le, le_rfl⟩ hθ.2))
    (ha.trans_lt (div_pos zero_lt_one (by linarith)))

/-- Counterexample at $\kappa = 3/4, a = 1/2$: $b < 0$ on $(2\pi/3, \pi)$, ruling out two zeros. -/
theorem lemma_signature_b_lt_one_zero_boundary_counterexample :
    (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 * (1 / 2) - 1 ∧
      2 * (1 / 2 : ℝ) - 1 ≤ funcF (3 / 4) (funcFCritPt (3 / 4)) ∧
      polarB (3 / 4) (1 / 2) (2 * Real.pi / 3) = 0 ∧
      (∀ φ₂ ∈ Ioo (2 * Real.pi / 3) Real.pi, polarB (3 / 4) (1 / 2) φ₂ < 0) ∧
      ¬ ∃ φ₁ φ₂, Real.pi / 2 < φ₁ ∧ φ₁ ≤ φ₂ ∧ φ₂ < Real.pi ∧
          polarB (3 / 4) (1 / 2) φ₁ = 0 ∧ polarB (3 / 4) (1 / 2) φ₂ = 0 ∧
          ∀ θ ∈ Ioo φ₂ Real.pi, 0 < polarB (3 / 4) (1 / 2) θ := by
  have hcrit := (funcF_funcFCritPt_pos_and_lt_one (k := 3 / 4) (by norm_num) (by norm_num)).1
  have hneg : ∀ θ ∈ Ioo (2 * Real.pi / 3) Real.pi, polarB (3 / 4) (1 / 2) θ < 0 := fun θ hθ ↦ by
    rw [polarB_of_ne_zero (by linarith [Real.pi_pos, hθ.1]),
      show (1 - 2 * (1 / 2 : ℝ)) * Real.cos θ = 0 by ring, zero_add]
    exact mul_neg_of_pos_of_neg (Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
      (div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos])) (Real.sin_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩))
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by
      rw [polarB_of_ne_zero (by positivity), show (3 / 4 : ℝ) * (2 * Real.pi / 3) = Real.pi / 2
        by ring, Real.cos_pi_div_two]; ring, hneg, fun ⟨_, φ₂, _, _, hp, _, _, hpos⟩ ↦ ?_⟩
  obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hp (by linarith [Real.pi_pos] :
    2 * Real.pi / 3 < Real.pi))
  exact (hneg m ⟨(le_max_right _ _).trans_lt hm1, hm2⟩).not_gt
    (hpos m ⟨(le_max_left _ _).trans_lt hm1, hm2⟩)

/-- Two zeros $\pi/2 < \varphi_1 \le \varphi_2 < \pi/\kappa$ (`- 0 + 0 -`) for $1 < \kappa < 2$,
$2a - 1 \ge F_\kappa(\theta_*)$. -/
theorem lemma_signature_b_gt_one_ge_crit {k a : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (ha : funcF k (funcFCritPt k) ≤ 2 * a - 1) :
    ∃ φ₁ φ₂, Real.pi / 2 < φ₁ ∧ φ₁ ≤ φ₂ ∧ φ₂ < Real.pi / k ∧
      (φ₁ = φ₂ ↔ 2 * a - 1 = funcF k (funcFCritPt k)) ∧ polarB k a φ₁ = 0 ∧ polarB k a φ₂ = 0 ∧
      (∀ θ ∈ Ioo 0 φ₁, polarB k a θ < 0) ∧ (∀ θ ∈ Ioo φ₁ φ₂, 0 < polarB k a θ) ∧
      (∀ θ ∈ Ioo φ₂ (Real.pi / k), polarB k a θ < 0) ∧
      ∀ θ ∈ Ioo 0 (Real.pi / k), polarB k a θ = 0 ↔ θ = φ₁ ∨ θ = φ₂ := by
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨_, _, _, _, _, ha2_F, hm3_F⟩ := lemma_table_F_caseC hk1 hk2
  obtain ⟨_, htop_mid, htop_end⟩ := tendsto_funcF_of_one_lt_of_lt_two hk1 hk2
  have h1k := ((div_lt_one (by linarith)).mpr hk1).trans
    ((one_lt_funcF_funcFCritPt hk1 hk2).trans_le ha)
  simpa only [HasTwoZerosSigned, neg_one_mul, neg_pos, neg_lt_zero] using
    signature_b_two_zeros_aux (s := -1) (by norm_num) (Or.inr ⟨hk1, hk2⟩) (min_eq_left hpi.le).symm
      (by simpa only [neg_one_mul] using ha2_F.neg) (by simpa only [neg_one_mul] using hm3_F.neg)
      (fun θ hle h0θ ↦ by simpa using polarB_neg_le_pi_div_two hk1 hk2 h1k.le h0θ hle)
      (by linarith) ((htop_mid.eventually_gt_atTop (2 * a - 1)).mono fun _ h ↦ by linarith)
      (fun _ ↦ (htop_end.eventually_gt_atTop (2 * a - 1)).mono fun _ h ↦ by linarith)

/-- For $1 < \kappa < 2$ and $1/\kappa \le 2a - 1 < F_\kappa(\theta_*)$, $b < 0$ on $I_0$. -/
theorem lemma_signature_b_gt_one_mid {k a : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (ha0 : 1 / k ≤ 2 * a - 1) (ha1 : 2 * a - 1 < funcF k (funcFCritPt k)) :
    ∀ θ ∈ Ioo 0 (Real.pi / k), polarB k a θ < 0 := fun θ hθ ↦
  (le_or_gt θ (Real.pi / 2)).elim (polarB_neg_le_pi_div_two hk1 hk2 ha0 hθ.1) fun h2 ↦
    (polarB_right_iff k a ⟨h2, hθ.2.trans ((div_lt_iff₀ (by linarith)).mpr
      (by nlinarith [Real.pi_pos]))⟩).2.2.mpr
        (ha1.trans_le (funcF_ge_crit_of_gt_one hk1 hk2 ⟨h2, hθ.2⟩))

/-- Unique zero $\varphi < \pi/2$ (`+ 0 -`) of $b$ on $(0, \pi/\kappa)$ for any $\kappa > 1$ and
$2a - 1 < 1/\kappa$. -/
theorem lemma_signature_b_gt_one_lt_any {k a : ℝ} (hk1 : 1 < k) (ha : 2 * a - 1 < 1 / k) :
    (∃! φ, φ ∈ Ioo 0 (Real.pi / k) ∧ polarB k a φ = 0) ∧
      ∃ φ ∈ Ioo 0 (Real.pi / k), φ < Real.pi / 2 ∧ polarB k a φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ) ∧ ∀ θ ∈ Ioo φ (Real.pi / k), polarB k a θ < 0 := by
  have hk0 : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have ha_F : StrictAntiOn (funcF k) (Ioo 0 (min (Real.pi / 2) (Real.pi / k))) ∧
      Tendsto (funcF k) (𝓝[<] (min (Real.pi / 2) (Real.pi / k))) atBot := by
    rcases lt_or_ge k 2 with h2 | h2
    · rw [min_eq_left (div_lt_div_of_pos_left Real.pi_pos hk0 h2).le]
      exact ⟨(lemma_table_F_caseC hk1 h2).2.2.2.2.1, (tendsto_funcF_of_one_lt_of_lt_two hk1 h2).1⟩
    · rw [min_eq_right (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2)]
      exact ⟨(lemma_table_F_caseD h2).2, tendsto_funcF_nhdsLT_pi_div_of_two_le h2⟩
  obtain ⟨φ, hφ, hφc, hlt, hgt⟩ := strictMonoOn_Ioo_ivp
    (lt_min Real.pi_div_two_pos (div_pos Real.pi_pos hk0)) ha_F.1.neg
    (continuousOn_funcF_I0 hk0).1.neg
    (((tendsto_funcF_nhdsGT_zero hk0).eventually (lt_mem_nhds ha)).mono fun _ ↦ neg_lt_neg)
    ((ha_F.2.eventually_lt_atBot (2 * a - 1)).mono fun _ ↦ neg_lt_neg)
  have hφ2 : φ < Real.pi / 2 := hφ.2.trans_le (min_le_left _ _)
  have hφk : φ ∈ Ioo 0 (Real.pi / k) := ⟨hφ.1, hφ.2.trans_le (min_le_right _ _)⟩
  have hk2_of {t} (h1 : Real.pi / 2 ≤ t) (h2 : t < Real.pi / k) : k < 2 := by
    rw [lt_div_iff₀ hk0] at h2; nlinarith [Real.pi_pos]
  have h0 : polarB k a φ = 0 := (polarB_left_iff k a ⟨hφ.1, hφ2⟩).1.mpr (neg_inj.mp hφc)
  have hp : ∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ := fun θ hθ ↦
    (polarB_left_iff k a ⟨hθ.1, hθ.2.trans hφ2⟩).2.1.mpr (neg_lt_neg_iff.mp (hlt θ hθ))
  have hn : ∀ θ ∈ Ioo φ (Real.pi / k), polarB k a θ < 0 := fun θ hθ ↦ by
    rcases lt_trichotomy θ (Real.pi / 2) with h1 | rfl | h2
    · exact (polarB_left_iff k a ⟨hφ.1.trans hθ.1, h1⟩).2.2.mpr
        (neg_lt_neg_iff.mp (hgt θ ⟨hθ.1, lt_min h1 hθ.2⟩))
    · exact (polarB_pi_div_two k a).2.2 hk1 (hk2_of le_rfl hθ.2)
    · have hk2 := hk2_of h2.le hθ.2
      exact (polarB_right_iff k a ⟨h2, hθ.2.trans hpi⟩).2.2.mpr (ha.trans (((div_lt_one hk0).mpr
        hk1).trans ((one_lt_funcF_funcFCritPt hk1 hk2).trans_le
          (funcF_ge_crit_of_gt_one hk1 hk2 ⟨h2, hθ.2⟩))))
  exact ⟨unique_zero_of_signs 1 hφk h0 (fun θ hθ ↦ by simpa using hp θ hθ)
    (fun θ hθ ↦ by simpa using hn θ hθ), φ, hφk, hφ2, h0, hp, hn⟩

/-- For $\kappa \ge 2$ and $2a - 1 \ge 1/\kappa$, $b(\theta) < 0$ on $(0, \pi/\kappa)$. -/
theorem lemma_signature_b_two_le_ge {k a : ℝ} (hk : 2 ≤ k) (ha : 1 / k ≤ 2 * a - 1) :
    ∀ θ ∈ Ioo 0 (Real.pi / k), polarB k a θ < 0 := fun θ hθ ↦
  (polarB_left_iff k a ⟨hθ.1, hθ.2.trans_le
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk)⟩).2.2.mpr
      ((lt_of_strictAntiOn_tendsto_left (lemma_table_F_caseD hk).2
        (tendsto_funcF_nhdsGT_zero (by linarith)) hθ).trans_le ha)

/-- Unique zero $\varphi \in I_0$ (`+ 0 -`) of $b$ for $\kappa \ge 2$, $2a - 1 < 1/\kappa$. -/
theorem lemma_signature_b_two_le_lt {k a : ℝ} (hk : 2 ≤ k) (ha : 2 * a - 1 < 1 / k) :
    (∃! φ, φ ∈ Ioo 0 (Real.pi / k) ∧ polarB k a φ = 0) ∧
      ∃ φ ∈ Ioo 0 (Real.pi / k), polarB k a φ = 0 ∧
        (∀ θ ∈ Ioo 0 φ, 0 < polarB k a θ) ∧ ∀ θ ∈ Ioo φ (Real.pi / k), polarB k a θ < 0 := by
  obtain ⟨hu, φ, hφ, _, h0, hp, hn⟩ := lemma_signature_b_gt_one_lt_any (by linarith) ha
  exact ⟨hu, φ, hφ, h0, hp, hn⟩

end Papers.arxiv_2011_06199
