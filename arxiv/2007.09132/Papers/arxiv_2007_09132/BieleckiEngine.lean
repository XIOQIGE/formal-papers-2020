module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishor D. Kucche, Sagar T. Sutar, "Analysis
   of Nonlinear Fractional Differential Equations Involving Atangana-Baleanu-Caputo Derivative",
   arXiv:2007.09132, https://arxiv.org/abs/2007.09132, DOI:
   https://doi.org/10.1016/j.chaos.2020.110556. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09132.Preliminaries

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Bielecki Contraction Engine, Cylinder, and Local Horizon (`arXiv:2007.09132v1`)

Reusable analytic infrastructure for Section 5 (and Section 6) of Kishor D. Kucche and Sagar T.
Sutar, *Analysis of Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo
Derivative*, `arXiv:2007.09132v1` (`main.tex`, lines 415–548):
the state-time cylinder $R_0$, the local existence horizon $\beta$, state-clamping extensions on
$R_0$, and Bielecki-weighted exponential norm bounds for Atangana–Baleanu and Riemann–Liouville
fractional integrals.

## Main declarations

- `Papers.arxiv_2007_09132.abCylinder`, `Papers.arxiv_2007_09132.abCylinder_def`,
  `Papers.arxiv_2007_09132.mem_abCylinder_iff`: closed state-time cylinder
  $R_0 = \{(\tau, x) : \tau \in [0, T],\, |x - \omega_0| \le b\}$.
- `Papers.arxiv_2007_09132.localExistenceHorizon`,
  `Papers.arxiv_2007_09132.localExistenceHorizon_def`,
  `Papers.arxiv_2007_09132.localExistenceHorizon_le`,
  `Papers.arxiv_2007_09132.localExistenceHorizon_pos`: local existence horizon
  $\beta = \min\bigl(T, [\Gamma(\alpha)(b B(\alpha) - M(1 - \alpha)) / M]^{1 / \alpha}\bigr)$.
- `Papers.arxiv_2007_09132.abClamp`, `Papers.arxiv_2007_09132.abClamp_def`,
  `Papers.arxiv_2007_09132.abs_abClamp_sub_le`,
  `Papers.arxiv_2007_09132.abClamp_eq_of_abs_sub_le`,
  `Papers.arxiv_2007_09132.abs_abClamp_sub_abClamp_le`,
  `Papers.arxiv_2007_09132.abClamp_lipschitz_ext`,
  `Papers.arxiv_2007_09132.continuousOn_comp_of_joint_lipschitz`: clamping onto
  $[\omega_0 - b, \omega_0 + b]$, Lipschitz extension from `abCylinder T ω₀ b` to
  $[0, S] \times \mathbb{R}$, and continuity of Nemytskii compositions.
- `Papers.arxiv_2007_09132.exists_bielecki_rate`,
  `Papers.arxiv_2007_09132.abs_atanganaBaleanuIntegral_le_of_exp_bound`,
  `Papers.arxiv_2007_09132.abs_riemannLiouvilleIntegral_sub_le_of_exp_lipschitz`: Bielecki
  exponential rate selection and weighted fractional integral bounds.

## Source correspondence

* `main.tex`:
  - Section 5, Theorem 5.2 (lines 438–442):
    `Papers.arxiv_2007_09132.abCylinder`, `Papers.arxiv_2007_09132.abCylinder_def`,
    `Papers.arxiv_2007_09132.mem_abCylinder_iff`.
  - Section 5, Theorem 5.3 (lines 473–475):
    `Papers.arxiv_2007_09132.localExistenceHorizon`,
    `Papers.arxiv_2007_09132.localExistenceHorizon_def`,
    `Papers.arxiv_2007_09132.localExistenceHorizon_le`,
    `Papers.arxiv_2007_09132.localExistenceHorizon_pos`.
  - Section 5–6 clamping and Bielecki contraction machinery:
    `Papers.arxiv_2007_09132.abClamp`, `Papers.arxiv_2007_09132.abClamp_def`,
    `Papers.arxiv_2007_09132.abs_abClamp_sub_le`,
    `Papers.arxiv_2007_09132.abClamp_eq_of_abs_sub_le`,
    `Papers.arxiv_2007_09132.abs_abClamp_sub_abClamp_le`,
    `Papers.arxiv_2007_09132.abClamp_lipschitz_ext`,
    `Papers.arxiv_2007_09132.continuousOn_comp_of_joint_lipschitz`,
    `Papers.arxiv_2007_09132.exists_bielecki_rate`,
    `Papers.arxiv_2007_09132.abs_atanganaBaleanuIntegral_le_of_exp_bound`,
    `Papers.arxiv_2007_09132.abs_riemannLiouvilleIntegral_sub_le_of_exp_lipschitz`.
-/

public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: State-Time Cylinder $R_0$ and Local Existence Horizon $\beta$ -/

section CylinderAndHorizon

/-- Closed state-time cylinder
$R_0 = \{(\tau, x) \in \mathbb{R} \times \mathbb{R} : \tau \in [0, T],\, |x - \omega_0| \le b\}$
around initial state $\omega_0$ over $[0, T]$. -/
def abCylinder (T ω₀ b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 T ∧ |p.2 - ω₀| ≤ b}

/-- Definitional unfolding of `Papers.arxiv_2007_09132.abCylinder`. -/
lemma abCylinder_def (T ω₀ b : ℝ) :
    abCylinder T ω₀ b = {p | p.1 ∈ Icc 0 T ∧ |p.2 - ω₀| ≤ b} := (rfl)

/-- Membership characterization for `Papers.arxiv_2007_09132.abCylinder`. -/
@[simp, grind =] theorem mem_abCylinder_iff {T ω₀ b : ℝ} {p : ℝ × ℝ} :
    p ∈ abCylinder T ω₀ b ↔ p.1 ∈ Icc 0 T ∧ |p.2 - ω₀| ≤ b := Iff.rfl

/-- Local existence horizon
$\beta = \min\bigl(T, [\Gamma(\alpha)(b B(\alpha) - M(1 - \alpha)) / M]^{1 / \alpha}\bigr)$
from Theorem 5.3. -/
noncomputable def localExistenceHorizon (B : ℝ → ℝ) (α T b M : ℝ) : ℝ :=
  min T ((Real.Gamma α * (b * B α - M * (1 - α)) / M) ^ (1 / α))

/-- Definitional unfolding of `Papers.arxiv_2007_09132.localExistenceHorizon`. -/
lemma localExistenceHorizon_def (B : ℝ → ℝ) (α T b M : ℝ) :
    localExistenceHorizon B α T b M =
      min T ((Real.Gamma α * (b * B α - M * (1 - α)) / M) ^ (1 / α)) := (rfl)

/-- `localExistenceHorizon B α T b M` never exceeds the ambient horizon `T`. -/
theorem localExistenceHorizon_le (B : ℝ → ℝ) (α T b M : ℝ) :
    localExistenceHorizon B α T b M ≤ T :=
  min_le_left _ _

/-- Strict positivity of `localExistenceHorizon B α T b M` when $T > 0$, $\alpha > 0$, $M > 0$,
and $M(1 - \alpha) < b B(\alpha)$. -/
theorem localExistenceHorizon_pos {B : ℝ → ℝ} {α T b M : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hM : 0 < M) (hbM : M * (1 - α) < b * B α) :
    0 < localExistenceHorizon B α T b M := by
  rw [localExistenceHorizon_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  exact lt_min hT (Real.rpow_pos_of_pos (div_pos (mul_pos hG (sub_pos.mpr hbM)) hM) _)

end CylinderAndHorizon

/-! ### Part 2: State Clamping on `abCylinder` and Nemytskii Continuity -/

section ClampingAndContinuity

/-- Clamping map onto the closed state interval $[\omega_0 - b, \omega_0 + b]$. -/
def abClamp (ω₀ b x : ℝ) : ℝ :=
  max (ω₀ - b) (min (ω₀ + b) x)

/-- Definitional unfolding of `Papers.arxiv_2007_09132.abClamp`. -/
lemma abClamp_def (ω₀ b x : ℝ) :
    abClamp ω₀ b x = max (ω₀ - b) (min (ω₀ + b) x) := (rfl)

/-- For `0 ≤ b`, `abClamp ω₀ b x` always lies within distance `b` of `ω₀`. -/
theorem abs_abClamp_sub_le {ω₀ b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |abClamp ω₀ b x - ω₀| ≤ b := by
  have hx : abClamp ω₀ b x ∈ Icc (ω₀ - b) (ω₀ + b) :=
    (projIcc (ω₀ - b) (ω₀ + b) (by linarith) x).2
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- `abClamp ω₀ b` acts as the identity on `{x | |x - ω₀| ≤ b}`. -/
theorem abClamp_eq_of_abs_sub_le {ω₀ b x : ℝ} (hx : |x - ω₀| ≤ b) :
    abClamp ω₀ b x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [abClamp, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- `abClamp ω₀ b` is 1-Lipschitz on `ℝ`. -/
theorem abs_abClamp_sub_abClamp_le (ω₀ b x y : ℝ) :
    |abClamp ω₀ b x - abClamp ω₀ b y| ≤ |x - y| := by
  have hmin : ∀ p q : ℝ, |min (ω₀ + b) p - min (ω₀ + b) q| ≤ |p - q| := by
    intro p q
    rcases le_total (ω₀ + b) p with hp | hp <;> rcases le_total (ω₀ + b) q with hq | hq
    · simp [min_eq_left hp, min_eq_left hq]
    · rw [min_eq_left hp, min_eq_right hq, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hp, min_eq_left hq, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hp, min_eq_right hq]
  have hmax : ∀ p q : ℝ, |max (ω₀ - b) p - max (ω₀ - b) q| ≤ |p - q| := by
    intro p q
    rcases le_total (ω₀ - b) p with hp | hp <;> rcases le_total (ω₀ - b) q with hq | hq
    · simp [max_eq_right hp, max_eq_right hq]
    · rw [max_eq_right hp, max_eq_left hq, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hp, max_eq_right hq, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hp, max_eq_left hq]
  exact (hmax _ _).trans (hmin x y)

/-- Clamping extension preserves joint Lipschitz regularity from `abCylinder T ω₀ b` to all of
`[0, S] × ℝ` for `S ≤ T`, with nonnegative constants `max L₁ 0` and `max L₂ 0`. -/
theorem abClamp_lipschitz_ext {S T ω₀ b L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hST : S ≤ T) (hb : 0 ≤ b)
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    {τ₁ : ℝ} (h₁ : τ₁ ∈ Icc 0 S) {τ₂ : ℝ} (h₂ : τ₂ ∈ Icc 0 S) (x y : ℝ) :
    |f τ₁ (abClamp ω₀ b x) - f τ₂ (abClamp ω₀ b y)| ≤
      max L₁ 0 * |τ₁ - τ₂| + max L₂ 0 * |x - y| := by
  have hp : (τ₁, abClamp ω₀ b x) ∈ abCylinder T ω₀ b :=
    mem_abCylinder_iff.mpr ⟨⟨h₁.1, h₁.2.trans hST⟩, abs_abClamp_sub_le hb x⟩
  have hq : (τ₂, abClamp ω₀ b y) ∈ abCylinder T ω₀ b :=
    mem_abCylinder_iff.mpr ⟨⟨h₂.1, h₂.2.trans hST⟩, abs_abClamp_sub_le hb y⟩
  have h1 : L₁ * |τ₁ - τ₂| ≤ max L₁ 0 * |τ₁ - τ₂| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h2 : L₂ * |abClamp ω₀ b x - abClamp ω₀ b y| ≤ max L₂ 0 * |x - y| :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (abs_abClamp_sub_abClamp_le ω₀ b x y) (le_max_right _ _))
  linarith [hf_lip _ hp _ hq]

/-- Composition of a jointly Lipschitz nonlinearity `f` on `[0, S] × ℝ` with a continuous trajectory
`u` on `[0, S]` is continuous on `[0, S]`. -/
theorem continuousOn_comp_of_joint_lipschitz {S L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hf_lip : ∀ τ₁ ∈ Icc 0 S, ∀ τ₂ ∈ Icc 0 S, ∀ x y : ℝ,
      |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|)
    (hu : ContinuousOn u (Icc 0 S)) :
    ContinuousOn (fun σ ↦ f σ (u σ)) (Icc 0 S) := by
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  let M₁ : ℝ := max L₁ 0 + 1
  let M₂ : ℝ := max L₂ 0 + 1
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₂ : 0 < M₂ := by dsimp [M₂]; positivity
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.continuousOn_iff.mp hu τ₀ hτ₀ (ε / (2 * M₂))
    (div_pos hε (by positivity))
  refine ⟨min (ε / (2 * M₁)) δ_u, lt_min (div_pos hε (by positivity)) hδ_u_pos, fun τ hτ hd ↦ ?_⟩
  have hd1 : |τ - τ₀| < ε / (2 * M₁) := by
    simpa only [Real.dist_eq] using hd.trans_le (min_le_left _ _)
  have hd2 : |u τ - u τ₀| < ε / (2 * M₂) := by
    simpa only [Real.dist_eq] using hδ_u τ hτ (hd.trans_le (min_le_right _ _))
  rw [Real.dist_eq]
  have h1 : L₁ ≤ M₁ := by dsimp [M₁]; linarith [le_max_left L₁ 0]
  have h2 : L₂ ≤ M₂ := by dsimp [M₂]; linarith [le_max_left L₂ 0]
  calc |f τ (u τ) - f τ₀ (u τ₀)|
      ≤ L₁ * |τ - τ₀| + L₂ * |u τ - u τ₀| := hf_lip τ hτ τ₀ hτ₀ (u τ) (u τ₀)
    _ ≤ M₁ * |τ - τ₀| + M₂ * |u τ - u τ₀| := by
        nlinarith [abs_nonneg (τ - τ₀), abs_nonneg (u τ - u τ₀)]
    _ < M₁ * (ε / (2 * M₁)) + M₂ * (ε / (2 * M₂)) :=
        add_lt_add (mul_lt_mul_of_pos_left hd1 hM₁) (mul_lt_mul_of_pos_left hd2 hM₂)
    _ = ε := by field_simp [hM₁.ne', hM₂.ne']; ring

end ClampingAndContinuity

/-! ### Part 3: Bielecki Exponential Rate and Weighted Fractional Integral Bounds -/

section BieleckiEstimates

private lemma integral_rpow_mul_exp_neg_mul_Ioo_le {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (z : ℝ) :
    ∫ v in Ioo 0 z, v ^ (α - 1) * Real.exp (-(μ * v)) ≤ μ ^ (-α) * Real.Gamma α := by
  have hint : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-(μ * v))) (Ioi 0) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hα hμ le_rfl
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-(μ * v)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v (hv : 0 < v) ↦
      mul_nonneg (Real.rpow_pos_of_pos hv _).le (Real.exp_pos _).le)
  have hle := setIntegral_mono_set hint hnn
    (Filter.Eventually.of_forall fun _ (hv : _ ∈ Ioo 0 z) ↦ hv.1)
  rwa [Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hα hμ] at hle

/-- Existence of a positive Bielecki exponential weight `μ > 0` yielding a strict contraction
factor `((1 - α) / B + (α / B) * μ ^ (-α)) * K₂ < 1` under the sub-critical threshold
`K₂ < B / (1 - α)`. -/
theorem exists_bielecki_rate {B α K₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hK₂0 : 0 ≤ K₂) (hK₂ : K₂ < B / (1 - α)) :
    ∃ μ > 0, ((1 - α) / B + (α / B) * μ ^ (-α)) * K₂ < 1 := by
  rcases eq_or_lt_of_le hK₂0 with rfl | hK₂_pos
  · exact ⟨1, zero_lt_one, by simp⟩
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hlt1 : (1 - α) * K₂ / B < 1 :=
      (div_lt_one hB).mpr (by linarith [(lt_div_iff₀ h1α).mp hK₂])
    let δ : ℝ := (1 - (1 - α) * K₂ / B) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let A : ℝ := α * K₂ / (δ * B)
    have hA : 0 < A := div_pos (mul_pos hα0 hK₂_pos) (mul_pos hδ hB)
    refine ⟨A ^ (1 / α), Real.rpow_pos_of_pos hA _, ?_⟩
    have hpow : (A ^ (1 / α)) ^ (-α) = δ * B / (α * K₂) := by
      rw [← Real.rpow_mul hA.le, show 1 / α * -α = -1 by field_simp [hα0.ne'],
        Real.rpow_neg_one, inv_div]
    rw [hpow, show ((1 - α) / B + α / B * (δ * B / (α * K₂))) * K₂ =
        (1 - α) * K₂ / B + δ by field_simp [hB.ne', hα0.ne', hK₂_pos.ne']]
    dsimp [δ]; linarith

/-- Bielecki-weighted pointwise upper bound on the Atangana–Baleanu fractional integral
`atanganaBaleanuIntegral B α 0 g τ` when `|g σ| ≤ C * Real.exp (μ * σ)` on `[0, S]`. -/
theorem abs_atanganaBaleanuIntegral_le_of_exp_bound
    {B α S μ C τ : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ) (hτ : τ ∈ Icc 0 S) (hC : 0 ≤ C)
    (hg_le : ∀ σ ∈ Icc 0 S, |g σ| ≤ C * Real.exp (μ * σ)) :
    |atanganaBaleanuIntegral B α 0 g τ| ≤
      ((1 - α) / B + (α / B) * μ ^ (-α)) * C * Real.exp (μ * τ) := by
  have hrl : |riemannLiouvilleIntegral α 0 g τ| ≤ μ ^ (-α) * C * Real.exp (μ * τ) := by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp [mul_nonneg (Real.rpow_pos_of_pos hμ _).le hC]
    · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
      have hpow_sh : IntervalIntegrable (fun σ : ℝ ↦ (τ - σ) ^ (α - 1)) volume 0 τ := by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ) (r := α - 1)
            (by linarith)).comp_sub_left τ).symm
      have hexp_cont : ContinuousOn (fun σ : ℝ ↦ Real.exp (-(μ * (τ - σ)))) (uIcc 0 τ) :=
        (Real.continuous_exp.comp (continuous_neg.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
      have hdom_shift : IntegrableOn
          (fun σ : ℝ ↦ (C * Real.exp (μ * τ) / Real.Gamma α) *
            ((τ - σ) ^ (α - 1) * Real.exp (-(μ * (τ - σ))))) (Ioo 0 τ) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ_pos.le).mp
          (hpow_sh.mul_continuousOn hexp_cont)).const_mul _
      rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
      calc ‖∫ σ in Ioo 0 τ, ((τ - σ) ^ (α - 1) / Real.Gamma α) • g σ‖
          ≤ ∫ σ in Ioo 0 τ, (C * Real.exp (μ * τ) / Real.Gamma α) *
              ((τ - σ) ^ (α - 1) * Real.exp (-(μ * (τ - σ)))) := by
            refine norm_integral_le_of_norm_le hdom_shift ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
            have hτσ : 0 < τ - σ := sub_pos.mpr hσ.2
            have hker : 0 < (τ - σ) ^ (α - 1) / Real.Gamma α :=
              div_pos (Real.rpow_pos_of_pos hτσ _) hG
            have hexp_eq : Real.exp (μ * σ) =
                Real.exp (μ * τ) * Real.exp (-(μ * (τ - σ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hker]
            calc (τ - σ) ^ (α - 1) / Real.Gamma α * |g σ|
                ≤ (τ - σ) ^ (α - 1) / Real.Gamma α * (C * Real.exp (μ * σ)) :=
                  mul_le_mul_of_nonneg_left (hg_le σ ⟨hσ.1.le, hσ.2.le.trans hτ.2⟩) hker.le
              _ = (C * Real.exp (μ * τ) / Real.Gamma α) *
                    ((τ - σ) ^ (α - 1) * Real.exp (-(μ * (τ - σ)))) := by rw [hexp_eq]; ring
        _ = (C * Real.exp (μ * τ) / Real.Gamma α) *
              ∫ v in Ioo 0 τ, v ^ (α - 1) * Real.exp (-(μ * v)) := by
            rw [integral_const_mul]; congr 1
            rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hτ_pos.le,
              ← intervalIntegral.integral_of_le hτ_pos.le]
            simpa [sub_self] using intervalIntegral.integral_comp_sub_left
              (fun v ↦ v ^ (α - 1) * Real.exp (-(μ * v))) τ (a := 0) (b := τ)
        _ ≤ (C * Real.exp (μ * τ) / Real.Gamma α) * (μ ^ (-α) * Real.Gamma α) :=
            mul_le_mul_of_nonneg_left
              (integral_rpow_mul_exp_neg_mul_Ioo_le hα0 hμ τ) (by positivity)
        _ = μ ^ (-α) * C * Real.exp (μ * τ) := by field_simp [hG.ne']
  have h1α_nn : 0 ≤ (1 - α) / B := div_nonneg (sub_pos.mpr hα1).le hB.le
  have hαB_nn : 0 ≤ α / B := div_nonneg hα0.le hB.le
  rw [atanganaBaleanuIntegral_def]; simp only [smul_eq_mul]
  calc |(1 - α) / B * g τ + α / B * riemannLiouvilleIntegral α 0 g τ|
      ≤ |(1 - α) / B * g τ| + |α / B * riemannLiouvilleIntegral α 0 g τ| := abs_add_le _ _
    _ = (1 - α) / B * |g τ| + α / B * |riemannLiouvilleIntegral α 0 g τ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1α_nn, abs_of_nonneg hαB_nn]
    _ ≤ (1 - α) / B * (C * Real.exp (μ * τ)) +
          α / B * (μ ^ (-α) * C * Real.exp (μ * τ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hg_le τ hτ) h1α_nn)
          (mul_le_mul_of_nonneg_left hrl hαB_nn)
    _ = ((1 - α) / B + (α / B) * μ ^ (-α)) * C * Real.exp (μ * τ) := by ring

private lemma intervalIntegrable_rpow_mul_sub_zero
    {α S z : ℝ} {g : ℝ → ℝ} (hα : 0 < α) (hz : z ∈ Icc 0 S) (hg : ContinuousOn g (Icc 0 S)) :
    IntervalIntegrable (fun v : ℝ ↦ (v ^ (α - 1) / Real.Gamma α) * g (z - v)) volume 0 z := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz.1]
  have hcont : ContinuousOn (fun v : ℝ ↦ g (z - v)) (Icc 0 z) :=
    hg.comp (continuousOn_const.sub continuousOn_id) fun v hv ↦
      ⟨by linarith [hv.2], by linarith [hv.1, hz.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hpow : IntegrableOn (fun v : ℝ ↦ (M / Real.Gamma α) * v ^ (α - 1)) (Ioo 0 z) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hz.1).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ (v ^ (α - 1) / Real.Gamma α) * g (z - v)) (volume.restrict (Ioo 0 z)) :=
    (((measurable_id.pow_const (α - 1)).div_const _).aestronglyMeasurable).mul
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
  refine hpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hker : 0 < v ^ (α - 1) / Real.Gamma α := div_pos (Real.rpow_pos_of_pos hv.1 _) hG
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hker]
  calc v ^ (α - 1) / Real.Gamma α * |g (z - v)|
      ≤ v ^ (α - 1) / Real.Gamma α * M :=
        mul_le_mul_of_nonneg_left (hM v (Ioo_subset_Icc_self hv)) hker.le
    _ = (M / Real.Gamma α) * v ^ (α - 1) := by ring

/-- Bielecki-weighted Lipschitz increment preservation for the Riemann–Liouville fractional
integral `riemannLiouvilleIntegral α 0 g` when `g` is continuous on `[0, S]`, vanishes at `0`,
and satisfies an exponentially weighted Lipschitz bound. -/
theorem abs_riemannLiouvilleIntegral_sub_le_of_exp_lipschitz
    {α S μ D τ₁ τ₂ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hg_cont : ContinuousOn g (Icc 0 S)) (hg0 : g 0 = 0)
    (hg_lip : ∀ s₁ ∈ Icc 0 S, ∀ s₂ ∈ Icc 0 S, s₁ ≤ s₂ →
      |g s₂ - g s₁| ≤ D * Real.exp (μ * s₂) * (s₂ - s₁))
    (hτ₁ : τ₁ ∈ Icc 0 S) (hτ₂ : τ₂ ∈ Icc 0 S) (hτ₁₂ : τ₁ ≤ τ₂) :
    |riemannLiouvilleIntegral α 0 g τ₂ - riemannLiouvilleIntegral α 0 g τ₁| ≤
      μ ^ (-α) * D * Real.exp (μ * τ₂) * (τ₂ - τ₁) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hrl_eq : ∀ {z : ℝ}, 0 ≤ z → riemannLiouvilleIntegral α 0 g z =
      ∫ v in (0 : ℝ)..z, (v ^ (α - 1) / Real.Gamma α) * g (z - v) := fun {z} hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp
    · have hsh := intervalIntegral.integral_comp_sub_left
        (fun v ↦ (v ^ (α - 1) / Real.Gamma α) * g (z - v)) z (a := 0) (b := z)
      simp only [sub_self, sub_zero, sub_sub_cancel] at hsh
      rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlt.le]
      simpa only [smul_eq_mul] using hsh
  rw [hrl_eq hτ₂.1, hrl_eq hτ₁.1]
  have hi₂ := intervalIntegrable_rpow_mul_sub_zero hα hτ₂ hg_cont
  have hi₁ := intervalIntegrable_rpow_mul_sub_zero hα hτ₁ hg_cont
  have hi₂_left := hi₂.mono_set (by
    rw [uIcc_of_le hτ₁.1, uIcc_of_le hτ₂.1]; exact Icc_subset_Icc_right hτ₁₂)
  have hi₂_right := hi₂.mono_set (by
    rw [uIcc_of_le hτ₁₂, uIcc_of_le hτ₂.1]; exact Icc_subset_Icc_left hτ₁.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₂_left hi₂_right, add_sub_right_comm,
    ← intervalIntegral.integral_sub hi₂_left hi₁]
  have hcongr : (∫ v in (0 : ℝ)..τ₁,
      (v ^ (α - 1) / Real.Gamma α) * g (τ₂ - v) -
        (v ^ (α - 1) / Real.Gamma α) * g (τ₁ - v)) =
      ∫ v in (0 : ℝ)..τ₁, (v ^ (α - 1) / Real.Gamma α) * (g (τ₂ - v) - g (τ₁ - v)) :=
    intervalIntegral.integral_congr fun _ _ ↦ (mul_sub _ _ _).symm
  rw [hcongr, ← Real.norm_eq_abs]
  let c : ℝ := D * Real.exp (μ * τ₂) * (τ₂ - τ₁) / Real.Gamma α
  have hc : 0 ≤ c := by dsimp [c]; have : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hτ₁₂; positivity
  have hdom : IntervalIntegrable
      (fun v : ℝ ↦ c * (v ^ (α - 1) * Real.exp (-(μ * v)))) volume 0 τ₂ := by
    have hpow : IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 1)) volume 0 τ₂ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hexp_cont : ContinuousOn (fun v : ℝ ↦ Real.exp (-(μ * v))) (uIcc 0 τ₂) :=
      (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul continuous_id))).continuousOn
    exact (hpow.mul_continuousOn hexp_cont).const_mul c
  have hdom1 := hdom.mono_set (by
    rw [uIcc_of_le hτ₁.1, uIcc_of_le hτ₂.1]; exact Icc_subset_Icc_right hτ₁₂)
  have hdom2 := hdom.mono_set (by
    rw [uIcc_of_le hτ₁₂, uIcc_of_le hτ₂.1]; exact Icc_subset_Icc_left hτ₁.1)
  have hb1 : ‖∫ v in (0 : ℝ)..τ₁, (v ^ (α - 1) / Real.Gamma α) * (g (τ₂ - v) - g (τ₁ - v))‖ ≤
      ∫ v in (0 : ℝ)..τ₁, c * (v ^ (α - 1) * Real.exp (-(μ * v))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hτ₁.1 ?_ hdom1
    filter_upwards with v hv
    have hker : 0 < v ^ (α - 1) / Real.Gamma α := div_pos (Real.rpow_pos_of_pos hv.1 _) hG
    have hlip := hg_lip (τ₁ - v) ⟨by linarith [hv.2], by linarith [hv.1, hτ₁.2]⟩
      (τ₂ - v) ⟨by linarith [hv.2, hτ₁₂], by linarith [hv.1, hτ₂.2]⟩ (by linarith)
    have hexp_eq : Real.exp (μ * (τ₂ - v)) = Real.exp (μ * τ₂) * Real.exp (-(μ * v)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show τ₂ - v - (τ₁ - v) = τ₂ - τ₁ by ring, hexp_eq] at hlip
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hker]
    calc v ^ (α - 1) / Real.Gamma α * |g (τ₂ - v) - g (τ₁ - v)|
        ≤ v ^ (α - 1) / Real.Gamma α *
            (D * (Real.exp (μ * τ₂) * Real.exp (-(μ * v))) * (τ₂ - τ₁)) :=
          mul_le_mul_of_nonneg_left hlip hker.le
      _ = c * (v ^ (α - 1) * Real.exp (-(μ * v))) := by dsimp [c]; ring
  have hb2 : ‖∫ v in τ₁..τ₂, (v ^ (α - 1) / Real.Gamma α) * g (τ₂ - v)‖ ≤
      ∫ v in τ₁..τ₂, c * (v ^ (α - 1) * Real.exp (-(μ * v))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hτ₁₂ ?_ hdom2
    filter_upwards with v hv
    have hv_pos : 0 < v := lt_of_le_of_lt hτ₁.1 hv.1
    have hker : 0 < v ^ (α - 1) / Real.Gamma α := div_pos (Real.rpow_pos_of_pos hv_pos _) hG
    have hlip := hg_lip 0 ⟨le_rfl, hτ₁.1.trans hτ₁.2⟩ (τ₂ - v)
      ⟨by linarith [hv.2], by linarith [hv_pos, hτ₂.2]⟩ (by linarith [hv.2])
    rw [hg0, sub_zero, sub_zero] at hlip
    have hexp_eq : Real.exp (μ * (τ₂ - v)) = Real.exp (μ * τ₂) * Real.exp (-(μ * v)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hg_bd : |g (τ₂ - v)| ≤ D * (Real.exp (μ * τ₂) * Real.exp (-(μ * v))) * (τ₂ - τ₁) := by
      rw [hexp_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hv.1]) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hker]
    calc v ^ (α - 1) / Real.Gamma α * |g (τ₂ - v)|
        ≤ v ^ (α - 1) / Real.Gamma α *
            (D * (Real.exp (μ * τ₂) * Real.exp (-(μ * v))) * (τ₂ - τ₁)) :=
          mul_le_mul_of_nonneg_left hg_bd hker.le
      _ = c * (v ^ (α - 1) * Real.exp (-(μ * v))) := by dsimp [c]; ring
  calc ‖(∫ v in (0 : ℝ)..τ₁, (v ^ (α - 1) / Real.Gamma α) * (g (τ₂ - v) - g (τ₁ - v))) +
        ∫ v in τ₁..τ₂, (v ^ (α - 1) / Real.Gamma α) * g (τ₂ - v)‖
      ≤ ‖∫ v in (0 : ℝ)..τ₁, (v ^ (α - 1) / Real.Gamma α) * (g (τ₂ - v) - g (τ₁ - v))‖ +
        ‖∫ v in τ₁..τ₂, (v ^ (α - 1) / Real.Gamma α) * g (τ₂ - v)‖ := norm_add_le _ _
    _ ≤ (∫ v in (0 : ℝ)..τ₁, c * (v ^ (α - 1) * Real.exp (-(μ * v)))) +
        ∫ v in τ₁..τ₂, c * (v ^ (α - 1) * Real.exp (-(μ * v))) := add_le_add hb1 hb2
    _ = c * ∫ v in Ioo 0 τ₂, v ^ (α - 1) * Real.exp (-(μ * v)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hdom1 hdom2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτ₂.1,
          integral_Ioc_eq_integral_Ioo]
    _ ≤ c * (μ ^ (-α) * Real.Gamma α) :=
        mul_le_mul_of_nonneg_left (integral_rpow_mul_exp_neg_mul_Ioo_le hα hμ τ₂) hc
    _ = μ ^ (-α) * D * Real.exp (μ * τ₂) * (τ₂ - τ₁) := by dsimp [c]; field_simp [hG.ne']

end BieleckiEstimates

end Papers.arxiv_2007_09132
