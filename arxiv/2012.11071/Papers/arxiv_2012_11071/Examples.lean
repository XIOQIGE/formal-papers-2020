module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2012_11071.Preliminaries
public import Papers.arxiv_2012_11071.Noise
public import Papers.arxiv_2012_11071.Multiplicative
public import Papers.arxiv_2012_11071.CombinedNoise
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Proportional Feedback Impulse Cycle Stabilization: Population Models & Examples

This module formalizes Section 2's concrete population dynamics model verifications and Section
5 Examples `\label{ex:1}`–`\label{ex:3a}` of E. Braverman, J. Diblík,
A. Rodkina, and Z. Šmarda, *Stabilization of cycles for difference equations with a noisy PF
control* (`arXiv:2012.11071v1`), all proved under standard Lean axioms.

## Main declarations

- `rickerMap`, `isPFSlopeMap_ricker`, `ricker_example1_stabilization`,
  `ricker_example1_combined_stabilization`: Ricker model (`\label{eq:ricker}`,
  Example `\label{ex:1}`).
- `logisticTruncMap`, `isPFSlopeMap_logisticTrunc`: truncated logistic model (line 289).
- `quailMap`, `isPFSlopeMap_quailMap`, `quail_example2_stabilization`: bobwhite quail model
  (`\label{eq:milton}`, Example `\label{ex:2}`).
- `centeredPFOrbit`, `centeredMultPFOrbit`, `centeredMultPFOrbit_eq_add_multPFOrbit`,
  `centeredMultPFOrbit_eq_sub_multPFOrbit`, `cubicAlleeMap`, `cubicAllee_example3_properties`,
  `cubicAllee_example3a_properties`: equilibrium-centered PF control and cubic Allee-effect models.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, Section 2 lines 278–310 and Section 5 lines 1098–1580).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2012_11071

/-! ### Population Dynamics Models (Section 2 & Examples 1–2) -/

section PopulationModels

private lemma isPFSlopeMap_of_zero_ext {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hdef : ∀ x, f x = if 0 ≤ x then g x else 0)
    (hnonneg : ∀ x ≥ 0, 0 ≤ g x) (hcont : ContinuousOn g (Set.Ici 0)) (hzero : g 0 = 0)
    (hmono : StrictMonoOn g (Set.Ioc 0 b))
    (hanti : StrictAntiOn (fun x ↦ g x / x) (Set.Ioc 0 b))
    (hb_gt : b < g b) (hdiv_gt : ∀ x > b, g x / x < g b / b) :
    IsPFSlopeMap f b := by
  have hnonneg_f : ∀ x ≥ 0, f x = g x := fun x hx ↦ by simp [hdef x, hx]
  refine ⟨hb, ?_, ?_, by simp [hdef, hzero], ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [Set.mem_Ici] at hx ⊢; rw [hnonneg_f x hx]; exact hnonneg x hx
  · exact hcont.congr fun x hx ↦ hnonneg_f x (Set.mem_Ici.mp hx)
  · intro x₁ hx₁ x₂ hx₂ hlt
    rw [hnonneg_f x₁ hx₁.1.le, hnonneg_f x₂ hx₂.1.le]; exact hmono hx₁ hx₂ hlt
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only; rw [hnonneg_f x₁ hx₁.1.le, hnonneg_f x₂ hx₂.1.le]; exact hanti hx₁ hx₂ hlt
  · rw [hnonneg_f b hb.le]; exact hb_gt
  · intro x hx
    rw [hnonneg_f x (hb.trans hx).le, hnonneg_f b hb.le]; exact hdiv_gt x hx

private lemma isPFSlopeMap_of_max_mul {f q : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hdef : ∀ x, f x = if 0 ≤ x then max (x * q x) 0 else 0)
    (hq_cont : Continuous q) (hq_pos : ∀ x ∈ Set.Ioc 0 b, 0 < q x)
    (hmono : StrictMonoOn (fun x ↦ x * q x) (Set.Ioc 0 b))
    (hanti : StrictAntiOn q (Set.Ioc 0 b))
    (hq_b : 1 < q b) (hq_gt : ∀ x > b, q x < q b) :
    IsPFSlopeMap f b := by
  refine isPFSlopeMap_of_zero_ext hb hdef (fun _ _ ↦ le_max_right _ _)
    ((continuous_id.mul hq_cont).max continuous_const).continuousOn
    (by simp only [zero_mul, max_self]) ?_ ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [max_eq_left (mul_pos hx₁.1 (hq_pos x₁ hx₁)).le,
      max_eq_left (mul_pos hx₂.1 (hq_pos x₂ hx₂)).le]
    exact hmono hx₁ hx₂ hlt
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [max_eq_left (mul_pos hx₁.1 (hq_pos x₁ hx₁)).le,
      max_eq_left (mul_pos hx₂.1 (hq_pos x₂ hx₂)).le,
      mul_div_cancel_left₀ _ hx₁.1.ne', mul_div_cancel_left₀ _ hx₂.1.ne']
    exact hanti hx₁ hx₂ hlt
  · rw [max_eq_left (mul_pos hb (hq_pos b ⟨hb, le_rfl⟩)).le]
    exact lt_mul_of_one_lt_right hb hq_b
  · intro x hx
    have hx_pos : 0 < x := hb.trans hx
    rw [max_eq_left (mul_pos hb (hq_pos b ⟨hb, le_rfl⟩)).le, mul_div_cancel_left₀ _ hb.ne']
    rcases le_or_gt (x * q x) 0 with hnonpos | hpos
    · rw [max_eq_right hnonpos, zero_div]; exact zero_lt_one.trans hq_b
    · rw [max_eq_left hpos.le, mul_div_cancel_left₀ _ hx_pos.ne']; exact hq_gt x hx

/-- Zero-extended Ricker map $f_1(x) = x e^{r (1 - x)}$ on $[0, \infty)$. -/
noncomputable def rickerMap (r x : ℝ) : ℝ := if 0 ≤ x then x * Real.exp (r * (1 - x)) else 0

/-- Definitional unfolding of `rickerMap`. -/
theorem rickerMap_def (r x : ℝ) :
    rickerMap r x = if 0 ≤ x then x * Real.exp (r * (1 - x)) else 0 := rfl

@[simp]
theorem rickerMap_of_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    rickerMap r x = x * Real.exp (r * (1 - x)) := by simp [rickerMap, hx]

@[simp]
theorem rickerMap_of_neg (r : ℝ) {x : ℝ} (hx : x < 0) : rickerMap r x = 0 := by
  simp [rickerMap, not_le.mpr hx]

/-- Strict positivity of `rickerMap r` on $(0, \infty)$. -/
theorem rickerMap_pos (r : ℝ) {x : ℝ} (hx : 0 < x) : 0 < rickerMap r x := by
  rw [rickerMap_of_nonneg r hx.le]; exact mul_pos hx (Real.exp_pos _)

/-- The Ricker map satisfies `IsPFSlopeMap (rickerMap r) b` for every
$r > 1$ and $0 < b \le 1 / r$. -/
theorem isPFSlopeMap_ricker {r b : ℝ} (hr : 1 < r) (hb₁ : 0 < b) (hb₂ : b ≤ 1 / r) :
    IsPFSlopeMap (rickerMap r) b := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let g : ℝ → ℝ := fun x ↦ x * Real.exp (r * (1 - x))
  have hg_cont : Continuous g :=
    continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hg_mono : StrictMonoOn g (Set.Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hg_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hd : HasDerivAt g ((1 - r * x) * Real.exp (r * (1 - x))) x := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      have hd2 : HasDerivAt (fun t : ℝ ↦ r * (1 - t)) (-r) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).const_mul r
      convert hd1.fun_mul hd2.exp using 1; ring
    rw [hd.deriv]
    have hrx : r * x < 1 :=
      (mul_lt_mul_of_pos_left hx.2 hr_pos).trans_le ((le_div_iff₀' hr_pos).mp hb₂)
    exact mul_pos (sub_pos.mpr hrx) (Real.exp_pos _)
  refine isPFSlopeMap_of_zero_ext hb₁ (rickerMap_def r)
    (fun x hx ↦ mul_nonneg hx (Real.exp_pos _).le) hg_cont.continuousOn
    (by simp only [zero_mul]) (hg_mono.mono Set.Ioc_subset_Icc_self) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ hlt
    simp only [mul_div_cancel_left₀ _ hx₁.1.ne', mul_div_cancel_left₀ _ hx₂.1.ne',
      Real.exp_lt_exp]
    nlinarith
  · have hb_lt_one : b < 1 := hb₂.trans_lt ((div_lt_one hr_pos).mpr hr)
    have hexp : 1 < Real.exp (r * (1 - b)) := Real.one_lt_exp_iff.mpr (mul_pos hr_pos (by linarith))
    nlinarith
  · intro x hx
    simp only [mul_div_cancel_left₀ _ (hb₁.trans hx).ne', mul_div_cancel_left₀ _ hb₁.ne',
      Real.exp_lt_exp]
    nlinarith

/-- Example `\label{ex:1}`: stabilization of $3$-cycles for the Ricker map
at $r = 2.8 = 14 / 5$, threshold $b = 5 / 14$, period $k = 3$, initial state $x_0 = 1 / 2$, and
$\mathrm{Uniform}[-1, 1]$ noise (`uniformSymmMeasure`, `uniformSymmNoise`). -/
theorem ricker_example1_stabilization :
    let f := rickerMap (14 / 5)
    let b : ℝ := 5 / 14
    IsPFSlopeMap f b ∧
    (∀ x > 0, 0 < f x) ∧
    (∀ {xHat ε : ℝ}, xHat ∈ Set.Ioo 0 (pfThreshold f b 3) → 0 < ε →
      ∃ ℓMax > 0, ∀ ℓ, 0 ≤ ℓ → ℓ < ℓMax →
        ∃ m₁ : ℕ, ∀ᵐ ω ∂uniformSymmMeasure, ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ 3 →
          multPFOrbit f 3 (pfControlParam f b 3 ((f^[3]) xHat)) ℓ uniformSymmNoise (1 / 2) ω
            (m * 3 + j) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)) := by
  have hf : IsPFSlopeMap (rickerMap (14 / 5)) (5 / 14) :=
    isPFSlopeMap_ricker (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hf, fun x hx ↦ rickerMap_pos (14 / 5) hx, fun hxHat hε ↦
    isPFDensityNoise_uniformSymm.exists_noise_bound_ae_multPFOrbit_near_cycle hf
      (fun x hx ↦ rickerMap_pos (14 / 5) hx) (by decide : 1 ≤ 3) hxHat
      (by norm_num : (0 : ℝ) < 1 / 2) hε⟩

/-- Combined multiplicative and additive small-noise $3$-cycle stabilization instantiated on the
Example `\label{ex:1}` Ricker model
($r = 14 / 5$, $b = 5 / 14$, $k = 3$, $x_0 = 1 / 2$) under $\mathrm{Uniform}[-1, 1]$ noise. -/
theorem ricker_example1_combined_stabilization :
    let f := rickerMap (14 / 5)
    let b : ℝ := 5 / 14
    ∀ {xHat ε γ : ℝ}, xHat ∈ Set.Ioo 0 (pfThreshold f b 3) → 0 < ε → γ < 1 →
      ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ ℓ₁ ℓ₂ : ℝ, 0 ≤ ℓ₁ → ℓ₁ ≤ δ₁ → 0 ≤ ℓ₂ → ℓ₂ ≤ δ₂ →
        ∃ M : ℕ,
          ENNReal.ofReal γ ≤
            uniformSymmMeasure {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ 3 →
              combinedPFOrbit f 3 (pfControlParam f b 3 ((f^[3]) xHat)) ℓ₁ ℓ₂
                uniformSymmNoise (1 / 2) ω (m * 3 + j) ∈
                  Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} := by
  intro f b xHat ε γ hxHat hε hγ
  have hf : IsPFSlopeMap (rickerMap (14 / 5)) (5 / 14) :=
    isPFSlopeMap_ricker (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hmain⟩ :=
    isPFDensityNoise_uniformSymm.exists_delta_prob_ge_combinedPFOrbit_near_cycle hf
      (fun x hx ↦ rickerMap_pos (14 / 5) hx) (by decide : 1 ≤ 3) hxHat
      (by norm_num : (0 : ℝ) < 1 / 2) hε hγ
  exact ⟨δ₁, hδ₁, δ₂, hδ₂, fun ℓ₁ ℓ₂ h1 h2 h3 h4 ↦
    let ⟨M, hM, _⟩ := hmain ℓ₁ ℓ₂ h1 h2 h3 h4; ⟨M, hM⟩⟩

/-- Zero-extended truncated logistic map $f_2(x) = \max(r x (1 - x), 0)$ on $[0, \infty)$
(line 289). -/
noncomputable def logisticTruncMap (r x : ℝ) : ℝ := if 0 ≤ x then max (r * x * (1 - x)) 0 else 0

/-- Definitional unfolding of `logisticTruncMap`. -/
theorem logisticTruncMap_def (r x : ℝ) :
    logisticTruncMap r x = if 0 ≤ x then max (r * x * (1 - x)) 0 else 0 := rfl

@[simp]
theorem logisticTruncMap_of_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    logisticTruncMap r x = max (r * x * (1 - x)) 0 := by simp [logisticTruncMap, hx]

@[simp]
theorem logisticTruncMap_of_neg (r : ℝ) {x : ℝ} (hx : x < 0) : logisticTruncMap r x = 0 := by
  simp [logisticTruncMap, not_le.mpr hx]

/-- The truncated logistic map (line 289) satisfies `IsPFSlopeMap (logisticTruncMap r) b` for
every $r > 2$ and $0 < b \le 1 / 2$. -/
theorem isPFSlopeMap_logisticTrunc {r b : ℝ} (hr : 2 < r) (hb₁ : 0 < b) (hb₂ : b ≤ 1 / 2) :
    IsPFSlopeMap (logisticTruncMap r) b := by
  have hr_pos : 0 < r := by linarith
  refine isPFSlopeMap_of_max_mul (q := fun x ↦ r * (1 - x)) hb₁
    (fun x ↦ by
      simp only [logisticTruncMap_def]; split_ifs <;> simp only [mul_assoc, mul_left_comm])
    (by fun_prop) (fun x hx ↦ mul_pos hr_pos (by linarith [hx.2])) ?_
    (fun x₁ hx₁ x₂ hx₂ hlt ↦ mul_lt_mul_of_pos_left (by linarith) hr_pos)
    (by nlinarith) (fun x hx ↦ mul_lt_mul_of_pos_left (by linarith) hr_pos)
  intro x₁ hx₁ x₂ hx₂ hlt
  have hdiff : x₂ * (r * (1 - x₂)) - x₁ * (r * (1 - x₁)) =
      r * (x₂ - x₁) * (1 - x₁ - x₂) := by ring
  linarith [mul_pos (mul_pos hr_pos (sub_pos.mpr hlt)) (by linarith [hx₁.2, hx₂.2] :
    0 < 1 - x₁ - x₂)]

/-- Zero-extended bobwhite quail population map $f_3(x) = x (A + B / (1 + x^\gamma))$ on
$[0, \infty)$. -/
noncomputable def quailMap (A B γ x : ℝ) : ℝ :=
  if 0 ≤ x then x * (A + B / (1 + x ^ γ)) else 0

/-- Definitional unfolding of `quailMap`. -/
theorem quailMap_def (A B γ x : ℝ) :
    quailMap A B γ x = if 0 ≤ x then x * (A + B / (1 + x ^ γ)) else 0 := rfl

@[simp]
theorem quailMap_of_nonneg (A B γ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    quailMap A B γ x = x * (A + B / (1 + x ^ γ)) := by simp [quailMap, hx]

@[simp]
theorem quailMap_of_neg (A B γ : ℝ) {x : ℝ} (hx : x < 0) : quailMap A B γ x = 0 := by
  simp [quailMap, not_le.mpr hx]

/-- Strict positivity of `quailMap A B γ` on $(0, \infty)$ whenever $A, B > 0$. -/
theorem quailMap_pos {A B γ : ℝ} (hA : 0 < A) (hB : 0 < B) {x : ℝ} (hx : 0 < x) :
    0 < quailMap A B γ x := by
  rw [quailMap_of_nonneg A B γ hx.le]
  exact mul_pos hx (add_pos hA (div_pos hB (by linarith [Real.rpow_nonneg hx.le γ])))

/-- The bobwhite quail map satisfies `IsPFSlopeMap (quailMap A B γ) b`
whenever $A, B > 0$, $\gamma > 1$, $b > 0$, $(\gamma - 1) b^\gamma \le 1$, and
$1 < A + B / (1 + b^\gamma)$ (i.e., $b < f_3(b)$). -/
theorem isPFSlopeMap_quailMap {A B γ b : ℝ} (hA : 0 < A) (hB : 0 < B) (hγ : 1 < γ)
    (hb₁ : 0 < b) (hb₂ : (γ - 1) * b ^ γ ≤ 1) (hb₃ : 1 < A + B / (1 + b ^ γ)) :
    IsPFSlopeMap (quailMap A B γ) b := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  let g : ℝ → ℝ := fun x ↦ x * (A + B / (1 + x ^ γ))
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    continuousOn_id.mul (continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.add
        (continuous_id.rpow_const fun _ ↦ Or.inr hγ_pos.le).continuousOn)
      fun x hx ↦ by linarith [Real.rpow_nonneg (Set.mem_Ici.mp hx) γ]))
  have hg_mono : StrictMonoOn g (Set.Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b)
      (hg_cont.mono Set.Icc_subset_Ici_self) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hd : HasDerivAt g (A + B * (1 - (γ - 1) * x ^ γ) / (1 + x ^ γ) ^ 2) x := by
      have hden_ne : 1 + x ^ γ ≠ 0 := by linarith [Real.rpow_nonneg hx.1.le γ]
      have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
      have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + t ^ γ) (γ * x ^ (γ - 1)) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add hd_pow
      have hd_quot : HasDerivAt (fun t : ℝ ↦ B / (1 + t ^ γ))
          (-B * (γ * x ^ (γ - 1)) / (1 + x ^ γ) ^ 2) x := by
        simpa using (hasDerivAt_const x B).fun_div hd_den hden_ne
      have hmul : HasDerivAt g (1 * (A + B / (1 + x ^ γ)) +
          x * (0 + -B * (γ * x ^ (γ - 1)) / (1 + x ^ γ) ^ 2)) x :=
        (hasDerivAt_id x).fun_mul ((hasDerivAt_const x A).fun_add hd_quot)
      have hpow_id : x * x ^ (γ - 1) = x ^ γ := by
        rw [mul_comm, ← Real.rpow_add_one hx.1.ne', sub_add_cancel]
      convert hmul using 1
      field_simp [hden_ne]
      rw [show x * ((1 + x ^ γ) ^ 2 * 0 + -(B * γ * x ^ (γ - 1))) =
          -(B * γ * (x * x ^ (γ - 1))) by ring, hpow_id]; ring
    rw [hd.deriv]
    have hpow_lt : x ^ γ < b ^ γ := Real.rpow_lt_rpow hx.1.le hx.2 hγ_pos
    have hnum : 0 < 1 - (γ - 1) * x ^ γ := by nlinarith [sub_pos.mpr hγ]
    exact add_pos hA (div_pos (mul_pos hB hnum) (by positivity [Real.rpow_nonneg hx.1.le γ]))
  refine isPFSlopeMap_of_zero_ext hb₁ (quailMap_def A B γ)
    (fun x hx ↦ mul_nonneg hx (add_nonneg hA.le
      (div_nonneg hB.le (by linarith [Real.rpow_nonneg hx γ]))))
    hg_cont (by simp only [zero_mul]) (hg_mono.mono Set.Ioc_subset_Icc_self) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ hlt
    simp only [mul_div_cancel_left₀ _ hx₁.1.ne', mul_div_cancel_left₀ _ hx₂.1.ne']
    have hden₁ : 0 < 1 + x₁ ^ γ := by linarith [Real.rpow_nonneg hx₁.1.le γ]
    have hpow_lt : x₁ ^ γ < x₂ ^ γ := Real.rpow_lt_rpow hx₁.1.le hlt hγ_pos
    exact add_lt_add_right
      (div_lt_div_of_pos_left hB hden₁ (by linarith : 1 + x₁ ^ γ < 1 + x₂ ^ γ)) A
  · nlinarith
  · intro x hx
    simp only [mul_div_cancel_left₀ _ (hb₁.trans hx).ne', mul_div_cancel_left₀ _ hb₁.ne']
    have hden_b : 0 < 1 + b ^ γ := by linarith [Real.rpow_nonneg hb₁.le γ]
    have hpow_lt : b ^ γ < x ^ γ := Real.rpow_lt_rpow hb₁.le hx hγ_pos
    exact add_lt_add_right
      (div_lt_div_of_pos_left hB hden_b (by linarith : 1 + b ^ γ < 1 + x ^ γ)) A

/-- Example `\label{ex:2}`: stabilization of $3$-cycles for the bobwhite
quail map $f(x) = x (0.55 + 3.45 / (1 + x^9))$ at threshold $b = 1 / 2$, period $k = 3$,
initial state $x_0 = 1 / 2$, and $\mathrm{Uniform}[-1, 1]$ noise. -/
theorem quail_example2_stabilization :
    let f := quailMap (55 / 100) (345 / 100) 9
    let b : ℝ := 1 / 2
    IsPFSlopeMap f b ∧
    (∀ x > 0, 0 < f x) ∧
    (∀ {xHat ε : ℝ}, xHat ∈ Set.Ioo 0 (pfThreshold f b 3) → 0 < ε →
      ∃ ℓMax > 0, ∀ ℓ, 0 ≤ ℓ → ℓ < ℓMax →
        ∃ m₁ : ℕ, ∀ᵐ ω ∂uniformSymmMeasure, ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ 3 →
          multPFOrbit f 3 (pfControlParam f b 3 ((f^[3]) xHat)) ℓ uniformSymmNoise (1 / 2) ω
            (m * 3 + j) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)) := by
  have hpow : (1 / 2 : ℝ) ^ (9 : ℝ) = 1 / 512 := by
    rw [show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hf : IsPFSlopeMap (quailMap (55 / 100) (345 / 100) 9) (1 / 2) :=
    isPFSlopeMap_quailMap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hpow]; norm_num) (by rw [hpow]; norm_num)
  have hf_pos : ∀ x > 0, 0 < quailMap (55 / 100) (345 / 100) 9 x :=
    fun x hx ↦ quailMap_pos (by norm_num) (by norm_num) hx
  exact ⟨hf, hf_pos, fun hxHat hε ↦
    isPFDensityNoise_uniformSymm.exists_noise_bound_ae_multPFOrbit_near_cycle hf hf_pos
      (by decide : 1 ≤ 3) hxHat (by norm_num : (0 : ℝ) < 1 / 2) hε⟩

end PopulationModels

/-! ### Shifted / Target-Oriented PF Control & Cubic Allee-Effect Models (Examples 3 & 3a) -/

section CenteredPFAndAllee

/-- Deterministic target-oriented / shifted proportional feedback trajectory centered at an
equilibrium $K_1$: $x_0$ at $n = 0$ and $x_{n+1} = f(\nu x_n + (1 - \nu) K_1)$. -/
noncomputable def centeredPFOrbit (f : ℝ → ℝ) (K₁ ν x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => f (ν * centeredPFOrbit f K₁ ν x₀ n + (1 - ν) * K₁)

@[simp, grind =]
theorem centeredPFOrbit_zero (f : ℝ → ℝ) (K₁ ν x₀ : ℝ) :
    centeredPFOrbit f K₁ ν x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem centeredPFOrbit_succ (f : ℝ → ℝ) (K₁ ν x₀ : ℝ) (n : ℕ) :
    centeredPFOrbit f K₁ ν x₀ (n + 1) = f (ν * centeredPFOrbit f K₁ ν x₀ n + (1 - ν) * K₁) := rfl

/-- Shifted proportional feedback trajectory centered at $K_1$ with multiplicative noise applied
when $k \mid n$. -/
noncomputable def centeredMultPFOrbit {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (k : ℕ)
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    if k ∣ n then
      f ((ν + ℓ₁ * χ (n + 1) ω) * centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n +
        (1 - ν - ℓ₁ * χ (n + 1) ω) * K₁)
    else
      f (centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n)

@[simp, grind =]
theorem centeredMultPFOrbit_zero {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (k : ℕ)
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) :
    centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω 0 = x₀ := rfl

/-- One-step unfolding of `centeredMultPFOrbit`. -/
theorem centeredMultPFOrbit_succ {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (k : ℕ)
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) (n : ℕ) :
    centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω (n + 1) =
      if k ∣ n then
        f ((ν + ℓ₁ * χ (n + 1) ω) * centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n +
          (1 - ν - ℓ₁ * χ (n + 1) ω) * K₁)
      else
        f (centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n) := rfl

@[simp]
theorem centeredMultPFOrbit_succ_of_dvd {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) {k : ℕ}
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : k ∣ n) :
    centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω (n + 1) =
      f ((ν + ℓ₁ * χ (n + 1) ω) * centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n +
        (1 - ν - ℓ₁ * χ (n + 1) ω) * K₁) := by simp [centeredMultPFOrbit_succ, h]

@[simp]
theorem centeredMultPFOrbit_succ_of_not_dvd {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) {k : ℕ}
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : ¬ k ∣ n) :
    centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω (n + 1) =
      f (centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n) := by simp [centeredMultPFOrbit_succ, h]

/-- Right-shifted map $z \mapsto f(z + K_1) - K_1$ corresponding to the coordinate change
$x = z + K_1$ to the right of $K_1$. -/
def rightShiftMap (f : ℝ → ℝ) (K₁ z : ℝ) : ℝ := f (z + K₁) - K₁

/-- Definitional unfolding of `rightShiftMap`. -/
theorem rightShiftMap_def (f : ℝ → ℝ) (K₁ z : ℝ) : rightShiftMap f K₁ z = f (z + K₁) - K₁ := rfl

/-- Left-shifted map $y \mapsto K_1 - f(K_1 - y)$ corresponding to the coordinate change
$x = K_1 - y$ to the left of $K_1$. -/
def leftShiftMap (f : ℝ → ℝ) (K₁ y : ℝ) : ℝ := K₁ - f (K₁ - y)

/-- Definitional unfolding of `leftShiftMap`. -/
theorem leftShiftMap_def (f : ℝ → ℝ) (K₁ y : ℝ) : leftShiftMap f K₁ y = K₁ - f (K₁ - y) := rfl

/-- Exact right-shift conjugacy between `centeredMultPFOrbit` and
`multPFOrbit (rightShiftMap f K₁)` via $x_n = z_n + K_1$. -/
theorem centeredMultPFOrbit_eq_add_multPFOrbit {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (k : ℕ)
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) (n : ℕ) :
    centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n =
      multPFOrbit (rightShiftMap f K₁) k ν ℓ₁ χ (x₀ - K₁) ω n + K₁ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centeredMultPFOrbit_succ, multPFOrbit_succ, ih]
    split_ifs with h
    · rw [rightShiftMap_def, sub_add_cancel]; congr 1; ring
    · rw [rightShiftMap_def]; ring

/-- Exact left-shift conjugacy between `centeredMultPFOrbit` and
`multPFOrbit (leftShiftMap f K₁)` via $x_n = K_1 - y_n$. -/
theorem centeredMultPFOrbit_eq_sub_multPFOrbit {Ω : Type*} (f : ℝ → ℝ) (K₁ : ℝ) (k : ℕ)
    (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) (n : ℕ) :
    centeredMultPFOrbit f K₁ k ν ℓ₁ χ x₀ ω n =
      K₁ - multPFOrbit (leftShiftMap f K₁) k ν ℓ₁ χ (K₁ - x₀) ω n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centeredMultPFOrbit_succ, multPFOrbit_succ, ih]
    split_ifs with h
    · rw [leftShiftMap_def, show (ν + ℓ₁ * χ (n + 1) ω) *
          (K₁ - multPFOrbit (leftShiftMap f K₁) k ν ℓ₁ χ (K₁ - x₀) ω n) +
          (1 - ν - ℓ₁ * χ (n + 1) ω) * K₁ =
          K₁ - (ν + ℓ₁ * χ (n + 1) ω) *
            multPFOrbit (leftShiftMap f K₁) k ν ℓ₁ χ (K₁ - x₀) ω n by ring]; ring
    · rw [leftShiftMap_def]; ring

/-- Cubic Allee-effect population map $f(x) = c x^2 (1 - x)$. -/
def cubicAlleeMap (c x : ℝ) : ℝ := c * x ^ 2 * (1 - x)

/-- Definitional unfolding of `cubicAlleeMap`. -/
theorem cubicAlleeMap_def (c x : ℝ) : cubicAlleeMap c x = c * x ^ 2 * (1 - x) := rfl

private lemma deriv_cubicAlleeMap (c : ℝ) :
    deriv (cubicAlleeMap c) = fun x ↦ 2 * c * x - 3 * c * x ^ 2 := by
  ext x
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa [sq, two_mul] using (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2 * (1 - t)) (2 * c * x - 3 * c * x ^ 2) x := by
    convert (hd_sq.const_mul c).fun_mul
      (by simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)) using 1; ring
  exact hd.deriv

private lemma second_deriv_cubicAlleeMap (c : ℝ) :
    deriv (deriv (cubicAlleeMap c)) = fun x ↦ 2 * c - 6 * c * x := by
  rw [deriv_cubicAlleeMap]
  ext x
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa [sq, two_mul] using (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * c * t - 3 * c * t ^ 2) (2 * c - 6 * c * x) x := by
    convert (by simpa using (hasDerivAt_id x).const_mul (2 * c) :
      HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) x).fun_sub (hd_sq.const_mul (3 * c)) using 1
    ring
  exact hd.deriv

/-- Zero-extended shifted map $g(z) = \max(\frac{3}{2} z (1 - 3 z^2), 0)$ on $[0, \infty)$ arising
on both sides of $K_1 = 1 / 3$ for $f(x) = \frac{9}{2} x^2 (1 - x)$ in Example `\label{ex:3}`. -/
noncomputable def cubicAlleeNineHalvesShiftZeroExt (z : ℝ) : ℝ :=
  if 0 ≤ z then max ((3 / 2 : ℝ) * z * (1 - 3 * z ^ 2)) 0 else 0

/-- Definitional unfolding of `cubicAlleeNineHalvesShiftZeroExt`. -/
theorem cubicAlleeNineHalvesShiftZeroExt_def (z : ℝ) :
    cubicAlleeNineHalvesShiftZeroExt z =
      if 0 ≤ z then max ((3 / 2 : ℝ) * z * (1 - 3 * z ^ 2)) 0 else 0 := rfl

/-- On $[0, 1 / 2]$, `cubicAlleeNineHalvesShiftZeroExt` matches both the right-shifted map
$z \mapsto f(z + 1/3) - 1/3$ and the left-shifted map $y \mapsto 1/3 - f(1/3 - y)$ for
$f = \text{cubicAlleeMap } (9 / 2)$. -/
theorem cubicAlleeNineHalvesShiftZeroExt_eq_shifts {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 2) :
    cubicAlleeNineHalvesShiftZeroExt z = rightShiftMap (cubicAlleeMap (9 / 2)) (1 / 3) z ∧
    cubicAlleeNineHalvesShiftZeroExt z = leftShiftMap (cubicAlleeMap (9 / 2)) (1 / 3) z := by
  have hpos : 0 ≤ (3 / 2 : ℝ) * z * (1 - 3 * z ^ 2) := by nlinarith
  have hval : cubicAlleeNineHalvesShiftZeroExt z = (3 / 2 : ℝ) * z * (1 - 3 * z ^ 2) := by
    simp [cubicAlleeNineHalvesShiftZeroExt, hz₀, max_eq_left hpos]
  rw [hval, rightShiftMap_def, leftShiftMap_def, cubicAlleeMap_def, cubicAlleeMap_def]
  exact ⟨by ring, by ring⟩

/-- `cubicAlleeNineHalvesShiftZeroExt` satisfies `IsPFSlopeMap` at threshold $b = 1 / 6$. -/
theorem isPFSlopeMap_cubicAlleeNineHalvesShift :
    IsPFSlopeMap cubicAlleeNineHalvesShiftZeroExt (1 / 6) := by
  refine isPFSlopeMap_of_max_mul (q := fun z ↦ (3 / 2 : ℝ) * (1 - 3 * z ^ 2)) (by norm_num)
    (fun z ↦ by
      simp only [cubicAlleeNineHalvesShiftZeroExt_def]
      split_ifs <;> simp only [mul_assoc, mul_left_comm])
    (by fun_prop) (fun z hz ↦ by nlinarith [hz.1, hz.2]) ?_
    (fun z₁ hz₁ z₂ hz₂ hlt ↦ by nlinarith [hz₁.1, hz₂.1])
    (by norm_num) (fun z hz ↦ by nlinarith)
  intro z₁ hz₁ z₂ hz₂ hlt
  have hdiff : z₂ * ((3 / 2 : ℝ) * (1 - 3 * z₂ ^ 2)) - z₁ * ((3 / 2 : ℝ) * (1 - 3 * z₁ ^ 2)) =
      (3 / 2 : ℝ) * (z₂ - z₁) * (1 - 3 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)) := by ring
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) (sub_pos.mpr hlt))
    (by nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2] : 0 < 1 - 3 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))]

/-- Complete verification of Example `\label{ex:3}` (`\label{def:efx}`, $f(x) = \frac{9}{2} x^2
(1 - x)$):
1. Maximum value $2 / 3$ on $[0, 1]$ achieved at $x_{\max} = 2 / 3$.
2. Inflection point $x^* = 1 / 3$ with $f''(x) > 0$ on $(0, 1 / 3)$ and $f''(x) < 0$ on
   $(1 / 3, 1)$.
3. Equilibria $K_1 = 1 / 3$ and $K_2 = 2 / 3$, with $f'(1 / 3) = 3 / 2 > 1$.
4. For every $\nu \in (2 / 3, 1)$, `\label{eq:TOC}` possesses two positive equilibria
   $x_- \in (0, 1 / 3)$ and $x_+ \in (1 / 3, 2 / 3)$ on either side of $K_1 = 1 / 3$.
5. Both the right-shifted and left-shifted maps around $K_1 = 1 / 3$ satisfy `IsPFSlopeMap` at
   $b = 1 / 6$. -/
theorem cubicAllee_example3_properties :
    let f := cubicAlleeMap (9 / 2)
    f (2 / 3) = 2 / 3 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 2 / 3) ∧
    deriv (deriv f) (1 / 3) = 0 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 3), 0 < deriv (deriv f) x) ∧
    (∀ x ∈ Set.Ioo (1 / 3 : ℝ) 1, deriv (deriv f) x < 0) ∧
    f (1 / 3) = 1 / 3 ∧
    f (2 / 3) = 2 / 3 ∧
    deriv f (1 / 3) = 3 / 2 ∧
    (∀ ν ∈ Set.Ioo (2 / 3 : ℝ) 1,
      (∃ x_lo ∈ Set.Ioo (0 : ℝ) (1 / 3), f (ν * x_lo + (1 - ν) * (1 / 3)) = x_lo) ∧
      (∃ x_hi ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3), f (ν * x_hi + (1 - ν) * (1 / 3)) = x_hi)) ∧
    IsPFSlopeMap cubicAlleeNineHalvesShiftZeroExt (1 / 6) := by
  let f := cubicAlleeMap (9 / 2)
  have h2deriv : deriv (deriv f) = fun x ↦ 9 - 27 * x := by
    ext x; change deriv (deriv (cubicAlleeMap (9 / 2))) x = 9 - 27 * x
    rw [second_deriv_cubicAlleeMap]; ring
  refine ⟨by norm_num [f, cubicAlleeMap], ?_, ?_, ?_, ?_,
    by norm_num [f, cubicAlleeMap], by norm_num [f, cubicAlleeMap], ?_, ?_,
    isPFSlopeMap_cubicAlleeNineHalvesShift⟩
  · intro x hx; dsimp [f, cubicAlleeMap]
    linarith [mul_nonneg (sq_nonneg (3 * x - 2)) (by linarith [hx.1] : 0 ≤ 3 * x + 1)]
  · rw [h2deriv]; norm_num
  · intro x hx; rw [h2deriv]; linarith [hx.2]
  · intro x hx; rw [h2deriv]; linarith [hx.1]
  · rw [deriv_cubicAlleeMap]; norm_num
  · intro ν hν
    have hnum_pos : 0 < 3 * ν - 2 := by linarith [hν.1]
    have hden_pos : 0 < 9 * ν ^ 3 := by positivity [show (0 : ℝ) < ν by linarith [hν.1]]
    let d := Real.sqrt ((3 * ν - 2) / (9 * ν ^ 3))
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
    have hd_sq : d ^ 2 = (3 * ν - 2) / (9 * ν ^ 3) :=
      Real.sq_sqrt (div_nonneg hnum_pos.le hden_pos.le)
    have hd_lt : d < 1 / 3 := by
      have hsq_lt : d ^ 2 < (1 / 3 : ℝ) ^ 2 := by
        rw [hd_sq, div_lt_iff₀ hden_pos]
        linarith [mul_pos (sq_pos_of_pos (by linarith [hν.2] : 0 < 1 - ν))
          (by linarith : 0 < ν + 2)]
      nlinarith [hd_pos]
    have hfixed : ∀ s : ℝ, s ^ 2 = 1 →
        f (ν * (1 / 3 + s * d) + (1 - ν) * (1 / 3)) = 1 / 3 + s * d := by
      intro s hs; dsimp [f, cubicAlleeMap]
      have hcube : 9 * ν ^ 3 * d ^ 2 = 3 * ν - 2 := by rw [hd_sq, mul_div_cancel₀ _ hden_pos.ne']
      rw [show (9 / 2 : ℝ) * (ν * (1 / 3 + s * d) + (1 - ν) * (1 / 3)) ^ 2 *
          (1 - (ν * (1 / 3 + s * d) + (1 - ν) * (1 / 3))) =
          1 / 3 + (3 / 2 : ℝ) * ν * s * d - (1 / 2 : ℝ) * s * (s ^ 2) *
            (9 * ν ^ 3 * d ^ 2) * d by ring, hs, hcube]; ring
    exact ⟨⟨1 / 3 - d, ⟨by linarith, by linarith⟩, by
        simpa [sub_eq_add_neg] using hfixed (-1) (by norm_num)⟩,
      ⟨1 / 3 + d, ⟨by linarith, by linarith⟩, by simpa using hfixed 1 (by norm_num)⟩⟩

/-- Positive equilibrium $K_1 = (3 - \sqrt{3}) / 6 \in (0, 1 / 3)$ of $f(x) = 6 x^2 (1 - x)$ in
Example `\label{ex:3a}`. -/
noncomputable def cubicAlleeSixEquilibrium : ℝ := (3 - Real.sqrt 3) / 6

/-- Definitional unfolding of `cubicAlleeSixEquilibrium`. -/
theorem cubicAlleeSixEquilibrium_def : cubicAlleeSixEquilibrium = (3 - Real.sqrt 3) / 6 := rfl

/-- Zero-extended left-shifted map $y \mapsto \max(K_1 - f(K_1 - y), 0)$ around
$K_1 = (3 - \sqrt{3}) / 6$ for $f(x) = 6 x^2 (1 - x)$ in Example `\label{ex:3a}`. -/
noncomputable def cubicAlleeSixLeftShiftZeroExt (y : ℝ) : ℝ :=
  if 0 ≤ y then max (leftShiftMap (cubicAlleeMap 6) cubicAlleeSixEquilibrium y) 0 else 0

/-- Definitional unfolding of `cubicAlleeSixLeftShiftZeroExt`. -/
theorem cubicAlleeSixLeftShiftZeroExt_def (y : ℝ) :
    cubicAlleeSixLeftShiftZeroExt y =
      if 0 ≤ y then max (leftShiftMap (cubicAlleeMap 6) cubicAlleeSixEquilibrium y) 0 else 0 := rfl

private lemma sqrt3_bounds : (3 / 2 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma cubicAlleeSixLeftShift_formula (y : ℝ) :
    leftShiftMap (cubicAlleeMap 6) cubicAlleeSixEquilibrium y =
      y * (Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * y - 6 * y ^ 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hsq]
  rw [leftShiftMap_def, cubicAlleeMap_def, cubicAlleeSixEquilibrium_def,
    show (3 - Real.sqrt 3) / 6 -
      6 * ((3 - Real.sqrt 3) / 6 - y) ^ 2 * (1 - ((3 - Real.sqrt 3) / 6 - y)) =
      -(1 / 4 : ℝ) + (1 / 12 : ℝ) * Real.sqrt 3 + (1 / 12 : ℝ) * Real.sqrt 3 ^ 2 -
        (1 / 36 : ℝ) * Real.sqrt 3 ^ 3 +
        y * (Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * y - 6 * y ^ 2) +
        (Real.sqrt 3 ^ 2 - 3) * (-(1 / 2 : ℝ) * y) by ring, hsq, hcube]; ring

/-- Example `\label{ex:3a}` (`\label{def:efx6}`, $f(x) = 6 x^2 (1 - x)$):
1. $K_1 = (3 - \sqrt{3}) / 6 \in (0, 1 / 3)$ is a positive equilibrium of $f$.
2. The zero-extended left-shifted map around $K_1$ satisfies `IsPFSlopeMap` at threshold
   $b = 1 / 12$. -/
theorem cubicAllee_example3a_properties :
    cubicAlleeSixEquilibrium ∈ Set.Ioo (0 : ℝ) (1 / 3) ∧
    cubicAlleeMap 6 cubicAlleeSixEquilibrium = cubicAlleeSixEquilibrium ∧
    IsPFSlopeMap cubicAlleeSixLeftShiftZeroExt (1 / 12) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt3_bounds
  have hK_mem : cubicAlleeSixEquilibrium ∈ Set.Ioo (0 : ℝ) (1 / 3) := by
    rw [cubicAlleeSixEquilibrium_def]; exact ⟨by linarith, by linarith⟩
  have hK_fix : cubicAlleeMap 6 cubicAlleeSixEquilibrium = cubicAlleeSixEquilibrium := by
    have h0 := cubicAlleeSixLeftShift_formula 0
    rw [leftShiftMap_def, sub_zero, zero_mul, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨hK_mem, hK_fix, isPFSlopeMap_of_max_mul
    (q := fun y ↦ Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * y - 6 * y ^ 2) (by norm_num)
    (fun y ↦ by simp only [cubicAlleeSixLeftShiftZeroExt_def, cubicAlleeSixLeftShift_formula])
    (by fun_prop) (fun y hy ↦ by nlinarith [hy.1, hy.2]) ?_
    (fun y₁ hy₁ y₂ hy₂ hlt ↦ by nlinarith [hy₁.1, hy₂.1])
    (by nlinarith) (fun y hy ↦ by nlinarith)⟩
  intro y₁ hy₁ y₂ hy₂ hlt
  have hdiff : y₂ * (Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * y₂ - 6 * y₂ ^ 2) -
      y₁ * (Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * y₁ - 6 * y₁ ^ 2) =
      (y₂ - y₁) * (Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * (y₁ + y₂) -
        6 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)) := by ring
  linarith [mul_pos (sub_pos.mpr hlt) (by nlinarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2] :
    0 < Real.sqrt 3 - 3 * (Real.sqrt 3 - 1) * (y₁ + y₂) - 6 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2))]

end CenteredPFAndAllee

end Papers.arxiv_2012_11071
