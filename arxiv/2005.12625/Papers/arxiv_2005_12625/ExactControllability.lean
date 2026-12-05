module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl, "Linearized
   Controllability Analysis of Semilinear Partial Differential Equations", arXiv:2005.12625
   (v1), https://arxiv.org/abs/2005.12625, DOI: https://doi.org/10.1016/j.ifacol.2021.06.093.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12625.Defs

import PaperLib.Analysis.Calculus.LocalSurjectivity
import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Grönwall's Lemma (Lemma 3), Local Surjectivity (Theorem 2), and Exact Controllability (Theorem 6)

Formalization of Section 2 (Theorem 2: Local Surjectivity Theorem; Lemma 3: Grönwall's Lemma) and
Section 3 Theorem 6 (`thm:ExactControllability`) of Bernd Kolar and Markus Schöberl,
*Linearized Controllability Analysis of Semilinear Partial Differential Equations*
(`arXiv:2005.12625v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12625.gronwall_integral_nondecreasing` and
  `Papers.arxiv_2005_12625.gronwall_integral_nondecreasing_zero`: integral Grönwall inequality
  on `[t₀, τ]` and `[0, τ]` with monotone nondecreasing forcing term (Lemma 3).
* `Papers.arxiv_2005_12625.local_surjectivity`: open-neighborhood local surjectivity theorem for
  continuously Fréchet differentiable maps between real Banach spaces whose Fréchet derivative at
  `x₀` is surjective (Theorem 2).
* `Papers.arxiv_2005_12625.locallyExactlyControllableOn_of_contDiffOn`: sufficient condition for
  local exact controllability of an autonomous semilinear system via continuous Fréchet
  differentiability of the controllability map near `u = 0` and exact controllability of its
  linearization at `u = 0` (Theorem 6).

## Source correspondence

* `MTNS2020_sub.tex` (`arXiv:2005.12625v1`; compiled under `ifacconf.cls` shared `thm` counter):
  - Section 2 Theorem 2 (`MTNS2020_sub.tex:194-202`, citing Abraham–Marsden–Ratiu 1988) —
    `local_surjectivity`.
  - Section 2 Lemma 3 (`MTNS2020_sub.tex:205-216`, citing Zeidler 1986) —
    `gronwall_integral_nondecreasing`, `gronwall_integral_nondecreasing_zero`.
  - Section 3 Theorem 6 (`thm:ExactControllability`, `MTNS2020_sub.tex:592-618`) —
    `locallyExactlyControllableOn_of_contDiffOn`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open PaperLib
open scoped ContDiff Topology

namespace Papers.arxiv_2005_12625

/-! ### Section 2: Grönwall's Lemma (Lemma 3) -/

section Gronwall

/-- **Lemma 3 (Integral Grönwall inequality with nondecreasing forcing on `[t₀, τ]`)**
(`MTNS2020_sub.tex:205-216`, citing Zeidler 1986): if `f : ℝ → ℝ` is continuous on `[t₀, τ]`,
`g : ℝ → ℝ` is monotone nondecreasing on `[t₀, τ]`, `0 < K`, and
`f t ≤ g t + K * ∫ s in t₀..t, f s` for all `t ∈ [t₀, τ]`, then
`f t ≤ g t * Real.exp (K * (t - t₀))` for all `t ∈ [t₀, τ]`. -/
theorem gronwall_integral_nondecreasing {f g : ℝ → ℝ} {t₀ τ K : ℝ}
    (hf : ContinuousOn f (Icc t₀ τ)) (hg : MonotoneOn g (Icc t₀ τ)) (hK : 0 < K)
    (hgron : ∀ t ∈ Icc t₀ τ, f t ≤ g t + K * ∫ s in t₀..t, f s) :
    ∀ t ∈ Icc t₀ τ, f t ≤ g t * Real.exp (K * (t - t₀)) := by
  intro t ht
  have ht₀τ : t₀ ≤ τ := ht.1.trans ht.2
  let f' : ℝ → ℝ := fun r ↦ f (t₀ + r)
  let g' : ℝ → ℝ := fun r ↦ g (t₀ + r)
  have hf'_cont : ContinuousOn f' (Icc 0 (τ - t₀)) := by
    refine hf.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦ ?_
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hf'_int : IntervalIntegrable f' volume 0 (τ - t₀) :=
    hf'_cont.intervalIntegrable_of_Icc (sub_nonneg.mpr ht₀τ)
  have hg'_mono : MonotoneOn g' (Icc 0 (τ - t₀)) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    exact hg ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
      ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩ (by linarith)
  have hgron' : ∀ r ∈ Icc 0 (τ - t₀), f' r ≤ g' r + K * ∫ s in (0 : ℝ)..r, f' s := by
    intro r hr
    have hmem : t₀ + r ∈ Icc t₀ τ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hshift : (∫ s in (0 : ℝ)..r, f (t₀ + s)) = ∫ s in t₀..(t₀ + r), f s := by
      simp_rw [add_comm t₀]
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
    calc
      f' r = f (t₀ + r) := rfl
      _ ≤ g (t₀ + r) + K * ∫ s in t₀..(t₀ + r), f s := hgron (t₀ + r) hmem
      _ = g' r + K * ∫ s in (0 : ℝ)..r, f' s := by simp only [f', g', hshift]
  have hr_mem : t - t₀ ∈ Icc 0 (τ - t₀) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  have hbound := ProbabilityTheory.le_mul_exp_of_monotoneOn_forcing_integral_gronwall
    hf'_int hK.le hg'_mono hgron' (t - t₀) hr_mem
  simpa only [f', g', add_sub_cancel] using hbound

/-- Specialization of `gronwall_integral_nondecreasing` to `t₀ = 0`: on `[0, τ]`,
`f t ≤ g t + K * ∫ s in 0..t, f s` implies `f t ≤ g t * Real.exp (K * t)`. -/
theorem gronwall_integral_nondecreasing_zero {f g : ℝ → ℝ} {τ K : ℝ}
    (hf : ContinuousOn f (Icc 0 τ)) (hg : MonotoneOn g (Icc 0 τ)) (hK : 0 < K)
    (hgron : ∀ t ∈ Icc 0 τ, f t ≤ g t + K * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 τ, f t ≤ g t * Real.exp (K * t) := by
  intro t ht
  simpa only [sub_zero] using gronwall_integral_nondecreasing hf hg hK hgron t ht

end Gronwall

/-! ### Section 2: Local Surjectivity Theorem (Theorem 2) -/

section LocalSurjectivity

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Theorem 2 (Banach-space local surjectivity theorem)** (`MTNS2020_sub.tex:194-202`, citing
Abraham–Marsden–Ratiu 1988): if `f : E → F` between real Banach spaces is continuously Fréchet
differentiable on an open set `V`, `x₀ ∈ V`, and `fderiv ℝ f x₀` is surjective, then every open
neighborhood `V₀ ⊆ V` of `x₀` contains an open neighborhood `V₁` of `x₀` whose image `f '' V₁` is
an open neighborhood `W₁` of `f x₀`. -/
theorem local_surjectivity {V V₀ : Set E} {x₀ : E} {f : E → F}
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) (hf : IsContFrechetDifferentiableOn f V)
    (hsurj : Function.Surjective (fderiv ℝ f x₀))
    (hV₀ : IsOpen V₀) (hx₀V₀ : x₀ ∈ V₀) (hV₀_sub : V₀ ⊆ V) :
    ∃ (V₁ : Set E) (W₁ : Set F),
      IsOpen V₁ ∧ x₀ ∈ V₁ ∧ V₁ ⊆ V₀ ∧ IsOpen W₁ ∧ f x₀ ∈ W₁ ∧ f '' V₁ = W₁ := by
  have hcd : ContDiffOn ℝ 1 f V := by
    change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) f V
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx ↦
      (isFrechetDifferentiableAt_iff_differentiableAt.mp (hf.1 x hx)).differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hf.2⟩
  exact LocalSurjectivity.exists_open_nhds_image_eq_of_contDiffOn
    hV hx₀ hcd hsurj hV₀ hV₀_sub hx₀V₀

end LocalSurjectivity

/-! ### Section 3: Linearized Exact Controllability (Theorem 6) -/

section ExactControllability

variable {X U : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Theorem 6 (Linearized Exact Controllability)** (`thm:ExactControllability`,
`MTNS2020_sub.tex:592-618`):
suppose the autonomous semilinear control system `x'(t) = A x(t) + f(x(t)) + B u(t)` with `f 0 = 0`
has unique mild solutions on an open neighborhood `U_set` of `0` in `L²(0, τ; U)` (`0 ≤ τ`), and
that:
- `(A1)` the controllability map `u ↦ controllabilityMap S B f τ τ u` is continuously Fréchet
  differentiable on an open neighborhood `V ⊆ U_set` of `0`;
- `(A2)` its Fréchet derivative at `u = 0` coincides with the linear reachability map
  `u ↦ ∫_0^τ S(τ - s) B u(s) ds`.

If the linearized system is exactly controllable on `[0, τ]`, then the semilinear system is
locally exactly controllable on `[0, τ]` within `U_set`. -/
theorem locallyExactlyControllableOn_of_contDiffOn
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hf0 : f 0 = 0) (hτ : 0 ≤ τ)
    (hA1 : ∃ V, IsOpen V ∧ (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) ∈ V ∧ V ⊆ U_set ∧
      IsContFrechetDifferentiableOn (controllabilityMap S B f τ τ) V)
    (hA2 : fderiv ℝ (controllabilityMap S B f τ τ) 0 =
      SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ)
    (hlin : IsLinearlyExactlyControllableOn S B τ) :
    IsLocallyExactlyControllableOn S B f τ U_set := by
  obtain ⟨V, hV_open, hV_zero, hV_sub, hV_diff⟩ := hA1
  have hmap0 : controllabilityMap S B f τ τ 0 = 0 :=
    controllabilityMap_zero_input hU hf0 ⟨hτ, le_rfl⟩
  have hsurj : Function.Surjective (fderiv ℝ (controllabilityMap S B f τ τ) 0) := by
    rw [hA2]
    exact hlin
  obtain ⟨V₁, W₁, hV₁_open, hV₁_zero, hV₁_sub, hW₁_open, hW₁_zero, himg⟩ :=
    local_surjectivity hV_open hV_zero hV_diff hsurj hV_open hV_zero Subset.rfl
  rw [hmap0] at hW₁_zero
  exact ⟨V₁, W₁, hV₁_open, hV₁_zero, hV₁_sub.trans hV_sub, hW₁_open, hW₁_zero, himg⟩

end ExactControllability

end Papers.arxiv_2005_12625
