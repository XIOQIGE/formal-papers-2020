module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2012_14175.Continuability
public import Papers.arxiv_2012_14175.HadamardProduct
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.Monodromy
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Adapted Deformations and Analytic Continuation of the Hadamard Product

This module formalizes Definition 2.2 (`IsAdaptedDeformation`, with the repaired locally Lipschitz
and joint-continuity hypotheses), telescoping local-primitive Cauchy invariance for close
absolutely continuous loops, and Lemma 2.3 from Section 2 of
*Hadamard Product and Resurgence Theory* (`arXiv:2012.14175v1`, lines 1395–1497).

## Main declarations

* `Papers.«arxiv-2012.14175».IsAdaptedDeformation`: Definition 2.2 of a deformation `(Ψ_t)_{t ∈ I}`
  adapted to `γ`, together with `IsAdaptedDeformation.not_mem_A` (Eq. `(2.10)`) and
  `IsAdaptedDeformation.div_not_mem_B` (Eq. `(2.11)`).
* `Papers.«arxiv-2012.14175».integral_eq_integral_of_close_absolutelyContinuous_loops`: Cauchy
  invariance of contour integrals for two close closed `AbsolutelyContinuousOnInterval` loops via
  local primitives (`DifferentiableOn.isExactOn_ball`) and uniform subdivision.
* `Papers.«arxiv-2012.14175».hadamardMul_deformed_contour_continuation` and
  `Papers.«arxiv-2012.14175».continuesAlong_hadamardMul_of_isAdaptedDeformation`: Lemma 2.3,
  constructing the analytic continuation of `(hadamardMul f g).evalAt` along `γ` via deformed
  contour integrals over `Ψ_t(C_ρ)`.

## Source correspondence

* Section 2 (`arXiv:2012.14175v1`, lines 1395–1497): Definition 2.2 and Lemma 2.3.

## Formalization notes

* Definition 2.2 in `arXiv:2012.14175v1` states global Lipschitz continuity of `Ψ_t` and omits
  joint continuity of `(t, ζ) ↦ Ψ_t(ζ)` on `I × ℂ`; here `IsAdaptedDeformation` uses
  `LocallyLipschitz (Ψ t)` and `Continuous (fun p : I × ℂ ↦ Ψ p.1 p.2)`.
-/

public section

open Complex Filter MeasureTheory Metric PowerSeries Set Topology unitInterval
open scoped ENNReal Interval NNReal Real

namespace Papers.arxiv_2012_14175

section AdaptedDeformation

/-- **Definition 2.2**: a deformation of the identity adapted to a path
`γ : I → ℂ` with respect to singular sets `A, B ⊆ ℂ` is a family `(Ψ_t)_{t ∈ I}` of locally
Lipschitz homeomorphisms of `ℂ`, jointly continuous on `I × ℂ`, starting at `Ψ_0 = id_ℂ`, fixing
`{0} ∪ (A \ {0})`, and sending `γ(0) / β` to `γ(t) / β` for every `β ∈ B \ {0}`. -/
structure IsAdaptedDeformation (A B : Set ℂ) (γ : I → ℂ) (Ψ : I → ℂ ≃ₜ ℂ) : Prop where
  /-- Each time slice `Ψ t` is locally Lipschitz on `ℂ`. -/
  locallyLipschitz : ∀ t : I, LocallyLipschitz (Ψ t)
  /-- The deformation is jointly continuous on `I × ℂ`. -/
  continuous_uncurry : Continuous (fun p : I × ℂ ↦ Ψ p.1 p.2)
  /-- At `t = 0`, `Ψ 0` is the identity homeomorphism of `ℂ`. -/
  init_id : Ψ 0 = Homeomorph.refl ℂ
  /-- Every `Ψ t` fixes `0` and `A \ {0}`. -/
  fix_A : ∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, Ψ t α = α
  /-- Every `Ψ t` maps `γ 0 / β` to `γ t / β` for `β ∈ B \ {0}`. -/
  map_B : ∀ β ∈ B \ {0}, ∀ t : I, Ψ t (γ 0 / β) = γ t / β

namespace IsAdaptedDeformation

/-- Every slice `Ψ t` of an adapted deformation fixes `0`. -/
theorem map_zero {A B : Set ℂ} {γ : I → ℂ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hΨ : IsAdaptedDeformation A B γ Ψ) (t : I) : Ψ t 0 = 0 :=
  hΨ.fix_A 0 (Or.inl rfl) t

/-- Every slice `Ψ t` of an adapted deformation maps nonzero points to nonzero points. -/
theorem ne_zero {A B : Set ℂ} {γ : I → ℂ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hΨ : IsAdaptedDeformation A B γ Ψ) {ζ : ℂ} (hζ : ζ ≠ 0) (t : I) : Ψ t ζ ≠ 0 :=
  fun h ↦ hζ ((Ψ t).injective (h.trans (hΨ.map_zero t).symm))

/-- **Condition Eq. `(2.10)`**: if `ζ ∉ A`, then `Ψ t ζ ∉ A` for all `t ∈ I`. -/
theorem not_mem_A {A B : Set ℂ} {γ : I → ℂ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hΨ : IsAdaptedDeformation A B γ Ψ) {ζ : ℂ} (hζ : ζ ∉ A) (t : I) : Ψ t ζ ∉ A := by
  intro hmem
  have hmem' : Ψ t ζ ∈ ({(0 : ℂ)} ∪ (A \ {0})) := by
    rcases eq_or_ne (Ψ t ζ) 0 with h0 | hne
    · exact Or.inl h0
    · exact Or.inr ⟨hmem, hne⟩
  have heq : Ψ t ζ = ζ := (Ψ t).injective (hΨ.fix_A _ hmem' t)
  exact hζ (heq ▸ hmem)

/-- **Condition Eq. `(2.11)`**: if `ζ ≠ 0` and `γ 0 / ζ ∉ B \ {0}`, then `Ψ t ζ ≠ 0` and
`γ t / Ψ t ζ ∉ B \ {0}` for all `t ∈ I`. -/
theorem div_not_mem_B {A B : Set ℂ} {γ : I → ℂ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hΨ : IsAdaptedDeformation A B γ Ψ) {ζ : ℂ} (hζ : ζ ≠ 0) (hB : γ 0 / ζ ∉ B \ {0})
    (t : I) : Ψ t ζ ≠ 0 ∧ γ t / Ψ t ζ ∉ B \ {0} := by
  have hΨζ : Ψ t ζ ≠ 0 := hΨ.ne_zero hζ t
  refine ⟨hΨζ, fun hmem ↦ hB ?_⟩
  set β : ℂ := γ t / Ψ t ζ
  have hβ0 : β ≠ 0 := hmem.2
  have hdiv : Ψ t ζ = γ t / β := by
    rw [eq_div_iff hβ0]
    exact mul_div_cancel₀ (γ t) hΨζ
  have heq : γ 0 / β = ζ := (Ψ t).injective ((hΨ.map_B β hmem t).trans hdiv.symm)
  have hβ_eq : γ 0 / ζ = β := by
    rw [div_eq_iff hζ, mul_comm]
    exact (div_eq_iff hβ0).mp heq
  rwa [hβ_eq]

private lemma absolutelyContinuousOnInterval_comp {A B : Set ℂ} {γ : I → ℂ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hΨ : IsAdaptedDeformation A B γ Ψ) (t : I) {ζ₀ : ℝ → ℂ}
    (hζ₀ : AbsolutelyContinuousOnInterval ζ₀ 0 1) :
    AbsolutelyContinuousOnInterval (fun s ↦ Ψ t (ζ₀ s)) 0 1 :=
  (hΨ.locallyLipschitz t).locallyLipschitzOn.comp_absolutelyContinuousOnInterval
    (mapsTo_univ _ _) hζ₀

end IsAdaptedDeformation

end AdaptedDeformation

section CloseLoopsCauchy

private lemma eqOn_of_eventuallyEq_ball_inter {f g : ℂ → ℂ} {z₁ z₂ w : ℂ} {r₁ r₂ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₁ r₁)) (hg : DifferentiableOn ℂ g (ball z₂ r₂))
    (hw₁ : w ∈ ball z₁ r₁) (hw₂ : w ∈ ball z₂ r₂) (hfg : f =ᶠ[𝓝 w] g) :
    EqOn f g (ball z₁ r₁ ∩ ball z₂ r₂) :=
  ((hf.analyticOnNhd isOpen_ball).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((hg.analyticOnNhd isOpen_ball).mono inter_subset_right)
    ((convex_ball z₁ r₁).inter (convex_ball z₂ r₂)).isPreconnected ⟨hw₁, hw₂⟩ hfg

private lemma integral_subinterval_eq_primitive_sub {Γ : ℝ → ℂ} {φ : I → ℂ → ℂ} {φ₀ P : ℂ → ℂ}
    {z₀ : ℂ} {r a b : ℝ} (hΓ : AbsolutelyContinuousOnInterval Γ 0 1)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hΓ_ball : ∀ s ∈ Icc a b, Γ s ∈ ball z₀ r)
    (hφ_agree : ∀ s ∈ Icc a b, φ (projIcc (0 : ℝ) 1 zero_le_one s) (Γ s) = φ₀ (Γ s))
    (hP : ∀ z ∈ ball z₀ r, HasDerivAt P (φ₀ z) z) :
    IntervalIntegrable (fun s ↦ φ (projIcc (0 : ℝ) 1 zero_le_one s) (Γ s) * deriv Γ s)
        volume a b ∧
      ∫ s in a..b, φ (projIcc (0 : ℝ) 1 zero_le_one s) (Γ s) * deriv Γ s = P (Γ b) - P (Γ a) := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hb1⟩
  have hΓ_ab : AbsolutelyContinuousOnInterval Γ a b := hΓ.mono hsub
  have hP_diff : DifferentiableOn ℂ P (ball z₀ r) := fun z hz ↦
    (hP z hz).differentiableAt.differentiableWithinAt
  have hP_cd : ContDiffOn ℂ 1 P (ball z₀ r) := hP_diff.contDiffOn isOpen_ball
  have hPΓ_ac : AbsolutelyContinuousOnInterval (P ∘ Γ) a b := by
    refine hΓ_ab.comp_of_contDiffAt fun _ ⟨s, hs, hGs⟩ ↦ ?_
    rw [uIcc_of_le hab] at hs
    have hmem : Γ s ∈ ball z₀ r := hΓ_ball s hs
    have hca : ContDiffAt ℂ 1 P (Γ s) := hP_cd.contDiffAt (isOpen_ball.mem_nhds hmem)
    exact hGs ▸ hca.restrict_scalars ℝ
  have hderiv_ae : ∀ᵐ s, s ∈ uIoc a b → HasDerivAt (P ∘ Γ) (φ₀ (Γ s) * deriv Γ s) s := by
    filter_upwards [hΓ_ab.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
    have hs_cc : s ∈ Icc a b := by
      rw [← uIcc_of_le hab]
      exact uIoc_subset_uIcc hmem
    have h1 : HasDerivAt P (φ₀ (Γ s)) (Γ s) := hP (Γ s) (hΓ_ball s hs_cc)
    have h2 : HasDerivAt Γ (deriv Γ s) s := (hs (uIoc_subset_uIcc hmem)).hasDerivAt
    have hcomp := h1.scomp s h2
    simpa [smul_eq_mul, mul_comm] using hcomp
  have hint0 : IntervalIntegrable (fun s ↦ φ₀ (Γ s) * deriv Γ s) volume a b :=
    hPΓ_ac.intervalIntegrable_of_ae_hasDerivAt hderiv_ae
  have heq0 : ∫ s in a..b, φ₀ (Γ s) * deriv Γ s = P (Γ b) - P (Γ a) :=
    hPΓ_ac.integral_eq_sub_of_ae_hasDerivAt hderiv_ae
  have hcongr_eq : EqOn (fun s ↦ φ (projIcc (0 : ℝ) 1 zero_le_one s) (Γ s) * deriv Γ s)
      (fun s ↦ φ₀ (Γ s) * deriv Γ s) (uIcc a b) := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    dsimp only
    rw [hφ_agree s hs]
  refine ⟨hint0.congr fun s hs ↦ (hcongr_eq (uIoc_subset_uIcc hs)).symm,
    (intervalIntegral.integral_congr hcongr_eq).trans heq0⟩

/-- **Local-primitive Cauchy invariance for close absolutely continuous loops**: if `Γ₀, Γ₁` are
closed `AbsolutelyContinuousOnInterval` loops on `[0, 1]` with `dist (Γ₁ s) (Γ₀ s) < r / 4`, and
`φ : I → ℂ → ℂ` is holomorphic on `ball (Γ₀ s) r`, locally constant as a germ in `s`, and agrees
at `s = 1` and `s = 0` near `Γ₀ 0`, then the contour integrals of `φ` along `Γ₀` and `Γ₁` coincide.
-/
theorem integral_eq_integral_of_close_absolutelyContinuous_loops
    {Γ₀ Γ₁ : ℝ → ℂ} {φ : I → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hΓ₀ : AbsolutelyContinuousOnInterval Γ₀ 0 1)
    (hΓ₁ : AbsolutelyContinuousOnInterval Γ₁ 0 1)
    (hΓ₀_closed : Γ₀ 1 = Γ₀ 0) (hΓ₁_closed : Γ₁ 1 = Γ₁ 0)
    (hφ_diff : ∀ s : I, DifferentiableOn ℂ (φ s) (ball (Γ₀ s) r))
    (hφ_loc : ∀ s : I, ∀ᶠ u in 𝓝 s, φ u =ᶠ[𝓝 (Γ₀ s)] φ s)
    (hφ_end : φ 1 =ᶠ[𝓝 (Γ₀ 0)] φ 0)
    (hdist : ∀ s : I, dist (Γ₁ s) (Γ₀ s) < r / 4) :
    (∫ s in (0 : ℝ)..1, φ (projIcc (0 : ℝ) 1 zero_le_one s) (Γ₀ s) * deriv Γ₀ s) =
      ∫ s in (0 : ℝ)..1, φ (projIcc (0 : ℝ) 1 zero_le_one s) (Γ₁ s) * deriv Γ₁ s := by
  let ι : ℝ → I := projIcc (0 : ℝ) 1 zero_le_one
  have hΓ₀_cont : Continuous (fun s : I ↦ Γ₀ s) :=
    continuousOn_iff_continuous_domRestrict.mp
      (by simpa [uIcc_of_le zero_le_one] using hΓ₀.continuousOn')
  have hcover_prop : ∀ s : I, ∃ d > 0, ∀ u : I, u ∈ ball s d →
      dist (Γ₀ (u : ℝ)) (Γ₀ (s : ℝ)) < r / 4 ∧
        EqOn (φ u) (φ s) (ball (Γ₀ (u : ℝ)) r ∩ ball (Γ₀ (s : ℝ)) r) := by
    intro s
    have h1 : ∀ᶠ u : I in 𝓝 s, dist (Γ₀ (u : ℝ)) (Γ₀ (s : ℝ)) < r / 4 :=
      Metric.tendsto_nhds.mp hΓ₀_cont.continuousAt (r / 4) (by positivity)
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (hφ_loc s))
    refine ⟨d, hd, fun u hu ↦ ⟨(hball u hu).1, ?_⟩⟩
    have hs_ball : Γ₀ (s : ℝ) ∈ ball (Γ₀ (u : ℝ)) r := by
      rw [mem_ball, dist_comm]
      exact (hball u hu).1.trans (by linarith)
    exact eqOn_of_eventuallyEq_ball_inter (hφ_diff u) (hφ_diff s) hs_ball (mem_ball_self hr)
      (hball u hu).2
  choose d hd_pos hd_prop using hcover_prop
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun s : I ↦ isOpen_ball (x := s) (ε := d s))
    fun s _ ↦ mem_iUnion.mpr ⟨s, mem_ball_self (hd_pos s)⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    exact absurd (div_pos one_pos hδ_pos) hN_gt.not_gt
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_inv : 1 / (N : ℝ) < δ := by rwa [div_lt_comm₀ hN_real hδ_pos]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, div_self hN_real.ne']
  have ha_mem (k : ℕ) (hk : k ≤ N) : a k ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hN_real.le⟩
  have hsample : ∀ (k : ℕ) (hk : k < N), ∃ t_k : I,
      ball (⟨a k, ha_mem k (Nat.le_of_lt hk)⟩ : I) δ ⊆ ball t_k (d t_k) := fun k hk ↦
    hleb ⟨a k, ha_mem k (Nat.le_of_lt hk)⟩ (mem_univ _)
  choose! t ht_sub using hsample
  have ht_prop : ∀ k < N, ∀ s ∈ Icc (a k) (a (k + 1)),
      dist (Γ₀ s) (Γ₀ (t k)) < r / 4 ∧
        EqOn (φ (ι s)) (φ (t k)) (ball (Γ₀ s) r ∩ ball (Γ₀ (t k)) r) := by
    intro k hk s hs
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨(ha_mem k (Nat.le_of_lt hk)).1.trans hs.1,
      hs.2.trans (ha_mem (k + 1) hk).2⟩
    have hιs : ι s = ⟨s, hs_mem⟩ := projIcc_of_mem zero_le_one hs_mem
    have hdist_k : dist (ι s) (⟨a k, ha_mem k (Nat.le_of_lt hk)⟩ : I) < δ := by
      rw [hιs, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hdiff : s - a k ≤ 1 / (N : ℝ) := by
        have hle := hs.2
        dsimp [a] at hle ⊢
        linarith [show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) by push_cast; ring]
      exact hdiff.trans_lt hN_inv
    simpa [hιs] using hd_prop (t k) (ι s) (ht_sub k hk hdist_k)
  have hprim : ∀ k : ℕ, ∃ P_k : ℂ → ℂ, ∀ z ∈ ball (Γ₀ (t k)) r, HasDerivAt P_k (φ (t k) z) z :=
    fun k ↦ (hφ_diff (t k)).isExactOn_ball
  choose P hP using hprim
  have hsub_int : ∀ k < N,
      (IntervalIntegrable (fun s ↦ φ (ι s) (Γ₀ s) * deriv Γ₀ s) volume (a k) (a (k + 1)) ∧
        ∫ s in a k..a (k + 1), φ (ι s) (Γ₀ s) * deriv Γ₀ s =
          P k (Γ₀ (a (k + 1))) - P k (Γ₀ (a k))) ∧
      (IntervalIntegrable (fun s ↦ φ (ι s) (Γ₁ s) * deriv Γ₁ s) volume (a k) (a (k + 1)) ∧
        ∫ s in a k..a (k + 1), φ (ι s) (Γ₁ s) * deriv Γ₁ s =
          P k (Γ₁ (a (k + 1))) - P k (Γ₁ (a k))) := by
    intro k hk
    have ha_le : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact Nat.le_succ k
    have h0k : 0 ≤ a k := (ha_mem k (Nat.le_of_lt hk)).1
    have hk1 : a (k + 1) ≤ 1 := (ha_mem (k + 1) hk).2
    have hs_mem (s : ℝ) (hs : s ∈ Icc (a k) (a (k + 1))) : s ∈ Icc (0 : ℝ) 1 :=
      ⟨h0k.trans hs.1, hs.2.trans hk1⟩
    have hΓ₀_ball : ∀ s ∈ Icc (a k) (a (k + 1)), Γ₀ s ∈ ball (Γ₀ (t k)) r := fun s hs ↦ by
      rw [mem_ball]
      exact (ht_prop k hk s hs).1.trans (by linarith)
    have hΓ₁_ball : ∀ s ∈ Icc (a k) (a (k + 1)), Γ₁ s ∈ ball (Γ₀ (t k)) r := fun s hs ↦ by
      rw [mem_ball]
      have hιs : ((ι s : I) : ℝ) = s := by simp [ι, projIcc_of_mem zero_le_one (hs_mem s hs)]
      have hd1 : dist (Γ₁ s) (Γ₀ s) < r / 4 := by simpa [hιs] using hdist (ι s)
      have hd2 : dist (Γ₀ s) (Γ₀ (t k)) < r / 4 := (ht_prop k hk s hs).1
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have hφ₀_agree : ∀ s ∈ Icc (a k) (a (k + 1)), φ (ι s) (Γ₀ s) = φ (t k) (Γ₀ s) := fun s hs ↦
      (ht_prop k hk s hs).2 ⟨mem_ball_self hr, hΓ₀_ball s hs⟩
    have hφ₁_agree : ∀ s ∈ Icc (a k) (a (k + 1)), φ (ι s) (Γ₁ s) = φ (t k) (Γ₁ s) := fun s hs ↦ by
      have hιs : ((ι s : I) : ℝ) = s := by simp [ι, projIcc_of_mem zero_le_one (hs_mem s hs)]
      have hd1 : dist (Γ₁ s) (Γ₀ s) < r / 4 := by simpa [hιs] using hdist (ι s)
      exact (ht_prop k hk s hs).2 ⟨mem_ball.mpr (hd1.trans (by linarith)), hΓ₁_ball s hs⟩
    exact ⟨integral_subinterval_eq_primitive_sub hΓ₀ h0k ha_le hk1 hΓ₀_ball hφ₀_agree (hP k),
      integral_subinterval_eq_primitive_sub hΓ₁ h0k ha_le hk1 hΓ₁_ball hφ₁_agree (hP k)⟩
  have hsum0 : ∫ s in (0 : ℝ)..1, φ (ι s) (Γ₀ s) * deriv Γ₀ s =
      ∑ k ∈ Finset.range N, (P k (Γ₀ (a (k + 1))) - P k (Γ₀ (a k))) := by
    rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals
      fun k hk ↦ (hsub_int k hk).1.1]
    exact Finset.sum_congr rfl fun k hk ↦ (hsub_int k (Finset.mem_range.mp hk)).1.2
  have hsum1 : ∫ s in (0 : ℝ)..1, φ (ι s) (Γ₁ s) * deriv Γ₁ s =
      ∑ k ∈ Finset.range N, (P k (Γ₁ (a (k + 1))) - P k (Γ₁ (a k))) := by
    rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals
      fun k hk ↦ (hsub_int k hk).2.1]
    exact Finset.sum_congr rfl fun k hk ↦ (hsub_int k (Finset.mem_range.mp hk)).2.2
  have hoverlap : ∀ k < N - 1,
      P k (Γ₁ (a (k + 1))) - P k (Γ₀ (a (k + 1))) =
        P (k + 1) (Γ₁ (a (k + 1))) - P (k + 1) (Γ₀ (a (k + 1))) := by
    intro k hk
    have hk_lt : k < N := by omega
    have hk1_lt : k + 1 < N := by omega
    let s : ℝ := a (k + 1)
    let U : Set ℂ := ball (Γ₀ (t k)) (r / 2) ∩ ball (Γ₀ (t (k + 1))) (r / 2)
    have hU_open : IsOpen U := isOpen_ball.inter isOpen_ball
    have hU_pre : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hs_left : s ∈ Icc (a k) (a (k + 1)) := ⟨by dsimp [s, a]; gcongr; omega, le_rfl⟩
    have hs_right : s ∈ Icc (a (k + 1)) (a (k + 1 + 1)) := ⟨le_rfl, by dsimp [s, a]; gcongr; omega⟩
    have hΓ₀_dist_k : dist (Γ₀ s) (Γ₀ (t k)) < r / 4 := (ht_prop k hk_lt s hs_left).1
    have hΓ₀_dist_k1 : dist (Γ₀ s) (Γ₀ (t (k + 1))) < r / 4 := (ht_prop (k + 1) hk1_lt s hs_right).1
    have hΓ₀_in : Γ₀ s ∈ U := ⟨mem_ball.mpr (by linarith), mem_ball.mpr (by linarith)⟩
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ha_mem (k + 1) (by omega)
    have hιs : ((ι s : I) : ℝ) = s := by simp [ι, projIcc_of_mem zero_le_one hs_mem]
    have hd1 : dist (Γ₁ s) (Γ₀ s) < r / 4 := by simpa [hιs] using hdist (ι s)
    have hΓ₁_in : Γ₁ s ∈ U :=
      ⟨mem_ball.mpr ((dist_triangle (Γ₁ s) (Γ₀ s) (Γ₀ (t k))).trans_lt (by linarith)),
        mem_ball.mpr ((dist_triangle (Γ₁ s) (Γ₀ s) (Γ₀ (t (k + 1)))).trans_lt (by linarith))⟩
    have hdiff_sub : DifferentiableOn ℂ (fun z ↦ P (k + 1) z - P k z) U := fun z hz ↦ by
      have hz1 : z ∈ ball (Γ₀ (t (k + 1))) r := ball_subset_ball (by linarith) hz.2
      have hz0 : z ∈ ball (Γ₀ (t k)) r := ball_subset_ball (by linarith) hz.1
      exact ((hP (k + 1) z hz1).sub (hP k z hz0)).differentiableAt.differentiableWithinAt
    have hderiv_zero : U.EqOn (deriv (fun z ↦ P (k + 1) z - P k z)) 0 := fun z hz ↦ by
      have hz1 : z ∈ ball (Γ₀ (t (k + 1))) r := ball_subset_ball (by linarith) hz.2
      have hz0 : z ∈ ball (Γ₀ (t k)) r := ball_subset_ball (by linarith) hz.1
      have hzs : z ∈ ball (Γ₀ s) r := by
        rw [mem_ball]
        exact (dist_triangle z (Γ₀ (t k)) (Γ₀ s)).trans_lt
          (by linarith [mem_ball.mp hz.1, dist_comm (Γ₀ s) (Γ₀ (t k))])
      have heq_k : φ (ι s) z = φ (t k) z := (ht_prop k hk_lt s hs_left).2 ⟨hzs, hz0⟩
      have heq_k1 : φ (ι s) z = φ (t (k + 1)) z := (ht_prop (k + 1) hk1_lt s hs_right).2 ⟨hzs, hz1⟩
      have hhd : HasDerivAt (fun z ↦ P (k + 1) z - P k z) (φ (t (k + 1)) z - φ (t k) z) z :=
        (hP (k + 1) z hz1).sub (hP k z hz0)
      rw [hhd.deriv, ← heq_k1, ← heq_k, sub_self, Pi.zero_apply]
    have hconst := hU_open.is_const_of_deriv_eq_zero hU_pre hdiff_sub hderiv_zero hΓ₁_in hΓ₀_in
    linear_combination -hconst
  have hwrap : P (N - 1) (Γ₁ 1) - P (N - 1) (Γ₀ 1) = P 0 (Γ₁ 0) - P 0 (Γ₀ 0) := by
    let U : Set ℂ := ball (Γ₀ (t (N - 1))) (r / 2) ∩ ball (Γ₀ (t 0)) (r / 2)
    have hU_open : IsOpen U := isOpen_ball.inter isOpen_ball
    have hU_pre : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hN1_lt : N - 1 < N := by omega
    have h1_mem : (1 : ℝ) ∈ Icc (a (N - 1)) (a (N - 1 + 1)) := by
      have hrew : N - 1 + 1 = N := by omega
      rw [hrew, haN]
      exact ⟨(ha_mem (N - 1) (by omega)).2, le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ Icc (a 0) (a 1) := by
      rw [ha0]
      exact ⟨le_rfl, (ha_mem 1 hN_pos).1⟩
    have hΓ₀_dist_last : dist (Γ₀ 0) (Γ₀ (t (N - 1))) < r / 4 := by
      rw [← hΓ₀_closed]
      exact (ht_prop (N - 1) hN1_lt 1 h1_mem).1
    have hΓ₀_dist_zero : dist (Γ₀ 0) (Γ₀ (t 0)) < r / 4 := (ht_prop 0 hN_pos 0 h0_mem).1
    have hΓ₀_in : Γ₀ 0 ∈ U := ⟨mem_ball.mpr (by linarith), mem_ball.mpr (by linarith)⟩
    have hd1_zero : dist (Γ₁ 0) (Γ₀ 0) < r / 4 := by simpa [ι] using hdist 0
    have hΓ₁_in : Γ₁ 0 ∈ U :=
      ⟨mem_ball.mpr ((dist_triangle (Γ₁ 0) (Γ₀ 0) (Γ₀ (t (N - 1)))).trans_lt (by linarith)),
        mem_ball.mpr ((dist_triangle (Γ₁ 0) (Γ₀ 0) (Γ₀ (t 0))).trans_lt (by linarith))⟩
    have hφ10_eq : EqOn (φ 1) (φ 0) U := by
      have hU_sub : U ⊆ ball (Γ₀ (1 : I)) r ∩ ball (Γ₀ (0 : I)) r := fun z hz ↦ by
        have hdz0 : dist z (Γ₀ 0) < r :=
          (dist_triangle z (Γ₀ (t 0)) (Γ₀ 0)).trans_lt
            (by linarith [mem_ball.mp hz.2, dist_comm (Γ₀ 0) (Γ₀ (t 0))])
        refine ⟨?_, by simpa using hdz0⟩
        change z ∈ ball (Γ₀ 1) r
        rwa [hΓ₀_closed, mem_ball]
      have h1_ball : (Γ₀ 0) ∈ ball (Γ₀ (1 : I)) r := by
        change Γ₀ 0 ∈ ball (Γ₀ 1) r
        rw [hΓ₀_closed]
        exact mem_ball_self hr
      have h0_ball : (Γ₀ 0) ∈ ball (Γ₀ (0 : I)) r := by
        change Γ₀ 0 ∈ ball (Γ₀ 0) r
        exact mem_ball_self hr
      exact (eqOn_of_eventuallyEq_ball_inter (hφ_diff 1) (hφ_diff 0)
        h1_ball h0_ball hφ_end).mono hU_sub
    have hdiff_sub : DifferentiableOn ℂ (fun z ↦ P 0 z - P (N - 1) z) U := fun z hz ↦ by
      have h0 := hP 0 z (ball_subset_ball (by linarith) hz.2)
      have h1 := hP (N - 1) z (ball_subset_ball (by linarith) hz.1)
      exact (h0.sub h1).differentiableAt.differentiableWithinAt
    have hderiv_zero : U.EqOn (deriv (fun z ↦ P 0 z - P (N - 1) z)) 0 := fun z hz ↦ by
      have hz0 : z ∈ ball (Γ₀ (t 0)) r := ball_subset_ball (by linarith) hz.2
      have hz1 : z ∈ ball (Γ₀ (t (N - 1))) r := ball_subset_ball (by linarith) hz.1
      have hzs0 : z ∈ ball (Γ₀ 0) r := by
        rw [mem_ball]
        exact (dist_triangle z (Γ₀ (t 0)) (Γ₀ 0)).trans_lt
          (by linarith [mem_ball.mp hz.2, dist_comm (Γ₀ 0) (Γ₀ (t 0))])
      have hzs1 : z ∈ ball (Γ₀ 1) r := by rwa [hΓ₀_closed]
      have heq0 : φ 0 z = φ (t 0) z := by
        simpa [ι] using (ht_prop 0 hN_pos 0 h0_mem).2 ⟨hzs0, hz0⟩
      have heq1 : φ 1 z = φ (t (N - 1)) z := by
        simpa [ι] using (ht_prop (N - 1) hN1_lt 1 h1_mem).2 ⟨hzs1, hz1⟩
      have hhd : HasDerivAt (fun z ↦ P 0 z - P (N - 1) z) (φ (t 0) z - φ (t (N - 1)) z) z :=
        (hP 0 z hz0).sub (hP (N - 1) z hz1)
      rw [hhd.deriv, ← heq0, ← heq1, hφ10_eq hz, sub_self, Pi.zero_apply]
    have hconst := hU_open.is_const_of_deriv_eq_zero hU_pre hdiff_sub hderiv_zero hΓ₁_in hΓ₀_in
    rw [hΓ₁_closed, hΓ₀_closed]
    linear_combination -hconst
  let c : ℕ → ℂ := fun k ↦
    if k < N then P k (Γ₁ (a k)) - P k (Γ₀ (a k)) else P 0 (Γ₁ 0) - P 0 (Γ₀ 0)
  have hterm : ∀ k ∈ Finset.range N,
      (P k (Γ₁ (a (k + 1))) - P k (Γ₁ (a k))) - (P k (Γ₀ (a (k + 1))) - P k (Γ₀ (a k))) =
        c (k + 1) - c k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hck : c k = P k (Γ₁ (a k)) - P k (Γ₀ (a k)) := ite_eq_left_iff.mpr fun h ↦ absurd hk h
    rw [hck]
    by_cases hk1 : k + 1 < N
    · have hc1 : c (k + 1) = P (k + 1) (Γ₁ (a (k + 1))) - P (k + 1) (Γ₀ (a (k + 1))) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hk1 h
      rw [hc1, ← hoverlap k (by omega)]
      ring
    · have hk_eq : k = N - 1 := by omega
      have hrew : k + 1 = N := by omega
      have hc1 : c (k + 1) = P 0 (Γ₁ 0) - P 0 (Γ₀ 0) := ite_eq_right_iff.mpr fun h ↦ absurd h hk1
      rw [hc1, hrew, haN]
      have hwrap' : P k (Γ₁ 1) - P k (Γ₀ 1) = P 0 (Γ₁ 0) - P 0 (Γ₀ 0) := hk_eq ▸ hwrap
      linear_combination hwrap'
  have hdiff_zero : (∫ s in (0 : ℝ)..1, φ (ι s) (Γ₁ s) * deriv Γ₁ s) -
      ∫ s in (0 : ℝ)..1, φ (ι s) (Γ₀ s) * deriv Γ₀ s = 0 := by
    rw [hsum1, hsum0, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_range_sub]
    simp [c, ha0, hN_pos]
  exact (sub_eq_zero.mp hdiff_zero).symm

end CloseLoopsCauchy

section HadamardContinuation

private lemma monodromy_along_homotopy_slice {H : I × I → ℂ} (hH : Continuous H)
    {raw : I → I → ℂ → ℂ}
    (hrow : ∀ s : I, TauCeti.IsAnalyticContinuationAlong (raw s) (fun t : I ↦ H (s, t)) univ)
    {U : Set ℂ} (hU : IsOpen U) {F₀ : ℂ → ℂ} (hF₀ : DifferentiableOn ℂ F₀ U)
    (hH0 : ∀ s : I, H (s, 0) ∈ U) (hraw0 : ∀ s : I, raw s 0 =ᶠ[𝓝 (H (s, 0))] F₀) (t₀ : I) :
    TauCeti.IsAnalyticContinuationAlong (fun s : I ↦ raw s t₀) (fun s : I ↦ H (s, t₀)) univ := by
  let h : I × I → ℂ := fun p ↦ H (p.1, t₀ * p.2)
  have hh : Continuous h := hH.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hf : ∀ s : I, TauCeti.IsAnalyticContinuationAlong (fun τ : I ↦ raw s (t₀ * τ))
      (fun τ : I ↦ h (s, τ)) univ := fun s ↦
    (hrow s).reparam (continuous_const.mul continuous_id).continuousOn (mapsTo_univ _ _)
  have hbase_cont : ContinuousOn (fun s : I ↦ h (s, 0)) univ :=
    (hh.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hstart0 : TauCeti.IsAnalyticContinuationAlong (fun _ : I ↦ F₀)
      (fun s : I ↦ h (s, 0)) univ :=
    TauCeti.IsAnalyticContinuationAlong.of_differentiableOn hU hF₀ hbase_cont fun s _ ↦ by
      simpa [h] using hH0 s
  have hstart : TauCeti.IsAnalyticContinuationAlong (fun s : I ↦ raw s (t₀ * 0))
      (fun s : I ↦ h (s, 0)) univ :=
    hstart0.congr fun s _ ↦ by simpa [h] using hraw0 s
  simpa [h] using TauCeti.monodromy_theorem_of_free_homotopy hh hf hstart

private lemma uniform_close_rep_eq {H : I × I → ℂ} (hH : Continuous H)
    {raw : I → I → ℂ → ℂ}
    (hrow : ∀ s : I, TauCeti.IsAnalyticContinuationAlong (raw s) (fun t : I ↦ H (s, t)) univ)
    {t₀ : I} {r₀ : ℝ} (hr₀ : 0 < r₀) {rep₀ : I → ℂ → ℂ}
    (hrep₀_ana : ∀ s : I, AnalyticOnNhd ℂ (rep₀ s) (ball (H (s, t₀)) r₀))
    (hrep₀_eq : ∀ s : I, rep₀ s =ᶠ[𝓝 (H (s, t₀))] raw s t₀) :
    ∃ δ > 0, ∀ t : I, dist t t₀ < δ →
      (∀ s : I, dist (H (s, t)) (H (s, t₀)) < r₀ / 2) ∧
        ∀ s : I, raw s t =ᶠ[𝓝 (H (s, t))] rep₀ s := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hH) (r₀ / 2) (half_pos hr₀)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hclose : ∀ s : I, dist (H (s, t)) (H (s, t₀)) < r₀ / 2 := fun s ↦ by
    apply huc
    simpa [Prod.dist_eq] using ht
  refine ⟨hclose, fun s ↦ ?_⟩
  let seg : I → I := fun τ ↦ Set.Icc.convexComb t₀ t τ
  have hseg_close : ∀ τ : I, dist (seg τ) t₀ < δ := fun τ ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_convexComb]
    have heq : (1 - (τ : ℝ)) * t₀ + (τ : ℝ) * t - t₀ = (τ : ℝ) * ((t : ℝ) - t₀) := by ring
    rw [heq, abs_mul, abs_of_nonneg τ.2.1]
    have hmul : (τ : ℝ) * |(t : ℝ) - t₀| ≤ 1 * |(t : ℝ) - t₀| :=
      mul_le_mul_of_nonneg_right τ.2.2 (abs_nonneg _)
    rw [one_mul, ← Real.dist_eq, ← Subtype.dist_eq] at hmul
    exact hmul.trans_lt ht
  have hmaps : ∀ τ : I, H (s, seg τ) ∈ ball (H (s, t₀)) r₀ := fun τ ↦ by
    rw [mem_ball]
    have hd : dist (H (s, seg τ)) (H (s, t₀)) < r₀ / 2 := by
      apply huc
      simpa [Prod.dist_eq] using hseg_close τ
    linarith
  have hcont_seg : TauCeti.IsAnalyticContinuationAlong (fun τ : I ↦ raw s (seg τ))
      (fun τ : I ↦ H (s, seg τ)) univ :=
    (hrow s).reparam (Set.Icc.continuous_convexComb t₀ t).continuousOn (mapsTo_univ _ _)
  have hstart : raw s (seg 0) =ᶠ[𝓝 (H (s, seg 0))] rep₀ s := by
    simpa [seg] using (hrep₀_eq s).symm
  have hend := hcont_seg.eventuallyEq_of_mapsTo isPreconnected_univ isOpen_ball
    (hrep₀_ana s).differentiableOn (fun τ _ ↦ hmaps τ) (mem_univ 0) (mem_univ 1) hstart
  simpa [seg] using hend

private lemma analyticAt_deformed_contour_integral {Γ_t : ℝ → ℂ} {F_rep G_rep : I → ℂ → ℂ}
    {rF rG δ₀ : ℝ} {γ₀ : ℂ} (hrF : 0 < rF) (_hrG : 0 < rG) (hδ₀ : 0 < δ₀)
    (hΓ_ac : AbsolutelyContinuousOnInterval Γ_t 0 1) (hΓ_ne : ∀ s : ℝ, Γ_t s ≠ 0)
    (hF_ana : ∀ s : I, AnalyticOnNhd ℂ (F_rep s) (ball (Γ_t s) rF))
    (hF_loc : ∀ s : I, ∀ᶠ u in 𝓝 s, EqOn (F_rep u) (F_rep s) (ball (Γ_t s) rF))
    (hG_ana : ∀ s : I, AnalyticOnNhd ℂ (G_rep s) (ball (γ₀ / Γ_t s) rG))
    (hG_loc : ∀ s : I, ∀ᶠ u in 𝓝 s, EqOn (G_rep u) (G_rep s) (ball (γ₀ / Γ_t s) rG))
    (hξ_in : ∀ ξ ∈ ball γ₀ δ₀, ∀ s : I, ξ / Γ_t s ∈ ball (γ₀ / Γ_t s) rG) :
    AnalyticAt ℂ (fun ξ ↦ (2 * π * Complex.I : ℂ)⁻¹ *
      ∫ s in (0 : ℝ)..1, F_rep (projIcc (0 : ℝ) 1 zero_le_one s) (Γ_t s) *
        G_rep (projIcc (0 : ℝ) 1 zero_le_one s) (ξ / Γ_t s) * (Γ_t s)⁻¹ * deriv Γ_t s) γ₀ := by
  let ι : ℝ → I := projIcc (0 : ℝ) 1 zero_le_one
  have hΓ_cont_real : ContinuousOn Γ_t (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hΓ_ac.continuousOn'
  have hΓ_cont : Continuous (fun s : I ↦ Γ_t s) :=
    continuousOn_iff_continuous_domRestrict.mp hΓ_cont_real
  have hF_cont : ContinuousOn (fun s : ℝ ↦ F_rep (ι s) (Γ_t s)) (Icc 0 1) := by
    have hcontI : Continuous (fun s : I ↦ F_rep s (Γ_t s)) := by
      rw [continuous_iff_continuousAt]
      intro s₀
      have hev1 : ∀ᶠ u : I in 𝓝 s₀, EqOn (F_rep u) (F_rep s₀) (ball (Γ_t s₀) rF) := hF_loc s₀
      have hev2 : ∀ᶠ u : I in 𝓝 s₀, Γ_t (u : ℝ) ∈ ball (Γ_t s₀) rF :=
        hΓ_cont.continuousAt.tendsto (isOpen_ball.mem_nhds (mem_ball_self hrF))
      have heq : (fun u : I ↦ F_rep u (Γ_t u)) =ᶠ[𝓝 s₀] fun u : I ↦ F_rep s₀ (Γ_t u) := by
        filter_upwards [hev1, hev2] with u hu1 hu2
        exact hu1 hu2
      have hcat : ContinuousAt (fun u : I ↦ F_rep s₀ (Γ_t u)) s₀ :=
        ((hF_ana s₀ _ (mem_ball_self hrF)).continuousAt).comp (x := s₀) hΓ_cont.continuousAt
      exact hcat.congr heq.symm
    have heq : EqOn (fun s : ℝ ↦ F_rep (ι s) (Γ_t s))
        (fun s : ℝ ↦ (fun u : I ↦ F_rep u (Γ_t u)) (ι s)) (Icc 0 1) := fun s hs ↦ by
      simp [ι, projIcc_of_mem zero_le_one hs]
    exact (hcontI.comp continuous_projIcc).continuousOn.congr heq
  have hG_joint : ContinuousOn (fun p : ℂ × ℝ ↦ G_rep (ι p.2) (p.1 / Γ_t p.2))
      (ball γ₀ δ₀ ×ˢ Icc 0 1) := by
    intro ⟨ξ₀, s₀⟩ ⟨hξ₀, hs₀⟩
    let i₀ : I := ⟨s₀, hs₀⟩
    have hιs₀ : ι s₀ = i₀ := projIcc_of_mem zero_le_one hs₀
    have hq_in : ξ₀ / Γ_t s₀ ∈ ball (γ₀ / Γ_t i₀) rG := by simpa [i₀] using hξ_in ξ₀ hξ₀ i₀
    have hq_cont : ContinuousWithinAt (fun p : ℂ × ℝ ↦ p.1 / Γ_t p.2)
        (ball γ₀ δ₀ ×ˢ Icc 0 1) (ξ₀, s₀) :=
      continuousWithinAt_fst.div
        ((hΓ_cont_real.continuousWithinAt hs₀).comp continuousWithinAt_snd fun _ h ↦ h.2)
        (hΓ_ne s₀)
    have hev1 : ∀ᶠ p in 𝓝[ball γ₀ δ₀ ×ˢ Icc 0 1] (ξ₀, s₀),
        EqOn (G_rep (ι p.2)) (G_rep i₀) (ball (γ₀ / Γ_t i₀) rG) := by
      have hι_w : ContinuousWithinAt (fun p : ℂ × ℝ ↦ ι p.2) (ball γ₀ δ₀ ×ˢ Icc 0 1) (ξ₀, s₀) :=
        (continuous_projIcc (h := zero_le_one)).continuousAt.comp_continuousWithinAt
          continuousWithinAt_snd
      exact hι_w.tendsto.eventually (by simpa [hιs₀] using hG_loc i₀)
    have hev2 : ∀ᶠ p in 𝓝[ball γ₀ δ₀ ×ˢ Icc 0 1] (ξ₀, s₀), p.1 / Γ_t p.2 ∈ ball (γ₀ / Γ_t i₀) rG :=
      hq_cont (isOpen_ball.mem_nhds hq_in)
    have heq : (fun p : ℂ × ℝ ↦ G_rep (ι p.2) (p.1 / Γ_t p.2)) =ᶠ[𝓝[ball γ₀ δ₀ ×ˢ Icc 0 1] (ξ₀, s₀)]
        fun p : ℂ × ℝ ↦ G_rep i₀ (p.1 / Γ_t p.2) := by
      filter_upwards [hev1, hev2] with p hp1 hp2
      exact hp1 hp2
    have hca : ContinuousWithinAt (fun p : ℂ × ℝ ↦ G_rep i₀ (p.1 / Γ_t p.2))
        (ball γ₀ δ₀ ×ˢ Icc 0 1) (ξ₀, s₀) :=
      ContinuousWithinAt.comp (g := G_rep i₀) (f := fun p : ℂ × ℝ ↦ p.1 / Γ_t p.2)
        (hG_ana i₀ _ hq_in).continuousAt.continuousWithinAt hq_cont (mapsTo_univ _ _)
    exact hca.congr_of_eventuallyEq heq (by simp [hιs₀])
  have hG'_joint : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (G_rep (ι p.2)) (p.1 / Γ_t p.2))
      (ball γ₀ δ₀ ×ˢ Icc 0 1) := by
    intro ⟨ξ₀, s₀⟩ ⟨hξ₀, hs₀⟩
    let i₀ : I := ⟨s₀, hs₀⟩
    have hιs₀ : ι s₀ = i₀ := projIcc_of_mem zero_le_one hs₀
    have hq_in : ξ₀ / Γ_t s₀ ∈ ball (γ₀ / Γ_t i₀) rG := by simpa [i₀] using hξ_in ξ₀ hξ₀ i₀
    have hq_cont : ContinuousWithinAt (fun p : ℂ × ℝ ↦ p.1 / Γ_t p.2)
        (ball γ₀ δ₀ ×ˢ Icc 0 1) (ξ₀, s₀) :=
      continuousWithinAt_fst.div
        ((hΓ_cont_real.continuousWithinAt hs₀).comp continuousWithinAt_snd fun _ h ↦ h.2)
        (hΓ_ne s₀)
    have hev1 : ∀ᶠ p in 𝓝[ball γ₀ δ₀ ×ˢ Icc 0 1] (ξ₀, s₀),
        EqOn (G_rep (ι p.2)) (G_rep i₀) (ball (γ₀ / Γ_t i₀) rG) := by
      have hι_w : ContinuousWithinAt (fun p : ℂ × ℝ ↦ ι p.2) (ball γ₀ δ₀ ×ˢ Icc 0 1) (ξ₀, s₀) :=
        (continuous_projIcc (h := zero_le_one)).continuousAt.comp_continuousWithinAt
          continuousWithinAt_snd
      exact hι_w.tendsto.eventually (by simpa [hιs₀] using hG_loc i₀)
    have hev2 : ∀ᶠ p in 𝓝[ball γ₀ δ₀ ×ˢ Icc 0 1] (ξ₀, s₀), p.1 / Γ_t p.2 ∈ ball (γ₀ / Γ_t i₀) rG :=
      hq_cont (isOpen_ball.mem_nhds hq_in)
    have heq : (fun p : ℂ × ℝ ↦ deriv (G_rep (ι p.2)) (p.1 / Γ_t p.2)) =ᶠ[
        𝓝[ball γ₀ δ₀ ×ˢ Icc 0 1] (ξ₀, s₀)]
        fun p : ℂ × ℝ ↦ deriv (G_rep i₀) (p.1 / Γ_t p.2) := by
      filter_upwards [hev1, hev2] with p hp1 hp2
      exact (eventuallyEq_of_mem (isOpen_ball.mem_nhds hp2) hp1).deriv_eq
    have hG'_ana : AnalyticAt ℂ (deriv (G_rep i₀)) (ξ₀ / Γ_t s₀) := (hG_ana i₀ _ hq_in).deriv
    have hca : ContinuousWithinAt (fun p : ℂ × ℝ ↦ deriv (G_rep i₀) (p.1 / Γ_t p.2))
        (ball γ₀ δ₀ ×ˢ Icc 0 1) (ξ₀, s₀) :=
      ContinuousWithinAt.comp (g := deriv (G_rep i₀)) (f := fun p : ℂ × ℝ ↦ p.1 / Γ_t p.2)
        hG'_ana.continuousAt.continuousWithinAt hq_cont (mapsTo_univ _ _)
    exact hca.congr_of_eventuallyEq heq (by simp [hιs₀])
  have hΓ_deriv_int : IntervalIntegrable (deriv Γ_t) volume 0 1 :=
    hΓ_ac.intervalIntegrable_deriv_of_finiteDimensional
  let K : ℝ → ℂ := fun s ↦ F_rep (ι s) (Γ_t s) * (Γ_t s)⁻¹ * deriv Γ_t s
  have hK_int : IntervalIntegrable K volume 0 1 := by
    have hcont : ContinuousOn (fun s : ℝ ↦ F_rep (ι s) (Γ_t s) * (Γ_t s)⁻¹) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hF_cont.mul (hΓ_cont_real.inv₀ fun s _ ↦ hΓ_ne s)
    simpa [K, mul_assoc] using hΓ_deriv_int.continuousOn_mul hcont
  let Φ : ℂ → ℝ → ℂ := fun ξ s ↦ G_rep (ι s) (ξ / Γ_t s) * K s
  let Φ' : ℂ → ℝ → ℂ := fun ξ s ↦ deriv (G_rep (ι s)) (ξ / Γ_t s) * (Γ_t s)⁻¹ * K s
  have hdiff_ball : DifferentiableOn ℂ (fun ξ ↦ ∫ s in (0 : ℝ)..1, Φ ξ s) (ball γ₀ δ₀) := by
    intro x₀ hx₀
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ hx₀
    have hcb_sub : closedBall x₀ (ε / 2) ⊆ ball γ₀ δ₀ :=
      (closedBall_subset_ball (half_lt_self hε_pos)).trans hε_sub
    have hcomp : IsCompact (closedBall x₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ (ε / 2)).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (hG'_joint.mono (Set.prod_mono hcb_sub Subset.rfl))
    obtain ⟨M_inv, hM_inv⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΓ_cont_real.inv₀ fun s _ ↦ hΓ_ne s)
    let bound : ℝ → ℝ := fun s ↦ (M * M_inv) * ‖K s‖
    have hbound_int : IntervalIntegrable bound volume 0 1 := hK_int.norm.const_mul (M * M_inv)
    have hΦ_meas : ∀ ξ ∈ ball γ₀ δ₀, AEStronglyMeasurable (Φ ξ) (volume.restrict (Ι 0 1)) :=
      fun ξ hξ ↦ by
        have hG_c : ContinuousOn (fun s : ℝ ↦ G_rep (ι s) (ξ / Γ_t s)) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact hG_joint.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨hξ, hs⟩
        exact (hK_int.continuousOn_mul hG_c).aestronglyMeasurable_restrict_uIoc
    have hΦ'_meas : AEStronglyMeasurable (Φ' x₀) (volume.restrict (Ι 0 1)) := by
      have hG'_c : ContinuousOn (fun s : ℝ ↦ deriv (G_rep (ι s)) (x₀ / Γ_t s) * (Γ_t s)⁻¹)
          (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (hG'_joint.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hx₀, hs⟩).mul (hΓ_cont_real.inv₀ fun s _ ↦ hΓ_ne s)
      exact (hK_int.continuousOn_mul hG'_c).aestronglyMeasurable_restrict_uIoc
    have hΦ_x₀_int : IntervalIntegrable (Φ x₀) volume 0 1 := by
      have hG_c : ContinuousOn (fun s : ℝ ↦ G_rep (ι s) (x₀ / Γ_t s)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hG_joint.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hx₀, hs⟩
      exact hK_int.continuousOn_mul hG_c
    have h_meas_nhds : ∀ᶠ ξ in 𝓝 x₀, AEStronglyMeasurable (Φ ξ) (volume.restrict (Ι 0 1)) :=
      eventually_of_mem (isOpen_ball.mem_nhds hx₀) hΦ_meas
    have h_bound : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
        ∀ ξ ∈ closedBall x₀ (ε / 2), ‖Φ' ξ s‖ ≤ bound s :=
      Filter.Eventually.of_forall fun s hs ξ hξ ↦ by
        have hs_cc : s ∈ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)
        have hM1 : ‖deriv (G_rep (ι s)) (ξ / Γ_t s)‖ ≤ M := hM (ξ, s) ⟨hξ, hs_cc⟩
        have hM2 : ‖(Γ_t s)⁻¹‖ ≤ M_inv := hM_inv s hs_cc
        have hM_nn : 0 ≤ M := (norm_nonneg _).trans hM1
        have hM_inv_nn : 0 ≤ M_inv := (norm_nonneg _).trans hM2
        calc
          ‖Φ' ξ s‖ = ‖deriv (G_rep (ι s)) (ξ / Γ_t s)‖ * ‖(Γ_t s)⁻¹‖ * ‖K s‖ := by
            simp [Φ']
          _ ≤ M * M_inv * ‖K s‖ := by
            gcongr
    have h_diff : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
        ∀ ξ ∈ closedBall x₀ (ε / 2), HasDerivAt (fun z ↦ Φ z s) (Φ' ξ s) ξ :=
      Filter.Eventually.of_forall fun s hs ξ hξ ↦ by
        have hs_cc : s ∈ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)
        have hιs : ι s = ⟨s, hs_cc⟩ := projIcc_of_mem zero_le_one hs_cc
        have hq : ξ / Γ_t s ∈ ball (γ₀ / Γ_t ((⟨s, hs_cc⟩ : I) : ℝ)) rG := by
          simpa using hξ_in ξ (hcb_sub hξ) (⟨s, hs_cc⟩ : I)
        have hG_der : HasDerivAt (G_rep (ι s)) (deriv (G_rep (ι s)) (ξ / Γ_t s)) (ξ / Γ_t s) := by
          rw [hιs]
          exact (hG_ana (⟨s, hs_cc⟩ : I) _ hq).differentiableAt.hasDerivAt
        have hlin : HasDerivAt (fun z : ℂ ↦ z / Γ_t s) (Γ_t s)⁻¹ ξ := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id ξ).mul_const (Γ_t s)⁻¹
        have hcomp := (hG_der.comp ξ hlin).mul_const (K s)
        simpa [Φ, Φ'] using hcomp
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (closedBall_mem_nhds x₀ (half_pos hε_pos)) h_meas_nhds hΦ_x₀_int hΦ'_meas
      h_bound hbound_int h_diff
    exact hres.2.differentiableAt.differentiableWithinAt
  have hfun_eq : (fun ξ ↦ (2 * π * Complex.I : ℂ)⁻¹ *
      ∫ s in (0 : ℝ)..1, F_rep (ι s) (Γ_t s) * G_rep (ι s) (ξ / Γ_t s) * (Γ_t s)⁻¹ * deriv Γ_t s) =
      fun ξ ↦ (2 * π * Complex.I : ℂ)⁻¹ * ∫ s in (0 : ℝ)..1, Φ ξ s := by
    ext ξ
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [Φ, K]; ring
  rw [hfun_eq]
  exact ((hdiff_ball.const_mul (2 * π * Complex.I : ℂ)⁻¹).analyticOnNhd isOpen_ball) γ₀
    (mem_ball_self hδ₀)

/-- **Deformed-contour continuation (Lemma 2.3)**: given an adapted deformation `Ψ`
for `γ`, `A`-continuable `f`, `B`-continuable `g`, and `‖γ 0‖ / b < ρ < a`, there is an analytic
continuation `h : I → ℂ → ℂ` of `(hadamardMul f g).evalAt` along `γ` represented near each `γ t`
by the deformed-contour Hadamard integral over `s ↦ Ψ t (ρ * exp (2πis))`. -/
theorem hadamardMul_deformed_contour_continuation
    {A B : Set ℂ} {f g : PowerSeries ℂ} {γ : I → ℂ} {a b ρ : ℝ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hf : IsOmContinuable A f) (hg : IsOmContinuable B g)
    (hγc : Continuous γ) (hγ_ne : ∀ t : I, γ t ≠ 0)
    (ha : 0 < a) (hb : 0 < b)
    (hA_min : ∀ α ∈ A \ {0}, a ≤ ‖α‖) (hB_min : ∀ β ∈ B \ {0}, b ≤ ‖β‖)
    (hρ_lo : ‖γ 0‖ / b < ρ) (hρ_hi : ρ < a)
    (hΨ : IsAdaptedDeformation A B γ Ψ) :
    ∃ h : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong h γ univ ∧
      h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt ∧
      ∀ t : I, ∃ (F G : I → ℂ → ℂ) (rF rG : ℝ),
        0 < rF ∧ 0 < rG ∧
        (∀ s : I, AnalyticOnNhd ℂ (F s)
          (ball (Ψ t (ρ * Complex.exp (2 * π * Complex.I * s))) rF)) ∧
        (∀ s : I, AnalyticOnNhd ℂ (G s)
          (ball (γ t / Ψ t (ρ * Complex.exp (2 * π * Complex.I * s))) rG)) ∧
        (∀ s : I, ∃ F_path : I → ℂ → ℂ,
          TauCeti.IsAnalyticContinuationAlong F_path
            (fun τ : I ↦ Ψ τ (ρ * Complex.exp (2 * π * Complex.I * s))) univ ∧
          F_path 0 =ᶠ[𝓝 (ρ * Complex.exp (2 * π * Complex.I * s))] f.evalAt ∧
          F s =ᶠ[𝓝 (Ψ t (ρ * Complex.exp (2 * π * Complex.I * s)))] F_path t) ∧
        (∀ s : I, ∃ G_path : I → ℂ → ℂ,
          TauCeti.IsAnalyticContinuationAlong G_path
            (fun τ : I ↦ γ τ / Ψ τ (ρ * Complex.exp (2 * π * Complex.I * s))) univ ∧
          G_path 0 =ᶠ[𝓝 (γ 0 / (ρ * Complex.exp (2 * π * Complex.I * s)))] g.evalAt ∧
          G s =ᶠ[𝓝 (γ t / Ψ t (ρ * Complex.exp (2 * π * Complex.I * s)))] G_path t) ∧
        ∀ᶠ ξ in 𝓝 (γ t), h t ξ =
          (2 * π * Complex.I : ℂ)⁻¹ *
            ∫ s in (0 : ℝ)..1,
              let ζ := Ψ t ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * s))
              F (projIcc (0 : ℝ) 1 zero_le_one s) ζ *
                G (projIcc (0 : ℝ) 1 zero_le_one s) (ξ / ζ) * ζ⁻¹ *
                deriv (fun u : ℝ ↦ Ψ t ((ρ : ℂ) * Complex.exp (2 * π * Complex.I * u))) s := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (by positivity) hρ_lo
  have hfa : (Real.toNNReal a : ℝ≥0∞) ≤ f.radius :=
    le_radius_of_isOmContinuable_of_forall_norm_le hf ha hA_min
  have hgb : (Real.toNNReal b : ℝ≥0∞) ≤ g.radius :=
    le_radius_of_isOmContinuable_of_forall_norm_le hg hb hB_min
  have hρf : (Real.toNNReal ρ : ℝ≥0∞) < f.radius := by
    have hlt : (Real.toNNReal ρ : ℝ≥0∞) < (Real.toNNReal a : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal ρ hρ_pos.le,
        Real.coe_toNNReal a ha.le]
      exact hρ_hi
    exact hlt.trans_le hfa
  let ι : ℝ → I := projIcc (0 : ℝ) 1 zero_le_one
  let ζ₀ : ℝ → ℂ := fun s ↦ (ρ : ℂ) * Complex.exp (2 * π * Complex.I * s)
  have hζ₀_cont : Continuous ζ₀ := by unfold ζ₀; fun_prop
  have hζ₀_norm : ∀ s : ℝ, ‖ζ₀ s‖ = ρ := fun s ↦ by
    have hexp : ‖Complex.exp (2 * π * Complex.I * s)‖ = 1 := by
      rw [show (2 * π * Complex.I * (s : ℂ)) = ((2 * π * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [ζ₀, Real.norm_of_nonneg hρ_pos.le, hexp]
  have hζ₀_ne : ∀ s : ℝ, ζ₀ s ≠ 0 := fun s h ↦ by
    have := hζ₀_norm s
    rw [h, norm_zero] at this
    linarith
  have hζ₀_closed : ζ₀ 1 = ζ₀ 0 := by simp [ζ₀, Complex.exp_two_pi_mul_I]
  have hζ₀_ac : AbsolutelyContinuousOnInterval ζ₀ 0 1 := by
    have h_real : ContDiff ℝ 1 (fun s : ℝ ↦ (s : ℂ)) := by
      have h : (fun s : ℝ ↦ (s : ℂ)) = Complex.ofRealCLM :=
        funext fun s ↦ (Complex.ofRealCLM_apply s).symm
      rw [h]
      exact Complex.ofRealCLM.contDiff
    have hcd : ContDiff ℝ 1 ζ₀ := contDiff_const.mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul h_real))
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hζ₀_disc : ∀ s : ℝ, ζ₀ s ∈ openDiscOfConvergence f := fun s ↦ by
    rw [mem_openDiscOfConvergence]
    have hnn : (‖ζ₀ s‖₊ : ℝ≥0∞) = (Real.toNNReal ρ : ℝ≥0∞) := by
      rw [ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm, Real.coe_toNNReal ρ hρ_pos.le,
        hζ₀_norm s]
    rwa [hnn]
  have hζ₀_nA : ∀ s : ℝ, ζ₀ s ∉ A := fun s hmem ↦ by
    have h1 : a ≤ ‖ζ₀ s‖ := hA_min (ζ₀ s) ⟨hmem, hζ₀_ne s⟩
    linarith [hζ₀_norm s]
  have hq₀_lt_b : ‖γ 0‖ / ρ < b := (div_lt_comm₀ hb hρ_pos).mp hρ_lo
  have hq₀_disc : ∀ s : ℝ, γ 0 / ζ₀ s ∈ openDiscOfConvergence g := fun s ↦ by
    rw [mem_openDiscOfConvergence]
    have hlt : (‖γ 0 / ζ₀ s‖₊ : ℝ≥0∞) < (Real.toNNReal b : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, norm_div, hζ₀_norm s,
        Real.coe_toNNReal b hb.le]
      exact hq₀_lt_b
    exact hlt.trans_le hgb
  have hq₀_nB' : ∀ s : ℝ, γ 0 / ζ₀ s ∉ B \ {0} := fun s hmem ↦ by
    have h1 : b ≤ ‖γ 0 / ζ₀ s‖ := hB_min (γ 0 / ζ₀ s) hmem
    rw [norm_div, hζ₀_norm s] at h1
    linarith
  let Γ : I → ℝ → ℂ := fun t s ↦ Ψ t (ζ₀ s)
  have hΓ_joint : Continuous (fun p : I × ℝ ↦ Γ p.1 p.2) :=
    hΨ.continuous_uncurry.comp (continuous_fst.prodMk (hζ₀_cont.comp continuous_snd))
  have hΓ_init : ∀ s : ℝ, Γ 0 s = ζ₀ s := fun s ↦ by simp [Γ, hΨ.init_id]
  have hΓ_closed : ∀ t : I, Γ t 1 = Γ t 0 := fun t ↦ by simp [Γ, hζ₀_closed]
  have hΓ_ac : ∀ t : I, AbsolutelyContinuousOnInterval (Γ t) 0 1 := fun t ↦
    hΨ.absolutelyContinuousOnInterval_comp t hζ₀_ac
  have hΓ_ne : ∀ t : I, ∀ s : ℝ, Γ t s ≠ 0 := fun t s ↦ hΨ.ne_zero (hζ₀_ne s) t
  have hΓ_nA : ∀ t : I, ∀ s : ℝ, Γ t s ∉ A := fun t s ↦ hΨ.not_mem_A (hζ₀_nA s) t
  have hq_nB : ∀ t : I, ∀ s : ℝ, γ t / Γ t s ∉ B := fun t s hmem ↦ by
    have hq_ne : γ t / Γ t s ≠ 0 := div_ne_zero (hγ_ne t) (hΓ_ne t s)
    exact (hΨ.div_not_mem_B (hζ₀_ne s) (hq₀_nB' s) t).2 ⟨hmem, hq_ne⟩
  have hF_raw_ex : ∀ s : I, ∃ F_s : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong F_s (fun t : I ↦ Γ t s) univ ∧
        F_s 0 =ᶠ[𝓝 (ζ₀ s)] f.evalAt := fun s ↦ by
    have hcont : TauCeti.ContinuesAlong f.evalAt (fun t : I ↦ Γ t s) :=
      hf.continuesAlong (hΓ_joint.comp (continuous_id.prodMk continuous_const))
        (fun t ↦ hΓ_nA t s) (by simpa [hΓ_init] using hζ₀_disc s)
    obtain ⟨F_s, h1, h2⟩ := TauCeti.continuesAlong_iff_exists.mp hcont
    exact ⟨F_s, h1, by simpa [hΓ_init] using h2⟩
  have hG_raw_ex : ∀ s : I, ∃ G_s : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong G_s (fun t : I ↦ γ t / Γ t s) univ ∧
        G_s 0 =ᶠ[𝓝 (γ 0 / ζ₀ s)] g.evalAt := fun s ↦ by
    have hc_q : Continuous (fun t : I ↦ γ t / Γ t s) :=
      hγc.div (hΓ_joint.comp (continuous_id.prodMk continuous_const)) fun t ↦ hΓ_ne t s
    have hcont : TauCeti.ContinuesAlong g.evalAt (fun t : I ↦ γ t / Γ t s) :=
      hg.continuesAlong hc_q (fun t ↦ hq_nB t s) (by simpa [hΓ_init] using hq₀_disc s)
    obtain ⟨G_s, h1, h2⟩ := TauCeti.continuesAlong_iff_exists.mp hcont
    exact ⟨G_s, h1, by simpa [hΓ_init] using h2⟩
  choose F_raw hF_raw hF_raw0 using hF_raw_ex
  choose G_raw hG_raw hG_raw0 using hG_raw_ex
  let H_F : I × I → ℂ := fun p ↦ Γ p.2 p.1
  have hH_F_cont : Continuous H_F :=
    hΓ_joint.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  let H_G : I × I → ℂ := fun p ↦ γ p.2 / Γ p.2 p.1
  have hH_G_cont : Continuous H_G :=
    (hγc.comp continuous_snd).div hH_F_cont fun p ↦ hΓ_ne p.2 p.1
  have hF_slice : ∀ t : I, TauCeti.IsAnalyticContinuationAlong (fun s : I ↦ F_raw s t)
      (fun s : I ↦ Γ t s) univ := fun t ↦
    monodromy_along_homotopy_slice hH_F_cont hF_raw (isOpen_openDiscOfConvergence f)
      (analyticOnNhd_evalAt_openDiscOfConvergence f).differentiableOn
      (fun s ↦ by simpa [H_F, hΓ_init] using hζ₀_disc s)
      (fun s ↦ by simpa [H_F, hΓ_init] using hF_raw0 s) t
  have hG_slice : ∀ t : I, TauCeti.IsAnalyticContinuationAlong (fun s : I ↦ G_raw s t)
      (fun s : I ↦ γ t / Γ t s) univ := fun t ↦
    monodromy_along_homotopy_slice hH_G_cont hG_raw (isOpen_openDiscOfConvergence g)
      (analyticOnNhd_evalAt_openDiscOfConvergence g).differentiableOn
      (fun s ↦ by simpa [H_G, hΓ_init] using hq₀_disc s)
      (fun s ↦ by simpa [H_G, hΓ_init] using hG_raw0 s) t
  have hF_loop : ∀ t : I, F_raw 1 t =ᶠ[𝓝 (Γ t 0)] F_raw 0 t := fun t ↦ by
    have h1 : TauCeti.IsAnalyticContinuationAlong (F_raw 1) (fun τ : I ↦ Γ τ 0) univ :=
      (hF_raw 1).congr_path fun τ _ ↦ by simp [Γ, hζ₀_closed]
    have h10 : F_raw 1 0 =ᶠ[𝓝 (Γ 0 0)] F_raw 0 0 := by
      have h_at1 : F_raw 1 0 =ᶠ[𝓝 (ζ₀ 0)] f.evalAt := by
        simpa [hζ₀_closed] using hF_raw0 1
      have h_at0 : f.evalAt =ᶠ[𝓝 (ζ₀ 0)] F_raw 0 0 := by
        simpa using (hF_raw0 0).symm
      simpa [hΓ_init] using h_at1.trans h_at0
    exact h1.eventuallyEq (hF_raw 0) isPreconnected_univ (mem_univ 0) (mem_univ t) h10
  have hG_loop : ∀ t : I, G_raw 1 t =ᶠ[𝓝 (γ t / Γ t 0)] G_raw 0 t := fun t ↦ by
    have h1 : TauCeti.IsAnalyticContinuationAlong (G_raw 1) (fun τ : I ↦ γ τ / Γ τ 0) univ :=
      (hG_raw 1).congr_path fun τ _ ↦ by simp [Γ, hζ₀_closed]
    have h10 : G_raw 1 0 =ᶠ[𝓝 (γ 0 / Γ 0 0)] G_raw 0 0 := by
      have h_at1 : G_raw 1 0 =ᶠ[𝓝 (γ 0 / ζ₀ 0)] g.evalAt := by
        simpa [hζ₀_closed] using hG_raw0 1
      have h_at0 : g.evalAt =ᶠ[𝓝 (γ 0 / ζ₀ 0)] G_raw 0 0 := by
        simpa using (hG_raw0 0).symm
      simpa [hΓ_init] using h_at1.trans h_at0
    exact h1.eventuallyEq (hG_raw 0) isPreconnected_univ (mem_univ 0) (mem_univ t) h10
  choose rF hrF_pos F_rep hF_rep_ana hF_rep_eq hF_rep_loc using
    fun t : I ↦ (hF_slice t).exists_representatives isCompact_univ
  choose rG hrG_pos G_rep hG_rep_ana hG_rep_eq hG_rep_loc using
    fun t : I ↦ (hG_slice t).exists_representatives isCompact_univ
  let h : I → ℂ → ℂ := fun t ξ ↦ (2 * π * Complex.I : ℂ)⁻¹ *
    ∫ s in (0 : ℝ)..1, F_rep t (ι s) (Γ t s) * G_rep t (ι s) (ξ / Γ t s) * (Γ t s)⁻¹ *
      deriv (Γ t) s
  have hm_ex : ∀ t : I, ∃ m > 0, ∀ s : I, m ≤ ‖Γ t s‖ := fun t ↦ by
    have hcont : Continuous (fun s : I ↦ ‖Γ t s‖) :=
      (hΓ_joint.comp (continuous_const.prodMk continuous_subtype_val)).norm
    obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty) hcont.continuousOn
    exact ⟨‖Γ t s₀‖, norm_pos_iff.mpr (hΓ_ne t s₀), fun s ↦ hs₀ (mem_univ s)⟩
  have hh_ana : ∀ t : I, AnalyticAt ℂ (h t) (γ t) := fun t ↦ by
    obtain ⟨m_t, hm_t, hm_le⟩ := hm_ex t
    refine analyticAt_deformed_contour_integral (hrF_pos t) (hrG_pos t)
      (mul_pos (hrG_pos t) hm_t) (hΓ_ac t) (hΓ_ne t) (fun s ↦ hF_rep_ana t s (mem_univ s))
      (fun s ↦ by simpa using hF_rep_loc t s (mem_univ s))
      (fun s ↦ hG_rep_ana t s (mem_univ s))
      (fun s ↦ by simpa using hG_rep_loc t s (mem_univ s)) fun ξ hξ s ↦ ?_
    rw [mem_ball, dist_eq_norm, div_sub_div_same, norm_div]
    rw [mem_ball, dist_eq_norm] at hξ
    calc
      ‖ξ - γ t‖ / ‖Γ t (s : ℝ)‖ ≤ ‖ξ - γ t‖ / m_t :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_t (hm_le s)
      _ < (rG t * m_t) / m_t := div_lt_div_of_pos_right hξ hm_t
      _ = rG t := by field_simp [hm_t.ne']
  have hh_loc : ∀ t₀ : I, ∀ᶠ t in 𝓝 t₀, h t =ᶠ[𝓝 (γ t)] h t₀ := fun t₀ ↦ by
    obtain ⟨m₀, hm₀, hm₀_le⟩ := hm_ex t₀
    let r₀F := rF t₀
    let r₀G := rG t₀
    have hr₀F_pos : 0 < r₀F := hrF_pos t₀
    have hr₀G_pos : 0 < r₀G := hrG_pos t₀
    let r : ℝ := min r₀F (min (m₀ / 2) ((r₀G * m₀ * m₀) / (8 * (‖γ t₀‖ + 1))))
    have hr_pos : 0 < r :=
      lt_min hr₀F_pos (lt_min (half_pos hm₀) (div_pos (by positivity) (by positivity)))
    let δ_ξ₀ : ℝ := (r₀G / 4) * m₀
    have hδ_ξ₀ : 0 < δ_ξ₀ := by positivity
    have hq_in_r₀G : ∀ ξ ∈ ball (γ t₀) δ_ξ₀, ∀ s : I, ∀ ζ ∈ ball (Γ t₀ s) r,
        ζ ≠ 0 ∧ ζ ∈ ball (Γ t₀ s) r₀F ∧ ξ / ζ ∈ ball (γ t₀ / Γ t₀ s) r₀G := by
      intro ξ hξ s ζ hζ
      have hr1 : r ≤ r₀F := min_le_left _ _
      have hr2 : r ≤ m₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr3 : r ≤ (r₀G * m₀ * m₀) / (8 * (‖γ t₀‖ + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hζ_norm : m₀ / 2 < ‖ζ‖ := by
        have h1 : dist ζ (Γ t₀ s) < r := mem_ball.mp hζ
        have h2 : ‖Γ t₀ s‖ - ‖ζ‖ ≤ ‖Γ t₀ s - ζ‖ := norm_sub_norm_le _ _
        rw [← dist_eq_norm, dist_comm] at h2
        linarith [hm₀_le s]
      have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      refine ⟨hζ_ne, ball_subset_ball hr1 hζ, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have hsplit : ξ / ζ - γ t₀ / Γ t₀ s =
          (ξ - γ t₀) / ζ + γ t₀ * (Γ t₀ s - ζ) / (ζ * Γ t₀ s) := by
        field_simp [hζ_ne, hΓ_ne t₀ s]; ring
      rw [hsplit]
      have hterm1 : ‖(ξ - γ t₀) / ζ‖ < r₀G / 2 := by
        rw [norm_div, div_lt_iff₀ (by linarith)]
        have h1 : ‖ξ - γ t₀‖ < (r₀G / 4) * m₀ := by simpa [dist_eq_norm, δ_ξ₀] using hξ
        have h2 : (r₀G / 4) * m₀ < (r₀G / 2) * ‖ζ‖ := by
          have : (r₀G / 2) * (m₀ / 2) = (r₀G / 4) * m₀ := by ring
          nlinarith
        exact h1.trans h2
      have hterm2 : ‖γ t₀ * (Γ t₀ s - ζ) / (ζ * Γ t₀ s)‖ < r₀G / 4 := by
        rw [norm_div, norm_mul, norm_mul,
          div_lt_iff₀ (mul_pos (by linarith) (by linarith [hm₀_le s]))]
        have hζ_dist : ‖Γ t₀ s - ζ‖ < r := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact mem_ball.mp hζ
        have h_num : ‖γ t₀‖ * ‖Γ t₀ s - ζ‖ ≤ ‖γ t₀‖ * r := by gcongr
        have h_r : ‖γ t₀‖ * r ≤ ‖γ t₀‖ * ((r₀G * m₀ * m₀) / (8 * (‖γ t₀‖ + 1))) := by gcongr
        have h_frac :
            ‖γ t₀‖ * ((r₀G * m₀ * m₀) / (8 * (‖γ t₀‖ + 1))) < (r₀G / 4) * ((m₀ / 2) * m₀) := by
          have hpos : 0 < ‖γ t₀‖ + 1 := by positivity
          have h1 : ‖γ t₀‖ / (‖γ t₀‖ + 1) < 1 := (div_lt_one hpos).mpr (lt_add_one _)
          have h2 : ‖γ t₀‖ * ((r₀G * m₀ * m₀) / (8 * (‖γ t₀‖ + 1))) =
              (‖γ t₀‖ / (‖γ t₀‖ + 1)) * ((r₀G / 4) * ((m₀ / 2) * m₀)) := by
            field_simp; ring
          rw [h2]
          exact mul_lt_of_lt_one_left (by positivity) h1
        have h_den : (r₀G / 4) * ((m₀ / 2) * m₀) < (r₀G / 4) * (‖ζ‖ * ‖Γ t₀ s‖) := by
          have hmul : (m₀ / 2) * m₀ < ‖ζ‖ * ‖Γ t₀ s‖ := calc
            (m₀ / 2) * m₀ < ‖ζ‖ * m₀ := mul_lt_mul_of_pos_right hζ_norm hm₀
            _ ≤ ‖ζ‖ * ‖Γ t₀ s‖ := mul_le_mul_of_nonneg_left (hm₀_le s) (by positivity)
          exact mul_lt_mul_of_pos_left hmul (by positivity)
        linarith
      exact (norm_add_le _ _).trans_lt (by linarith)
    obtain ⟨δ_F, hδ_F, hF_close⟩ := uniform_close_rep_eq hH_F_cont hF_raw hr₀F_pos
      (fun s ↦ hF_rep_ana t₀ s (mem_univ s))
      (fun s ↦ by simpa [H_F] using hF_rep_eq t₀ s (mem_univ s))
    obtain ⟨δ_G, hδ_G, hG_close⟩ := uniform_close_rep_eq hH_G_cont hG_raw hr₀G_pos
      (fun s ↦ hG_rep_ana t₀ s (mem_univ s))
      (fun s ↦ by simpa [H_G] using hG_rep_eq t₀ s (mem_univ s))
    obtain ⟨δ_Γ, hδ_Γ, huc_Γ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hH_F_cont) (r / 4) (by positivity)
    have hγ_near : ∀ᶠ t in 𝓝 t₀, dist (γ t) (γ t₀) < δ_ξ₀ / 2 :=
      Metric.tendsto_nhds.mp hγc.continuousAt (δ_ξ₀ / 2) (half_pos hδ_ξ₀)
    filter_upwards [Metric.ball_mem_nhds t₀ hδ_F, Metric.ball_mem_nhds t₀ hδ_G,
      Metric.ball_mem_nhds t₀ hδ_Γ, hγ_near] with t htF htG htΓ htγ
    obtain ⟨m_t, hm_t, hm_t_le⟩ := hm_ex t
    let δ_ξ : ℝ := min (δ_ξ₀ / 2) (min (rG t * m_t) ((r₀G / 2) * m_t))
    have hδ_ξ : 0 < δ_ξ :=
      lt_min (half_pos hδ_ξ₀) (lt_min (mul_pos (hrG_pos t) hm_t) (mul_pos (half_pos hr₀G_pos) hm_t))
    refine eventuallyEq_of_mem (Metric.ball_mem_nhds (γ t) hδ_ξ) fun ξ hξ ↦ ?_
    have hξ0 : ξ ∈ ball (γ t₀) δ_ξ₀ := by
      have h1 : dist ξ (γ t) < δ_ξ₀ / 2 := (mem_ball.mp hξ).trans_le (min_le_left _ _)
      exact mem_ball.mpr ((dist_triangle ξ (γ t) (γ t₀)).trans_lt (by linarith))
    let φ : I → ℂ → ℂ := fun s ζ ↦ F_rep t₀ s ζ * G_rep t₀ s (ξ / ζ) * ζ⁻¹
    have hφ_diff : ∀ s : I, DifferentiableOn ℂ (φ s) (ball (Γ t₀ s) r) := fun s ↦ by
      intro ζ hζ
      obtain ⟨hζ_ne, hζ_F, hζ_G⟩ := hq_in_r₀G ξ hξ0 s ζ hζ
      have hdF : DifferentiableAt ℂ (F_rep t₀ s) ζ :=
        (hF_rep_ana t₀ s (mem_univ s) ζ hζ_F).differentiableAt
      have hdG : DifferentiableAt ℂ (fun w ↦ G_rep t₀ s (ξ / w)) ζ :=
        ((hG_rep_ana t₀ s (mem_univ s) (ξ / ζ) hζ_G).differentiableAt).comp ζ
          (differentiableAt_const ξ |>.div differentiableAt_id hζ_ne)
      exact ((hdF.mul hdG).mul (differentiableAt_inv hζ_ne)).differentiableWithinAt
    have hφ_loc : ∀ s : I, ∀ᶠ u in 𝓝 s, φ u =ᶠ[𝓝 (Γ t₀ s)] φ s := fun s ↦ by
      have huF : ∀ᶠ u in 𝓝 s, EqOn (F_rep t₀ u) (F_rep t₀ s) (ball (Γ t₀ s) r₀F) := by
        simpa using hF_rep_loc t₀ s (mem_univ s)
      have huG : ∀ᶠ u in 𝓝 s, EqOn (G_rep t₀ u) (G_rep t₀ s) (ball (γ t₀ / Γ t₀ s) r₀G) := by
        simpa using hG_rep_loc t₀ s (mem_univ s)
      filter_upwards [huF, huG] with u hFu hGu
      refine eventuallyEq_of_mem (Metric.ball_mem_nhds (Γ t₀ s) hr_pos) fun ζ hζ ↦ ?_
      obtain ⟨_, hζ_F, hζ_G⟩ := hq_in_r₀G ξ hξ0 s ζ hζ
      simp only [φ, hFu hζ_F, hGu hζ_G]
    have hφ_end : φ 1 =ᶠ[𝓝 (Γ t₀ 0)] φ 0 := by
      have hF10 : F_rep t₀ 1 =ᶠ[𝓝 (Γ t₀ 0)] F_rep t₀ 0 := by
        have h1 : F_rep t₀ 1 =ᶠ[𝓝 (Γ t₀ 1)] F_raw 1 t₀ := hF_rep_eq t₀ 1 (mem_univ 1)
        rw [hΓ_closed t₀] at h1
        exact (h1.trans (hF_loop t₀)).trans (hF_rep_eq t₀ 0 (mem_univ 0)).symm
      have hG10 : G_rep t₀ 1 =ᶠ[𝓝 (γ t₀ / Γ t₀ 0)] G_rep t₀ 0 := by
        have h1 : G_rep t₀ 1 =ᶠ[𝓝 (γ t₀ / Γ t₀ 1)] G_raw 1 t₀ := hG_rep_eq t₀ 1 (mem_univ 1)
        rw [hΓ_closed t₀] at h1
        exact (h1.trans (hG_loop t₀)).trans (hG_rep_eq t₀ 0 (mem_univ 0)).symm
      have hG_eq : EqOn (G_rep t₀ 1) (G_rep t₀ 0) (ball (γ t₀ / Γ t₀ 0) r₀G) := by
        have h1_ana : AnalyticOnNhd ℂ (G_rep t₀ 1) (ball (γ t₀ / Γ t₀ 0) r₀G) := by
          simpa [hΓ_closed t₀] using hG_rep_ana t₀ 1 (mem_univ 1)
        exact h1_ana.eqOn_of_preconnected_of_eventuallyEq (hG_rep_ana t₀ 0 (mem_univ 0))
          (convex_ball _ _).isPreconnected (mem_ball_self hr₀G_pos) hG10
      filter_upwards [hF10, Metric.ball_mem_nhds (Γ t₀ 0) hr_pos] with ζ hFζ hζ
      obtain ⟨_, _, hζ_G⟩ := hq_in_r₀G ξ hξ0 0 ζ hζ
      simp only [φ, hFζ, hG_eq hζ_G]
    have hdist_Γ : ∀ s : I, dist (Γ t s) (Γ t₀ s) < r / 4 := fun s ↦
      huc_Γ (a := (s, t)) (b := (s, t₀)) (by simpa [Prod.dist_eq] using htΓ)
    have hint_eq := integral_eq_integral_of_close_absolutelyContinuous_loops hr_pos
      (hΓ_ac t₀) (hΓ_ac t) (hΓ_closed t₀) (hΓ_closed t) hφ_diff hφ_loc hφ_end hdist_Γ
    have hF_t_eq : ∀ s : I, F_rep t s (Γ t s) = F_rep t₀ s (Γ t s) := fun s ↦ by
      have hraw_eq : F_raw s t =ᶠ[𝓝 (Γ t s)] F_rep t₀ s := by
        simpa [H_F] using (hF_close t htF).2 s
      have hev : F_rep t s =ᶠ[𝓝 (Γ t s)] F_rep t₀ s :=
        (hF_rep_eq t s (mem_univ s)).trans hraw_eq
      exact hev.eq_of_nhds
    have hG_t_eq : ∀ s : I, G_rep t s (ξ / Γ t s) = G_rep t₀ s (ξ / Γ t s) := fun s ↦ by
      have hG_ana_t := hG_rep_ana t s (mem_univ s)
      have hG_ana_t0 := hG_rep_ana t₀ s (mem_univ s)
      have hev : G_rep t s =ᶠ[𝓝 (γ t / Γ t s)] G_rep t₀ s :=
        (hG_rep_eq t s (mem_univ s)).trans (by simpa [H_G] using (hG_close t htG).2 s)
      have hq_in_t : γ t / Γ t s ∈ ball (γ t₀ / Γ t₀ s) r₀G :=
        mem_ball.mpr (by simpa [H_G] using ((hG_close t htG).1 s).trans (half_lt_self hr₀G_pos))
      have h_eqon := eqOn_of_eventuallyEq_ball_inter hG_ana_t.differentiableOn
        hG_ana_t0.differentiableOn (mem_ball_self (hrG_pos t)) hq_in_t hev
      have hd_ξ : dist ξ (γ t) < rG t * m_t :=
        (mem_ball.mp hξ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hd_ξ0 : dist ξ (γ t) < (r₀G / 2) * m_t :=
        (mem_ball.mp hξ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hmem1 : ξ / Γ t s ∈ ball (γ t / Γ t s) (rG t) := by
        rw [mem_ball, dist_eq_norm, div_sub_div_same, norm_div]
        rw [dist_eq_norm] at hd_ξ
        calc
          ‖ξ - γ t‖ / ‖Γ t (s : ℝ)‖ ≤ ‖ξ - γ t‖ / m_t :=
            div_le_div_of_nonneg_left (norm_nonneg _) hm_t (hm_t_le s)
          _ < (rG t * m_t) / m_t := div_lt_div_of_pos_right hd_ξ hm_t
          _ = rG t := by field_simp [hm_t.ne']
      have hmem2 : ξ / Γ t s ∈ ball (γ t₀ / Γ t₀ s) r₀G := by
        have h1 : dist (ξ / Γ t s) (γ t / Γ t s) < r₀G / 2 := by
          rw [dist_eq_norm, div_sub_div_same, norm_div]
          rw [dist_eq_norm] at hd_ξ0
          calc
            ‖ξ - γ t‖ / ‖Γ t (s : ℝ)‖ ≤ ‖ξ - γ t‖ / m_t :=
              div_le_div_of_nonneg_left (norm_nonneg _) hm_t (hm_t_le s)
            _ < ((r₀G / 2) * m_t) / m_t := div_lt_div_of_pos_right hd_ξ0 hm_t
            _ = r₀G / 2 := by field_simp [hm_t.ne']
        have h2 : dist (γ t / Γ t s) (γ t₀ / Γ t₀ s) < r₀G / 2 :=
          by simpa [H_G] using (hG_close t htG).1 s
        exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith))
      exact h_eqon ⟨hmem1, hmem2⟩
    have hRHS_eq :
        (∫ s in (0 : ℝ)..1, φ (ι s) (Γ t s) * deriv (Γ t) s) =
          ∫ s in (0 : ℝ)..1, F_rep t (ι s) (Γ t s) * G_rep t (ι s) (ξ / Γ t s) * (Γ t s)⁻¹ *
            deriv (Γ t) s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
      have hιs : ((ι s : I) : ℝ) = s := by simp [ι, projIcc_of_mem zero_le_one hs']
      have hFs : F_rep t (ι s) (Γ t s) = F_rep t₀ (ι s) (Γ t s) := by
        simpa only [hιs] using hF_t_eq (ι s)
      have hGs : G_rep t (ι s) (ξ / Γ t s) = G_rep t₀ (ι s) (ξ / Γ t s) := by
        simpa only [hιs] using hG_t_eq (ι s)
      dsimp only [φ]
      rw [hFs, hGs]
    dsimp only [h]
    congr 1
    exact hRHS_eq.symm.trans hint_eq.symm
  have hh0 : h 0 =ᶠ[𝓝 (γ 0)] (hadamardMul f g).evalAt := by
    let η : ℝ := (b - ‖γ 0‖ / ρ) / 2
    have hη_pos : 0 < η := half_pos (sub_pos.mpr hq₀_lt_b)
    let r₀' : ℝ := min (rG 0) η
    have hr₀'_pos : 0 < r₀' := lt_min (hrG_pos 0) hη_pos
    refine eventuallyEq_of_mem (Metric.ball_mem_nhds (γ 0) (mul_pos hr₀'_pos hρ_pos)) fun ξ hξ ↦ ?_
    have hF_0 : ∀ s : I, F_rep 0 s (ζ₀ s) = f.evalAt (ζ₀ s) := fun s ↦ by
      have h1 := (hF_rep_eq 0 s (mem_univ s)).trans (by simpa [hΓ_init] using hF_raw0 s)
      simpa [hΓ_init] using h1.eq_of_nhds
    have hG_0 : ∀ s : I, G_rep 0 s (ξ / ζ₀ s) = g.evalAt (ξ / ζ₀ s) := fun s ↦ by
      have hball_sub : ball (γ 0 / ζ₀ s) r₀' ⊆ openDiscOfConvergence g := fun w hw ↦ by
        rw [mem_openDiscOfConvergence]
        have hnorm_w : ‖w‖ < b := by
          have h1 : dist w (γ 0 / ζ₀ s) < η := (mem_ball.mp hw).trans_le (min_le_right _ _)
          have h2 : ‖w‖ - ‖γ 0 / ζ₀ s‖ ≤ dist w (γ 0 / ζ₀ s) := by
            rw [dist_eq_norm]; exact norm_sub_norm_le _ _
          rw [norm_div, hζ₀_norm s] at h2
          dsimp only [η] at h1
          linarith
        have hnn : (‖w‖₊ : ℝ≥0∞) < (Real.toNNReal b : ℝ≥0∞) := by
          rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.coe_toNNReal b hb.le]
          exact hnorm_w
        exact hnn.trans_le hgb
      have hG_ana0 : AnalyticOnNhd ℂ (G_rep 0 s) (ball (γ 0 / ζ₀ s) r₀') :=
        (hG_rep_ana 0 s (mem_univ s)).mono (by
          simpa [hΓ_init] using ball_subset_ball (min_le_left (rG 0) η))
      have hg_ana0 : AnalyticOnNhd ℂ g.evalAt (ball (γ 0 / ζ₀ s) r₀') :=
        (analyticOnNhd_evalAt_openDiscOfConvergence g).mono hball_sub
      have hev : G_rep 0 s =ᶠ[𝓝 (γ 0 / ζ₀ s)] g.evalAt := by
        have h1 := hG_rep_eq 0 s (mem_univ s)
        simp only [hΓ_init] at h1
        exact h1.trans (hG_raw0 s)
      have heq := hG_ana0.eqOn_of_preconnected_of_eventuallyEq hg_ana0
        (convex_ball _ _).isPreconnected (mem_ball_self hr₀'_pos) hev
      have hq_in : ξ / ζ₀ s ∈ ball (γ 0 / ζ₀ s) r₀' := by
        rw [mem_ball, dist_eq_norm, div_sub_div_same, norm_div, hζ₀_norm s, div_lt_iff₀ hρ_pos]
        simpa [dist_eq_norm] using hξ
      exact heq hq_in
    have hξg : (‖ξ‖₊ : ℝ≥0∞) < (Real.toNNReal ρ : ℝ≥0∞) * g.radius := by
      have hnorm_ξ : ‖ξ‖ < ρ * b := by
        have h1 : ‖ξ - γ 0‖ < η * ρ := by
          have := mem_ball.mp hξ
          rw [dist_eq_norm] at this
          exact this.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ_pos.le)
        have h2 : ‖ξ‖ - ‖γ 0‖ ≤ ‖ξ - γ 0‖ := norm_sub_norm_le _ _
        have h3 : ‖γ 0‖ + η * ρ < ρ * b := by
          have hqb : ‖γ 0‖ < ρ * b := by
            have := (div_lt_iff₀ hρ_pos).mp hq₀_lt_b
            linarith
          dsimp [η]
          have : (b - ‖γ 0‖ / ρ) / 2 * ρ = (ρ * b - ‖γ 0‖) / 2 := by
            field_simp [hρ_pos.ne']
          linarith
        linarith
      have hlt : (‖ξ‖₊ : ℝ≥0∞) < (Real.toNNReal ρ : ℝ≥0∞) * (Real.toNNReal b : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm,
          Real.coe_toNNReal ρ hρ_pos.le, Real.coe_toNNReal b hb.le]
        exact hnorm_ξ
      exact hlt.trans_le (by gcongr)
    have hderiv_ζ₀ : ∀ s : ℝ, deriv (Γ 0) s = ζ₀ s * (2 * π * Complex.I) := fun s ↦ by
      have hfun : Γ 0 = ζ₀ := funext hΓ_init
      rw [hfun]
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * π * Complex.I * (u : ℂ)) (2 * π * Complex.I) s := by
        simpa [Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.hasDerivAt.const_mul (2 * π * Complex.I)
      have hd : HasDerivAt ζ₀ (ζ₀ s * (2 * π * Complex.I)) s := by
        simpa [ζ₀, mul_assoc] using (Complex.hasDerivAt_exp _).comp s hlin |>.const_mul (ρ : ℂ)
      exact hd.deriv
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have heq_int : h 0 ξ = ∫ s in (0 : ℝ)..1, f.evalAt (ζ₀ s) * g.evalAt (ξ / ζ₀ s) := by
      dsimp only [h]
      have hcongr : EqOn (fun s : ℝ ↦ F_rep 0 (ι s) (Γ 0 s) * G_rep 0 (ι s) (ξ / Γ 0 s) *
          (Γ 0 s)⁻¹ * deriv (Γ 0) s)
          (fun s : ℝ ↦ (2 * π * Complex.I : ℂ) * (f.evalAt (ζ₀ s) * g.evalAt (ξ / ζ₀ s)))
          (uIcc (0 : ℝ) 1) := fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
        have hιs : ((ι s : I) : ℝ) = s := by simp [ι, projIcc_of_mem zero_le_one hs']
        have hFs : F_rep 0 (ι s) (ζ₀ s) = f.evalAt (ζ₀ s) := by
          simpa only [hιs] using hF_0 (ι s)
        have hGs : G_rep 0 (ι s) (ξ / ζ₀ s) = g.evalAt (ξ / ζ₀ s) := by
          simpa only [hιs] using hG_0 (ι s)
        dsimp only
        rw [hΓ_init s, hFs, hGs, hderiv_ζ₀ s]
        field_simp [hζ₀_ne s, hpi]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      field_simp [hpi]
    rw [heq_int, hadamardMul_eq_intervalIntegral hρ_pos hρf hξg]
  refine ⟨h, ⟨hγc.continuousOn, fun t _ ↦ hh_ana t, fun t₀ _ ↦ by
    rw [nhdsWithin_univ]; exact hh_loc t₀⟩, hh0, fun t ↦ ?_⟩
  refine ⟨F_rep t, G_rep t, rF t, rG t, hrF_pos t, hrG_pos t,
    fun s ↦ hF_rep_ana t s (mem_univ s), fun s ↦ hG_rep_ana t s (mem_univ s),
    fun s ↦ ⟨F_raw s, hF_raw s, hF_raw0 s, hF_rep_eq t s (mem_univ s)⟩,
    fun s ↦ ⟨G_raw s, hG_raw s, hG_raw0 s, hG_rep_eq t s (mem_univ s)⟩, ?_⟩
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- **Lemma 2.3**: if `f` is `A`-continuable, `g` is `B`-continuable, `γ` is a
nonvanishing continuous path with `‖γ 0‖ < a * b`, and `Ψ` is an adapted deformation for `γ`,
then `(hadamardMul f g).evalAt` admits analytic continuation along `γ`. -/
theorem continuesAlong_hadamardMul_of_isAdaptedDeformation
    {A B : Set ℂ} {f g : PowerSeries ℂ} {γ : I → ℂ} {a b : ℝ} {Ψ : I → ℂ ≃ₜ ℂ}
    (hf : IsOmContinuable A f) (hg : IsOmContinuable B g)
    (hγc : Continuous γ) (hγ_ne : ∀ t : I, γ t ≠ 0)
    (ha : 0 < a) (hb : 0 < b)
    (hA_min : ∀ α ∈ A \ {0}, a ≤ ‖α‖) (hB_min : ∀ β ∈ B \ {0}, b ≤ ‖β‖)
    (hγ0_lt : ‖γ 0‖ < a * b)
    (hΨ : IsAdaptedDeformation A B γ Ψ) :
    TauCeti.ContinuesAlong (hadamardMul f g).evalAt γ := by
  let ρ : ℝ := (‖γ 0‖ / b + a) / 2
  have hlt : ‖γ 0‖ / b < a := (div_lt_iff₀ hb).mpr (by linarith)
  have hρ_lo : ‖γ 0‖ / b < ρ := by dsimp [ρ]; linarith
  have hρ_hi : ρ < a := by dsimp [ρ]; linarith
  obtain ⟨h, hh_cont, hh_0, -⟩ := hadamardMul_deformed_contour_continuation
    hf hg hγc hγ_ne ha hb hA_min hB_min hρ_lo hρ_hi hΨ
  exact TauCeti.continuesAlong_iff_exists.mpr ⟨h, hh_cont, hh_0⟩

end HadamardContinuation

end Papers.arxiv_2012_14175
