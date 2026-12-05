module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03082.BrownianWitnesses
public import Papers.arxiv_2007_03082.QuadraticHarnessScale

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Canonical Brownian Non-Vacuity Witness for Quadratic-Harness Variance

Joint non-vacuity witness on `canonicalBrownianProcess` under `BrownianReal.canonicalLaw` for
Theorem 4.4 (Eq. (4.23a), Section 4.3, `main.tex` lines 1411--1434) of Bryc--Wesołowski--Zięba
(*Flows in near algebras with applications to harnesses*, `arXiv:2007.03082v3`).

## Main declarations

- `canonicalBrownian_satisfies_quadraticHarnessVariance`

## Source correspondence

- `main.tex` (Theorem 4.4, lines 1411--1434):
  `canonicalBrownianProcess` under `BrownianReal.canonicalLaw` witnesses all standing hypotheses
  and the conditional-variance conclusion with `(χ, σ, τ, γ, η, θ) = (1, 0, 0, 1, 0, 0)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### 1. Joint non-vacuity witness on canonical Brownian motion -/

section BrownianWitness

private lemma condVar_canonicalBrownian_pastFutureSigma {r s u : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    let X := canonicalBrownianProcess
    let P := BrownianReal.canonicalLaw
    Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun _ ↦ (s - r) * (u - s) / (u - r) := by
  intro X P
  let B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t η ↦ η t
  have hB : IsPreBrownianReal B P := BrownianReal.isPreBrownianReal_eval
  have hQH := isStandardQuadraticHarness_canonicalBrownian
  have hs0 : 0 ≤ s := hr.trans hrs.le; have hu0 : 0 ≤ u := hs0.trans hsu.le
  have hur_ne : u - r ≠ 0 := (sub_pos.mpr (hrs.trans hsu)).ne'
  let a : ℝ := (u - s) / (u - r); let b : ℝ := (s - r) / (u - r)
  let Z : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ X s ω - a * X r ω - b * X u ω
  let S := {t : ℝ | (0 ≤ t ∧ t ≤ r) ∨ u ≤ t}
  have hX_eval : ∀ (t : ℝ) (ht : 0 ≤ t) (ω : ℝ≥0 → ℝ), X t ω = B t.toNNReal ω := fun t _ ω ↦
    canonicalBrownianProcess_apply t ω
  have hG : IsGaussianProcess (Sum.elim (fun _ : Unit ↦ Z) (fun t : S ↦ X t.1)) P := by
    refine IsGaussianProcess.of_isGaussianProcess hB.isGaussianProcess ?_
    rintro ⟨⟩
    · classical
      let I : Finset ℝ≥0 := {s.toNNReal, r.toNNReal, u.toNNReal}
      let L : (I → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) ⟨s.toNNReal, by simp [I]⟩ -
          a • ContinuousLinearMap.proj (R := ℝ) ⟨r.toNNReal, by simp [I]⟩ -
          b • ContinuousLinearMap.proj (R := ℝ) ⟨u.toNNReal, by simp [I]⟩
      refine ⟨I, L, fun ω ↦ ?_⟩
      change L (fun i ↦ B i.1 ω) = Z ω
      simp only [L, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Z]
      rw [hX_eval s hs0 ω, hX_eval r hr ω, hX_eval u hu0 ω]
    · rename_i t
      have ht0 : 0 ≤ t.1 := t.2.elim And.left (le_trans hu0)
      exact ⟨{t.1.toNNReal}, ContinuousLinearMap.proj (R := ℝ) ⟨t.1.toNNReal, by simp⟩,
        fun ω ↦ by simp [B, hX_eval t.1 ht0 ω]⟩
  have hZ_meas : Measurable Z :=
    ((hQH.1.1 s hs0).sub ((hQH.1.1 r hr).const_mul a)).sub ((hQH.1.1 u hu0).const_mul b)
  have hcov0 : ∀ (_ : Unit) (t : S), cov[Z, X t.1; P] = 0 := by
    intro _ ⟨t, ht⟩
    have ht0 : 0 ≤ t := ht.elim And.left (le_trans hu0)
    have hcov_X : ∀ x : ℝ, 0 ≤ x → cov[X x, X t; P] = min x t := fun x hx ↦ by
      have hc := covariance_eq_sub (hQH.2.1 x hx) (hQH.2.1 t ht0)
      change cov[X x, X t; P] = ∫ ω, X x ω * X t ω ∂P - (∫ ω, X x ω ∂P) * ∫ ω, X t ω ∂P at hc
      rw [hc, hQH.2.2.2.1 x t hx ht0, hQH.2.2.1 x hx, hQH.2.2.1 t ht0]; ring
    have hsr_L2 : MemLp (fun ω ↦ X s ω - a * X r ω) 2 P :=
      (hQH.2.1 s hs0).sub ((hQH.2.1 r hr).const_mul a)
    change cov[fun ω ↦ (X s ω - a * X r ω) - b * X u ω, X t; P] = 0
    rw [covariance_fun_sub_left hsr_L2 ((hQH.2.1 u hu0).const_mul b) (hQH.2.1 t ht0),
      covariance_fun_sub_left (hQH.2.1 s hs0) ((hQH.2.1 r hr).const_mul a) (hQH.2.1 t ht0),
      covariance_const_mul_left, covariance_const_mul_left,
      hcov_X s hs0, hcov_X r hr, hcov_X u hu0]
    rcases ht with ⟨_, htr⟩ | hut
    · rw [min_eq_right (htr.trans hrs.le), min_eq_right htr,
        min_eq_right (htr.trans (hrs.trans hsu).le)]
      dsimp [a, b]; field_simp [hur_ne]; ring
    · rw [min_eq_left (hsu.le.trans hut), min_eq_left ((hrs.le.trans hsu.le).trans hut),
        min_eq_left hut]
      dsimp [a, b]; field_simp [hur_ne]; ring
  have hindep_fun : IndepFun Z (fun ω (t : S) ↦ X t.1 ω) P := by
    have h0 := IsGaussianProcess.indepFun_of_covariance_eq_zero hG
      (fun _ ↦ hZ_meas.aemeasurable)
      (fun t ↦ (hQH.1.1 t.1 (t.2.elim And.left (le_trans hu0))).aemeasurable) hcov0
    exact h0.comp (measurable_pi_apply ()) measurable_id
  have hcomap_S : MeasurableSpace.comap (fun ω (t : S) ↦ X t.1 ω) inferInstance =
      pastFutureSigma X r u := by
    rw [MeasurableSpace.comap_process_pi (fun (t : S) ω ↦ X t.1 ω), pastFutureSigma_def]
    refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t ht ↦ ?_)
    · change MeasurableSpace.comap (X t.1) inferInstance ≤ _
      rw [BorelSpace.measurable_eq (α := ℝ)]; exact le_iSup₂_of_le t.1 t.2 le_rfl
    · rw [← BorelSpace.measurable_eq (α := ℝ)]
      exact le_iSup (fun (q : S) ↦ MeasurableSpace.comap (fun ω ↦ X q.1 ω) inferInstance) ⟨t, ht⟩
  rw [IndepFun_iff_Indep, hcomap_S] at hindep_fun
  have hZsq_ce : P[fun ω ↦ Z ω ^ 2 | pastFutureSigma X r u] =ᵐ[P] fun _ ↦ ∫ ω, Z ω ^ 2 ∂P :=
    condExp_indep_eq hZ_meas.comap_le (pastFutureSigma_le (r := r) hQH.1.1 hu0)
      ((comap_measurable Z).pow_const 2).stronglyMeasurable hindep_fun
  have hvar_Z : Var[X s; P | pastFutureSigma X r u] =ᵐ[P]
      P[fun ω ↦ Z ω ^ 2 | pastFutureSigma X r u] := by
    rw [condVar]
    refine condExp_congr_ae ?_
    filter_upwards [hQH.1.2.2 r s u hr hrs hsu] with ω hω
    change (X s ω - P[X s | pastFutureSigma X r u] ω) ^ 2 = Z ω ^ 2
    rw [hω]; dsimp [Z, X, a, b]; ring
  have hint_Z2 : ∫ ω, Z ω ^ 2 ∂P = (s - r) * (u - s) / (u - r) := by
    have hi := fun x y hx hy ↦ integrable_mul_of_memLp_two (hQH.2.1 x hx) (hQH.2.1 y hy)
    let g₁ : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ X s ω * X s ω + a ^ 2 * (X r ω * X r ω)
    let g₂ : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ b ^ 2 * (X u ω * X u ω) - 2 * a * (X r ω * X s ω)
    let g₃ : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ 2 * a * b * (X r ω * X u ω) - 2 * b * (X s ω * X u ω)
    have hg₁ : Integrable g₁ P := (hi s s hs0 hs0).add ((hi r r hr hr).const_mul (a ^ 2))
    have hg₂ : Integrable g₂ P :=
      ((hi u u hu0 hu0).const_mul (b ^ 2)).sub ((hi r s hr hs0).const_mul (2 * a))
    have hg₃ : Integrable g₃ P :=
      ((hi r u hr hu0).const_mul (2 * a * b)).sub ((hi s u hs0 hu0).const_mul (2 * b))
    have hexp : (fun ω ↦ Z ω ^ 2) = fun ω ↦ (g₁ + g₂) ω + g₃ ω := by
      ext ω; simp only [Pi.add_apply, Z, g₁, g₂, g₃]; ring
    rw [hexp, integral_add (hg₁.add hg₂) hg₃,
      show (g₁ + g₂) = fun ω ↦ g₁ ω + g₂ ω from rfl, integral_add hg₁ hg₂]
    dsimp [g₁, g₂, g₃]
    rw [integral_add (hi s s hs0 hs0) ((hi r r hr hr).const_mul (a ^ 2)),
      integral_sub ((hi u u hu0 hu0).const_mul (b ^ 2)) ((hi r s hr hs0).const_mul (2 * a)),
      integral_sub ((hi r u hr hu0).const_mul (2 * a * b)) ((hi s u hs0 hu0).const_mul (2 * b))]
    simp only [integral_const_mul, hQH.2.2.2.1 s s hs0 hs0, hQH.2.2.2.1 r r hr hr,
      hQH.2.2.2.1 u u hu0 hu0, hQH.2.2.2.1 r s hr hs0, hQH.2.2.2.1 s u hs0 hu0,
      hQH.2.2.2.1 r u hr hu0, min_self, min_eq_left hrs.le, min_eq_left hsu.le,
      min_eq_left (hrs.trans hsu).le]
    dsimp [a, b]; field_simp [hur_ne]; ring
  filter_upwards [hvar_Z, hZsq_ce] with ω h1 h2
  rw [h1, h2, hint_Z2]

/-- Joint non-vacuity witness for quadratic-harness conditional-variance classification:
`canonicalBrownianProcess` under `BrownianReal.canonicalLaw` simultaneously satisfies
`[IsProbabilityMeasure P]`, `IsStandardQuadraticHarness`, `AELinearIndep` of
`(1, X_r, X_u, X_r X_u, X_r², X_u²)` for all `0 < r < u`, and the conditional-variance formula
with `(χ, σ, τ, γ, η, θ) = (1, 0, 0, 1, 0, 0)`. -/
theorem canonicalBrownian_satisfies_quadraticHarnessVariance :
    let X := canonicalBrownianProcess
    let P := BrownianReal.canonicalLaw
    IsProbabilityMeasure P ∧
    IsStandardQuadraticHarness X P ∧
    (∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2]) ∧
    (∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom 0 0 1 1 r u) ∧
    ∀ r s u : ℝ, 0 < r → r < s → s < u →
      Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
        ((s - r) * (u - s) / qhDenom 0 0 1 1 r u) *
          qhQuadForm 0 0 0 0 (1 - 1) 1 ((X u ω - X r ω) / (u - r))
            ((u * X r ω - r * X u ω) / (u - r)) := by
  refine ⟨inferInstance, isStandardQuadraticHarness_canonicalBrownian,
    fun _ _ hr hru ↦ aeLinearIndep_six_canonicalBrownian hr hru,
    fun r u _ hru ↦ by rw [qhDenom_def]; linarith, fun r s u hr hrs hsu ↦ ?_⟩
  filter_upwards [condVar_canonicalBrownian_pastFutureSigma hr.le hrs hsu] with ω hω
  rw [hω, qhDenom_def, qhQuadForm_def]; ring

end BrownianWitness

end Papers.arxiv_2007_03082
