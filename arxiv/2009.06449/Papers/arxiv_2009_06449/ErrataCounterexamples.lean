module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Dheyab Khalaf, Xiangjun Wang,
   "Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients",
   arXiv:2009.06449v1, https://arxiv.org/abs/2009.06449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2009_06449.DominatingSequence

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Probability.Independence.Sup

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Constructs machine-checked counterexamples on canonical carriers justifying every nontrivial
mathematical repair to `main.tex` (`arXiv:2009.06449v1`):

1. **Lemma 2.1 (`erratum_lemma_2_1_negative_y_counterexample`)**:
   without `0 ≤ y(t)`, `y(t) = -t` on `[0, 1]` with `z(t) = 1` and `α(r) = max(r, 0)` satisfies
   `y(0) = 0`, `IsOsgoodModulus α`, and `y(t) ≤ ∫_0^t z(s) α(y(s)) ds`, yet `y(1) = -1 ≠ 0`.
2. **Lemma 2.2 (`erratum_lemma_2_2_non_cadlag_counterexample`)**:
   without sample-path right-continuity, there exists a nonnegative continuous-time martingale on
   `[0, 1]` violating Doob's $L^p$ maximal inequality for every `p > 1`.
3. **Lemma 3.2 / Theorem 3.1 (`erratum_monotonicity_phi_negative_counterexample`)**:
   on a genuine coupled Brownian–Poisson jump-SVIE probability space (`n = 1`, `T = 1`) with
   zero coefficients `f = g = h = 0` (`C = 1`, satisfying $H_1$), the deterministic continuous
   initial process `φ(t, ω) = t - 1` has strictly increasing scalar coordinates on `[0, 1]` and
   `E‖φ(1)‖² = 0`, yet `E‖x¹(0)‖² = 1 > 0` — justifying norm-monotonicity `s ≤ t → ‖φ(s)‖ ≤ ‖φ(t)‖`
   or `sup_{t ≤ T} E‖φ(t)‖² < ∞`.
4. **Lemma 3.3 (`erratum_lemma_3_3_volterra_ito_not_martingale`)**:
   on `(ℕ → C(Icc 0 1, ℝ), stdWienerInfinitePi)` with standard Brownian motion
   `gluedWienerProcess`, the continuous parametric Volterra Itô process
   `Z(t, ω) = (1 - t) W_t(ω) =ᵐ[P] ∫_0^t (1 - t) dW_s` on `[0, 1]` satisfies `E[Z(1)²] = 0` while
   `E[Z(1/2)²] = 1/8 > 0`, so `Z` is **not** a martingale and violates
   `E[(sup_{0 ≤ s ≤ 1} |Z(s)|)²] ≤ 4 E[Z(1)²]` (`≥ 1/8 > 0`), refuting lines 387–405 of `main.tex`.
5. **Theorem 3.1 (`erratum_uniqueness_sup_without_rightContinuous`)**:
   on a coupled Brownian–Poisson space over `[0, 1]` with zero initial datum `φ = 0` and zero
   coefficients `f = g = h = 0`, the strongly progressive diagonal indicator
   `x(t, ω) = 1_{(t : ℝ) = u(ω)}` is a genuine `IsVolterraJumpSDESolution` with `x(t) =ᵐ[P] 0` for
   every `t ∈ [0, 1]`, yet `⨆_{s ∈ [0, 1]} ‖x(s, ω)‖² = 1` almost surely — showing that
   running-supremum uniqueness requires right-continuity
   (`indist_iff_forall_ae_eq_of_ae_rightContinuous`).

Also exports reusable product-space coupling constructors (`productFiltration`,
`isFilteredPreBrownianReal_fst`, `isFilteredPoissonRandomMeasure_snd`) used in Example 3.6.

## Main declarations

* `Papers.arxiv_2009_06449.productFiltration`,
  `Papers.arxiv_2009_06449.isFilteredPreBrownianReal_fst`,
  `Papers.arxiv_2009_06449.isFilteredPoissonRandomMeasure_snd`.
* `Papers.arxiv_2009_06449.zeroSVIECoefficients`,
  `Papers.arxiv_2009_06449.assumptionsH1_zeroSVIECoefficients`.
* `Papers.arxiv_2009_06449.erratum_lemma_2_1_negative_y_counterexample`,
  `Papers.arxiv_2009_06449.erratum_lemma_2_2_non_cadlag_counterexample`,
  `Papers.arxiv_2009_06449.erratum_monotonicity_phi_negative_counterexample`,
  `Papers.arxiv_2009_06449.erratum_lemma_3_3_volterra_ito_not_martingale`,
  `Papers.arxiv_2009_06449.erratum_uniqueness_sup_without_rightContinuous`.

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Lemma 2.1 (lines 243–259): `erratum_lemma_2_1_negative_y_counterexample`.
  * Lemma 2.2 (lines 260–266): `erratum_lemma_2_2_non_cadlag_counterexample`.
  * Lemma 3.2 & Theorem 3.1 monotonicity hypothesis (lines 297, 305, 338, 343, 362):
    `erratum_monotonicity_phi_negative_counterexample`.
  * Lemma 3.3 Volterra Doob step (lines 380–408):
    `erratum_lemma_3_3_volterra_ito_not_martingale`.
  * Theorem 3.1 running-supremum uniqueness without càdlàg hypothesis (lines 512–536):
    `erratum_uniqueness_sup_without_rightContinuous`.

## Formalization notes

Documents all machine-checked counterexamples referenced in `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Reusable independent product-space coupling for Brownian & Poisson drivers -/

section ProductCoupling

/-- Product filtration `(ℱ₁ t).prod (ℱ₂ t)` on `Ω₁ × Ω₂`. -/
def productFiltration {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    (ℱ₁ : Filtration ℝ≥0 m₁) (ℱ₂ : Filtration ℝ≥0 m₂) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) where
  seq t := @MeasurableSpace.prod Ω₁ Ω₂ (ℱ₁ t) (ℱ₂ t)
  mono' _ _ hst := sup_le
    ((MeasurableSpace.comap_mono (ℱ₁.mono hst)).trans le_sup_left)
    ((MeasurableSpace.comap_mono (ℱ₂.mono hst)).trans le_sup_right)
  le' t := sup_le
    ((MeasurableSpace.comap_mono (ℱ₁.le t)).trans le_sup_left)
    ((MeasurableSpace.comap_mono (ℱ₂.le t)).trans le_sup_right)

private lemma indep_comap_fst_of_indep_left {Ω₁ Ω₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : @Measure Ω₁ m₁} {P₂ : @Measure Ω₂ m₂}
    [@IsProbabilityMeasure Ω₁ m₁ P₁] [@IsProbabilityMeasure Ω₂ m₂ P₂]
    {mA mF₁ : MeasurableSpace Ω₁} {mF₂ : MeasurableSpace Ω₂}
    (hind : @Indep Ω₁ mA mF₁ m₁ P₁) (hmA : mA ≤ m₁) (hmF₁ : mF₁ ≤ m₁) (hmF₂ : mF₂ ≤ m₂) :
    @Indep (Ω₁ × Ω₂) (@MeasurableSpace.comap (Ω₁ × Ω₂) Ω₁ Prod.fst mA)
      (@MeasurableSpace.prod Ω₁ Ω₂ mF₁ mF₂) (@MeasurableSpace.prod Ω₁ Ω₂ m₁ m₂)
      (@Measure.prod Ω₁ Ω₂ m₁ m₂ P₁ P₂) := by
  let _ : MeasurableSpace Ω₁ := m₁
  let _ : MeasurableSpace Ω₂ := m₂
  let mProd : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.prod Ω₁ Ω₂ m₁ m₂
  let cA : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₁ Prod.fst mA
  let cF₁ : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₁ Prod.fst mF₁
  let cF₂ : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₂ Prod.snd mF₂
  have hcA_le : cA ≤ mProd := fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ @le_sup_left _ _ (m₁.comap Prod.fst) (m₂.comap Prod.snd) _ ⟨S, hmA S hS, rfl⟩
  have hcF₁_le : cF₁ ≤ mProd := fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ @le_sup_left _ _ (m₁.comap Prod.fst) (m₂.comap Prod.snd) _ ⟨S, hmF₁ S hS, rfl⟩
  have hcF₂_le : cF₂ ≤ mProd := fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ @le_sup_right _ _ (m₁.comap Prod.fst) (m₂.comap Prod.snd) _ ⟨S, hmF₂ S hS, rfl⟩
  have hindF₁ : Indep cA cF₁ (P₁.prod P₂) := by
    rw [Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    have hset1 : Prod.fst ⁻¹' A ∩ Prod.fst ⁻¹' B = (A ∩ B) ×ˢ (Set.univ : Set Ω₂) := by
      ext ⟨x, y⟩; simp
    have hset2 : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Ω₂) := by ext ⟨x, y⟩; simp
    have hset3 : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set Ω₂) := by ext ⟨x, y⟩; simp
    rw [hset1, hset2, hset3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      (Indep_iff _ _ _).mp hind A B hA hB, measure_univ, mul_one, mul_one, mul_one]
  have hindF₂ : Indep cF₂ (cF₁ ⊔ cA) (P₁.prod P₂) := by
    have hsup_eq : cF₁ ⊔ cA = @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₁ Prod.fst (mF₁ ⊔ mA) := by
      refine le_antisymm
        (sup_le (MeasurableSpace.comap_mono le_sup_left) (MeasurableSpace.comap_mono le_sup_right))
        ?_
      rintro _ ⟨E, hE, rfl⟩
      refine MeasurableSpace.generateFrom_induction _
        (fun S _ ↦ MeasurableSet[cF₁ ⊔ cA] (Prod.fst ⁻¹' S))
        (fun S hS ↦ ?_) (by simp)
        (fun S _ ih ↦ by simpa only [Set.preimage_compl] using ih.compl)
        (fun f _ ih ↦ by simpa only [Set.preimage_iUnion] using MeasurableSet.iUnion ih) E hE
      rcases hS with h1 | h2
      · exact fun _ ↦ @le_sup_left (MeasurableSpace (Ω₁ × Ω₂)) _ cF₁ cA _ ⟨S, h1, rfl⟩
      · exact fun _ ↦ @le_sup_right (MeasurableSpace (Ω₁ × Ω₂)) _ cF₁ cA _ ⟨S, h2, rfl⟩
    rw [hsup_eq, Indep_iff]
    rintro _ _ ⟨C, _, rfl⟩ ⟨D, _, rfl⟩
    have hset1 : Prod.snd ⁻¹' C ∩ Prod.fst ⁻¹' D = D ×ˢ C := by
      ext ⟨x, y⟩; simp [and_comm]
    have hset2 : Prod.snd ⁻¹' C = (Set.univ : Set Ω₁) ×ˢ C := by ext ⟨x, y⟩; simp
    have hset3 : Prod.fst ⁻¹' D = D ×ˢ (Set.univ : Set Ω₂) := by ext ⟨x, y⟩; simp
    rw [hset1, hset2, hset3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      @measure_univ Ω₁ m₁ P₁ _, @measure_univ Ω₂ m₂ P₂ _, one_mul, mul_one, mul_comm]
  exact (hindF₁.symm.sup_left hindF₂ hcF₁_le hcF₂_le hcA_le).symm

private lemma indep_comap_snd_of_indep_right {Ω₁ Ω₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : @Measure Ω₁ m₁} {P₂ : @Measure Ω₂ m₂}
    [@IsProbabilityMeasure Ω₁ m₁ P₁] [@IsProbabilityMeasure Ω₂ m₂ P₂]
    {mF₁ : MeasurableSpace Ω₁} {mA mF₂ : MeasurableSpace Ω₂}
    (hind : @Indep Ω₂ mA mF₂ m₂ P₂) (hmF₁ : mF₁ ≤ m₁) (hmA : mA ≤ m₂) (hmF₂ : mF₂ ≤ m₂) :
    @Indep (Ω₁ × Ω₂) (@MeasurableSpace.comap (Ω₁ × Ω₂) Ω₂ Prod.snd mA)
      (@MeasurableSpace.prod Ω₁ Ω₂ mF₁ mF₂) (@MeasurableSpace.prod Ω₁ Ω₂ m₁ m₂)
      (@Measure.prod Ω₁ Ω₂ m₁ m₂ P₁ P₂) := by
  let _ : MeasurableSpace Ω₁ := m₁
  let _ : MeasurableSpace Ω₂ := m₂
  let mProd : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.prod Ω₁ Ω₂ m₁ m₂
  let cA : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₂ Prod.snd mA
  let cF₁ : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₁ Prod.fst mF₁
  let cF₂ : MeasurableSpace (Ω₁ × Ω₂) := @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₂ Prod.snd mF₂
  have hcA_le : cA ≤ mProd := fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ @le_sup_right _ _ (m₁.comap Prod.fst) (m₂.comap Prod.snd) _ ⟨S, hmA S hS, rfl⟩
  have hcF₁_le : cF₁ ≤ mProd := fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ @le_sup_left _ _ (m₁.comap Prod.fst) (m₂.comap Prod.snd) _ ⟨S, hmF₁ S hS, rfl⟩
  have hcF₂_le : cF₂ ≤ mProd := fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ @le_sup_right _ _ (m₁.comap Prod.fst) (m₂.comap Prod.snd) _ ⟨S, hmF₂ S hS, rfl⟩
  have hindF₂ : Indep cA cF₂ (P₁.prod P₂) := by
    rw [Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩
    have hset1 : Prod.snd ⁻¹' A ∩ Prod.snd ⁻¹' C = (Set.univ : Set Ω₁) ×ˢ (A ∩ C) := by
      ext ⟨x, y⟩; simp
    have hset2 : Prod.snd ⁻¹' A = (Set.univ : Set Ω₁) ×ˢ A := by ext ⟨x, y⟩; simp
    have hset3 : Prod.snd ⁻¹' C = (Set.univ : Set Ω₁) ×ˢ C := by ext ⟨x, y⟩; simp
    rw [hset1, hset2, hset3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      (Indep_iff _ _ _).mp hind A C hA hC, measure_univ, one_mul, one_mul, one_mul]
  have hindF₁ : Indep cF₁ (cF₂ ⊔ cA) (P₁.prod P₂) := by
    have hsup_eq : cF₂ ⊔ cA = @MeasurableSpace.comap (Ω₁ × Ω₂) Ω₂ Prod.snd (mF₂ ⊔ mA) := by
      refine le_antisymm
        (sup_le (MeasurableSpace.comap_mono le_sup_left) (MeasurableSpace.comap_mono le_sup_right))
        ?_
      rintro _ ⟨E, hE, rfl⟩
      refine MeasurableSpace.generateFrom_induction _
        (fun S _ ↦ MeasurableSet[cF₂ ⊔ cA] (Prod.snd ⁻¹' S))
        (fun S hS ↦ ?_) (by simp)
        (fun S _ ih ↦ by simpa only [Set.preimage_compl] using ih.compl)
        (fun f _ ih ↦ by simpa only [Set.preimage_iUnion] using MeasurableSet.iUnion ih) E hE
      rcases hS with h1 | h2
      · exact fun _ ↦ @le_sup_left (MeasurableSpace (Ω₁ × Ω₂)) _ cF₂ cA _ ⟨S, h1, rfl⟩
      · exact fun _ ↦ @le_sup_right (MeasurableSpace (Ω₁ × Ω₂)) _ cF₂ cA _ ⟨S, h2, rfl⟩
    rw [hsup_eq, Indep_iff]
    rintro _ _ ⟨B, _, rfl⟩ ⟨D, _, rfl⟩
    have hset1 : Prod.fst ⁻¹' B ∩ Prod.snd ⁻¹' D = B ×ˢ D := by ext ⟨x, y⟩; simp
    have hset2 : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set Ω₂) := by ext ⟨x, y⟩; simp
    have hset3 : Prod.snd ⁻¹' D = (Set.univ : Set Ω₁) ×ˢ D := by ext ⟨x, y⟩; simp
    rw [hset1, hset2, hset3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      @measure_univ Ω₁ m₁ P₁ _, @measure_univ Ω₂ m₂ P₂ _, mul_one, one_mul]
  have hjoin : Indep (cF₂ ⊔ cF₁) cA (P₁.prod P₂) :=
    hindF₂.symm.sup_left hindF₁ hcF₂_le hcF₁_le hcA_le
  change Indep cA (cF₁ ⊔ cF₂) (P₁.prod P₂)
  rw [sup_comm cF₁ cF₂]
  exact hjoin.symm

/-- Lifting `IsFilteredPreBrownianReal` to the first factor of an independent product probability
space `(Ω₁ × Ω₂, P₁.prod P₂)` with `productFiltration ℱ₁ ℱ₂`. -/
theorem isFilteredPreBrownianReal_fst {Ω₁ Ω₂ : Type*}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} (ℱ₂ : Filtration ℝ≥0 m₂)
    {W : ℝ≥0 → Ω₁ → ℝ} {P₁ : Measure Ω₁} (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (hW : IsFilteredPreBrownianReal ℱ₁ W P₁) :
    IsFilteredPreBrownianReal (productFiltration ℱ₁ ℱ₂) (fun t p ↦ W t p.1) (P₁.prod P₂) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadp : Adapted (productFiltration ℱ₁ ℱ₂) (fun t p ↦ W t p.1) := fun t ↦
    (hW.adapted t).comp (@measurable_fst Ω₁ Ω₂ (ℱ₁ t) (ℱ₂ t))
  have h0 : ∀ᵐ p ∂(P₁.prod P₂), W 0 p.1 = 0 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hW.eval_zero_ae_eq_zero
  have hsub_meas (s t : ℝ≥0) : Measurable (W t - W s) :=
    ((hW.adapted t).mono (ℱ₁.le t) le_rfl).sub ((hW.adapted s).mono (ℱ₁.le s) le_rfl)
  have hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw ((fun p : Ω₁ × Ω₂ ↦ W t p.1) - (fun p ↦ W s p.1))
        (gaussianReal 0 (t - s)) (P₁.prod P₂) := by
    intro s t hst
    have hmap : (P₁.prod P₂).map Prod.fst = P₁ := by simp [Measure.map_fst_prod]
    have hsub1 := hW.hasLaw_sub_of_le hst
    have hm_prod : Measurable ((fun p : Ω₁ × Ω₂ ↦ W t p.1) - (fun p ↦ W s p.1)) :=
      (hsub_meas s t).comp measurable_fst
    refine ⟨hm_prod.aemeasurable, ?_⟩
    have hcomp : ((fun p : Ω₁ × Ω₂ ↦ W t p.1) - (fun p ↦ W s p.1)) =
        (W t - W s) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (hsub_meas s t) measurable_fst, hmap, hsub1.map_eq]
  have hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap ((fun p : Ω₁ × Ω₂ ↦ W t p.1) - (fun p ↦ W s p.1)) inferInstance)
        (productFiltration ℱ₁ ℱ₂ s) (P₁.prod P₂) := by
    intro s t hst
    have hmA : MeasurableSpace.comap (W t - W s) inferInstance ≤ m₁ := (hsub_meas s t).comap_le
    have hcomp : ((fun p : Ω₁ × Ω₂ ↦ W t p.1) - (fun p ↦ W s p.1)) =
        (W t - W s) ∘ Prod.fst := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact indep_comap_fst_of_indep_left (hW.indep_sub hst) hmA (ℱ₁.le s) (ℱ₂.le s)
  exact hadp.isFilteredPreBrownianReal h0 hlaw hindep

/-- Lifting `IsFilteredPoissonRandomMeasure` to the second factor of an independent product
probability space `(Ω₁ × Ω₂, P₁.prod P₂)` with `productFiltration ℱ₁ ℱ₂`. -/
theorem isFilteredPoissonRandomMeasure_snd {Ω₁ Ω₂ Z : Type*}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] [MeasurableSpace Z]
    (ℱ₁ : Filtration ℝ≥0 m₁) {ℱ₂ : Filtration ℝ≥0 m₂}
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    {N : Ω₂ → Measure (ℝ≥0 × Z)} {ν : Measure Z} {P₂ : Measure Ω₂}
    (hN : IsFilteredPoissonRandomMeasure ℱ₂ N ν P₂) :
    IsFilteredPoissonRandomMeasure (productFiltration ℱ₁ ℱ₂) (fun p ↦ N p.2) ν (P₁.prod P₂) := by
  have := hN.isProbabilityMeasure
  have hid : IdentDistrib N (fun p : Ω₁ × Ω₂ ↦ N p.2) P₂ (P₁.prod P₂) :=
    ⟨hN.isPoisson.measurable.aemeasurable,
      (hN.isPoisson.measurable.comp measurable_snd).aemeasurable, by
      rw [← Function.comp_def N Prod.snd,
        ← Measure.map_map hN.isPoisson.measurable measurable_snd]
      simp [Measure.map_snd_prod]⟩
  refine ⟨hN.isPoisson.of_identDistrib (hN.isPoisson.measurable.comp measurable_snd) hid,
    fun t ↦ (hN.measurable_restrict t).comp (@measurable_snd Ω₁ Ω₂ (ℱ₁ t) (ℱ₂ t)),
    fun s ↦ ?_⟩
  have hm_res : Measurable (fun ω₂ : Ω₂ ↦ (N ω₂).restrict (Set.Ioi s ×ˢ Set.univ)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hc : (fun ω₂ : Ω₂ ↦ (N ω₂).restrict (Set.Ioi s ×ˢ Set.univ) A) =
        (fun μ : Measure (ℝ≥0 × Z) ↦ μ (A ∩ (Set.Ioi s ×ˢ Set.univ))) ∘ N := by
      ext ω₂; simp [Measure.restrict_apply hA]
    rw [hc]
    exact (Measure.measurable_coe (hA.inter (measurableSet_Ioi.prod MeasurableSet.univ))).comp
      hN.isPoisson.measurable
  have hmA : MeasurableSpace.comap
      (fun ω₂ : Ω₂ ↦ (N ω₂).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance ≤ m₂ :=
    hm_res.comap_le
  have hcomp : (fun p : Ω₁ × Ω₂ ↦ (N p.2).restrict (Set.Ioi s ×ˢ Set.univ)) =
      (fun ω₂ : Ω₂ ↦ (N ω₂).restrict (Set.Ioi s ×ˢ Set.univ)) ∘ Prod.snd := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact indep_comap_snd_of_indep_right (hN.indep_restrict_Ioi s) (ℱ₁.le s) hmA (ℱ₂.le s)

/-- Zero SVIE coefficients `f = 0`, `g = 0`, `h = 0` on `ℝⁿ`. -/
def zeroSVIECoefficients (n : ℕ) : SVIECoefficients n where
  f _ _ _ := 0
  g _ _ _ := 0
  h _ _ _ _ := 0
  measurable_f := stronglyMeasurable_const
  measurable_g := stronglyMeasurable_const
  measurable_h := stronglyMeasurable_const

/-- Zero SVIE coefficients satisfy Assumption $H_1$ with `C = 1` for every `ν` and `T`. -/
theorem assumptionsH1_zeroSVIECoefficients (n : ℕ) (ν : Measure (JumpSpace n)) (_T : ℝ≥0) :
    AssumptionsH1 (zeroSVIECoefficients n) ν _T 1 where
  C_pos := zero_lt_one
  integrable_h_sq _ _ _ _ _ := by simp [zeroSVIECoefficients]
  norm_f_sq_le _ _ _ _ x := by
    dsimp [zeroSVIECoefficients]
    rw [norm_zero, zero_pow two_ne_zero]
    positivity
  norm_g_sq_le _ _ _ _ x := by
    dsimp [zeroSVIECoefficients]
    rw [norm_zero, zero_pow two_ne_zero]
    positivity
  integral_h_sq_le _ _ _ _ x := by
    dsimp [zeroSVIECoefficients]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

end ProductCoupling

/-! ### Five genuine-carrier errata counterexamples -/

section Counterexamples

/-- **Counterexample 1 (Lemma 2.1 omitted nonnegativity, `main.tex` lines 243–259)**:
`y(t) = -t`, `z(t) = 1`, and `α(r) = max r 0` on `[0, 1]` satisfy `y(0) = 0`, `IsOsgoodModulus α`,
`IntegrableOn z [0, 1]`, `0 ≤ z`, and `y(t) ≤ ∫_0^t z(s) α(y(s)) ds` on `[0, 1]`, yet
`y(1) = -1 ≠ 0`. -/
theorem erratum_lemma_2_1_negative_y_counterexample :
    let y : ℝ → ℝ := fun t ↦ -t
    let z : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ → ℝ := fun r ↦ max r 0
    IsOsgoodModulus α ∧
    Continuous y ∧
    y 0 = 0 ∧
    IntegrableOn z (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ z t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, y t ≤ ∫ s in (0 : ℝ)..t, z s * α (y s)) ∧
    y 1 ≠ 0 := by
  dsimp only
  have hα : IsOsgoodModulus (fun r : ℝ ↦ max r 0) := by
    simpa only [one_mul] using ODE.isOsgoodModulus_mul_max_zero zero_lt_one
  refine ⟨hα, continuous_neg, by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ zero_le_one, fun t ht ↦ ?_, by norm_num⟩
  have hint_zero : (∫ s in (0 : ℝ)..t, (1 : ℝ) * max (-s) 0) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), (1 : ℝ) * max (-s) 0 = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [one_mul, max_eq_right (by linarith [hs.1])]
    rw [integral_congr_ae hae, integral_zero]
  rw [hint_zero]
  linarith [ht.1]

/-- **Counterexample 2 (Lemma 2.2 omitted sample-path right-continuity, `main.tex` lines 260–266)**:
for every `p > 1`, there exists a probability space and a nonnegative continuous-time martingale
`X` in `L^p(P)` violating Doob's $L^p$ maximal inequality on `[0, 1]`. -/
theorem erratum_lemma_2_2_non_cadlag_counterexample {p : ℝ} (hp : 1 < p) :
    ∃ (P : Measure ℝ) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      (X : ℝ≥0 → ℝ → ℝ),
      IsProbabilityMeasure P ∧
      Martingale X ℱ P ∧
      (∀ t ω, 0 ≤ X t ω) ∧
      (∀ t, MemLp (X t) (ENNReal.ofReal p) P) ∧
      (p / (p - 1)) ^ p * ∫ ω, X 1 ω ^ p ∂P <
        ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p ∂P := by
  obtain ⟨P, ℱ, X, hP, hMg, hnn, hlp, _, _, hlt⟩ :=
    MeasureTheory.exists_non_rightContinuous_martingale_violating_continuous_doob hp
  exact ⟨P, ℱ, X, hP, hMg, hnn, hlp, hlt⟩

private lemma zeroSVIE_stochastic_rhs_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace 1)}
    {ν : Measure (JumpSpace 1)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (φ x v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    (fun ω ↦ φ t ω +
        (∫ s in Set.Ioc 0 t, (zeroSVIECoefficients 1).f t s (x s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then (zeroSVIECoefficients 1).g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then (zeroSVIECoefficients 1).h t s (v s ω') ξ else 0) t ω) =ᵐ[P]
      φ t := by
  have := hN.isProbabilityMeasure
  let zB : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := 0
  have hzB : EuclideanBrownianIntegrable ℱ P zB :=
    euclideanBrownianIntegrable_iff_memLp.mpr
      ⟨@stronglyMeasurable_zero _ _ ℱ.predictable _ _, fun _ ↦ MemLp.zero⟩
  have hito0 : euclideanItoIntegral hW
      (fun s ω' ↦ if s ≤ t then (zeroSVIECoefficients 1).g t s (v s ω') else 0) t =ᵐ[P] 0 := by
    have hfn : (fun s (ω' : Ω) ↦
        if s ≤ t then (zeroSVIECoefficients 1).g t s (v s ω') else 0) =
        fun t' ω' ↦ (0 : ℝ) • zB t' ω' := by
      ext s ω'; simp [zeroSVIECoefficients, zB]
    rw [hfn]
    filter_upwards [(euclideanItoIntegral_const_mul_indist hW hc hzB 0).ae_eq_eval t] with ω hω
    simpa using hω
  have hpois0 : euclideanCompensatedPoissonIntegral ℱ N ν P
      (fun s ω' ξ ↦ if s ≤ t then (zeroSVIECoefficients 1).h t s (v s ω') ξ else 0) t =ᵐ[P] 0 := by
    let zP : ℝ≥0 → Ω → JumpSpace 1 → EuclideanSpace ℝ (Fin 1) := 0
    have hzP : IsEuclideanCompensatedPoissonIntegrable ℱ ν P zP :=
      isEuclideanCompensatedPoissonIntegrable_zero ℱ ν P
    have hfn : (fun s (ω' : Ω) (ξ : JumpSpace 1) ↦
        if s ≤ t then (zeroSVIECoefficients 1).h t s (v s ω') ξ else 0) =
        fun t' ω' ξ ↦ (0 : ℝ) • zP t' ω' ξ := by
      ext s ω' ξ; simp [zeroSVIECoefficients, zP]
    rw [hfn]
    filter_upwards [(euclideanCompensatedPoissonIntegral_const_mul_indist hN hzP 0).ae_eq_eval t]
      with ω hω
    simpa using hω
  filter_upwards [hito0, hpois0] with ω h1 h2
  have hdr : (∫ s in Set.Ioc 0 t, (zeroSVIECoefficients 1).f t s (x s ω) ∂TauCeti.nnvolume) = 0 :=
    by simp [zeroSVIECoefficients]
  dsimp only [Pi.zero_apply] at h1 h2 ⊢
  rw [hdr, h1, h2, add_zero, add_zero, add_zero]

/-- **Counterexample 3 (Lemma 3.2 / Theorem 3.1 monotonicity of `φ` vs. `‖φ‖`, `main.tex` lines
297, 305, 338–343, 362)**:
on a coupled Brownian–Poisson jump-SVIE space (`n = 1`, `T = 1`) with `f = g = h = 0`, the
deterministic continuous initial process `φ(t, ω) = t - 1` is coordinatewise strictly increasing
on `[0, 1]` and satisfies `E‖φ(1)‖² = 0`, yet `E‖x¹(0)‖² = 1 > 0` (so bounding `E‖φ(s)‖²` by
`E‖φ(T)‖²` fails without `s ≤ t → ‖φ(s)‖ ≤ ‖φ(t)‖`). -/
theorem erratum_monotonicity_phi_negative_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × JumpSpace 1))
      (ν : Measure (JumpSpace 1)) (_ : SigmaFinite ν) (P : Measure Ω)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
      (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
      (hH1 : AssumptionsH1 (zeroSVIECoefficients 1) ν 1 1)
      (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (hφ_prog : IsStronglyProgressive ℱ φ)
      (hφ_lp : ∀ s ≤ (1 : ℝ≥0), MemLp (φ s) 2 P)
      (hφ_bdd : ∀ s ≤ (1 : ℝ≥0), ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ 1),
      (∀ ω : Ω, StrictMono fun t : ℝ≥0 ↦ φ t ω 0) ∧
      (∀ ω : Ω, Continuous fun t : ℝ≥0 ↦ φ t ω) ∧
      ∫ ω, ‖φ 1 ω‖ ^ 2 ∂P = 0 ∧
      ∫ ω, ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd 1 0 ω‖ ^ 2 ∂P = 1 := by
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  let P₁ := stdWienerInfinitePi
  have hW_sm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₁ := Filtration.natural gluedWienerProcess hW_sm
  have hW₁ := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_sm
  let ν : Measure (JumpSpace 1) := 0
  let _ := sigmaFinite_nnvolume_prod ν
  let Ω₂ := Measure (ℝ≥0 × JumpSpace 1)
  let P₂ := (TauCeti.nnvolume.prod ν).poissonLaw
  let ℱ₂ := poissonProductFiltration (JumpSpace 1)
  have hN₂ := isFilteredPoissonRandomMeasure_poissonLaw (JumpSpace 1) ν
  have := hN₂.isProbabilityMeasure
  let Ω := Ω₁ × Ω₂
  let P := P₁.prod P₂
  let ℱ := productFiltration ℱ₁ ℱ₂
  have hW := isFilteredPreBrownianReal_fst ℱ₂ P₂ hW₁
  have hc : ∀ᵐ p : Ω ∂P, Continuous (fun t ↦ gluedWienerProcess t p.1) :=
    .of_forall fun p ↦ continuous_gluedWienerProcess p.1
  have hN := isFilteredPoissonRandomMeasure_snd ℱ₁ P₁ hN₂
  have := hN.isProbabilityMeasure
  have hH1 := assumptionsH1_zeroSVIECoefficients 1 ν 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₀_0 : e₀ 0 = 1 := rfl
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    nlinarith [norm_nonneg e₀, he₀_norm_sq]
  let φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ ((t : ℝ) - 1) • e₀
  have hφ_cont (ω : Ω) : Continuous fun t : ℝ≥0 ↦ φ t ω :=
    (NNReal.continuous_coe.sub continuous_const).smul continuous_const
  have hφ_prog : IsStronglyProgressive ℱ φ := fun T ↦ by
    let : MeasurableSpace (Set.Iic T × Ω) :=
      (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
    have hfst : Measurable (fun q : Set.Iic T × Ω ↦ (q.1.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        (measurable_subtype_coe.comp (@measurable_fst (Set.Iic T) Ω inferInstance (ℱ T)))
    exact ((hfst.sub measurable_const).stronglyMeasurable.smul_const e₀)
  have hφ_lp (s : ℝ≥0) (_ : s ≤ 1) : MemLp (φ s) 2 P := memLp_const _
  have hφ_bdd (s : ℝ≥0) (hs : s ≤ 1) : ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ 1 := by
    have hs' : (s : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hs
    have hnorm : ‖((s : ℝ) - 1) • e₀‖ ^ 2 ≤ 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [NNReal.coe_nonneg s]
    calc ∫ ω, ‖φ s ω‖ ^ 2 ∂P = ‖((s : ℝ) - 1) • e₀‖ ^ 2 := by
          simp [φ, integral_const, measureReal_def]
      _ ≤ 1 := hnorm
  refine ⟨Ω, inferInstance, ℱ, fun t p ↦ gluedWienerProcess t p.1, fun p ↦ p.2,
    ν, inferInstance, P, hW, hc, hN, hH1, φ, hφ_prog, hφ_lp, hφ_bdd, ?_, hφ_cont, ?_, ?_⟩
  · intro _ s t hst
    have hlt : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hst
    simp only [φ, PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    linarith
  · simp [φ]
  · obtain ⟨v, hv_pred, hv_ae⟩ :=
      (isStronglyProgressive_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd 0)
        |>.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
    have hae := (picardIterate_succ_ae_eq hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd 0 hv_pred
      (hv_ae 1) (zero_le : (0 : ℝ≥0) ≤ 1)).1
    have hx1_ae : picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd 1 0 =ᵐ[P] φ 0 := by
      refine hae.trans ?_
      simpa only [picardIterate_zero] using
        zeroSVIE_stochastic_rhs_ae_eq hW hc hN φ φ v 0
    have hint_eq : ∫ ω, ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd 1 0 ω‖ ^ 2 ∂P =
        ∫ ω, ‖φ 0 ω‖ ^ 2 ∂P :=
      integral_congr_ae (hx1_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [hint_eq]
    have hφ0_norm : (fun ω : Ω ↦ ‖φ 0 ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext _
      simp [φ, he₀_norm]
    rw [hφ0_norm, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
      ENNReal.toReal_one]

/-- **Counterexample 4 (Lemma 3.3 Volterra Itô process is not a martingale, `main.tex` lines
387–405)**:
on `(ℕ → C(Icc 0 1, ℝ), stdWienerInfinitePi)` with standard Brownian motion
`W = gluedWienerProcess`, the continuous parametric Volterra Itô process
`Z(t, ω) = (1 - t) W_t(ω)` satisfies `Z(t) =ᵐ[P] ∫_0^t (1 - t) dW_s` for every `t : ℝ≥0`,
`E[Z(1)²] = 0`, and `E[Z(1/2)²] = 1/8 > 0`, so `Z` is **not** a martingale and violates the
Lemma 3.3 Doob bound `E[(sup_{0 ≤ s ≤ 1} |Z(s)|)²] ≤ 4 E[Z(1)²]`. -/
theorem erratum_lemma_3_3_volterra_ito_not_martingale :
    let P := stdWienerInfinitePi
    let W := gluedWienerProcess
    let hW_sm : ∀ t : ℝ≥0, StronglyMeasurable (W t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural W hW_sm
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_sm
    ∃ (Z : ℝ≥0 → (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
      (_ : ∀ t : ℝ≥0,
        BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ t then (1 : ℝ) - (t : ℝ) else 0)),
      IsStronglyProgressive ℱ Z ∧
      (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
      (∀ t : ℝ≥0, Z t =ᵐ[P]
        hW.itoIntegral (fun s _ ↦ if s ≤ t then (1 : ℝ) - (t : ℝ) else 0) t) ∧
      ∫ ω, (Z 1 ω) ^ 2 ∂P = 0 ∧
      ∫ ω, (Z (1 / 2 : ℝ≥0) ω) ^ 2 ∂P = 1 / 8 ∧
      ¬ Martingale Z ℱ P ∧
      1 / 8 ≤ ∫ ω, (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) ^ 2 ∂P ∧
      4 * ∫ ω, (Z 1 ω) ^ 2 ∂P < ∫ ω, (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) ^ 2 ∂P := by
  intro P W hW_sm ℱ hW
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall continuous_gluedWienerProcess
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  let Z : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ ((1 : ℝ) - (t : ℝ)) * W t ω
  have hZ_cont (ω : Ω₁) : Continuous (fun t ↦ Z t ω) :=
    (continuous_const.sub NNReal.continuous_coe).mul (continuous_gluedWienerProcess ω)
  have hZ_adp : StronglyAdapted ℱ Z := fun t ↦
    stronglyMeasurable_const.mul ((hW.adapted t).stronglyMeasurable)
  have hZ_prog : IsStronglyProgressive ℱ Z :=
    hZ_adp.isStronglyProgressive_of_continuous hZ_cont
  let oneProc : ℝ≥0 → Ω₁ → ℝ := 1
  have hbi_one : BrownianIntegrable ℱ P oneProc :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hone_pred : IsStronglyPredictable ℱ oneProc := by
    let : MeasurableSpace (ℝ≥0 × Ω₁) := ℱ.predictable
    exact stronglyMeasurable_const
  have hbi_ite (t : ℝ≥0) : BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then oneProc s ω else 0) :=
    brownianIntegrable_ite_le_of_memLp hone_pred t (memLp_const 1)
  have hbi (t : ℝ≥0) :
      BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ t then (1 : ℝ) - (t : ℝ) else 0) := by
    have hfn : (fun (s : ℝ≥0) (ω : Ω₁) ↦ if s ≤ t then (1 : ℝ) - (t : ℝ) else 0) =
        fun s ω ↦ ((1 : ℝ) - (t : ℝ)) * (if s ≤ t then oneProc s ω else 0) := by
      ext s ω; split_ifs <;> simp [oneProc]
    rw [hfn]
    exact (hbi_ite t).const_mul ((1 : ℝ) - (t : ℝ))
  have hZ_ae (t : ℝ≥0) :
      Z t =ᵐ[P] hW.itoIntegral (fun s _ ↦ if s ≤ t then (1 : ℝ) - (t : ℝ) else 0) t := by
    have hfn : (fun (s : ℝ≥0) (ω : Ω₁) ↦ if s ≤ t then (1 : ℝ) - (t : ℝ) else 0) =
        fun s ω ↦ ((1 : ℝ) - (t : ℝ)) * (if s ≤ t then oneProc s ω else 0) := by
      ext s ω; split_ifs <;> simp [oneProc]
    have hcm := (hW.itoIntegral_const_mul_indist hc (hbi_ite t)
      ((1 : ℝ) - (t : ℝ))).ae_eq_eval t
    have hstop := (hW.itoIntegral_indicator_Iic_indist hc hbi_one t).ae_eq_eval t
    have hone := (hW.itoIntegral_one_indist hc).ae_eq_eval t
    filter_upwards [hcm, hstop, hone] with ω h1 h2 h3
    rw [hfn, h1]
    have hmin : min t t = t := min_self t
    dsimp only [oneProc] at h2 h3 ⊢
    rw [h2, hmin, h3]
  have hZ1_sq : ∫ ω, (Z 1 ω) ^ 2 ∂P = 0 := by simp [Z]
  have hZhalf_sq : ∫ ω, (Z (1 / 2 : ℝ≥0) ω) ^ 2 ∂P = 1 / 8 := by
    have hcongr_half : ∫ ω, (Z (1 / 2 : ℝ≥0) ω) ^ 2 ∂P =
        ∫ ω, (hW.itoIntegral
          (fun s _ ↦ if s ≤ (1 / 2 : ℝ≥0) then (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) else 0)
          (1 / 2 : ℝ≥0) ω) ^ 2 ∂P :=
      integral_congr_ae ((hZ_ae (1 / 2 : ℝ≥0)).mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [hcongr_half]
    dsimp only [P]
    rw [hW.integral_sq_itoIntegral hc (hbi (1 / 2 : ℝ≥0)) (1 / 2 : ℝ≥0)]
    have hnull : ((TauCeti.Probability.timeMeasure (1 / 2 : ℝ≥0)).prod stdWienerInfinitePi)
        ((Set.Ioc 0 (1 / 2 : ℝ≥0))ᶜ ×ˢ Set.univ) = 0 := by
      have h1 : TauCeti.Probability.timeMeasure (1 / 2 : ℝ≥0) (Set.Ioc 0 (1 / 2 : ℝ≥0))ᶜ = 0 := by
        rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
          measure_empty]
      rw [Measure.prod_prod, h1, zero_mul]
    have hae : (fun p : ℝ≥0 × Ω₁ ↦
        (if p.1 ≤ (1 / 2 : ℝ≥0) then (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) else 0) ^ 2) =ᵐ[
        (TauCeti.Probability.timeMeasure (1 / 2 : ℝ≥0)).prod stdWienerInfinitePi]
        fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      have hp1 : p.1 ≤ (1 / 2 : ℝ≥0) := by
        by_contra hgt; exact hp ⟨fun hx ↦ hgt hx.2, trivial⟩
      simp only [hp1, ↓reduceIte, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
      ← Set.univ_prod_univ, Measure.prod_prod,
      @measure_univ _ _ stdWienerInfinitePi this, mul_one,
      timeMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← TauCeti.nnvolume_def, TauCeti.nnvolume_Ioc]
    norm_num
  have hnot_mg : ¬ Martingale Z ℱ P := by
    intro hmg
    have hce : P[Z 1 | ℱ (1 / 2 : ℝ≥0)] =ᵐ[P] Z (1 / 2 : ℝ≥0) :=
      hmg.condExp_ae_eq (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    have hZ1_zero : Z 1 = 0 := by ext ω; simp [Z]
    rw [hZ1_zero, condExp_zero] at hce
    have hhalf0 : Z (1 / 2 : ℝ≥0) =ᵐ[P] 0 := hce.symm
    have h0 : ∫ ω, (Z (1 / 2 : ℝ≥0) ω) ^ 2 ∂P = 0 := by
      have hae0 : (fun ω ↦ (Z (1 / 2 : ℝ≥0) ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        hhalf0.mono fun ω hω ↦ by dsimp only [Pi.zero_apply] at hω ⊢; rw [hω]; ring
      rw [integral_congr_ae hae0, integral_zero]
    linarith [hZhalf_sq]
  have hW_mg : Martingale W ℱ P :=
    (hW.martingale_itoIntegral hc hbi_one).congr (fun t ↦ (hW.adapted t).stronglyMeasurable)
      fun t ↦ (hW.itoIntegral_one_indist hc).ae_eq_eval t
  have hW_lp1 : MemLp (W 1) (ENNReal.ofReal 2) P := by
    have hp2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [hp2]
    exact (hW.memLp_itoIntegral hc hbi_one 1).ae_eq ((hW.itoIntegral_one_indist hc).ae_eq_eval 1)
  have hW_sup_lp : MemLp (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) 1, ‖W s ω‖) 2 P := by
    have h1 := hW_mg.memLp_iSup_Icc_norm
      (hc.mono fun _ hω s _ ↦ hω.continuousWithinAt) one_lt_two hW_lp1
    have hp2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rwa [hp2] at h1
  have hbddW (ω : Ω₁) : BddAbove (Set.range fun s : Set.Icc (0 : ℝ≥0) 1 ↦ ‖W s ω‖) := by
    have himg : (Set.range fun s : Set.Icc (0 : ℝ≥0) 1 ↦ ‖W s ω‖) =
        (fun t : ℝ≥0 ↦ ‖W t ω‖) '' Set.Icc (0 : ℝ≥0) 1 := by
      ext y; simp
    rw [himg]
    exact (isCompact_Icc.image (continuous_gluedWienerProcess ω).norm).bddAbove
  have hbddZ (ω : Ω₁) : BddAbove (Set.range fun s : Set.Icc (0 : ℝ≥0) 1 ↦ |Z s ω|) := by
    have himg : (Set.range fun s : Set.Icc (0 : ℝ≥0) 1 ↦ |Z s ω|) =
        (fun t : ℝ≥0 ↦ |Z t ω|) '' Set.Icc (0 : ℝ≥0) 1 := by
      ext y; simp
    rw [himg]
    exact (isCompact_Icc.image (hZ_cont ω).abs).bddAbove
  have hZ_le_W (ω : Ω₁) :
      (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) ≤ ⨆ s : Set.Icc (0 : ℝ≥0) 1, ‖W s ω‖ := by
    refine ciSup_le fun s ↦ ?_
    have hs1 : (s.1 : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr s.2.2
    have habs : |(1 : ℝ) - (s.1 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
      linarith [NNReal.coe_nonneg s.1]
    have hle_s : |Z s ω| ≤ ‖W s ω‖ := by
      dsimp [Z]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) habs).trans_eq (Real.norm_eq_abs _).symm
    exact hle_s.trans (le_ciSup (hbddW ω) s)
  have hZ_sup_nn (ω : Ω₁) : 0 ≤ ⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω| :=
    (abs_nonneg (Z 0 ω)).trans (le_ciSup (hbddZ ω) ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  have hZ_sup_asm : AEStronglyMeasurable (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) P := by
    have hae_meas_le : AEMeasurable
        (fun ω ↦ ⨆ t ≤ (1 : ℝ≥0), ENNReal.ofReal |Z t ω|) P :=
      MeasureTheory.aemeasurable_iSup_le_ofReal
        (fun t ↦ (((hZ_adp t).mono (ℱ.le t)).norm.measurable).aemeasurable)
        (.of_forall fun ω t _ ↦ (hZ_cont ω).abs.continuousWithinAt)
    have htoReal : (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) =
        fun ω ↦ (⨆ t ≤ (1 : ℝ≥0), ENNReal.ofReal |Z t ω|).toReal := by
      ext ω
      obtain ⟨M, hM⟩ := hbddZ ω
      have heq_enn : (⨆ t ≤ (1 : ℝ≥0), ENNReal.ofReal |Z t ω|) =
          ENNReal.ofReal (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) := by
        refine le_antisymm ?_ ?_
        · exact iSup₂_le fun t ht ↦
            ENNReal.ofReal_le_ofReal (le_ciSup (hbddZ ω) ⟨t, zero_le, ht⟩)
        · have hne_top : (⨆ t ≤ (1 : ℝ≥0), ENNReal.ofReal |Z t ω|) ≠ ⊤ :=
            ne_of_lt ((iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal
              (hM ⟨⟨t, zero_le, ht⟩, rfl⟩)).trans_lt ENNReal.ofReal_lt_top)
          have hle_tr : (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) ≤
              (⨆ t ≤ (1 : ℝ≥0), ENNReal.ofReal |Z t ω|).toReal :=
            ciSup_le fun s ↦ (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
              (le_iSup₂_of_le s.1 s.2.2 le_rfl)
          exact (ENNReal.ofReal_le_ofReal hle_tr).trans_eq (ENNReal.ofReal_toReal hne_top)
      rw [heq_enn, ENNReal.toReal_ofReal (hZ_sup_nn ω)]
    rw [htoReal]
    exact hae_meas_le.ennreal_toReal.aestronglyMeasurable
  have hZ_sup_sq_int : Integrable (fun ω ↦ (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) ^ 2) P := by
    refine Integrable.mono' hW_sup_lp.integrable_sq (hZ_sup_asm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hZ_sup_nn ω) (hZ_le_W ω) 2
  have hhalf_int : Integrable (fun ω ↦ (Z (1 / 2 : ℝ≥0) ω) ^ 2) P :=
    ((hW.memLp_itoIntegral hc (hbi (1 / 2 : ℝ≥0)) (1 / 2 : ℝ≥0)).ae_eq
      (hZ_ae (1 / 2 : ℝ≥0)).symm).integrable_sq
  have hge_eighth : 1 / 8 ≤ ∫ ω, (⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω|) ^ 2 ∂P := by
    rw [← hZhalf_sq]
    refine integral_mono hhalf_int hZ_sup_sq_int fun ω ↦ ?_
    dsimp only
    have hle_half : |Z (1 / 2 : ℝ≥0) ω| ≤ ⨆ s : Set.Icc (0 : ℝ≥0) 1, |Z s ω| :=
      le_ciSup (hbddZ ω) ⟨(1 / 2 : ℝ≥0), ⟨zero_le, by norm_num⟩⟩
    rw [← sq_abs (Z (1 / 2 : ℝ≥0) ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle_half 2
  refine ⟨Z, hbi, hZ_prog, hZ_cont, hZ_ae, hZ1_sq, hZhalf_sq, hnot_mg, hge_eighth, ?_⟩
  rw [hZ1_sq, mul_zero]
  linarith

/-- **Counterexample 5 (Theorem 3.1 running supremum without sample-path right-continuity,
`main.tex` lines 513–536)**:
on an augmented Brownian–Poisson jump-SVIE probability space (`n = 1`, `T = 1`) with `φ = 0` and
`f = g = h = 0`, there exists a genuine `IsVolterraJumpSDESolution` `x` (alongside the zero
solution `0`) such that `x(t) =ᵐ[P] 0` for every `t ∈ [0, 1]`, yet
`⨆_{s ∈ [0, 1]} ‖x(s, ω)‖² = 1` for `P`-almost every `ω`. -/
theorem erratum_uniqueness_sup_without_rightContinuous :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × JumpSpace 1))
      (ν : Measure (JumpSpace 1)) (_ : SigmaFinite ν) (P : Measure Ω)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
      (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
      (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      IsVolterraJumpSDESolution hW hc hN (zeroSVIECoefficients 1) 1 0 x ∧
      IsVolterraJumpSDESolution hW hc hN (zeroSVIECoefficients 1) 1 0 0 ∧
      (∀ t ≤ (1 : ℝ≥0), x t =ᵐ[P] 0) ∧
      (∀ᵐ ω ∂P, (⨆ s : Set.Icc (0 : ℝ≥0) 1, ‖x s ω‖ ^ 2) = 1) := by
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  let P₁ := stdWienerInfinitePi
  have hW_sm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₁ := Filtration.natural gluedWienerProcess hW_sm
  have hW₁ := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_sm
  let ν : Measure (JumpSpace 1) := 0
  let _ := sigmaFinite_nnvolume_prod ν
  let Ω₂ := Measure (ℝ≥0 × JumpSpace 1)
  let P₂ := (TauCeti.nnvolume.prod ν).poissonLaw
  let ℱ₂ := poissonProductFiltration (JumpSpace 1)
  have hN₂ := isFilteredPoissonRandomMeasure_poissonLaw (JumpSpace 1) ν
  have := hN₂.isProbabilityMeasure
  let P₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, Real.volume_Icc]⟩
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace ℝ) le_rfl
  let Ω := (Ω₁ × Ω₂) × ℝ
  let P := (P₁.prod P₂).prod P₀
  let ℱ := productFiltration (productFiltration ℱ₁ ℱ₂) ℱ₀
  have hW₁₂ := isFilteredPreBrownianReal_fst ℱ₂ P₂ hW₁
  have hN₁₂ := isFilteredPoissonRandomMeasure_snd ℱ₁ P₁ hN₂
  have := hN₁₂.isProbabilityMeasure
  have hW := isFilteredPreBrownianReal_fst ℱ₀ P₀ hW₁₂
  have hc : ∀ᵐ p : Ω ∂P, Continuous (fun t ↦ gluedWienerProcess t p.1.1) :=
    .of_forall fun p ↦ continuous_gluedWienerProcess p.1.1
  have hN : IsFilteredPoissonRandomMeasure ℱ (fun p : Ω ↦ p.1.2) ν P := by
    have hid : IdentDistrib (fun q : Ω₁ × Ω₂ ↦ q.2) (fun p : Ω ↦ p.1.2) (P₁.prod P₂) P :=
      ⟨measurable_snd.aemeasurable, (measurable_snd.comp measurable_fst).aemeasurable, by
        rw [← Function.comp_def (fun q : Ω₁ × Ω₂ ↦ q.2) Prod.fst,
          ← Measure.map_map measurable_snd measurable_fst]
        simp [P, Measure.map_fst_prod]⟩
    refine ⟨hN₁₂.isPoisson.of_identDistrib (measurable_snd.comp measurable_fst) hid,
      fun t ↦ (hN₁₂.measurable_restrict t).comp
        (@measurable_fst (Ω₁ × Ω₂) ℝ (productFiltration ℱ₁ ℱ₂ t) (ℱ₀ t)),
      fun s ↦ ?_⟩
    have hm_res : Measurable (fun q : Ω₁ × Ω₂ ↦ q.2.restrict (Set.Ioi s ×ˢ Set.univ)) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have hc_eq : (fun q : Ω₁ × Ω₂ ↦ q.2.restrict (Set.Ioi s ×ˢ Set.univ) A) =
          (fun μ : Measure (ℝ≥0 × JumpSpace 1) ↦ μ (A ∩ (Set.Ioi s ×ˢ Set.univ))) ∘ Prod.snd := by
        ext q; simp [Measure.restrict_apply hA]
      rw [hc_eq]
      exact (Measure.measurable_coe (hA.inter (measurableSet_Ioi.prod MeasurableSet.univ))).comp
        measurable_snd
    have hmA : MeasurableSpace.comap
        (fun q : Ω₁ × Ω₂ ↦ q.2.restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance ≤
        inferInstanceAs (MeasurableSpace (Ω₁ × Ω₂)) := hm_res.comap_le
    have hcomp : (fun p : Ω ↦ (p.1.2).restrict (Set.Ioi s ×ˢ Set.univ)) =
        (fun q : Ω₁ × Ω₂ ↦ q.2.restrict (Set.Ioi s ×ˢ Set.univ)) ∘ Prod.fst := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact indep_comap_fst_of_indep_left (hN₁₂.indep_restrict_Ioi s)
      hmA ((productFiltration ℱ₁ ℱ₂).le s) (ℱ₀.le s)
  have := hN.isProbabilityMeasure
  have hH1 := assumptionsH1_zeroSVIECoefficients 1 ν 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    nlinarith [norm_nonneg e₀, he₀_norm_sq]
  let x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t p ↦ if (t : ℝ) = p.2 then e₀ else 0
  have hx_prog : IsStronglyProgressive ℱ x := fun T ↦ by
    let : MeasurableSpace (Set.Iic T × Ω) :=
      @MeasurableSpace.prod (Set.Iic T) Ω inferInstance (ℱ T)
    have hfst_r : Measurable (fun q : Set.Iic T × Ω ↦ (q.1.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        (measurable_subtype_coe.comp (@measurable_fst (Set.Iic T) Ω inferInstance (ℱ T)))
    have hsnd_r : Measurable (fun q : Set.Iic T × Ω ↦ q.2.2) :=
      (@measurable_snd (Ω₁ × Ω₂) ℝ (productFiltration ℱ₁ ℱ₂ T) (ℱ₀ T)).comp
        (@measurable_snd (Set.Iic T) Ω inferInstance (ℱ T))
    have hdiag : MeasurableSet {q : Set.Iic T × Ω | (q.1.1 : ℝ) = q.2.2} := by
      have heq : {q : Set.Iic T × Ω | (q.1.1 : ℝ) = q.2.2} =
          (fun q : Set.Iic T × Ω ↦ (q.1.1 : ℝ) - q.2.2) ⁻¹' {(0 : ℝ)} := by
        ext q; simp [sub_eq_zero]
      rw [heq]
      exact (measurableSet_singleton 0).preimage (hfst_r.sub hsnd_r)
    have hfn : (fun q : Set.Iic T × Ω ↦ x q.1.1 q.2) =
        {q : Set.Iic T × Ω | (q.1.1 : ℝ) = q.2.2}.indicator (fun _ ↦ e₀) := by
      ext q; by_cases hq : (q.1.1 : ℝ) = q.2.2 <;> simp [x, hq]
    rw [hfn]
    exact stronglyMeasurable_const.indicator hdiag
  have hx_ae0 (t : ℝ≥0) : x t =ᵐ[P] 0 := by
    have hsing : P₀ {(t : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) zero_le
    have hnull : P (Set.univ ×ˢ {(t : ℝ)}) = 0 := by
      rw [Measure.prod_prod, hsing, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    have hne : (t : ℝ) ≠ p.2 := fun h ↦ hp ⟨trivial, h.symm⟩
    simp [x, hne]
  have hx_lp (t : ℝ≥0) (_ : t ≤ 1) : MemLp (x t) 2 P :=
    (MemLp.zero : MemLp (0 : Ω → EuclideanSpace ℝ (Fin 1)) 2 P).ae_eq (hx_ae0 t).symm
  have hx_bdd (t : ℝ≥0) (_ : t ≤ 1) : ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ 0 := by
    have hae0 : (fun ω ↦ ‖x t ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (hx_ae0 t).mono fun ω hω ↦ by dsimp only [Pi.zero_apply] at hω ⊢; simp [hω]
    rw [integral_congr_ae hae0, integral_zero]
  have hx_prod_ae0 :
      Function.uncurry x =ᵐ[(TauCeti.Probability.timeMeasure 1).prod P] 0 := by
    have hx_prod_lp := memLp_prod_of_progressive_bdd hx_prog hx_lp hx_bdd
    have hint0 : ∫ q, ‖Function.uncurry x q‖ ^ 2
        ∂((TauCeti.Probability.timeMeasure 1).prod P) = 0 := by
      rw [integral_prod _ hx_prod_lp.norm.integrable_sq]
      have ht_le : ∀ᵐ (t : ℝ≥0) ∂(TauCeti.Probability.timeMeasure 1), t ≤ 1 := by
        rw [timeMeasure_def]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ht.2
      have hslice0 : (fun t : ℝ≥0 ↦ ∫ ω, ‖Function.uncurry x (t, ω)‖ ^ 2 ∂P) =ᵐ[
          TauCeti.Probability.timeMeasure 1] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ht_le] with t ht
        exact le_antisymm (hx_bdd t ht) (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [integral_congr_ae hslice0, integral_zero]
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hx_prod_lp.norm.integrable_sq).mp hint0
    filter_upwards [hae_sq] with q hq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
  have h0_pred : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) :=
    @stronglyMeasurable_zero _ _ ℱ.predictable _ _
  have hx_sol : IsVolterraJumpSDESolution hW hc hN (zeroSVIECoefficients 1) 1 0 x :=
    isVolterraJumpSDESolution_of_predictable_ae hW hc hN hH1 hx_prog hx_lp ⟨0, le_rfl, hx_bdd⟩
      (v₀ := 0) h0_pred hx_prod_ae0.symm
      (fun t _ ↦ (hx_ae0 t).trans
        (zeroSVIE_stochastic_rhs_ae_eq hW hc hN 0 x 0 t).symm)
  have h0_sol : IsVolterraJumpSDESolution hW hc hN (zeroSVIECoefficients 1) 1 0 0 :=
    isVolterraJumpSDESolution_of_predictable_ae hW hc hN hH1
      (fun T ↦ @stronglyMeasurable_zero _ _
        (@MeasurableSpace.prod (Set.Iic T) Ω inferInstance (ℱ T)) _ _)
      (fun _ _ ↦ MemLp.zero) ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      (v₀ := 0) h0_pred EventuallyEq.rfl
      (fun t _ ↦ (zeroSVIE_stochastic_rhs_ae_eq hW hc hN 0 0 0 t).symm)
  have hsup_ae1 : ∀ᵐ p : Ω ∂P, (⨆ s : Set.Icc (0 : ℝ≥0) 1, ‖x s p‖ ^ 2) = 1 := by
    have hmem_Icc : ∀ᵐ p : Ω ∂P, p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem_Icc] with p hp
    have hbdd : BddAbove (Set.range fun s : Set.Icc (0 : ℝ≥0) 1 ↦ ‖x s p‖ ^ 2) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, rfl⟩
      dsimp [x]
      split_ifs <;> simp [he₀_norm]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun s ↦ ?_
      dsimp [x]
      split_ifs <;> simp [he₀_norm]
    · let s₀ : ℝ≥0 := ⟨p.2, hp.1⟩
      have hs₀ : s₀ ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨zero_le, NNReal.coe_le_coe.mp hp.2⟩
      have hval : ‖x (⟨s₀, hs₀⟩ : Set.Icc (0 : ℝ≥0) 1) p‖ ^ 2 = 1 := by
        have hcoe : ((s₀ : ℝ≥0) : ℝ) = p.2 := rfl
        dsimp only [x]
        simp only [hcoe, ↓reduceIte, he₀_norm_sq]
      simpa only [hval] using le_ciSup hbdd ⟨s₀, hs₀⟩
  exact ⟨Ω, inferInstance, ℱ, fun t p ↦ gluedWienerProcess t p.1.1, fun p ↦ p.1.2,
    ν, inferInstance, P, hW, hc, hN, x, hx_sol, h0_sol, fun t _ ↦ hx_ae0 t, hsup_ae1⟩

end Counterexamples

end

end

end arxiv_2009_06449

end Papers
