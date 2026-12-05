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

public import Papers.arxiv_2007_03082.QMinusOneBrownian

import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

/-!
# Non-Uniqueness of Standard Quadratic Harnesses at `χ = 0`

Formalization of the closing non-uniqueness construction in Remark 4.8 of Section 4.3
(`main.tex` lines 1735--1767) of Bryc--Wesołowski--Zięba
(*Flows in near algebras with applications to harnesses*, `arXiv:2007.03082v3`):

- `chiZeroLaw₁`, `chiZeroProcess₁`, `chiZeroLaw₂`, `chiZeroProcess₂`, and
  `exists_nonunique_quadratic_harness_chi_zero` construct two `scaleProcess` perturbations of
  `qMinusOneBrownian` sharing conditional-variance parameters `(χ, θ, η, γ, σ, τ) =`
  `(0, 0, 0, 0, 0, 1)` with distinct marginal laws at `t = 1`.

## Main declarations

- `chiZeroLaw₁`, `chiZeroProcess₁`, `chiZeroLaw₂`, `chiZeroProcess₂`,
  `exists_nonunique_quadratic_harness_chi_zero`

## Source correspondence

- `main.tex` (Section 4.3, Remark 4.8, lines 1735--1767):
  `exists_nonunique_quadratic_harness_chi_zero`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### 1. Non-uniqueness of standard quadratic harnesses at `χ = 0` -/

section NonUniquenessChiZero

private lemma isHarness_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : ℝ → Ω₂ → ℝ} (hX : IsHarness X P₂) :
    IsHarness (fun t (ω : Ω₁ × Ω₂) ↦ X t ω.2) (P₁.prod P₂) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).comp measurable_snd,
    fun t ht ↦ (hX.2.1 t ht).comp_snd P₁, fun r s u hr hrs hsu ↦ ?_⟩
  rw [show pastFutureSigma (fun t (ω : Ω₁ × Ω₂) ↦ X t ω.2) r u =
      (pastFutureSigma X r u).comap Prod.snd by
    rw [pastFutureSigma_def, pastFutureSigma_def]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl]
  exact ((measurePreserving_snd (μ := P₁) (ν := P₂)).condExp_comap
    (pastFutureSigma_le hX.1 (hr.trans (hrs.le.trans hsu.le)))
    (hX.1 s (hr.trans hrs.le)).aestronglyMeasurable).trans
    ((Measure.quasiMeasurePreserving_snd (μ := P₁) (ν := P₂)).tendsto_ae.eventually
      (hX.2.2 r s u hr hrs hsu))

private lemma scaleProcess_prod_qMinusOne {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Y₀ : α → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_L2 : MemLp Y₀ 2 μ) (hY₀_sq : ∫ a, Y₀ a ^ 2 ∂μ = 1) :
    let Z := scaleProcess (fun p : α × (ℝ≥0 → Bool) ↦ Y₀ p.1) (fun t p ↦ qMinusOneBrownian t p.2)
    IsStandardQuadraticHarness Z (μ.prod qMinusOneLaw) ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        Var[Z s; μ.prod qMinusOneLaw | pastFutureSigma Z r u] =ᵐ[μ.prod qMinusOneLaw] fun ω ↦
          ((s - r) * (u - s) / qhDenom 1 0 0 0 r u) *
            qhQuadForm 0 0 1 0 (0 - 0) 0 ((Z u ω - Z r ω) / (u - r))
              ((u * Z r ω - r * Z u ω) / (u - r)) := by
  let X : ℝ → α × (ℝ≥0 → Bool) → ℝ := fun t p ↦ qMinusOneBrownian t p.2
  let Y : α × (ℝ≥0 → Bool) → ℝ := fun p ↦ Y₀ p.1
  have hX_H := isHarness_snd_prod μ isHarness_qMinusOneBrownian
  have hX_sq : ∀ t : ℝ, 0 ≤ t → (fun p ↦ X t p ^ 2) =ᵐ[μ.prod qMinusOneLaw] fun _ ↦ t :=
    fun t ht ↦ Eventually.of_forall fun p ↦ sq_qMinusOneBrownian ht p.2
  have hY_meas : Measurable Y := hY₀_meas.comp measurable_fst
  have hY_L2 : MemLp Y 2 (μ.prod qMinusOneLaw) :=
    (memLp_two_iff_integrable_sq hY_meas.aestronglyMeasurable).mpr
      (hY₀_L2.integrable_sq.comp_fst qMinusOneLaw)
  have hY_sq : ∫ p, Y p ^ 2 ∂(μ.prod qMinusOneLaw) = 1 := by
    rw [show (fun p : α × (ℝ≥0 → Bool) ↦ Y p ^ 2) = fun p ↦ (fun a ↦ Y₀ a ^ 2) p.1 * (1 : ℝ) by
      ext p; simp [Y], integral_prod_mul (f := fun a ↦ Y₀ a ^ 2) (g := fun _ ↦ (1 : ℝ)),
      hY₀_sq, integral_const, probReal_univ, one_smul, mul_one]
  have hX_zero : ∀ t : ℝ, 0 ≤ t → ∫ p, X t p ∂(μ.prod qMinusOneLaw) = 0 := fun t ht ↦ by
    rw [show X t = fun p : α × (ℝ≥0 → Bool) ↦ (1 : ℝ) * qMinusOneBrownian t p.2 by ext p; simp [X],
      integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := qMinusOneBrownian t),
      integral_qMinusOneBrownian ht, mul_zero]
  have hX_cov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∫ p, X s p * X t p ∂(μ.prod qMinusOneLaw) = min s t := fun s t hs ht ↦ by
    rw [show (fun p : α × (ℝ≥0 → Bool) ↦ X s p * X t p) =
        fun p ↦ (1 : ℝ) * (qMinusOneBrownian s p.2 * qMinusOneBrownian t p.2) by ext p; simp [X],
      integral_prod_mul (f := fun _ ↦ (1 : ℝ))
        (g := fun ω ↦ qMinusOneBrownian s ω * qMinusOneBrownian t ω),
      integral_const, probReal_univ, one_smul, one_mul, integral_mul_qMinusOneBrownian hs ht]
  have hind : IndepFun Y (fun p (q : {t : ℝ // 0 ≤ t}) ↦ X q.1 p) (μ.prod qMinusOneLaw) :=
    indepFun_prod hY₀_meas
      (measurable_pi_iff.mpr fun (q : {t : ℝ // 0 ≤ t}) ↦ isHarness_qMinusOneBrownian.1 q.1 q.2)
  exact ⟨isStandardQuadraticHarness_scaleProcess hX_H hX_zero hX_cov hX_sq hY_meas hY_L2 hY_sq hind,
    fun r s u hr hrs hsu ↦
      condVar_scaleProcess_pastFutureSigma hX_H hX_sq hY_meas hY_L2 hind hr hrs hsu⟩

/-- First concrete law `P₁` on `Bool × (ℝ≥0 → Bool)`. -/
def chiZeroLaw₁ : Measure (Bool × (ℝ≥0 → Bool)) :=
  ((2⁻¹ : ℝ≥0∞) • Measure.count).prod qMinusOneLaw

/-- First concrete `χ = 0` process `Z₁(t)(b, ω) = boolSign(b) · qMinusOneBrownian t ω`. -/
def chiZeroProcess₁ : ℝ → Bool × (ℝ≥0 → Bool) → ℝ :=
  scaleProcess (fun p ↦ boolSign p.1) (fun t p ↦ qMinusOneBrownian t p.2)

/-- Second concrete law `P₂` on `(Bool × Bool) × (ℝ≥0 → Bool)`. -/
def chiZeroLaw₂ : Measure ((Bool × Bool) × (ℝ≥0 → Bool)) :=
  ((4⁻¹ : ℝ≥0∞) • Measure.count).prod qMinusOneLaw

/-- Second concrete `χ = 0` process `Z₂(t)((b₁, b₂), ω) = Y₂(b₁, b₂) · qMinusOneBrownian t ω`. -/
def chiZeroProcess₂ : ℝ → (Bool × Bool) × (ℝ≥0 → Bool) → ℝ :=
  scaleProcess (fun p ↦ if p.1.1 then 0 else √2 * boolSign p.1.2)
    (fun t p ↦ qMinusOneBrownian t p.2)

/-- Non-uniqueness of standard quadratic harnesses at `χ = 0`: `chiZeroProcess₁` under `chiZeroLaw₁`
and `chiZeroProcess₂` under `chiZeroLaw₂` are standard quadratic harnesses on probability spaces
sharing parameters `χ = θ = η = γ = σ = 0, τ = 1` in the conditional variance while having
distinct marginal laws at `t = 1`. -/
theorem exists_nonunique_quadratic_harness_chi_zero :
    ∃ (P₁ : Measure (Bool × (ℝ≥0 → Bool))) (Z₁ : ℝ → Bool × (ℝ≥0 → Bool) → ℝ)
      (P₂ : Measure ((Bool × Bool) × (ℝ≥0 → Bool)))
      (Z₂ : ℝ → (Bool × Bool) × (ℝ≥0 → Bool) → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IsStandardQuadraticHarness Z₁ P₁ ∧ IsStandardQuadraticHarness Z₂ P₂ ∧
      (∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        Var[Z₁ s; P₁ | pastFutureSigma Z₁ r u] =ᵐ[P₁] fun ω ↦
          ((s - r) * (u - s) / qhDenom 1 0 0 0 r u) *
            qhQuadForm 0 0 1 0 (0 - 0) 0 ((Z₁ u ω - Z₁ r ω) / (u - r))
              ((u * Z₁ r ω - r * Z₁ u ω) / (u - r))) ∧
      (∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        Var[Z₂ s; P₂ | pastFutureSigma Z₂ r u] =ᵐ[P₂] fun ω ↦
          ((s - r) * (u - s) / qhDenom 1 0 0 0 r u) *
            qhQuadForm 0 0 1 0 (0 - 0) 0 ((Z₂ u ω - Z₂ r ω) / (u - r))
              ((u * Z₂ r ω - r * Z₂ u ω) / (u - r))) ∧
      Measure.map (Z₁ 1) P₁ ≠ Measure.map (Z₂ 1) P₂ := by
  have hμ₁ : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.count : Measure Bool) := ⟨by
    simp only [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      smul_eq_mul, Nat.cast_ofNat]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hμ₂ : IsProbabilityMeasure ((4⁻¹ : ℝ≥0∞) • Measure.count : Measure (Bool × Bool)) := ⟨by
    simp only [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
      Fintype.card_bool, smul_eq_mul]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hY₁_sq : ∫ b : Bool, boolSign b ^ 2 ∂((2⁻¹ : ℝ≥0∞) • Measure.count : Measure Bool) = 1 := by
    simp_rw [boolSign_sq]
    rw [integral_const, measureReal_def, @measure_univ _ _ _ hμ₁, ENNReal.toReal_one, one_smul]
  have hY₂_sq : ∫ b : Bool × Bool, (if b.1 then (0 : ℝ) else √2 * boolSign b.2) ^ 2
      ∂((4⁻¹ : ℝ≥0∞) • Measure.count : Measure (Bool × Bool)) = 1 := by
    rw [integral_smul_measure, integral_count, Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, boolSign_true, boolSign_false, mul_one, mul_neg,
      zero_pow (by decide : 2 ≠ 0), neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; norm_num
  obtain ⟨hQH₁, hCV₁⟩ := @scaleProcess_prod_qMinusOne Bool _ _ hμ₁ boolSign .of_discrete
    MemLp.of_discrete hY₁_sq
  obtain ⟨hQH₂, hCV₂⟩ := @scaleProcess_prod_qMinusOne (Bool × Bool) _ _ hμ₂
    (fun b ↦ if b.1 then 0 else √2 * boolSign b.2) .of_discrete MemLp.of_discrete hY₂_sq
  have hm₁ : Measurable (chiZeroProcess₁ 1) := hQH₁.1.1 1 zero_le_one
  have hm₂ : Measurable (chiZeroProcess₂ 1) := hQH₂.1.1 1 zero_le_one
  refine ⟨chiZeroLaw₁, chiZeroProcess₁, chiZeroLaw₂, chiZeroProcess₂,
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hμ₁ inferInstance,
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hμ₂ inferInstance,
    hQH₁, hQH₂, hCV₁, hCV₂, fun hmap_eq ↦ ?_⟩
  have h0_eq := congrArg (fun μ ↦ μ {0}) hmap_eq
  rw [Measure.map_apply hm₁ (measurableSet_singleton 0),
    Measure.map_apply hm₂ (measurableSet_singleton 0)] at h0_eq
  have hpre₁ : chiZeroProcess₁ 1 ⁻¹' {0} = ∅ := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h0; have hsq1 : chiZeroProcess₁ 1 p ^ 2 = 1 := by
      simp [chiZeroProcess₁, mul_pow, sq_qMinusOneBrownian zero_le_one]
    rw [h0] at hsq1; norm_num at hsq1
  have hsub₂ : ({(true, true)} ×ˢ (Set.univ : Set (ℝ≥0 → Bool))) ⊆ chiZeroProcess₂ 1 ⁻¹' {0} := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨hb, _⟩; cases Set.mem_singleton_iff.mp hb
    simp [chiZeroProcess₂]
  have hpos₂ : 0 < chiZeroLaw₂ ({(true, true)} ×ˢ (Set.univ : Set (ℝ≥0 → Bool))) := by
    rw [chiZeroLaw₂, Measure.prod_prod]
    simp only [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, measure_univ]; norm_num
  refine not_lt_of_ge ?_ hpos₂
  calc chiZeroLaw₂ ({(true, true)} ×ˢ Set.univ)
      ≤ chiZeroLaw₂ (chiZeroProcess₂ 1 ⁻¹' {0}) := measure_mono hsub₂
    _ = chiZeroLaw₁ (chiZeroProcess₁ 1 ⁻¹' {0}) := h0_eq.symm
    _ = 0 := by rw [hpre₁, measure_empty]

end NonUniquenessChiZero

end Papers.arxiv_2007_03082
