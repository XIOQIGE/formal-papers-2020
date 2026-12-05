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

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_2007_03082.BrownianWitnesses

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Quadratic-Harness Variance Polynomials and Multiplicative Perturbations

Shared quadratic-harness denominator and quadratic form (Eqs. (4.23b), (4.23c), (4.23a))
together with the multiplicative perturbation construction `Z_t = Y · X_t`
from Remark 4.8 (closing Section 4.3, `main.tex` lines 1735--1767) of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`).

## Main declarations

- `qhDenom`, `qhDenom_def`, `qhDenom_tau_one`, `qhDenom_qMinusOne`, `qhDenom_mul_left`
- `qhQuadForm`, `qhQuadForm_def`, `qhQuadForm_tau_one`, `qhQuadForm_qMinusOne`,
  `qhQuadForm_mul_left`
- `scaleProcess`, `scaleProcess_def`, `scaleProcess_apply`, `memLp_two_scaleProcess`,
  `integral_scaleProcess`, `integral_mul_scaleProcess`, `isHarness_scaleProcess`,
  `condExp_sq_scaleProcess_pastFutureSigma`, `isHarness_sq_scaleProcess`,
  `isStandardQuadraticHarness_scaleProcess`, `condVar_scaleProcess_pastFutureSigma`

## Source correspondence

- `main.tex` (Section 4.3): Eqs. (4.23a)--(4.23c) (`main.tex:1418-1431`) and the multiplicative
  scaling `Z_t = Y · X_t` in Remark 4.8 (`main.tex:1735-1767`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### 1. Shared quadratic-harness variance polynomials -/

section VariancePolynomials

/-- Denominator polynomial `c_{τ,σ,γ,χ}(r, u) = τ + σ r u - γ r + χ u`. -/
def qhDenom (τ σ γ χ r u : ℝ) : ℝ := τ + σ * r * u - γ * r + χ * u

/-- Definitional expansion of `qhDenom`. -/
theorem qhDenom_def (τ σ γ χ r u : ℝ) :
    qhDenom τ σ γ χ r u = τ + σ * r * u - γ * r + χ * u := rfl

/-- Evaluation of `qhDenom` at `(τ, σ, γ, χ) = (1, 0, 0, 0)`. -/
@[simp, grind =] theorem qhDenom_tau_one (r u : ℝ) : qhDenom 1 0 0 0 r u = 1 := by
  simp [qhDenom]

/-- Evaluation of `qhDenom` at `(τ, σ, γ, χ) = (0, 0, -1, 1)`. -/
@[simp, grind =] theorem qhDenom_qMinusOne (r u : ℝ) : qhDenom 0 0 (-1) 1 r u = r + u := by
  simp [qhDenom]

/-- Left homogeneity of `qhDenom` in `(τ, σ, γ, χ)`. -/
theorem qhDenom_mul_left (c τ σ γ χ r u : ℝ) :
    qhDenom (c * τ) (c * σ) (c * γ) (c * χ) r u = c * qhDenom τ σ γ χ r u := by
  simp only [qhDenom]; ring

/-- Quadratic form `Q_{θ,η,τ,σ,ρ,χ}(x, y) = τ x² + σ y² + ρ x y + θ x + η y + χ`. -/
def qhQuadForm (θ η τ σ ρ χ x y : ℝ) : ℝ :=
  τ * x ^ 2 + σ * y ^ 2 + ρ * (x * y) + θ * x + η * y + χ

/-- Definitional expansion of `qhQuadForm`. -/
theorem qhQuadForm_def (θ η τ σ ρ χ x y : ℝ) :
    qhQuadForm θ η τ σ ρ χ x y = τ * x ^ 2 + σ * y ^ 2 + ρ * (x * y) + θ * x + η * y + χ := rfl

/-- Evaluation of `qhQuadForm` at `(θ, η, τ, σ, ρ, χ) = (0, 0, 1, 0, 0, 0)`. -/
@[simp, grind =] theorem qhQuadForm_tau_one (x y : ℝ) :
    qhQuadForm 0 0 1 0 0 0 x y = x ^ 2 := by
  simp [qhQuadForm]

/-- Evaluation of `qhQuadForm` at `(θ, η, τ, σ, ρ, χ) = (0, 0, 0, 0, -2, 1)`. -/
@[simp, grind =] theorem qhQuadForm_qMinusOne (x y : ℝ) :
    qhQuadForm 0 0 0 0 (-2) 1 x y = -2 * (x * y) + 1 := by
  simp [qhQuadForm]

/-- Left homogeneity of `qhQuadForm` in `(θ, η, τ, σ, ρ, χ)`. -/
theorem qhQuadForm_mul_left (c θ η τ σ ρ χ x y : ℝ) :
    qhQuadForm (c * θ) (c * η) (c * τ) (c * σ) (c * ρ) (c * χ) x y =
      c * qhQuadForm θ η τ σ ρ χ x y := by
  simp only [qhQuadForm]; ring

end VariancePolynomials

/-! ### 2. Multiplicative perturbations `Z_t = Y · X_t` -/

section ScaleProcess

private lemma condExp_ae_eq_of_isPiSystem {Ω : Type*} {m m' : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m') (hm' : m' ≤ m₀)
    {C : Set (Set Ω)} (hgen : m' = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg_int : Integrable g P) (hg_sm : StronglyMeasurable[m] g)
    (htot : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P) (hcyl : ∀ s ∈ C, ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P) :
    P[f | m] =ᵐ[P] g := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hm.trans hm') hf (fun _ _ _ ↦ hg_int.integrableOn)
    (fun E hE _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  refine MeasurableSpace.induction_on_inter (m := m')
    (C := fun T _ ↦ ∫ ω in T, g ω ∂P = ∫ ω in T, f ω ∂P) hgen hpi (by simp) hcyl
    (fun T hTm _ ↦ by linarith [integral_add_compl (hm' _ hTm) hg_int,
      integral_add_compl (hm' _ hTm) hf]) (fun d hd_disj hd_meas ihd ↦ ?_) E (hm _ hE)
  rw [integral_iUnion (fun n ↦ hm' _ (hd_meas n)) hd_disj hg_int.integrableOn,
    integral_iUnion (fun n ↦ hm' _ (hd_meas n)) hd_disj hf.integrableOn]
  exact tsum_congr ihd

private lemma condVar_ae_eq_sub_sq {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Var[f; P | m] =ᵐ[P] fun ω ↦ P[fun x ↦ f x ^ 2 | m] ω - P[f | m] ω ^ 2 := by
  have hcov : Var[f; P | m] =ᵐ[P] P[f * f | m] - P[f | m] * P[f | m] := by
    rw [← condCov_self]; exact condCov_ae_eq_condExp_mul_sub_mul_condExp hm hf hf
  rw [show f * f = fun x ↦ f x ^ 2 by ext x; simp [sq]] at hcov
  filter_upwards [hcov] with ω hω; simpa [sq] using hω

/-- Multiplicative perturbation `Z_t(ω) = Y(ω) · X_t(ω)` of a real stochastic process `X`. -/
def scaleProcess {Ω : Type*} (Y : Ω → ℝ) (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := Y ω * X t ω

/-- Definitional equation for `scaleProcess`. -/
theorem scaleProcess_def {Ω : Type*} (Y : Ω → ℝ) (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    scaleProcess Y X t ω = Y ω * X t ω := rfl

/-- Pointwise evaluation of `scaleProcess`. -/
@[simp, grind =] theorem scaleProcess_apply {Ω : Type*} (Y : Ω → ℝ) (X : ℝ → Ω → ℝ) (t : ℝ)
    (ω : Ω) : scaleProcess Y X t ω = Y ω * X t ω := rfl

private lemma condExp_sup_of_indep {Ω : Type*} {mY mF : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hmY : mY ≤ m₀)
    (hmF : mF ≤ m₀) {f : Ω → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P)
    (hindep : Indep mY (MeasurableSpace.comap f inferInstance ⊔ mF) P) :
    P[f | mY ⊔ mF] =ᵐ[P] P[f | mF] := by
  have hmXf : MeasurableSpace.comap f inferInstance ⊔ mF ≤ m₀ := sup_le hf_meas.comap_le hmF
  refine condExp_ae_eq_of_isPiSystem le_rfl (sup_le hmY hmF)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mY mF)
    (MeasurableSpace.isPiSystem_inter_measurableSet mY mF) hf_int integrable_condExp
    (stronglyMeasurable_condExp.mono le_sup_right) (integral_condExp hmF) ?_
  rintro _ ⟨A, B, hA, hB, rfl⟩
  let u : Ω → ℝ := A.indicator fun _ ↦ 1
  have hu_mY : Measurable[mY] u := measurable_const.indicator hA
  have hfac (h : Ω → ℝ) (hh : Measurable[MeasurableSpace.comap f inferInstance ⊔ mF] h) :
      ∫ ω in A ∩ B, h ω ∂P = (∫ ω, u ω ∂P) * ∫ ω in B, h ω ∂P := by
    have hBh := hh.indicator ((le_sup_right : mF ≤ MeasurableSpace.comap f inferInstance ⊔ mF) _ hB)
    have hind : IndepFun u (B.indicator h) P := (IndepFun_iff_Indep _ _ P).mpr <|
      indep_of_indep_of_le hindep (@Measurable.comap_le Ω ℝ mY _ u hu_mY)
        (@Measurable.comap_le Ω ℝ (MeasurableSpace.comap f inferInstance ⊔ mF) _ _ hBh)
    rw [← integral_indicator ((hmY _ hA).inter (hmF _ hB)), show (A ∩ B).indicator h =
        u * B.indicator h by ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [u, *],
      hind.integral_mul_eq_mul_integral (hu_mY.mono hmY le_rfl).aestronglyMeasurable
        (hBh.mono hmXf le_rfl).aestronglyMeasurable, integral_indicator (hmF _ hB)]
  rw [hfac (P[f | mF]) (stronglyMeasurable_condExp.measurable.mono le_sup_right le_rfl),
    hfac f ((@comap_measurable Ω ℝ _ f).mono le_sup_left le_rfl), setIntegral_condExp hmF hf_int hB]

private lemma condExp_sq_scaleProcess_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure[m₀] Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} {X : ℝ → Ω → ℝ}
    (hm : m ≤ m₀) (hX_sq : ∀ t : ℝ, 0 ≤ t → (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t)
    (hY_L2 : MemLp Y 2 P) {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u)
    (hZr : Measurable[m] (fun ω ↦ scaleProcess Y X r ω ^ 2))
    (hZu : Measurable[m] (fun ω ↦ scaleProcess Y X u ω ^ 2)) :
    P[fun ω ↦ scaleProcess Y X s ω ^ 2 | m] =ᵐ[P] fun ω ↦
      ((u - s) / (u - r)) * scaleProcess Y X r ω ^ 2 +
        ((s - r) / (u - r)) * scaleProcess Y X u ω ^ 2 := by
  have hu : 0 ≤ u := hr.trans (hrs.trans hsu).le
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  have hsq_int (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω ↦ scaleProcess Y X t ω ^ 2) P :=
    (hY_L2.integrable_sq.const_mul t).congr <| (hX_sq t ht).mono fun ω hω ↦ by
      dsimp [scaleProcess] at hω ⊢; rw [mul_pow, hω, mul_comm]
  let M : Ω → ℝ := fun ω ↦
    ((u - s) / (u - r)) * scaleProcess Y X r ω ^ 2 + ((s - r) / (u - r)) * scaleProcess Y X u ω ^ 2
  have hae : (fun ω ↦ scaleProcess Y X s ω ^ 2) =ᵐ[P] M := by
    filter_upwards [hX_sq r hr, hX_sq s (hr.trans hrs.le), hX_sq u hu] with ω hXr hXs hXu
    dsimp [M, scaleProcess]; rw [mul_pow, mul_pow, mul_pow, hXr, hXs, hXu]; field_simp [hur]; ring
  have hM_int : Integrable M P := ((hsq_int r hr).const_mul _).add ((hsq_int u hu).const_mul _)
  exact (condExp_congr_ae hae).trans (Eventually.of_forall <| congrFun <|
    condExp_of_stronglyMeasurable hm ((hZr.const_mul _).add (hZu.const_mul _)).stronglyMeasurable
      hM_int)

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure[m₀] Ω} {Y : Ω → ℝ} {X : ℝ → Ω → ℝ}

/-- If `X t` is measurable with `X t ^ 2 =ᵐ[P] t` and `Y ∈ L²(P)`, then
`scaleProcess Y X t ∈ L²(P)`. -/
theorem memLp_two_scaleProcess {t : ℝ} (hXt_meas : Measurable (X t))
    (hXt_sq : (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t) (hY_L2 : MemLp Y 2 P) :
    MemLp (scaleProcess Y X t) 2 P := by
  have hmeas : AEStronglyMeasurable (scaleProcess Y X t) P :=
    hY_L2.aestronglyMeasurable.mul hXt_meas.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hY_L2.integrable_sq.const_mul t).congr <| hXt_sq.mono fun ω hω ↦ ?_
  dsimp [scaleProcess] at hω ⊢; rw [mul_pow, hω, mul_comm]

/-- Centering `E[Y · X_t] = 0` for `t ≥ 0` when `Y` is independent of `(X_q)_{q ≥ 0}`. -/
theorem integral_scaleProcess (hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hX_zero : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) (hY_meas : Measurable Y)
    (hindep : IndepFun Y (fun ω (q : {t : ℝ // 0 ≤ t}) ↦ X q.1 ω) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, scaleProcess Y X t ω ∂P = 0 := by
  have hind_t : IndepFun Y (X t) P :=
    hindep.comp measurable_id (measurable_pi_apply (⟨t, ht⟩ : {q : ℝ // 0 ≤ q}))
  change ∫ ω, (Y * X t) ω ∂P = 0
  rw [hind_t.integral_mul_eq_mul_integral hY_meas.aestronglyMeasurable
    (hX_meas t ht).aestronglyMeasurable, hX_zero t ht, mul_zero]

/-- Covariance `E[Z_s Z_t] = min s t` for `scaleProcess Y X` when `E[Y²] = 1`. -/
theorem integral_mul_scaleProcess (hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hX_cov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t)
    (hY_meas : Measurable Y) (hY_sq : ∫ ω, Y ω ^ 2 ∂P = 1)
    (hindep : IndepFun Y (fun ω (q : {q : ℝ // 0 ≤ q}) ↦ X q.1 ω) P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, scaleProcess Y X s ω * scaleProcess Y X t ω ∂P = min s t := by
  have hind_st : IndepFun (fun ω ↦ Y ω ^ 2) (fun ω ↦ X s ω * X t ω) P :=
    hindep.comp (measurable_id.pow_const 2)
      ((measurable_pi_apply (⟨s, hs⟩ : {q : ℝ // 0 ≤ q})).mul
        (measurable_pi_apply (⟨t, ht⟩ : {q : ℝ // 0 ≤ q})))
  rw [show (fun ω ↦ scaleProcess Y X s ω * scaleProcess Y X t ω) =
      (fun ω ↦ Y ω ^ 2) * (fun ω ↦ X s ω * X t ω) by ext ω; simp [scaleProcess]; ring,
    hind_st.integral_mul_eq_mul_integral (hY_meas.pow_const 2).aestronglyMeasurable
      ((hX_meas s hs).mul (hX_meas t ht)).aestronglyMeasurable, hY_sq, hX_cov s t hs ht, one_mul]

/-- If `X` is a harness with `X_t² =ᵐ[P] t` and `Y ∈ L²(P)` is independent of `(X_t)_{t ≥ 0}`,
then `scaleProcess Y X` is a harness. -/
theorem isHarness_scaleProcess [IsProbabilityMeasure P] (hX : IsHarness X P)
    (hX_sq : ∀ t : ℝ, 0 ≤ t → (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t)
    (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 P)
    (hindep : IndepFun Y (fun ω (q : {q : ℝ // 0 ≤ q}) ↦ X q.1 ω) P) :
    IsHarness (scaleProcess Y X) P := by
  let Z := scaleProcess Y X
  have hZ_meas : ∀ t : ℝ, 0 ≤ t → Measurable (Z t) := fun t ht ↦ hY_meas.mul (hX.1 t ht)
  have hZ_L2 : ∀ t : ℝ, 0 ≤ t → MemLp (Z t) 2 P := fun t ht ↦
    memLp_two_scaleProcess (hX.1 t ht) (hX_sq t ht) hY_L2
  refine ⟨hZ_meas, fun t ht ↦ (hZ_L2 t ht).integrable one_le_two, fun r s u hr hrs hsu ↦ ?_⟩
  have hs : 0 ≤ s := hr.trans hrs.le; have hu : 0 ≤ u := hs.trans hsu.le
  have hmY : MeasurableSpace.comap Y inferInstance ≤ m₀ := hY_meas.comap_le
  have hmF : pastFutureSigma X r u ≤ m₀ := pastFutureSigma_le hX.1 hu
  have hY_sup : Measurable[MeasurableSpace.comap Y inferInstance ⊔ pastFutureSigma X r u] Y :=
    (@comap_measurable Ω ℝ _ Y).mono le_sup_left le_rfl
  have hmG_le : pastFutureSigma Z r u ≤
      MeasurableSpace.comap Y inferInstance ⊔ pastFutureSigma X r u :=
    iSup₂_le fun t ht ↦ by
      rw [← BorelSpace.measurable_eq (α := ℝ)]
      exact @Measurable.comap_le Ω ℝ (MeasurableSpace.comap Y inferInstance ⊔ pastFutureSigma X r u)
        _ (Z t) (hY_sup.mul ((measurable_eval_pastFutureSigma X ht).mono le_sup_right le_rfl))
  have hind_sup : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap (X s) inferInstance ⊔ pastFutureSigma X r u) P := by
    have hind0 := (IndepFun_iff_Indep _ _ P).mp hindep
    rw [MeasurableSpace.comap_process_pi (fun (q : {t : ℝ // 0 ≤ t}) ω ↦ X q.1 ω)] at hind0
    refine indep_of_indep_of_le_right hind0 (sup_le ?_ (iSup₂_le fun t ht ↦ ?_))
    · exact le_iSup (fun (q : {t : ℝ // 0 ≤ t}) ↦
        MeasurableSpace.comap (fun ω ↦ X q.1 ω) inferInstance) ⟨s, hs⟩
    · rw [← BorelSpace.measurable_eq (α := ℝ)]
      exact le_iSup (fun (q : {t : ℝ // 0 ≤ t}) ↦
        MeasurableSpace.comap (fun ω ↦ X q.1 ω) inferInstance) ⟨t, ht.elim And.left (le_trans hu)⟩
  let M : Ω → ℝ := fun ω ↦ ((u - s) / (u - r)) * Z r ω + ((s - r) / (u - r)) * Z u ω
  have hpull : P[Z s | MeasurableSpace.comap Y inferInstance ⊔ pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ Y ω * P[X s | MeasurableSpace.comap Y inferInstance ⊔ pastFutureSigma X r u] ω :=
    condExp_mul_of_stronglyMeasurable_left hY_sup.stronglyMeasurable
      ((hZ_L2 s hs).integrable one_le_two) (hX.2.1 s hs)
  have hZ_sup : P[Z s | MeasurableSpace.comap Y inferInstance ⊔ pastFutureSigma X r u] =ᵐ[P] M := by
    filter_upwards [hpull, condExp_sup_of_indep hmY hmF (hX.1 s hs) (hX.2.1 s hs) hind_sup,
      hX.2.2 r s u hr hrs hsu] with ω h1 h2 h3
    rw [h1, h2, h3]; dsimp [M, Z, scaleProcess]; ring
  have hM_sm : StronglyMeasurable[pastFutureSigma Z r u] M :=
    (((measurable_eval_pastFutureSigma Z (Or.inl ⟨hr, le_rfl⟩)).const_mul _).add
      ((measurable_eval_pastFutureSigma Z (Or.inr le_rfl)).const_mul _)).stronglyMeasurable
  have hM_int : Integrable M P := (((hZ_L2 r hr).integrable one_le_two).const_mul _).add
    (((hZ_L2 u hu).integrable one_le_two).const_mul _)
  exact (condExp_condExp_of_le hmG_le (sup_le hmY hmF)).symm.trans ((condExp_congr_ae hZ_sup).trans
    (Eventually.of_forall <| congrFun <|
      condExp_of_stronglyMeasurable (pastFutureSigma_le hZ_meas hu) hM_sm hM_int))

/-- Quadratic past-future regression for `scaleProcess Y X`. -/
theorem condExp_sq_scaleProcess_pastFutureSigma [IsFiniteMeasure P]
    (hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hX_sq : ∀ t : ℝ, 0 ≤ t → (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t)
    (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 P)
    {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    P[fun ω ↦ scaleProcess Y X s ω ^ 2 | pastFutureSigma (scaleProcess Y X) r u] =ᵐ[P]
      fun ω ↦ ((u - s) / (u - r)) * scaleProcess Y X r ω ^ 2 +
        ((s - r) / (u - r)) * scaleProcess Y X u ω ^ 2 :=
  condExp_sq_scaleProcess_of_measurable
    (pastFutureSigma_le (fun t ht ↦ hY_meas.mul (hX_meas t ht)) (hr.trans (hrs.trans hsu).le))
    hX_sq hY_L2 hr hrs hsu
    ((measurable_eval_pastFutureSigma (scaleProcess Y X) (Or.inl ⟨hr, le_rfl⟩)).pow_const 2)
    ((measurable_eval_pastFutureSigma (scaleProcess Y X) (Or.inr le_rfl)).pow_const 2)

/-- The squared process `(Z_t²)_{t ≥ 0}` of `scaleProcess Y X` is a harness. -/
theorem isHarness_sq_scaleProcess [IsFiniteMeasure P]
    (hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (X t))
    (hX_sq : ∀ t : ℝ, 0 ≤ t → (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t)
    (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 P) :
    IsHarness (fun t ω ↦ scaleProcess Y X t ω ^ 2) P := by
  let S : ℝ → Ω → ℝ := fun t ω ↦ scaleProcess Y X t ω ^ 2
  have hS_meas : ∀ t : ℝ, 0 ≤ t → Measurable (S t) := fun t ht ↦
    (hY_meas.mul (hX_meas t ht)).pow_const 2
  refine ⟨hS_meas,
    fun t ht ↦ (memLp_two_scaleProcess (hX_meas t ht) (hX_sq t ht) hY_L2).integrable_sq,
    fun r s u hr hrs hsu ↦ condExp_sq_scaleProcess_of_measurable
      (pastFutureSigma_le hS_meas (hr.trans (hrs.trans hsu).le)) hX_sq hY_L2 hr hrs hsu
      (measurable_eval_pastFutureSigma S (Or.inl ⟨hr, le_rfl⟩))
      (measurable_eval_pastFutureSigma S (Or.inr le_rfl))⟩

/-- `scaleProcess Y X` is a standard quadratic harness when `E[Y²] = 1`. -/
theorem isStandardQuadraticHarness_scaleProcess [IsProbabilityMeasure P] (hX : IsHarness X P)
    (hX_zero : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0)
    (hX_cov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t)
    (hX_sq : ∀ t : ℝ, 0 ≤ t → (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t)
    (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 P) (hY_sq : ∫ ω, Y ω ^ 2 ∂P = 1)
    (hindep : IndepFun Y (fun ω (q : {q : ℝ // 0 ≤ q}) ↦ X q.1 ω) P) :
    IsStandardQuadraticHarness (scaleProcess Y X) P := by
  refine ⟨isHarness_scaleProcess hX hX_sq hY_meas hY_L2 hindep,
    fun t ht ↦ memLp_two_scaleProcess (hX.1 t ht) (hX_sq t ht) hY_L2,
    fun t ht ↦ integral_scaleProcess hX.1 hX_zero hY_meas hindep ht,
    fun s t hs ht ↦ integral_mul_scaleProcess hX.1 hX_cov hY_meas hY_sq hindep hs ht,
    fun r s u hr hrs hsu ↦ ⟨(u - s) / (u - r), 0, (s - r) / (u - r), 0, 0, 0, ?_⟩⟩
  filter_upwards [condExp_sq_scaleProcess_pastFutureSigma hX.1 hX_sq hY_meas hY_L2 hr hrs hsu]
    with ω hω; rw [hω]; ring

/-- Conditional variance of `scaleProcess Y X` with parameters `χ = θ = η = γ = σ = 0, τ = 1`. -/
theorem condVar_scaleProcess_pastFutureSigma [IsProbabilityMeasure P] (hX : IsHarness X P)
    (hX_sq : ∀ t : ℝ, 0 ≤ t → (fun ω ↦ X t ω ^ 2) =ᵐ[P] fun _ ↦ t)
    (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 P)
    (hindep : IndepFun Y (fun ω (q : {q : ℝ // 0 ≤ q}) ↦ X q.1 ω) P)
    {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    Var[scaleProcess Y X s; P | pastFutureSigma (scaleProcess Y X) r u] =ᵐ[P] fun ω ↦
      ((s - r) * (u - s) / qhDenom 1 0 0 0 r u) *
        qhQuadForm 0 0 1 0 (0 - 0) 0
          ((scaleProcess Y X u ω - scaleProcess Y X r ω) / (u - r))
          ((u * scaleProcess Y X r ω - r * scaleProcess Y X u ω) / (u - r)) := by
  have hs : 0 ≤ s := hr.trans hrs.le
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  have hZ_H := isHarness_scaleProcess hX hX_sq hY_meas hY_L2 hindep
  filter_upwards [condVar_ae_eq_sub_sq (pastFutureSigma_le hZ_H.1 (hs.trans hsu.le))
      (memLp_two_scaleProcess (hX.1 s hs) (hX_sq s hs) hY_L2),
    condExp_sq_scaleProcess_pastFutureSigma hX.1 hX_sq hY_meas hY_L2 hr hrs hsu,
    hZ_H.2.2 r s u hr hrs hsu] with ω h1 h2 h3
  rw [h1, h2, h3]; simp only [sub_self, qhDenom_tau_one, qhQuadForm_tau_one]; field_simp [hur]; ring

end ScaleProcess

end Papers.arxiv_2007_03082
