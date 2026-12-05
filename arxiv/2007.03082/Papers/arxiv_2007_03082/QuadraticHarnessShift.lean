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
public import Papers.arxiv_2007_03082.QuadraticHarnessDNA
public import Papers.arxiv_2007_03082.QuadraticHarnessScale

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FinCases

/-!
# Positive-Time `QHDNA` Flows and Shifted Conditional Variances for Quadratic Harnesses

Formalization of the two-way flow reduction and shifted conditional-variance lemma
(Lemma 4.7, `main.tex` lines 1459--1604) in Section 4.3 of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`):

1. **Uniqueness of regression coefficients & positive-time `QHDNA` flow (Eq. (4.26),
   unnumbered displays `main.tex:1512-1542`)**:
   `qhRegElement`, `quadratic_harness_coeff_unique`, the six cross-product equations
   `quadratic_harness_cross_equations` (Eq. (4.26)), and `quadratic_harness_qhdna_flow`
   establishing `A_{sru} ≠ 0`, `C_{sru} ≠ 0`, `⋉`/`⋊`-invertibility, both cocycle equations,
   rate-invariance (Eq. (3.3)) on `(0, ∞)`, and `[0, ∞)` two-way flows for every shift `p > 0`.
2. **Shifted conditional-variance parametrization (Lemma 4.7, `main.tex:1459-1604`)**:
   `quadratic_harness_shift_coeffs` (Eqs. (4.27)--(4.32), unnumbered display `main.tex:1594-1596`,
   Eq. (4.33)) and `quadratic_harness_lemma_p` (Eqs. (4.24)--(4.25)).

## Main declarations

- `qhRegElement`, `qhRegElement_def`, `qhQuadPoly_coeff_eq`, `quadratic_harness_coeff_unique`,
  `quadratic_harness_cross_equations`, `quadratic_harness_qhdna_flow`
- `condVar_formula_of_coeffs`, `quadratic_harness_shift_coeffs`, `quadratic_harness_lemma_p`

## Source correspondence

- `main.tex` (Section 4.3, lines 1459--1604):
  - Eq. (4.22), Eq. (4.26), unnumbered displays `main.tex:1512-1542`:
    `qhRegElement`, `quadratic_harness_coeff_unique`, `quadratic_harness_cross_equations`,
    `quadratic_harness_qhdna_flow`
  - Lemma 4.7, Eqs. (4.24)--(4.25), Eqs. (4.27)--(4.33), `main.tex:1594-1596`:
    `condVar_formula_of_coeffs`, `quadratic_harness_shift_coeffs`, `quadratic_harness_lemma_p`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open DoubleNearAlgebra Filter MeasureTheory ProbabilityTheory
open scoped DoubleNearAlgebra ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### 1. Uniqueness of regression coefficients and positive-time `QHDNA` flow -/

section PositiveTimeFlow

/-- Element of `QHDNA` bundling quadratic regression coefficients `(A, B, C, D, E, F)` with
harness linear-regression weights `((u - s) / (u - r), (s - r) / (u - r))`. -/
def qhRegElement (A B C D E F : ℝ → ℝ → ℝ → ℝ) (s r u : ℝ) : QHDNA :=
  ⟨![A s r u, B s r u, C s r u, D s r u, E s r u, F s r u],
    ![(u - s) / (u - r), (s - r) / (u - r)]⟩

/-- Definitional expansion of `qhRegElement`. -/
theorem qhRegElement_def (A B C D E F : ℝ → ℝ → ℝ → ℝ) (s r u : ℝ) :
    qhRegElement A B C D E F s r u =
      ⟨![A s r u, B s r u, C s r u, D s r u, E s r u, F s r u],
        ![(u - s) / (u - r), (s - r) / (u - r)]⟩ := rfl

/-- Six-term quadratic-basis coefficient extraction under `AELinearIndep` of
`(1, X_r, X_u, X_r X_u, X_r², X_u²)`. -/
theorem qhQuadPoly_coeff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {r u : ℝ}
    (hlin : AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
      fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A₁ B₁ C₁ D₁ E₁ F₁ A₂ B₂ C₂ D₂ E₂ F₂ : ℝ}
    (heq : (fun ω ↦ A₁ * X r ω ^ 2 + B₁ * (X r ω * X u ω) + C₁ * X u ω ^ 2 +
        D₁ * X r ω + E₁ * X u ω + F₁) =ᵐ[P]
      fun ω ↦ A₂ * X r ω ^ 2 + B₂ * (X r ω * X u ω) + C₂ * X u ω ^ 2 +
        D₂ * X r ω + E₂ * X u ω + F₂) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ ∧ E₁ = E₂ ∧ F₁ = F₂ := by
  obtain ⟨hF, hD, hE, hB, hA, hC⟩ := aeLinearIndep₆_eq hlin
    (a₀ := F₁) (a₁ := D₁) (a₂ := E₁) (a₃ := B₁) (a₄ := A₁) (a₅ := C₁)
    (b₀ := F₂) (b₁ := D₂) (b₂ := E₂) (b₃ := B₂) (b₄ := A₂) (b₅ := C₂) <| by
      filter_upwards [heq] with ω hω
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change F₁ * 1 + D₁ * X r ω + E₁ * X u ω + B₁ * (X r ω * X u ω) +
          A₁ * X r ω ^ 2 + C₁ * X u ω ^ 2 =
        F₂ * 1 + D₂ * X r ω + E₂ * X u ω + B₂ * (X r ω * X u ω) +
          A₂ * X r ω ^ 2 + C₂ * X u ω ^ 2
      linarith
  exact ⟨hA, hB, hC, hD, hE, hF⟩

/-- Uniqueness of the deterministic quadratic-regression coefficients under `P`-a.e. linear
independence of `(1, X_r, X_u, X_r X_u, X_r², X_u²)`. -/
theorem quadratic_harness_coeff_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {r s u : ℝ}
    (hlin : AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
      fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A₁ B₁ C₁ D₁ E₁ F₁ A₂ B₂ C₂ D₂ E₂ F₂ : ℝ}
    (h₁ : P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ A₁ * X r ω ^ 2 + B₁ * (X r ω * X u ω) + C₁ * X u ω ^ 2 +
        D₁ * X r ω + E₁ * X u ω + F₁)
    (h₂ : P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ A₂ * X r ω ^ 2 + B₂ * (X r ω * X u ω) + C₂ * X u ω ^ 2 +
        D₂ * X r ω + E₂ * X u ω + F₂) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ ∧ E₁ = E₂ ∧ F₁ = F₂ :=
  qhQuadPoly_coeff_eq hlin (h₁.symm.trans h₂)

private lemma condExp_lin₂ {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (m : MeasurableSpace Ω) (c₀ c₁ : ℝ) {f₀ f₁ : Ω → ℝ}
    (hf₀ : Integrable f₀ P) (hf₁ : Integrable f₁ P) :
    P[fun ω ↦ c₀ * f₀ ω + c₁ * f₁ ω | m] =ᵐ[P]
      fun ω ↦ c₀ * P[f₀ | m] ω + c₁ * P[f₁ | m] ω := by
  filter_upwards [condExp_add (hf₀.smul c₀) (hf₁.smul c₁) m,
    condExp_smul c₀ f₀ m, condExp_smul c₁ f₁ m] with ω ha h0 h1
  change P[c₀ • f₀ + c₁ • f₁ | m] ω = _
  rw [ha, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma condExp_lin₆ {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (m : MeasurableSpace Ω) (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) {f₀ f₁ f₂ f₃ f₄ f₅ : Ω → ℝ}
    (hf₀ : Integrable f₀ P) (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hf₃ : Integrable f₃ P) (hf₄ : Integrable f₄ P) (hf₅ : Integrable f₅ P) :
    P[fun ω ↦ c₀ * f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω | m] =ᵐ[P]
      fun ω ↦ c₀ * P[f₀ | m] ω + c₁ * P[f₁ | m] ω + c₂ * P[f₂ | m] ω +
        c₃ * P[f₃ | m] ω + c₄ * P[f₄ | m] ω + c₅ * P[f₅ | m] ω := by
  let g₀ : Ω → ℝ := fun ω ↦ c₀ * f₀ ω + c₁ * f₁ ω
  let g₁ : Ω → ℝ := fun ω ↦ c₂ * f₂ ω + c₃ * f₃ ω
  let g₂ : Ω → ℝ := fun ω ↦ c₄ * f₄ ω + c₅ * f₅ ω
  have hg₀ : Integrable g₀ P := (hf₀.const_mul c₀).add (hf₁.const_mul c₁)
  have hg₁ : Integrable g₁ P := (hf₂.const_mul c₂).add (hf₃.const_mul c₃)
  have hg₂ : Integrable g₂ P := (hf₄.const_mul c₄).add (hf₅.const_mul c₅)
  have hrew : (fun ω ↦ c₀ * f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω) =
      (g₀ + g₁) + g₂ := by ext ω; simp [g₀, g₁, g₂, add_assoc]
  rw [hrew]
  filter_upwards [condExp_add (hg₀.add hg₁) hg₂ m, condExp_add hg₀ hg₁ m,
    condExp_lin₂ P m c₀ c₁ hf₀ hf₁, condExp_lin₂ P m c₂ c₃ hf₂ hf₃,
    condExp_lin₂ P m c₄ c₅ hf₄ hf₅] with ω ha₁ ha₂ hl₀ hl₁ hl₂
  rw [ha₁, Pi.add_apply, ha₂, Pi.add_apply, hl₀, hl₁, hl₂]; ring

private lemma condExp_mul_right_pastFutureSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    P[fun ω ↦ X s ω * X u ω | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ ((u - s) / (u - r)) * (X r ω * X u ω) + ((s - r) / (u - r)) * X u ω ^ 2 := by
  have hs : 0 ≤ s := hr.trans hrs.le; have hu : 0 ≤ u := hs.trans hsu.le
  have hpull := condExp_mul_of_stronglyMeasurable_right (m := pastFutureSigma X r u)
    (measurable_eval_pastFutureSigma X (r := r) (u := u) (Or.inr le_rfl)).stronglyMeasurable
    (integrable_mul_of_memLp_two (hQH.2.1 s hs) (hQH.2.1 u hu)) (hQH.1.2.1 s hs)
  filter_upwards [hpull, hQH.1.2.2 r s u hr hrs hsu] with ω hp hh
  change P[fun ω ↦ X s ω * X u ω | pastFutureSigma X r u] ω =
    P[X s | pastFutureSigma X r u] ω * X u ω at hp
  rw [hp, hh]; ring

private lemma condExp_mul_left_pastFutureSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    {r t u : ℝ} (hr : 0 ≤ r) (hrt : r < t) (htu : t < u) :
    P[fun ω ↦ X r ω * X t ω | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ ((u - t) / (u - r)) * X r ω ^ 2 + ((t - r) / (u - r)) * (X r ω * X u ω) := by
  have ht : 0 ≤ t := hr.trans hrt.le; have hu : 0 ≤ u := ht.trans htu.le
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := pastFutureSigma X r u)
    (measurable_eval_pastFutureSigma X (r := r) (u := u) (Or.inl ⟨hr, le_rfl⟩)).stronglyMeasurable
    (integrable_mul_of_memLp_two (hQH.2.1 r hr) (hQH.2.1 t ht)) (hQH.1.2.1 t ht)
  filter_upwards [hpull, hQH.1.2.2 r t u hr hrt htu] with ω hp hh
  change P[fun ω ↦ X r ω * X t ω | pastFutureSigma X r u] ω =
    X r ω * P[X t | pastFutureSigma X r u] ω at hp
  rw [hp, hh]; ring

/-- Cross-product identities derived by computing `P[X_s X_t | pastFutureSigma X r u]` via both
`pastFutureSigma X s u` and `pastFutureSigma X r t` on `0 < r < s < t < u`. -/
theorem quadratic_harness_cross_equations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u)
    {r s t u : ℝ} (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u) :
    ((u - t) / (u - s)) * A s r u =
      ((s - r) / (t - r)) * A t r u + ((t - s) / (t - r)) * ((u - t) / (u - r)) ∧
    ((u - t) / (u - s)) * B s r u = ((s - r) / (t - r)) * B t r u ∧
    ((t - s) / (u - s)) * ((s - r) / (u - r)) + ((u - t) / (u - s)) * C s r u =
      ((s - r) / (t - r)) * C t r u ∧
    ((u - t) / (u - s)) * D s r u = ((s - r) / (t - r)) * D t r u ∧
    ((u - t) / (u - s)) * E s r u = ((s - r) / (t - r)) * E t r u ∧
    ((u - t) / (u - s)) * F s r u = ((s - r) / (t - r)) * F t r u := by
  have hs : 0 < s := hr.trans hrs; have ht : 0 < t := hs.trans hst
  have hu : 0 < u := ht.trans htu; have hsu : s < u := hst.trans htu
  have hrt : r < t := hrs.trans hst; have hru : r < u := hrs.trans hsu
  have hw1 : P[fun ω ↦ X s ω * X t ω | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ (((u - t) / (u - s)) * A s r u) * X r ω ^ 2 +
        (((u - t) / (u - s)) * B s r u + ((t - s) / (u - s)) * ((u - s) / (u - r))) *
          (X r ω * X u ω) +
        (((t - s) / (u - s)) * ((s - r) / (u - r)) + ((u - t) / (u - s)) * C s r u) *
          X u ω ^ 2 +
        (((u - t) / (u - s)) * D s r u) * X r ω +
        (((u - t) / (u - s)) * E s r u) * X u ω +
        ((u - t) / (u - s)) * F s r u := by
    have hp := (condExp_mul_pastFutureSigma_pullOut hQH.1.1 (r := r) hrs.le hu.le
      (measurable_eval_pastFutureSigma X (r := s) (u := u)
        (Or.inl ⟨hs.le, le_rfl⟩)).stronglyMeasurable.aestronglyMeasurable
      (hQH.2.1 s hs.le) (hQH.2.1 t ht.le)).symm
    have hexp : P[fun ω ↦ X s ω * P[X t | pastFutureSigma X s u] ω | pastFutureSigma X r u] =ᵐ[P]
        P[fun ω ↦ ((u - t) / (u - s)) * X s ω ^ 2 +
          ((t - s) / (u - s)) * (X s ω * X u ω) | pastFutureSigma X r u] :=
      condExp_congr_ae <| by filter_upwards [hQH.1.2.2 s t u hs.le hst htu] with ω hω; rw [hω]; ring
    filter_upwards [hp.trans (hexp.trans (condExp_lin₂ P (pastFutureSigma X r u) _ _
        (hQH.2.1 s hs.le).integrable_sq
        (integrable_mul_of_memLp_two (hQH.2.1 s hs.le) (hQH.2.1 u hu.le)))),
      hreg r s u hr hrs hsu, condExp_mul_right_pastFutureSigma hQH hr.le hrs hsu] with ω h1 h2 h3
    rw [h1, h2, h3]; ring
  have hw2 : P[fun ω ↦ X s ω * X t ω | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ (((s - r) / (t - r)) * A t r u + ((t - s) / (t - r)) * ((u - t) / (u - r))) *
          X r ω ^ 2 +
        (((t - s) / (t - r)) * ((t - r) / (u - r)) + ((s - r) / (t - r)) * B t r u) *
          (X r ω * X u ω) +
        (((s - r) / (t - r)) * C t r u) * X u ω ^ 2 +
        (((s - r) / (t - r)) * D t r u) * X r ω +
        (((s - r) / (t - r)) * E t r u) * X u ω +
        ((s - r) / (t - r)) * F t r u := by
    have hp := (condExp_mul_pastFutureSigma_right_pullOut hQH.1.1 (r := r) htu.le ht.le
      (measurable_eval_pastFutureSigma X (r := r) (u := t)
        (Or.inr le_rfl)).stronglyMeasurable.aestronglyMeasurable
      (hQH.2.1 s hs.le) (hQH.2.1 t ht.le)).symm
    have hexp : P[fun ω ↦ P[X s | pastFutureSigma X r t] ω * X t ω | pastFutureSigma X r u] =ᵐ[P]
        P[fun ω ↦ ((t - s) / (t - r)) * (X r ω * X t ω) +
          ((s - r) / (t - r)) * X t ω ^ 2 | pastFutureSigma X r u] :=
      condExp_congr_ae <| by filter_upwards [hQH.1.2.2 r s t hr.le hrs hst] with ω hω; rw [hω]; ring
    filter_upwards [hp.trans (hexp.trans (condExp_lin₂ P (pastFutureSigma X r u) _ _
        (integrable_mul_of_memLp_two (hQH.2.1 r hr.le) (hQH.2.1 t ht.le))
        (hQH.2.1 t ht.le).integrable_sq)),
      condExp_mul_left_pastFutureSigma hQH hr.le hrt htu, hreg r t u hr hrt htu] with ω h1 h2 h3
    rw [h1, h2, h3]; ring
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := qhQuadPoly_coeff_eq (hlin r u hr hru) (hw1.symm.trans hw2)
  have hcancel : ((t - s) / (u - s)) * ((u - s) / (u - r)) =
      ((t - s) / (t - r)) * ((t - r) / (u - r)) := by
    field_simp [(sub_pos.mpr hsu).ne', (sub_pos.mpr hrt).ne', (sub_pos.mpr hru).ne']
  exact ⟨hA, by linarith, hC, hD, hE, hF⟩

private lemma qhRegElement_rate_lt {A B C D E F : ℝ → ℝ → ℝ → ℝ} {r s t u : ℝ}
    (hrs : r < s) (hst : s < t) (htu : t < u)
    (hcross :
      ((u - t) / (u - s)) * A s r u =
        ((s - r) / (t - r)) * A t r u + ((t - s) / (t - r)) * ((u - t) / (u - r)) ∧
      ((u - t) / (u - s)) * B s r u = ((s - r) / (t - r)) * B t r u ∧
      ((t - s) / (u - s)) * ((s - r) / (u - r)) + ((u - t) / (u - s)) * C s r u =
        ((s - r) / (t - r)) * C t r u ∧
      ((u - t) / (u - s)) * D s r u = ((s - r) / (t - r)) * D t r u ∧
      ((u - t) / (u - s)) * E s r u = ((s - r) / (t - r)) * E t r u ∧
      ((u - t) / (u - s)) * F s r u = ((s - r) / (t - r)) * F t r u) :
    (u - s)⁻¹ • (qhRegElement A B C D E F s r u - DoubleMonoid.lone) +
        (s - r)⁻¹ • (qhRegElement A B C D E F s r u - DoubleMonoid.rone) =
      (u - t)⁻¹ • (qhRegElement A B C D E F t r u - DoubleMonoid.lone) +
        (t - r)⁻¹ • (qhRegElement A B C D E F t r u - DoubleMonoid.rone) := by
  have hsr : s - r ≠ 0 := (sub_pos.mpr hrs).ne'
  have hut : u - t ≠ 0 := (sub_pos.mpr htu).ne'
  have hus : u - s ≠ 0 := (sub_pos.mpr (hst.trans htu)).ne'
  have htr : t - r ≠ 0 := (sub_pos.mpr (hrs.trans hst)).ne'
  have hur : u - r ≠ 0 := (sub_pos.mpr (hrs.trans (hst.trans htu))).ne'
  have ha : (u - t) / (u - s) ≠ 0 := div_ne_zero hut hus
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcross
  have hA : A s r u = (((s - r) / (t - r)) * A t r u +
      ((t - s) / (t - r)) * ((u - t) / (u - r))) / ((u - t) / (u - s)) :=
    (eq_div_iff ha).mpr (by linarith)
  have hB : B s r u = ((s - r) / (t - r)) * B t r u / ((u - t) / (u - s)) :=
    (eq_div_iff ha).mpr (by linarith)
  have hC : C s r u = (((s - r) / (t - r)) * C t r u -
      ((t - s) / (u - s)) * ((s - r) / (u - r))) / ((u - t) / (u - s)) :=
    (eq_div_iff ha).mpr (by linarith)
  have hD : D s r u = ((s - r) / (t - r)) * D t r u / ((u - t) / (u - s)) :=
    (eq_div_iff ha).mpr (by linarith)
  have hE : E s r u = ((s - r) / (t - r)) * E t r u / ((u - t) / (u - s)) :=
    (eq_div_iff ha).mpr (by linarith)
  have hF : F s r u = ((s - r) / (t - r)) * F t r u / ((u - t) / (u - s)) :=
    (eq_div_iff ha).mpr (by linarith)
  refine QHDNA.ext ?_ (by ext i; fin_cases i <;> simp [qhRegElement] <;>
    field_simp [hsr, hut, hus, htr, hur] <;> ring)
  ext i; fin_cases i <;> simp [qhRegElement, hA, hB, hC, hD, hE, hF] <;>
    field_simp [hsr, hut, hus, htr, hur] <;> ring

private lemma qhRegElement_cocycles {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u)
    {r s t u : ℝ} (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u) :
    qhRegElement A B C D E F s r u ⋊ qhRegElement A B C D E F t s u =
      qhRegElement A B C D E F t r u ∧
    qhRegElement A B C D E F t r u ⋉ qhRegElement A B C D E F s r t =
      qhRegElement A B C D E F s r u := by
  have hs : 0 < s := hr.trans hrs; have ht : 0 < t := hs.trans hst
  have hu : 0 < u := ht.trans htu; have hsu : s < u := hst.trans htu
  have hrt : r < t := hrs.trans hst; have hru : r < u := hrs.trans hsu
  have hm_ru := pastFutureSigma_le (r := r) hQH.1.1 hu.le
  have hXr_m := (measurable_eval_pastFutureSigma X (r := r) (u := u)
    (Or.inl ⟨hr.le, le_rfl⟩)).stronglyMeasurable
  have hXu_m :=
    (measurable_eval_pastFutureSigma X (r := r) (u := u) (Or.inr le_rfl)).stronglyMeasurable
  have hXr_ce := condExp_of_stronglyMeasurable hm_ru hXr_m (hQH.1.2.1 r hr.le)
  have hXu_ce := condExp_of_stronglyMeasurable hm_ru hXu_m (hQH.1.2.1 u hu.le)
  have hXr2_ce : P[fun ω ↦ X r ω ^ 2 | pastFutureSigma X r u] = fun ω ↦ X r ω ^ 2 :=
    condExp_of_stronglyMeasurable hm_ru (hXr_m.pow 2) (hQH.2.1 r hr.le).integrable_sq
  have hXu2_ce : P[fun ω ↦ X u ω ^ 2 | pastFutureSigma X r u] = fun ω ↦ X u ω ^ 2 :=
    condExp_of_stronglyMeasurable hm_ru (hXu_m.pow 2) (hQH.2.1 u hu.le).integrable_sq
  have h1_ce : P[fun _ : Ω ↦ (1 : ℝ) | pastFutureSigma X r u] = fun _ ↦ 1 :=
    condExp_const (μ := P) hm_ru 1
  have hur : u - r ≠ 0 := (sub_pos.mpr hru).ne'
  refine ⟨?_, ?_⟩
  · have hhus : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
    have htw :=
      (condExp_pastFutureSigma_tower_left (P := P) hQH.1.1 hrs.le hu.le (fun ω ↦ X t ω ^ 2)).symm
    have hce : P[P[fun ω ↦ X t ω ^ 2 | pastFutureSigma X s u] | pastFutureSigma X r u] =ᵐ[P]
        P[fun ω ↦ A t s u * X s ω ^ 2 + B t s u * (X s ω * X u ω) + C t s u * X u ω ^ 2 +
          D t s u * X s ω + E t s u * X u ω + F t s u * 1 | pastFutureSigma X r u] :=
      condExp_congr_ae <| by filter_upwards [hreg s t u hs hst htu] with ω hω; rw [hω]; ring
    have hlin6 := condExp_lin₆ P (pastFutureSigma X r u)
      (A t s u) (B t s u) (C t s u) (D t s u) (E t s u) (F t s u)
      (hQH.2.1 s hs.le).integrable_sq
      (integrable_mul_of_memLp_two (hQH.2.1 s hs.le) (hQH.2.1 u hu.le))
      (hQH.2.1 u hu.le).integrable_sq (hQH.1.2.1 s hs.le) (hQH.1.2.1 u hu.le) (integrable_const 1)
    have hpoly : (fun ω ↦ (A s r u * A t s u) * X r ω ^ 2 +
          (B s r u * A t s u + (u - s) / (u - r) * B t s u) * (X r ω * X u ω) +
          (C s r u * A t s u + (s - r) / (u - r) * B t s u + C t s u) * X u ω ^ 2 +
          (D s r u * A t s u + (u - s) / (u - r) * D t s u) * X r ω +
          (E s r u * A t s u + (s - r) / (u - r) * D t s u + E t s u) * X u ω +
          (F s r u * A t s u + F t s u)) =ᵐ[P]
        fun ω ↦ A t r u * X r ω ^ 2 + B t r u * (X r ω * X u ω) + C t r u * X u ω ^ 2 +
          D t r u * X r ω + E t r u * X u ω + F t r u := by
      filter_upwards [htw.trans (hce.trans hlin6), hreg r s u hr hrs hsu,
        condExp_mul_right_pastFutureSigma hQH hr.le hrs hsu,
        hQH.1.2.2 r s u hr.le hrs hsu, hreg r t u hr hrt htu] with ω hL hs2 hsu_p hs1 hR
      rw [hXu2_ce, hXu_ce, h1_ce, hs2, hsu_p, hs1] at hL
      dsimp only at hL
      linarith
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := qhQuadPoly_coeff_eq (hlin r u hr hru) hpoly
    exact QHDNA.ext (by ext i; fin_cases i <;> simp [qhRegElement, h0, h1, h2, h3, h4, h5])
      (by ext i; fin_cases i <;> simp [qhRegElement] <;> field_simp [hur, hhus]; ring)
  · have hhtr : t - r ≠ 0 := (sub_pos.mpr hrt).ne'
    have htw := (condExp_pastFutureSigma_tower_right (P := P) hQH.1.1 (r := r) htu.le ht.le
      (fun ω ↦ X s ω ^ 2)).symm
    have hce : P[P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r t] | pastFutureSigma X r u] =ᵐ[P]
        P[fun ω ↦ A s r t * X r ω ^ 2 + B s r t * (X r ω * X t ω) + C s r t * X t ω ^ 2 +
          D s r t * X r ω + E s r t * X t ω + F s r t * 1 | pastFutureSigma X r u] :=
      condExp_congr_ae <| by filter_upwards [hreg r s t hr hrs hst] with ω hω; rw [hω]; ring
    have hlin6 := condExp_lin₆ P (pastFutureSigma X r u)
      (A s r t) (B s r t) (C s r t) (D s r t) (E s r t) (F s r t)
      (hQH.2.1 r hr.le).integrable_sq
      (integrable_mul_of_memLp_two (hQH.2.1 r hr.le) (hQH.2.1 t ht.le))
      (hQH.2.1 t ht.le).integrable_sq (hQH.1.2.1 r hr.le) (hQH.1.2.1 t ht.le) (integrable_const 1)
    have hpoly : (fun ω ↦ (A s r t + (u - t) / (u - r) * B s r t + A t r u * C s r t) * X r ω ^ 2 +
          ((t - r) / (u - r) * B s r t + B t r u * C s r t) * (X r ω * X u ω) +
          (C t r u * C s r t) * X u ω ^ 2 +
          (D t r u * C s r t + D s r t + (u - t) / (u - r) * E s r t) * X r ω +
          (E t r u * C s r t + (t - r) / (u - r) * E s r t) * X u ω +
          (F t r u * C s r t + F s r t)) =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u := by
      filter_upwards [htw.trans (hce.trans hlin6), hreg r t u hr hrt htu,
        condExp_mul_left_pastFutureSigma hQH hr.le hrt htu,
        hQH.1.2.2 r t u hr.le hrt htu, hreg r s u hr hrs hsu] with ω hL ht2 hrt_p ht1 hR
      rw [hXr2_ce, hXr_ce, h1_ce, ht2, hrt_p, ht1] at hL
      dsimp only at hL
      linarith
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := qhQuadPoly_coeff_eq (hlin r u hr hru) hpoly
    exact QHDNA.ext (by ext i; fin_cases i <;> simp [qhRegElement, h0, h1, h2, h3, h4, h5])
      (by ext i; fin_cases i <;> simp [qhRegElement] <;> field_simp [hur, hhtr]; ring)

/-- Positive-time two-way flow properties of `qhRegElement` on `(0, ∞)` and induced `[0, ∞)`
two-way flows for every shift `p > 0`. -/
theorem quadratic_harness_qhdna_flow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u) :
    let x := qhRegElement A B C D E F
    (∀ r s u : ℝ, 0 < r → r < s → s < u →
      A s r u ≠ 0 ∧ C s r u ≠ 0 ∧ IsLUnit (x s r u) ∧ IsRUnit (x s r u)) ∧
    (∀ r s t u : ℝ, 0 < r → r < s → s < t → t < u →
      x s r u ⋊ x t s u = x t r u ∧ x t r u ⋉ x s r t = x s r u) ∧
    (∀ r s₁ s₂ u : ℝ, 0 < r → r < s₁ → s₁ < u → r < s₂ → s₂ < u →
      (u - s₁)⁻¹ • (x s₁ r u - DoubleMonoid.lone) +
          (s₁ - r)⁻¹ • (x s₁ r u - DoubleMonoid.rone) =
        (u - s₂)⁻¹ • (x s₂ r u - DoubleMonoid.lone) +
          (s₂ - r)⁻¹ • (x s₂ r u - DoubleMonoid.rone)) ∧
    ∀ p : ℝ, 0 < p → DoubleNearAlgebra.IsTwoWayFlow (fun s r u ↦ x (s + p) (r + p) (u + p)) := by
  intro x
  have hcoc : ∀ {r s t u : ℝ}, 0 < r → r < s → s < t → t < u →
      x s r u ⋊ x t s u = x t r u ∧ x t r u ⋉ x s r t = x s r u :=
    fun hr hrs hst htu ↦ qhRegElement_cocycles hQH hlin hreg hr hrs hst htu
  have hrate : ∀ {r s₁ s₂ u : ℝ}, 0 < r → r < s₁ → s₁ < u → r < s₂ → s₂ < u →
      (u - s₁)⁻¹ • (x s₁ r u - DoubleMonoid.lone) +
          (s₁ - r)⁻¹ • (x s₁ r u - DoubleMonoid.rone) =
        (u - s₂)⁻¹ • (x s₂ r u - DoubleMonoid.lone) +
          (s₂ - r)⁻¹ • (x s₂ r u - DoubleMonoid.rone) := by
    intro r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact qhRegElement_rate_lt hrs₁ hlt hs₂u
        (quadratic_harness_cross_equations hQH hlin hreg hr hrs₁ hlt hs₂u)
    · rfl
    · exact (qhRegElement_rate_lt hrs₂ hgt hs₁u
        (quadratic_harness_cross_equations hQH hlin hreg hr hrs₂ hgt hs₁u)).symm
  have hunits : ∀ {r s u : ℝ}, 0 < r → r < s → s < u →
      A s r u ≠ 0 ∧ C s r u ≠ 0 ∧ IsLUnit (x s r u) ∧ IsRUnit (x s r u) := by
    intro r s u hr hrs hsu
    have hA : A s r u ≠ 0 := fun hA0 ↦ by
      let t : ℝ := (s + u) / 2
      have hst : s < t := by dsimp [t]; linarith
      have htu : t < u := by dsimp [t]; linarith
      have hAt0 : A t r u = 0 := by
        have h0 := congrFun (congrArg QHDNA.x (hcoc hr hrs hst htu).1) 0
        simpa [x, qhRegElement, hA0] using h0.symm
      have hcr := (quadratic_harness_cross_equations hQH hlin hreg hr hrs hst htu).1
      rw [hA0, hAt0, mul_zero, mul_zero, zero_add] at hcr
      exact (mul_pos (div_pos (sub_pos.mpr hst) (sub_pos.mpr (hrs.trans hst)))
        (div_pos (sub_pos.mpr htu) (sub_pos.mpr (hrs.trans (hst.trans htu))))).ne hcr
    have hC : C s r u ≠ 0 := fun hC0 ↦ by
      let t : ℝ := (r + s) / 2
      have hrt : r < t := by dsimp [t]; linarith
      have hts : t < s := by dsimp [t]; linarith
      have hCt0 : C t r u = 0 := by
        have h2 := congrFun (congrArg QHDNA.x (hcoc hr hrt hts hsu).2) 2
        simpa [x, qhRegElement, hC0] using h2.symm
      have hcr := (quadratic_harness_cross_equations hQH hlin hreg hr hrt hts hsu).2.2.1
      rw [hCt0, hC0, mul_zero, mul_zero, add_zero] at hcr
      exact (mul_pos (div_pos (sub_pos.mpr hts) (sub_pos.mpr (hts.trans hsu)))
        (div_pos (sub_pos.mpr hrt) (sub_pos.mpr (hrs.trans hsu)))).ne' hcr
    have hL : IsLUnit (x s r u) := (QHDNA.isLUnit_iff _).mpr
      ⟨hC, div_ne_zero (sub_pos.mpr hrs).ne' (sub_pos.mpr (hrs.trans hsu)).ne'⟩
    have hR : IsRUnit (x s r u) := (QHDNA.isRUnit_iff _).mpr
      ⟨hA, div_ne_zero (sub_pos.mpr hsu).ne' (sub_pos.mpr (hrs.trans hsu)).ne'⟩
    exact ⟨hA, hC, hL, hR⟩
  refine ⟨fun r s u hr hrs hsu ↦ hunits hr hrs hsu,
    fun r s t u hr hrs hst htu ↦ hcoc hr hrs hst htu,
    fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ hrate hr hrs₁ hs₁u hrs₂ hs₂u, fun p hp ↦ ?_⟩
  refine ⟨fun r s u hr hrs hsu ↦ ?_,
    fun r s t u hr hrs hst htu ↦ hcoc (by linarith) (by linarith) (by linarith) (by linarith),
    fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ ?_⟩
  · obtain ⟨_, _, hL, hR⟩ := hunits (r := r + p) (s := s + p) (u := u + p)
      (by linarith) (by linarith) (by linarith)
    exact ⟨hL, hR⟩
  · simpa only [add_sub_add_right_eq_sub] using
      hrate (r := r + p) (s₁ := s₁ + p) (s₂ := s₂ + p) (u := u + p)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end PositiveTimeFlow

/-! ### 2. Shifted conditional-variance parametrization (Lemma 4.7) -/

section LemmaP

/-- Pointwise algebraic identity relating the regression polynomial minus the squared linear
harness predictor to `((s - r) (u - s) / qhDenom τ σ γ χ r u) * qhQuadForm θ η τ σ (γ - χ) χ
((xu - xr) / (u - r)) ((u * xr - r * xu) / (u - r))`. -/
theorem condVar_formula_of_coeffs {τ σ γ χ η θ r s u xr xu : ℝ}
    (hur : u - r ≠ 0) (hd : qhDenom τ σ γ χ r u ≠ 0) :
    ((u - s) * qhDenom τ σ γ χ s u / ((u - r) * qhDenom τ σ γ χ r u)) * xr ^ 2 +
        ((s - r) * (u - s) * (γ + χ) / ((u - r) * qhDenom τ σ γ χ r u)) * (xr * xu) +
        ((s - r) * qhDenom τ σ γ χ r s / ((u - r) * qhDenom τ σ γ χ r u)) * xu ^ 2 +
        ((s - r) * (u - s) * (η * u - θ) / ((u - r) * qhDenom τ σ γ χ r u)) * xr +
        ((s - r) * (u - s) * (θ - η * r) / ((u - r) * qhDenom τ σ γ χ r u)) * xu +
        ((s - r) * (u - s) * χ / qhDenom τ σ γ χ r u) -
        (((u - s) / (u - r)) * xr + ((s - r) / (u - r)) * xu) ^ 2 =
      ((s - r) * (u - s) / qhDenom τ σ γ χ r u) *
        qhQuadForm θ η τ σ (γ - χ) χ ((xu - xr) / (u - r)) ((u * xr - r * xu) / (u - r)) := by
  simp only [qhQuadForm_def]
  field_simp [hur, hd]
  simp only [qhDenom_def]
  ring

private lemma integral_lin₆ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) {f₀ f₁ f₂ f₃ f₄ f₅ : Ω → ℝ}
    (hf₀ : Integrable f₀ P) (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hf₃ : Integrable f₃ P) (hf₄ : Integrable f₄ P) (hf₅ : Integrable f₅ P) :
    ∫ ω, c₀ * f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω ∂P =
      c₀ * ∫ ω, f₀ ω ∂P + c₁ * ∫ ω, f₁ ω ∂P + c₂ * ∫ ω, f₂ ω ∂P +
        c₃ * ∫ ω, f₃ ω ∂P + c₄ * ∫ ω, f₄ ω ∂P + c₅ * ∫ ω, f₅ ω ∂P := by
  have h01 : ∫ ω, c₀ * f₀ ω + c₁ * f₁ ω ∂P = c₀ * ∫ ω, f₀ ω ∂P + c₁ * ∫ ω, f₁ ω ∂P := by
    rw [integral_add (hf₀.const_mul c₀) (hf₁.const_mul c₁), integral_const_mul, integral_const_mul]
  have h23 : ∫ ω, c₂ * f₂ ω + c₃ * f₃ ω ∂P = c₂ * ∫ ω, f₂ ω ∂P + c₃ * ∫ ω, f₃ ω ∂P := by
    rw [integral_add (hf₂.const_mul c₂) (hf₃.const_mul c₃), integral_const_mul, integral_const_mul]
  have h45 : ∫ ω, c₄ * f₄ ω + c₅ * f₅ ω ∂P = c₄ * ∫ ω, f₄ ω ∂P + c₅ * ∫ ω, f₅ ω ∂P := by
    rw [integral_add (hf₄.const_mul c₄) (hf₅.const_mul c₅), integral_const_mul, integral_const_mul]
  have hg₀ : Integrable (fun ω ↦ c₀ * f₀ ω + c₁ * f₁ ω) P :=
    (hf₀.const_mul c₀).add (hf₁.const_mul c₁)
  have hg₁ : Integrable (fun ω ↦ c₂ * f₂ ω + c₃ * f₃ ω) P :=
    (hf₂.const_mul c₂).add (hf₃.const_mul c₃)
  have hg₂ : Integrable (fun ω ↦ c₄ * f₄ ω + c₅ * f₅ ω) P :=
    (hf₄.const_mul c₄).add (hf₅.const_mul c₅)
  calc ∫ ω, c₀ * f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + c₄ * f₄ ω + c₅ * f₅ ω ∂P
      = ∫ ω, ((c₀ * f₀ ω + c₁ * f₁ ω) + (c₂ * f₂ ω + c₃ * f₃ ω)) +
          (c₄ * f₄ ω + c₅ * f₅ ω) ∂P := by congr 1; ext ω; ring
    _ = (∫ ω, (c₀ * f₀ ω + c₁ * f₁ ω) + (c₂ * f₂ ω + c₃ * f₃ ω) ∂P) +
          ∫ ω, c₄ * f₄ ω + c₅ * f₅ ω ∂P := integral_add (hg₀.add hg₁) hg₂
    _ = _ := by rw [integral_add hg₀ hg₁, h01, h23, h45]; ring

/-- Shifted regression-coefficient and conditional-variance formulas for any `p > 0`. -/
theorem quadratic_harness_shift_coeffs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u)
    {p : ℝ} (hp : 0 < p) :
    ∃ η_p θ_p γ_p χ_p σ_p τ_p : ℝ,
      (χ_p = 0 ∨ χ_p = 1) ∧ 0 ≤ σ_p ∧ 0 ≤ τ_p ∧ (χ_p = 0 → τ_p = 1) ∧
      γ_p ≤ χ_p + 2 * √(σ_p * τ_p) ∧
      let τ_p' := τ_p + p * (γ_p - χ_p) + p ^ 2 * σ_p
      let χ_p' := χ_p - p * σ_p
      let γ_p' := γ_p + p * σ_p
      let θ_p' := θ_p + p * η_p
      (∀ r u : ℝ, p ≤ r → r < u → 0 < qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      (∀ r s u : ℝ, p ≤ r → r < s → s < u →
        A s r u = (u - s) * qhDenom τ_p' σ_p γ_p' χ_p' s u /
          ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
        B s r u = (s - r) * (u - s) * (γ_p' + χ_p') /
          ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
        C s r u = (s - r) * qhDenom τ_p' σ_p γ_p' χ_p' r s /
          ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
        D s r u = (s - r) * (u - s) * (η_p * u - θ_p') /
          ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
        E s r u = (s - r) * (u - s) * (θ_p' - η_p * r) /
          ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
        F s r u = (s - r) * (u - s) * χ_p' / qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      ∀ r s u : ℝ, p ≤ r → r < s → s < u →
        Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
          ((s - r) * (u - s) / qhDenom τ_p' σ_p γ_p' χ_p' r u) *
            qhQuadForm θ_p' η_p τ_p' σ_p (γ_p' - χ_p') χ_p'
              ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) := by
  have hflow := (quadratic_harness_qhdna_flow hQH hlin hreg).2.2.2 p hp
  have hu_shift : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      (qhRegElement A B C D E F (s + p) (r + p) (u + p)).u =
        ![(u - s) / (u - r), (s - r) / (u - r)] := by
    intro r s u _ _ _; simp [qhRegElement, add_sub_add_right_eq_sub]
  obtain ⟨α, hα, ρ, hρ, β, hβ, h₄, h₅, h₆, hx_eq⟩ := (isTwoWayFlow_qhdna_iff hu_shift).mp hflow
  let w : ℝ := if ρ = 0 then 1 else ρ⁻¹
  have hw_pos : 0 < w := by
    dsimp [w]; split_ifs with h0
    · exact zero_lt_one
    · exact inv_pos.mpr (hρ.1.lt_of_ne' h0)
  let χ_p : ℝ := w * ρ; let τ_p : ℝ := w * (1 - ρ); let σ_p : ℝ := w * α
  let γ_p : ℝ := w * (ρ - β); let θ_p : ℝ := w * h₅; let η_p : ℝ := w * (h₄ + h₅)
  let φ_p : ℝ := w * h₆
  have hχ_cases : χ_p = 0 ∨ χ_p = 1 := by
    dsimp [χ_p, w]; split_ifs with h0
    · exact Or.inl (by simp [h0])
    · exact Or.inr (inv_mul_cancel₀ h0)
  have hχ0_τ : χ_p = 0 → τ_p = 1 := by
    dsimp [χ_p, τ_p, w]; split_ifs with h0
    · intro _; simp [h0]
    · intro hc; exact absurd hc (inv_mul_cancel₀ h0 ▸ one_ne_zero)
  have hσ_nonneg : 0 ≤ σ_p := mul_nonneg hw_pos.le hα
  have hτ_nonneg : 0 ≤ τ_p := mul_nonneg hw_pos.le (sub_nonneg.mpr hρ.2)
  have hγ_le : γ_p ≤ χ_p + 2 * √(σ_p * τ_p) := by
    have hst : σ_p * τ_p = w ^ 2 * (α * (1 - ρ)) := by dsimp [σ_p, τ_p]; ring
    rw [hst, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw_pos.le]
    dsimp [γ_p, χ_p]; nlinarith [hw_pos, hβ]
  let τ_p' : ℝ := τ_p + p * (γ_p - χ_p) + p ^ 2 * σ_p
  let χ_p' : ℝ := χ_p - p * σ_p
  let γ_p' : ℝ := γ_p + p * σ_p
  let θ_p' : ℝ := θ_p + p * η_p
  have hw_add : w * (1 - ρ) + w * ρ = w := by ring
  have hden_eq : ∀ x y : ℝ,
      qhDenom τ_p' σ_p γ_p' χ_p' x y = w * qhFlowDenom α β ρ (x - p) (y - p) := by
    intro x y; rw [qhDenom_def, qhFlowDenom_def]
    dsimp only [τ_p', χ_p', γ_p', τ_p, χ_p, σ_p, γ_p]
    linear_combination (1 - x) * hw_add - hw_add
  have hden_pos : ∀ {r u : ℝ}, p ≤ r → r < u → 0 < qhDenom τ_p' σ_p γ_p' χ_p' r u := by
    intro r u hpr hru; rw [hden_eq]
    exact mul_pos hw_pos (qhFlowDenom_pos hα hρ hβ (sub_nonneg.mpr hpr) (sub_lt_sub_right hru p))
  have hraw : ∀ {r s u : ℝ}, p ≤ r → r < s → s < u →
      A s r u = (u - s) * qhDenom τ_p' σ_p γ_p' χ_p' s u /
        ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      B s r u = (s - r) * (u - s) * (γ_p' + χ_p') /
        ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      C s r u = (s - r) * qhDenom τ_p' σ_p γ_p' χ_p' r s /
        ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      D s r u = (s - r) * (u - s) * (η_p * u - θ_p') /
        ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      E s r u = (s - r) * (u - s) * (θ_p' - η_p * r) /
        ((u - r) * qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      F s r u = (s - r) * (u - s) * φ_p / qhDenom τ_p' σ_p γ_p' χ_p' r u := by
    intro r s u hpr hrs hsu
    have hf := hx_eq (r - p) (s - p) (u - p) (sub_nonneg.mpr hpr)
      (sub_lt_sub_right hrs p) (sub_lt_sub_right hsu p)
    simp only [sub_add_cancel] at hf
    have hc_ne := (qhFlowDenom_pos hα hρ hβ (sub_nonneg.mpr hpr)
      (sub_lt_sub_right (hrs.trans hsu) p)).ne'
    have hur_ne := (sub_pos.mpr (hrs.trans hsu)).ne'
    have h_coord := fun i : Fin 6 ↦ congrFun (congrArg QHDNA.x hf) i
    let d := qhFlowDenom α β ρ (r - p) (u - p)
    have h0 : A s r u = (u - s) * qhFlowDenom α β ρ (s - p) (u - p) / ((u - r) * d) := by
      have h := h_coord 0
      rw [qhRegElement_def, qhTwoWayFlow_def] at h
      simpa only [d, sub_sub_sub_cancel_right, Matrix.cons_val_zero] using h
    have h1 : B s r u = (s - r) * (u - s) * (2 * ρ - β) / ((u - r) * d) := by
      have h := h_coord 1
      rw [qhRegElement_def, qhTwoWayFlow_def] at h
      simpa only [d, sub_sub_sub_cancel_right, Matrix.cons_val_one, Matrix.cons_val_zero] using h
    have h2 : C s r u = (s - r) * qhFlowDenom α β ρ (r - p) (s - p) / ((u - r) * d) := by
      have h := h_coord 2
      rw [qhRegElement_def, qhTwoWayFlow_def] at h
      simpa only [d, sub_sub_sub_cancel_right, Matrix.cons_val, Fin.isValue] using h
    have h3 : D s r u = (u - s) * (s - r) * (h₄ * (u - p) - h₅ * (1 - (u - p))) /
        ((u - r) * d) := by
      have h := h_coord 3
      rw [qhRegElement_def, qhTwoWayFlow_def] at h
      simpa only [d, sub_sub_sub_cancel_right, Matrix.cons_val, Fin.isValue] using h
    have h4 : E s r u = (u - s) * (s - r) * (h₅ * (1 - (r - p)) - h₄ * (r - p)) /
        ((u - r) * d) := by
      have h := h_coord 4
      rw [qhRegElement_def, qhTwoWayFlow_def] at h
      simpa only [d, sub_sub_sub_cancel_right, Matrix.cons_val, Fin.isValue] using h
    have h5 : F s r u = (u - s) * (s - r) * h₆ / d := by
      have h := h_coord 5
      rw [qhRegElement_def, qhTwoWayFlow_def] at h
      simpa only [d, sub_sub_sub_cancel_right, Matrix.cons_val, Fin.isValue] using h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, hden_eq s u, hden_eq r u]; dsimp [d]; field_simp [hw_pos.ne', hc_ne, hur_ne]
    · rw [h1, hden_eq r u]; dsimp [d, γ_p', χ_p', γ_p, χ_p, σ_p]
      field_simp [hw_pos.ne', hc_ne, hur_ne]; ring
    · rw [h2, hden_eq r s, hden_eq r u]; dsimp [d]; field_simp [hw_pos.ne', hc_ne, hur_ne]
    · rw [h3, hden_eq r u]; dsimp [d, θ_p', η_p, θ_p]; field_simp [hw_pos.ne', hc_ne, hur_ne]; ring
    · rw [h4, hden_eq r u]; dsimp [d, θ_p', η_p, θ_p]; field_simp [hw_pos.ne', hc_ne, hur_ne]; ring
    · rw [h5, hden_eq r u]; dsimp [d, φ_p]; field_simp [hw_pos.ne', hc_ne]
  -- Determine `φ_p = χ_p'` via `main.tex:1594-1596` (`s = E[X_s²] = A r + B r + C u + F`).
  have hφ_eq : φ_p = χ_p' := by
    let r₀ : ℝ := p + 1; let s₀ : ℝ := p + 2; let u₀ : ℝ := p + 3
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
    have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith
    have hu₀ : 0 < u₀ := by dsimp [u₀]; linarith
    have hrs₀ : r₀ < s₀ := by dsimp [r₀, s₀]; linarith
    have hsu₀ : s₀ < u₀ := by dsimp [s₀, u₀]; linarith
    have hpr₀ : p ≤ r₀ := by dsimp [r₀]; linarith
    have hint_eq := integral_congr_ae (hreg r₀ s₀ u₀ hr₀ hrs₀ hsu₀)
    rw [integral_condExp (pastFutureSigma_le (r := r₀) hQH.1.1 hu₀.le)] at hint_eq
    have hss : ∫ ω, X s₀ ω ^ 2 ∂P = s₀ := by
      simpa [sq] using hQH.2.2.2.1 s₀ s₀ hs₀.le hs₀.le
    have hrr : ∫ ω, X r₀ ω ^ 2 ∂P = r₀ := by
      simpa [sq] using hQH.2.2.2.1 r₀ r₀ hr₀.le hr₀.le
    have hru₀ : ∫ ω, X r₀ ω * X u₀ ω ∂P = r₀ := by
      rw [hQH.2.2.2.1 r₀ u₀ hr₀.le hu₀.le, min_eq_left (hrs₀.trans hsu₀).le]
    have huu : ∫ ω, X u₀ ω ^ 2 ∂P = u₀ := by
      simpa [sq] using hQH.2.2.2.1 u₀ u₀ hu₀.le hu₀.le
    have hrhs : ∫ ω, A s₀ r₀ u₀ * X r₀ ω ^ 2 + B s₀ r₀ u₀ * (X r₀ ω * X u₀ ω) +
        C s₀ r₀ u₀ * X u₀ ω ^ 2 + D s₀ r₀ u₀ * X r₀ ω + E s₀ r₀ u₀ * X u₀ ω +
          F s₀ r₀ u₀ * 1 ∂P =
        A s₀ r₀ u₀ * r₀ + B s₀ r₀ u₀ * r₀ + C s₀ r₀ u₀ * u₀ + F s₀ r₀ u₀ := by
      rw [integral_lin₆ P (A s₀ r₀ u₀) (B s₀ r₀ u₀) (C s₀ r₀ u₀) (D s₀ r₀ u₀) (E s₀ r₀ u₀)
        (F s₀ r₀ u₀) (hQH.2.1 r₀ hr₀.le).integrable_sq
        (integrable_mul_of_memLp_two (hQH.2.1 r₀ hr₀.le) (hQH.2.1 u₀ hu₀.le))
        (hQH.2.1 u₀ hu₀.le).integrable_sq (hQH.1.2.1 r₀ hr₀.le) (hQH.1.2.1 u₀ hu₀.le)
        (integrable_const 1)]
      simp only [hrr, hru₀, huu, hQH.2.2.1 r₀ hr₀.le, hQH.2.2.1 u₀ hu₀.le, integral_const,
        probReal_univ, one_smul, mul_one, mul_zero, add_zero]
    simp only [mul_one] at hrhs
    rw [hss, hrhs] at hint_eq
    obtain ⟨hA₀, hB₀, hC₀, _, _, hF₀⟩ := hraw hpr₀ hrs₀ hsu₀
    have hd_ne := (hden_pos hpr₀ (hrs₀.trans hsu₀)).ne'
    have hur₀_ne : u₀ - r₀ ≠ 0 := (sub_pos.mpr (hrs₀.trans hsu₀)).ne'
    have hpoly : (u₀ - r₀) * (s₀ - r₀) * (u₀ - s₀) * (φ_p - χ_p') = 0 := by
      have hmul : s₀ * ((u₀ - r₀) * qhDenom τ_p' σ_p γ_p' χ_p' r₀ u₀) =
          (A s₀ r₀ u₀ * r₀ + B s₀ r₀ u₀ * r₀ + C s₀ r₀ u₀ * u₀ + F s₀ r₀ u₀) *
            ((u₀ - r₀) * qhDenom τ_p' σ_p γ_p' χ_p' r₀ u₀) := by rw [← hint_eq]
      rw [hA₀, hB₀, hC₀, hF₀] at hmul
      field_simp [hd_ne, hur₀_ne] at hmul
      simp only [qhDenom_def] at hmul
      linarith
    have hfac : (u₀ - r₀) * (s₀ - r₀) * (u₀ - s₀) ≠ 0 := by dsimp [r₀, s₀, u₀]; norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hfac)
  refine ⟨η_p, θ_p, γ_p, χ_p, σ_p, τ_p, hχ_cases, hσ_nonneg, hτ_nonneg, hχ0_τ, hγ_le,
    fun r u hpr hru ↦ hden_pos hpr hru, fun r s u hpr hrs hsu ↦ ?_, fun r s u hpr hrs hsu ↦ ?_⟩
  · obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hraw hpr hrs hsu
    rw [hφ_eq] at hF
    exact ⟨hA, hB, hC, hD, hE, hF⟩
  · have hr0 : 0 < r := hp.trans_le hpr
    have hs0 : 0 ≤ s := (hr0.trans hrs).le; have hu0 : 0 ≤ u := (hr0.trans (hrs.trans hsu)).le
    obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hraw hpr hrs hsu
    rw [hφ_eq] at hF
    have hcv := condVar_ae_eq_condExp_sq_sub_sq_condExp
      (pastFutureSigma_le (r := r) hQH.1.1 hu0) (hQH.2.1 s hs0)
    filter_upwards [hcv, hreg r s u hr0 hrs hsu, hQH.1.2.2 r s u hr0.le hrs hsu] with ω hv h2 h1
    change P[X s ^ 2 | pastFutureSigma X r u] ω = _ at h2
    rw [hv, Pi.sub_apply, Pi.pow_apply, h2, h1, hA, hB, hC, hD, hE, hF]
    exact condVar_formula_of_coeffs (sub_pos.mpr (hrs.trans hsu)).ne'
      (hden_pos hpr (hrs.trans hsu)).ne'

/-- For every `p > 0`, there exist shifted parameters `(η_p, θ_p, γ_p, χ_p, σ_p, τ_p)` with
`χ_p ∈ {0, 1}`, `σ_p ≥ 0`, `τ_p ≥ 0`, `χ_p = 0 → τ_p = 1`, and `γ_p ≤ χ_p + 2 √(σ_p τ_p)` such
that the shifted conditional-variance formula holds for all `p < r < s < u`. -/
theorem quadratic_harness_lemma_p {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {p : ℝ} (hp : 0 < p) :
    ∃ η_p θ_p γ_p χ_p σ_p τ_p : ℝ,
      (χ_p = 0 ∨ χ_p = 1) ∧ 0 ≤ σ_p ∧ 0 ≤ τ_p ∧ (χ_p = 0 → τ_p = 1) ∧
      γ_p ≤ χ_p + 2 * √(σ_p * τ_p) ∧
      let τ_p' := τ_p + p * (γ_p - χ_p) + p ^ 2 * σ_p
      let χ_p' := χ_p - p * σ_p
      let γ_p' := γ_p + p * σ_p
      let θ_p' := θ_p + p * η_p
      (∀ r u : ℝ, p < r → r < u → 0 < qhDenom τ_p' σ_p γ_p' χ_p' r u) ∧
      ∀ r s u : ℝ, p < r → r < s → s < u →
        Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
          ((s - r) * (u - s) / qhDenom τ_p' σ_p γ_p' χ_p' r u) *
            qhQuadForm θ_p' η_p τ_p' σ_p (γ_p' - χ_p') χ_p'
              ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) := by
  have hex : ∀ s r u : ℝ, ∃ A B C D E F : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A * X r ω ^ 2 + B * (X r ω * X u ω) + C * X u ω ^ 2 +
          D * X r ω + E * X u ω + F := fun s r u ↦ by
    by_cases h : 0 < r ∧ r < s ∧ s < u
    · obtain ⟨A, B, C, D, E, F, hq⟩ := hQH.2.2.2.2 r s u h.1.le h.2.1 h.2.2
      exact ⟨A, B, C, D, E, F, fun _ _ _ ↦ hq⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun hr hrs hsu ↦ absurd ⟨hr, hrs, hsu⟩ h⟩
  choose A B C D E F hreg using hex
  obtain ⟨η_p, θ_p, γ_p, χ_p, σ_p, τ_p, hχ, hσ, hτ, hχ0, hγ, hden, _, hcv⟩ :=
    quadratic_harness_shift_coeffs hQH hlin
      (fun r s u hr hrs hsu ↦ hreg s r u hr hrs hsu) hp
  exact ⟨η_p, θ_p, γ_p, χ_p, σ_p, τ_p, hχ, hσ, hτ, hχ0, hγ,
    fun r u hpr hru ↦ hden r u hpr.le hru, fun r s u hpr hrs hsu ↦ hcv r s u hpr.le hrs hsu⟩

end LemmaP

end Papers.arxiv_2007_03082
