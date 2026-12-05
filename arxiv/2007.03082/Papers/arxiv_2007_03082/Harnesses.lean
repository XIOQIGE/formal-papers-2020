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

public import Papers.arxiv_2007_03082.CondRegressions
public import Papers.arxiv_2007_03082.OneWayFlows

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Harnesses with Quadratic Regressions and Positive-Time Affine Flows

Formalization of Remark 2.5 (`main.tex:403-409`) and Proposition 4.1 (`main.tex:1115-1223`)
of Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`):

1. **Positive-time non-extendable affine flow (Remark 2.5)**:
   `affine_flow_pos_not_extendable` shows that on `0 < s < t`, the family
   `(ξ s t, u s t) = (t / s, ((t - s) / s) • b)` satisfies invertibility, the affine cocycle laws,
   and rate-invariance, yet cannot coincide with any global `[0, ∞)` solution coming from
   `existsUnique_of_affine_flow` (`OneWayFlows`).
2. **Shift-flow reduction for quadratic-regression harnesses (Eq. (4.9))**:
   `harness_quadratic_regression_shift` uses the harness martingale theorem
   `IsHarness.condExp_pastSigma_ae_eq_self` (Eq. (4.6)), conditional-expectation pull-out
   and tower calculus from `CondRegressions`, and `aeLinearIndep₃_eq` to show that for every
   `p > 0`, the `p`-shifted coefficients form an affine one-way flow, giving parameters
   `a_p ≥ 0`, `b_p`, `c_p` on `p ≤ s < t`.
3. **Dichotomy and classification (Proposition 4.1, Eqs. (4.4)--(4.5), (4.10)--(4.11))**:
   `harness_quadratic_regression_dichotomy` derives the global Case A (Eq. (4.4)) versus
   Case B (Eq. (4.5)) dichotomy from Eq. (4.10), leading to the two classification theorems
   `harness_quadratic_regression_bounded` and `harness_quadratic_regression_unbounded`, together
   with the `s = 0` extension `condExp_sq_pastSigma_zero_of_isHarness`.

## Main declarations

- `affine_flow_pos_not_extendable`
- `harness_quadratic_regression_shift`
- `harness_quadratic_regression_dichotomy`
- `harness_quadratic_regression_bounded`
- `harness_quadratic_regression_unbounded`
- `condExp_sq_pastSigma_zero_of_isHarness`

## Source correspondence

- `main.tex`:
  - Remark 2.5 (`main.tex:403-409`): `affine_flow_pos_not_extendable`
  - Proposition 4.1 (`main.tex:1115-1223`): `harness_quadratic_regression_shift` (Eq. (4.9)),
    `harness_quadratic_regression_dichotomy` (Eqs. (4.10)--(4.11)),
    `harness_quadratic_regression_bounded` (Eq. (4.4)),
    `harness_quadratic_regression_unbounded` (Eq. (4.5)), and
    `condExp_sq_pastSigma_zero_of_isHarness` (Eq. (4.4) at `s = 0`)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-! ### 1. Remark on positive-time affine flows -/

section PositiveTimeFlow

/-- For any real vector space `V` and vector `b : V`, the positive-time affine family
`ξ s t = t / s`, `u s t = ((t - s) / s) • b` (`0 < s < t`) satisfies `ξ s t ≠ 0`, the affine
cocycle laws on `0 < s < t < r`, and rate-invariance on `0 < s < t₁, t₂`, yet does not coincide
on `0 < s < t` with any `((1 + α * t) / (1 + α * s), ((t - s) / (1 + α * s)) • a)` (`0 ≤ α`). -/
theorem affine_flow_pos_not_extendable {V : Type*} [AddCommGroup V] [Module ℝ V] (b : V) :
    let ξ : ℝ → ℝ → ℝ := fun s t ↦ t / s
    let u : ℝ → ℝ → V := fun s t ↦ ((t - s) / s) • b
    (∀ s t : ℝ, 0 < s → s < t → ξ s t ≠ 0) ∧
    (∀ s t r : ℝ, 0 < s → s < t → t < r →
      ξ t r * ξ s t = ξ s r ∧ ξ t r • u s t + u t r = u s r) ∧
    (∀ s t₁ t₂ : ℝ, 0 < s → s < t₁ → s < t₂ →
      (t₁ - s)⁻¹ * (ξ s t₁ - 1) = (t₂ - s)⁻¹ * (ξ s t₂ - 1) ∧
      (t₁ - s)⁻¹ • u s t₁ = (t₂ - s)⁻¹ • u s t₂) ∧
    ¬ ∃ (α : ℝ) (a : V), 0 ≤ α ∧ ∀ s t : ℝ, 0 < s → s < t →
      ξ s t = (1 + α * t) / (1 + α * s) ∧ u s t = ((t - s) / (1 + α * s)) • a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hs hst
    exact div_ne_zero (hs.trans hst).ne' hs.ne'
  · intro s t r hs hst htr
    have ht : t ≠ 0 := (hs.trans hst).ne'
    refine ⟨?_, ?_⟩
    · field_simp [hs.ne', ht]
    · rw [smul_smul, ← add_smul]
      congr 1
      field_simp [hs.ne', ht]
      ring
  · intro s t₁ t₂ hs ht₁ ht₂
    have hrat : ∀ t : ℝ, s < t → (t - s)⁻¹ * (t / s - 1) = s⁻¹ := fun t ht ↦ by
      field_simp [hs.ne', (sub_pos.mpr ht).ne']
    have hurat : ∀ t : ℝ, s < t → (t - s)⁻¹ • (((t - s) / s) • b) = s⁻¹ • b := fun t ht ↦ by
      rw [smul_smul]; congr 1; field_simp [hs.ne', (sub_pos.mpr ht).ne']
    exact ⟨(hrat t₁ ht₁).trans (hrat t₂ ht₂).symm, (hurat t₁ ht₁).trans (hurat t₂ ht₂).symm⟩
  · rintro ⟨α, a, hα, h⟩
    have h12 : (2 / 1 : ℝ) = (1 + α * 2) / (1 + α * 1) := by
      simpa using (h 1 2 zero_lt_one one_lt_two).1
    have hden : 1 + α * 1 ≠ 0 := by linarith
    have hmul : (2 / 1 : ℝ) * (1 + α * 1) = 1 + α * 2 := by
      rw [h12, div_mul_cancel₀ _ hden]
    linarith

end PositiveTimeFlow

/-! ### 2. Quadratic regressions for harnesses -/

section QuadraticHarnessRegressions

private lemma quad_reg_cocycle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hsq : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ^ 2 ∂P = t)
    (hlin : ∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1])
    {a b c : ℝ → ℝ → ℝ}
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s)
    {s t u : ℝ} (hs : 0 < s) (hst : s < t) (htu : t < u) :
    a u t * a t s = a u s ∧
    a u t * b t s + b u t = b u s ∧
    a u t * c t s + c u t = c u s := by
  have ht : 0 < t := hs.trans hst
  have hu : 0 < u := ht.trans htu
  have hm_s : pastSigma X s ≤ ‹MeasurableSpace Ω› := pastSigma_le hH.1 s
  have htower : P[fun ω ↦ X u ω ^ 2 | pastSigma X s] =ᵐ[P]
      P[P[fun ω ↦ X u ω ^ 2 | pastSigma X t] | pastSigma X s] :=
    (condExp_pastSigma_tower hH.1 hst.le _).symm
  have hce_lin :
      P[P[fun ω ↦ X u ω ^ 2 | pastSigma X t] | pastSigma X s] =ᵐ[P]
        P[fun ω ↦ (a u t * X t ω ^ 2 + b u t * X t ω) + c u t | pastSigma X s] :=
    condExp_congr_ae <| by
      filter_upwards [hreg t u ht htu] with ω hω
      simpa [add_assoc] using hω
  have h1 : Integrable (fun ω ↦ a u t * X t ω ^ 2) P :=
    ((hL2 t ht.le).integrable_sq).const_mul _
  have h2 : Integrable (fun ω ↦ b u t * X t ω) P := (hH.2.1 t ht.le).const_mul _
  have h3 : Integrable (fun _ : Ω ↦ c u t) P := integrable_const _
  have hadd1 :
      P[fun ω ↦ (a u t * X t ω ^ 2 + b u t * X t ω) + c u t | pastSigma X s] =ᵐ[P]
        P[fun ω ↦ a u t * X t ω ^ 2 + b u t * X t ω | pastSigma X s] +
          P[fun _ ↦ c u t | pastSigma X s] :=
    condExp_add (h1.add h2) h3 (pastSigma X s)
  have hadd2 :
      P[fun ω ↦ a u t * X t ω ^ 2 + b u t * X t ω | pastSigma X s] =ᵐ[P]
        P[fun ω ↦ a u t * X t ω ^ 2 | pastSigma X s] +
          P[fun ω ↦ b u t * X t ω | pastSigma X s] :=
    condExp_add h1 h2 (pastSigma X s)
  have hsmul1 : P[fun ω ↦ a u t * X t ω ^ 2 | pastSigma X s] =ᵐ[P]
      a u t • P[fun ω ↦ X t ω ^ 2 | pastSigma X s] :=
    condExp_smul (a u t) (fun ω ↦ X t ω ^ 2) (pastSigma X s)
  have hsmul2 : P[fun ω ↦ b u t * X t ω | pastSigma X s] =ᵐ[P]
      b u t • P[X t | pastSigma X s] :=
    condExp_smul (b u t) (X t) (pastSigma X s)
  have hmart : P[X t | pastSigma X s] =ᵐ[P] X s :=
    hH.condExp_pastSigma_ae_eq_self hL2 hsq hs.le hst.le
  have hconst : P[fun _ : Ω ↦ c u t | pastSigma X s] = fun _ ↦ c u t :=
    condExp_const hm_s (c u t)
  have heq :
      (fun ω ↦ (a u t * a t s) * X s ω ^ 2 +
        (a u t * b t s + b u t) * X s ω +
        (a u t * c t s + c u t) * 1) =ᵐ[P]
      (fun ω ↦ a u s * X s ω ^ 2 + b u s * X s ω + c u s * 1) := by
    filter_upwards [htower, hce_lin, hadd1, hadd2, hsmul1, hsmul2, hmart, hreg s t hs hst,
      hreg s u hs (hst.trans htu)] with ω htw hcl ha1 ha2 hs1 hs2 hm hst_ae hsu_ae
    have hL : P[fun ω ↦ X u ω ^ 2 | pastSigma X s] ω =
        a u t * (a t s * X s ω ^ 2 + b t s * X s ω + c t s) + b u t * X s ω + c u t := by
      rw [htw, hcl, ha1]
      simp only [Pi.add_apply, hconst]
      rw [ha2]
      simp only [Pi.add_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul, hst_ae, hm]
    rw [hsu_ae] at hL
    linarith
  exact aeLinearIndep₃_eq (hlin s hs) heq

private lemma quad_reg_rate_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hsq : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ^ 2 ∂P = t)
    (hlin : ∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1])
    {a b c : ℝ → ℝ → ℝ}
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s)
    {s t u : ℝ} (hs : 0 < s) (hst : s < t) (htu : t < u) :
    (t - s)⁻¹ * (a t s - 1) = (u - s)⁻¹ * (a u s - 1) ∧
    (t - s)⁻¹ * b t s = (u - s)⁻¹ * b u s ∧
    (t - s)⁻¹ * c t s = (u - s)⁻¹ * c u s := by
  have ht : 0 < t := hs.trans hst
  have hu : 0 < u := ht.trans htu
  have hsu : s < u := hst.trans htu
  have htL2 := hL2 t ht.le
  have huL2 := hL2 u hu.le
  have hsL2 := hL2 s hs.le
  -- Way 1: tower through `pastSigma X t` and martingale property `P[X u | F_t] =ᵐ X t`.
  have hway1 : P[fun ω ↦ X t ω * X u ω | pastSigma X s] =ᵐ[P]
      fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s := by
    have htower : P[fun ω ↦ X t ω * X u ω | pastSigma X s] =ᵐ[P]
        P[P[fun ω ↦ X t ω * X u ω | pastSigma X t] | pastSigma X s] :=
      (condExp_pastSigma_tower hH.1 hst.le _).symm
    have hpull : P[fun ω ↦ X t ω * X u ω | pastSigma X t] =ᵐ[P]
        fun ω ↦ X t ω * P[X u | pastSigma X t] ω :=
      condExp_mul_pastSigma_pullOut t
        (measurable_eval_pastSigma X ht.le le_rfl).stronglyMeasurable.aestronglyMeasurable
        htL2 huL2
    have hmart : P[X u | pastSigma X t] =ᵐ[P] X t :=
      hH.condExp_pastSigma_ae_eq_self hL2 hsq ht.le htu.le
    have hinner : P[fun ω ↦ X t ω * X u ω | pastSigma X t] =ᵐ[P] fun ω ↦ X t ω ^ 2 := by
      filter_upwards [hpull, hmart] with ω hp hm
      rw [hp, hm, sq]
    exact htower.trans ((condExp_congr_ae hinner).trans (hreg s t hs hst))
  -- Way 2: pull-out through `pastFutureSigma X s u` and harness property.
  have hXu_meas : AEStronglyMeasurable[pastFutureSigma X s u] (X u) P :=
    (measurable_eval_pastFutureSigma X (Or.inr le_rfl)).stronglyMeasurable.aestronglyMeasurable
  have hright : P[fun ω ↦ P[X t | pastFutureSigma X s u] ω * X u ω | pastSigma X s] =ᵐ[P]
      P[fun ω ↦ X t ω * X u ω | pastSigma X s] :=
    condExp_mul_pastSigma_pastFutureSigma_right_pullOut hH.1 le_rfl hu.le hXu_meas htL2 huL2
  let α : ℝ := (u - t) / (u - s)
  let β : ℝ := (t - s) / (u - s)
  have hhar : (fun ω ↦ P[X t | pastFutureSigma X s u] ω * X u ω) =ᵐ[P]
      fun ω ↦ α * (X s ω * X u ω) + β * X u ω ^ 2 := by
    filter_upwards [hH.2.2 s t u hs.le hst htu] with ω hω
    rw [hω]
    dsimp [α, β]
    ring
  have hsu_int : Integrable (fun ω ↦ α * (X s ω * X u ω)) P :=
    (integrable_mul_of_memLp_two hsL2 huL2).const_mul α
  have hu2_int : Integrable (fun ω ↦ β * X u ω ^ 2) P := huL2.integrable_sq.const_mul β
  have hadd : P[fun ω ↦ α * (X s ω * X u ω) + β * X u ω ^ 2 | pastSigma X s] =ᵐ[P]
      P[fun ω ↦ α * (X s ω * X u ω) | pastSigma X s] +
        P[fun ω ↦ β * X u ω ^ 2 | pastSigma X s] :=
    condExp_add hsu_int hu2_int (pastSigma X s)
  have hsm1 : P[fun ω ↦ α * (X s ω * X u ω) | pastSigma X s] =ᵐ[P]
      α • P[fun ω ↦ X s ω * X u ω | pastSigma X s] :=
    condExp_smul α _ (pastSigma X s)
  have hsm2 : P[fun ω ↦ β * X u ω ^ 2 | pastSigma X s] =ᵐ[P]
      β • P[fun ω ↦ X u ω ^ 2 | pastSigma X s] :=
    condExp_smul β _ (pastSigma X s)
  have hpull_s : P[fun ω ↦ X s ω * X u ω | pastSigma X s] =ᵐ[P]
      fun ω ↦ X s ω * P[X u | pastSigma X s] ω :=
    condExp_mul_pastSigma_pullOut s
      (measurable_eval_pastSigma X hs.le le_rfl).stronglyMeasurable.aestronglyMeasurable
      hsL2 huL2
  have hmart_s : P[X u | pastSigma X s] =ᵐ[P] X s :=
    hH.condExp_pastSigma_ae_eq_self hL2 hsq hs.le hsu.le
  have hcmp :
      (fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s * 1) =ᵐ[P]
      (fun ω ↦ (α + β * a u s) * X s ω ^ 2 + (β * b u s) * X s ω + (β * c u s) * 1) := by
    filter_upwards [hway1, hright, condExp_congr_ae hhar, hadd, hsm1, hsm2, hpull_s, hmart_s,
      hreg s u hs hsu] with ω hw1 hr hhc ha hs1 hs2 hps hms hsu_ae
    have hL : a t s * X s ω ^ 2 + b t s * X s ω + c t s =
        α * X s ω ^ 2 + β * (a u s * X s ω ^ 2 + b u s * X s ω + c u s) := by
      rw [← hw1, ← hr, hhc, ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul,
        Pi.smul_apply, smul_eq_mul, hps, hms, hsu_ae]
      ring
    linarith
  obtain ⟨ha_eq, hb_eq, hc_eq⟩ := aeLinearIndep₃_eq (hlin s hs) hcmp
  have hts_ne : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  have hus_ne : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hus_ne]; ring
  refine ⟨?_, ?_, ?_⟩
  · have ha' : a t s - 1 = β * (a u s - 1) := by linarith
    rw [ha']
    dsimp [β]
    field_simp [hts_ne, hus_ne]
  · rw [hb_eq]
    dsimp [β]
    field_simp [hts_ne, hus_ne]
  · rw [hc_eq]
    dsimp [β]
    field_simp [hts_ne, hus_ne]

/-- For any fixed `p > 0`, shifting the quadratic-regression coefficients `(a, b, c)` of a
square-integrable harness by `p` yields an affine one-way flow on `[0, ∞)` and hence parameters
`a_p ≥ 0`, `b_p`, `c_p` representing `(a t s, b t s, c t s)` for all `p ≤ s < t`. -/
theorem harness_quadratic_regression_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hsq : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ^ 2 ∂P = t)
    (hlin : ∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1])
    {a b c : ℝ → ℝ → ℝ}
    (ha_ne : ∀ s t : ℝ, 0 < s → s < t → a t s ≠ 0)
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s)
    {p : ℝ} (hp : 0 < p) :
    ∃ a_p b_p c_p : ℝ, 0 ≤ a_p ∧ ∀ s t : ℝ, p ≤ s → s < t →
      a t s = (1 + a_p * (t - p)) / (1 + a_p * (s - p)) ∧
      b t s = (t - s) * b_p / (1 + a_p * (s - p)) ∧
      c t s = (t - s) * c_p / (1 + a_p * (s - p)) := by
  let ξ : ℝ → ℝ → ℝ := fun s t ↦ a (t + p) (s + p)
  let u : ℝ → ℝ → ℝ × ℝ := fun s t ↦ (b (t + p) (s + p), c (t + p) (s + p))
  have hξ : ∀ s t : ℝ, 0 ≤ s → s < t → ξ s t ≠ 0 := fun s t hs hst ↦
    ha_ne (s + p) (t + p) (by linarith) (by linarith)
  have hcoc : ∀ s t r : ℝ, 0 ≤ s → s < t → t < r →
      ξ t r * ξ s t = ξ s r ∧ ξ t r • u s t + u t r = u s r := by
    intro s t r hs hst htr
    obtain ⟨h1, h2, h3⟩ := quad_reg_cocycle hH hL2 hsq hlin hreg
      (s := s + p) (t := t + p) (u := r + p) (by linarith) (by linarith) (by linarith)
    exact ⟨h1, Prod.ext h2 h3⟩
  have hrate_lt : ∀ s t r : ℝ, 0 ≤ s → s < t → t < r →
      (t - s)⁻¹ * (ξ s t - 1) = (r - s)⁻¹ * (ξ s r - 1) ∧
      (t - s)⁻¹ • u s t = (r - s)⁻¹ • u s r := by
    intro s t r hs hst htr
    obtain ⟨h1, h2, h3⟩ := quad_reg_rate_lt hH hL2 hsq hlin hreg
      (s := s + p) (t := t + p) (u := r + p) (by linarith) (by linarith) (by linarith)
    have heq1 : (t + p) - (s + p) = t - s := by ring
    have heq2 : (r + p) - (s + p) = r - s := by ring
    rw [heq1, heq2] at h1 h2 h3
    exact ⟨h1, Prod.ext h2 h3⟩
  have hrate : ∀ s t₁ t₂ : ℝ, 0 ≤ s → s < t₁ → s < t₂ →
      (t₁ - s)⁻¹ * (ξ s t₁ - 1) = (t₂ - s)⁻¹ * (ξ s t₂ - 1) ∧
      (t₁ - s)⁻¹ • u s t₁ = (t₂ - s)⁻¹ • u s t₂ := by
    intro s t₁ t₂ hs ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · exact hrate_lt s t₁ t₂ hs ht₁ h12
    · exact ⟨rfl, rfl⟩
    · have h := hrate_lt s t₂ t₁ hs ht₂ h21
      exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨⟨a_p, b_p, c_p⟩, ⟨ha_p, hform⟩, -⟩ :=
    existsUnique_of_affine_flow hξ hcoc hrate
  refine ⟨a_p, b_p, c_p, ha_p, fun s t hps hst ↦ ?_⟩
  obtain ⟨ha_eq, hu_eq⟩ := hform (s - p) (t - p) (sub_nonneg.mpr hps) (sub_lt_sub_right hst p)
  simp only [ξ, u, sub_add_cancel, sub_sub_sub_cancel_right, Prod.smul_mk, smul_eq_mul,
    Prod.mk.injEq] at ha_eq hu_eq
  exact ⟨ha_eq, by rw [hu_eq.1]; ring, by rw [hu_eq.2]; ring⟩

private lemma expected_sq_relation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t)
    {a b c : ℝ → ℝ → ℝ}
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    t = a t s * s + c t s := by
  have ht : 0 ≤ t := (hs.trans hst).le
  have h1 : Integrable (fun ω ↦ a t s * X s ω ^ 2) P :=
    ((hL2 s hs.le).integrable_sq).const_mul _
  have h2 : Integrable (fun ω ↦ b t s * X s ω) P := (hH.2.1 s hs.le).const_mul _
  have h3 : Integrable (fun _ : Ω ↦ c t s) P := integrable_const _
  have h12 : Integrable (fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω) P := h1.add h2
  have hLHS : ∫ ω, P[fun ω ↦ X t ω ^ 2 | pastSigma X s] ω ∂P = t := by
    rw [integral_condExp (pastSigma_le hH.1 s)]
    simpa [sq, min_self] using hcov t t ht ht
  have hRHS : ∫ ω, P[fun ω ↦ X t ω ^ 2 | pastSigma X s] ω ∂P = a t s * s + c t s := by
    rw [integral_congr_ae (hreg s t hs hst), integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const,
      show ∫ ω, X s ω ^ 2 ∂P = s by simpa [sq, min_self] using hcov s s hs.le hs.le,
      hmean s hs.le]
    simp
  exact hLHS.symm.trans hRHS

/-- Dichotomy for quadratic-regression harnesses: under the hypotheses for quadratic past
regressions, either there exist `β : ℝ` and `α ≥ 0` giving `(1 + t * α) / (1 + s * α)`,
`(t - s) * β / (1 + s * α)`, and `(t - s) / (1 + s * α)` for all `0 < s < t`, or there exists
`β : ℝ` giving `t / s`, `(t - s) * β / s`, and `0` for all `0 < s < t`. -/
theorem harness_quadratic_regression_dichotomy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t)
    (hlin : ∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1])
    {a b c : ℝ → ℝ → ℝ}
    (ha_ne : ∀ s t : ℝ, 0 < s → s < t → a t s ≠ 0)
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s) :
    (∃ (β : ℝ) (α : ℝ), 0 ≤ α ∧ ∀ s t : ℝ, 0 < s → s < t →
      a t s = (1 + t * α) / (1 + s * α) ∧
      b t s = (t - s) * β / (1 + s * α) ∧
      c t s = (t - s) / (1 + s * α)) ∨
    (∃ β : ℝ, ∀ s t : ℝ, 0 < s → s < t →
      a t s = t / s ∧ b t s = (t - s) * β / s ∧ c t s = 0) := by
  have hsq : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ^ 2 ∂P = t := fun t ht ↦ by
    simpa [sq, min_self] using hcov t t ht ht
  choose ap bp cp hap_nonneg hrepr using
    fun p (hp : 0 < p) ↦ harness_quadratic_regression_shift hH hL2 hsq hlin ha_ne hreg hp
  have hP1_id : ∀ {p : ℝ} (hp : 0 < p) {s t : ℝ}, p ≤ s → s < t →
      (t - s * a t s) / (t - s) = (1 - p * ap p hp) / (1 + ap p hp * (s - p)) := by
    intro p hp s t hps hst
    have hden : 1 + ap p hp * (s - p) ≠ 0 := by
      have : 0 ≤ ap p hp * (s - p) := mul_nonneg (hap_nonneg p hp) (sub_nonneg.mpr hps)
      linarith
    have hts : t - s ≠ 0 := (sub_pos.mpr hst).ne'
    rw [(hrepr p hp s t hps hst).1]
    field_simp [hden, hts]
    ring
  have hP1_eq : ∀ {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {s : ℝ}, max p q ≤ s →
      (1 - p * ap p hp) / (1 + ap p hp * (s - p)) =
        (1 - q * ap q hq) / (1 + ap q hq * (s - q)) := by
    intro p q hp hq s hs
    have hps : p ≤ s := (le_max_left p q).trans hs
    have hqs : q ≤ s := (le_max_right p q).trans hs
    exact (hP1_id hp hps (lt_add_one s)).symm.trans (hP1_id hq hqs (lt_add_one s))
  by_cases hcaseB : ∃ p : ℝ, ∃ hp : 0 < p, p * ap p hp = 1
  · -- Case B: `p * ap p hp = 1` for all `p > 0`.
    right
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hcaseB
    have hall_one : ∀ (q : ℝ) (hq : 0 < q), q * ap q hq = 1 := by
      intro q hq
      let s : ℝ := max p₀ q
      have hden_q : 1 + ap q hq * (s - q) ≠ 0 := by
        have : 0 ≤ ap q hq * (s - q) :=
          mul_nonneg (hap_nonneg q hq) (sub_nonneg.mpr (le_max_right p₀ q))
        linarith
      have h0 := hP1_eq hp₀ hq (s := s) le_rfl
      rw [hp₀_eq, sub_self, zero_div, eq_comm, div_eq_zero_iff] at h0
      rcases h0 with hnum | hden0
      · linarith
      · exact absurd hden0 hden_q
    have hpb_const : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q), p * bp p hp = q * bp q hq := by
      intro p q hp hq
      let s : ℝ := max p q
      let t : ℝ := s + 1
      have hb1 := (hrepr p hp s t (le_max_left p q) (lt_add_one s)).2.1
      have hb2 := (hrepr q hq s t (le_max_right p q) (lt_add_one s)).2.1
      have hap_eq : ap p hp = 1 / p := eq_one_div_of_mul_eq_one_right (hall_one p hp)
      have haq_eq : ap q hq = 1 / q := eq_one_div_of_mul_eq_one_right (hall_one q hq)
      have hs_pos : 0 < s := lt_of_lt_of_le hp (le_max_left p q)
      have hcomb : (t - s) * bp p hp / (1 + ap p hp * (s - p)) =
          (t - s) * bp q hq / (1 + ap q hq * (s - q)) := hb1.symm.trans hb2
      rw [hap_eq, haq_eq] at hcomb
      have hts : t - s = 1 := by dsimp [t]; ring
      have hdp : 1 + (1 / p) * (s - p) = s / p := by field_simp [hp.ne']; ring
      have hdq : 1 + (1 / q) * (s - q) = s / q := by field_simp [hq.ne']; ring
      rw [hts, one_mul, one_mul, hdp, hdq] at hcomb
      have heq_div : p * bp p hp / s = q * bp q hq / s := by
        simpa [div_div_eq_mul_div, mul_comm] using hcomb
      exact (div_left_inj₀ hs_pos.ne').mp heq_div
    refine ⟨bp 1 zero_lt_one, fun s t hs hst ↦ ?_⟩
    have ha_s : ap s hs = 1 / s := eq_one_div_of_mul_eq_one_right (hall_one s hs)
    have hb_s : s * bp s hs = bp 1 zero_lt_one := by
      simpa using hpb_const s 1 hs zero_lt_one
    obtain ⟨ha_ts, hb_ts, _⟩ := hrepr s hs s t le_rfl hst
    simp only [sub_self, mul_zero, add_zero, div_one] at ha_ts hb_ts
    have ha_val : a t s = t / s := by
      rw [ha_ts, ha_s]
      field_simp [hs.ne']
      ring
    have hb_val : b t s = (t - s) * bp 1 zero_lt_one / s := by
      rw [hb_ts, ← hb_s]
      field_simp [hs.ne']
    have hce : c t s = 0 := by
      have hexp := expected_sq_relation hH hL2 hmean hcov hreg hs hst
      rw [ha_val, div_mul_cancel₀ _ hs.ne'] at hexp
      linarith
    exact ⟨ha_val, hb_val, hce⟩
  · -- Case A: `p * ap p hp ≠ 1` for all `p > 0`.
    left
    have hne_one : ∀ (p : ℝ) (hp : 0 < p), 1 - p * ap p hp ≠ 0 := by
      intro p hp h0
      exact hcaseB ⟨p, hp, by linarith⟩
    have hα_const : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
        ap p hp / (1 - p * ap p hp) = ap q hq / (1 - q * ap q hq) := by
      intro p q hp hq
      let s : ℝ := max p q
      have hs_pos : 0 < s := lt_of_lt_of_le hp (le_max_left p q)
      have hP1 := hP1_eq hp hq (s := s) le_rfl
      have hp_ne := hne_one p hp
      have hq_ne := hne_one q hq
      have hp_ne' : 1 - ap p hp * p ≠ 0 := by rw [mul_comm]; exact hp_ne
      have hq_ne' : 1 - ap q hq * q ≠ 0 := by rw [mul_comm]; exact hq_ne
      have hinv := congrArg Inv.inv hP1
      simp only [inv_div] at hinv
      have hlhs : (1 + ap p hp * (s - p)) / (1 - p * ap p hp) =
          1 + s * (ap p hp / (1 - p * ap p hp)) := by field_simp [hp_ne, hp_ne']; ring
      have hrhs : (1 + ap q hq * (s - q)) / (1 - q * ap q hq) =
          1 + s * (ap q hq / (1 - q * ap q hq)) := by field_simp [hq_ne, hq_ne']; ring
      rw [hlhs, hrhs] at hinv
      exact mul_left_cancel₀ hs_pos.ne' (add_left_cancel hinv)
    let α : ℝ := ap 1 zero_lt_one / (1 - 1 * ap 1 zero_lt_one)
    have hα_rel : ∀ (p : ℝ) (hp : 0 < p), (1 + p * α) * ap p hp = α := by
      intro p hp
      have hα_eq : ap p hp / (1 - p * ap p hp) = α := hα_const p 1 hp zero_lt_one
      have h1 : ap p hp = α * (1 - p * ap p hp) := (div_eq_iff (hne_one p hp)).mp hα_eq
      linarith
    have hα_nonneg : 0 ≤ α := by
      by_contra hlt
      have hα_neg : α < 0 := lt_of_not_ge hlt
      let p₀ : ℝ := (-2 * α)⁻¹
      have hp₀ : 0 < p₀ := inv_pos.mpr (by linarith)
      have hhalf : 1 + p₀ * α = 1 / 2 := by
        dsimp [p₀]
        field_simp [hα_neg.ne]
        ring
      have heq := hα_rel p₀ hp₀
      rw [hhalf] at heq
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ap p₀ hp₀ := mul_nonneg (by norm_num) (hap_nonneg p₀ hp₀)
      linarith
    have hap_val : ∀ (p : ℝ) (hp : 0 < p), ap p hp = α / (1 + p * α) := by
      intro p hp
      have hden : 1 + p * α ≠ 0 := by nlinarith
      exact (eq_div_iff hden).mpr (by rw [mul_comm]; exact hα_rel p hp)
    have hbc_const : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
        (1 + p * α) * bp p hp = (1 + q * α) * bp q hq ∧
        (1 + p * α) * cp p hp = (1 + q * α) * cp q hq := by
      intro p q hp hq
      let s : ℝ := max p q
      let t : ℝ := s + 1
      have hs_pos : 0 < s := lt_of_lt_of_le hp (le_max_left p q)
      have hden_p : 1 + p * α ≠ 0 := by nlinarith
      have hden_q : 1 + q * α ≠ 0 := by nlinarith
      have hden_s : 1 + s * α ≠ 0 := by nlinarith
      have hb1 := (hrepr p hp s t (le_max_left p q) (lt_add_one s)).2.1
      have hb2 := (hrepr q hq s t (le_max_right p q) (lt_add_one s)).2.1
      have hc1 := (hrepr p hp s t (le_max_left p q) (lt_add_one s)).2.2
      have hc2 := (hrepr q hq s t (le_max_right p q) (lt_add_one s)).2.2
      have hdp : 1 + ap p hp * (s - p) = (1 + s * α) / (1 + p * α) := by
        rw [hap_val p hp]; field_simp [hden_p]; ring
      have hdq : 1 + ap q hq * (s - q) = (1 + s * α) / (1 + q * α) := by
        rw [hap_val q hq]; field_simp [hden_q]; ring
      have hts : t - s = 1 := by dsimp [t]; ring
      have hdiv : ∀ x y : ℝ,
          (t - s) * x / (1 + ap p hp * (s - p)) = (t - s) * y / (1 + ap q hq * (s - q)) →
          (1 + p * α) * x = (1 + q * α) * y := by
        intro x y hcomb
        rw [hdp, hdq, hts, one_mul, one_mul] at hcomb
        have heq : (1 + p * α) * x / (1 + s * α) = (1 + q * α) * y / (1 + s * α) := by
          simpa [div_div_eq_mul_div, mul_comm] using hcomb
        exact (div_left_inj₀ hden_s).mp heq
      exact ⟨hdiv _ _ (hb1.symm.trans hb2), hdiv _ _ (hc1.symm.trans hc2)⟩
    let β : ℝ := (1 + 1 * α) * bp 1 zero_lt_one
    let γ : ℝ := (1 + 1 * α) * cp 1 zero_lt_one
    have hcoeff : ∀ s t : ℝ, 0 < s → s < t →
        a t s = (1 + t * α) / (1 + s * α) ∧
        b t s = (t - s) * β / (1 + s * α) ∧
        c t s = (t - s) * γ / (1 + s * α) := by
      intro s t hs hst
      obtain ⟨ha_ts, hb_ts, hc_ts⟩ := hrepr s hs s t le_rfl hst
      simp only [sub_self, mul_zero, add_zero, div_one] at ha_ts hb_ts hc_ts
      have hden_s : 1 + s * α ≠ 0 := by nlinarith
      obtain ⟨hb_rel, hc_rel⟩ := hbc_const s 1 hs zero_lt_one
      refine ⟨?_, ?_, ?_⟩
      · rw [ha_ts, hap_val s hs]
        field_simp [hden_s]
        ring
      · dsimp only [β]
        rw [hb_ts, ← hb_rel]
        field_simp [hden_s]
      · dsimp only [γ]
        rw [hc_ts, ← hc_rel]
        field_simp [hden_s]
    have hγ : γ = 1 := by
      obtain ⟨ha12, _, hc12⟩ := hcoeff 1 2 zero_lt_one one_lt_two
      have hexp := expected_sq_relation hH hL2 hmean hcov hreg zero_lt_one one_lt_two
      rw [ha12, hc12] at hexp
      have hden1 : 1 + 1 * α ≠ 0 := by linarith
      have hmul : 2 * (1 + 1 * α) = (1 + 2 * α) * 1 + (2 - 1) * γ := by
        calc 2 * (1 + 1 * α)
            = ((1 + 2 * α) / (1 + 1 * α) * 1 + (2 - 1) * γ / (1 + 1 * α)) * (1 + 1 * α) := by
              rw [← hexp]
          _ = (1 + 2 * α) * 1 + (2 - 1) * γ := by field_simp [hden1]
      linarith
    refine ⟨β, α, hα_nonneg, fun s t hs hst ↦ ?_⟩
    obtain ⟨ha_ts, hb_ts, hc_ts⟩ := hcoeff s t hs hst
    exact ⟨ha_ts, hb_ts, by rw [hc_ts, hγ, mul_one]⟩

/-- **Bounded quadratic-regression harness**: if `s ↦ a t s` is bounded on `(0, t]` for some
`t > 0`, then there exist `β : ℝ` and `α ≥ 0` such that `a t s = (1 + t * α) / (1 + s * α)`,
`b t s = (t - s) * β / (1 + s * α)`, and `c t s = (t - s) / (1 + s * α)` for all `0 < s < t`. -/
theorem harness_quadratic_regression_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t)
    (hlin : ∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1])
    {a b c : ℝ → ℝ → ℝ}
    (ha_ne : ∀ s t : ℝ, 0 < s → s < t → a t s ≠ 0)
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s)
    (hbdd : ∃ t > 0, Bornology.IsBounded ((fun s ↦ a t s) '' Set.Ioc 0 t)) :
    ∃ (β : ℝ) (α : ℝ), 0 ≤ α ∧ ∀ s t : ℝ, 0 < s → s < t →
      a t s = (1 + t * α) / (1 + s * α) ∧
      b t s = (t - s) * β / (1 + s * α) ∧
      c t s = (t - s) / (1 + s * α) := by
  rcases harness_quadratic_regression_dichotomy hH hL2 hmean hcov hlin ha_ne hreg with
    hA | ⟨β, hB⟩
  · exact hA
  · exfalso
    obtain ⟨t, ht, ht_bdd⟩ := hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ht_bdd
    let M : ℝ := 2 * |C| + 4
    have hM_pos : 0 < M := by positivity
    have hM_gt : 1 < M := by dsimp [M]; linarith [abs_nonneg C]
    let s : ℝ := t / M
    have hs_pos : 0 < s := div_pos ht hM_pos
    have hst : s < t := (div_lt_iff₀ hM_pos).mpr (lt_mul_of_one_lt_right ht hM_gt)
    have hmem : a t s ∈ (fun r ↦ a t r) '' Set.Ioc 0 t := ⟨s, ⟨hs_pos, hst.le⟩, rfl⟩
    have hle : ‖a t s‖ ≤ C := hC (a t s) hmem
    have ha_val : a t s = M := by
      rw [(hB s t hs_pos hst).1]
      dsimp [s]
      field_simp [hM_pos.ne']
    rw [ha_val, Real.norm_of_nonneg hM_pos.le] at hle
    dsimp [M] at hle
    linarith [le_abs_self C]

/-- **Unbounded quadratic-regression harness**: if `s ↦ a t s` is unbounded on `(0, t]` for some
`t > 0`, then there exists `β : ℝ` such that `a t s = t / s`, `b t s = (t - s) * β / s`, and
`c t s = 0` for all `0 < s < t`. -/
theorem harness_quadratic_regression_unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P)
    (hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t)
    (hlin : ∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1])
    {a b c : ℝ → ℝ → ℝ}
    (ha_ne : ∀ s t : ℝ, 0 < s → s < t → a t s ≠ 0)
    (hreg : ∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s)
    (hunbdd : ∃ t > 0, ¬ Bornology.IsBounded ((fun s ↦ a t s) '' Set.Ioc 0 t)) :
    ∃ β : ℝ, ∀ s t : ℝ, 0 < s → s < t →
      a t s = t / s ∧ b t s = (t - s) * β / s ∧ c t s = 0 := by
  rcases harness_quadratic_regression_dichotomy hH hL2 hmean hcov hlin ha_ne hreg with
    ⟨β, α, hα, hA⟩ | hB
  · exfalso
    obtain ⟨t, ht, ht_unbdd⟩ := hunbdd
    apply ht_unbdd
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (1 + t * α) ‖a t t‖, ?_⟩
    rintro _ ⟨s, ⟨hs_pos, hst⟩, rfl⟩
    rcases lt_or_eq_of_le hst with hlt | rfl
    · dsimp only
      rw [(hA s t hs_pos hlt).1]
      have hnum_nonneg : 0 ≤ 1 + t * α := by nlinarith
      rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (by nlinarith))]
      exact (div_le_self hnum_nonneg (by nlinarith)).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact hB

/-- Extension of the quadratic regression at `s = 0`: when `X_0 ∈ L²(P)` satisfies
`E[X_0²] = 0` (so `X_0 =ᵐ 0`), `pastSigma X 0` is `P`-trivial and hence
`P[X_t² | pastSigma X 0] =ᵐ t` whenever `E[X_t²] = t`. -/
theorem condExp_sq_pastSigma_zero_of_isHarness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hH : IsHarness X P)
    (h0 : MemLp (X 0) 2 P) (h0sq : ∫ ω, X 0 ω ^ 2 ∂P = 0)
    {t : ℝ} (htsq : ∫ ω, X t ω ^ 2 ∂P = t) :
    P[fun ω ↦ X t ω ^ 2 | pastSigma X 0] =ᵐ[P] fun _ ↦ t := by
  have hX0 : X 0 =ᵐ[P] 0 := IsHarness.ae_eq_zero_at_zero h0 h0sq
  have hm0 : pastSigma X 0 = MeasurableSpace.comap (X 0) (borel ℝ) := by
    rw [pastSigma_def, Set.Icc_self]
    simp
  have htriv : ∀ s : Set Ω, MeasurableSet[pastSigma X 0] s → P s = 0 ∨ P s = 1 := by
    intro s hs
    rw [hm0] at hs
    obtain ⟨B, -, rfl⟩ := hs
    by_cases h0B : (0 : ℝ) ∈ B
    · right
      have huniv : X 0 ⁻¹' B =ᵐ[P] Set.univ := by
        filter_upwards [hX0] with ω hω
        simp [Set.mem_preimage, hω, h0B]
      rw [measure_congr huniv, measure_univ]
    · left
      have hempty : X 0 ⁻¹' B =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hX0] with ω hω
        simp [Set.mem_preimage, hω, h0B]
      rw [measure_congr hempty, measure_empty]
  exact (TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one
    (pastSigma_le hH.1 0) htriv (fun ω ↦ X t ω ^ 2)).trans (Eventually.of_forall fun _ ↦ htsq)

end QuadraticHarnessRegressions

end Papers.arxiv_2007_03082
