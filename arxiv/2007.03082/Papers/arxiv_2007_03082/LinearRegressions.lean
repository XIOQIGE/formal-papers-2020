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
public import Papers.arxiv_2007_03082.ScalarSpanFlows

import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Generalized Linear Regressions and Two-Way Flow Classification

Formalization of Section 4.2 (`main.tex` lines 1226--1396) of Bryc--Wesołowski--Zięba
(*Flows in near algebras with applications to harnesses*, `arXiv:2007.03082v3`):

1. **Two-way flow reduction (Eqs. (4.12), (4.15)--(4.20))**:
   `condExp_linear_regression_of_slope_diff`, `isHarness_iff_condExp_slope_diff_eq_zero`, and
   `linear_regression_shift` via `DoubleNearAlgebra.isTwoWayFlow_iff_of_mem_span` on
   `LeftNearAlgebra.Pair ℝ`.
2. **Generalized harness classification (Theorem 4.2, Eqs. (4.13)--(4.14),
   Remark 4.3, Eq. (4.21))**:
   `linear_regression_dichotomy`, `linear_regression_generalized_bounded`, and
   `linear_regression_generalized_unbounded`.
3. **Brownian non-vacuity witnesses**: `canonicalBrownian_satisfies_linearReg` and
   `scaledCanonicalBrownian_satisfies_linearReg_unbounded`.

## Main declarations

- `condExp_linear_regression_of_slope_diff`, `isHarness_iff_condExp_slope_diff_eq_zero`
- `linear_regression_shift`, `linear_regression_dichotomy`
- `linear_regression_generalized_bounded`, `linear_regression_generalized_unbounded`
- `canonicalBrownian_satisfies_linearReg`, `scaledCanonicalBrownian_satisfies_linearReg_unbounded`

## Source correspondence

- `main.tex` (Section 4.2, lines 1226--1396):
  Eq. (4.12) (`main.tex:1233-1235`), Eqs. (4.15)--(4.20) (`linear_regression_shift`),
  Theorem 4.2, Eqs. (4.13)--(4.14), Remark 4.3 (`main.tex:1269-1275`), and Eq. (4.21)
  (`linear_regression_dichotomy`, `linear_regression_generalized_bounded`,
  `linear_regression_generalized_unbounded`; `E[X_t] = 0` is unused once Eq. (4.12) has
  zero constant intercept and is verified on centered processes in both Brownian witnesses).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open DoubleNearAlgebra Filter MeasureTheory ProbabilityTheory
open scoped DoubleNearAlgebra ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### 1. Slope-difference conditioning and positive-time two-way flow reduction -/

section FlowReduction

/-- Pointwise conversion from the slope-difference conditional expectation to the two-sided
linear regression with shifted coefficients. -/
theorem condExp_linear_regression_of_slope_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) (hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P)
    {r s u a_ru b_ru : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u)
    (hZ : P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ a_ru * X r ω + b_ru * X u ω) :
    P[X s | pastFutureSigma X r u] =ᵐ[P]
      fun ω ↦ ((u - s) * (s - r) / (u - r) * (1 / (s - r) + a_ru)) * X r ω +
        ((u - s) * (s - r) / (u - r) * (1 / (u - s) + b_ru)) * X u ω := by
  have hs0 : 0 ≤ s := hr.trans hrs.le
  have hu0 : 0 ≤ u := hs0.trans hsu.le
  let Z : Ω → ℝ := fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s)
  let M : Ω → ℝ := fun ω ↦ (1 / (s - r)) * X r ω + (1 / (u - s)) * X u ω
  let c : ℝ := (u - s) * (s - r) / (u - r)
  have hZ_int : Integrable Z P := (((hint s hs0).sub (hint r hr)).div_const _).sub
    (((hint u hu0).sub (hint s hs0)).div_const _)
  have hM_int : Integrable M P := ((hint r hr).const_mul _).add ((hint u hu0).const_mul _)
  have hM_ce : P[M | pastFutureSigma X r u] = M :=
    condExp_of_stronglyMeasurable (pastFutureSigma_le hmeas hu0)
      (((measurable_eval_pastFutureSigma X (Or.inl ⟨hr, le_rfl⟩)).const_mul _).add
        ((measurable_eval_pastFutureSigma X (Or.inr le_rfl)).const_mul _)).stronglyMeasurable
      hM_int
  have hXs_eq : X s = c • (Z + M) := by
    ext ω; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, c, Z, M]
    field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne', (sub_pos.mpr (hrs.trans hsu)).ne']
    ring
  rw [hXs_eq]
  filter_upwards [condExp_smul c (Z + M) (pastFutureSigma X r u),
    condExp_add hZ_int hM_int (pastFutureSigma X r u), hZ] with ω hsm ha hz
  rw [hsm, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply, hz, hM_ce]; dsimp only [c, M]; ring

/-- A measurable integrable process `(X_t)_{t ≥ 0}` is a harness iff the conditional slope
difference given `pastFutureSigma X r u` vanishes a.e. on `0 ≤ r < s < u`. -/
theorem isHarness_iff_condExp_slope_diff_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) (hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P) :
    IsHarness X P ↔
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
          pastFutureSigma X r u] =ᵐ[P] 0 := by
  rw [isHarness_iff]
  refine ⟨fun ⟨_, _, hH⟩ r s u hr hrs hsu ↦ ?_, fun hZ ↦ ⟨hmeas, hint, fun r s u hr hrs hsu ↦ ?_⟩⟩
  · have hs0 : 0 ≤ s := hr.trans hrs.le
    have hu0 : 0 ≤ u := hs0.trans hsu.le
    let c : ℝ := (u - r) / ((s - r) * (u - s))
    let M : Ω → ℝ := fun ω ↦ -((1 / (s - r)) * X r ω + (1 / (u - s)) * X u ω)
    have hM_int : Integrable M P := (((hint r hr).const_mul _).add ((hint u hu0).const_mul _)).neg
    have hM_ce : P[M | pastFutureSigma X r u] = M :=
      condExp_of_stronglyMeasurable (pastFutureSigma_le hmeas hu0)
        ((((measurable_eval_pastFutureSigma X (Or.inl ⟨hr, le_rfl⟩)).const_mul _).add
          ((measurable_eval_pastFutureSigma X (Or.inr le_rfl)).const_mul _)).neg).stronglyMeasurable
        hM_int
    have hrew : (fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s)) = c • X s + M := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, M]
      field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne']; ring
    rw [hrew]
    filter_upwards [condExp_add ((hint s hs0).smul c) hM_int (pastFutureSigma X r u),
      condExp_smul c (X s) (pastFutureSigma X r u), hH r s u hr hrs hsu] with ω ha hs hh
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hh, hM_ce, Pi.zero_apply]
    dsimp only [c, M]
    field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne', (sub_pos.mpr (hrs.trans hsu)).ne']
    ring
  · have hZ' : P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ 0 * X r ω + 0 * X u ω := by
      filter_upwards [hZ r s u hr hrs hsu] with ω hω; simpa using hω
    filter_upwards [condExp_linear_regression_of_slope_diff hmeas hint hr hrs hsu hZ'] with ω hω
    rw [hω]; congr 1 <;> · field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne']; ring

private def regPair (A B : ℝ → ℝ → ℝ) (s r u : ℝ) : LeftNearAlgebra.Pair ℝ :=
  ⟨(u - s) * (s - r) / (u - r) * (1 / (s - r) + A r u),
   (u - s) * (s - r) / (u - r) * (1 / (u - s) + B r u)⟩

private lemma regPair_rate (A B : ℝ → ℝ → ℝ) {r s u : ℝ} (hrs : r < s) (hsu : s < u) :
    (u - s)⁻¹ • (regPair A B s r u - DoubleMonoid.lone) +
      (s - r)⁻¹ • (regPair A B s r u - DoubleMonoid.rone) = ⟨A r u, B r u⟩ := by
  refine LeftNearAlgebra.Pair.ext ?_ ?_ <;>
    · simp only [regPair, LeftNearAlgebra.Pair.add_fst, LeftNearAlgebra.Pair.add_snd,
        LeftNearAlgebra.Pair.smul_fst, LeftNearAlgebra.Pair.smul_snd,
        LeftNearAlgebra.Pair.sub_fst, LeftNearAlgebra.Pair.sub_snd,
        pair_lone_fst, pair_lone_snd, pair_rone_eq_one,
        LeftNearAlgebra.Pair.one_fst, LeftNearAlgebra.Pair.one_snd, smul_eq_mul]
      field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne', (sub_pos.mpr (hrs.trans hsu)).ne']
      ring

/-- Positive-time shift reduction: for any `p > 0`, shifting `(a_{sru}, b_{sru})` by `p` yields a
two-way flow in `LeftNearAlgebra.Pair ℝ`, giving parameters `α_p ≥ 0` and `ρ_p ∈ [0, 1]` that
represent `A_{ru}`, `B_{ru}`, and the past-future conditional expectation for `p ≤ r < s < u`. -/
theorem linear_regression_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} {A B : ℝ → ℝ → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) (hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P)
    (hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s])
    (hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω)
    {p : ℝ} (hp : 0 < p) :
    ∃ α_p ≥ (0 : ℝ), ∃ ρ_p ∈ Set.Icc (0 : ℝ) 1,
      let b_p : ℝ → ℝ → ℝ := fun r u ↦
        α_p * r * u + (ρ_p - p * α_p) * (r + u) + 1 - ρ_p * (1 + 2 * p) + p ^ 2 * α_p
      (∀ r u : ℝ, p ≤ r → r < u →
        0 < b_p r u ∧
        A r u = (α_p * u + ρ_p - p * α_p) / b_p r u ∧
        B r u = -(α_p * r + ρ_p - p * α_p) / b_p r u ∧
        (A r u + B r u) / (u - r) = α_p / b_p r u ∧
        (u * B r u + r * A r u) / (u - r) = (p * α_p - ρ_p) / b_p r u) ∧
      (∀ r s u : ℝ, p ≤ r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) * b_p s u / ((u - r) * b_p r u)) * X r ω +
            ((s - r) * b_p r s / ((u - r) * b_p r u)) * X u ω) := by
  have hreg : ∀ {r s u : ℝ}, 0 < r → r < s → s < u →
      P[X s | pastFutureSigma X r u] =ᵐ[P]
        (regPair A B s r u).fst • X r + (regPair A B s r u).snd • X u := fun hr hrs hsu ↦ by
    filter_upwards [condExp_linear_regression_of_slope_diff hmeas hint hr.le hrs hsu
      (hZ _ _ _ hr hrs hsu)] with ω hω
    simpa [regPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hω
  have hcoc : ∀ {r s t u : ℝ}, 0 < r → r < s → s < t → t < u →
      regPair A B s r u ⋊ regPair A B t s u = regPair A B t r u ∧
      regPair A B t r u ⋉ regPair A B s r t = regPair A B s r u := fun {r s t u} hr hrs hst htu ↦ by
    have hs : 0 < s := hr.trans hrs
    have ht : 0 < t := hs.trans hst
    have hu : 0 < u := ht.trans htu
    have hru : r < u := hrs.trans (hst.trans htu)
    have hm_ru := pastFutureSigma_le (r := r) hmeas hu.le
    have hXr_ce := condExp_of_stronglyMeasurable hm_ru
      (measurable_eval_pastFutureSigma X (Or.inl ⟨hr.le, le_rfl⟩)).stronglyMeasurable (hint r hr.le)
    have hXu_ce := condExp_of_stronglyMeasurable hm_ru
      (measurable_eval_pastFutureSigma X (Or.inr le_rfl)).stronglyMeasurable (hint u hu.le)
    refine ⟨?_, ?_⟩
    · obtain ⟨hfst, hsnd⟩ := aeLinearIndep₂_eq (hlin r u hr hru)
        (a₀ := (regPair A B s r u).fst * (regPair A B t s u).fst)
        (a₁ := (regPair A B s r u).snd * (regPair A B t s u).fst + (regPair A B t s u).snd)
        (b₀ := (regPair A B t r u).fst) (b₁ := (regPair A B t r u).snd) <| by
        filter_upwards [(condExp_pastFutureSigma_tower_left hmeas hrs.le hu.le (X t)).symm,
          condExp_congr_ae (m := pastFutureSigma X r u) (hreg hs hst htu),
          condExp_add ((hint s hs.le).smul (regPair A B t s u).fst)
            ((hint u hu.le).smul (regPair A B t s u).snd) (pastFutureSigma X r u),
          condExp_smul (regPair A B t s u).fst (X s) (pastFutureSigma X r u),
          condExp_smul (regPair A B t s u).snd (X u) (pastFutureSigma X r u),
          hreg hr hrs (hst.trans htu), hreg hr (hrs.trans hst) htu]
          with ω h1 h2 h3 h4 h5 hs_ae ht_ae
        rw [h1, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
          smul_eq_mul, hs_ae, hXu_ce] at ht_ae
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht_ae; linarith
      exact LeftNearAlgebra.Pair.ext hfst hsnd
    · obtain ⟨hfst, hsnd⟩ := aeLinearIndep₂_eq (hlin r u hr hru)
        (a₀ := (regPair A B s r t).fst + (regPair A B t r u).fst * (regPair A B s r t).snd)
        (a₁ := (regPair A B t r u).snd * (regPair A B s r t).snd)
        (b₀ := (regPair A B s r u).fst) (b₁ := (regPair A B s r u).snd) <| by
        filter_upwards [(condExp_pastFutureSigma_tower_right hmeas htu.le ht.le (X s)).symm,
          condExp_congr_ae (m := pastFutureSigma X r u) (hreg hr hrs hst),
          condExp_add ((hint r hr.le).smul (regPair A B s r t).fst)
            ((hint t ht.le).smul (regPair A B s r t).snd) (pastFutureSigma X r u),
          condExp_smul (regPair A B s r t).fst (X r) (pastFutureSigma X r u),
          condExp_smul (regPair A B s r t).snd (X t) (pastFutureSigma X r u),
          hreg hr (hrs.trans hst) htu, hreg hr hrs (hst.trans htu)]
          with ω h1 h2 h3 h4 h5 ht_ae hs_ae
        rw [h1, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
          smul_eq_mul, hXr_ce, ht_ae] at hs_ae
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs_ae; linarith
      exact LeftNearAlgebra.Pair.ext hfst hsnd
  have hne : ∀ {r s u : ℝ}, 0 < r → r < s → s < u →
      (regPair A B s r u).fst ≠ 0 ∧ (regPair A B s r u).snd ≠ 0 := fun {r s u} hr hrs hsu ↦ by
    refine ⟨fun ha0 ↦ ?_, fun hb0 ↦ ?_⟩
    · have ht0 : ∀ {t : ℝ}, s < t → t < u → (t - r)⁻¹ = -A r u := fun {t} hst htu ↦ by
        have htru0 : (regPair A B t r u).fst = 0 := by
          simpa [ha0] using (congrArg LeftNearAlgebra.Pair.fst (hcoc hr hrs hst htu).1).symm
        have hrt := congrArg LeftNearAlgebra.Pair.fst (regPair_rate A B (hrs.trans hst) htu)
        simp [pair_rone_eq_one, smul_eq_mul, htru0] at hrt; linarith
      linarith [inv_inj.mp ((ht0 (t := (2 * s + u) / 3) (by linarith) (by linarith)).trans
        (ht0 (t := (s + 2 * u) / 3) (by linarith) (by linarith)).symm)]
    · have ht0 : ∀ {t : ℝ}, r < t → t < s → (u - t)⁻¹ = -B r u := fun {t} hrt hts ↦ by
        have htru0 : (regPair A B t r u).snd = 0 := by
          simpa [hb0] using (congrArg LeftNearAlgebra.Pair.snd (hcoc hr hrt hts hsu).2).symm
        have hrt := congrArg LeftNearAlgebra.Pair.snd (regPair_rate A B hrt (hts.trans hsu))
        simp [pair_rone_eq_one, smul_eq_mul, htru0] at hrt; linarith
      linarith [inv_inj.mp ((ht0 (t := (2 * r + s) / 3) (by linarith) (by linarith)).trans
        (ht0 (t := (r + 2 * s) / 3) (by linarith) (by linarith)).symm)]
  let x : ℝ → ℝ → ℝ → LeftNearAlgebra.Pair ℝ := fun s r u ↦ regPair A B (s + p) (r + p) (u + p)
  have hx_span : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      x s r u ∈ Submodule.span ℝ
        ({(DoubleMonoid.rone : LeftNearAlgebra.Pair ℝ), DoubleMonoid.lone} :
          Set (LeftNearAlgebra.Pair ℝ)) := fun r s u _ _ _ ↦ by
    rw [Submodule.mem_span_pair]
    refine ⟨(x s r u).fst, (x s r u).snd, LeftNearAlgebra.Pair.ext ?_ ?_⟩ <;>
      simp [pair_rone_eq_one, smul_eq_mul]
  have hx_flow : IsTwoWayFlow x := by
    refine ⟨fun r s u hr hrs hsu ↦ ?_, fun r s t u hr hrs hst htu ↦
        hcoc (by linarith) (by linarith) (by linarith) (by linarith),
      fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ ?_⟩
    · obtain ⟨ha, hb⟩ := hne (r := r + p) (s := s + p) (u := u + p)
        (by linarith) (by linarith) (by linarith)
      exact ⟨isLUnit_pair_iff_isUnit_snd.mpr (isUnit_iff_ne_zero.mpr hb),
        isRUnit_pair_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ha)⟩
    · simpa only [add_sub_add_right_eq_sub] using
        (regPair_rate A B (r := r + p) (s := s₁ + p) (u := u + p) (by linarith) (by linarith)).trans
          (regPair_rate A B (r := r + p) (s := s₂ + p) (u := u + p)
            (by linarith) (by linarith)).symm
  obtain ⟨ρ_p, hρ_p, α_p, hα_p, hform⟩ := (isTwoWayFlow_iff_of_mem_span hx_span).mp hx_flow
  refine ⟨α_p, hα_p, ρ_p, hρ_p, ?_⟩
  intro b_p
  have hbp_eq : ∀ r u : ℝ,
      α_p * (r - p) * (u - p) + ρ_p * ((r - p) + (u - p)) + 1 - ρ_p = b_p r u :=
    fun r u ↦ by dsimp only [b_p]; ring
  have hbp_pos : ∀ {r u : ℝ}, p ≤ r → r < u → 0 < b_p r u := fun {r u} hpr hru ↦ by
    rw [← hbp_eq r u]
    have hr0 : 0 ≤ r - p := sub_nonneg.mpr hpr
    have hru0 : 0 < u - p := sub_pos.mpr (hpr.trans_lt hru)
    rcases eq_or_lt_of_le hρ_p.1 with rfl | hρ_pos
    · linarith [mul_nonneg (mul_nonneg hα_p hr0) hru0.le]
    · linarith [mul_nonneg (mul_nonneg hα_p hr0) hru0.le, mul_nonneg hρ_pos.le hr0,
        mul_pos hρ_pos hru0, sub_nonneg.mpr hρ_p.2]
  have hpair_eq : ∀ {r s u : ℝ}, p ≤ r → r < s → s < u →
      regPair A B s r u =
        ⟨(u - s) * b_p s u / ((u - r) * b_p r u),
         (s - r) * b_p r s / ((u - r) * b_p r u)⟩ := fun {r s u} hpr hrs hsu ↦ by
    have hf := hform (r - p) (s - p) (u - p) (sub_nonneg.mpr hpr)
      (sub_lt_sub_right hrs p) (sub_lt_sub_right hsu p)
    simp only [x, sub_add_cancel, sub_sub_sub_cancel_right, hbp_eq] at hf
    rw [hf]; refine LeftNearAlgebra.Pair.ext ?_ ?_ <;>
      simp [pair_rone_eq_one, smul_eq_mul]
  refine ⟨fun r u hpr hru ↦ ?_, fun r s u hpr hrs hsu ↦ ?_⟩
  · let s : ℝ := (r + u) / 2
    have hrs : r < s := by dsimp only [s]; linarith
    have hsu : s < u := by dsimp only [s]; linarith
    have hbp_pos_ru := hbp_pos hpr hru
    have hbp_ne : b_p r u ≠ 0 := hbp_pos_ru.ne'
    have hsr_ne : s - r ≠ 0 := (sub_pos.mpr hrs).ne'
    have hus_ne : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
    have hur_ne : u - r ≠ 0 := (sub_pos.mpr hru).ne'
    have hrate := regPair_rate A B hrs hsu
    rw [hpair_eq hpr hrs hsu] at hrate
    have hA : A r u = (α_p * u + ρ_p - p * α_p) / b_p r u := by
      have h1 := congrArg LeftNearAlgebra.Pair.fst hrate
      simp only [LeftNearAlgebra.Pair.add_fst, LeftNearAlgebra.Pair.smul_fst,
        LeftNearAlgebra.Pair.sub_fst, pair_lone_fst,
        pair_rone_eq_one, LeftNearAlgebra.Pair.one_fst, smul_eq_mul] at h1
      rw [← h1]; field_simp [hsr_ne, hus_ne, hur_ne, hbp_ne]; dsimp only [b_p]; ring
    have hB : B r u = -(α_p * r + ρ_p - p * α_p) / b_p r u := by
      have h2 := congrArg LeftNearAlgebra.Pair.snd hrate
      simp only [LeftNearAlgebra.Pair.add_snd, LeftNearAlgebra.Pair.smul_snd,
        LeftNearAlgebra.Pair.sub_snd, pair_lone_snd,
        pair_rone_eq_one, LeftNearAlgebra.Pair.one_snd, smul_eq_mul] at h2
      rw [← h2]; field_simp [hsr_ne, hus_ne, hur_ne, hbp_ne]; dsimp only [b_p]; ring
    refine ⟨hbp_pos_ru, hA, hB, ?_, ?_⟩ <;> · rw [hA, hB]; field_simp [hur_ne, hbp_ne]; ring
  · filter_upwards [hreg (hp.trans_le hpr) hrs hsu] with ω hω
    rw [hpair_eq hpr hrs hsu] at hω
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hω

end FlowReduction

/-! ### 2. Case analysis and generalized harness classification (Theorem 4.2) -/

section Classification

private lemma b_quad_ge_min {α ρ r u : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 < r) (hu : 0 < u) :
    min u 1 ≤ α * r * u + ρ * (r + u) + 1 - ρ := by
  have hm_comb : min u 1 = ρ * min u 1 + (1 - ρ) * min u 1 := by ring
  have h1 : ρ * min u 1 ≤ ρ * u := mul_le_mul_of_nonneg_left (min_le_left u 1) hρ.1
  have h2 : (1 - ρ) * min u 1 ≤ 1 - ρ := by nlinarith [min_le_right u 1, hρ.2]
  linarith [mul_nonneg (mul_nonneg hα hr.le) hu.le, mul_nonneg hρ.1 hr.le]

private lemma b_quad_pos {α ρ r u : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 < r) (hru : r < u) :
    0 < α * r * u + ρ * (r + u) + 1 - ρ :=
  (lt_min (hr.trans hru) zero_lt_one).trans_le (b_quad_ge_min hα hρ hr (hr.trans hru))

private lemma not_isBounded_inv_Ioc {A : ℝ → ℝ → ℝ}
    (hA : ∀ r u : ℝ, 0 < r → r < u → A r u = 1 / r) {u : ℝ} (hu : 0 < u) :
    ¬ Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u) := fun hbdd ↦ by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max (|C| + 1) (2 / u)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos zero_lt_two hu) (le_max_right _ _)
  have h2 : 2 ≤ u * M := by
    have := (div_le_iff₀ hu).mp (le_max_right (|C| + 1) (2 / u)); linarith
  have hru : 1 / M < u := (div_lt_iff₀ hM_pos).mpr (by linarith)
  have hle := hC (A (1 / M) u) ⟨1 / M, ⟨one_div_pos.mpr hM_pos, hru.le⟩, rfl⟩
  rw [hA (1 / M) u (one_div_pos.mpr hM_pos) hru, one_div_one_div,
    Real.norm_of_nonneg hM_pos.le] at hle
  linarith [le_max_left (|C| + 1) (2 / u), le_abs_self C]

/-- **Generalized linear-regression dichotomy**: either `(X_t)` falls into the bounded regime
with `α ≥ 0` and `ρ ∈ [0, 1]`, or into the unbounded regime with `A r u = 1 / r` and
`B r u = -1 / u`. -/
theorem linear_regression_dichotomy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {A B : ℝ → ℝ → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) (hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P)
    (hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s])
    (hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω) :
    (∃ α ≥ (0 : ℝ), ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
      let b : ℝ → ℝ → ℝ := fun x y ↦ α * x * y + ρ * (x + y) + 1 - ρ
      (∀ r u : ℝ, 0 < r → r < u →
        0 < b r u ∧ A r u = (α * u + ρ) / b r u ∧ B r u = -(α * r + ρ) / b r u) ∧
      (∀ r s u : ℝ, 0 < r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) * b s u / ((u - r) * b r u)) * X r ω +
            ((s - r) * b r s / ((u - r) * b r u)) * X u ω) ∧
      (∀ u : ℝ, 0 < u → Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u))) ∨
    ((∀ r u : ℝ, 0 < r → r < u → A r u = 1 / r ∧ B r u = -1 / u) ∧
      (∀ r s u : ℝ, 0 < r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ (s * (u - s) / (r * (u - r))) * X r ω +
            (s * (s - r) / (u * (u - r))) * X u ω) ∧
      (∀ u : ℝ, 0 < u → ¬ Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u))) := by
  choose αp hαp_nonneg ρp hρp_mem hshift using
    fun (p : ℝ) (hp : 0 < p) ↦ linear_regression_shift hmeas hint hlin hZ hp
  let bp : ∀ p : ℝ, 0 < p → ℝ → ℝ → ℝ := fun p hp r u ↦
    αp p hp * r * u + (ρp p hp - p * αp p hp) * (r + u) +
      1 - ρp p hp * (1 + 2 * p) + p ^ 2 * αp p hp
  have hsh : ∀ (p : ℝ) (hp : 0 < p) {r u : ℝ}, p ≤ r → r < u →
      0 < bp p hp r u ∧
      A r u = (αp p hp * u + ρp p hp - p * αp p hp) / bp p hp r u ∧
      B r u = -(αp p hp * r + ρp p hp - p * αp p hp) / bp p hp r u ∧
      (A r u + B r u) / (u - r) = αp p hp / bp p hp r u ∧
      (u * B r u + r * A r u) / (u - r) = (p * αp p hp - ρp p hp) / bp p hp r u :=
    fun p hp {r u} hpr hru ↦ (hshift p hp).1 r u hpr hru
  have hAB_cases :
      (∃ α ≥ (0 : ℝ), ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ r u : ℝ, 0 < r → r < u →
          A r u = (α * u + ρ) / (α * r * u + ρ * (r + u) + 1 - ρ) ∧
          B r u = -(α * r + ρ) / (α * r * u + ρ * (r + u) + 1 - ρ)) ∨
      (∀ r u : ℝ, 0 < r → r < u → A r u = 1 / r ∧ B r u = -1 / u) := by
    by_cases hα0_ex : ∃ (p : ℝ) (hp : 0 < p), αp p hp = 0
    · left
      obtain ⟨p₀, hp₀, hαp₀⟩ := hα0_ex
      have hα_zero : ∀ (q : ℝ) (hq : 0 < q), αp q hq = 0 := fun q hq ↦ by
        obtain ⟨_, _, _, hs1, _⟩ := hsh p₀ hp₀ (le_max_left p₀ q) (lt_add_one (max p₀ q))
        obtain ⟨hbq_pos, _, _, hs2, _⟩ := hsh q hq (le_max_right p₀ q) (lt_add_one (max p₀ q))
        have hcomb := hs1.symm.trans hs2
        rw [hαp₀, zero_div, eq_comm, div_eq_zero_iff] at hcomb
        exact hcomb.resolve_right hbq_pos.ne'
      have hbp0 : ∀ (p : ℝ) (hp : 0 < p) (r u : ℝ),
          bp p hp r u = ρp p hp * (r + u) + 1 - ρp p hp * (1 + 2 * p) :=
        fun p hp r u ↦ by dsimp only [bp]; rw [hα_zero p hp]; ring
      by_cases hρ0_ex : ∃ (p : ℝ) (hp : 0 < p), ρp p hp = 0
      · obtain ⟨q₀, hq₀, hρq₀⟩ := hρ0_ex
        have hρ_zero : ∀ (q : ℝ) (hq : 0 < q), ρp q hq = 0 := fun q hq ↦ by
          obtain ⟨_, _, _, _, hs1⟩ := hsh q₀ hq₀ (le_max_left q₀ q) (lt_add_one (max q₀ q))
          obtain ⟨hbq_pos, _, _, _, hs2⟩ := hsh q hq (le_max_right q₀ q) (lt_add_one (max q₀ q))
          have hcomb := hs1.symm.trans hs2
          rw [hα_zero q₀ hq₀, hα_zero q hq, hρq₀, mul_zero, sub_zero, zero_div, eq_comm,
            div_eq_zero_iff] at hcomb
          linarith [hcomb.resolve_right hbq_pos.ne']
        refine ⟨0, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, fun r u hr hru ↦ ?_⟩
        obtain ⟨_, hA, hB, _, _⟩ := hsh r hr le_rfl hru
        rw [hα_zero r hr, hρ_zero r hr] at hA hB
        exact ⟨by simpa using hA, by simpa using hB⟩
      · have hρ_pos : ∀ (p : ℝ) (hp : 0 < p), 0 < ρp p hp := fun p hp ↦
          (hρp_mem p hp).1.lt_of_ne' (fun h0 ↦ hρ0_ex ⟨p, hp, h0⟩)
        have hC_const : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
            1 / ρp p hp - 2 * p = 1 / ρp q hq - 2 * q := fun p q hp hq ↦ by
          let r : ℝ := max p q
          obtain ⟨_, _, _, _, hs1⟩ := hsh p hp (le_max_left p q) (lt_add_one r)
          obtain ⟨_, _, _, _, hs2⟩ := hsh q hq (le_max_right p q) (lt_add_one r)
          have hinv := congrArg (fun x ↦ -x⁻¹) (hs1.symm.trans hs2)
          rw [hα_zero p hp, hα_zero q hq, hbp0 p hp, hbp0 q hq] at hinv
          simp only [mul_zero, zero_sub, neg_div, inv_neg, neg_neg, inv_div] at hinv
          have hl : (ρp p hp * (r + (r + 1)) + 1 - ρp p hp * (1 + 2 * p)) / ρp p hp =
              2 * r + (1 / ρp p hp - 2 * p) := by field_simp [(hρ_pos p hp).ne']; ring
          have hr' : (ρp q hq * (r + (r + 1)) + 1 - ρp q hq * (1 + 2 * q)) / ρp q hq =
              2 * r + (1 / ρp q hq - 2 * q) := by field_simp [(hρ_pos q hq).ne']; ring
          rw [hl, hr'] at hinv; linarith
        let C : ℝ := 1 / ρp 1 zero_lt_one - 2 * 1
        have hC_eq : ∀ (p : ℝ) (hp : 0 < p), 1 / ρp p hp = C + 2 * p := fun p hp ↦ by
          have := hC_const p 1 hp zero_lt_one; dsimp only [C]; linarith
        have hC_ge_one : 1 ≤ C := by
          by_contra hlt
          let p₀ : ℝ := (1 - C) / 4
          have hp₀ : 0 < p₀ := by dsimp only [p₀]; linarith
          have hge1 := one_le_one_div (hρ_pos p₀ hp₀) (hρp_mem p₀ hp₀).2
          rw [hC_eq p₀ hp₀] at hge1; dsimp only [p₀] at hge1; linarith
        have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
        let ρ : ℝ := 1 / C
        have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨one_div_nonneg.mpr hC_pos.le, div_le_one_of_le₀ hC_ge_one hC_pos.le⟩
        refine ⟨0, le_rfl, ρ, hρ_mem, fun r u hr hru ↦ ?_⟩
        obtain ⟨hbr_pos, hA, hB, _, _⟩ := hsh r hr le_rfl hru
        have h1 : ρp r hr * (C + 2 * r) = 1 := by
          rw [mul_comm]; exact ((div_eq_iff (hρ_pos r hr).ne').mp (hC_eq r hr)).symm
        have hb_pos := b_quad_pos le_rfl hρ_mem hr hru
        have hbr_eq : bp r hr r u = ρp r hr * C * (0 * r * u + ρ * (r + u) + 1 - ρ) := by
          rw [hbp0 r hr]; dsimp only [ρ]
          linear_combination -h1 - ρp r hr * (r + u - 1) * one_div_mul_cancel hC_pos.ne'
        rw [hα_zero r hr] at hA hB; simp only [zero_mul, zero_add] at hA hB
        exact ⟨by rw [hA, div_eq_div_iff hbr_pos.ne' hb_pos.ne', hbr_eq]; dsimp only [ρ]
                  field_simp [hC_pos.ne']; ring,
          by rw [hB, div_eq_div_iff hbr_pos.ne' hb_pos.ne', hbr_eq]; dsimp only [ρ]
             field_simp [hC_pos.ne']; ring⟩
    · have hα_pos : ∀ (p : ℝ) (hp : 0 < p), 0 < αp p hp := fun p hp ↦
        (hαp_nonneg p hp).lt_of_ne' (fun h0 ↦ hα0_ex ⟨p, hp, h0⟩)
      have hC1_const : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
          ρp p hp / αp p hp - p = ρp q hq / αp q hq - q := fun p q hp hq ↦ by
        let r : ℝ := max p q
        obtain ⟨hbp_pos, _, _, hs1p, hs2p⟩ := hsh p hp (r := r) (le_max_left p q) (lt_add_one r)
        obtain ⟨hbq_pos, _, _, hs1q, hs2q⟩ := hsh q hq (r := r) (le_max_right p q) (lt_add_one r)
        have hdiv := congrArg₂ (· / ·) (hs2p.symm.trans hs2q) (hs1p.symm.trans hs1q)
        have hl : (p * αp p hp - ρp p hp) / bp p hp r (r + 1) / (αp p hp / bp p hp r (r + 1)) =
            p - ρp p hp / αp p hp := by field_simp [hbp_pos.ne', (hα_pos p hp).ne']
        have hr' : (q * αp q hq - ρp q hq) / bp q hq r (r + 1) / (αp q hq / bp q hq r (r + 1)) =
            q - ρp q hq / αp q hq := by field_simp [hbq_pos.ne', (hα_pos q hq).ne']
        rw [hl, hr'] at hdiv; linarith
      let C₁ : ℝ := ρp 1 zero_lt_one / αp 1 zero_lt_one - 1
      have hρ_rel : ∀ (p : ℝ) (hp : 0 < p), ρp p hp = (C₁ + p) * αp p hp := fun p hp ↦
        (div_eq_iff (hα_pos p hp).ne').mp
          (by have := hC1_const p 1 hp zero_lt_one; dsimp only [C₁]; linarith)
      have hC2_const : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
          1 / αp p hp - (2 * C₁ + 1) * p - p ^ 2 = 1 / αp q hq - (2 * C₁ + 1) * q - q ^ 2 :=
        fun p q hp hq ↦ by
          let r : ℝ := max p q
          obtain ⟨_, _, _, hs1p, _⟩ := hsh p hp (le_max_left p q) (lt_add_one r)
          obtain ⟨_, _, _, hs1q, _⟩ := hsh q hq (le_max_right p q) (lt_add_one r)
          have h1 := congrArg Inv.inv (hs1p.symm.trans hs1q)
          simp only [inv_div] at h1
          have hl : bp p hp r (r + 1) / αp p hp =
              (r * (r + 1) + C₁ * (r + (r + 1) - 1)) +
                (1 / αp p hp - (2 * C₁ + 1) * p - p ^ 2) := by
            dsimp only [bp]; rw [hρ_rel p hp]; field_simp [(hα_pos p hp).ne']; ring
          have hr' : bp q hq r (r + 1) / αp q hq =
              (r * (r + 1) + C₁ * (r + (r + 1) - 1)) +
                (1 / αp q hq - (2 * C₁ + 1) * q - q ^ 2) := by
            dsimp only [bp]; rw [hρ_rel q hq]; field_simp [(hα_pos q hq).ne']; ring
          rw [hl, hr'] at h1; linarith
      let C₂ : ℝ := 1 / αp 1 zero_lt_one - (2 * C₁ + 1) * 1 - 1 ^ 2
      have hα_inv : ∀ (p : ℝ) (hp : 0 < p), 1 / αp p hp = (2 * C₁ + 1) * p + p ^ 2 + C₂ :=
        fun p hp ↦ by have := hC2_const p 1 hp zero_lt_one; dsimp only [C₂]; linarith
      have hC1_nonneg : 0 ≤ C₁ := by
        by_contra hlt
        let p₀ : ℝ := -C₁ / 2
        have hp₀ : 0 < p₀ := by dsimp only [p₀]; linarith
        have hρ0 := (hρp_mem p₀ hp₀).1; rw [hρ_rel p₀ hp₀] at hρ0
        have hcp := nonneg_of_mul_nonneg_left hρ0 (hα_pos p₀ hp₀)
        dsimp only [p₀] at hcp; linarith
      have hC1_le_C2 : C₁ ≤ C₂ := by
        by_contra hlt
        let δ : ℝ := C₁ - C₂
        have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
        have h2C1_pos : 0 < 2 * C₁ + 2 := by linarith
        let p₀ : ℝ := min 1 (δ / (2 * C₁ + 2))
        have hp₀ : 0 < p₀ := lt_min zero_lt_one (div_pos hδ_pos h2C1_pos)
        have hρ_le := (hρp_mem p₀ hp₀).2; rw [hρ_rel p₀ hp₀] at hρ_le
        have hle_inv : C₁ + p₀ ≤ 1 / αp p₀ hp₀ := (le_div_iff₀ (hα_pos p₀ hp₀)).mpr hρ_le
        rw [hα_inv p₀ hp₀] at hle_inv
        have hlt1 : p₀ * (2 * C₁ + p₀) < p₀ * (2 * C₁ + 2) :=
          mul_lt_mul_of_pos_left (by linarith [min_le_left 1 (δ / (2 * C₁ + 2))]) hp₀
        have hle2 : p₀ * (2 * C₁ + 2) ≤ δ := (le_div_iff₀ h2C1_pos).mp (min_le_right _ _)
        dsimp only [δ] at hle2 hlt1 ⊢; linarith
      have hAB_gen : ∀ {r u : ℝ}, 0 < r → r < u →
          0 < r * u + C₁ * (r + u - 1) + C₂ ∧
          A r u = (u + C₁) / (r * u + C₁ * (r + u - 1) + C₂) ∧
          B r u = -(r + C₁) / (r * u + C₁ * (r + u - 1) + C₂) := fun {r u} hr hru ↦ by
        obtain ⟨hbr_pos, hA, hB, _, _⟩ := hsh r hr le_rfl hru
        have hαr_pos := hα_pos r hr
        have h1 : αp r hr * ((2 * C₁ + 1) * r + r ^ 2 + C₂) = 1 := by
          rw [mul_comm]; exact ((div_eq_iff hαr_pos.ne').mp (hα_inv r hr)).symm
        have hbp_eq : bp r hr r u = αp r hr * (r * u + C₁ * (r + u - 1) + C₂) := by
          dsimp only [bp]; rw [hρ_rel r hr]; linear_combination -h1
        rw [hbp_eq] at hbr_pos hA hB
        have hden_pos := pos_of_mul_pos_right hbr_pos hαr_pos.le
        exact ⟨hden_pos, by rw [hA, hρ_rel r hr]; field_simp [hαr_pos.ne', hden_pos.ne']; ring,
          by rw [hB, hρ_rel r hr]; field_simp [hαr_pos.ne', hden_pos.ne']; ring⟩
      rcases eq_or_lt_of_le (hC1_nonneg.trans hC1_le_C2) with hC2_zero | hC2_pos
      · right
        have hC2 : C₂ = 0 := hC2_zero.symm
        have hC1 : C₁ = 0 := le_antisymm (hC1_le_C2.trans_eq hC2) hC1_nonneg
        intro r u hr hru
        obtain ⟨_, hA, hB⟩ := hAB_gen hr hru; rw [hC1, hC2] at hA hB
        exact ⟨by rw [hA]; field_simp [hr.ne', (hr.trans hru).ne']; ring,
          by rw [hB]; field_simp [hr.ne', (hr.trans hru).ne']; ring⟩
      · left
        let α : ℝ := 1 / C₂
        let ρ : ℝ := C₁ / C₂
        have hα_nonneg : 0 ≤ α := one_div_nonneg.mpr hC2_pos.le
        have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hC1_nonneg hC2_pos.le, (div_le_one hC2_pos).mpr hC1_le_C2⟩
        refine ⟨α, hα_nonneg, ρ, hρ_mem, fun r u hr hru ↦ ?_⟩
        obtain ⟨hden_pos, hA, hB⟩ := hAB_gen hr hru
        have hb_pos := b_quad_pos hα_nonneg hρ_mem hr hru
        exact ⟨by rw [hA, div_eq_div_iff hden_pos.ne' hb_pos.ne']; dsimp only [α, ρ]
                  field_simp [hC2_pos.ne']; ring,
          by rw [hB, div_eq_div_iff hden_pos.ne' hb_pos.ne']; dsimp only [α, ρ]
             field_simp [hC2_pos.ne']; ring⟩
  rcases hAB_cases with ⟨α, hα, ρ, hρ, hAB⟩ | hAB
  · left; refine ⟨α, hα, ρ, hρ, ?_⟩; intro b
    refine ⟨fun r u hr hru ↦ ⟨b_quad_pos hα hρ hr hru, hAB r u hr hru⟩,
      fun r s u hr hrs hsu ↦ ?_, fun u hu ↦ ?_⟩
    · have hru : r < u := hrs.trans hsu
      have hbru_ne : b r u ≠ 0 := (b_quad_pos hα hρ hr hru).ne'
      have hA' : A r u = (α * u + ρ) / b r u := (hAB r u hr hru).1
      have hB' : B r u = -(α * r + ρ) / b r u := (hAB r u hr hru).2
      filter_upwards [condExp_linear_regression_of_slope_diff hmeas hint hr.le hrs hsu
        (hZ r s u hr hrs hsu)] with ω hω
      rw [hω, hA', hB']; congr 1
      · congr 1
        field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hru).ne', hbru_ne]; dsimp only [b]; ring
      · congr 1
        field_simp [(sub_pos.mpr hsu).ne', (sub_pos.mpr hru).ne', hbru_ne]; dsimp only [b]; ring
    · rw [isBounded_iff_forall_norm_le]
      have hm_pos : 0 < min u 1 := lt_min hu zero_lt_one
      refine ⟨max ((α * u + ρ) / min u 1) ‖A u u‖, ?_⟩
      rintro _ ⟨r, ⟨hr_pos, hru_le⟩, rfl⟩
      rcases lt_or_eq_of_le hru_le with hru | rfl
      · dsimp only; rw [(hAB r u hr_pos hru).1]
        have hnum : 0 ≤ α * u + ρ := add_nonneg (mul_nonneg hα hu.le) hρ.1
        have hbru_ge := b_quad_ge_min hα hρ hr_pos hu
        rw [Real.norm_of_nonneg (div_nonneg hnum (hm_pos.trans_le hbru_ge).le)]
        exact (div_le_div_of_nonneg_left hnum hm_pos hbru_ge).trans (le_max_left _ _)
      · exact le_max_right _ _
  · right
    refine ⟨hAB, fun r s u hr hrs hsu ↦ ?_,
      fun u hu ↦ not_isBounded_inv_Ioc (fun r v hrv hv ↦ (hAB r v hrv hv).1) hu⟩
    have hru : r < u := hrs.trans hsu
    obtain ⟨hA, hB⟩ := hAB r u hr hru
    filter_upwards [condExp_linear_regression_of_slope_diff hmeas hint hr.le hrs hsu
      (hZ r s u hr hrs hsu)] with ω hω
    rw [hω, hA, hB]; congr 1
    · congr 1; field_simp [hr.ne', (sub_pos.mpr hrs).ne', (sub_pos.mpr hru).ne']; ring
    · congr 1; field_simp [(hr.trans hru).ne', (sub_pos.mpr hsu).ne', (sub_pos.mpr hru).ne']; ring

/-- **Bounded generalized harness classification**: if `r ↦ A_{ru}` is bounded on `(0, u]` for
some `u > 0`, then there exist `α ≥ 0` and `ρ ∈ [0, 1]` such that `A_{ru} = (α u + ρ) / b(r, u)`,
`B_{ru} = -(α r + ρ) / b(r, u)`, and the past-future conditional expectation has the bilinear
rational weights for all `0 < r < s < u`. -/
theorem linear_regression_generalized_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {A B : ℝ → ℝ → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) (hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P)
    (hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s])
    (hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω)
    (hbdd : ∃ u > 0, Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u)) :
    ∃ α ≥ (0 : ℝ), ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
      let b : ℝ → ℝ → ℝ := fun x y ↦ α * x * y + ρ * (x + y) + 1 - ρ
      (∀ r u : ℝ, 0 < r → r < u →
        0 < b r u ∧ A r u = (α * u + ρ) / b r u ∧ B r u = -(α * r + ρ) / b r u) ∧
      (∀ r s u : ℝ, 0 < r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) * b s u / ((u - r) * b r u)) * X r ω +
            ((s - r) * b r s / ((u - r) * b r u)) * X u ω) := by
  rcases linear_regression_dichotomy hmeas hint hlin hZ with
    ⟨α, hα, ρ, hρ, hAB, hreg, _⟩ | ⟨_, _, hunbdd⟩
  · exact ⟨α, hα, ρ, hρ, hAB, hreg⟩
  · obtain ⟨u, hu, hbu⟩ := hbdd; exact absurd hbu (hunbdd u hu)

/-- **Unbounded generalized harness classification**: if `r ↦ A_{ru}` is unbounded on `(0, u]` for
some `u > 0`, then `A_{ru} = 1 / r` and `B_{ru} = -1 / u` for all `0 < r < u`, and the
past-future conditional expectation has the unbounded-regime weights for all `0 < r < s < u`. -/
theorem linear_regression_generalized_unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {A B : ℝ → ℝ → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t)) (hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P)
    (hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s])
    (hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω)
    (hunbdd : ∃ u > 0, ¬ Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u)) :
    (∀ r u : ℝ, 0 < r → r < u → A r u = 1 / r ∧ B r u = -1 / u) ∧
    (∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[X s | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ (s * (u - s) / (r * (u - r))) * X r ω +
          (s * (s - r) / (u * (u - r))) * X u ω) := by
  rcases linear_regression_dichotomy hmeas hint hlin hZ with
    ⟨_, _, _, _, _, _, hbdd⟩ | ⟨hAB, hreg, _⟩
  · obtain ⟨u, hu, hunb⟩ := hunbdd; exact absurd (hbdd u hu) hunb
  · exact ⟨hAB, hreg⟩

end Classification

/-! ### 3. Brownian non-vacuity witnesses for bounded and unbounded regimes -/

section BrownianWitnesses

/-- Joint non-vacuity witness for the bounded generalized-harness regime: `canonicalBrownianProcess`
under `BrownianReal.canonicalLaw` with `A = 0, B = 0` simultaneously satisfies every standing
hypothesis (including centeredness `∫ X_t = 0`) and the bounded classification conclusion with
unique parameters `α = 0, ρ = 0`. -/
theorem canonicalBrownian_satisfies_linearReg :
    let X := canonicalBrownianProcess
    let P := BrownianReal.canonicalLaw
    let A : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsProbabilityMeasure P ∧
    (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
    (∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s]) ∧
    (∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω) ∧
    (∀ u : ℝ, 0 < u → Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u)) ∧
    (∃ α ≥ (0 : ℝ), ∃ ρ ∈ Set.Icc (0 : ℝ) 1, α = 0 ∧ ρ = 0 ∧
      let b : ℝ → ℝ → ℝ := fun x y ↦ α * x * y + ρ * (x + y) + 1 - ρ
      (∀ r u : ℝ, 0 < r → r < u →
        0 < b r u ∧ A r u = (α * u + ρ) / b r u ∧ B r u = -(α * r + ρ) / b r u) ∧
      (∀ r s u : ℝ, 0 < r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) * b s u / ((u - r) * b r u)) * X r ω +
            ((s - r) * b r s / ((u - r) * b r u)) * X u ω)) := by
  intro X P A B
  have hsq := isStandardQuadraticHarness_canonicalBrownian
  have hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t) := hsq.1.1
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P := hsq.1.2.1
  have hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s] :=
    fun _ _ hr hrs ↦ aeLinearIndep_two_canonicalBrownian hr hrs
  have hZ0 := (isHarness_iff_condExp_slope_diff_eq_zero hmeas hint).mp hsq.1
  have hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω :=
    fun r s u hr hrs hsu ↦ by
      filter_upwards [hZ0 r s u hr.le hrs hsu] with ω hω; simpa [A, B] using hω
  have hbdd : ∀ u : ℝ, 0 < u → Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u) :=
    fun _ _ ↦ (Bornology.isBounded_singleton (x := (0 : ℝ))).subset
      (Set.image_subset_iff.mpr fun _ _ ↦ rfl)
  obtain ⟨α, hα, ρ, hρ, hAB, hreg⟩ :=
    linear_regression_generalized_bounded hmeas hint hlin hZ ⟨1, zero_lt_one, hbdd 1 zero_lt_one⟩
  obtain ⟨hb12, hA12, _⟩ := hAB 1 2 zero_lt_one one_lt_two; dsimp only [A] at hA12
  have hnum0 : α * 2 + ρ = 0 := (div_eq_zero_iff.mp hA12.symm).resolve_right hb12.ne'
  exact ⟨inferInstance, hmeas, hint, hsq.2.2.1, hlin, hZ, hbdd, α, hα, ρ, hρ,
    by linarith [hα, hρ.1], by linarith [hα, hρ.1], hAB, hreg⟩

/-- Joint non-vacuity witness for the unbounded generalized-harness regime:
`X t ω = t * canonicalBrownianProcess t ω` under `BrownianReal.canonicalLaw` with
`A r u = 1 / r` and `B r u = -1 / u` simultaneously satisfies all standing hypotheses and the
unbounded regression formula. -/
theorem scaledCanonicalBrownian_satisfies_linearReg_unbounded :
    let X : ℝ → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ t * canonicalBrownianProcess t ω
    let P := BrownianReal.canonicalLaw
    let A : ℝ → ℝ → ℝ := fun r _ ↦ 1 / r
    let B : ℝ → ℝ → ℝ := fun _ u ↦ -1 / u
    IsProbabilityMeasure P ∧
    (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
    (∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s]) ∧
    (∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω) ∧
    (∀ u : ℝ, 0 < u → ¬ Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u)) ∧
    ((∀ r u : ℝ, 0 < r → r < u → A r u = 1 / r ∧ B r u = -1 / u) ∧
      (∀ r s u : ℝ, 0 < r → r < s → s < u →
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ (s * (u - s) / (r * (u - r))) * X r ω +
            (s * (s - r) / (u * (u - r))) * X u ω)) := by
  intro X P A B
  let Y := canonicalBrownianProcess
  have hsq := isStandardQuadraticHarness_canonicalBrownian
  have hY_meas : ∀ t : ℝ, 0 ≤ t → Measurable (Y t) := hsq.1.1
  have hY_int : ∀ t : ℝ, 0 ≤ t → Integrable (Y t) P := hsq.1.2.1
  have hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t) := fun t ht ↦ (hY_meas t ht).const_mul t
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P := fun t ht ↦ (hY_int t ht).const_mul t
  have hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0 := fun t ht ↦ by
    dsimp only [X]; rw [integral_const_mul, hsq.2.2.1 t ht, mul_zero]
  have hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s] := fun r s hr hrs c hc ↦ by
    let d : Fin 2 → ℝ := ![c 0 * r, c 1 * s]
    have hd0 : d = 0 := aeLinearIndep_two_canonicalBrownian hr hrs d
      (by filter_upwards [hc] with ω hω; simpa [d, X, Fin.sum_univ_two, mul_assoc] using hω)
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (congr_fun hd0 0)).resolve_right hr.ne'
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (congr_fun hd0 1)).resolve_right (hr.trans hrs).ne'
    ext i; fin_cases i <;> simp [hc0, hc1]
  have hce_eq : ∀ {r u : ℝ}, 0 < r → r < u → ∀ f : (ℝ≥0 → ℝ) → ℝ,
      P[f | pastFutureSigma X r u] =ᵐ[P] P[f | pastFutureSigma Y r u] := fun {r u} hr hru f ↦ by
    have hu : 0 < u := hr.trans hru
    have hm12 : pastFutureSigma X r u ≤ pastFutureSigma Y r u :=
      iSup₂_le fun t ht ↦ ((measurable_eval_pastFutureSigma Y ht).const_mul t).comap_le
    have hm2_nc : pastFutureSigma Y r u ≤ nullCompleteSigma (pastFutureSigma X r u) P := by
      refine iSup₂_le fun t ht ↦ ?_
      rcases eq_or_lt_of_le (ht.elim And.left (le_trans hu.le)) with rfl | ht_pos
      · rintro _ ⟨S, hS, rfl⟩
        refine (measurableSet_nullCompleteSigma_iff _ _ _).mpr ⟨hY_meas 0 le_rfl hS,
          (fun _ ↦ (0 : ℝ)) ⁻¹' S,
          @measurable_const ℝ (ℝ≥0 → ℝ) _ (pastFutureSigma X r u) (0 : ℝ) S hS, ?_⟩
        filter_upwards [hsq.ae_eq_zero_at_zero] with ω hω
        change Y 0 ω = 0 at hω; simp [hω]
      · have hYt_eq : Y t = fun ω ↦ t⁻¹ * X t ω := by
          ext ω; dsimp only [X, Y]; exact (inv_mul_cancel_left₀ ht_pos.ne' _).symm
        rw [hYt_eq]
        exact ((measurable_eval_pastFutureSigma X ht).const_mul t⁻¹).comap_le.trans
          (le_nullCompleteSigma (pastFutureSigma_le hmeas hu.le) P)
    exact (TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq hm12
      (pastFutureSigma_le hY_meas hu.le)
      fun s hs ↦ ((measurableSet_nullCompleteSigma_iff _ _ s).mp (hm2_nc s hs)).2).symm
  have hZY := (isHarness_iff_condExp_slope_diff_eq_zero hY_meas hY_int).mp hsq.1
  have hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω := by
    intro r s u hr hrs hsu
    have hru : r < u := hrs.trans hsu
    have hs : 0 < s := hr.trans hrs
    have hu : 0 < u := hr.trans hru
    let ZY : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ (Y s ω - Y r ω) / (s - r) - (Y u ω - Y s ω) / (u - s)
    let M : (ℝ≥0 → ℝ) → ℝ := fun ω ↦ A r u * X r ω + B r u * X u ω
    have hZY_int : Integrable ZY P := (((hY_int s hs.le).sub (hY_int r hr.le)).div_const _).sub
      (((hY_int u hu.le).sub (hY_int s hs.le)).div_const _)
    have hM_int : Integrable M P := ((hint r hr.le).const_mul _).add ((hint u hu.le).const_mul _)
    have hM_ce : P[M | pastFutureSigma Y r u] = M :=
      condExp_of_stronglyMeasurable (pastFutureSigma_le hY_meas hu.le)
        ((((measurable_eval_pastFutureSigma Y (Or.inl ⟨hr.le, le_rfl⟩)).const_mul r).const_mul
          (A r u)).add (((measurable_eval_pastFutureSigma Y (Or.inr le_rfl)).const_mul
            u).const_mul (B r u))).stronglyMeasurable hM_int
    have hg_eq : (fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s)) = s • ZY + M := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X, Y, ZY, M, A, B]
      field_simp [hr.ne', hu.ne', (sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne']; ring
    refine (hce_eq hr hru _).trans ?_; rw [hg_eq]
    filter_upwards [condExp_add (hZY_int.smul s) hM_int (pastFutureSigma Y r u),
      condExp_smul s ZY (pastFutureSigma Y r u), hZY r s u hr.le hrs hsu] with ω ha hsm hz
    rw [ha, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply, mul_zero,
      zero_add, hM_ce]
  have hunbdd : ∀ u : ℝ, 0 < u → ¬ Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u) :=
    fun _ hu ↦ not_isBounded_inv_Ioc (fun _ _ _ _ ↦ rfl) hu
  exact ⟨inferInstance, hmeas, hint, hmean, hlin, hZ, hunbdd,
    linear_regression_generalized_unbounded hmeas hint hlin hZ
      ⟨1, zero_lt_one, hunbdd 1 zero_lt_one⟩⟩

end BrownianWitnesses

end Papers.arxiv_2007_03082
