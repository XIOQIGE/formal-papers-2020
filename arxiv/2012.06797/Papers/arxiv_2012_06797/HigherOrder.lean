module

public import Papers.arxiv_2012_06797.ContinuousShadowing
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Higher-Order Nonautonomous Shadowing

Formalization of Section 5 (lines 731–802) of `arXiv:2012.06797v1`: reduction
of the second-order semilinear differential equation `x'' = A(t) x' + B(t) x + f(t, x', x)` on
`[0, ∞)` in a Banach space `X` to a first-order companion system on `WithLp 1 (X × X)` equipped
with the `L¹` product norm `‖(x₁, x₂)‖ = ‖x₁‖ + ‖x₂‖`, together with the second-order shadowing
corollaries (Corollary 5.1) under a `(μ, ν)`-dichotomy (`P₃ = 0`).

Note on equation (5.5) (line 758 of the source): the statement displays `sup_{t ≥ 0}` on the
left-hand side against the `t`-dependent bound `δ * μ'(t) / (μ(t) ν(t)^d)` as a typographical
carryover from the exponential case, whereas the proof on lines 780–784 invokes the pointwise
pseudo-trajectory bound `∀ t ≥ 0, ‖...‖ ≤ δ * μ'(t) / (μ(t) ν(t)^d)`. We formalize the pointwise
form in `secondOrder_shadowing_of_small` and `secondOrder_shadowing`, as well as the literal
`sSup` corollary in `secondOrder_shadowing_of_sup_pseudo`.

## Main declarations

- `Papers.arxiv_2012_06797.companionOp`, `Papers.arxiv_2012_06797.continuousOn_companionOp`:
  companion linear operator `(x₁, x₂) ↦ (A(t) x₁ + B(t) x₂, x₁)` on `WithLp 1 (X × X)` and its
  continuity on `[0, ∞)`.
- `Papers.arxiv_2012_06797.secondOrderNonlinLift`,
  `Papers.arxiv_2012_06797.continuousOn_secondOrderNonlinLift`,
  `Papers.arxiv_2012_06797.norm_secondOrderNonlinLift_sub_le`: lift `(x₁, x₂) ↦ (f(t, x₁, x₂), 0)`
  to `WithLp 1 (X × X)`, continuity on `[0, ∞) × WithLp 1 (X × X)`, and Lipschitz transfer.
- `Papers.arxiv_2012_06797.hasDerivWithinAt_statePair`,
  `Papers.arxiv_2012_06797.snd_solves_secondOrder_of_companion`: derivative bridge between twice
  differentiable maps `y : [0, ∞) → X` and their state pairs `(y', y) : [0, ∞) → WithLp 1 (X × X)`.
- `Papers.arxiv_2012_06797.secondOrder_shadowing_of_small`,
  `Papers.arxiv_2012_06797.secondOrder_shadowing`,
  `Papers.arxiv_2012_06797.secondOrder_shadowing_of_sup_pseudo`: second-order shadowing corollaries.

## Source correspondence

- `main.tex`, Section 5 (lines 731–802):
  - Companion linear system (equation (5.3), lines 743–750): `Papers.arxiv_2012_06797.companionOp`,
    `Papers.arxiv_2012_06797.continuousOn_companionOp`.
  - Nonlinear lift (equation (5.7), lines 771–779):
    `Papers.arxiv_2012_06797.secondOrderNonlinLift`,
    `Papers.arxiv_2012_06797.continuousOn_secondOrderNonlinLift`,
    `Papers.arxiv_2012_06797.norm_secondOrderNonlinLift_sub_le`.
  - State-pair correspondence (lines 767–792): `Papers.arxiv_2012_06797.hasDerivWithinAt_statePair`,
    `Papers.arxiv_2012_06797.snd_solves_secondOrder_of_companion`.
  - Corollary 5.1 (lines 751–793):
    `Papers.arxiv_2012_06797.secondOrder_shadowing_of_small`,
    `Papers.arxiv_2012_06797.secondOrder_shadowing`,
    `Papers.arxiv_2012_06797.secondOrder_shadowing_of_sup_pseudo`.
-/

public section

open Set

namespace Papers.arxiv_2012_06797

/-! ### 1. Companion first-order system and derivative bridges on `WithLp 1 (X × X)` -/

section CompanionSystem

section CompanionOp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Companion linear operator `C(t) (x₁, x₂) = (A(t) x₁ + B(t) x₂, x₁)` on `WithLp 1 (X × X)`
associated with the second-order linear equation `x'' = A(t) x' + B(t) x`. -/
@[expose] def companionOp (A B : ℝ → X →L[ℝ] X) (t : ℝ) :
    WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ X X).symm.toContinuousLinearMap.comp
    (((A t).comp (WithLp.fstL 1 ℝ X X) + (B t).comp (WithLp.sndL 1 ℝ X X)).prod
      (WithLp.fstL 1 ℝ X X))

lemma companionOp_def (A B : ℝ → X →L[ℝ] X) (t : ℝ) :
    companionOp A B t =
      (WithLp.prodContinuousLinearEquiv 1 ℝ X X).symm.toContinuousLinearMap.comp
        (((A t).comp (WithLp.fstL 1 ℝ X X) + (B t).comp (WithLp.sndL 1 ℝ X X)).prod
          (WithLp.fstL 1 ℝ X X)) := rfl

lemma companionOp_apply (A B : ℝ → X →L[ℝ] X) (t : ℝ) (z : WithLp 1 (X × X)) :
    companionOp A B t z = WithLp.toLp 1 (A t z.fst + B t z.snd, z.fst) := rfl

@[simp, grind =]
lemma companionOp_fst (A B : ℝ → X →L[ℝ] X) (t : ℝ) (z : WithLp 1 (X × X)) :
    (companionOp A B t z).fst = A t z.fst + B t z.snd := rfl

@[simp, grind =]
lemma companionOp_snd (A B : ℝ → X →L[ℝ] X) (t : ℝ) (z : WithLp 1 (X × X)) :
    (companionOp A B t z).snd = z.fst := rfl

/-- Continuity of `t ↦ companionOp A B t` on `[0, ∞)` from continuity of `A` and `B`. -/
theorem continuousOn_companionOp {A B : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (companionOp A B) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ₁, hδ₁, hA'⟩ := Metric.continuousOn_iff.mp hA t ht (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hB'⟩ := Metric.continuousOn_iff.mp hB t ht (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst ↦ ?_⟩
  have hAs : ‖A s - A t‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hA' s hs (hst.trans_le (min_le_left _ _))
  have hBs : ‖B s - B t‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hB' s hs (hst.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  have hop : ‖companionOp A B s - companionOp A B t‖ ≤ ‖A s - A t‖ + ‖B s - B t‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      fun z ↦ ?_
    rw [sub_apply, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
      companionOp_fst, companionOp_fst, companionOp_snd, companionOp_snd, sub_self, norm_zero,
      add_zero]
    have hdiff : A s z.fst + B s z.snd - (A t z.fst + B t z.snd) =
        (A s - A t) z.fst + (B s - B t) z.snd := by
      simp only [sub_apply]; abel
    rw [hdiff]
    calc ‖(A s - A t) z.fst + (B s - B t) z.snd‖
        ≤ ‖(A s - A t) z.fst‖ + ‖(B s - B t) z.snd‖ := norm_add_le _ _
      _ ≤ ‖A s - A t‖ * ‖z.fst‖ + ‖B s - B t‖ * ‖z.snd‖ :=
          add_le_add ((A s - A t).le_opNorm _) ((B s - B t).le_opNorm _)
      _ ≤ (‖A s - A t‖ + ‖B s - B t‖) * ‖z.fst‖ +
            (‖A s - A t‖ + ‖B s - B t‖) * ‖z.snd‖ := by
          gcongr
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact le_add_of_nonneg_left (norm_nonneg _)
      _ = (‖A s - A t‖ + ‖B s - B t‖) * ‖z‖ := by
          rw [WithLp.prod_norm_eq_of_L1]; ring
  exact hop.trans_lt (by linarith)

end CompanionOp

section NonlinLift

/-- Lift of a second-order nonlinearity `f : ℝ → X → X → X` to `WithLp 1 (X × X)`, mapping
`(x₁, x₂) ↦ (f(t, x₁, x₂), 0)`. -/
@[expose] def secondOrderNonlinLift {X : Type*} [Zero X] (f : ℝ → X → X → X) (t : ℝ)
    (z : WithLp 1 (X × X)) : WithLp 1 (X × X) :=
  WithLp.toLp 1 (f t z.fst z.snd, 0)

lemma secondOrderNonlinLift_def {X : Type*} [Zero X] (f : ℝ → X → X → X) (t : ℝ)
    (z : WithLp 1 (X × X)) :
    secondOrderNonlinLift f t z = WithLp.toLp 1 (f t z.fst z.snd, 0) := rfl

@[simp, grind =]
lemma secondOrderNonlinLift_fst {X : Type*} [Zero X] (f : ℝ → X → X → X) (t : ℝ)
    (z : WithLp 1 (X × X)) : (secondOrderNonlinLift f t z).fst = f t z.fst z.snd := rfl

@[simp, grind =]
lemma secondOrderNonlinLift_snd {X : Type*} [Zero X] (f : ℝ → X → X → X) (t : ℝ)
    (z : WithLp 1 (X × X)) : (secondOrderNonlinLift f t z).snd = 0 := rfl

/-- Continuity of `(t, z) ↦ secondOrderNonlinLift f t z` on `[0, ∞) × WithLp 1 (X × X)` from
continuity of `f` on `[0, ∞) × X × X`. -/
theorem continuousOn_secondOrderNonlinLift {X : Type*} [TopologicalSpace X] [Zero X]
    {f : ℝ → X → X → X}
    (hf : ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × WithLp 1 (X × X) ↦ secondOrderNonlinLift f p.1 p.2)
      (Ici 0 ×ˢ univ) := by
  have hmap : Continuous (fun p : ℝ × WithLp 1 (X × X) ↦ (p.1, WithLp.ofLp p.2)) :=
    continuous_fst.prodMk ((WithLp.prod_continuous_ofLp 1 X X).comp continuous_snd)
  have hf' : ContinuousOn (fun p : ℝ × WithLp 1 (X × X) ↦ f p.1 p.2.fst p.2.snd)
      (Ici 0 ×ˢ univ) :=
    hf.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
  exact (WithLp.prod_continuous_toLp 1 X X).comp_continuousOn (hf'.prodMk continuousOn_const)

/-- Lipschitz transfer for `secondOrderNonlinLift`: a bound on `‖f t z₁.1 z₁.2 - f t z₂.1 z₂.2‖`
in terms of `‖z₁.1 - z₂.1‖ + ‖z₁.2 - z₂.2‖` transfers to `WithLp 1 (X × X)`. -/
theorem norm_secondOrderNonlinLift_sub_le {X : Type*} [NormedAddCommGroup X] {f : ℝ → X → X → X}
    {α : ℝ} {t : ℝ} {z₁ z₂ : WithLp 1 (X × X)}
    (hf : ‖f t z₁.fst z₁.snd - f t z₂.fst z₂.snd‖ ≤
      α * (‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖)) :
    ‖secondOrderNonlinLift f t z₁ - secondOrderNonlinLift f t z₂‖ ≤ α * ‖z₁ - z₂‖ := by
  rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
    secondOrderNonlinLift_fst, secondOrderNonlinLift_fst,
    secondOrderNonlinLift_snd, secondOrderNonlinLift_snd, sub_zero, norm_zero, add_zero]
  refine hf.trans_eq ?_
  rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]

end NonlinLift

section DerivativeBridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- State-pair derivative bridge on `[0, ∞)`: if `y` is twice differentiable on `[0, ∞)`, then
`w(t) = (y'(t), y(t))` in `WithLp 1 (X × X)` has derivative `(y''(t), y'(t))` within `[0, ∞)`. -/
theorem hasDerivWithinAt_statePair {y : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hy' : DifferentiableOn ℝ (derivWithin y (Ici 0)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ WithLp.toLp 1 (derivWithin y (Ici 0) τ, y τ))
      (WithLp.toLp 1 (derivWithin (derivWithin y (Ici 0)) (Ici 0) t, derivWithin y (Ici 0) t))
      (Ici 0) t := by
  have h1 : HasDerivWithinAt (derivWithin y (Ici 0))
      (derivWithin (derivWithin y (Ici 0)) (Ici 0) t) (Ici 0) t := (hy' t ht).hasDerivWithinAt
  have h2 : HasDerivWithinAt y (derivWithin y (Ici 0) t) (Ici 0) t := (hy t ht).hasDerivWithinAt
  exact ((WithLp.prodContinuousLinearEquiv 1 ℝ X X).symm.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivWithinAt t (h1.prodMk h2)

/-- Reduction of a first-order companion ODE solution `z' = C(t) z + (f(t, z₁, z₂), 0)` on
`WithLp 1 (X × X)` to a twice-differentiable solution `x(t) = z(t).snd` of the second-order
equation `x'' = A(t) x' + B(t) x + f(t, x', x)` on `[0, ∞)`. -/
theorem snd_solves_secondOrder_of_companion {A B : ℝ → X →L[ℝ] X} {f : ℝ → X → X → X}
    {z : ℝ → WithLp 1 (X × X)} (hz_diff : DifferentiableOn ℝ z (Ici 0))
    (hz_sol : ∀ t ≥ 0, derivWithin z (Ici 0) t =
      companionOp A B t (z t) + secondOrderNonlinLift f t (z t)) :
    let x : ℝ → X := fun t ↦ (z t).snd
    DifferentiableOn ℝ x (Ici 0) ∧
      DifferentiableOn ℝ (derivWithin x (Ici 0)) (Ici 0) ∧
      (∀ t ≥ 0, derivWithin x (Ici 0) t = (z t).fst) ∧
      (∀ t ≥ 0, derivWithin (derivWithin x (Ici 0)) (Ici 0) t =
        A t (derivWithin x (Ici 0) t) + B t (x t) + f t (derivWithin x (Ici 0) t) (x t)) := by
  intro x
  have hz_deriv : ∀ t ≥ 0, HasDerivWithinAt z
      (companionOp A B t (z t) + secondOrderNonlinLift f t (z t)) (Ici 0) t := fun t ht ↦ by
    rw [← hz_sol t ht]; exact (hz_diff t ht).hasDerivWithinAt
  have hx_hasDeriv : ∀ t ≥ 0, HasDerivWithinAt x ((z t).fst) (Ici 0) t := fun t ht ↦ by
    have hd := (WithLp.sndL 1 ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t (hz_deriv t ht)
    simpa only [Function.comp_def, WithLp.sndL_apply, WithLp.add_snd,
      companionOp_snd, secondOrderNonlinLift_snd, add_zero] using hd
  have hx_diff : DifferentiableOn ℝ x (Ici 0) := fun t ht ↦
    (hx_hasDeriv t ht).differentiableWithinAt
  have hx_deriv : ∀ t ≥ 0, derivWithin x (Ici 0) t = (z t).fst := fun t ht ↦
    (hx_hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hx'_hasDeriv : ∀ t ≥ 0, HasDerivWithinAt (derivWithin x (Ici 0))
      (A t (derivWithin x (Ici 0) t) + B t (x t) + f t (derivWithin x (Ici 0) t) (x t))
      (Ici 0) t := fun t ht ↦ by
    have hd := (WithLp.fstL 1 ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t (hz_deriv t ht)
    simp only [Function.comp_def, WithLp.fstL_apply, WithLp.add_fst,
      companionOp_fst, secondOrderNonlinLift_fst] at hd
    have hcongr := hd.congr_of_mem (fun τ hτ ↦ hx_deriv τ hτ) ht
    rwa [hx_deriv t ht]
  refine ⟨hx_diff, fun t ht ↦ (hx'_hasDeriv t ht).differentiableWithinAt, hx_deriv,
    fun t ht ↦ (hx'_hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩

end DerivativeBridges

end CompanionSystem

/-! ### 2. Second-order nonautonomous shadowing corollaries -/

section SecondOrderShadowing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Second-order nonautonomous shadowing theorem on `[0, ∞)` under the explicit smallness
condition `c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1`: if the companion first-order system
`z' = C(t) z` admits a `(μ, ν)`-dichotomy (`P₃ = 0`) and `f` satisfies the Lipschitz estimate in
`(x', x)` with respect to the `L¹` product norm, then every twice-differentiable `δ`-pseudo-solution
`y` is `C¹`-shadowed within `C * δ` by an exact solution `x` of
`x'' = A(t) x' + B(t) x + f(t, x', x)`. -/
theorem secondOrder_shadowing_of_small
    {A B : ℝ → X →L[ℝ] X}
    {T : ℝ → ℝ → WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X)}
    {P₁ P₂ : ℝ → WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X)}
    {f : ℝ → X → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hf : ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ))
    (hT : IsHalfLineODEEvol (companionOp A B) T)
    (hμ : IsHalfLineMuRate μ)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 μ ν D lam d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ x₁' x₂' : X,
      ‖f t x₁ x₂ - f t x₁' x₂'‖ ≤
        c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖))
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X,
      DifferentiableOn ℝ y (Ici 0) →
      DifferentiableOn ℝ (derivWithin y (Ici 0)) (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin (derivWithin y (Ici 0)) (Ici 0) t -
          A t (derivWithin y (Ici 0) t) - B t (y t) -
          f t (derivWithin y (Ici 0) t) (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        DifferentiableOn ℝ (derivWithin x (Ici 0)) (Ici 0) ∧
        (∀ t ≥ 0, derivWithin (derivWithin x (Ici 0)) (Ici 0) t =
          A t (derivWithin x (Ici 0) t) + B t (x t) +
            f t (derivWithin x (Ici 0) t) (x t)) ∧
        (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - derivWithin y (Ici 0) t‖ +
          ‖x t - y t‖ ≤ C * δ) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  obtain ⟨C, hC_pos, hshad⟩ := continuous_shadowing (continuousOn_companionOp hA hB) hT
    (continuousOn_secondOrderNonlinLift hf) hμ htrich (fun _ _ ↦ rfl) hc
    (fun t ht z₁ z₂ ↦ norm_secondOrderNonlinLift_sub_le (hf_lip t ht z₁.fst z₁.snd z₂.fst z₂.snd))
    hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy' hy_pseudo ↦ ?_⟩
  let w : ℝ → WithLp 1 (X × X) := fun t ↦ WithLp.toLp 1 (derivWithin y (Ici 0) t, y t)
  have hw_diff : DifferentiableOn ℝ w (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_statePair hy hy' ht).differentiableWithinAt
  have hw_pseudo : ∀ t ≥ 0,
      ‖derivWithin w (Ici 0) t - companionOp A B t (w t) - secondOrderNonlinLift f t (w t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) := fun t ht ↦ by
    rw [(hasDerivWithinAt_statePair hy hy' ht).derivWithin (uniqueDiffOn_Ici 0 t ht),
      WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_fst, WithLp.sub_snd, WithLp.sub_snd]
    simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, companionOp_fst, companionOp_snd,
      secondOrderNonlinLift_fst, secondOrderNonlinLift_snd, sub_self, norm_zero,
      add_zero, sub_add_eq_sub_sub]
    exact hy_pseudo t ht
  obtain ⟨z, hz_diff, hz_sol, hz_bd⟩ := hshad δ hδ w hw_diff hw_pseudo
  obtain ⟨hx_diff, hx'_diff, hx_deriv, hx_sol⟩ :=
    snd_solves_secondOrder_of_companion hz_diff hz_sol
  refine ⟨fun t ↦ (z t).snd, hx_diff, hx'_diff, hx_sol, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hb := hz_bd t ht
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at hb
    simpa only [w, WithLp.toLp_fst, WithLp.toLp_snd, hx_deriv t ht] using hb
  · have hb := hz_bd t ht
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at hb
    simpa only [w, WithLp.toLp_snd] using (le_add_of_nonneg_left (norm_nonneg _)).trans hb

/-- Second-order nonautonomous shadowing corollary on `[0, ∞)`: if the companion first-order
system `z' = C(t) z` admits a `(μ, ν)`-dichotomy (`P₃ = 0`), then for every sufficiently small
nonlinearity Lipschitz constant `c ≥ 0` there exists `C > 0` such that every twice-differentiable
`δ`-pseudo-solution `y` is `C¹`-shadowed within `C * δ` by an exact solution `x` of
`x'' = A(t) x' + B(t) x + f(t, x', x)`. -/
theorem secondOrder_shadowing
    {A B : ℝ → X →L[ℝ] X}
    {T : ℝ → ℝ → WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X)}
    {P₁ P₂ : ℝ → WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X)}
    {μ ν : ℝ → ℝ} {D lam d : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hT : IsHalfLineODEEvol (companionOp A B) T)
    (hμ : IsHalfLineMuRate μ)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 μ ν D lam d) :
    ∃ c₀ > 0, ∀ ⦃c : ℝ⦄, 0 ≤ c → c < c₀ →
      ∀ {f : ℝ → X → X → X},
        ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) →
        (∀ t ≥ 0, ∀ x₁ x₂ x₁' x₂' : X,
          ‖f t x₁ x₂ - f t x₁' x₂'‖ ≤
            c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖)) →
        ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X,
          DifferentiableOn ℝ y (Ici 0) →
          DifferentiableOn ℝ (derivWithin y (Ici 0)) (Ici 0) →
          (∀ t ≥ 0, ‖derivWithin (derivWithin y (Ici 0)) (Ici 0) t -
              A t (derivWithin y (Ici 0) t) - B t (y t) -
              f t (derivWithin y (Ici 0) t) (y t)‖ ≤
            δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
          ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
            DifferentiableOn ℝ (derivWithin x (Ici 0)) (Ici 0) ∧
            (∀ t ≥ 0, derivWithin (derivWithin x (Ici 0)) (Ici 0) t =
              A t (derivWithin x (Ici 0) t) + B t (x t) +
                f t (derivWithin x (Ici 0) t) (x t)) ∧
            (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - derivWithin y (Ici 0) t‖ +
              ‖x t - y t‖ ≤ C * δ) ∧
            (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  have hD := htrich.D_pos
  have hlam := htrich.lam_pos
  have hden : 0 < (2 * D + 1) + 2 * D * lam⁻¹ := by positivity
  refine ⟨((2 * D + 1) + 2 * D * lam⁻¹)⁻¹, inv_pos.mpr hden, fun c hc hcc f hf hf_lip ↦ ?_⟩
  have hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1 := by
    calc c * (2 * D + 1) + 2 * c * D * lam⁻¹
        = c * ((2 * D + 1) + 2 * D * lam⁻¹) := by ring
      _ < ((2 * D + 1) + 2 * D * lam⁻¹)⁻¹ * ((2 * D + 1) + 2 * D * lam⁻¹) :=
          mul_lt_mul_of_pos_right hcc hden
      _ = 1 := inv_mul_cancel₀ hden.ne'
  exact secondOrder_shadowing_of_small hA hB hf hT hμ htrich hc hf_lip hq

/-- Second-order nonautonomous shadowing under the global supremum pseudo-trajectory assumption on
`[0, ∞)`: any bounded-above `δ`-pseudo-solution whose supremum defect is bounded by
`δ * μ'(t) / (μ(t) ν(t)^d)` is `C¹`-shadowed within `C * δ` by an exact solution. -/
theorem secondOrder_shadowing_of_sup_pseudo
    {A B : ℝ → X →L[ℝ] X}
    {T : ℝ → ℝ → WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X)}
    {P₁ P₂ : ℝ → WithLp 1 (X × X) →L[ℝ] WithLp 1 (X × X)}
    {f : ℝ → X → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hf : ContinuousOn (fun p : ℝ × X × X ↦ f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ))
    (hT : IsHalfLineODEEvol (companionOp A B) T)
    (hμ : IsHalfLineMuRate μ)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 μ ν D lam d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ x₁' x₂' : X,
      ‖f t x₁ x₂ - f t x₁' x₂'‖ ≤
        c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖))
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X,
      DifferentiableOn ℝ y (Ici 0) →
      DifferentiableOn ℝ (derivWithin y (Ici 0)) (Ici 0) →
      BddAbove ((fun s : ℝ ↦ ‖derivWithin (derivWithin y (Ici 0)) (Ici 0) s -
          A s (derivWithin y (Ici 0) s) - B s (y s) -
          f s (derivWithin y (Ici 0) s) (y s)‖) '' Ici 0) →
      (∀ t ≥ 0, sSup ((fun s : ℝ ↦ ‖derivWithin (derivWithin y (Ici 0)) (Ici 0) s -
          A s (derivWithin y (Ici 0) s) - B s (y s) -
          f s (derivWithin y (Ici 0) s) (y s)‖) '' Ici 0) ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        DifferentiableOn ℝ (derivWithin x (Ici 0)) (Ici 0) ∧
        (∀ t ≥ 0, derivWithin (derivWithin x (Ici 0)) (Ici 0) t =
          A t (derivWithin x (Ici 0) t) + B t (x t) +
            f t (derivWithin x (Ici 0) t) (x t)) ∧
        (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - derivWithin y (Ici 0) t‖ +
          ‖x t - y t‖ ≤ C * δ) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  obtain ⟨C, hC_pos, hshad⟩ :=
    secondOrder_shadowing_of_small hA hB hf hT hμ htrich hc hf_lip hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy' hbdd hsup ↦ hshad δ hδ y hy hy' fun t ht ↦ ?_⟩
  exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans (hsup t ht)

end SecondOrderShadowing

/-! ### 3. Non-vacuity witness on `X = ℝ` -/

section Witness

private noncomputable def witnessProj₁ :
    WithLp 1 (ℝ × ℝ) →L[ℝ] WithLp 1 (ℝ × ℝ) where
  toFun z := WithLp.toLp 1 ((z.fst - z.snd) / 2, -((z.fst - z.snd) / 2))
  map_add' x y := by
    rw [← WithLp.toLp_add]; congr 1; ext <;> simp <;> ring
  map_smul' r x := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]; congr 1; ext <;> simp <;> ring
  cont := (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp <|
    (((WithLp.continuous_fst 1 ℝ ℝ).sub
      (WithLp.continuous_snd 1 ℝ ℝ)).div_const 2).prodMk
    (((WithLp.continuous_fst 1 ℝ ℝ).sub
      (WithLp.continuous_snd 1 ℝ ℝ)).div_const 2).neg

private noncomputable def witnessProj₂ :
    WithLp 1 (ℝ × ℝ) →L[ℝ] WithLp 1 (ℝ × ℝ) where
  toFun z := WithLp.toLp 1 ((z.fst + z.snd) / 2, (z.fst + z.snd) / 2)
  map_add' x y := by
    rw [← WithLp.toLp_add]; congr 1; ext <;> simp <;> ring
  map_smul' r x := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]; congr 1; ext <;> simp <;> ring
  cont := (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp <|
    (((WithLp.continuous_fst 1 ℝ ℝ).add
      (WithLp.continuous_snd 1 ℝ ℝ)).div_const 2).prodMk
    (((WithLp.continuous_fst 1 ℝ ℝ).add
      (WithLp.continuous_snd 1 ℝ ℝ)).div_const 2)

private lemma witnessProj₁_fst (z : WithLp 1 (ℝ × ℝ)) :
    (witnessProj₁ z).fst = (z.fst - z.snd) / 2 := rfl

private lemma witnessProj₁_snd (z : WithLp 1 (ℝ × ℝ)) :
    (witnessProj₁ z).snd = -((z.fst - z.snd) / 2) := rfl

private lemma witnessProj₂_fst (z : WithLp 1 (ℝ × ℝ)) :
    (witnessProj₂ z).fst = (z.fst + z.snd) / 2 := rfl

private lemma witnessProj₂_snd (z : WithLp 1 (ℝ × ℝ)) :
    (witnessProj₂ z).snd = (z.fst + z.snd) / 2 := rfl

private noncomputable def witnessCompanionEvol (t s : ℝ) :
    WithLp 1 (ℝ × ℝ) →L[ℝ] WithLp 1 (ℝ × ℝ) :=
  Real.exp (-(t - s)) • witnessProj₁ + Real.exp (t - s) • witnessProj₂

private lemma witness_ext {z₁ z₂ : WithLp 1 (ℝ × ℝ)}
    (h1 : z₁.fst = z₂.fst) (h2 : z₁.snd = z₂.snd) : z₁ = z₂ :=
  WithLp.ofLp_injective 1 (Prod.ext h1 h2)

/-- Explicit half-line ODE propagator and `(Real.exp, 1)`-dichotomy on `WithLp 1 (ℝ × ℝ)` for
the companion system of `x'' = x` (`A = 0`, `B = id`), with `D = 1`, `lam = 1`, `d = 0`, and
nontrivial projections onto `span{(1, -1)}` and `span{(1, 1)}`. -/
private theorem companion_halfLineTrichotomy_witness :
    ∃ (T : ℝ → ℝ → WithLp 1 (ℝ × ℝ) →L[ℝ] WithLp 1 (ℝ × ℝ))
      (P₁ P₂ : ℝ → WithLp 1 (ℝ × ℝ) →L[ℝ] WithLp 1 (ℝ × ℝ)),
      IsHalfLineODEEvol
          (companionOp (0 : ℝ → ℝ →L[ℝ] ℝ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) T ∧
        HasHalfLineTrichotomyWith T P₁ P₂ 0 Real.exp (fun _ ↦ 1) 1 1 0 ∧
        P₁ 0 ≠ 0 ∧ P₂ 0 ≠ 0 := by
  have hsum : witnessProj₁ + witnessProj₂ = ContinuousLinearMap.id ℝ (WithLp 1 (ℝ × ℝ)) := by
    ext1 z; apply witness_ext <;>
      simp [witnessProj₁_fst, witnessProj₁_snd, witnessProj₂_fst, witnessProj₂_snd] <;> ring
  have h11 : witnessProj₁.comp witnessProj₁ = witnessProj₁ := by
    ext1 z; apply witness_ext <;> simp [witnessProj₁_fst, witnessProj₁_snd]
  have h22 : witnessProj₂.comp witnessProj₂ = witnessProj₂ := by
    ext1 z; apply witness_ext <;> simp [witnessProj₂_fst, witnessProj₂_snd]
  have h12 : witnessProj₁.comp witnessProj₂ = 0 := by
    ext1 z; apply witness_ext <;>
      simp [witnessProj₁_fst, witnessProj₁_snd, witnessProj₂_fst, witnessProj₂_snd]
  have h21 : witnessProj₂.comp witnessProj₁ = 0 := by
    ext1 z; apply witness_ext <;>
      simp [witnessProj₁_fst, witnessProj₁_snd, witnessProj₂_fst, witnessProj₂_snd]
  have hC1 : ∀ t, (companionOp (0 : ℝ → ℝ →L[ℝ] ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t).comp witnessProj₁ = -witnessProj₁ := fun t ↦ by
    ext1 z; apply witness_ext <;>
      simp [witnessProj₁_fst, witnessProj₁_snd]
  have hC2 : ∀ t, (companionOp (0 : ℝ → ℝ →L[ℝ] ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t).comp witnessProj₂ = witnessProj₂ := fun t ↦ by
    ext1 z; apply witness_ext <;>
      simp [witnessProj₂_fst, witnessProj₂_snd]
  have hnorm1 : ‖witnessProj₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1,
      witnessProj₁_fst, witnessProj₁_snd]
    simp only [Real.norm_eq_abs, abs_neg, abs_div, abs_two]
    calc |z.fst - z.snd| / 2 + |z.fst - z.snd| / 2
        = |z.fst - z.snd| := by ring
      _ ≤ |z.fst| + |z.snd| := abs_sub _ _
  have hnorm2 : ‖witnessProj₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1,
      witnessProj₂_fst, witnessProj₂_snd]
    simp only [Real.norm_eq_abs, abs_div, abs_two]
    calc |z.fst + z.snd| / 2 + |z.fst + z.snd| / 2
        = |z.fst + z.snd| := by ring
      _ ≤ |z.fst| + |z.snd| := abs_add_le _ _
  refine ⟨witnessCompanionEvol, fun _ ↦ witnessProj₁, fun _ ↦ witnessProj₂, ?_, ?_, ?_, ?_⟩
  · rw [isHalfLineODEEvol_iff]
    refine ⟨fun t _ ↦ ?_, fun t _ s _ ↦ ?_⟩
    · simp only [witnessCompanionEvol, sub_self, neg_zero, Real.exp_zero, one_smul, hsum]
    · have hd1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(τ - s))) (-Real.exp (-(t - s))) t := by
        simpa using (((hasDerivAt_id t).sub_const s).fun_neg).exp
      have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - s)) (Real.exp (t - s)) t := by
        simpa using ((hasDerivAt_id t).sub_const s).exp
      refine ((hd1.smul_const witnessProj₁).add
        (hd2.smul_const witnessProj₂)).hasDerivWithinAt.congr_deriv ?_
      simp only [witnessCompanionEvol, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        hC1 t, hC2 t, smul_neg, neg_smul]
  · rw [hasHalfLineTrichotomyWith_iff]
    refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ by simpa using hsum,
      fun _ _ ↦ ⟨h12, by simp, h21, by simp, by simp, by simp⟩,
      fun t _ s _ ↦ ⟨?_, ?_, by simp⟩,
      fun t _ s _ _ ↦ ?_, fun t _ s _ _ ↦ ?_⟩
    · simp only [witnessCompanionEvol, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, h11, h12, h21, smul_zero,
        add_zero]
    · simp only [witnessCompanionEvol, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, h12, h21, h22, smul_zero]
    · simp only [witnessCompanionEvol, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        h11, h21, smul_zero, add_zero]
      rw [Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub, ← Real.exp_mul, mul_neg_one,
        norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) hnorm1
    · simp only [witnessCompanionEvol, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        h12, h22, smul_zero, zero_add]
      rw [Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub, ← Real.exp_mul, mul_neg_one,
        show -(s - t) = t - s by ring, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) hnorm2
  · intro h0
    have h1 := congrArg (fun z : WithLp 1 (ℝ × ℝ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 1 (1, -1)))
    simp [witnessProj₁_fst] at h1
  · intro h0
    have h1 := congrArg (fun z : WithLp 1 (ℝ × ℝ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 1 (1, 1)))
    simp [witnessProj₂_fst] at h1

/-- Non-vacuity witness instantiating `secondOrder_shadowing_of_small` on `X = ℝ` for the
second-order equation `x'' = x + c * sin (x')` (`A = 0`, `B = id`) with `0 ≤ c` and `5 * c < 1`,
producing an unbounded exact solution shadowing `y(t) = Real.exp t` on `[0, ∞)`. -/
private theorem secondOrder_sin_shadowing_witness {c : ℝ} (hc : 0 ≤ c) (hq : 5 * c < 1) :
    ∃ C > 0, ∃ x : ℝ → ℝ,
      DifferentiableOn ℝ x (Ici 0) ∧
      DifferentiableOn ℝ (derivWithin x (Ici 0)) (Ici 0) ∧
      (∀ t ≥ 0, derivWithin (derivWithin x (Ici 0)) (Ici 0) t =
        x t + c * Real.sin (derivWithin x (Ici 0) t)) ∧
      (∀ t ≥ 0, |derivWithin x (Ici 0) t - Real.exp t| + |x t - Real.exp t| ≤ C) ∧
      (∀ t ≥ 0, |x t - Real.exp t| ≤ C) ∧
      x ≠ 0 := by
  obtain ⟨T, P₁, P₂, hT, htrich, -, -⟩ := companion_halfLineTrichotomy_witness
  let A₀ : ℝ → ℝ →L[ℝ] ℝ := 0
  let B₀ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let f₀ : ℝ → ℝ → ℝ → ℝ := fun _ x₁ _ ↦ c * Real.sin x₁
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f₀ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
      ).continuousOn
  have hderiv_exp : ∀ t ≥ 0, derivWithin Real.exp (Ici 0) t = Real.exp t := fun t ht ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ x₁' x₂' : ℝ,
      ‖f₀ t x₁ x₂ - f₀ t x₁' x₂'‖ ≤
        c * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) *
          (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖) := fun t ht x₁ x₂ x₁' x₂' ↦ by
    rw [hderiv_exp t ht, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos t).ne',
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |c * Real.sin x₁ - c * Real.sin x₁'|
        = c * |Real.sin x₁ - Real.sin x₁'| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      _ ≤ c * |x₁ - x₁'| := mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hc
      _ ≤ c * (|x₁ - x₁'| + |x₂ - x₂'|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc
  have hq' : c * (2 * 1 + 1) + 2 * c * 1 * (1 : ℝ)⁻¹ < 1 := by linarith
  obtain ⟨C, hC_pos, hshad⟩ := secondOrder_shadowing_of_small continuousOn_const
    continuousOn_const hf_cont hT isHalfLineMuRate_exp htrich hc hf_lip hq'
  have hy_diff : DifferentiableOn ℝ Real.exp (Ici 0) := Real.differentiable_exp.differentiableOn
  have hy'_hasDeriv : ∀ t ≥ 0,
      HasDerivWithinAt (derivWithin Real.exp (Ici 0)) (Real.exp t) (Ici 0) t := fun t ht ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt.congr_of_mem
      (fun τ hτ ↦ hderiv_exp τ hτ) ht
  have hy'_diff : DifferentiableOn ℝ (derivWithin Real.exp (Ici 0)) (Ici 0) := fun t ht ↦
    (hy'_hasDeriv t ht).differentiableWithinAt
  have hy_pseudo : ∀ t ≥ 0,
      ‖derivWithin (derivWithin Real.exp (Ici 0)) (Ici 0) t -
          A₀ t (derivWithin Real.exp (Ici 0) t) - B₀ t (Real.exp t) -
          f₀ t (derivWithin Real.exp (Ici 0) t) (Real.exp t)‖ ≤
        1 * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) := fun t ht ↦ by
    rw [hderiv_exp t ht, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos t).ne',
      (hy'_hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp only [A₀, B₀, f₀, Pi.zero_apply, zero_apply,
      ContinuousLinearMap.id_apply, sub_zero, sub_self, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hc]
    exact (mul_le_of_le_one_right hc (Real.abs_sin_le_one _)).trans (by linarith)
  obtain ⟨x, hx_diff, hx'_diff, hx_sol, hx_bd₁, hx_bd₂⟩ :=
    hshad 1 zero_lt_one Real.exp hy_diff hy'_diff hy_pseudo
  refine ⟨C, hC_pos, x, hx_diff, hx'_diff, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simpa [A₀, B₀, f₀] using hx_sol t ht
  · simpa only [Real.norm_eq_abs, mul_one, hderiv_exp t ht] using hx_bd₁ t ht
  · simpa only [Real.norm_eq_abs, mul_one] using hx_bd₂ t ht
  · intro hx0
    have h0 := hx_bd₂ (C + 1) (by linarith)
    have hzero : x (C + 1) = 0 := congrFun hx0 (C + 1)
    rw [hzero, zero_sub, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _), mul_one] at h0
    linarith [Real.add_one_le_exp (C + 1)]

end Witness

end Papers.arxiv_2012_06797
