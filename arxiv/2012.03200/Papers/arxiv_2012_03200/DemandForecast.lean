module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Chen, Wing Fung Chong, Runhuan
   Feng, Linfeng Zhang, "Pandemic risk management: resources contingency planning and
   allocation", arXiv:2012.03200 (v1), https://arxiv.org/abs/2012.03200v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03200.Defs
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Epidemic Dynamics and Regional Demand Forecast (`arXiv:2012.03200v1`)

This module formalizes and proves the mathematical results of Pillar I (regional and aggregate
epidemic demand forecasting) in Chen, Chong, Feng, and Zhang, *Pandemic Risk Management:
Resources Contingency Planning and Allocation* (`arXiv:2012.03200v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03200.seirdLipschitzConst`: explicit Lipschitz constant for the
  seven-compartment `SEIRD` vector field on bounded population cubes `ODE.boxCube (Fin 7) 0 N`.
* `Papers.arxiv_2012_03200.discretizeSeirdTraj`: time-step discretization `sol (t * Δt)` of a
  continuous seven-compartment `SEIRD` trajectory over `m` reporting periods.

## Main results

* `Papers.arxiv_2012_03200.seirdVectorField_sum_eq_zero`,
  `Papers.arxiv_2012_03200.seirdVectorField_inward`,
  `Papers.arxiv_2012_03200.lipschitzOnWith_seirdVectorField`,
  `Papers.arxiv_2012_03200.existsUnique_seird_sol_on_Icc`: total-population conservation,
  Metzler boundary inwardness, Lipschitz continuity on `ODE.boxCube (Fin 7) 0 N`, and global
  existence, uniqueness, and forward invariance on `[0, T]` in `ODE.massSimplex (Fin 7) N`.
* `Papers.arxiv_2012_03200.antitoneOn_susceptiblePop_of_seird`,
  `Papers.arxiv_2012_03200.monotoneOn_recoveredPop_of_seird`,
  `Papers.arxiv_2012_03200.monotoneOn_deceasedPop_of_seird`,
  `Papers.arxiv_2012_03200.hospitalizedPop_exp_lower_bound`,
  `Papers.arxiv_2012_03200.icuPop_exp_lower_bound`: compartment monotonicity and exponential
  survival lower bounds preserving strict positivity of hospitalized and ICU populations.
* `Papers.arxiv_2012_03200.basicReproductionNumber_eq_pathway_sum`,
  `Papers.arxiv_2012_03200.exists_threeRegion_seird_positive_demands`: three-pathway
  decomposition of $R_0$, non-negativity and strict positivity of regional and aggregate
  ventilator and PPE demand forecasts, and a concrete three-region, three-period `SEIRD` witness.

## Source correspondence

* Pillar I (`jri-manuscript.tex:258-395`): seven-compartment `SEIRD` differential system
  (`L264-272`), basic reproductive ratio $R_0$ (`L274-276`), discretized trajectories (`L278`),
  and regional/aggregate ventilator and PPE demand projections (`L314`, `L324`, `L372`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03200

open scoped BigOperators NNReal

/-! ### Seven-compartment SEIRD dynamics and demand forecasts -/

/-- The seven-compartment SEIRD vector field conserves total population: the sum of all seven
compartmental rates vanishes identically at every state vector. -/
theorem seirdVectorField_sum_eq_zero (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    ∑ k : Fin 7, seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x k = 0 := by
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, seirdVectorField_apply_zero,
    seirdVectorField_apply_one, seirdVectorField_apply_two, seirdVectorField_apply_three,
    seirdVectorField_apply_four, seirdVectorField_apply_five, seirdVectorField_apply_six]
  ring

/-- Under non-negative clinical transition and transmission rates, the seven-compartment SEIRD
vector field points inward on every boundary face `x k = 0` of the non-negative orthant. -/
theorem seirdVectorField_inward {β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hγ : 0 ≤ γ)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hμ : 0 ≤ μ)
    {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ ODE.nonnegOrthant (Fin 7))
    (k : Fin 7) (hxk : x k = 0) :
    0 ≤ seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x k := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 :=
    (by decide : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) k
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [seirdVectorField_apply_zero, seirdVectorField_apply_one,
      seirdVectorField_apply_two, seirdVectorField_apply_three, seirdVectorField_apply_four,
      seirdVectorField_apply_five, seirdVectorField_apply_six, hxk, mul_zero, sub_zero, neg_zero,
      le_refl] <;>
    positivity

private theorem euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ‖z‖ ≤ ∑ i : ι, |z i| := by
  have hsum_nn : 0 ≤ ∑ i : ι, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg z) hsum_nn, EuclideanSpace.real_norm_sq_eq]
  have hle : ∑ i : ι, z i ^ 2 ≤ ∑ i : ι, |z i| * ∑ j : ι, |z j| :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j : ι ↦ |z j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)) (abs_nonneg _)
  simpa only [← Finset.sum_mul, sq] using hle

/-- Explicit Lipschitz constant for `seirdVectorField` on the bounded population cube
`ODE.boxCube (Fin 7) 0 N`. -/
noncomputable def seirdLipschitzConst (N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) : ℝ≥0 :=
  Real.toNNReal (4 * max N 0 * (|β₁| + |β₂| + |β₃|) +
    2 * (|γ| + |δ₁| + |δ₂| + |δ₃| + |p₁| + |p₂| + |μ|))

/-- Real coercion of `seirdLipschitzConst` for non-negative population bound `0 ≤ N`. -/
@[simp]
theorem coe_seirdLipschitzConst {N : ℝ} (hN : 0 ≤ N) (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) :
    (seirdLipschitzConst N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) =
      4 * N * (|β₁| + |β₂| + |β₃|) +
        2 * (|γ| + |δ₁| + |δ₂| + |δ₃| + |p₁| + |p₂| + |μ|) := by
  rw [seirdLipschitzConst, max_eq_left hN, Real.coe_toNNReal]; positivity

/-- Unapplied definition of `seirdLipschitzConst`. -/
theorem seirdLipschitzConst_def (N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) :
    seirdLipschitzConst N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ =
      Real.toNNReal (4 * max N 0 * (|β₁| + |β₂| + |β₃|) +
        2 * (|γ| + |δ₁| + |δ₂| + |δ₃| + |p₁| + |p₂| + |μ|)) := by rfl

private theorem abs_lin_transition_le {a b c u v u' v' m : ℝ}
    (hu : |u - u'| ≤ m) (hv : |v - v'| ≤ m) :
    |(a * u - (b + c) * v) - (a * u' - (b + c) * v')| ≤ (|a| + |b| + |c|) * m := by
  have hid : (a * u - (b + c) * v) - (a * u' - (b + c) * v') =
      a * (u - u') - (b * (v - v') + c * (v - v')) := by ring
  rw [hid]
  have h1 := abs_sub (a * (u - u')) (b * (v - v') + c * (v - v'))
  have h2 := abs_add_le (b * (v - v')) (c * (v - v'))
  simp only [abs_mul] at h1 h2
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

/-- The seven-compartment SEIRD vector field is Lipschitz on `ODE.boxCube (Fin 7) 0 N` with
explicit constant `seirdLipschitzConst N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ` whenever `0 ≤ N`. -/
theorem lipschitzOnWith_seirdVectorField {N : ℝ} (hN : 0 ≤ N)
    (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) :
    LipschitzOnWith (seirdLipschitzConst N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ)
      (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ) (ODE.boxCube (Fin 7) 0 N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_seirdLipschitzConst hN]
  rw [ODE.mem_boxCube_iff] at hx hy
  have hx_abs (i : Fin 7) : |x i| ≤ N := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩
  have hy_abs (i : Fin 7) : |y i| ≤ N := abs_le.mpr ⟨by linarith [(hy i).1], (hy i).2⟩
  have hdiff (i : Fin 7) : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hinf : |(β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 -
      (β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0| ≤ 2 * N * (|β₁| + |β₂| + |β₃|) * ‖x - y‖ := by
    have hid : (β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 -
        (β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0 =
        (β₁ * (x 2 - y 2) + β₂ * (x 3 - y 3) + β₃ * (x 4 - y 4)) * x 0 +
          (β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * (x 0 - y 0) := by ring
    rw [hid]
    have hA : |β₁ * (x 2 - y 2) + β₂ * (x 3 - y 3) + β₃ * (x 4 - y 4)| ≤
        (|β₁| + |β₂| + |β₃|) * ‖x - y‖ := by
      have h1 := abs_add_le (β₁ * (x 2 - y 2) + β₂ * (x 3 - y 3)) (β₃ * (x 4 - y 4))
      have h2 := abs_add_le (β₁ * (x 2 - y 2)) (β₂ * (x 3 - y 3))
      simp only [abs_mul] at h1 h2
      nlinarith [hdiff 2, hdiff 3, hdiff 4, abs_nonneg β₁, abs_nonneg β₂, abs_nonneg β₃]
    have hB : |β₁ * y 2 + β₂ * y 3 + β₃ * y 4| ≤ (|β₁| + |β₂| + |β₃|) * N := by
      have h1 := abs_add_le (β₁ * y 2 + β₂ * y 3) (β₃ * y 4)
      have h2 := abs_add_le (β₁ * y 2) (β₂ * y 3)
      simp only [abs_mul] at h1 h2
      nlinarith [hy_abs 2, hy_abs 3, hy_abs 4, abs_nonneg β₁, abs_nonneg β₂, abs_nonneg β₃]
    have h3 := abs_add_le ((β₁ * (x 2 - y 2) + β₂ * (x 3 - y 3) + β₃ * (x 4 - y 4)) * x 0)
      ((β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * (x 0 - y 0))
    simp only [abs_mul] at h3
    have hA0 : |β₁ * (x 2 - y 2) + β₂ * (x 3 - y 3) + β₃ * (x 4 - y 4)| * |x 0| ≤
        ((|β₁| + |β₂| + |β₃|) * ‖x - y‖) * N :=
      mul_le_mul hA (hx_abs 0) (abs_nonneg _) (by positivity)
    have hB0 : |β₁ * y 2 + β₂ * y 3 + β₃ * y 4| * |x 0 - y 0| ≤
        ((|β₁| + |β₂| + |β₃|) * N) * ‖x - y‖ :=
      mul_le_mul hB (hdiff 0) (abs_nonneg _) (by positivity)
    linarith
  let f := seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  refine (euclidean_norm_le_sum_abs (f x - f y)).trans ?_
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, PiLp.sub_apply, f, seirdVectorField_apply_zero,
    seirdVectorField_apply_one, seirdVectorField_apply_two, seirdVectorField_apply_three,
    seirdVectorField_apply_four, seirdVectorField_apply_five, seirdVectorField_apply_six]
  have hc0 : |-((β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0) -
      -((β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0)| ≤ 2 * N * (|β₁| + |β₂| + |β₃|) * ‖x - y‖ := by
    simpa only [neg_sub_neg, abs_sub_comm] using hinf
  have hc1 : |((β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 - γ * x 1) -
      ((β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0 - γ * y 1)| ≤
      2 * N * (|β₁| + |β₂| + |β₃|) * ‖x - y‖ + |γ| * ‖x - y‖ := by
    have hid : ((β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 - γ * x 1) -
        ((β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0 - γ * y 1) =
        ((β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 - (β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0) -
          γ * (x 1 - y 1) := by ring
    rw [hid]
    have h1 := abs_sub ((β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 -
      (β₁ * y 2 + β₂ * y 3 + β₃ * y 4) * y 0) (γ * (x 1 - y 1))
    rw [abs_mul] at h1
    nlinarith [hdiff 1, abs_nonneg γ]
  have hc2 := abs_lin_transition_le (a := γ) (b := δ₁) (c := p₁) (hdiff 1) (hdiff 2)
  have hc3 := abs_lin_transition_le (a := p₁) (b := δ₂) (c := p₂) (hdiff 2) (hdiff 3)
  have hc4 := abs_lin_transition_le (a := p₂) (b := δ₃) (c := μ) (hdiff 3) (hdiff 4)
  have hc5 : |(δ₁ * x 2 + δ₂ * x 3 + δ₃ * x 4) - (δ₁ * y 2 + δ₂ * y 3 + δ₃ * y 4)| ≤
      (|δ₁| + |δ₂| + |δ₃|) * ‖x - y‖ := by
    have hid : (δ₁ * x 2 + δ₂ * x 3 + δ₃ * x 4) - (δ₁ * y 2 + δ₂ * y 3 + δ₃ * y 4) =
        δ₁ * (x 2 - y 2) + δ₂ * (x 3 - y 3) + δ₃ * (x 4 - y 4) := by ring
    rw [hid]
    have h1 := abs_add_le (δ₁ * (x 2 - y 2) + δ₂ * (x 3 - y 3)) (δ₃ * (x 4 - y 4))
    have h2 := abs_add_le (δ₁ * (x 2 - y 2)) (δ₂ * (x 3 - y 3))
    simp only [abs_mul] at h1 h2
    nlinarith [hdiff 2, hdiff 3, hdiff 4, abs_nonneg δ₁, abs_nonneg δ₂, abs_nonneg δ₃]
  have hc6 : |μ * x 4 - μ * y 4| ≤ |μ| * ‖x - y‖ := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff 4) (abs_nonneg μ)
  linarith

/-- Existence of a Lipschitz constant for the seven-compartment SEIRD vector field on
`ODE.boxCube (Fin 7) 0 N` whenever `0 ≤ N`. -/
theorem exists_lipschitzOnWith_seirdVectorField {N : ℝ} (hN : 0 ≤ N)
    (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ)
      (ODE.boxCube (Fin 7) 0 N) :=
  ⟨seirdLipschitzConst N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ,
    lipschitzOnWith_seirdVectorField hN β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ⟩

/-- Global existence, uniqueness, continuity, and forward mass-simplex invariance on `[0, T]` for
the seven-compartment SEIRD differential system starting from any initial state
`x₀ ∈ ODE.massSimplex (Fin 7) N` under non-negative clinical rates. -/
theorem existsUnique_seird_sol_on_Icc {T N β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hT : 0 ≤ T) (hN : 0 ≤ N)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hγ : 0 ≤ γ)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hμ : 0 ≤ μ)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) N) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 7),
      ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ ODE.massSimplex (Fin 7) N) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x
        (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt x
        (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 7), ContinuousOn y (Set.Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Set.Ioo 0 T, y t ∈ ODE.boxCube (Fin 7) 0 N) →
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt y
          (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (y t)) t) →
        Set.EqOn y x (Set.Icc 0 T) :=
  ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ)
    hT hN hx₀ (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ lipschitzOnWith_seirdVectorField hN β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ)
    (fun _ _ y _ ↦ seirdVectorField_sum_eq_zero β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ y)
    (fun _ _ _ hy i hyi ↦ seirdVectorField_inward hβ₁ hβ₂ hβ₃ hγ hδ₁ hδ₂ hδ₃ hp₁ hp₂ hμ
      (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (ODE.mem_boxCube_iff.mp hy j).1) i hyi)

private theorem hasDerivAt_coord {a b : ℝ} {x f : ℝ → EuclideanSpace ℝ (Fin 7)}
    (hx_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (f t) t) (k : Fin 7)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ x s k) (f t k) t :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hx_deriv t ht)

/-- Along any non-negative SEIRD trajectory on `[0, T]` with non-negative transmission rates, the
susceptible population $S(t)$ is monotonically non-increasing. -/
theorem antitoneOn_susceptiblePop_of_seird {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t) :
    AntitoneOn (fun t ↦ susceptiblePop (x t)) (Set.Icc 0 T) := by
  simp only [susceptiblePop_apply]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous.comp_continuousOn
      hx_cont)
    (f' := fun t ↦ seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t) 0)
    (fun t ht ↦ (hasDerivAt_coord hx_deriv 0 (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hnn := ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t (Set.Ioo_subset_Icc_self ht))
  rw [seirdVectorField_apply_zero]
  have h0 := hnn 0; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
  have hprod : 0 ≤ (β₁ * x t 2 + β₂ * x t 3 + β₃ * x t 4) * x t 0 := by positivity
  linarith

/-- Along any non-negative SEIRD trajectory on `[0, T]` with non-negative recovery rates, the
recovered population $R(t)$ is monotonically non-decreasing. -/
theorem monotoneOn_recoveredPop_of_seird {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t) :
    MonotoneOn (fun t ↦ recoveredPop (x t)) (Set.Icc 0 T) := by
  simp only [recoveredPop_apply]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    ((EuclideanSpace.proj 5 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous.comp_continuousOn
      hx_cont)
    (f' := fun t ↦ seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t) 5)
    (fun t ht ↦ (hasDerivAt_coord hx_deriv 5 (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hnn := ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t (Set.Ioo_subset_Icc_self ht))
  rw [seirdVectorField_apply_five]
  have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4; positivity

/-- Along any non-negative SEIRD trajectory on `[0, T]` with non-negative mortality rate `μ`, the
deceased population $D(t)$ is monotonically non-decreasing. -/
theorem monotoneOn_deceasedPop_of_seird {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ} (hμ : 0 ≤ μ)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t) :
    MonotoneOn (fun t ↦ deceasedPop (x t)) (Set.Icc 0 T) := by
  simp only [deceasedPop_apply]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    ((EuclideanSpace.proj 6 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous.comp_continuousOn
      hx_cont)
    (f' := fun t ↦ seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t) 6)
    (fun t ht ↦ (hasDerivAt_coord hx_deriv 6 (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hnn := ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t (Set.Ioo_subset_Icc_self ht))
  rw [seirdVectorField_apply_six]; exact mul_nonneg hμ (hnn 4)

private theorem exp_decay_lower_bound {T r : ℝ} {u inflow : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt u (inflow s - r * u s) s)
    (hinflow : ∀ s ∈ Set.Ioo 0 T, 0 ≤ inflow s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u 0 * Real.exp (-r * t) ≤ u t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (r * s) * u s
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hu_cont
  have hg_mono : MonotoneOn g (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hg_cont
      (f' := fun s ↦ Real.exp (r * s) * inflow s) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun τ ↦ Real.exp (r * τ)) (Real.exp (r * s) * r) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul r).exp
      have hmul := hexp.mul (hu_deriv s hs)
      have heq : Real.exp (r * s) * r * u s + Real.exp (r * s) * (inflow s - r * u s) =
          Real.exp (r * s) * inflow s := by ring
      rw [heq] at hmul; exact hmul.hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs; exact mul_nonneg (Real.exp_nonneg _) (hinflow s hs)
  have hle := hg_mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [g] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle
  calc u 0 * Real.exp (-r * t)
    _ ≤ (Real.exp (r * t) * u t) * Real.exp (-r * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = u t * (Real.exp (r * t) * Real.exp (-r * t)) := by ring
    _ = u t := by rw [← Real.exp_add]; ring_nf; simp

/-- Exponential survival lower bound for the hospitalized compartment $I_2(t)$ along any
non-negative SEIRD trajectory on `[0, T]` with `0 ≤ p₁`. -/
theorem hospitalizedPop_exp_lower_bound {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ} (hp₁ : 0 ≤ p₁)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    hospitalizedPop (x 0) * Real.exp (-(δ₂ + p₂) * t) ≤ hospitalizedPop (x t) := by
  rw [hospitalizedPop_apply, hospitalizedPop_apply]
  exact exp_decay_lower_bound (r := δ₂ + p₂) (u := fun s ↦ x s 3) (inflow := fun s ↦ p₁ * x s 2)
    ((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous.comp_continuousOn
      hx_cont)
    (fun s hs ↦ by simpa only [seirdVectorField_apply_three] using hasDerivAt_coord hx_deriv 3 hs)
    (fun s hs ↦ mul_nonneg hp₁
      (ODE.mem_nonnegOrthant_iff.mp (hx_nonneg s (Set.Ioo_subset_Icc_self hs)) 2)) ht

/-- Strict positivity of the hospitalized compartment $I_2(t)$ is preserved on `[0, T]` whenever
`0 < hospitalizedPop (x 0)` and `0 ≤ p₁`. -/
theorem hospitalizedPop_pos_of_seird {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ} (hp₁ : 0 ≤ p₁)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t)
    (hpos : 0 < hospitalizedPop (x 0)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 < hospitalizedPop (x t) :=
  lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _))
    (hospitalizedPop_exp_lower_bound hp₁ hx_cont hx_nonneg hx_deriv ht)

/-- Exponential survival lower bound for the intensive-care compartment $I_3(t)$ along any
non-negative SEIRD trajectory on `[0, T]` with `0 ≤ p₂`. -/
theorem icuPop_exp_lower_bound {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ} (hp₂ : 0 ≤ p₂)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    icuPop (x 0) * Real.exp (-(δ₃ + μ) * t) ≤ icuPop (x t) := by
  rw [icuPop_apply, icuPop_apply]
  exact exp_decay_lower_bound (r := δ₃ + μ) (u := fun s ↦ x s 4) (inflow := fun s ↦ p₂ * x s 3)
    ((EuclideanSpace.proj 4 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous.comp_continuousOn
      hx_cont)
    (fun s hs ↦ by simpa only [seirdVectorField_apply_four] using hasDerivAt_coord hx_deriv 4 hs)
    (fun s hs ↦ mul_nonneg hp₂
      (ODE.mem_nonnegOrthant_iff.mp (hx_nonneg s (Set.Ioo_subset_Icc_self hs)) 3)) ht

/-- Strict positivity of the intensive-care compartment $I_3(t)$ is preserved on `[0, T]` whenever
`0 < icuPop (x 0)` and `0 ≤ p₂`. -/
theorem icuPop_pos_of_seird {T β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ} (hp₂ : 0 ≤ p₂)
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_nonneg : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 7))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (x t)) t)
    (hpos : 0 < icuPop (x 0)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 < icuPop (x t) :=
  lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _))
    (icuPop_exp_lower_bound hp₂ hx_cont hx_nonneg hx_deriv ht)

/-- Decomposition of the basic reproductive ratio $R_0$ into the sum of expected secondary
infections contributed by the mild ($I_1$), hospitalized ($I_2$), and intensive-care ($I_3$)
infectious stages. -/
theorem basicReproductionNumber_eq_pathway_sum {N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hd₁ : p₁ + δ₁ ≠ 0) (hd₂ : p₂ + δ₂ ≠ 0) (hd₃ : μ + δ₃ ≠ 0) :
    basicReproductionNumber N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ =
      β₁ * N / (p₁ + δ₁) + β₂ * N * p₁ / ((p₁ + δ₁) * (p₂ + δ₂)) +
        β₃ * N * p₁ * p₂ / ((p₁ + δ₁) * (p₂ + δ₂) * (μ + δ₃)) := by
  rw [basicReproductionNumber_def]; field_simp; ring

/-- Non-negativity of the basic reproductive ratio $R_0$ under non-negative clinical rates and
strictly positive stage exit rates `p₁ + δ₁`, `p₂ + δ₂`, and `μ + δ₃`. -/
theorem basicReproductionNumber_nonneg {N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hN : 0 ≤ N) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hd₁ : 0 < p₁ + δ₁) (hd₂ : 0 < p₂ + δ₂) (hd₃ : 0 < μ + δ₃) :
    0 ≤ basicReproductionNumber N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ := by
  rw [basicReproductionNumber_def]; positivity

/-- Strict positivity of the basic reproductive ratio $R_0$ when `0 < N`, `0 < β₁`, and all stage
exit rates `p₁ + δ₁`, `p₂ + δ₂`, and `μ + δ₃` are strictly positive. -/
theorem basicReproductionNumber_pos {N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ}
    (hN : 0 < N) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hd₁ : 0 < p₁ + δ₁) (hd₂ : 0 < p₂ + δ₂) (hd₃ : 0 < μ + δ₃) :
    0 < basicReproductionNumber N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ := by
  rw [basicReproductionNumber_def]; positivity

/-- Discretized SEIRD trajectory sampled at uniform reporting step `Δt` over `m` periods
(`t = 0, 1, ..., m`). -/
def discretizeSeirdTraj {m : ℕ} (Δt : ℝ) (sol : ℝ → EuclideanSpace ℝ (Fin 7))
    (t : Fin (m + 1)) : EuclideanSpace ℝ (Fin 7) :=
  sol ((t : ℕ) * Δt)

/-- Pointwise evaluation of `discretizeSeirdTraj`. -/
@[simp]
theorem discretizeSeirdTraj_apply {m : ℕ} (Δt : ℝ) (sol : ℝ → EuclideanSpace ℝ (Fin 7))
    (t : Fin (m + 1)) :
    discretizeSeirdTraj Δt sol t = sol ((t : ℕ) * Δt) := by rfl

/-- Unapplied definition of `discretizeSeirdTraj`. -/
theorem discretizeSeirdTraj_def {m : ℕ} (Δt : ℝ) (sol : ℝ → EuclideanSpace ℝ (Fin 7)) :
    discretizeSeirdTraj (m := m) Δt sol = fun (t : Fin (m + 1)) ↦ sol ((t : ℕ) * Δt) := by rfl

private theorem step_mul_mem_Icc {m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : Fin (m + 1)) :
    ((t : ℕ) : ℝ) * Δt ∈ Set.Icc 0 ((m : ℝ) * Δt) := by
  refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hΔt⟩
  exact_mod_cast Nat.le_of_lt_succ t.2

/-- Regional ventilator demand is non-negative along any discretized trajectory staying in the
mass simplex `ODE.massSimplex (Fin 7) (N i)` when `0 ≤ α i`. -/
theorem regionalVentilatorDemand_nonneg {n m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {α N : Fin n → ℝ} {sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7)}
    {i : Fin n} (hα : 0 ≤ α i)
    (hsol : ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.massSimplex (Fin 7) (N i))
    (j : Fin m) :
    0 ≤ regionalVentilatorDemand α (fun r ↦ discretizeSeirdTraj Δt (sol r)) i j := by
  rw [regionalVentilatorDemand_apply, discretizeSeirdTraj_apply]
  exact mul_nonneg hα ((ODE.mem_massSimplex_iff.mp (hsol _ (step_mul_mem_Icc hΔt j.succ))).1 4)

/-- Regional ventilator demand never exceeds total regional population `N i` when `α i ≤ 1` and
the regional trajectory stays in `ODE.massSimplex (Fin 7) (N i)`. -/
theorem regionalVentilatorDemand_le_pop {n m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {α N : Fin n → ℝ} {sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7)}
    {i : Fin n} (hα₁ : α i ≤ 1)
    (hsol : ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.massSimplex (Fin 7) (N i))
    (j : Fin m) :
    regionalVentilatorDemand α (fun r ↦ discretizeSeirdTraj Δt (sol r)) i j ≤ N i := by
  rw [regionalVentilatorDemand_apply, discretizeSeirdTraj_apply]
  have hmem := hsol _ (step_mul_mem_Icc hΔt j.succ)
  have h4_nn : 0 ≤ sol i ((j.succ : ℕ) * Δt) 4 := (ODE.mem_massSimplex_iff.mp hmem).1 4
  have h4_le : sol i ((j.succ : ℕ) * Δt) 4 ≤ N i := ODE.coord_le_of_mem_massSimplex hmem 4
  simpa only [one_mul] using mul_le_mul hα₁ h4_le h4_nn zero_le_one

/-- Aggregate ventilator demand across all regions is non-negative when every regional ventilator
share `α i` is non-negative and regional trajectories stay in their mass simplices. -/
theorem aggregateVentilatorDemand_nonneg {n m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {α N : Fin n → ℝ} {sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7)} (hα : ∀ i, 0 ≤ α i)
    (hsol : ∀ i, ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.massSimplex (Fin 7) (N i))
    (j : Fin m) :
    0 ≤ aggregateVentilatorDemand α (fun r ↦ discretizeSeirdTraj Δt (sol r)) j := by
  rw [aggregateVentilatorDemand_apply]
  exact Finset.sum_nonneg fun i _ ↦ regionalVentilatorDemand_nonneg hΔt (hα i) (hsol i) j

/-- Regional ventilator demand is strictly positive on every period whenever `0 < α i` and the
regional SEIRD trajectory starts with strictly positive ICU occupancy `0 < icuPop (sol i 0)`. -/
theorem regionalVentilatorDemand_pos {n m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {α β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : Fin n → ℝ}
    {sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7)} {i : Fin n}
    (hα : 0 < α i) (hp₂ : 0 ≤ p₂ i)
    (hcont : ContinuousOn (sol i) (Set.Icc 0 ((m : ℝ) * Δt)))
    (hnn : ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.nonnegOrthant (Fin 7))
    (hderiv : ∀ t ∈ Set.Ioo 0 ((m : ℝ) * Δt), HasDerivAt (sol i)
      (seirdVectorField (β₁ i) (β₂ i) (β₃ i) (γ i) (δ₁ i) (δ₂ i) (δ₃ i) (p₁ i) (p₂ i) (μ i)
        (sol i t)) t)
    (hicu₀ : 0 < icuPop (sol i 0)) (j : Fin m) :
    0 < regionalVentilatorDemand α (fun r ↦ discretizeSeirdTraj Δt (sol r)) i j := by
  rw [regionalVentilatorDemand_apply, discretizeSeirdTraj_apply]
  have hpos := icuPop_pos_of_seird hp₂ hcont hnn hderiv hicu₀ (step_mul_mem_Icc hΔt j.succ)
  rw [icuPop_apply] at hpos; exact mul_pos hα hpos

/-- Regional PPE demand is non-negative along any non-negative regional SEIRD trajectory with
non-negative transmission rates and PPE assessment weights `θE, θI₂, θI₃ ≥ 0`. -/
theorem regionalPpeDemand_nonneg {n m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {θE θI₂ θI₃ : ℝ} (hθE : 0 ≤ θE) (hθI₂ : 0 ≤ θI₂) (hθI₃ : 0 ≤ θI₃)
    {β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : Fin n → ℝ}
    {sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7)} {i : Fin n}
    (hβ₁ : 0 ≤ β₁ i) (hβ₂ : 0 ≤ β₂ i) (hβ₃ : 0 ≤ β₃ i)
    (hcont : ContinuousOn (sol i) (Set.Icc 0 ((m : ℝ) * Δt)))
    (hnn : ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.nonnegOrthant (Fin 7))
    (hderiv : ∀ t ∈ Set.Ioo 0 ((m : ℝ) * Δt), HasDerivAt (sol i)
      (seirdVectorField (β₁ i) (β₂ i) (β₃ i) (γ i) (δ₁ i) (δ₂ i) (δ₃ i) (p₁ i) (p₂ i) (μ i)
        (sol i t)) t)
    (j : Fin m) :
    0 ≤ regionalPpeDemand θE θI₂ θI₃ (fun r ↦ discretizeSeirdTraj Δt (sol r)) i j := by
  rw [regionalPpeDemand_apply, discretizeSeirdTraj_apply, discretizeSeirdTraj_apply]
  have hanti := antitoneOn_susceptiblePop_of_seird hβ₁ hβ₂ hβ₃ hcont hnn hderiv
  have hle_t : ((j.castSucc : ℕ) : ℝ) * Δt ≤ ((j.succ : ℕ) : ℝ) * Δt :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (j : ℕ)) hΔt
  have hS := hanti (step_mul_mem_Icc hΔt j.castSucc) (step_mul_mem_Icc hΔt j.succ) hle_t
  simp only [susceptiblePop_apply] at hS
  have hsub : 0 ≤ sol i ((j.castSucc : ℕ) * Δt) 0 - sol i ((j.succ : ℕ) * Δt) 0 :=
    sub_nonneg.mpr hS
  have hnn_succ := ODE.mem_nonnegOrthant_iff.mp (hnn _ (step_mul_mem_Icc hΔt j.succ))
  have h3 := hnn_succ 3; have h4 := hnn_succ 4; positivity

/-- Aggregate PPE demand across all regions is non-negative along non-negative regional SEIRD
trajectories with non-negative transmission rates and PPE assessment weights. -/
theorem aggregatePpeDemand_nonneg {n m : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {θE θI₂ θI₃ : ℝ} (hθE : 0 ≤ θE) (hθI₂ : 0 ≤ θI₂) (hθI₃ : 0 ≤ θI₃)
    {β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : Fin n → ℝ}
    {sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7)}
    (hβ₁ : ∀ i, 0 ≤ β₁ i) (hβ₂ : ∀ i, 0 ≤ β₂ i) (hβ₃ : ∀ i, 0 ≤ β₃ i)
    (hcont : ∀ i, ContinuousOn (sol i) (Set.Icc 0 ((m : ℝ) * Δt)))
    (hnn : ∀ i, ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.nonnegOrthant (Fin 7))
    (hderiv : ∀ i, ∀ t ∈ Set.Ioo 0 ((m : ℝ) * Δt), HasDerivAt (sol i)
      (seirdVectorField (β₁ i) (β₂ i) (β₃ i) (γ i) (δ₁ i) (δ₂ i) (δ₃ i) (p₁ i) (p₂ i) (μ i)
        (sol i t)) t)
    (j : Fin m) :
    0 ≤ aggregatePpeDemand θE θI₂ θI₃ (fun r ↦ discretizeSeirdTraj Δt (sol r)) j := by
  rw [aggregatePpeDemand_apply]
  exact Finset.sum_nonneg fun i _ ↦
    regionalPpeDemand_nonneg hΔt hθE hθI₂ hθI₃ (hβ₁ i) (hβ₂ i) (hβ₃ i)
      (hcont i) (hnn i) (hderiv i) j

/-- Concrete three-region, three-period (`n = 3, m = 3, Δt = 1`) SEIRD witness with pairwise
distinct regional initial states in `ODE.massSimplex (Fin 7) (N i)`, supercritical reproductive
ratios `1 < R_0^{(i)}`, unique global SEIRD trajectories on `[0, 3]`, and strictly positive
regional ventilator and PPE demand forecasts for every region and period. -/
theorem exists_threeRegion_seird_positive_demands :
    ∃ (N α : Fin 3 → ℝ) (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) (θE θI₂ θI₃ : ℝ)
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 7))
      (sol : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 7)),
      Function.Injective x₀ ∧
      (∀ i : Fin 3, 0 < N i ∧ x₀ i ∈ ODE.massSimplex (Fin 7) (N i)) ∧
      (∀ i : Fin 3, 1 < basicReproductionNumber (N i) β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ) ∧
      (∀ i : Fin 3, ContinuousOn (sol i) (Set.Icc 0 3) ∧ sol i 0 = x₀ i ∧
        (∀ t ∈ Set.Icc 0 3, sol i t ∈ ODE.massSimplex (Fin 7) (N i)) ∧
        (∀ t ∈ Set.Ioo 0 3, HasDerivAt (sol i)
          (seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ (sol i t)) t)) ∧
      (∀ i j : Fin 3,
        0 < regionalVentilatorDemand α (fun r ↦ discretizeSeirdTraj 1 (sol r)) i j ∧
        0 < regionalPpeDemand θE θI₂ θI₃ (fun r ↦ discretizeSeirdTraj 1 (sol r)) i j) := by
  let N : Fin 3 → ℝ := ![1000, 2000, 3000]
  let α : Fin 3 → ℝ := ![1 / 2, 3 / 4, 4 / 5]
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 7) := fun i ↦
    WithLp.toLp 2 (((i : ℕ) + 1 : ℝ) • ![950, 20, 10, 10, 10, 0, (0 : ℝ)])
  have hx₀_inj : Function.Injective x₀ := fun i j hij ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 0) hij
    simp only [x₀, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hx₀_simplex : ∀ i : Fin 3, 0 < N i ∧ x₀ i ∈ ODE.massSimplex (Fin 7) (N i) := fun i ↦ by
    have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    fin_cases i <;>
      refine ⟨by norm_num [N], ODE.mem_massSimplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩⟩
    all_goals first | (fin_cases k <;> norm_num [x₀]) | (rw [huniv]; norm_num [x₀, N])
  have hR₀ : ∀ i : Fin 3, 1 < basicReproductionNumber (N i) (1 / 500) (1 / 1000) (1 / 2000)
      (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 20) := fun i ↦ by
    fin_cases i <;> norm_num [basicReproductionNumber_def, N]
  have hex : ∀ i : Fin 3, ∃ s : ℝ → EuclideanSpace ℝ (Fin 7),
      ContinuousOn s (Set.Icc 0 3) ∧ s 0 = x₀ i ∧
      (∀ t ∈ Set.Icc 0 3, s t ∈ ODE.massSimplex (Fin 7) (N i)) ∧
      (∀ t ∈ Set.Ioo 0 3, HasDerivAt s
        (seirdVectorField (1 / 500) (1 / 1000) (1 / 2000) (1 / 5)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 20) (s t)) t) := fun i ↦ by
    obtain ⟨s, hs_cont, hs0, hs_sim, -, hs_d, -⟩ := existsUnique_seird_sol_on_Icc
      (T := 3) (N := N i) (β₁ := 1 / 500) (β₂ := 1 / 1000) (β₃ := 1 / 2000) (γ := 1 / 5)
      (δ₁ := 1 / 10) (δ₂ := 1 / 10) (δ₃ := 1 / 10) (p₁ := 1 / 10) (p₂ := 1 / 10) (μ := 1 / 20)
      (by norm_num) (le_of_lt (hx₀_simplex i).1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (hx₀_simplex i).2
    exact ⟨s, hs_cont, hs0, hs_sim, hs_d⟩
  choose sol hsol using hex
  refine ⟨N, α, 1 / 500, 1 / 1000, 1 / 2000, 1 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10,
    1 / 20, 4, 14, 18, x₀, sol, hx₀_inj, hx₀_simplex, hR₀, hsol, fun i j ↦ ?_⟩
  have hnn : ∀ t ∈ Set.Icc 0 ((3 : ℕ) * (1 : ℝ)), sol i t ∈ ODE.nonnegOrthant (Fin 7) :=
    fun t ht ↦ ODE.massSimplex_subset_nonnegOrthant (Fin 7) (N i)
      ((hsol i).2.2.1 t (by simpa using ht))
  have hcont3 : ContinuousOn (sol i) (Set.Icc 0 ((3 : ℕ) * (1 : ℝ))) := by simpa using (hsol i).1
  have hderiv3 : ∀ t ∈ Set.Ioo 0 ((3 : ℕ) * (1 : ℝ)), HasDerivAt (sol i)
      (seirdVectorField (1 / 500) (1 / 1000) (1 / 2000) (1 / 5)
        (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 20) (sol i t)) t := by
    simpa using (hsol i).2.2.2
  have hicu₀ : 0 < icuPop (sol i 0) := by
    rw [(hsol i).2.1, icuPop_apply]; fin_cases i <;> norm_num [x₀]
  have hα_pos : 0 < α i := by fin_cases i <;> norm_num [α]
  refine ⟨regionalVentilatorDemand_pos (m := 3) (Δt := 1) zero_le_one
    (β₁ := fun _ ↦ 1 / 500) (β₂ := fun _ ↦ 1 / 1000) (β₃ := fun _ ↦ 1 / 2000)
    (γ := fun _ ↦ 1 / 5) (δ₁ := fun _ ↦ 1 / 10) (δ₂ := fun _ ↦ 1 / 10) (δ₃ := fun _ ↦ 1 / 10)
    (p₁ := fun _ ↦ 1 / 10) (p₂ := fun _ ↦ 1 / 10) (μ := fun _ ↦ 1 / 20)
    hα_pos (by norm_num) hcont3 hnn hderiv3 hicu₀ j, ?_⟩
  rw [regionalPpeDemand_apply, discretizeSeirdTraj_apply, discretizeSeirdTraj_apply]
  have hanti := antitoneOn_susceptiblePop_of_seird (by norm_num) (by norm_num) (by norm_num)
    hcont3 hnn hderiv3
  have hle_t : ((j.castSucc : ℕ) : ℝ) * 1 ≤ ((j.succ : ℕ) : ℝ) * 1 := by
    simp only [mul_one, Fin.val_castSucc, Fin.val_succ]; exact_mod_cast Nat.le_succ (j : ℕ)
  have hS := hanti (step_mul_mem_Icc (m := 3) zero_le_one j.castSucc)
    (step_mul_mem_Icc (m := 3) zero_le_one j.succ) hle_t
  simp only [susceptiblePop_apply] at hS
  have hnn_succ := ODE.mem_nonnegOrthant_iff.mp
    (hnn _ (step_mul_mem_Icc (m := 3) zero_le_one j.succ))
  have hicu_succ := icuPop_pos_of_seird (by norm_num) hcont3 hnn hderiv3 hicu₀
    (step_mul_mem_Icc (m := 3) zero_le_one j.succ)
  rw [icuPop_apply] at hicu_succ
  linarith [hnn_succ 3]

end Papers.arxiv_2012_03200
