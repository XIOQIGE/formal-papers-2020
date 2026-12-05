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

public import PaperLib.Analysis.ODE.BihariMeasurable
public import PaperLib.Probability.Martingale.ContinuousLpDoob
public import PaperLib.Probability.StochasticIntegration.VolterraStochasticIntegral

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Volterra Integral Equations with Jumps: Preparations & Solution Concept

Formalizes Section 2 (*Some preparations*, `main.tex` lines 230–293) — Eq. (1), Lemma 2.1,
Lemma 2.2, and Assumptions $H_1$–$H_2$ — together with the strong $L^2$-progressive solution
concept and stochastic Volterra kernel integrability for Anas Dheyab Khalaf and Xiangjun Wang,
*Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients*
(`arXiv:2009.06449v1`).

## Main declarations

* `Papers.arxiv_2009_06449.JumpSpace`: punctured Euclidean jump space
  `R₀ = {ξ : EuclideanSpace ℝ (Fin n) // ξ ≠ 0}`.
* `Papers.arxiv_2009_06449.SVIECoefficients`,
  `Papers.arxiv_2009_06449.AssumptionsH1`,
  `Papers.arxiv_2009_06449.AssumptionsH2`,
  `Papers.arxiv_2009_06449.AssumptionsH1H2`:
  the drift, diffusion, and jump Volterra kernels `(f, g, h)` together with the linear growth
  condition $H_1$ and the concave Osgood non-Lipschitz condition $H_2$.
* `Papers.arxiv_2009_06449.bihari_osgood_uniqueness`,
  `Papers.arxiv_2009_06449.bihari_osgood_outer_weight`,
  `Papers.arxiv_2009_06449.doob_lp_submartingale_maximal`,
  `Papers.arxiv_2009_06449.doob_l2_martingale_maximal`:
  Lemma 2.1 (Bihari–Osgood uniqueness) and Lemma 2.2 (continuous-time Doob $L^p$ maximal
  inequality).
* `Papers.arxiv_2009_06449.IsVolterraJumpSDESolution`,
  `Papers.arxiv_2009_06449.isVolterraJumpSDESolution_of_predictable_ae`:
  strong $L^2$-progressive solution concept for the jump SVIE Eq. (1), independent of the choice
  of predictable almost-everywhere version in the Brownian and compensated Poisson integrals.

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Eq. (1) (lines 234–240): `JumpSpace`, `SVIECoefficients`, `IsVolterraJumpSDESolution`.
  * Lemma 2.1 (lines 243–259): `bihari_osgood_uniqueness`, `bihari_osgood_outer_weight`.
  * Lemma 2.2 (lines 260–266): `doob_lp_submartingale_maximal`, `doob_l2_martingale_maximal`.
  * Assumptions $H_1$–$H_2$ (lines 272–293): `AssumptionsH1`, `AssumptionsH2`, `AssumptionsH1H2`.

## Formalization notes

* Coefficient-letter typographical mismatches in Eq. (1) line 240 and Assumptions $H_1$–$H_2$
  lines 276–283 (`a, b, c` vs. `f, g, h`): aligned consistently with `(f, g, h)` as in Eqs. (1),
  (2), and Example 3.6.
* Lemma 2.1 omits `0 ≤ y(t)` and `0 ≤ z(t)` and writes `G(v) = ∫_0^v ds / α(s)` (divergent at `0`
  under the Osgood hypothesis): repaired with explicit nonnegativity hypotheses in
  `bihari_osgood_uniqueness` and `bihari_osgood_outer_weight`.
* Lemma 2.2 omits sample-path right-continuity of the nonnegative submartingale: repaired with
  almost-sure right-continuity in `doob_lp_submartingale_maximal`.
See `README.md` (`## Formalization Notes`) for full details and counterexamples.
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Punctured jump space, SVIE coefficients, and Assumptions $H_1$–$H_2$ -/

/-- The punctured Euclidean jump space `R₀ = ℝⁿ \ {0}` (`main.tex` line 240), equipped with its
canonical Borel subtype measurable space. -/
abbrev JumpSpace (n : ℕ) : Type :=
  {ξ : EuclideanSpace ℝ (Fin n) // ξ ≠ 0}

/-- Horizon factor `T̃ := max(T, 1)` used throughout Section 3 (`main.tex` line 311). -/
@[expose] def tildeT (T : ℝ≥0) : ℝ :=
  max (T : ℝ) 1

/-- Unfolding lemma for `tildeT`. -/
lemma tildeT_def (T : ℝ≥0) : tildeT T = max (T : ℝ) 1 := rfl

/-- `1 ≤ T̃` for every `T : ℝ≥0`. -/
lemma one_le_tildeT (T : ℝ≥0) : 1 ≤ tildeT T := le_max_right (T : ℝ) 1

/-- `0 < T̃` for every `T : ℝ≥0`. -/
lemma tildeT_pos (T : ℝ≥0) : 0 < tildeT T := zero_lt_one.trans_le (one_le_tildeT T)

/-- `(T : ℝ) ≤ T̃` for every `T : ℝ≥0`. -/
lemma coe_le_tildeT (T : ℝ≥0) : (T : ℝ) ≤ tildeT T := le_max_left (T : ℝ) 1

/-- Deterministic Volterra drift, Brownian diffusion, and Poisson jump kernels `(f, g, h)` for the
`n`-dimensional jump SVIE Eq. (1) (`main.tex` lines 234–240). -/
@[ext]
structure SVIECoefficients (n : ℕ) where
  /-- Drift Volterra kernel `f(t, s, x)` taking values in `ℝⁿ`. -/
  f : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Brownian diffusion Volterra kernel `g(t, s, x)` taking values in `ℝⁿ`. -/
  g : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Compensated-Poisson jump Volterra kernel `h(t, s, x, ξ)` taking values in `ℝⁿ`. -/
  h : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin n) → JumpSpace n → EuclideanSpace ℝ (Fin n)
  /-- Joint Borel strong measurability of `(t, s, x) ↦ f(t, s, x)`. -/
  measurable_f : StronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin n) ↦
    f p.1 p.2.1 p.2.2)
  /-- Joint Borel strong measurability of `(t, s, x) ↦ g(t, s, x)`. -/
  measurable_g : StronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin n) ↦
    g p.1 p.2.1 p.2.2)
  /-- Joint Borel strong measurability of `(t, s, x, ξ) ↦ h(t, s, x, ξ)`. -/
  measurable_h : StronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin n) × JumpSpace n ↦
    h p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- **Assumption $H_1$** (`main.tex` lines 273–277, with coefficient letters aligned to
`(f, g, h)`): linear growth of `‖f(t, s, x)‖²`, `‖g(t, s, x)‖²`, and
`∫_{R₀} ‖h(t, s, x, ξ)‖² ν(dξ)` on `0 ≤ s ≤ t ≤ T` with constant `C > 0`. -/
structure AssumptionsH1 {n : ℕ} (coef : SVIECoefficients n) (ν : Measure (JumpSpace n))
    (T : ℝ≥0) (C : ℝ) : Prop where
  /-- Positivity of the linear-growth constant `C > 0`. -/
  C_pos : 0 < C
  /-- Jump-space square-integrability of `ξ ↦ h(t, s, x, ξ)` with respect to `ν` on
  `0 ≤ s ≤ t ≤ T`. -/
  integrable_h_sq : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x : EuclideanSpace ℝ (Fin n),
    Integrable (fun ξ : JumpSpace n ↦ ‖coef.h t s x ξ‖ ^ 2) ν
  /-- Drift linear growth `‖f(t, s, x)‖² ≤ C (1 + ‖x‖²)`. -/
  norm_f_sq_le : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x : EuclideanSpace ℝ (Fin n),
    ‖coef.f t s x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)
  /-- Diffusion linear growth `‖g(t, s, x)‖² ≤ C (1 + ‖x‖²)`. -/
  norm_g_sq_le : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x : EuclideanSpace ℝ (Fin n),
    ‖coef.g t s x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)
  /-- Jump linear growth `∫_{R₀} ‖h(t, s, x, ξ)‖² ν(dξ) ≤ C (1 + ‖x‖²)`. -/
  integral_h_sq_le : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x : EuclideanSpace ℝ (Fin n),
    ∫ ξ, ‖coef.h t s x ξ‖ ^ 2 ∂ν ≤ C * (1 + ‖x‖ ^ 2)

/-- **Assumption $H_2$** (`main.tex` lines 278–293, with coefficient letters aligned to
`(f, g, h)`): non-Lipschitz Osgood modulus bound with `λ ∈ L²([0, T]; ℝ)` and concave Osgood
modulus `κ`. -/
structure AssumptionsH2 {n : ℕ} (coef : SVIECoefficients n) (ν : Measure (JumpSpace n))
    (T : ℝ≥0) (lam : ℝ → ℝ) (κ : ℝ → ℝ) : Prop where
  /-- `λ ∈ L²([0, T]; ℝ)` with respect to Lebesgue measure. -/
  memLp_lam : MemLp lam 2 (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))
  /-- Concavity of `κ` on `[0, ∞)`. -/
  concave_κ : ConcaveOn ℝ (Set.Ici (0 : ℝ)) κ
  /-- Continuity, monotonicity, `κ(0) = 0`, positivity on `(0, ∞)`, and Osgood divergence
  `∫_{0⁺} dv / κ(v) = ∞`. -/
  osgood_κ : IsOsgoodModulus κ
  /-- Jump-difference square-integrability with respect to `ν` on `0 ≤ s ≤ t ≤ T`. -/
  integrable_h_sub_sq : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
    Integrable (fun ξ : JumpSpace n ↦ ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2) ν
  /-- Drift non-Lipschitz bound `‖f(t, s, x) - f(t, s, y)‖² ≤ λ(t) κ(‖x - y‖²)`. -/
  norm_f_sub_sq_le : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
    ‖coef.f t s x - coef.f t s y‖ ^ 2 ≤ lam (t : ℝ) * κ (‖x - y‖ ^ 2)
  /-- Diffusion non-Lipschitz bound `‖g(t, s, x) - g(t, s, y)‖² ≤ λ(t) κ(‖x - y‖²)`. -/
  norm_g_sub_sq_le : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
    ‖coef.g t s x - coef.g t s y‖ ^ 2 ≤ lam (t : ℝ) * κ (‖x - y‖ ^ 2)
  /-- Jump non-Lipschitz bound
  `∫_{R₀} ‖h(t, s, x, ξ) - h(t, s, y, ξ)‖² ν(dξ) ≤ λ(t) κ(‖x - y‖²)`. -/
  integral_h_sub_sq_le : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
    ∫ ξ, ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2 ∂ν ≤ lam (t : ℝ) * κ (‖x - y‖ ^ 2)

/-- Combined **Assumptions $H_1$–$H_2$** (`main.tex` lines 272–293). -/
structure AssumptionsH1H2 {n : ℕ} (coef : SVIECoefficients n) (ν : Measure (JumpSpace n))
    (T : ℝ≥0) (C : ℝ) (lam : ℝ → ℝ) (κ : ℝ → ℝ) : Prop where
  /-- Linear growth condition $H_1$. -/
  h1 : AssumptionsH1 coef ν T C
  /-- Non-Lipschitz Osgood modulus condition $H_2$. -/
  h2 : AssumptionsH2 coef ν T lam κ

/-! ### Lemmas 2.1 and 2.2 (`main.tex` lines 243–266) -/

/-- **Lemma 2.1 (Bihari–Osgood uniqueness, inner $L^1$ weight)** (`main.tex` lines 243–259):
if `y` is strongly measurable with `0 ≤ y(t) ≤ M` on `[0, T]`, `z ∈ L¹([0, T])` is nonnegative,
`α` is an Osgood modulus, and `y(t) ≤ ∫_0^t z(s) α(y(s)) ds` on `[0, T]`, then `y ≡ 0` on
`[0, T]`. -/
theorem bihari_osgood_uniqueness {y z α : ℝ → ℝ} {T M : ℝ}
    (hα : IsOsgoodModulus α)
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Icc 0 T)))
    (hy_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ y t)
    (hy_bdd : ∀ t ∈ Set.Icc 0 T, y t ≤ M)
    (hz_int : IntegrableOn z (Set.Icc 0 T))
    (hz_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hle : ∀ t ∈ Set.Icc 0 T, y t ≤ ∫ s in (0 : ℝ)..t, z s * α (y s)) :
    ∀ t ∈ Set.Icc 0 T, y t = 0 :=
  ODE.eq_zero_of_le_integral_mul_osgood_of_integrableOn hα hy_meas hy_nn hy_bdd hz_int hz_nn hle

/-- **Lemma 2.1 (Bihari–Osgood uniqueness, outer $L^1$ weight)** (`main.tex` lines 243–259,
528–535): if `y` is strongly measurable with `0 ≤ y(t) ≤ M` on `[0, T]`, `lam ∈ L¹([0, T])` is
nonnegative, `κ` is a concave Osgood modulus, and `y(t) ≤ lam(t) ∫_0^t κ(y(s)) ds` on `[0, T]`,
then `y ≡ 0` on `[0, T]`. -/
theorem bihari_osgood_outer_weight {y lam κ : ℝ → ℝ} {T M : ℝ}
    (hκ : IsOsgoodModulus κ) (hκ_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) κ)
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Icc 0 T)))
    (hy_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ y t)
    (hy_bdd : ∀ t ∈ Set.Icc 0 T, y t ≤ M)
    (hlam_int : IntegrableOn lam (Set.Icc 0 T))
    (hlam_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ lam t)
    (hle : ∀ t ∈ Set.Icc 0 T, y t ≤ lam t * ∫ s in (0 : ℝ)..t, κ (y s)) :
    ∀ t ∈ Set.Icc 0 T, y t = 0 :=
  ODE.eq_zero_of_le_outer_mul_integral_mul_osgood hκ hκ_conc hy_meas hy_nn hy_bdd hlam_int
    hlam_nn hle

/-- **Lemma 2.2 (Doob's $L^p$ submartingale maximal inequality)** (`main.tex` lines 260–266):
for any nonnegative `P`-almost-surely right-continuous submartingale `X` and any `p > 1`,
`E[(sup_{0 ≤ s ≤ t} X(s))^p] ≤ (p / (p - 1))^p E[X(t)^p]`. -/
theorem doob_lp_submartingale_maximal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {p : ℝ}
    (hX : Submartingale X ℱ P) (hX_nn : ∀ s ≤ t, 0 ≤ᵐ[P] X s)
    (hX_rc : ∀ᵐ ω ∂P, ∀ s < t, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi s) s)
    (hp : 1 < p) (hXt : MemLp (X t) (ENNReal.ofReal p) P) :
    ∫ ω, (⨆ s : Set.Icc (0 : ℝ≥0) t, X s ω) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, X t ω ^ p ∂P :=
  hX.integral_rpow_iSup_Icc_le hX_nn hX_rc hp hXt

/-- **$L^2$ Banach-martingale specialization of Lemma 2.2**:
`E[(sup_{0 ≤ s ≤ t} ‖M(s)‖)^2] ≤ 4 E[‖M(t)‖^2]` for any right-continuous martingale `M`. -/
theorem doob_l2_martingale_maximal {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → E} {t : ℝ≥0}
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ s < t, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi s) s)
    (hMt : MemLp (M t) 2 P) :
    ∫ ω, (⨆ s : Set.Icc (0 : ℝ≥0) t, ‖M s ω‖) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M t ω‖ ^ 2 ∂P :=
  hM.integral_sq_iSup_Icc_norm_le hM_rc hMt

/-! ### Integrand measurability, $L^2$ bounds, and SVIE solution concept (Eq. (1)) -/

section IntegrandsAndSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
  {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}

omit [SigmaFinite ν] in
/-- Almost-everywhere bound `p.1 ≤ t` on `(timeMeasure t).prod P`. -/
lemma ae_fst_le_timeMeasure_prod (t : ℝ≥0) :
    ∀ᵐ (p : ℝ≥0 × Ω) ∂((TauCeti.Probability.timeMeasure t).prod P), p.1 ≤ t := by
  have h1 : ∀ᵐ (s : ℝ≥0) ∂(TauCeti.Probability.timeMeasure t), s ≤ t := by
    rw [timeMeasure_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hs.2
  exact (Measure.quasiMeasurePreserving_fst
    (μ := TauCeti.Probability.timeMeasure t) (ν := P)).ae h1

omit [SigmaFinite ν] in
/-- Monotonicity of `(timeMeasure t).prod P` in the horizon `t ≤ T`. -/
lemma timeMeasure_prod_mono (P : Measure Ω) [SFinite P] {t T : ℝ≥0} (ht : t ≤ T) :
    (TauCeti.Probability.timeMeasure t).prod P ≤
      (TauCeti.Probability.timeMeasure T).prod P := by
  refine Measure.prod_mono ?_ le_rfl
  rw [timeMeasure_def, timeMeasure_def]
  exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl

/-- Truncated parametric Brownian Volterra integrand `(t, s, ω) ↦ 1_{t ≤ T} g(t, s, X(s, ω))`. -/
def brownianKernel (coef : SVIECoefficients n) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  if t ≤ T then coef.g t s (X s ω) else 0

/-- Truncated parametric Poisson Volterra integrand
`(t, s, ω, ξ) ↦ 1_{t ≤ T} h(t, s, X(s, ω), ξ)`. -/
def poissonKernel (coef : SVIECoefficients n) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t s : ℝ≥0) (ω : Ω) (ξ : JumpSpace n) :
    EuclideanSpace ℝ (Fin n) :=
  if t ≤ T then coef.h t s (X s ω) ξ else 0

@[simp]
lemma brownianKernel_of_le (coef : SVIECoefficients n) {T t : ℝ≥0} (ht : t ≤ T)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ≥0) (ω : Ω) :
    brownianKernel coef T X t s ω = coef.g t s (X s ω) := by
  simp [brownianKernel, ht]

@[simp]
lemma poissonKernel_of_le (coef : SVIECoefficients n) {T t : ℝ≥0} (ht : t ≤ T)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ≥0) (ω : Ω) (ξ : JumpSpace n) :
    poissonKernel coef T X t s ω ξ = coef.h t s (X s ω) ξ := by
  simp [poissonKernel, ht]

/-- Joint `(ℬ(ℝ≥0) ⊗ ℱ.predictable)` strong measurability of `brownianKernel` for any strongly
predictable `X`. -/
lemma stronglyMeasurable_brownianKernel (coef : SVIECoefficients n) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStronglyPredictable ℱ X) :
    StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ brownianKernel coef T X q.1 q.2.1 q.2.2) := by
  let : MeasurableSpace (ℝ≥0 × (ℝ≥0 × Ω)) :=
    (inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable
  have hm_t : Measurable (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ q.1) := measurable_fst
  have hm_s : Measurable (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ q.2.1) :=
    ℱ.measurable_fst_predictable.comp measurable_snd
  have hX_sm : StronglyMeasurable (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ X q.2.1 q.2.2) :=
    hX.comp_measurable measurable_snd
  have harg : Measurable (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ (q.1, q.2.1, X q.2.1 q.2.2)) :=
    hm_t.prodMk (hm_s.prodMk hX_sm.measurable)
  have hg_sm : StronglyMeasurable (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ coef.g q.1 q.2.1 (X q.2.1 q.2.2)) :=
    coef.measurable_g.comp_measurable harg
  have hset : MeasurableSet {q : ℝ≥0 × (ℝ≥0 × Ω) | q.1 ≤ T} :=
    (measurableSet_Iic (a := T)).preimage hm_t
  have heq : (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ brownianKernel coef T X q.1 q.2.1 q.2.2) =
      {q | q.1 ≤ T}.indicator fun q ↦ coef.g q.1 q.2.1 (X q.2.1 q.2.2) := by
    ext q; by_cases hq : q.1 ≤ T <;> simp [brownianKernel, hq]
  rw [heq]
  exact hg_sm.indicator hset

/-- Joint `(ℬ(ℝ≥0) ⊗ (ℱ.predictable ⊗ ℬ(R₀)))` strong measurability of `poissonKernel` for any
strongly predictable `X`. -/
lemma stronglyMeasurable_poissonKernel (coef : SVIECoefficients n) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStronglyPredictable ℱ X) :
    StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦
        poissonKernel coef T X q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  let mP : MeasurableSpace ((ℝ≥0 × Ω) × JumpSpace n) := ℱ.predictable.prod inferInstance
  let : MeasurableSpace (ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n)) :=
    (inferInstance : MeasurableSpace ℝ≥0).prod mP
  have hm_t : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦ q.1) := measurable_fst
  have hm_p : Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod mP, ℱ.predictable]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦ q.2.1) :=
    (@measurable_fst _ _ ℱ.predictable (inferInstance : MeasurableSpace (JumpSpace n))).comp
      measurable_snd
  have hm_s : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦ q.2.1.1) :=
    ℱ.measurable_fst_predictable.comp hm_p
  have hm_z : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦ q.2.2) :=
    (@measurable_snd _ _ ℱ.predictable (inferInstance : MeasurableSpace (JumpSpace n))).comp
      measurable_snd
  have hX_sm : StronglyMeasurable (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦
      X q.2.1.1 q.2.1.2) := hX.comp_measurable hm_p
  have harg : Measurable (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦
      (q.1, q.2.1.1, X q.2.1.1 q.2.1.2, q.2.2)) :=
    hm_t.prodMk (hm_s.prodMk (hX_sm.measurable.prodMk hm_z))
  have hh_sm : StronglyMeasurable (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦
      coef.h q.1 q.2.1.1 (X q.2.1.1 q.2.1.2) q.2.2) :=
    coef.measurable_h.comp_measurable harg
  have hset : MeasurableSet {q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) | q.1 ≤ T} :=
    (measurableSet_Iic (a := T)).preimage hm_t
  have heq : (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × JumpSpace n) ↦
      poissonKernel coef T X q.1 q.2.1.1 q.2.1.2 q.2.2) =
      {q | q.1 ≤ T}.indicator fun q ↦ coef.h q.1 q.2.1.1 (X q.2.1.1 q.2.1.2) q.2.2 := by
    ext q; by_cases hq : q.1 ≤ T <;> simp [poissonKernel, hq]
  rw [heq]
  exact hh_sm.indicator hset

/-- Joint progressive measurability on `Set.Iic S` for
`(t, s, ω) ↦ 1_{s ≤ t ∧ t ≤ T} f(t, s, X(s, ω))` when `X` is strongly `ℱ`-progressive. -/
lemma stronglyMeasurable_driftKernel_on_Iic (coef : SVIECoefficients n) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStronglyProgressive ℱ X) (S : ℝ≥0) :
    StronglyMeasurable[(inferInstance : MeasurableSpace (Set.Iic S)).prod
        ((inferInstance : MeasurableSpace (Set.Iic S)).prod (ℱ S))]
      (fun r : Set.Iic S × (Set.Iic S × Ω) ↦
        if r.2.1.1 ≤ r.1.1 then
          (if r.1.1 ≤ T then coef.f r.1.1 r.2.1.1 (X r.2.1.1 r.2.2) else 0)
        else 0) := by
  let : MeasurableSpace (Set.Iic S × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic S)).prod (ℱ S)
  let : MeasurableSpace (Set.Iic S × (Set.Iic S × Ω)) :=
    (inferInstance : MeasurableSpace (Set.Iic S)).prod
      ((inferInstance : MeasurableSpace (Set.Iic S)).prod (ℱ S))
  have hm_t : Measurable (fun r : Set.Iic S × (Set.Iic S × Ω) ↦ r.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hm_s : Measurable (fun r : Set.Iic S × (Set.Iic S × Ω) ↦ r.2.1.1) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hX_sm : StronglyMeasurable (fun r : Set.Iic S × (Set.Iic S × Ω) ↦ X r.2.1.1 r.2.2) :=
    (hX S).comp_measurable measurable_snd
  have hf_sm : StronglyMeasurable (fun r : Set.Iic S × (Set.Iic S × Ω) ↦
      coef.f r.1.1 r.2.1.1 (X r.2.1.1 r.2.2)) :=
    coef.measurable_f.comp_measurable (hm_t.prodMk (hm_s.prodMk hX_sm.measurable))
  have hm_set : MeasurableSet
      {r : Set.Iic S × (Set.Iic S × Ω) | r.2.1.1 ≤ r.1.1 ∧ r.1.1 ≤ T} :=
    (measurableSet_le hm_s hm_t).inter ((measurableSet_Iic (a := T)).preimage hm_t)
  have heq : (fun r : Set.Iic S × (Set.Iic S × Ω) ↦
      if r.2.1.1 ≤ r.1.1 then
        (if r.1.1 ≤ T then coef.f r.1.1 r.2.1.1 (X r.2.1.1 r.2.2) else 0)
      else 0) =
      {r : Set.Iic S × (Set.Iic S × Ω) | r.2.1.1 ≤ r.1.1 ∧ r.1.1 ≤ T}.indicator fun r ↦
        coef.f r.1.1 r.2.1.1 (X r.2.1.1 r.2.2) := by
    funext r
    let A : Set (Set.Iic S × (Set.Iic S × Ω)) := {r | r.2.1.1 ≤ r.1.1 ∧ r.1.1 ≤ T}
    change (if r.2.1.1 ≤ r.1.1 then
        (if r.1.1 ≤ T then coef.f r.1.1 r.2.1.1 (X r.2.1.1 r.2.2) else 0)
      else 0) = A.indicator (fun r ↦ coef.f r.1.1 r.2.1.1 (X r.2.1.1 r.2.2)) r
    by_cases h1 : r.2.1.1 ≤ r.1.1 <;> by_cases h2 : r.1.1 ≤ T
    · have hm : r ∈ A := ⟨h1, h2⟩
      simp [h1, h2, Set.indicator_of_mem hm]
    · have hm : r ∉ A := fun h ↦ h2 h.2
      simp [h1, h2, Set.indicator_of_notMem hm]
    · have hm : r ∉ A := fun h ↦ h1 h.1
      simp [h1, Set.indicator_of_notMem hm]
    · have hm : r ∉ A := fun h ↦ h1 h.1
      simp [h1, Set.indicator_of_notMem hm]
  rw [heq]
  exact hf_sm.indicator hm_set

/-- Fixed-time predictability of `(s, ω) ↦ 1_{s ≤ t} g(t, s, v(s, ω))` for strongly predictable
`v`. -/
lemma isStronglyPredictable_ite_g (coef : SVIECoefficients n)
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hv_pred : IsStronglyPredictable ℱ v) (t : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ t then coef.g t s (v s ω) else 0) := by
  have hm_t_id : Measurable[ℱ.predictable,
      (inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (t, p)) :=
    (@measurable_const ℝ≥0 (ℝ≥0 × Ω) inferInstance ℱ.predictable t).prodMk
      (@measurable_id (ℝ≥0 × Ω) ℱ.predictable)
  have h1 : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ coef.g t p.1 (v p.1 p.2)) := by
    simpa only [Function.comp_def, brownianKernel_of_le coef le_rfl] using
      (stronglyMeasurable_brownianKernel coef t hv_pred).comp_measurable hm_t_id
  have hm_le : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ t} :=
    (measurableSet_Iic (a := t)).preimage ℱ.measurable_fst_predictable
  have heq : Function.uncurry (fun s ω ↦ if s ≤ t then coef.g t s (v s ω) else 0) =
      {p | p.1 ≤ t}.indicator (fun p ↦ coef.g t p.1 (v p.1 p.2)) := by
    funext ⟨s, ω⟩; by_cases hs : s ≤ t <;> simp [hs]
  change StronglyMeasurable[ℱ.predictable] _
  rw [heq]
  exact h1.indicator hm_le

/-- Fixed-time joint predictable–spatial measurability of
`(s, ω, ξ) ↦ 1_{s ≤ t} h(t, s, v(s, ω), ξ)` for strongly predictable `v`. -/
lemma stronglyMeasurable_ite_h (coef : SVIECoefficients n)
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hv_pred : IsStronglyPredictable ℱ v) (t : ℝ≥0) :
    StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦
        if p.1.1 ≤ t then coef.h t p.1.1 (v p.1.1 p.1.2) p.2 else 0) := by
  have hm_t_id : Measurable[ℱ.predictable.prod inferInstance,
      (inferInstance : MeasurableSpace ℝ≥0).prod (ℱ.predictable.prod inferInstance)]
      (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ (t, p)) :=
    (@measurable_const ℝ≥0 ((ℝ≥0 × Ω) × JumpSpace n) inferInstance
      (ℱ.predictable.prod inferInstance) t).prodMk
      (@measurable_id ((ℝ≥0 × Ω) × JumpSpace n) (ℱ.predictable.prod inferInstance))
  have h1 : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ coef.h t p.1.1 (v p.1.1 p.1.2) p.2) := by
    simpa only [Function.comp_def, poissonKernel_of_le coef le_rfl] using
      (stronglyMeasurable_poissonKernel coef t hv_pred).comp_measurable hm_t_id
  have hm_le : MeasurableSet[ℱ.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × JumpSpace n | p.1.1 ≤ t} :=
    (measurableSet_Iic (a := t)).preimage
      (ℱ.measurable_fst_predictable.comp
        (@measurable_fst _ _ ℱ.predictable (inferInstance : MeasurableSpace (JumpSpace n))))
  have heq : (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦
      if p.1.1 ≤ t then coef.h t p.1.1 (v p.1.1 p.1.2) p.2 else 0) =
      {p | p.1.1 ≤ t}.indicator (fun p ↦ coef.h t p.1.1 (v p.1.1 p.1.2) p.2) := by
    funext p; by_cases hs : p.1.1 ≤ t <;> simp [hs]
  rw [heq]
  exact h1.indicator hm_le

omit [SigmaFinite ν] in
/-- Under $H_1$, for any strongly predictable `V ∈ L²((timeMeasure T).prod P)`, the truncated
Brownian kernel `s ↦ 1_{s ≤ t} brownianKernel coef T V t s` is Euclidean Brownian integrable for
every `t : ℝ≥0`. -/
lemma euclideanBrownianIntegrable_brownianKernel [IsProbabilityMeasure P]
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hV_pred : IsStronglyPredictable ℱ V)
    (hV_lp : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    (t : ℝ≥0) :
    EuclideanBrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ t then brownianKernel coef T V t s ω else 0) := by
  by_cases ht : t ≤ T
  · have hm_t_id : Measurable[ℱ.predictable,
        (inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ (t, p)) :=
      (@measurable_const ℝ≥0 (ℝ≥0 × Ω) inferInstance ℱ.predictable t).prodMk
        (@measurable_id (ℝ≥0 × Ω) ℱ.predictable)
    have hpred_t : IsStronglyPredictable ℱ (fun s ω ↦ brownianKernel coef T V t s ω) :=
      (stronglyMeasurable_brownianKernel coef T hV_pred).comp_measurable hm_t_id
    refine euclideanBrownianIntegrable_ite_le_of_memLp hpred_t t ?_
    have hV_t : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure t).prod P) :=
      hV_lp.mono_measure (timeMeasure_prod_mono P ht)
    have h_asm : AEStronglyMeasurable
        (Function.uncurry fun s ω ↦ brownianKernel coef T V t s ω)
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      (hpred_t.mono ℱ.predictable_le_prod).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm h_asm]
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ C * (1 + ‖V p.1 p.2‖ ^ 2))
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      ((integrable_const (1 : ℝ)).add hV_t.norm.integrable_sq).const_mul C
    refine Integrable.mono' hdom (h_asm.norm.pow 2) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod t] with ⟨s, ω⟩ hst
    simp only [Function.uncurry_apply_pair, brownianKernel_of_le coef ht, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hH1.norm_g_sq_le hst ht (V s ω)
  · have hzero : (fun s ω ↦ if s ≤ t then brownianKernel coef T V t s ω else 0) = 0 := by
      ext s ω; simp [brownianKernel, ht]
    rw [hzero]
    exact euclideanBrownianIntegrable_zero ℱ P

/-- Under $H_1$, for any strongly predictable `V ∈ L²((timeMeasure T).prod P)`, the truncated
Poisson kernel `(s, ω, ξ) ↦ 1_{s ≤ t} poissonKernel coef T V t s ω ξ` is Euclidean
compensated-Poisson integrable for every `t : ℝ≥0`. -/
lemma isEuclideanCompensatedPoissonIntegrable_poissonKernel [IsProbabilityMeasure P]
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hV_pred : IsStronglyPredictable ℱ V)
    (hV_lp : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    (t : ℝ≥0) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω ξ ↦ if s ≤ t then poissonKernel coef T V t s ω ξ else 0) := by
  by_cases ht : t ≤ T
  · have hm_t_id : Measurable[ℱ.predictable.prod inferInstance,
        (inferInstance : MeasurableSpace ℝ≥0).prod (ℱ.predictable.prod inferInstance)]
        (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ (t, p)) :=
      (@measurable_const ℝ≥0 ((ℝ≥0 × Ω) × JumpSpace n) inferInstance
        (ℱ.predictable.prod inferInstance) t).prodMk
        (@measurable_id ((ℝ≥0 × Ω) × JumpSpace n) (ℱ.predictable.prod inferInstance))
    have hsm_t : StronglyMeasurable[ℱ.predictable.prod inferInstance]
        (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ poissonKernel coef T V t p.1.1 p.1.2 p.2) :=
      (stronglyMeasurable_poissonKernel coef T hV_pred).comp_measurable hm_t_id
    refine isEuclideanCompensatedPoissonIntegrable_ite_le_of_memLp hsm_t t ?_
    have hV_t : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure t).prod P) :=
      hV_lp.mono_measure (timeMeasure_prod_mono P ht)
    have hm_le := compensatedPoisson_predictable_prod_le ℱ (Z := JumpSpace n)
    have h_asm : AEStronglyMeasurable
        (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ poissonKernel coef T V t p.1.1 p.1.2 p.2)
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) :=
      (hsm_t.mono hm_le).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm h_asm]
    have h_sq_asm : AEStronglyMeasurable
        (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦ ‖poissonKernel coef T V t p.1.1 p.1.2 p.2‖ ^ 2)
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) := h_asm.norm.pow 2
    rw [integrable_prod_iff h_sq_asm]
    have hs_le := ae_fst_le_timeMeasure_prod (P := P) t
    refine ⟨?_, ?_⟩
    · filter_upwards [hs_le] with ⟨s, ω⟩ hst
      simpa [poissonKernel_of_le coef ht] using hH1.integrable_h_sq hst ht (V s ω)
    · have hdom : Integrable (fun q : ℝ≥0 × Ω ↦ C * (1 + ‖V q.1 q.2‖ ^ 2))
          ((TauCeti.Probability.timeMeasure t).prod P) :=
        ((integrable_const (1 : ℝ)).add hV_t.norm.integrable_sq).const_mul C
      refine Integrable.mono' hdom h_sq_asm.norm.integral_prod_right' ?_
      filter_upwards [hs_le] with ⟨s, ω⟩ hst
      have hnn : 0 ≤ ∫ ξ, ‖‖poissonKernel coef T V t s ω ξ‖ ^ 2‖ ∂ν :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have heq_int : (∫ ξ, ‖‖poissonKernel coef T V t s ω ξ‖ ^ 2‖ ∂ν) =
          ∫ ξ, ‖coef.h t s (V s ω) ξ‖ ^ 2 ∂ν :=
        integral_congr_ae (.of_forall fun ξ ↦ by
          simp only [poissonKernel_of_le coef ht, Real.norm_eq_abs]
          exact abs_of_nonneg (sq_nonneg _))
      rw [heq_int]
      exact hH1.integral_h_sq_le hst ht (V s ω)
  · have hzero : (fun s ω ξ ↦ if s ≤ t then poissonKernel coef T V t s ω ξ else 0) = 0 := by
      ext s ω ξ; simp [poissonKernel, ht]
    rw [hzero]
    exact isEuclideanCompensatedPoissonIntegrable_zero ℱ ν P

/-- Almost-sure congruence of Brownian and compensated Poisson Volterra integrals at time `t`
across two `(timeMeasure t).prod P`-almost-everywhere equal predictable processes `v₁, v₂`. -/
lemma stochasticVolterra_congr_of_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (coef : SVIECoefficients n) {t : ℝ≥0}
    {v₁ v₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hv₂_pred : IsStronglyPredictable ℱ v₂)
    (hbi₁ : EuclideanBrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ t then coef.g t s (v₁ s ω) else 0))
    (hpi₁ : IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω ξ ↦ if s ≤ t then coef.h t s (v₁ s ω) ξ else 0))
    (hv_eq : Function.uncurry v₁ =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
      Function.uncurry v₂) :
    (euclideanItoIntegral hW (fun s ω' ↦ if s ≤ t then coef.g t s (v₁ s ω') else 0) t =ᵐ[P]
      euclideanItoIntegral hW (fun s ω' ↦ if s ≤ t then coef.g t s (v₂ s ω') else 0) t) ∧
    (euclideanCompensatedPoissonIntegral ℱ N ν P
        (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v₁ s ω') ξ else 0) t =ᵐ[P]
      euclideanCompensatedPoissonIntegral ℱ N ν P
        (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v₂ s ω') ξ else 0) t) := by
  have := hN.isProbabilityMeasure
  have hnull_S (S : ℝ≥0) : ((TauCeti.Probability.timeMeasure S).prod P)
      {q : ℝ≥0 × Ω | q.1 ≤ t ∧ v₁ q.1 q.2 ≠ v₂ q.1 q.2} = 0 := by
    have hsub : {q : ℝ≥0 × Ω | q.1 ≤ t ∧ v₁ q.1 q.2 ≠ v₂ q.1 q.2} ⊆
        ({0} ×ˢ Set.univ) ∪ {q : ℝ≥0 × Ω | v₁ q.1 q.2 ≠ v₂ q.1 q.2} ∩
          (Set.Ioc 0 t ×ˢ Set.univ) := by
      rintro ⟨s, ω⟩ ⟨hst, hne⟩
      rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from bot_le) with rfl | hs0
      · exact Or.inl ⟨rfl, trivial⟩
      · exact Or.inr ⟨hne, ⟨hs0, hst⟩, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    · have hle_res : ((TauCeti.Probability.timeMeasure S).prod P).restrict
          (Set.Ioc 0 t ×ˢ Set.univ) ≤ (TauCeti.Probability.timeMeasure t).prod P := by
        rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_restrict]
        exact timeMeasure_prod_mono P (min_le_left t S)
      have h1 : (((TauCeti.Probability.timeMeasure S).prod P).restrict
          (Set.Ioc 0 t ×ˢ Set.univ)) {q : ℝ≥0 × Ω | v₁ q.1 q.2 ≠ v₂ q.1 q.2} = 0 :=
        nonpos_iff_eq_zero.mp ((hle_res _).trans (ae_iff.mp hv_eq).le)
      rwa [Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ)] at h1
  refine ⟨?_, ?_⟩
  · refine (euclideanItoIntegral_congr_indist hW hc hbi₁
      (isStronglyPredictable_ite_g coef hv₂_pred t) fun S ↦ ?_).ae_eq_eval t
    filter_upwards [compl_mem_ae_iff.mpr (hnull_S S)] with ⟨s, ω⟩ hp
    by_cases hs : s ≤ t
    · have heq_v : v₁ s ω = v₂ s ω := not_ne_iff.mp fun hne ↦ hp ⟨hs, hne⟩
      simp [hs, heq_v]
    · simp [hs]
  · refine (euclideanCompensatedPoissonIntegral_congr_indist hN hpi₁
      (stronglyMeasurable_ite_h coef hv₂_pred t) fun S ↦ ?_).ae_eq_eval t
    have hnull_p : (((TauCeti.Probability.timeMeasure S).prod P).prod ν)
        ({q : ℝ≥0 × Ω | q.1 ≤ t ∧ v₁ q.1 q.2 ≠ v₂ q.1 q.2} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hnull_S S, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull_p] with ⟨⟨s, ω⟩, ξ⟩ hp
    by_cases hs : s ≤ t
    · have heq_v : v₁ s ω = v₂ s ω := not_ne_iff.mp fun hne ↦ hp ⟨⟨hs, hne⟩, trivial⟩
      simp [hs, heq_v]
    · simp [hs]

/-- **Strong $L^2$-progressive solution to the jump SVIE Eq. (1)** (`main.tex` lines 234–240)
on `[0, T]`: `x` is strongly `ℱ`-progressive, satisfies `sup_{t ≤ T} E‖x(t)‖² < ∞`, and for every
strongly predictable `(timeMeasure T).prod P`-almost-everywhere version `x_pred` of `x` and every
`t ∈ [0, T]`, Eq. (1) holds `P`-almost surely. -/
structure IsVolterraJumpSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (coef : SVIECoefficients n) (T : ℝ≥0)
    (φ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Global strong `ℱ`-progressiveness of `x`. -/
  progressive : IsStronglyProgressive ℱ x
  /-- Square-integrability of `x(t)` at every fixed time `t ≤ T`. -/
  memLp_eval : ∀ t ≤ T, MemLp (x t) 2 P
  /-- Uniform `L²(P)` bound `sup_{t ≤ T} E‖x(t)‖² < ∞` on `[0, T]`. -/
  bdd_norm_sq : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ M
  /-- Fixed-time integral equation Eq. (1) for every predictable `(timeMeasure T).prod P`-a.e.
  version `x_pred` of `x`. -/
  eq_ae : ∀ (x_pred : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)),
    IsStronglyPredictable ℱ x_pred →
    Function.uncurry x_pred =ᵐ[(TauCeti.Probability.timeMeasure T).prod P] Function.uncurry x →
    ∀ t ≤ T,
      EuclideanBrownianIntegrable ℱ P
        (fun s ω ↦ if s ≤ t then coef.g t s (x_pred s ω) else 0) ∧
      IsEuclideanCompensatedPoissonIntegrable ℱ ν P
        (fun s ω ξ ↦ if s ≤ t then coef.h t s (x_pred s ω) ξ else 0) ∧
      (x t =ᵐ[P] fun ω ↦
        φ t ω +
          (∫ s in Set.Ioc 0 t, coef.f t s (x s ω) ∂TauCeti.nnvolume) +
          euclideanItoIntegral hW
            (fun s ω' ↦ if s ≤ t then coef.g t s (x_pred s ω') else 0) t ω +
          euclideanCompensatedPoissonIntegral ℱ N ν P
            (fun s ω' ξ ↦ if s ≤ t then coef.h t s (x_pred s ω') ξ else 0) t ω)

omit [SigmaFinite ν] in
/-- Any strongly `ℱ`-progressive process `X` with uniformly bounded `E‖X(t)‖² ≤ M` on `[0, T]`
belongs to `L²((timeMeasure T).prod P)`. -/
lemma memLp_prod_of_progressive_bdd [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX_prog : IsStronglyProgressive ℱ X)
    {T : ℝ≥0} {M : ℝ}
    (hX_lp : ∀ t ≤ T, MemLp (X t) 2 P)
    (hX_bdd : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ M) :
    MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure T).prod P) := by
  obtain ⟨V, hV_pred, hV_ae⟩ := hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
  have hX_asm : AEStronglyMeasurable (Function.uncurry X)
      ((TauCeti.Probability.timeMeasure T).prod P) :=
    (hV_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr (hV_ae T)
  rw [memLp_two_iff_integrable_sq_norm hX_asm]
  have hX_sq_asm : AEStronglyMeasurable (fun x : ℝ≥0 × Ω ↦ ‖Function.uncurry X x‖ ^ 2)
      ((TauCeti.Probability.timeMeasure T).prod P) := hX_asm.norm.pow 2
  rw [integrable_prod_iff hX_sq_asm]
  have ht_le : ∀ᵐ (t : ℝ≥0) ∂(TauCeti.Probability.timeMeasure T), t ≤ T := by
    rw [timeMeasure_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ht.2
  refine ⟨?_, ?_⟩
  · filter_upwards [ht_le] with t ht
    exact (hX_lp t ht).norm.integrable_sq
  · refine Integrable.mono' (integrable_const (max M 0))
      hX_sq_asm.norm.integral_prod_right' ?_
    filter_upwards [ht_le] with t ht
    dsimp only [Function.uncurry_apply_pair]
    have hnn : 0 ≤ ∫ ω, ‖‖X t ω‖ ^ 2‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have heq : (∫ ω, ‖‖X t ω‖ ^ 2‖ ∂P) = ∫ ω, ‖X t ω‖ ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [heq]
    exact (hX_bdd t ht).trans (le_max_left M 0)

/-- Independence of predictable version: to verify `IsVolterraJumpSDESolution` under $H_1$, it
suffices to check Eq. (1) for **one** strongly predictable
`(timeMeasure T).prod P`-almost-everywhere version `v₀` of `x`. -/
theorem isVolterraJumpSDESolution_of_predictable_ae
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    {φ x v₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_prog : IsStronglyProgressive ℱ x)
    (hx_lp : ∀ t ≤ T, MemLp (x t) 2 P)
    (hx_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ M)
    (hv₀_pred : IsStronglyPredictable ℱ v₀)
    (hv₀_ae : Function.uncurry v₀ =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry x)
    (heq₀ : ∀ t ≤ T, x t =ᵐ[P] fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (x s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v₀ s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v₀ s ω') ξ else 0) t ω) :
    IsVolterraJumpSDESolution hW hc hN coef T φ x := by
  have := hN.isProbabilityMeasure
  obtain ⟨M, hM0, hMbdd⟩ := hx_bdd
  have hx_prod_lp : MemLp (Function.uncurry x) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    memLp_prod_of_progressive_bdd hx_prog hx_lp hMbdd
  have hv₀_lp : MemLp (Function.uncurry v₀) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hx_prod_lp.ae_eq hv₀_ae.symm
  refine ⟨hx_prog, hx_lp, ⟨M, hM0, hMbdd⟩, fun v hv_pred hv_ae t ht ↦ ?_⟩
  have hv_lp : MemLp (Function.uncurry v) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hx_prod_lp.ae_eq hv_ae.symm
  have hbi₀ := euclideanBrownianIntegrable_brownianKernel hH1 hv₀_pred hv₀_lp t
  have hbi := euclideanBrownianIntegrable_brownianKernel hH1 hv_pred hv_lp t
  have hpi₀ := isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hv₀_pred hv₀_lp t
  have hpi := isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hv_pred hv_lp t
  simp only [brownianKernel_of_le coef ht] at hbi₀ hbi
  simp only [poissonKernel_of_le coef ht] at hpi₀ hpi
  have hv₀_eq_v : Function.uncurry v₀ =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
      Function.uncurry v := ae_mono (timeMeasure_prod_mono P ht) (hv₀_ae.trans hv_ae.symm)
  obtain ⟨hito_eq, hpois_eq⟩ := stochasticVolterra_congr_of_ae_eq hW hc hN coef hv_pred
    hbi₀ hpi₀ hv₀_eq_v
  refine ⟨hbi, hpi, ?_⟩
  filter_upwards [heq₀ t ht, hito_eq, hpois_eq] with ω h1 h2 h3
  rw [h1, h2, h3]

end IntegrandsAndSolution

end

end

end arxiv_2009_06449

end Papers
