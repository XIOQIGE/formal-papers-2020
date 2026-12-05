module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Salim, Anna Korba, Giulia Luise, "The
   Wasserstein Proximal Gradient Algorithm", arXiv:2002.03035v3, https://arxiv.org/abs/2002.03035.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2002_03035.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

/-!
# The Wasserstein Forward-Backward Euler Scheme

Formalization under standard Lean axioms of the composite variational minimization template
`min_{μ ∈ P₂(ℝᵈ)} ℰ_F(μ) + ℋ(μ)`, the standing smoothness and strong-convexity assumptions on the
potential `F : ℝᵈ → ℝ`, the regularity, JKO-well-posedness, and generalized geodesic convexity
assumptions on the nonsmooth regularizer `ℋ : P₂(ℝᵈ) → (-∞, +∞]`, and the Forward-Backward Euler
splitting scheme on `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`.

## Main declarations

* `Papers.arxiv_2002_03035.potentialObj` and `Papers.arxiv_2002_03035.compositeObj`: the potential
  energy `ℰ_F(μ) = ∫ F(x) dμ(x)` and composite objective `𝒢(μ) = ℰ_F(μ) + ℋ(μ)` on `P₂(ℝᵈ)`.
* `Papers.arxiv_2002_03035.AssumptionA1` and `Papers.arxiv_2002_03035.AssumptionA2`: standing
  `L`-smoothness and `λ`-strong convexity assumptions on `F : ℝᵈ → ℝ`, together with quadratic
  upper/lower bounds (`AssumptionA1.apply_le_add_inner_add`,
  `AssumptionA2.apply_le_sub_inner_sub`), step-size division bridges
  (`gamma_lt_one_div_iff_mul_lt_one`, `gamma_le_one_div_iff_mul_le_one`), linear gradient growth,
  and square/Bochner integrability on `P₂(ℝᵈ)`.
* `Papers.arxiv_2002_03035.AssumptionB1`, `Papers.arxiv_2002_03035.AssumptionB2`, and
  `Papers.arxiv_2002_03035.AssumptionB3`: properness, lower semicontinuity, regularity of the
  effective domain `D(ℋ) ⊆ P₂ʳ(ℝᵈ)`, JKO nonemptiness for small step sizes, and convexity along
  generalized geodesics, along with extended-real finiteness and optimality lemmas for
  `compositeObj`.
* `Papers.arxiv_2002_03035.forwardMap`, `Papers.arxiv_2002_03035.forwardStep`, and
  `Papers.arxiv_2002_03035.IsFBSequence`: the Euclidean forward-Euler gradient map `I - γ ∇ F`, its
  `P₂(ℝᵈ)` pushforward operator `(I - γ ∇ F)_#`, and iterative trajectories of the Forward-Backward
  Euler scheme (`AssumptionB2.exists_isFBSequence`).

## Source correspondence

Read against `Introduction.tex` (Section 1) and `Algorithm.tex` (Section 3 of `arXiv:2002.03035v3`):

* Composite minimization template (Eq. (1), `Introduction.tex:38–41`, `Algorithm.tex:27–32`):
  `potentialObj`, `potentialObj_eq_coe_integral_of_integrable`, `compositeObj`.
* Potential smoothness and strong convexity (`Algorithm.tex:32–42`, Assumptions A1–A2,
  Eqs. (15)–(16)): `AssumptionA1`, `AssumptionA1.hasLipschitzGrad`,
  `assumptionA1_of_hasLipschitzGrad`, `AssumptionA1.apply_le_add_inner_add`,
  `AssumptionA1.apply_le_add_inner_add'`, `gamma_lt_one_div_iff_mul_lt_one`,
  `gamma_le_one_div_iff_mul_le_one`, `AssumptionA1.norm_gradient_le`, `AssumptionA1.memLp_gradient`,
  `AssumptionA1.integrable`, `AssumptionA1.integrable_comp_of_memLp`,
  `AssumptionA1.potentialObj_eq_coe_integral`, `AssumptionA2`,
  `AssumptionA2.apply_le_sub_inner_sub`, `AssumptionA2.add_inner_add_le`,
  `AssumptionA2.le_of_assumptionA1`.
* Nonsmooth regularizer assumptions (`Algorithm.tex:53–58`, Assumptions B1–B3): `AssumptionB1`,
  `AssumptionB2`, `AssumptionB3`, `compositeObj_ne_bot`, `compositeObj_eq_top_iff`,
  `compositeObj_ne_top_iff`, `compositeObj_eq_coe_add_of_ne_top`, `toReal_compositeObj_of_ne_top`,
  `compositeObj_ne_top_of_isMinOn`, `apply_ne_top_of_isMinOn_compositeObj`,
  `toReal_sub_toReal_compositeObj_nonneg_of_isMinOn`.
* Forward-Backward Euler scheme (`Algorithm.tex:64–68`, Eqs. (17)–(18)): `forwardMap`,
  `forwardStep`, `AssumptionA1.forwardStep_eq_pushforwardL2`, `AssumptionA1.coe_forwardStep`,
  `IsFBSequence`, `exists_isFBSequence_of_forall_jko_nonempty`, `AssumptionB2.exists_isFBSequence`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

namespace Papers.arxiv_2002_03035

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "P2[" d "]" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "meas[" d ", " μ "]" =>
  ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### Potential energy and composite objective on `P₂(ℝᵈ)` -/

/-- Potential energy functional `ℰ_F(μ) = ∫ F(x) dμ(x)` on the quadratic Wasserstein space
`P₂(ℝᵈ)`, taking values in `EReal`. -/
def potentialObj {d : ℕ} (F : E[d] → ℝ) (μ : P2[d]) : EReal :=
  TauCeti.potentialEnergy F meas[d, μ]

/-- Defining formula for `potentialObj` in terms of `TauCeti.potentialEnergy`. -/
theorem potentialObj_def {d : ℕ} (F : E[d] → ℝ) (μ : P2[d]) :
    potentialObj F μ = TauCeti.potentialEnergy F meas[d, μ] := by rfl

/-- When `F` is `μ`-integrable, `potentialObj F μ` equals the Bochner integral `∫ x, F x ∂μ`
coerced to `EReal`. -/
theorem potentialObj_eq_coe_integral_of_integrable {d : ℕ} {F : E[d] → ℝ} {μ : P2[d]}
    (hF : Integrable F meas[d, μ]) :
    potentialObj F μ = ((∫ x, F x ∂meas[d, μ] : ℝ) : EReal) :=
  TauCeti.potentialEnergy_of_integrable hF

/-- Composite objective functional `𝒢(μ) = ℰ_F(μ) + ℋ(μ)` on `P₂(ℝᵈ)`. -/
def compositeObj {d : ℕ} (F : E[d] → ℝ) (H : P2[d] → EReal) (μ : P2[d]) : EReal :=
  potentialObj F μ + H μ

/-- Defining decomposition `compositeObj F H μ = potentialObj F μ + H μ`. -/
theorem compositeObj_def {d : ℕ} (F : E[d] → ℝ) (H : P2[d] → EReal) (μ : P2[d]) :
    compositeObj F H μ = potentialObj F μ + H μ := by rfl

/-! ### Standing smoothness and strong-convexity assumptions on `F` -/

/-- Identification of `InnerProductSpace.toDual ℝ` with `innerSL ℝ` on `ℝᵈ`. -/
private theorem toDual_eq_innerSL {d : ℕ} (v : E[d]) :
    InnerProductSpace.toDual ℝ E[d] v = innerSL ℝ v := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Smoothness assumption on the potential `F : ℝᵈ → ℝ`: `0 ≤ L`, `F` is globally Fréchet
differentiable over `ℝ`, and its gradient `∇ F` is globally `L`-Lipschitz continuous. -/
def AssumptionA1 {d : ℕ} (L : ℝ) (F : E[d] → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ F ∧ ∀ x y : E[d], ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖

/-- Defining condition of `AssumptionA1`. -/
theorem assumptionA1_def {d : ℕ} (L : ℝ) (F : E[d] → ℝ) :
    AssumptionA1 L F ↔
      0 ≤ L ∧ Differentiable ℝ F ∧ ∀ x y : E[d], ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖ := by rfl

@[grind =]
theorem assumptionA1_iff {d : ℕ} {L : ℝ} {F : E[d] → ℝ} :
    AssumptionA1 L F ↔
      0 ≤ L ∧ Differentiable ℝ F ∧ ∀ x y : E[d], ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖ := by rfl

/-- Nonnegativity `0 ≤ L` of the smoothness constant under `AssumptionA1 L F`. -/
theorem AssumptionA1.nonneg {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F) : 0 ≤ L := h.1

/-- Global differentiability of `F` over `ℝ` under `AssumptionA1 L F`. -/
theorem AssumptionA1.differentiable {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F) :
    Differentiable ℝ F := h.2.1

/-- Global `L`-Lipschitz continuity of `∇ F` under `AssumptionA1 L F`. -/
theorem AssumptionA1.lipschitz_grad {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (x y : E[d]) : ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- Pointwise gradient derivative `HasGradientAt F (∇ F x) x` under `AssumptionA1 L F`. -/
theorem AssumptionA1.hasGradientAt {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (x : E[d]) : HasGradientAt F (∇ F x) x :=
  (h.differentiable x).hasGradientAt

/-- Pointwise Fréchet derivative `HasFDerivAt F (innerSL ℝ (∇ F x)) x` under `AssumptionA1 L F`. -/
theorem AssumptionA1.hasFDerivAt {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (x : E[d]) : HasFDerivAt F (innerSL ℝ (∇ F x)) x :=
  toDual_eq_innerSL (∇ F x) ▸ (h.hasGradientAt x).hasFDerivAt

/-- Bridge from `AssumptionA1 L F` to `TauCeti.HasLipschitzGrad L F (∇ F)`. -/
theorem AssumptionA1.hasLipschitzGrad {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F) :
    TauCeti.HasLipschitzGrad L F (∇ F) :=
  ⟨h.nonneg, h.hasFDerivAt, h.lipschitz_grad⟩

/-- Converse bridge: any `TauCeti.HasLipschitzGrad L F g` witness yields `AssumptionA1 L F`. -/
theorem assumptionA1_of_hasLipschitzGrad {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {g : E[d] → E[d]}
    (h : TauCeti.HasLipschitzGrad L F g) : AssumptionA1 L F := by
  have hgrad : ∀ x : E[d], HasGradientAt F (g x) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.2 (toDual_eq_innerSL (g x) ▸ h.hasFDerivAt x)
  have heq : ∇ F = g := funext fun x ↦ (hgrad x).gradient
  exact ⟨h.nonneg, fun x ↦ (hgrad x).differentiableAt, heq ▸ h.lipschitz⟩

/-- Quadratic smoothness upper bound `F y ≤ F x + ⟪∇ F x, y - x⟫ + (L / 2) ‖x - y‖²`. -/
theorem AssumptionA1.apply_le_add_inner_add {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (x y : E[d]) : F y ≤ F x + ⟪∇ F x, y - x⟫ + L / 2 * ‖x - y‖ ^ 2 := by
  rw [norm_sub_rev]
  exact h.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Quadratic smoothness upper bound written with `‖y - x‖²`. -/
theorem AssumptionA1.apply_le_add_inner_add' {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (x y : E[d]) : F y ≤ F x + ⟪∇ F x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  h.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Strict step-size equivalence `γ < 1 / L ↔ γ * L < 1` for `0 < L`. -/
theorem gamma_lt_one_div_iff_mul_lt_one {γ L : ℝ} (hL : 0 < L) : γ < 1 / L ↔ γ * L < 1 :=
  lt_div_iff₀ hL

/-- Non-strict step-size equivalence `γ ≤ 1 / L ↔ γ * L ≤ 1` for `0 < L`. -/
theorem gamma_le_one_div_iff_mul_le_one {γ L : ℝ} (hL : 0 < L) : γ ≤ 1 / L ↔ γ * L ≤ 1 :=
  le_div_iff₀ hL

/-- Linear growth bound `‖∇ F x‖ ≤ (‖∇ F 0‖ + L) * (1 + ‖x‖)` under `AssumptionA1 L F`. -/
theorem AssumptionA1.norm_gradient_le {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (x : E[d]) : ‖∇ F x‖ ≤ (‖∇ F 0‖ + L) * (1 + ‖x‖) := by
  have hlip : ‖∇ F x - ∇ F 0‖ ≤ L * ‖x‖ := by simpa only [sub_zero] using h.lipschitz_grad x 0
  have htri : ‖∇ F x‖ ≤ ‖∇ F 0‖ + ‖∇ F x - ∇ F 0‖ := norm_le_insert' (∇ F x) (∇ F 0)
  have hL : 0 ≤ L := h.nonneg
  nlinarith [norm_nonneg x, norm_nonneg (∇ F 0)]

/-- Global continuity of `F` under `AssumptionA1 L F`. -/
theorem AssumptionA1.continuous {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F) :
    Continuous F :=
  h.hasLipschitzGrad.continuous

/-- Global continuity of `∇ F` under `AssumptionA1 L F`. -/
theorem AssumptionA1.continuous_gradient {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F) :
    Continuous (∇ F) :=
  h.hasLipschitzGrad.continuous_grad

/-- Borel measurability of `∇ F` under `AssumptionA1 L F`. -/
theorem AssumptionA1.measurable_gradient {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F) :
    Measurable (∇ F) :=
  h.continuous_gradient.measurable

/-- Square-integrability `∇ F ∈ L²(μ)` for every `μ ∈ P₂(ℝᵈ)` under `AssumptionA1 L F`. -/
theorem AssumptionA1.memLp_gradient {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (μ : P2[d]) : MemLp (∇ F) 2 meas[d, μ] := by
  set C : ℝ := ‖∇ F 0‖ + L
  have hdom : MemLp (fun x : E[d] ↦ C + C * ‖x‖) 2 meas[d, μ] :=
    (memLp_const C).add (((memLp_id_wasserstein μ).norm).const_mul C)
  refine hdom.mono' h.measurable_gradient.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  linarith [h.norm_gradient_le x]

/-- Under `AssumptionA1 L F`, `F ∘ X` is `μ`-integrable for every `X ∈ L²(μ)`. -/
theorem AssumptionA1.integrable_comp_of_memLp {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (h : AssumptionA1 L F) {μ : P2[d]} {X : E[d] → E[d]} (hX : MemLp X 2 meas[d, μ]) :
    Integrable (fun x ↦ F (X x)) meas[d, μ] :=
  TauCeti.integrable_comp_of_norm_gradient_le h.differentiable h.norm_gradient_le hX

/-- Under `AssumptionA1 L F`, `F` is Bochner-integrable against every `μ ∈ P₂(ℝᵈ)`. -/
theorem AssumptionA1.integrable {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (μ : P2[d]) : Integrable F meas[d, μ] :=
  h.integrable_comp_of_memLp (memLp_id_wasserstein μ)

/-- Under `AssumptionA1 L F`, `potentialObj F μ` equals the coerced Bochner integral
`∫ x, F x ∂μ` for every `μ ∈ P₂(ℝᵈ)`. -/
theorem AssumptionA1.potentialObj_eq_coe_integral {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (h : AssumptionA1 L F) (μ : P2[d]) :
    potentialObj F μ = ((∫ x, F x ∂meas[d, μ] : ℝ) : EReal) :=
  potentialObj_eq_coe_integral_of_integrable (h.integrable μ)

/-- Under `AssumptionA1 L F`, `potentialObj F μ` never equals `⊥`. -/
theorem AssumptionA1.potentialObj_ne_bot {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (μ : P2[d]) : potentialObj F μ ≠ ⊥ := by
  rw [h.potentialObj_eq_coe_integral μ]
  exact EReal.coe_ne_bot _

/-- Under `AssumptionA1 L F`, `potentialObj F μ` never equals `⊤`. -/
theorem AssumptionA1.potentialObj_ne_top {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (μ : P2[d]) : potentialObj F μ ≠ ⊤ := by
  rw [h.potentialObj_eq_coe_integral μ]
  exact EReal.coe_ne_top _

/-- Under `AssumptionA1 L F`, `(potentialObj F μ).toReal` equals `∫ x, F x ∂μ`. -/
theorem AssumptionA1.toReal_potentialObj {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (μ : P2[d]) : (potentialObj F μ).toReal = ∫ x, F x ∂meas[d, μ] := by
  rw [h.potentialObj_eq_coe_integral μ, EReal.toReal_coe]

/-- Transfer formula for `(potentialObj F (pushforwardL2 μ T hT)).toReal` under `AssumptionA1`. -/
theorem AssumptionA1.toReal_potentialObj_pushforwardL2 {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (h : AssumptionA1 L F) (μ : P2[d]) {T : E[d] → E[d]} (hT : MemLp T 2 meas[d, μ]) :
    (potentialObj F (pushforwardL2 μ T hT)).toReal = ∫ x, F (T x) ∂meas[d, μ] := by
  rw [h.toReal_potentialObj, integral_pushforwardL2 μ hT h.continuous.aestronglyMeasurable]

/-- Strong convexity assumption on `F : ℝᵈ → ℝ` with parameter `lam ≥ 0` (allowing the plain
convex case `lam = 0`). -/
def AssumptionA2 {d : ℕ} (lam : ℝ) (F : E[d] → ℝ) : Prop :=
  0 ≤ lam ∧ StrongConvexOn univ lam F

/-- Defining condition of `AssumptionA2`. -/
theorem assumptionA2_def {d : ℕ} (lam : ℝ) (F : E[d] → ℝ) :
    AssumptionA2 lam F ↔ 0 ≤ lam ∧ StrongConvexOn univ lam F := by rfl

@[grind =]
theorem assumptionA2_iff {d : ℕ} {lam : ℝ} {F : E[d] → ℝ} :
    AssumptionA2 lam F ↔ 0 ≤ lam ∧ StrongConvexOn univ lam F := by rfl

/-- Nonnegativity `0 ≤ lam` of the strong-convexity modulus under `AssumptionA2 lam F`. -/
theorem AssumptionA2.nonneg {d : ℕ} {lam : ℝ} {F : E[d] → ℝ} (h : AssumptionA2 lam F) :
    0 ≤ lam := h.1

/-- Global `lam`-strong convexity of `F` on `ℝᵈ` under `AssumptionA2 lam F`. -/
theorem AssumptionA2.strongConvexOn {d : ℕ} {lam : ℝ} {F : E[d] → ℝ} (h : AssumptionA2 lam F) :
    StrongConvexOn univ lam F := h.2

/-- Global convexity `ConvexOn ℝ univ F` under `AssumptionA2 lam F`. -/
theorem AssumptionA2.convexOn {d : ℕ} {lam : ℝ} {F : E[d] → ℝ} (h : AssumptionA2 lam F) :
    ConvexOn ℝ univ F :=
  strongConvexOn_zero.1 (h.strongConvexOn.mono h.nonneg)

/-- First-order tangent-paraboloid lower bound
`F x + ⟪∇ F x, y - x⟫ + (lam / 2) ‖y - x‖² ≤ F y` for differentiable `F` satisfying
`AssumptionA2 lam F`. -/
theorem AssumptionA2.add_inner_add_le {d : ℕ} {lam : ℝ} {F : E[d] → ℝ}
    (hA2 : AssumptionA2 lam F) (hdiff : Differentiable ℝ F) (x y : E[d]) :
    F x + ⟪∇ F x, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2 ≤ F y := by
  have hdf : HasFDerivAt F (innerSL ℝ (∇ F x)) x :=
    toDual_eq_innerSL (∇ F x) ▸ (hdiff x).hasGradientAt.hasFDerivAt
  exact hA2.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt hdf y

/-- Rearranged first-order strong-convexity bound
`F x ≤ F y - ⟪∇ F x, y - x⟫ - (lam / 2) ‖x - y‖²` for differentiable `F` satisfying
`AssumptionA2 lam F`. -/
theorem AssumptionA2.apply_le_sub_inner_sub {d : ℕ} {lam : ℝ} {F : E[d] → ℝ}
    (hA2 : AssumptionA2 lam F) (hdiff : Differentiable ℝ F) (x y : E[d]) :
    F x ≤ F y - ⟪∇ F x, y - x⟫ - lam / 2 * ‖x - y‖ ^ 2 := by
  have hle := hA2.add_inner_add_le hdiff x y
  rw [norm_sub_rev] at hle
  linarith

/-- On a nontrivial Euclidean space `ℝᵈ`, the strong-convexity parameter `lam` does not exceed the
gradient Lipschitz constant `L`. -/
theorem AssumptionA2.le_of_assumptionA1 {d : ℕ} [Nontrivial E[d]] {lam L : ℝ} {F : E[d] → ℝ}
    (hA2 : AssumptionA2 lam F) (hA1 : AssumptionA1 L F) : lam ≤ L :=
  hA2.strongConvexOn.le_of_hasLipschitzGrad hA1.hasLipschitzGrad

/-! ### Standing assumptions on `ℋ` and composite objective properties -/

/-- Properness, lower semicontinuity, and regular-domain assumption `D(ℋ) ⊆ P₂ʳ(ℝᵈ)` on the
nonsmooth functional `ℋ : P₂(ℝᵈ) → (-∞, +∞]`. -/
def AssumptionB1 {d : ℕ} (H : P2[d] → EReal) : Prop :=
  TauCeti.IsProper H ∧ LowerSemicontinuous H ∧ effectiveDomain H ⊆ RegularWasserstein d

/-- Defining condition of `AssumptionB1`. -/
theorem assumptionB1_def {d : ℕ} (H : P2[d] → EReal) :
    AssumptionB1 H ↔
      TauCeti.IsProper H ∧ LowerSemicontinuous H ∧ effectiveDomain H ⊆ RegularWasserstein d := by
  rfl

@[grind =]
theorem assumptionB1_iff {d : ℕ} {H : P2[d] → EReal} :
    AssumptionB1 H ↔
      TauCeti.IsProper H ∧ LowerSemicontinuous H ∧ effectiveDomain H ⊆ RegularWasserstein d := by
  rfl

/-- Extract properness `TauCeti.IsProper H` from `AssumptionB1 H`. -/
theorem AssumptionB1.isProper {d : ℕ} {H : P2[d] → EReal} (h : AssumptionB1 H) :
    TauCeti.IsProper H := h.1

/-- Under `AssumptionB1 H`, `H μ` never takes the value `⊥`. -/
theorem AssumptionB1.ne_bot {d : ℕ} {H : P2[d] → EReal} (h : AssumptionB1 H) (μ : P2[d]) :
    H μ ≠ ⊥ := h.isProper.ne_bot μ

/-- Under `AssumptionB1 H`, there exists `μ₀ ∈ P₂(ℝᵈ)` with `H μ₀ ≠ ⊤`. -/
theorem AssumptionB1.exists_ne_top {d : ℕ} {H : P2[d] → EReal} (h : AssumptionB1 H) :
    ∃ μ₀ : P2[d], H μ₀ ≠ ⊤ := h.isProper.exists_ne_top

/-- Extract lower semicontinuity of `H` from `AssumptionB1 H`. -/
theorem AssumptionB1.lowerSemicontinuous {d : ℕ} {H : P2[d] → EReal} (h : AssumptionB1 H) :
    LowerSemicontinuous H := h.2.1

/-- Extract the domain inclusion `effectiveDomain H ⊆ RegularWasserstein d` from
`AssumptionB1 H`. -/
theorem AssumptionB1.effectiveDomain_subset {d : ℕ} {H : P2[d] → EReal} (h : AssumptionB1 H) :
    effectiveDomain H ⊆ RegularWasserstein d := h.2.2

/-- Every `μ ∈ effectiveDomain H` is regular (`μ ∈ P₂ʳ(ℝᵈ)`) under `AssumptionB1 H`. -/
theorem AssumptionB1.isRegularWasserstein_of_mem_effectiveDomain {d : ℕ} {H : P2[d] → EReal}
    (h : AssumptionB1 H) {μ : P2[d]} (hμ : μ ∈ effectiveDomain H) : IsRegularWasserstein μ :=
  mem_regularWasserstein_iff.1 (h.effectiveDomain_subset hμ)

/-- Every `μ ∈ P₂(ℝᵈ)` with `H μ ≠ ⊤` is regular (`μ ∈ P₂ʳ(ℝᵈ)`) under `AssumptionB1 H`. -/
theorem AssumptionB1.isRegularWasserstein_of_ne_top {d : ℕ} {H : P2[d] → EReal}
    (h : AssumptionB1 H) {μ : P2[d]} (hμ : H μ ≠ ⊤) : IsRegularWasserstein μ :=
  h.isRegularWasserstein_of_mem_effectiveDomain (mem_effectiveDomain_iff.2 hμ)

/-- JKO step nonemptiness assumption on `ℋ`: there exists a threshold `γ₀ > 0` such that
`JKO_{γ ℋ}(μ)` is nonempty for every step size `γ ∈ (0, γ₀)` and every `μ ∈ P₂(ℝᵈ)`. -/
def AssumptionB2 {d : ℕ} (H : P2[d] → EReal) : Prop :=
  ∃ γ₀ > 0, ∀ γ ∈ Ioo 0 γ₀, ∀ μ : P2[d], (jko γ H μ).Nonempty

/-- Defining condition of `AssumptionB2`. -/
theorem assumptionB2_def {d : ℕ} (H : P2[d] → EReal) :
    AssumptionB2 H ↔ ∃ γ₀ > 0, ∀ γ ∈ Ioo 0 γ₀, ∀ μ : P2[d], (jko γ H μ).Nonempty := by rfl

@[grind =]
theorem assumptionB2_iff {d : ℕ} {H : P2[d] → EReal} :
    AssumptionB2 H ↔ ∃ γ₀ > 0, ∀ γ ∈ Ioo 0 γ₀, ∀ μ : P2[d], (jko γ H μ).Nonempty := by rfl

/-- Generalized geodesic convexity assumption on `ℋ : P₂(ℝᵈ) → (-∞, +∞]`. -/
def AssumptionB3 {d : ℕ} (H : P2[d] → EReal) : Prop :=
  IsGenGeodesicallyConvex H

/-- Defining condition of `AssumptionB3`. -/
theorem assumptionB3_def {d : ℕ} (H : P2[d] → EReal) :
    AssumptionB3 H ↔ IsGenGeodesicallyConvex H := by rfl

@[grind =]
theorem assumptionB3_iff {d : ℕ} {H : P2[d] → EReal} :
    AssumptionB3 H ↔ IsGenGeodesicallyConvex H := by rfl

/-- Extract `IsGenGeodesicallyConvex H` from `AssumptionB3 H`. -/
theorem AssumptionB3.isGenGeodesicallyConvex {d : ℕ} {H : P2[d] → EReal} (h : AssumptionB3 H) :
    IsGenGeodesicallyConvex H := h

/-- Under `AssumptionA1 L F` and `AssumptionB1 H`, `compositeObj F H μ` never equals `⊥`. -/
theorem compositeObj_ne_bot {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) (μ : P2[d]) : compositeObj F H μ ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨hA1.potentialObj_ne_bot μ, hB1.ne_bot μ⟩

/-- Under `AssumptionA1 L F`, `compositeObj F H μ = ⊤` if and only if `H μ = ⊤`. -/
theorem compositeObj_eq_top_iff {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (hA1 : AssumptionA1 L F)
    {H : P2[d] → EReal} (μ : P2[d]) : compositeObj F H μ = ⊤ ↔ H μ = ⊤ := by
  rw [compositeObj_def, hA1.potentialObj_eq_coe_integral μ]
  cases H μ with
  | bot => simp
  | coe r => norm_cast; simp
  | top => simp

/-- Under `AssumptionA1 L F`, `compositeObj F H μ ≠ ⊤` if and only if `H μ ≠ ⊤`. -/
theorem compositeObj_ne_top_iff {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (hA1 : AssumptionA1 L F)
    {H : P2[d] → EReal} (μ : P2[d]) : compositeObj F H μ ≠ ⊤ ↔ H μ ≠ ⊤ :=
  (compositeObj_eq_top_iff hA1 μ).not

/-- Under `AssumptionA1 L F`, `AssumptionB1 H`, and `H μ ≠ ⊤`, `compositeObj F H μ` is the coerced
real sum `(potentialObj F μ).toReal + (H μ).toReal`. -/
theorem compositeObj_eq_coe_add_of_ne_top {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) {μ : P2[d]} (hμ : H μ ≠ ⊤) :
    compositeObj F H μ = (((potentialObj F μ).toReal + (H μ).toReal : ℝ) : EReal) := by
  rw [compositeObj_def, EReal.coe_add,
    EReal.coe_toReal (hA1.potentialObj_ne_top μ) (hA1.potentialObj_ne_bot μ),
    EReal.coe_toReal hμ (hB1.ne_bot μ)]

/-- Real-value decomposition
`(compositeObj F H μ).toReal = (potentialObj F μ).toReal + (H μ).toReal` when `H μ ≠ ⊤`. -/
theorem toReal_compositeObj_of_ne_top {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) {μ : P2[d]} (hμ : H μ ≠ ⊤) :
    (compositeObj F H μ).toReal = (potentialObj F μ).toReal + (H μ).toReal := by
  rw [compositeObj_eq_coe_add_of_ne_top hA1 hB1 hμ, EReal.toReal_coe]

/-- Any global minimizer `μ_star` of `compositeObj F H` on `P₂(ℝᵈ)` has finite composite value
`compositeObj F H μ_star ≠ ⊤` under `AssumptionA1 L F` and `AssumptionB1 H`. -/
theorem compositeObj_ne_top_of_isMinOn {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) {μ_star : P2[d]}
    (hstar : IsMinOn (compositeObj F H) univ μ_star) : compositeObj F H μ_star ≠ ⊤ := by
  obtain ⟨μ₀, hμ₀⟩ := hB1.exists_ne_top
  exact ne_top_of_le_ne_top ((compositeObj_ne_top_iff hA1 μ₀).2 hμ₀) (hstar (mem_univ μ₀))

/-- Any global minimizer `μ_star` of `compositeObj F H` lies in `effectiveDomain H` (`H μ_star ≠ ⊤`)
under `AssumptionA1 L F` and `AssumptionB1 H`. -/
theorem apply_ne_top_of_isMinOn_compositeObj {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) {μ_star : P2[d]}
    (hstar : IsMinOn (compositeObj F H) univ μ_star) : H μ_star ≠ ⊤ :=
  (compositeObj_ne_top_iff hA1 μ_star).1 (compositeObj_ne_top_of_isMinOn hA1 hB1 hstar)

/-- At a global minimizer `μ_star` of `compositeObj F H`, `(compositeObj F H μ_star).toReal` lies
below `(compositeObj F H μ).toReal` for every `μ` with `H μ ≠ ⊤`. -/
theorem toReal_compositeObj_le_of_isMinOn {d : ℕ} {L : ℝ} {F : E[d] → ℝ} {H : P2[d] → EReal}
    (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) {μ_star : P2[d]}
    (hstar : IsMinOn (compositeObj F H) univ μ_star) {μ : P2[d]} (hμ : H μ ≠ ⊤) :
    (compositeObj F H μ_star).toReal ≤ (compositeObj F H μ).toReal :=
  EReal.toReal_le_toReal (hstar (mem_univ μ)) (compositeObj_ne_bot hA1 hB1 μ_star)
    ((compositeObj_ne_top_iff hA1 μ).2 hμ)

/-- Nonnegativity of the real suboptimality gap
`0 ≤ (compositeObj F H μ).toReal - (compositeObj F H μ_star).toReal` whenever `H μ ≠ ⊤`. -/
theorem toReal_sub_toReal_compositeObj_nonneg_of_isMinOn {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    {H : P2[d] → EReal} (hA1 : AssumptionA1 L F) (hB1 : AssumptionB1 H) {μ_star : P2[d]}
    (hstar : IsMinOn (compositeObj F H) univ μ_star) {μ : P2[d]} (hμ : H μ ≠ ⊤) :
    0 ≤ (compositeObj F H μ).toReal - (compositeObj F H μ_star).toReal :=
  sub_nonneg.2 (toReal_compositeObj_le_of_isMinOn hA1 hB1 hstar hμ)

/-! ### Forward-Backward Euler splitting scheme on `P₂(ℝᵈ)` -/

/-- Euclidean forward-Euler gradient map `(I - γ ∇ F)(x) = x - γ • ∇ F x` with step size `γ`. -/
def forwardMap {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (x : E[d]) : E[d] :=
  x - γ • ∇ F x

/-- Defining lambda expression for `forwardMap`. -/
theorem forwardMap_def {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) :
    forwardMap F γ = fun x ↦ x - γ • ∇ F x := by rfl

@[simp, grind =]
theorem forwardMap_apply {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (x : E[d]) :
    forwardMap F γ x = x - γ • ∇ F x := by rfl

/-- Continuity of `forwardMap F γ` under `AssumptionA1 L F`. -/
theorem AssumptionA1.continuous_forwardMap {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (γ : ℝ) : Continuous (forwardMap F γ) := by
  rw [forwardMap_def]
  exact continuous_id'.sub (h.continuous_gradient.const_smul γ)

/-- Borel measurability of `forwardMap F γ` under `AssumptionA1 L F`. -/
theorem AssumptionA1.measurable_forwardMap {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (γ : ℝ) : Measurable (forwardMap F γ) :=
  (h.continuous_forwardMap γ).measurable

/-- Square-integrability `forwardMap F γ ∈ L²(μ)` for all `μ ∈ P₂(ℝᵈ)` under `AssumptionA1 L F`. -/
theorem AssumptionA1.memLp_forwardMap {d : ℕ} {L : ℝ} {F : E[d] → ℝ} (h : AssumptionA1 L F)
    (γ : ℝ) (μ : P2[d]) : MemLp (forwardMap F γ) 2 meas[d, μ] := by
  rw [forwardMap_def]
  exact (memLp_id_wasserstein μ).sub ((h.memLp_gradient μ).const_smul γ)

/-- Wasserstein forward-Euler pushforward step `(I - γ ∇ F)_# μ` on `P₂(ℝᵈ)`, returning `μ` when
`forwardMap F γ` is not square-integrable against `μ`. -/
def forwardStep {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (μ : P2[d]) : P2[d] := by
  classical
  exact if h : MemLp (forwardMap F γ) 2 meas[d, μ] then pushforwardL2 μ (forwardMap F γ) h else μ

/-- Defining conditional formula for `forwardStep`. -/
theorem forwardStep_def {d : ℕ} (F : E[d] → ℝ) (γ : ℝ) (μ : P2[d]) :
    forwardStep F γ μ =
      by classical exact
        if h : MemLp (forwardMap F γ) 2 meas[d, μ] then pushforwardL2 μ (forwardMap F γ) h
        else μ := by
  rfl

/-- Evaluation of `forwardStep F γ μ` as `pushforwardL2 μ (forwardMap F γ) h` whenever
`h : MemLp (forwardMap F γ) 2 μ`. -/
theorem forwardStep_of_memLp {d : ℕ} {F : E[d] → ℝ} {γ : ℝ} {μ : P2[d]}
    (h : MemLp (forwardMap F γ) 2 meas[d, μ]) :
    forwardStep F γ μ = pushforwardL2 μ (forwardMap F γ) h := by
  rw [forwardStep_def]
  split_ifs
  rfl

/-- Under `AssumptionA1 L F`, `forwardStep F γ μ` equals `pushforwardL2 μ (forwardMap F γ) _`. -/
theorem AssumptionA1.forwardStep_eq_pushforwardL2 {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) (γ : ℝ) (μ : P2[d]) :
    forwardStep F γ μ = pushforwardL2 μ (forwardMap F γ) (hA1.memLp_forwardMap γ μ) :=
  forwardStep_of_memLp (hA1.memLp_forwardMap γ μ)

/-- Under `AssumptionA1 L F`, the underlying Borel measure of `forwardStep F γ μ` is
`μ.map (forwardMap F γ)`. -/
theorem AssumptionA1.coe_forwardStep {d : ℕ} {L : ℝ} {F : E[d] → ℝ}
    (hA1 : AssumptionA1 L F) (γ : ℝ) (μ : P2[d]) :
    meas[d, forwardStep F γ μ] = meas[d, μ].map (forwardMap F γ) := by
  rw [hA1.forwardStep_eq_pushforwardL2 γ μ, coe_pushforwardL2]

/-- Trajectory predicate for the Wasserstein Forward-Backward Euler scheme with step size `γ`:
for all `n ≥ 0`, `ν_{n+1} = (I - γ ∇ F)_# μ_n` and `μ_{n+1} ∈ JKO_{γ ℋ}(ν_{n+1})`. -/
def IsFBSequence {d : ℕ} (F : E[d] → ℝ) (H : P2[d] → EReal) (γ : ℝ)
    (μ ν : ℕ → P2[d]) : Prop :=
  ∀ n : ℕ, ν (n + 1) = forwardStep F γ (μ n) ∧ μ (n + 1) ∈ jko γ H (ν (n + 1))

/-- Defining condition of `IsFBSequence`. -/
theorem isFBSequence_def {d : ℕ} (F : E[d] → ℝ) (H : P2[d] → EReal) (γ : ℝ)
    (μ ν : ℕ → P2[d]) :
    IsFBSequence F H γ μ ν ↔
      ∀ n : ℕ, ν (n + 1) = forwardStep F γ (μ n) ∧ μ (n + 1) ∈ jko γ H (ν (n + 1)) := by rfl

@[grind =]
theorem isFBSequence_iff {d : ℕ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} :
    IsFBSequence F H γ μ ν ↔
      ∀ n : ℕ, ν (n + 1) = forwardStep F γ (μ n) ∧ μ (n + 1) ∈ jko γ H (ν (n + 1)) := by rfl

/-- Forward-Euler step equation `ν (n + 1) = forwardStep F γ (μ n)` along an FB sequence. -/
theorem IsFBSequence.nu_succ {d : ℕ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (h : IsFBSequence F H γ μ ν) (n : ℕ) :
    ν (n + 1) = forwardStep F γ (μ n) := (h n).1

/-- Backward-Euler JKO inclusion `μ (n + 1) ∈ jko γ H (ν (n + 1))` along an FB sequence. -/
theorem IsFBSequence.mu_succ {d : ℕ} {F : E[d] → ℝ} {H : P2[d] → EReal} {γ : ℝ}
    {μ ν : ℕ → P2[d]} (h : IsFBSequence F H γ μ ν) (n : ℕ) :
    μ (n + 1) ∈ jko γ H (ν (n + 1)) := (h n).2

/-- Recursive construction of a Forward-Backward Euler trajectory `(μ, ν)` starting from any
initial law `μ₀ ∈ P₂(ℝᵈ)` whenever `jko γ H ρ` is nonempty for all `ρ ∈ P₂(ℝᵈ)`. -/
theorem exists_isFBSequence_of_forall_jko_nonempty {d : ℕ} (F : E[d] → ℝ) {H : P2[d] → EReal}
    {γ : ℝ} (hne : ∀ ρ : P2[d], (jko γ H ρ).Nonempty) (μ₀ : P2[d]) :
    ∃ μ ν : ℕ → P2[d], μ 0 = μ₀ ∧ IsFBSequence F H γ μ ν := by
  let μ : ℕ → P2[d] := Nat.rec μ₀ fun _ ρ ↦ (hne (forwardStep F γ ρ)).some
  let ν : ℕ → P2[d] := Nat.rec μ₀ fun n _ ↦ forwardStep F γ (μ n)
  exact ⟨μ, ν, rfl, fun n ↦ ⟨rfl, (hne (forwardStep F γ (μ n))).some_mem⟩⟩

/-- Under `AssumptionB2 H`, there exists `γ₀ > 0` such that for every step size `γ ∈ (0, γ₀)` and
every initial distribution `μ₀ ∈ P₂(ℝᵈ)`, a Forward-Backward Euler trajectory starting at `μ₀`
exists. -/
theorem AssumptionB2.exists_isFBSequence {d : ℕ} {H : P2[d] → EReal} (hB2 : AssumptionB2 H)
    (F : E[d] → ℝ) :
    ∃ γ₀ > 0, ∀ γ ∈ Ioo 0 γ₀, ∀ μ₀ : P2[d],
      ∃ μ ν : ℕ → P2[d], μ 0 = μ₀ ∧ IsFBSequence F H γ μ ν := by
  obtain ⟨γ₀, hγ₀, hjko⟩ := hB2
  exact ⟨γ₀, hγ₀, fun γ hγ μ₀ ↦ exists_isFBSequence_of_forall_jko_nonempty F (hjko γ hγ) μ₀⟩

end Papers.arxiv_2002_03035
