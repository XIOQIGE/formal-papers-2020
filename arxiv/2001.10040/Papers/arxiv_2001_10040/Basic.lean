module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto,
   "Quantitative results on a Halpern-type proximal point algorithm", arXiv:2001.10040 (v4),
   https://arxiv.org/abs/2001.10040, DOI: https://doi.org/10.1007/s10589-021-00263-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.Metastability
public import PaperLib.Optimization.MonotoneOperator.Yosida

import PaperLib.Optimization.MonotoneOperator.JointResolvent
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Foundations, Quantitative Bounds, and Approximants for the Halpern Proximal Point Algorithm

Formalization of Sections 1 and 2 of Lauren\c{t}iu Leu\c{s}tean and Pedro Pinto, *Quantitative
results on a Halpern-type proximal point algorithm* (`arXiv:2001.10040v4`), together with strong
convergence of the Browder approximate fixed-point sequence $(z_n)$ in real Hilbert spaces:

- **Quantitative rate predicates**: quasi-rates of convergence (`IsQuasiRateOfConvergence`) and
  rates of convergence of infinite products $\prod_{j=0}^n (1 - a_j) \to 0$ (`IsRateOfProdZero`).
- **Halpern-type proximal point algorithm (`hppaSeq`)** and qualitative convergence conditions
  `(C0)`–`(C6)` (`CondC0`–`CondC6`).
- **Hilbert-space resolvent and iterate estimates**: the resolvent identity (`resolvent_id`),
  upper bounds on `‖x_n - p‖` (`norm_hppaSeq_succ_sub_le`, `norm_hppaSeq_sub_le`,
  `norm_hppaSeq_sub_le_of_sum_err_le`, `norm_hppaSeq_sub_le_of_err_div_le`), the Browder
  contraction `browderMap`, fixed-point approximants `browderApproxH` and `zSeq`, boundedness and
  step-comparison estimates (`norm_zSeq_sub_le`, `norm_zSeq_sub_anchor_le`,
  `norm_resolvent_zSeq_sub_anchor_le`, `norm_hppaSeq_succ_sub_zSeq_le`,
  `norm_zSeq_sub_zSeq_succ_le`).
- **Metastability and strong convergence of $(z_n)$**: monotonicity and quadratic descent of the
  Browder potential (`norm_browderApproxH_sub_anchor_le_and_sq_sub`), explicit metastability rates
  `omegaD` and `omegaTilde` (`isRateOfMetastability_zSeq_antitone`,
  `isRateOfMetastability_zSeq_quasiRate`), and strong convergence to
  `Metric.nearestPointProj (MonotoneOperator.zeroSet A) u` (`tendsto_zSeq_nearestPointProj`).

## Main declarations

- `IsQuasiRateOfConvergence`, `IsRateOfProdZero`
- `hppaSeq`, `CondC0`, `CondC1`, `CondC2`, `CondC3`, `CondC4`, `CondC5`, `CondC6`
- `resolvent_id`, `norm_hppaSeq_succ_sub_le`, `norm_hppaSeq_sub_le`,
  `norm_hppaSeq_sub_le_of_sum_err_le`, `norm_hppaSeq_sub_le_of_err_div_le`
- `browderMap`, `contractingWith_browderMap`, `browderApproxH`, `zSeq`
- `norm_zSeq_sub_le`, `norm_zSeq_sub_anchor_le`, `norm_resolvent_zSeq_sub_anchor_le`,
  `norm_hppaSeq_succ_sub_zSeq_le`, `norm_zSeq_sub_zSeq_succ_le`
- `norm_browderApproxH_sub_anchor_le_and_sq_sub`, `omegaD`, `omegaTilde`,
  `isRateOfMetastability_zSeq_antitone`, `isRateOfMetastability_zSeq_quasiRate`,
  `tendsto_zSeq_nearestPointProj`

## Source correspondence

- `main.tex` (`arXiv:2001.10040v4`):
  - Section 1 (Eq. (3)): `IsQuasiRateOfConvergence`, `IsRateOfProdZero`, `hppaSeq`,
    `CondC0`–`CondC6`.
  - Section 2:
    - Eq. (4): `resolvent_id`.
    - Lemma 2.1 (Eqs. (5)–(6)): `norm_hppaSeq_succ_sub_le`, `norm_hppaSeq_sub_le`.
    - Lemma 2.2: `norm_hppaSeq_sub_le_of_sum_err_le`, `norm_hppaSeq_sub_le_of_err_div_le`.
    - Eq. (7): `browderMap`, `contractingWith_browderMap`, `browderApproxH`, `zSeq`.
    - Lemma 2.3 (Eqs. (8)–(10)): `norm_zSeq_sub_le`, `norm_zSeq_sub_anchor_le`,
      `norm_resolvent_zSeq_sub_anchor_le`.
    - Lemma 2.4 (Eqs. (11)–(12)): `norm_hppaSeq_succ_sub_zSeq_le`,
      `norm_zSeq_sub_zSeq_succ_le`.
    - Proposition 2.5 (Eqs. (13)–(14)): `norm_browderApproxH_sub_anchor_le_and_sq_sub`,
      `omegaD`, `omegaTilde`, `isRateOfMetastability_zSeq_antitone`,
      `isRateOfMetastability_zSeq_quasiRate`, plus `tendsto_zSeq_nearestPointProj`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2001_10040

/-! ### Quantitative Rate Definitions -/

section QuantitativeRates

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $\gamma : \mathbb{N} \times \mathbb{N}^{\mathbb{N}} \to \mathbb{N}$ is a
*quasi-rate of convergence* of $(a_n)_{n \in \mathbb{N}}$ to $l$ if for all $k \in \mathbb{N}$ and
$g : \mathbb{N} \to \mathbb{N}$, $d(a_n, l) \le (k + 1)^{-1}$ for every
$n \in [\gamma(k, g), \gamma(k, g) + g(\gamma(k, g))]$. -/
def IsQuasiRateOfConvergence (a : ℕ → X) (l : X) (γ : ℕ → (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (k : ℕ) (g : ℕ → ℕ), ∀ n ∈ Set.Icc (γ k g) (γ k g + g (γ k g)),
    dist (a n) l ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality for `IsQuasiRateOfConvergence`. -/
theorem isQuasiRateOfConvergence_def (a : ℕ → X) (l : X) (γ : ℕ → (ℕ → ℕ) → ℕ) :
    IsQuasiRateOfConvergence a l γ =
      (∀ (k : ℕ) (g : ℕ → ℕ), ∀ n ∈ Set.Icc (γ k g) (γ k g + g (γ k g)),
        dist (a n) l ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `IsQuasiRateOfConvergence`. -/
@[simp, grind =]
theorem isQuasiRateOfConvergence_iff {a : ℕ → X} {l : X} {γ : ℕ → (ℕ → ℕ) → ℕ} :
    IsQuasiRateOfConvergence a l γ ↔
      ∀ (k : ℕ) (g : ℕ → ℕ), ∀ n ∈ Set.Icc (γ k g) (γ k g + g (γ k g)),
        dist (a n) l ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Any rate of convergence $\gamma : \mathbb{N} \to \mathbb{N}$ induces the constant-in-$g$
quasi-rate of convergence $(k, g) \mapsto \gamma(k)$. -/
theorem IsRateOfConvergence.isQuasiRateOfConvergence {a : ℕ → X} {l : X} {γ : ℕ → ℕ}
    (hγ : IsRateOfConvergence a l γ) :
    IsQuasiRateOfConvergence a l (fun k _ ↦ γ k) :=
  fun k _ _ hn ↦ hγ k _ hn.1

/-- A mapping $\theta : \mathbb{N} \to \mathbb{N}$ is a *rate of convergence to $0$ of the product*
$\prod_{j=0}^\infty (1 - a_j)$ if $\theta$ is a rate of convergence of
$P_n = \prod_{j=0}^n (1 - a_j)$ to $0$. -/
def IsRateOfProdZero (a : ℕ → ℝ) (θ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ ∏ j ∈ Finset.range (n + 1), (1 - a j)) 0 θ

/-- Definitional equality for `IsRateOfProdZero`. -/
theorem isRateOfProdZero_def (a : ℕ → ℝ) (θ : ℕ → ℕ) :
    IsRateOfProdZero a θ =
      IsRateOfConvergence (fun n ↦ ∏ j ∈ Finset.range (n + 1), (1 - a j)) 0 θ :=
  rfl

/-- Pointwise characterization of `IsRateOfProdZero`. -/
@[simp, grind =]
theorem isRateOfProdZero_iff {a : ℕ → ℝ} {θ : ℕ → ℕ} :
    IsRateOfProdZero a θ ↔
      ∀ k n : ℕ, θ k ≤ n →
        |∏ j ∈ Finset.range (n + 1), (1 - a j)| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfProdZero, isRateOfConvergence_iff, Real.dist_eq, sub_zero]

/-- If $\theta$ is a rate of convergence to $0$ for $\prod_{j=0}^n (1 - a_j)$ and $\theta(k) \le n$,
then $\left|\prod_{j=0}^n (1 - a_j)\right| \le (k + 1)^{-1}$. -/
theorem IsRateOfProdZero.prod_le {a : ℕ → ℝ} {θ : ℕ → ℕ} (hθ : IsRateOfProdZero a θ)
    {k n : ℕ} (hn : θ k ≤ n) :
    |∏ j ∈ Finset.range (n + 1), (1 - a j)| ≤ 1 / ((k : ℝ) + 1) :=
  isRateOfProdZero_iff.mp hθ k n hn

/-- Nonnegative product bound: if $\theta$ is a rate of convergence to $0$ for
$\prod_{j=0}^n (1 - a_j)$ and $a_j \le 1$ for all $j$, then for $\theta(k) \le n$,
$\prod_{j=0}^n (1 - a_j) \le (k + 1)^{-1}$. -/
theorem IsRateOfProdZero.prod_le_of_le_one {a : ℕ → ℝ} {θ : ℕ → ℕ} (hθ : IsRateOfProdZero a θ)
    (ha : ∀ j, a j ≤ 1) {k n : ℕ} (hn : θ k ≤ n) :
    ∏ j ∈ Finset.range (n + 1), (1 - a j) ≤ 1 / ((k : ℝ) + 1) := by
  rw [← abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (ha j))]
  exact hθ.prod_le hn

end QuantitativeRates

/-! ### HPPA Sequence and Qualitative Conditions (C0)–(C6) -/

section HPPADef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The Halpern-type proximal point algorithm sequence generated from anchor $u$, initial point
$x_0$, scalar schedules $\alpha, \beta$, and error sequence $e$:
$x_0$ at $0$ and $x_{n+1} = \alpha_n u + (1 - \alpha_n) J_{\beta_n A}(x_n) + e_n$. -/
noncomputable def hppaSeq (A : H → Set H) (u x₀ : H) (α β : ℕ → ℝ) (e : ℕ → H) : ℕ → H
  | 0 => x₀
  | n + 1 =>
    α n • u + (1 - α n) • MonotoneOperator.resolvent A (β n) (hppaSeq A u x₀ α β e n) + e n

/-- Stepwise definitional equation for `hppaSeq`. -/
theorem hppaSeq_def (A : H → Set H) (u x₀ : H) (α β : ℕ → ℝ) (e : ℕ → H) :
    ∀ n : ℕ,
      hppaSeq A u x₀ α β e n =
        match n with
        | 0 => x₀
        | m + 1 =>
          α m • u +
            (1 - α m) • MonotoneOperator.resolvent A (β m) (hppaSeq A u x₀ α β e m) + e m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial term of `hppaSeq` at index `0`. -/
@[simp, grind =]
theorem hppaSeq_zero (A : H → Set H) (u x₀ : H) (α β : ℕ → ℝ) (e : ℕ → H) :
    hppaSeq A u x₀ α β e 0 = x₀ :=
  rfl

/-- Recursive step of `hppaSeq` at index `n + 1`. -/
@[simp, grind =]
theorem hppaSeq_succ (A : H → Set H) (u x₀ : H) (α β : ℕ → ℝ) (e : ℕ → H) (n : ℕ) :
    hppaSeq A u x₀ α β e (n + 1) =
      α n • u + (1 - α n) • MonotoneOperator.resolvent A (β n) (hppaSeq A u x₀ α β e n) + e n :=
  rfl

end HPPADef

section QualitativeConditions

/-- Qualitative condition `(C0)`: $\lim_{n \to \infty} \alpha_n = 0$. -/
def CondC0 (α : ℕ → ℝ) : Prop :=
  Tendsto α atTop (𝓝 0)

/-- Definitional equality for `CondC0`. -/
theorem condC0_def (α : ℕ → ℝ) : CondC0 α = Tendsto α atTop (𝓝 0) :=
  rfl

/-- Characterization of `CondC0`. -/
@[simp, grind =]
theorem condC0_iff {α : ℕ → ℝ} : CondC0 α ↔ Tendsto α atTop (𝓝 0) :=
  Iff.rfl

/-- Qualitative condition `(C1)`: $\sum_{n=0}^\infty \alpha_n = \infty$. -/
def CondC1 (α : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ ∑ i ∈ Finset.range n, α i) atTop atTop

/-- Definitional equality for `CondC1`. -/
theorem condC1_def (α : ℕ → ℝ) :
    CondC1 α = Tendsto (fun n ↦ ∑ i ∈ Finset.range n, α i) atTop atTop :=
  rfl

/-- Characterization of `CondC1`. -/
@[simp, grind =]
theorem condC1_iff {α : ℕ → ℝ} :
    CondC1 α ↔ Tendsto (fun n ↦ ∑ i ∈ Finset.range n, α i) atTop atTop :=
  Iff.rfl

/-- Qualitative condition `(C2)`: $\prod_{n=0}^\infty (1 - \alpha_n) = 0$. -/
def CondC2 (α : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ ∏ j ∈ Finset.range (n + 1), (1 - α j)) atTop (𝓝 0)

/-- Definitional equality for `CondC2`. -/
theorem condC2_def (α : ℕ → ℝ) :
    CondC2 α = Tendsto (fun n ↦ ∏ j ∈ Finset.range (n + 1), (1 - α j)) atTop (𝓝 0) :=
  rfl

/-- Characterization of `CondC2`. -/
@[simp, grind =]
theorem condC2_iff {α : ℕ → ℝ} :
    CondC2 α ↔ Tendsto (fun n ↦ ∏ j ∈ Finset.range (n + 1), (1 - α j)) atTop (𝓝 0) :=
  Iff.rfl

/-- Qualitative condition `(C3)`: $\lim_{n \to \infty} |\alpha_{n+1} - \alpha_n| / \alpha_n^2 = 0$.
-/
def CondC3 (α : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ |α (n + 1) - α n| / (α n) ^ 2) atTop (𝓝 0)

/-- Definitional equality for `CondC3`. -/
theorem condC3_def (α : ℕ → ℝ) :
    CondC3 α = Tendsto (fun n ↦ |α (n + 1) - α n| / (α n) ^ 2) atTop (𝓝 0) :=
  rfl

/-- Characterization of `CondC3`. -/
@[simp, grind =]
theorem condC3_iff {α : ℕ → ℝ} :
    CondC3 α ↔ Tendsto (fun n ↦ |α (n + 1) - α n| / (α n) ^ 2) atTop (𝓝 0) :=
  Iff.rfl

/-- Qualitative condition `(C4)`: $\lim_{n \to \infty} \beta_n = \beta_0 > 0$. -/
def CondC4 (β : ℕ → ℝ) (β₀ : ℝ) : Prop :=
  0 < β₀ ∧ Tendsto β atTop (𝓝 β₀)

/-- Definitional equality for `CondC4`. -/
theorem condC4_def (β : ℕ → ℝ) (β₀ : ℝ) :
    CondC4 β β₀ = (0 < β₀ ∧ Tendsto β atTop (𝓝 β₀)) :=
  rfl

/-- Characterization of `CondC4`. -/
@[simp, grind =]
theorem condC4_iff {β : ℕ → ℝ} {β₀ : ℝ} :
    CondC4 β β₀ ↔ 0 < β₀ ∧ Tendsto β atTop (𝓝 β₀) :=
  Iff.rfl

/-- Qualitative condition `(C5)`: $\sum_{n=0}^\infty \|e_n\| < \infty$. -/
def CondC5 {H : Type*} [Norm H] (e : ℕ → H) : Prop :=
  Summable (fun n ↦ ‖e n‖)

/-- Definitional equality for `CondC5`. -/
theorem condC5_def {H : Type*} [Norm H] (e : ℕ → H) :
    CondC5 e = Summable (fun n ↦ ‖e n‖) :=
  rfl

/-- Characterization of `CondC5`. -/
@[simp, grind =]
theorem condC5_iff {H : Type*} [Norm H] {e : ℕ → H} :
    CondC5 e ↔ Summable (fun n ↦ ‖e n‖) :=
  Iff.rfl

/-- Qualitative condition `(C6)`: $\lim_{n \to \infty} \|e_n\| / \alpha_n = 0$. -/
def CondC6 {H : Type*} [Norm H] (e : ℕ → H) (α : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ ‖e n‖ / α n) atTop (𝓝 0)

/-- Definitional equality for `CondC6`. -/
theorem condC6_def {H : Type*} [Norm H] (e : ℕ → H) (α : ℕ → ℝ) :
    CondC6 e α = Tendsto (fun n ↦ ‖e n‖ / α n) atTop (𝓝 0) :=
  rfl

/-- Characterization of `CondC6`. -/
@[simp, grind =]
theorem condC6_iff {H : Type*} [Norm H] {e : ℕ → H} {α : ℕ → ℝ} :
    CondC6 e α ↔ Tendsto (fun n ↦ ‖e n‖ / α n) atTop (𝓝 0) :=
  Iff.rfl

end QualitativeConditions

/-! ### Resolvent Identity and Upper Bounds on HPPA Iterates -/

section HilbertBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_add_sq_le_norm_sq_add_two_inner (x y : H) :
    ‖x + y‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * ⟪x, x + y⟫_ℝ := by
  have h := norm_sub_sq_real (x + y) x
  have hcomm : ⟪x + y, x⟫_ℝ = ⟪x, x + y⟫_ℝ := real_inner_comm _ _
  rw [add_sub_cancel_left, hcomm] at h
  linarith [sq_nonneg ‖x‖]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma norm_le_of_sq_le_sq {u v : H} (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

/-- The resolvent identity for a maximally monotone operator $A$ on a real Hilbert space: for any
$\beta, \gamma > 0$ and $x \in H$,
$J_{\beta A}(x) = J_{\gamma A}\bigl(\frac{\gamma}{\beta} x + (1 - \frac{\gamma}{\beta})
J_{\beta A}(x)\bigr)$. -/
theorem resolvent_id {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (x : H) :
    MonotoneOperator.resolvent A β x =
      MonotoneOperator.resolvent A γ
        ((γ / β) • x + (1 - γ / β) • MonotoneOperator.resolvent A β x) := by
  rw [hA.eq_resolvent_iff_mem hγ]
  have hsub : γ⁻¹ • (((γ / β) • x + (1 - γ / β) • MonotoneOperator.resolvent A β x) -
      MonotoneOperator.resolvent A β x) = β⁻¹ • (x - MonotoneOperator.resolvent A β x) := by
    have hdiff : ((γ / β) • x + (1 - γ / β) • MonotoneOperator.resolvent A β x) -
        MonotoneOperator.resolvent A β x = (γ / β) • (x - MonotoneOperator.resolvent A β x) := by
      module
    have hscal : γ⁻¹ * (γ / β) = β⁻¹ := by field_simp
    rw [hdiff, smul_smul, hscal]
  rw [hsub]
  exact hA.sub_resolvent_mem hβ x

/-- One-step distance recurrence for `hppaSeq` relative to any zero $p \in \mathrm{zer}(A)$. -/
theorem norm_hppaSeq_succ_sub_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u x₀ : H) {α β : ℕ → ℝ} (e : ℕ → H) {p : H} (hp : p ∈ MonotoneOperator.zeroSet A)
    {n : ℕ} (hα : α n ∈ Set.Icc 0 1) (hβ : 0 < β n) :
    ‖hppaSeq A u x₀ α β e (n + 1) - p‖ ≤
      α n * ‖u - p‖ + (1 - α n) * ‖hppaSeq A u x₀ α β e n - p‖ + ‖e n‖ := by
  set x := hppaSeq A u x₀ α β e n
  set j := MonotoneOperator.resolvent A (β n) x
  have hp_fix : MonotoneOperator.resolvent A (β n) p = p :=
    (hA.isFixedPt_resolvent_iff hβ).mpr hp
  have hj_le : ‖j - p‖ ≤ ‖x - p‖ := by
    have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul x p
    simpa [j, hp_fix, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  have hdecomp : hppaSeq A u x₀ α β e (n + 1) - p =
      (α n • (u - p) + (1 - α n) • (j - p)) + e n := by
    rw [hppaSeq_succ]
    module
  calc ‖hppaSeq A u x₀ α β e (n + 1) - p‖
      ≤ ‖α n • (u - p) + (1 - α n) • (j - p)‖ + ‖e n‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (‖α n • (u - p)‖ + ‖(1 - α n) • (j - p)‖) + ‖e n‖ := by
          gcongr; exact norm_add_le _ _
    _ = α n * ‖u - p‖ + (1 - α n) * ‖j - p‖ + ‖e n‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.1,
            Real.norm_of_nonneg (sub_nonneg.mpr hα.2)]
    _ ≤ α n * ‖u - p‖ + (1 - α n) * ‖x - p‖ + ‖e n‖ := by
          gcongr
          exact sub_nonneg.mpr hα.2

/-- General norm upper bound on `‖hppaSeq A u x₀ α β e n - p‖` in terms of
`max ‖u - p‖ ‖x₀ - p‖` and the cumulative error norms $\sum_{i=0}^{n-1} \|e_i\|$. -/
theorem norm_hppaSeq_sub_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u x₀ : H) {α β : ℕ → ℝ} (e : ℕ → H) {p : H} (hp : p ∈ MonotoneOperator.zeroSet A)
    (hα : ∀ i, α i ∈ Set.Icc 0 1) (hβ : ∀ i, 0 < β i) (n : ℕ) :
    ‖hppaSeq A u x₀ α β e n - p‖ ≤
      max ‖u - p‖ ‖x₀ - p‖ + ∑ i ∈ Finset.range n, ‖e i‖ := by
  induction n with
  | zero =>
    simp only [hppaSeq_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    exact le_max_right _ _
  | succ n ih =>
    have hstep := norm_hppaSeq_succ_sub_le hA u x₀ e hp (hα n) (hβ n)
    have hα0 : 0 ≤ α n := (hα n).1
    have h1α0 : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2
    have h1α1 : 1 - α n ≤ 1 := sub_le_self _ hα0
    set M : ℝ := max ‖u - p‖ ‖x₀ - p‖
    have hu_le : ‖u - p‖ ≤ M := le_max_left _ _
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, ‖e i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hmul_sum : (1 - α n) * ∑ i ∈ Finset.range n, ‖e i‖ ≤ ∑ i ∈ Finset.range n, ‖e i‖ :=
      mul_le_of_le_one_left hsum_nn h1α1
    calc ‖hppaSeq A u x₀ α β e (n + 1) - p‖
        ≤ α n * ‖u - p‖ + (1 - α n) * ‖hppaSeq A u x₀ α β e n - p‖ + ‖e n‖ := hstep
      _ ≤ α n * M + (1 - α n) * (M + ∑ i ∈ Finset.range n, ‖e i‖) + ‖e n‖ := by
          gcongr
      _ = M + (1 - α n) * ∑ i ∈ Finset.range n, ‖e i‖ + ‖e n‖ := by ring
      _ ≤ M + ∑ i ∈ Finset.range n, ‖e i‖ + ‖e n‖ := by linarith
      _ = M + ∑ i ∈ Finset.range (n + 1), ‖e i‖ := by rw [Finset.sum_range_succ]; ring

/-- Quantitative boundedness of `hppaSeq` when partial error sums $\sum_{i=0}^m \|e_i\|$ are
uniformly bounded by `D : ℕ`. -/
theorem norm_hppaSeq_sub_le_of_sum_err_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H} {p : H}
    (hp : p ∈ MonotoneOperator.zeroSet A) (hα : ∀ i, α i ∈ Set.Icc 0 1) (hβ : ∀ i, 0 < β i)
    {D : ℕ} (he : ∀ m, ∑ i ∈ Finset.range (m + 1), ‖e i‖ ≤ (D : ℝ)) (n : ℕ) :
    ‖hppaSeq A u x₀ α β e n - p‖ ≤ max ‖u - p‖ ‖x₀ - p‖ + (D : ℝ) := by
  refine (norm_hppaSeq_sub_le hA u x₀ e hp hα hβ n).trans ?_
  gcongr
  cases n with
  | zero => simp
  | succ m => exact he m

/-- Quantitative boundedness of `hppaSeq` when scaled error norms $\|e_m\| / \alpha_m$ are
uniformly bounded by `D : ℕ`. -/
theorem norm_hppaSeq_sub_le_of_err_div_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H} {p : H}
    (hp : p ∈ MonotoneOperator.zeroSet A) (hα : ∀ m, α m ∈ Set.Ioc 0 1) (hβ : ∀ m, 0 < β m)
    {D : ℕ} (he : ∀ m, ‖e m‖ / α m ≤ (D : ℝ)) (n : ℕ) :
    ‖hppaSeq A u x₀ α β e n - p‖ ≤ max (2 * (‖u - p‖ + (D : ℝ))) ‖x₀ - p‖ := by
  set D₂ : ℝ := max (2 * (‖u - p‖ + (D : ℝ))) ‖x₀ - p‖
  have hD₂_nn : 0 ≤ D₂ := (norm_nonneg _).trans (le_max_right _ _)
  induction n with
  | zero =>
    rw [hppaSeq_zero]
    exact le_max_right _ _
  | succ n ih =>
    have hα_pos : 0 < α n := (hα n).1
    have hα_le : α n ≤ 1 := (hα n).2
    have h1α_nn : 0 ≤ 1 - α n := sub_nonneg.mpr hα_le
    set x := hppaSeq A u x₀ α β e n
    set x₁ := hppaSeq A u x₀ α β e (n + 1)
    set j := MonotoneOperator.resolvent A (β n) x
    have hp_fix : MonotoneOperator.resolvent A (β n) p = p :=
      (hA.isFixedPt_resolvent_iff (hβ n)).mpr hp
    have hj_le : ‖j - p‖ ≤ ‖x - p‖ := by
      have hlip := (hA.lipschitzWith_one_resolvent (hβ n)).dist_le_mul x p
      simpa [j, hp_fix, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
    set X : H := α n • (u - p + (α n)⁻¹ • e n)
    set Y : H := (1 - α n) • (j - p)
    have hsplit : x₁ - p = X + Y := by
      change α n • u + (1 - α n) • j + e n - p =
        α n • (u - p + (α n)⁻¹ • e n) + (1 - α n) • (j - p)
      rw [smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      module
    have hsq : ‖x₁ - p‖ ^ 2 ≤ ‖Y‖ ^ 2 + 2 * ⟪X, x₁ - p⟫_ℝ := by
      rw [hsplit]
      exact norm_add_sq_le_norm_sq_add_two_inner X Y
    have hY_sq : ‖Y‖ ^ 2 ≤ (1 - α n) ^ 2 * D₂ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg h1α_nn, mul_pow]
      have hjp : ‖j - p‖ ^ 2 ≤ D₂ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hj_le.trans ih) 2
      exact mul_le_mul_of_nonneg_left hjp (sq_nonneg _)
    have hX_norm : ‖u - p + (α n)⁻¹ • e n‖ ≤ ‖u - p‖ + (D : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), inv_mul_eq_div]
      gcongr
      exact he n
    have hinner_le : 2 * ⟪X, x₁ - p⟫_ℝ ≤ α n * D₂ * ‖x₁ - p‖ := by
      have hcs : ⟪X, x₁ - p⟫_ℝ ≤ ‖X‖ * ‖x₁ - p‖ := real_inner_le_norm _ _
      have hX_le : ‖X‖ ≤ α n * (‖u - p‖ + (D : ℝ)) := by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
        exact mul_le_mul_of_nonneg_left hX_norm hα_pos.le
      have h2X : 2 * ‖X‖ ≤ α n * D₂ := by
        have hD₂_ge : 2 * (‖u - p‖ + (D : ℝ)) ≤ D₂ := le_max_left _ _
        nlinarith
      have hmul : 2 * ⟪X, x₁ - p⟫_ℝ ≤ (2 * ‖X‖) * ‖x₁ - p‖ := by linarith
      exact hmul.trans (mul_le_mul_of_nonneg_right h2X (norm_nonneg _))
    have hquad : ‖x₁ - p‖ ^ 2 ≤ (1 - α n) ^ 2 * D₂ ^ 2 + α n * D₂ * ‖x₁ - p‖ := by linarith
    by_contra! hgt
    have h1α_sq : (1 - α n) ^ 2 * D₂ ^ 2 ≤ (1 - α n) * D₂ ^ 2 := by
      have hmul : (1 - α n) ^ 2 ≤ 1 - α n := by nlinarith [h1α_nn, hα_pos]
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg D₂)
    have hpos1 : 0 < ‖x₁ - p‖ - D₂ := sub_pos.mpr hgt
    have hpos2 : 0 < ‖x₁ - p‖ + (1 - α n) * D₂ := by
      nlinarith [mul_nonneg h1α_nn hD₂_nn]
    have hprod_pos : 0 < (‖x₁ - p‖ - D₂) * (‖x₁ - p‖ + (1 - α n) * D₂) :=
      mul_pos hpos1 hpos2
    have hdiff_id : (‖x₁ - p‖ - D₂) * (‖x₁ - p‖ + (1 - α n) * D₂) =
        ‖x₁ - p‖ ^ 2 - α n * D₂ * ‖x₁ - p‖ - (1 - α n) * D₂ ^ 2 := by ring
    linarith

end HilbertBounds

/-! ### Browder Contraction and Approximate Fixed Point Sequence -/

section BrowderApprox

section BrowderMapDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The Browder contraction map $S_{u,\beta,t}(x) = t u + (1 - t) J_{\beta A}(x)$. -/
noncomputable def browderMap (A : H → Set H) (u : H) (β t : ℝ) (x : H) : H :=
  t • u + (1 - t) • MonotoneOperator.resolvent A β x

/-- Definitional equality for `browderMap`. -/
theorem browderMap_def (A : H → Set H) (u : H) (β t : ℝ) :
    browderMap A u β t = fun x ↦ t • u + (1 - t) • MonotoneOperator.resolvent A β x :=
  rfl

/-- Pointwise evaluation formula for `browderMap`. -/
@[simp, grind =]
theorem browderMap_apply (A : H → Set H) (u : H) (β t : ℝ) (x : H) :
    browderMap A u β t x = t • u + (1 - t) • MonotoneOperator.resolvent A β x :=
  rfl

end BrowderMapDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$, $\beta > 0$, and $t \in (0, 1]$, `browderMap A u β t` is a
contraction with Lipschitz constant `(1 - t).toNNReal < 1`. -/
theorem contractingWith_browderMap {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Set.Ioc 0 1) :
    ContractingWith (Real.toNNReal (1 - t)) (browderMap A u β t) := by
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1t_lt : 1 - t < 1 := sub_lt_self 1 ht.1
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · exact_mod_cast (Real.coe_toNNReal (1 - t) h1t_nn).symm ▸ h1t_lt
  · rw [Real.coe_toNNReal (1 - t) h1t_nn, dist_eq_norm, dist_eq_norm,
      browderMap_apply, browderMap_apply]
    have hdiff : (t • u + (1 - t) • MonotoneOperator.resolvent A β x) -
        (t • u + (1 - t) • MonotoneOperator.resolvent A β y) =
        (1 - t) • (MonotoneOperator.resolvent A β x - MonotoneOperator.resolvent A β y) := by
      rw [smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg h1t_nn]
    have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul x y
    simpa [NNReal.coe_one, one_mul, dist_eq_norm] using mul_le_mul_of_nonneg_left hlip h1t_nn

/-- The unique fixed point $z_{u,\beta,t}$ of `browderMap A u β t` for $t \in (0, 1]$ when
`browderMap A u β t` is contracting, guarded to return $u$ otherwise. -/
noncomputable def browderApproxH (A : H → Set H) (u : H) (β t : ℝ) : H := by
  classical
  exact if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
    if hc : ContractingWith (Real.toNNReal (1 - t)) (browderMap A u β t) then
      hc.fixedPoint (browderMap A u β t)
    else u
  else u

/-- Definitional unfolding of `browderApproxH`. -/
theorem browderApproxH_def (A : H → Set H) (u : H) (β t : ℝ) :
    browderApproxH A u β t = by
      classical
      exact if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
        if hc : ContractingWith (Real.toNNReal (1 - t)) (browderMap A u β t) then
          hc.fixedPoint (browderMap A u β t)
        else u
      else u :=
  rfl

/-- Totalized-value guard for `browderApproxH`: outside $(0, 1]$, `browderApproxH` returns `u`. -/
theorem browderApproxH_eq_of_notMem (A : H → Set H) (u : H) (β : ℝ) {t : ℝ}
    (ht : t ∉ Set.Ioc (0 : ℝ) 1) :
    browderApproxH A u β t = u := by
  classical
  rw [browderApproxH_def]
  split_ifs
  rfl

/-- Fixed-point equation for `browderApproxH`: for maximally monotone $A$, $\beta > 0$, and
$t \in (0, 1]$,
`browderApproxH A u β t = t • u + (1 - t) • resolvent A β (browderApproxH A u β t)`. -/
theorem browderApproxH_eq {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    browderApproxH A u β t =
      t • u + (1 - t) • MonotoneOperator.resolvent A β (browderApproxH A u β t) := by
  classical
  have hc : ContractingWith (Real.toNNReal (1 - t)) (browderMap A u β t) :=
    contractingWith_browderMap hA u hβ ht
  have heq : browderApproxH A u β t = hc.fixedPoint (browderMap A u β t) := by
    rw [browderApproxH_def]
    split_ifs
    rfl
  rw [heq]
  exact hc.fixedPoint_isFixedPt.eq.symm

/-- Uniqueness of the fixed point `browderApproxH A u β t` for maximally monotone $A$, $\beta > 0$,
and $t \in (0, 1]$. -/
theorem browderApproxH_unique {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Set.Ioc (0 : ℝ) 1) {x : H}
    (hx : x = t • u + (1 - t) • MonotoneOperator.resolvent A β x) :
    x = browderApproxH A u β t := by
  classical
  have hc : ContractingWith (Real.toNNReal (1 - t)) (browderMap A u β t) :=
    contractingWith_browderMap hA u hβ ht
  have heq : browderApproxH A u β t = hc.fixedPoint (browderMap A u β t) := by
    rw [browderApproxH_def]
    split_ifs
    rfl
  rw [heq]
  exact hc.fixedPoint_unique hx.symm

/-- At $t = 1$, `browderApproxH A u β 1 = u`. -/
theorem browderApproxH_one (A : H → Set H) (u : H) (β : ℝ) :
    browderApproxH A u β 1 = u := by
  classical
  rw [browderApproxH_def]
  split_ifs with _ hc
  · have hfix : Function.IsFixedPt (browderMap A u β 1) u := by
      simp [Function.IsFixedPt, browderMap_apply]
    exact (hc.fixedPoint_unique hfix).symm
  · rfl
  · rfl

/-- The approximate fixed-point sequence $z_n = z_{u, \beta, \alpha_n}$ along the scalar
schedule $\alpha$. -/
noncomputable def zSeq (A : H → Set H) (u : H) (β : ℝ) (α : ℕ → ℝ) (n : ℕ) : H :=
  browderApproxH A u β (α n)

/-- Definitional equality for `zSeq`. -/
theorem zSeq_def (A : H → Set H) (u : H) (β : ℝ) (α : ℕ → ℝ) (n : ℕ) :
    zSeq A u β α n = browderApproxH A u β (α n) :=
  rfl

/-- Pointwise evaluation formula for `zSeq`. -/
@[simp, grind =]
theorem zSeq_apply (A : H → Set H) (u : H) (β : ℝ) (α : ℕ → ℝ) (n : ℕ) :
    zSeq A u β α n = browderApproxH A u β (α n) :=
  rfl

/-- Fixed-point equation for `zSeq`: when $\alpha_n \in (0, 1]$ and $\beta > 0$,
$z_n = \alpha_n u + (1 - \alpha_n) J_{\beta A}(z_n)$. -/
theorem zSeq_eq {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β : ℝ} {α : ℕ → ℝ} (hβ : 0 < β) {n : ℕ} (hα : α n ∈ Set.Ioc 0 1) :
    zSeq A u β α n =
      α n • u + (1 - α n) • MonotoneOperator.resolvent A β (zSeq A u β α n) :=
  browderApproxH_eq hA u hβ hα

private lemma norm_browderApproxH_sub_zero_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : H) {β t : ℝ} (hβ : 0 < β)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {p : H} (hp : p ∈ MonotoneOperator.zeroSet A) :
    ‖browderApproxH A u β t - p‖ ≤ ‖u - p‖ := by
  set z := browderApproxH A u β t
  have hp_fix : MonotoneOperator.resolvent A β p = p :=
    (hA.isFixedPt_resolvent_iff hβ).mpr hp
  have hj_le : ‖MonotoneOperator.resolvent A β z - p‖ ≤ ‖z - p‖ := by
    have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul z p
    simpa [hp_fix, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  have hzeq : z = t • u + (1 - t) • MonotoneOperator.resolvent A β z :=
    browderApproxH_eq hA u hβ ht
  have hdecomp : z - p = t • (u - p) + (1 - t) • (MonotoneOperator.resolvent A β z - p) := by
    conv_lhs => rw [hzeq]
    module
  have hnorm : ‖z - p‖ ≤ t * ‖u - p‖ + (1 - t) * ‖z - p‖ := by
    calc ‖z - p‖ ≤ ‖t • (u - p)‖ + ‖(1 - t) • (MonotoneOperator.resolvent A β z - p)‖ := by
            rw [hdecomp]; exact norm_add_le _ _
      _ = t * ‖u - p‖ + (1 - t) * ‖MonotoneOperator.resolvent A β z - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le,
              Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      _ ≤ t * ‖u - p‖ + (1 - t) * ‖z - p‖ := by
            gcongr; exact sub_nonneg.mpr ht.2
  exact le_of_mul_le_mul_left (by linarith) ht.1

/-- Distance bound from $z_n$ to any zero $p \in \mathrm{zer}(A)$:
`‖zSeq A u β α n - p‖ ≤ 2 * ‖u - p‖`. -/
theorem norm_zSeq_sub_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β : ℝ} {α : ℕ → ℝ} {p : H} (hβ : 0 < β) {n : ℕ}
    (hα : α n ∈ Set.Ioc 0 1) (hp : p ∈ MonotoneOperator.zeroSet A) :
    ‖zSeq A u β α n - p‖ ≤ 2 * ‖u - p‖ := by
  have h := norm_browderApproxH_sub_zero_le hA u hβ hα hp
  rw [zSeq_apply]
  linarith [norm_nonneg (u - p)]

/-- Distance bound from $z_n$ to the anchor $u$: `‖zSeq A u β α n - u‖ ≤ 3 * ‖u - p‖`. -/
theorem norm_zSeq_sub_anchor_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β : ℝ} {α : ℕ → ℝ} {p : H} (hβ : 0 < β) {n : ℕ}
    (hα : α n ∈ Set.Ioc 0 1) (hp : p ∈ MonotoneOperator.zeroSet A) :
    ‖zSeq A u β α n - u‖ ≤ 3 * ‖u - p‖ := by
  have h := norm_browderApproxH_sub_zero_le hA u hβ hα hp
  have htri : ‖zSeq A u β α n - u‖ ≤ ‖zSeq A u β α n - p‖ + ‖p - u‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ p u
  rw [norm_sub_rev p u] at htri
  rw [zSeq_apply] at htri ⊢
  linarith [norm_nonneg (u - p)]

/-- Distance bound from $J_{\beta A}(z_n)$ to the anchor $u$:
`‖MonotoneOperator.resolvent A β (zSeq A u β α n) - u‖ ≤ 3 * ‖u - p‖`. -/
theorem norm_resolvent_zSeq_sub_anchor_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : H) {β : ℝ} {α : ℕ → ℝ} {p : H}
    (hβ : 0 < β) {n : ℕ} (hα : α n ∈ Set.Ioc 0 1) (hp : p ∈ MonotoneOperator.zeroSet A) :
    ‖MonotoneOperator.resolvent A β (zSeq A u β α n) - u‖ ≤ 3 * ‖u - p‖ := by
  have hp_fix : MonotoneOperator.resolvent A β p = p :=
    (hA.isFixedPt_resolvent_iff hβ).mpr hp
  have hj_le : ‖MonotoneOperator.resolvent A β (zSeq A u β α n) - p‖ ≤
      ‖zSeq A u β α n - p‖ := by
    have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul (zSeq A u β α n) p
    simpa [hp_fix, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  have htri : ‖MonotoneOperator.resolvent A β (zSeq A u β α n) - u‖ ≤
      ‖MonotoneOperator.resolvent A β (zSeq A u β α n) - p‖ + ‖p - u‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ p u
  rw [norm_sub_rev p u] at htri
  rw [zSeq_apply] at htri hj_le ⊢
  have hz := norm_browderApproxH_sub_zero_le hA u hβ hα hp
  linarith [norm_nonneg (u - p)]

/-- One-step comparison estimate between the HPPA sequence $x_{n+1}$ and $z_n$. -/
theorem norm_hppaSeq_succ_sub_zSeq_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u x₀ : H) {α β : ℕ → ℝ} (e : ℕ → H) {β₀ : ℝ} {n : ℕ}
    (hβ₀ : 0 < β₀) (hβ : 0 < β n) (hα : α n ∈ Set.Ioc 0 1) :
    ‖hppaSeq A u x₀ α β e (n + 1) - zSeq A u β₀ α n‖ ≤
      (1 - α n) * ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖ +
        α n * |β₀ - β n| / β₀ * ‖u - MonotoneOperator.resolvent A β₀ (zSeq A u β₀ α n)‖ +
        ‖e n‖ := by
  set x := hppaSeq A u x₀ α β e n
  set z := zSeq A u β₀ α n
  set jx := MonotoneOperator.resolvent A (β n) x
  set jz := MonotoneOperator.resolvent A β₀ z
  set jnz := MonotoneOperator.resolvent A (β n) z
  have hz_eq : z = α n • u + (1 - α n) • jz := zSeq_eq hA u hβ₀ hα
  have h1α_nn : 0 ≤ 1 - α n := sub_nonneg.mpr hα.2
  have hdecomp : hppaSeq A u x₀ α β e (n + 1) - z = (1 - α n) • (jx - jz) + e n := by
    rw [hppaSeq_succ]
    conv_lhs => rw [hz_eq]
    rw [smul_sub]
    abel
  have htri1 : ‖hppaSeq A u x₀ α β e (n + 1) - z‖ ≤
      (1 - α n) * ‖jx - jz‖ + ‖e n‖ := by
    calc ‖hppaSeq A u x₀ α β e (n + 1) - z‖
        ≤ ‖(1 - α n) • (jx - jz)‖ + ‖e n‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = (1 - α n) * ‖jx - jz‖ + ‖e n‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1α_nn]
  have hjx_jnz : ‖jx - jnz‖ ≤ ‖x - z‖ := by
    have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul x z
    simpa [jx, jnz, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  have hjnz_jz : ‖jnz - jz‖ ≤ |β₀ - β n| / β₀ * ‖z - jz‖ := by
    rw [norm_sub_rev jnz jz]
    exact hA.norm_resolvent_sub_resolvent_le hβ₀ hβ z
  have hzj : z - jz = α n • (u - jz) := by
    conv_lhs => rw [hz_eq]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hzj_norm : ‖z - jz‖ = α n * ‖u - jz‖ := by
    rw [hzj, norm_smul, Real.norm_of_nonneg hα.1.le]
  have h1α_le : 1 - α n ≤ 1 := sub_le_self _ hα.1.le
  have hjx_jz : ‖jx - jz‖ ≤ ‖x - z‖ + |β₀ - β n| / β₀ * (α n * ‖u - jz‖) := by
    calc ‖jx - jz‖ ≤ ‖jx - jnz‖ + ‖jnz - jz‖ := norm_sub_le_norm_sub_add_norm_sub _ jnz _
      _ ≤ ‖x - z‖ + |β₀ - β n| / β₀ * ‖z - jz‖ := add_le_add hjx_jnz hjnz_jz
      _ = ‖x - z‖ + |β₀ - β n| / β₀ * (α n * ‖u - jz‖) := by rw [hzj_norm]
  have hterm_nn : 0 ≤ |β₀ - β n| / β₀ * (α n * ‖u - jz‖) :=
    mul_nonneg (div_nonneg (abs_nonneg _) hβ₀.le) (mul_nonneg hα.1.le (norm_nonneg _))
  have hmul_le : (1 - α n) * (|β₀ - β n| / β₀ * (α n * ‖u - jz‖)) ≤
      α n * |β₀ - β n| / β₀ * ‖u - jz‖ := by
    calc (1 - α n) * (|β₀ - β n| / β₀ * (α n * ‖u - jz‖))
        ≤ 1 * (|β₀ - β n| / β₀ * (α n * ‖u - jz‖)) := mul_le_mul_of_nonneg_right h1α_le hterm_nn
      _ = α n * |β₀ - β n| / β₀ * ‖u - jz‖ := by ring
  calc ‖hppaSeq A u x₀ α β e (n + 1) - z‖
      ≤ (1 - α n) * ‖jx - jz‖ + ‖e n‖ := htri1
    _ ≤ (1 - α n) * (‖x - z‖ + |β₀ - β n| / β₀ * (α n * ‖u - jz‖)) + ‖e n‖ := by
        gcongr
    _ = (1 - α n) * ‖x - z‖ + (1 - α n) * (|β₀ - β n| / β₀ * (α n * ‖u - jz‖)) + ‖e n‖ := by
        ring
    _ ≤ (1 - α n) * ‖x - z‖ + α n * |β₀ - β n| / β₀ * ‖u - jz‖ + ‖e n‖ := by
        gcongr

/-- Consecutive-step estimate for `zSeq`:
`‖zSeq A u β α n - zSeq A u β α (n + 1)‖ ≤ |α n - α (n + 1)| / α n * ‖u - J_{β A}(z_{n+1})‖`.
-/
theorem norm_zSeq_sub_zSeq_succ_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (u : H) {β : ℝ} {α : ℕ → ℝ} {n : ℕ} (hβ : 0 < β)
    (hαn : α n ∈ Set.Ioc 0 1) (hαn1 : α (n + 1) ∈ Set.Ioc 0 1) :
    ‖zSeq A u β α n - zSeq A u β α (n + 1)‖ ≤
      |α n - α (n + 1)| / α n * ‖u - MonotoneOperator.resolvent A β (zSeq A u β α (n + 1))‖ := by
  set z₀ := zSeq A u β α n
  set z₁ := zSeq A u β α (n + 1)
  set j₀ := MonotoneOperator.resolvent A β z₀
  set j₁ := MonotoneOperator.resolvent A β z₁
  have hz₀_eq : z₀ = α n • u + (1 - α n) • j₀ := zSeq_eq hA u hβ hαn
  have hz₁_eq : z₁ = α (n + 1) • u + (1 - α (n + 1)) • j₁ := zSeq_eq hA u hβ hαn1
  have h1α_nn : 0 ≤ 1 - α n := sub_nonneg.mpr hαn.2
  have hdecomp : z₀ - z₁ = (α n - α (n + 1)) • (u - j₁) + (1 - α n) • (j₀ - j₁) := by
    rw [hz₀_eq, hz₁_eq]
    module
  have hj_le : ‖j₀ - j₁‖ ≤ ‖z₀ - z₁‖ := by
    have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul z₀ z₁
    simpa [j₀, j₁, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  have htri : ‖z₀ - z₁‖ ≤ |α n - α (n + 1)| * ‖u - j₁‖ + (1 - α n) * ‖z₀ - z₁‖ := by
    calc ‖z₀ - z₁‖ ≤ ‖(α n - α (n + 1)) • (u - j₁)‖ + ‖(1 - α n) • (j₀ - j₁)‖ := by
            rw [hdecomp]; exact norm_add_le _ _
      _ = |α n - α (n + 1)| * ‖u - j₁‖ + (1 - α n) * ‖j₀ - j₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg h1α_nn]
      _ ≤ |α n - α (n + 1)| * ‖u - j₁‖ + (1 - α n) * ‖z₀ - z₁‖ := by
            gcongr
  have hmul : α n * ‖z₀ - z₁‖ ≤ |α n - α (n + 1)| * ‖u - j₁‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hαn.1, mul_comm _ (α n)]
  exact hmul

end BrowderApprox

/-! ### Browder Potential, Metastability, and Strong Convergence of `zSeq` -/

section BrowderMetastability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Monotonicity and quadratic descent of the Browder potential
$t \mapsto \|z_{u,\beta,t} - u\|^2$ on $(0, 1]$. -/
theorem norm_browderApproxH_sub_anchor_le_and_sq_sub {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : H) {β s t : ℝ} (hβ : 0 < β)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hst : s ≤ t) :
    ‖browderApproxH A u β t - u‖ ≤ ‖browderApproxH A u β s - u‖ ∧
      ‖browderApproxH A u β t - browderApproxH A u β s‖ ^ 2 ≤
        ‖browderApproxH A u β s - u‖ ^ 2 - ‖browderApproxH A u β t - u‖ ^ 2 := by
  set zs := browderApproxH A u β s
  set zt := browderApproxH A u β t
  rcases eq_or_lt_of_le hst with rfl | hlt
  · dsimp only [zs, zt]; simp
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · dsimp only [zs, zt]
      rw [browderApproxH_one, sub_self, norm_zero, norm_sub_rev u _]
      exact ⟨norm_nonneg _, by simp⟩
    · set a : H := zs - u
      set b : H := zt - u
      set js := MonotoneOperator.resolvent A β zs
      set jt := MonotoneOperator.resolvent A β zt
      have ha_eq : a = (1 - s) • (js - u) := by
        dsimp only [a, zs]
        rw [browderApproxH_eq hA u hβ hs]
        module
      have hb_eq : b = (1 - t) • (jt - u) := by
        dsimp only [b, zt]
        rw [browderApproxH_eq hA u hβ ht]
        module
      have hscaled_j : ((1 - s) * (1 - t)) • (jt - js) = (1 - t) • (b - a) + (t - s) • b := by
        have h1 : (1 - s) • b = ((1 - s) * (1 - t)) • (jt - u) := by rw [hb_eq, smul_smul]
        have h2 : (1 - t) • a = ((1 - s) * (1 - t)) • (js - u) := by
          rw [ha_eq, smul_smul, mul_comm (1 - t) (1 - s)]
        have h3 : (1 - t) • (b - a) + (t - s) • b = (1 - s) • b - (1 - t) • a := by module
        rw [h3, h1, h2]
        module
      have hj_lip : ‖jt - js‖ ≤ ‖b - a‖ := by
        have hba : zt - zs = b - a := by dsimp only [a, b]; abel
        have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul zt zs
        simpa [jt, js, hba, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
      have h1s_pos : 0 < 1 - s := sub_pos.mpr (hlt.trans ht1)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hprod_nn : 0 ≤ (1 - s) * (1 - t) := (mul_pos h1s_pos h1t_pos).le
      have hnorm_scaled : ‖(1 - t) • (b - a) + (t - s) • b‖ ^ 2 ≤
          ((1 - s) * (1 - t)) ^ 2 * ‖b - a‖ ^ 2 := by
        rw [← hscaled_j, norm_smul, Real.norm_of_nonneg hprod_nn, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj_lip 2) (sq_nonneg _)
      have hinner : 2 * ⟪b - a, b⟫_ℝ = ‖b - a‖ ^ 2 + ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
        have ha_sq := norm_sub_sq_real b (b - a)
        have hcomm : ⟪b, b - a⟫_ℝ = ⟪b - a, b⟫_ℝ := real_inner_comm _ _
        rw [sub_sub_cancel, hcomm] at ha_sq
        linarith
      have hexp : ‖(1 - t) • (b - a) + (t - s) • b‖ ^ 2 - ((1 - s) * (1 - t)) ^ 2 * ‖b - a‖ ^ 2 =
          (1 - t) * (t - s) * (‖b - a‖ ^ 2 + ‖b‖ ^ 2 - ‖a‖ ^ 2) +
            (1 - t) ^ 2 * s * (2 - s) * ‖b - a‖ ^ 2 + (t - s) ^ 2 * ‖b‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1t_pos.le,
          Real.norm_of_nonneg (sub_nonneg.mpr hlt.le), real_inner_smul_left, real_inner_smul_right,
          mul_pow, mul_pow]
        have hmul : 2 * ((1 - t) * ((t - s) * ⟪b - a, b⟫_ℝ)) =
            (1 - t) * (t - s) * (2 * ⟪b - a, b⟫_ℝ) := by ring
        rw [hmul, hinner]
        ring
      have hrem1 : 0 ≤ (1 - t) ^ 2 * s * (2 - s) * ‖b - a‖ ^ 2 := by
        have h2s : 0 ≤ 2 - s := by linarith [hs.2]
        have hs0 : 0 ≤ s := hs.1.le
        positivity
      have hrem2 : 0 ≤ (t - s) ^ 2 * ‖b‖ ^ 2 := by positivity
      have hkey_mul : (1 - t) * (t - s) * (‖b - a‖ ^ 2 + ‖b‖ ^ 2 - ‖a‖ ^ 2) ≤ 0 := by linarith
      have hcoeff_pos : 0 < (1 - t) * (t - s) := mul_pos h1t_pos (sub_pos.mpr hlt)
      have hkey : ‖b - a‖ ^ 2 + ‖b‖ ^ 2 - ‖a‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hkey_mul hcoeff_pos
      have hsq_le : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by linarith [sq_nonneg ‖b - a‖]
      have hba_eq : zt - zs = b - a := by dsimp only [a, b]; abel
      exact ⟨norm_le_of_sq_le_sq hsq_le, by rw [hba_eq]; linarith⟩

/-- Metastability rate $\Omega_d(k, g) = \tilde{g}^{(d^2 (k + 1)^2)}(0)$ for $(z_n)$ when
$(\alpha_n)$ is nonincreasing. -/
def omegaD (d k : ℕ) (g : ℕ → ℕ) : ℕ :=
  (funPlus g)^[d ^ 2 * (k + 1) ^ 2] 0

/-- Definitional equality for `omegaD`. -/
theorem omegaD_def (d k : ℕ) (g : ℕ → ℕ) :
    omegaD d k g = (funPlus g)^[d ^ 2 * (k + 1) ^ 2] 0 :=
  rfl

/-- Evaluation formula for `omegaD`. -/
@[simp, grind =]
theorem omegaD_apply (d k : ℕ) (g : ℕ → ℕ) :
    omegaD d k g = (funPlus g)^[d ^ 2 * (k + 1) ^ 2] 0 :=
  rfl

/-- Metastability rate
$\widetilde{\Omega}_{\chi, h, d}(k, g) = \chi_g^M\bigl(g_{h, \chi_g}^{(4 d^2 (k + 1)^2)}(0)\bigr)$
for $(z_n)$ under a quasi-rate of convergence $\chi$ of $(\alpha_n)$ to $0$ and lower bound
$\alpha_n \ge (h(n) + 1)^{-1}$. -/
def omegaTilde (χ : ℕ → (ℕ → ℕ) → ℕ) (h : ℕ → ℕ) (d k : ℕ) (g : ℕ → ℕ) : ℕ :=
  maxPrefix (fun i ↦ χ i g) ((fun n ↦ maxPrefix h (funPlus g (χ n g)))^[4 * d ^ 2 * (k + 1) ^ 2] 0)

/-- Definitional equality for `omegaTilde`. -/
theorem omegaTilde_def (χ : ℕ → (ℕ → ℕ) → ℕ) (h : ℕ → ℕ) (d k : ℕ) (g : ℕ → ℕ) :
    omegaTilde χ h d k g =
      maxPrefix (fun i ↦ χ i g)
        ((fun n ↦ maxPrefix h (funPlus g (χ n g)))^[4 * d ^ 2 * (k + 1) ^ 2] 0) :=
  rfl

/-- Evaluation formula for `omegaTilde`. -/
@[simp, grind =]
theorem omegaTilde_apply (χ : ℕ → (ℕ → ℕ) → ℕ) (h : ℕ → ℕ) (d k : ℕ) (g : ℕ → ℕ) :
    omegaTilde χ h d k g =
      maxPrefix (fun i ↦ χ i g)
        ((fun n ↦ maxPrefix h (funPlus g (χ n g)))^[4 * d ^ 2 * (k + 1) ^ 2] 0) :=
  rfl

/-- When $(\alpha_n)$ is nonincreasing in $(0, 1]$, `omegaD d` is a rate of metastability for
`zSeq A u β α` whenever `3 * ‖u - p‖ ≤ d` for some $p \in \mathrm{zer}(A)$. -/
theorem isRateOfMetastability_zSeq_antitone {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : H) {β : ℝ} {α : ℕ → ℝ} {p : H} {d : ℕ}
    (hβ : 0 < β) (hp : p ∈ MonotoneOperator.zeroSet A) (hd : 3 * ‖u - p‖ ≤ (d : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc 0 1) (hanti : Antitone α) :
    IsRateOfMetastability (zSeq A u β α) (omegaD d) := by
  let f : ℕ → ℝ := fun n ↦ ‖zSeq A u β α n - u‖ ^ 2
  have hf₀ : ∀ n, 0 ≤ f n := fun _ ↦ sq_nonneg _
  have hf_mono : Monotone f := fun i j hij ↦ by
    have h := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ (hα j) (hα i) (hanti hij)).1
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hf_bdd : ∀ n, f n ≤ (d : ℝ) ^ 2 := fun n ↦ by
    have hle : ‖zSeq A u β α n - u‖ ≤ (d : ℝ) :=
      (norm_zSeq_sub_anchor_le hA u hβ (hα n) hp).trans hd
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hdist : ∀ ⦃i j : ℕ⦄, i ≤ j → dist (zSeq A u β α i) (zSeq A u β α j) ^ 2 ≤ f j - f i :=
    fun i j hij ↦ by
      rw [dist_eq_norm, zSeq_apply, zSeq_apply]
      exact (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ (hα j) (hα i) (hanti hij)).2
  change IsRateOfMetastability (zSeq A u β α) (fun k g ↦ (funPlus g)^[d ^ 2 * (k + 1) ^ 2] 0)
  exact isRateOfMetastability_of_dist_sq_le_sub hf₀ hf_mono hf_bdd hdist

/-- When $\alpha_n \to 0$ with quasi-rate $\chi$ and $\alpha_n \ge (h(n) + 1)^{-1}$,
`omegaTilde χ h d` is a rate of metastability for `zSeq A u β α` whenever `3 * ‖u - p‖ ≤ d`
for some $p \in \mathrm{zer}(A)$. -/
theorem isRateOfMetastability_zSeq_quasiRate {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : H) {β : ℝ} {α : ℕ → ℝ} {p : H} {d : ℕ}
    {χ : ℕ → (ℕ → ℕ) → ℕ} {h : ℕ → ℕ}
    (hβ : 0 < β) (hp : p ∈ MonotoneOperator.zeroSet A) (hd : 3 * ‖u - p‖ ≤ (d : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc 0 1) (hχ : IsQuasiRateOfConvergence α 0 χ)
    (hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ α n) :
    IsRateOfMetastability (zSeq A u β α) (omegaTilde χ h d) := by
  intro k g
  let φ : ℝ → ℝ := fun t ↦ ‖browderApproxH A u β t - u‖ ^ 2
  have hφ₀ : ∀ t, 0 ≤ φ t := fun _ ↦ sq_nonneg _
  have hφ_bdd : ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 → φ t ≤ (d : ℝ) ^ 2 := fun {t} ht ↦ by
    have htp : ‖browderApproxH A u β t - p‖ ≤ ‖u - p‖ :=
      norm_browderApproxH_sub_zero_le hA u hβ ht hp
    have htu : ‖browderApproxH A u β t - u‖ ≤ 3 * ‖u - p‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (browderApproxH A u β t) p u
      rw [norm_sub_rev p u] at htri
      linarith [norm_nonneg (u - p)]
    exact pow_le_pow_left₀ (norm_nonneg _) (htu.trans hd) 2
  let χg : ℕ → ℕ := fun i ↦ χ i g
  let gh : ℕ → ℕ := fun n ↦ maxPrefix h (funPlus g (χg n))
  have hle_gh : ∀ n : ℕ, n ≤ gh n := fun n ↦ by
    have hα_mid : α (χg n) ≤ 1 / ((n : ℝ) + 1) := by
      have hdist := hχ n g (χg n) ⟨le_rfl, Nat.le_add_right _ _⟩
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hα (χg n)).1] at hdist
    have hh_mid := hh (χg n)
    have hnh : n ≤ h (χg n) := by
      have h1 : 1 / ((h (χg n) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := hh_mid.trans hα_mid
      have h2 : (n : ℝ) + 1 ≤ (h (χg n) : ℝ) + 1 :=
        (one_div_le_one_div (by positivity) (by positivity)).mp h1
      exact_mod_cast (by linarith : (n : ℝ) ≤ (h (χg n) : ℝ))
    exact hnh.trans (le_maxPrefix h (le_funPlus g (χg n)))
  let nr : ℕ → ℕ := fun r ↦ gh^[r] 0
  have hnr_mono : Monotone nr := fun a b hab ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction m with
    | zero => simp [nr]
    | succ m ih =>
      calc nr a ≤ nr (a + m) := ih (Nat.le_add_right a m)
        _ ≤ nr (a + (m + 1)) := by
            rw [← Nat.add_assoc]
            dsimp only [nr]
            rw [Function.iterate_succ_apply']
            exact hle_gh (gh^[a + m] 0)
  set R₀ : ℕ := d ^ 2 * (k + 1) ^ 2
  set R : ℕ := 4 * d ^ 2 * (k + 1) ^ 2
  have hR₀_le : R₀ ≤ R := by dsimp [R₀, R]; nlinarith
  have hmem_inv (m : ℕ) : (1 / ((m : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
  by_contra! hfail
  have hstep : ∀ r < R₀,
      1 / ((k : ℝ) + 1) ^ 2 <
        φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1)) := fun r hr ↦ by
    set N := χg (nr r)
    have hN_le : N ≤ omegaTilde χ h d k g :=
      le_maxPrefix χg (hnr_mono (hr.le.trans hR₀_le))
    obtain ⟨i, hi, j, hj, hgt⟩ := hfail N hN_le
    have hbounds {q : ℕ} (hq : q ∈ Set.Icc N (N + g N)) :
        1 / ((nr (r + 1) : ℝ) + 1) ≤ α q ∧ α q ≤ 1 / ((nr r : ℝ) + 1) := by
      refine ⟨?_, ?_⟩
      · have hhq_le : h q ≤ nr (r + 1) := by
          dsimp only [nr]
          rw [Function.iterate_succ_apply']
          exact le_maxPrefix h hq.2
        have hinv : 1 / ((nr (r + 1) : ℝ) + 1) ≤ 1 / ((h q : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hhq_le 1)
        exact hinv.trans (hh q)
      · have hdist := hχ (nr r) g q hq
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hα q).1] at hdist
    obtain ⟨hi_lo, hi_hi⟩ := hbounds hi
    obtain ⟨hj_lo, hj_hi⟩ := hbounds hj
    have hdist_sq : dist (zSeq A u β α i) (zSeq A u β α j) ^ 2 ≤
        φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1)) := by
      rw [zSeq_apply, zSeq_apply, dist_eq_norm]
      rcases le_total (α i) (α j) with hij | hij
      · have hd1 := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ (hα i) (hα j) hij).2
        have hd2 := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ
          (hmem_inv (nr (r + 1))) (hα i) hi_lo).1
        have hd3 := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ
          (hα j) (hmem_inv (nr r)) hj_hi).1
        have hsq2 : φ (α i) ≤ φ (1 / ((nr (r + 1) : ℝ) + 1)) :=
          pow_le_pow_left₀ (norm_nonneg _) hd2 2
        have hsq3 : φ (1 / ((nr r : ℝ) + 1)) ≤ φ (α j) :=
          pow_le_pow_left₀ (norm_nonneg _) hd3 2
        rw [norm_sub_rev]
        change ‖browderApproxH A u β (α j) - browderApproxH A u β (α i)‖ ^ 2 ≤ _
        linarith
      · have hd1 := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ (hα j) (hα i) hij).2
        have hd2 := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ
          (hmem_inv (nr (r + 1))) (hα j) hj_lo).1
        have hd3 := (norm_browderApproxH_sub_anchor_le_and_sq_sub hA u hβ
          (hα i) (hmem_inv (nr r)) hi_hi).1
        have hsq2 : φ (α j) ≤ φ (1 / ((nr (r + 1) : ℝ) + 1)) :=
          pow_le_pow_left₀ (norm_nonneg _) hd2 2
        have hsq3 : φ (1 / ((nr r : ℝ) + 1)) ≤ φ (α i) :=
          pow_le_pow_left₀ (norm_nonneg _) hd3 2
        change ‖browderApproxH A u β (α i) - browderApproxH A u β (α j)‖ ^ 2 ≤ _
        linarith
    have hsq_gt : 1 / ((k : ℝ) + 1) ^ 2 < dist (zSeq A u β α i) (zSeq A u β α j) ^ 2 := by
      have hgt' : ((k : ℝ) + 1)⁻¹ < dist (zSeq A u β α i) (zSeq A u β α j) := by
        simpa only [one_div] using hgt
      rw [one_div, ← inv_pow]
      nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity]
    exact hsq_gt.trans_le hdist_sq
  rcases eq_or_ne R₀ 0 with hR₀ | hR₀
  · have hN0 : χg 0 ≤ omegaTilde χ h d k g := le_maxPrefix χg (Nat.zero_le _)
    obtain ⟨i, _, j, _, hgt⟩ := hfail (χg 0) hN0
    have hk1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    have hd0 : d = 0 := by dsimp only [R₀] at hR₀; nlinarith
    have hup_norm : ‖u - p‖ = 0 := by
      have hnn : ‖u - p‖ ≤ 0 := by linarith [hd, show (d : ℝ) = 0 by exact_mod_cast hd0]
      exact le_antisymm hnn (norm_nonneg _)
    have hi0 : zSeq A u β α i = p :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by
        have hle := norm_zSeq_sub_le hA u hβ (hα i) hp
        rwa [hup_norm, mul_zero] at hle))
    have hj0 : zSeq A u β α j = p :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by
        have hle := norm_zSeq_sub_le hA u hβ (hα j) hp
        rwa [hup_norm, mul_zero] at hle))
    rw [hi0, hj0, dist_self] at hgt
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  · have hsum_gt : (R₀ : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) <
        ∑ r ∈ Finset.range R₀, (φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1))) := by
      have hsum_const : (R₀ : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) =
          ∑ _r ∈ Finset.range R₀, (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_const]
      exact Finset.sum_lt_sum (fun r hr ↦ (hstep r (Finset.mem_range.mp hr)).le)
        ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hR₀), hstep 0 (Nat.pos_of_ne_zero hR₀)⟩
    have htel : ∑ r ∈ Finset.range R₀,
          (φ (1 / ((nr (r + 1) : ℝ) + 1)) - φ (1 / ((nr r : ℝ) + 1))) =
        φ (1 / ((nr R₀ : ℝ) + 1)) - φ (1 / ((nr 0 : ℝ) + 1)) :=
      Finset.sum_range_sub (fun r ↦ φ (1 / ((nr r : ℝ) + 1))) R₀
    have hMR : (R₀ : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) = (d : ℝ) ^ 2 := by
      dsimp [R₀]; push_cast; field_simp
    linarith [hφ_bdd (hmem_inv (nr R₀)), hφ₀ (1 / ((nr 0 : ℝ) + 1))]

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]; rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

/-- Strong convergence of the Browder approximate fixed-point sequence `zSeq A u β α` to
$P_{\mathrm{zer}(A)}(u)$ under `(C0)` when $\mathrm{zer}(A)$ is nonempty and
$\alpha_n \in (0, 1]$. -/
theorem tendsto_zSeq_nearestPointProj {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u : H) {β : ℝ} {α : ℕ → ℝ}
    (hzer : (MonotoneOperator.zeroSet A).Nonempty) (hβ : 0 < β)
    (hα : ∀ n, α n ∈ Set.Ioc 0 1) (hC0 : CondC0 α) :
    Tendsto (zSeq A u β α) atTop (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet A) u)) := by
  set z : ℕ → H := zSeq A u β α
  set q : H := Metric.nearestPointProj (MonotoneOperator.zeroSet A) u
  have hq_mem : q ∈ MonotoneOperator.zeroSet A := hA.nearestPointProj_zeroSet_mem hzer u
  have hq_normal : ∀ w ∈ MonotoneOperator.zeroSet A, ⟪u - q, w - q⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hzer hA.isClosed_zeroSet
      hA.convex_zeroSet u).2
  have hq_fix : MonotoneOperator.resolvent A β q = q :=
    (hA.isFixedPt_resolvent_iff hβ).mpr hq_mem
  have hvar : ∀ n : ℕ, ‖z n - q‖ ^ 2 ≤ ⟪u - q, z n - q⟫_ℝ := fun n ↦ by
    set j := MonotoneOperator.resolvent A β (z n)
    have hj_le : ‖j - q‖ ≤ ‖z n - q‖ := by
      have hlip := (hA.lipschitzWith_one_resolvent hβ).dist_le_mul (z n) q
      simpa [j, hq_fix, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
    have hinner_j : 0 ≤ ⟪z n - j, z n - q⟫_ℝ := by
      have hcs : ⟪j - q, z n - q⟫_ℝ ≤ ‖z n - q‖ ^ 2 := by
        calc ⟪j - q, z n - q⟫_ℝ ≤ ‖j - q‖ * ‖z n - q‖ := real_inner_le_norm _ _
          _ ≤ ‖z n - q‖ * ‖z n - q‖ := mul_le_mul_of_nonneg_right hj_le (norm_nonneg _)
          _ = ‖z n - q‖ ^ 2 := (sq _).symm
      have hlin : z n - j = (z n - q) - (j - q) := by abel
      rw [hlin, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hscale : (1 - α n) • (z n - j) = α n • (u - z n) := by
      have hzn := zSeq_eq hA u hβ (hα n)
      change z n = α n • u + (1 - α n) • j at hzn
      conv_lhs => rhs; rw [hzn]
      conv_rhs => rhs; rw [hzn]
      module
    have hα_inner : 0 ≤ α n * ⟪u - z n, z n - q⟫_ℝ := by
      have h1 : 0 ≤ (1 - α n) * ⟪z n - j, z n - q⟫_ℝ :=
        mul_nonneg (sub_nonneg.mpr (hα n).2) hinner_j
      rwa [← real_inner_smul_left, hscale, real_inner_smul_left] at h1
    have h0_uz : 0 ≤ ⟪u - z n, z n - q⟫_ℝ := nonneg_of_mul_nonneg_right hα_inner (hα n).1
    have hlin : u - z n = (u - q) - (z n - q) := by abel
    rw [hlin, inner_sub_left, real_inner_self_eq_norm_sq] at h0_uz
    linarith
  have hK_comp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall q (2 * ‖u - q‖)) :=
    TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert q _
  have hmem_K : ∀ᶠ n in atTop, toWeakSpace ℝ H (z n) ∈
      toWeakSpace ℝ H '' Metric.closedBall q (2 * ‖u - q‖) :=
    Eventually.of_forall fun n ↦ mem_image_of_mem _ <| by
      simpa [z, zSeq_apply, Metric.mem_closedBall, dist_eq_norm] using
        norm_zSeq_sub_le hA u hβ (hα n) hq_mem
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (𝓝 (toWeakSpace ℝ H q)) := by
    refine hK_comp.tendsto_nhds_of_unique_mapClusterPt hmem_K ?_
    rintro _ ⟨w, -, rfl⟩ hcl
    have hw_zero : w ∈ MonotoneOperator.zeroSet A := by
      refine hA.mem_of_monotone fun y v hv ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
      let j : ℕ → H := fun n ↦ MonotoneOperator.resolvent A β (z n)
      let un : ℕ → H := fun n ↦ β⁻¹ • (z n - j n)
      have hj_bd : ∀ n, ‖j n - u‖ ≤ 3 * ‖u - q‖ := fun n ↦
        norm_resolvent_zSeq_sub_anchor_le hA u hβ (hα n) hq_mem
      have hres_diff : ∀ n, z n - j n = α n • (u - j n) := fun n ↦ by
        have hzn := zSeq_eq hA u hβ (hα n)
        change z n = α n • u + (1 - α n) • j n at hzn
        conv_lhs => lhs; rw [hzn]
        module
      have hnorm_res : Tendsto (fun n ↦ ‖z n - j n‖) atTop (𝓝 0) :=
        squeeze_zero (g := fun n ↦ α n * (3 * ‖u - q‖)) (fun _ ↦ norm_nonneg _)
          (fun n ↦ by
            rw [hres_diff, norm_smul, Real.norm_of_nonneg (hα n).1.le, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hj_bd n) (hα n).1.le)
          (by simpa using hC0.mul_const (3 * ‖u - q‖))
      have hnorm_un : Tendsto (fun n ↦ ‖un n‖) atTop (𝓝 0) := by
        have hnorm_eq : ∀ n, ‖un n‖ = β⁻¹ * ‖z n - j n‖ := fun n ↦ by
          dsimp only [un]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
        simp_rw [hnorm_eq]
        simpa using hnorm_res.const_mul β⁻¹
      have hjy_bd : ∀ n, ‖j n - y‖ ≤ 3 * ‖u - q‖ + ‖u - y‖ := fun n ↦
        (norm_sub_le_norm_sub_add_norm_sub (j n) u y).trans (add_le_add (hj_bd n) le_rfl)
      have hpert : Tendsto (fun n ↦ ⟪j n - y, un n⟫_ℝ + ⟪j n - z n, -v⟫_ℝ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ⟪j n - y, un n⟫_ℝ) atTop (𝓝 0) :=
          squeeze_zero_norm (a := fun n ↦ (3 * ‖u - q‖ + ‖u - y‖) * ‖un n‖)
            (fun n ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hjy_bd n) (norm_nonneg _)))
            (by simpa using hnorm_un.const_mul (3 * ‖u - q‖ + ‖u - y‖))
        have h2 : Tendsto (fun n ↦ ⟪j n - z n, -v⟫_ℝ) atTop (𝓝 0) :=
          squeeze_zero_norm (a := fun n ↦ ‖z n - j n‖ * ‖v‖)
            (fun n ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev, norm_neg]))
            (by simpa using hnorm_res.mul_const ‖v‖)
        simpa using h1.add h2
      have hev : ∀ᶠ n in atTop, ⟪z n - y, -v⟫_ℝ ∈ Set.Ici (-ε) := by
        filter_upwards [hpert.eventually (gt_mem_nhds hε)] with n hn
        have hmono : 0 ≤ ⟪j n - y, un n - v⟫_ℝ :=
          hA.isSetMonotone (hA.sub_resolvent_mem hβ (z n)) hv
        have hsplit : ⟪j n - y, un n - v⟫_ℝ =
            ⟪j n - y, un n⟫_ℝ + ⟪j n - z n, -v⟫_ℝ + ⟪z n - y, -v⟫_ℝ := by
          rw [sub_eq_add_neg (un n) v, inner_add_right,
            show ⟪j n - y, -v⟫_ℝ = ⟪(j n - z n) + (z n - y), -v⟫_ℝ by
              rw [sub_add_sub_cancel],
            inner_add_left]
          ring
        rw [Set.mem_Ici]
        linarith
      let ψ : WeakSpace ℝ H → ℝ := fun x ↦
        (toWeakSpace ℝ H).symm x |> fun x' ↦ ⟪x' - y, -v⟫_ℝ
      have hψ_eq : ψ = fun x ↦
          WeakBilin.eval (topDualPairing ℝ H).flip (innerSL ℝ (-v)) x - ⟪y, -v⟫_ℝ := by
        ext x
        dsimp only [ψ]
        change ⟪(toWeakSpace ℝ H).symm x - y, -v⟫_ℝ =
          ⟪-v, (toWeakSpace ℝ H).symm x⟫_ℝ - ⟪y, -v⟫_ℝ
        rw [inner_sub_left, real_inner_comm (-v) _]
      have hψ_cont : Continuous ψ := by
        rw [hψ_eq]
        exact (WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (-v))).sub
          continuous_const
      have hψ_apply : ∀ x : H, ψ (toWeakSpace ℝ H x) = ⟪x - y, -v⟫_ℝ := fun x ↦ by
        dsimp only [ψ]; simp
      have hcl_real : ClusterPt ⟪w - y, -v⟫_ℝ (map (fun n ↦ ⟪z n - y, -v⟫_ℝ) atTop) := by
        have hmap := hcl.tendsto_comp (hψ_cont.tendsto _)
        simpa only [MapClusterPt, Function.comp_def, hψ_apply] using hmap
      have hmem_Ici : ⟪w - y, -v⟫_ℝ ∈ Set.Ici (-ε) :=
        (isClosed_Ici (a := -ε)).closure_eq ▸
          mem_closure_iff_clusterPt.mpr (hcl_real.mono (le_principal_iff.mpr hev))
      have h0v : ⟪w - y, 0 - v⟫_ℝ = ⟪w - y, -v⟫_ℝ := by rw [zero_sub]
      linarith [Set.mem_Ici.mp hmem_Ici]
    have hnorm_w_bd : ∀ n : ℕ,
        ‖w - q‖ ^ 2 ≤ ⟪u - q, z n - q⟫_ℝ - 2 * ⟪z n - w, w - q⟫_ℝ := fun n ↦ by
      have hexp : ‖z n - q‖ ^ 2 = ‖z n - w‖ ^ 2 + 2 * ⟪z n - w, w - q⟫_ℝ + ‖w - q‖ ^ 2 := by
        rw [show z n - q = (z n - w) + (w - q) by abel, norm_add_sq_real]
      linarith [hvar n, sq_nonneg ‖z n - w‖]
    let gφ : H := (u - q) - (2 : ℝ) • (w - q)
    let φ : WeakSpace ℝ H → ℝ := fun x ↦
      WeakBilin.eval (topDualPairing ℝ H).flip (innerSL ℝ gφ) x -
        (⟪u - q, q⟫_ℝ - 2 * ⟪w, w - q⟫_ℝ)
    have hφ_cont : Continuous φ :=
      (WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ gφ)).sub continuous_const
    have hφ_apply : ∀ x : H, φ (toWeakSpace ℝ H x) =
        ⟪u - q, x - q⟫_ℝ - 2 * ⟪x - w, w - q⟫_ℝ := fun x ↦ by
      change ⟪gφ, x⟫_ℝ - (⟪u - q, q⟫_ℝ - 2 * ⟪w, w - q⟫_ℝ) =
        ⟪u - q, x - q⟫_ℝ - 2 * ⟪x - w, w - q⟫_ℝ
      have h1 : ⟪gφ, x⟫_ℝ = ⟪u - q, x⟫_ℝ - 2 * ⟪w - q, x⟫_ℝ := by
        dsimp only [gφ]; rw [inner_sub_left, real_inner_smul_left]
      have h2 : ⟪u - q, x - q⟫_ℝ = ⟪u - q, x⟫_ℝ - ⟪u - q, q⟫_ℝ := inner_sub_right _ _ _
      have h3 : ⟪x - w, w - q⟫_ℝ = ⟪w - q, x⟫_ℝ - ⟪w - q, w⟫_ℝ := by
        rw [inner_sub_left, real_inner_comm x, real_inner_comm w]
      have h4 : ⟪w, w - q⟫_ℝ = ⟪w - q, w⟫_ℝ := real_inner_comm _ _
      rw [h1, h2, h3, h4]
      ring
    have hcl_real : ClusterPt ⟪u - q, w - q⟫_ℝ
        (map (fun n ↦ ⟪u - q, z n - q⟫_ℝ - 2 * ⟪z n - w, w - q⟫_ℝ) atTop) := by
      have hmap := hcl.tendsto_comp (hφ_cont.tendsto _)
      have hval : φ (toWeakSpace ℝ H w) = ⟪u - q, w - q⟫_ℝ := by
        rw [hφ_apply, sub_self, inner_zero_left, mul_zero, sub_zero]
      rw [hval] at hmap
      simpa only [MapClusterPt, Function.comp_def, hφ_apply] using hmap
    have hev_bd : ∀ᶠ n in atTop,
        ⟪u - q, z n - q⟫_ℝ - 2 * ⟪z n - w, w - q⟫_ℝ ∈ Set.Ici (‖w - q‖ ^ 2) :=
      Eventually.of_forall fun n ↦ hnorm_w_bd n
    have hmem_Ici : ⟪u - q, w - q⟫_ℝ ∈ Set.Ici (‖w - q‖ ^ 2) :=
      (isClosed_Ici (a := ‖w - q‖ ^ 2)).closure_eq ▸
        mem_closure_iff_clusterPt.mpr (hcl_real.mono (le_principal_iff.mpr hev_bd))
    have hsq0 : ‖w - q‖ ^ 2 ≤ 0 := by linarith [Set.mem_Ici.mp hmem_Ici, hq_normal w hw_zero]
    have hweq : w = q :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
    rw [hweq]
  have hinner_zero : Tendsto (fun n ↦ ⟪u - q, z n - q⟫_ℝ) atTop (𝓝 0) := by
    have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (u - q))
    have hsub := h0.sub (tendsto_const_nhds (x := ⟪u - q, q⟫_ℝ))
    simp only [innerSL_apply_apply, sub_self] at hsub
    exact hsub.congr fun n ↦ (inner_sub_right (u - q) (z n) q).symm
  have hsq : Tendsto (fun n ↦ ‖z n - q‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hvar hinner_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end BrowderMetastability

end Papers.arxiv_2001_10040
