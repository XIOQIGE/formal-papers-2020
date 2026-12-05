module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Dahan Kassim, Nasser Eddine Tatar,
   "Convergence of solutions of fractional differential equations to power-type functions",
   arXiv:2011.09562, https://arxiv.org/abs/2011.09562. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09562.Preliminaries
public import Papers.arxiv_2011_09562.Inequalities

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotic Behavior for Non-Fractional Source Terms (`arXiv:2011.09562v1`, Section 4)

Formalizes Section 4 of Kassim and Tatar (`arXiv:2011.09562v1`) on the large-time power-type
asymptotics of solutions to Caputo fractional differential equations with source terms free of
fractional derivatives:

1. **Weighted Caputo space $C_{1 - \alpha}^{\alpha, 1}[0, \infty)$**:
   - `MemWeightedCaputoSpace`, `memWeightedCaputoSpace_def`, `memWeightedCaputoSpace_iff`:
     locally absolutely continuous functions $x$ on $[0, \infty)$ whose Caputo fractional
     derivative ${}^C D_{0^+}^\alpha x$ admits a continuous extension at $0^+$ belonging to
     $C_{1 - \alpha}^1[0, \infty)$.
2. **Initial value problem and Volterra integral representation**:
   - `IsNonFractionalCaputoIVP`, `isNonFractionalCaputoIVP_def`, `isNonFractionalCaputoIVP_iff`,
     `IsNonFractionalCaputoIVP.memWeightedCaputoSpace`: the initial value problem
     $({}^C D_{0^+}^\alpha x)'(\tau) = f(\tau, x(\tau))$ ($\tau > 0$), $x(0) = b_1$,
     $\lim_{\tau \to 0^+} ({}^C D_{0^+}^\alpha x)(\tau) = b_2$
     in $C_{1 - \alpha}^{\alpha, 1}[0, \infty)$.
   - `isNonFractionalCaputoIVP_volterra_eq`: equivalence with the Volterra representations
     $({}^C D_{0^+}^\alpha x)(\tau) = b_2 + \int_0^\tau f(s, x(s))\,\mathrm{d}s$
     for $\tau > 0$ and $x(\tau) = b_1 + \frac{b_2}{\Gamma(\alpha + 1)} \tau^\alpha +
     (I_{0^+}^{\alpha + 1} f(\cdot, x(\cdot)))(\tau)$ for $\tau \ge 0$.
3. **Structural hypotheses `(C1)` and `(C2)`**:
   - `CondC1`, `condC1_def`, `condC1_iff`, `CondC1.of_continuousOn`: joint continuity of $f$ on
     $[0, \infty) \times \mathbb{R}$ and mapping into $C_{1 - \alpha}[0, \infty)$ along
     $AC[0, \infty)$, together with the automatic reduction for $0 < \alpha < 1$.
   - `CondC2`, `condC2_def`, `condC2_iff`: sublinear $\Phi$-type growth bound
     $|f(\tau, u)| \le \varphi(|u|) P(\tau)$ with $s \mapsto s^\alpha P(s) \in L^1((1, \infty))$.
4. **Asymptotic convergence theorem**:
   - `tendsto_div_rpow_of_nonFractionalCaputoIVP_eq` and
     `tendsto_div_rpow_of_nonFractionalCaputoIVP`: global Bihari growth bound, $L^1((0, \infty))$
     integrability of $\tau \mapsto f(\tau, x(\tau))$, convergence of
     $({}^C D_{0^+}^\alpha x)(\tau)$, and the asymptotic limit
     $\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} =
     \frac{1}{\Gamma(1 + \alpha)} \bigl(b_2 + \int_0^\infty f(s, x(s))\,\mathrm{d}s\bigr)$.
5. **Power-law exponential example and explicit non-vacuity witness**:
   - `nonFractionalPowerSource`, `nonFractionalPowerSource_def`,
     `condC1_nonFractionalPowerSource`, `condC2_nonFractionalPowerSource`,
     `tendsto_div_rpow_of_nonFractionalPowerSourceIVP`: application to
     $f(\tau, u) = e^{-\tau} u^r$ for $0 < \alpha < 1$ and $0 < r \le 1$.
   - `exists_nonTrivial_nonFractionalCaputoIVP_solution`: explicit non-degenerate witness with
     $\alpha = 1 / 2$, $b_1 = 1$, $b_2 = 1$, $f(\tau, u) = e^{-\tau}$, and nonzero asymptotic
     limit $2 / \Gamma(3 / 2) \ne 0$.

## Main declarations

- `Papers.«arxiv-2011.09562».MemWeightedCaputoSpace`,
  `Papers.«arxiv-2011.09562».memWeightedCaputoSpace_def`,
  `Papers.«arxiv-2011.09562».memWeightedCaputoSpace_iff`.
- `Papers.«arxiv-2011.09562».IsNonFractionalCaputoIVP`,
  `Papers.«arxiv-2011.09562».isNonFractionalCaputoIVP_def`,
  `Papers.«arxiv-2011.09562».isNonFractionalCaputoIVP_iff`,
  `Papers.«arxiv-2011.09562».IsNonFractionalCaputoIVP.memWeightedCaputoSpace`,
  `Papers.«arxiv-2011.09562».isNonFractionalCaputoIVP_volterra_eq`.
- `Papers.«arxiv-2011.09562».CondC1`, `Papers.«arxiv-2011.09562».condC1_def`,
  `Papers.«arxiv-2011.09562».condC1_iff`, `Papers.«arxiv-2011.09562».CondC1.of_continuousOn`.
- `Papers.«arxiv-2011.09562».CondC2`, `Papers.«arxiv-2011.09562».condC2_def`,
  `Papers.«arxiv-2011.09562».condC2_iff`.
- `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_nonFractionalCaputoIVP_eq`,
  `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_nonFractionalCaputoIVP`.
- `Papers.«arxiv-2011.09562».nonFractionalPowerSource`,
  `Papers.«arxiv-2011.09562».condC1_nonFractionalPowerSource`,
  `Papers.«arxiv-2011.09562».condC2_nonFractionalPowerSource`,
  `Papers.«arxiv-2011.09562».tendsto_div_rpow_of_nonFractionalPowerSourceIVP`.
- `Papers.«arxiv-2011.09562».exists_nonTrivial_nonFractionalCaputoIVP_solution`.

## Source correspondence

- `kassim.tex` (`\label{sec4}`, lines 520–683):
  - `\label{space of Caputo}`: `MemWeightedCaputoSpace`.
  - `\label{C1}`, `\label{C1.5}`: `IsNonFractionalCaputoIVP`.
  - `\label{C2}`, `\label{C4}`: `CondC1`, `CondC2`, `CondC1.of_continuousOn`.
  - `\label{cc}`, `\label{C6.6}`: `isNonFractionalCaputoIVP_volterra_eq`.
  - `\label{thm:4.1.1}`: `tendsto_div_rpow_of_nonFractionalCaputoIVP_eq`,
    `tendsto_div_rpow_of_nonFractionalCaputoIVP`.
  - `\label{exm:4.1.1}`, `\label{C21}`: `nonFractionalPowerSource`,
    `condC1_nonFractionalPowerSource`, `condC2_nonFractionalPowerSource`,
    `tendsto_div_rpow_of_nonFractionalPowerSourceIVP`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Weighted Caputo Space $C_{1 - \alpha}^{\alpha, 1}[0, \infty)$ -/

section WeightedCaputoSpace

/-- Ambient weighted Caputo space $C_{1 - \alpha}^{\alpha, 1}[0, \infty)$: locally absolutely
continuous functions $x$ on $[0, \infty)$ whose Caputo fractional derivative
${}^C D_{0^+}^\alpha x$ admits a continuous extension at $0^+$ belonging to
$C_{1 - \alpha}^1[0, \infty)$. -/
def MemWeightedCaputoSpace (α : ℝ) (x : ℝ → ℝ) : Prop :=
  LocallyAbsCont x ∧ ∃ b₂ : ℝ,
    MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂)

/-- Definitional unfolding of `MemWeightedCaputoSpace`. -/
theorem memWeightedCaputoSpace_def (α : ℝ) (x : ℝ → ℝ) :
    MemWeightedCaputoSpace α x =
      (LocallyAbsCont x ∧ ∃ b₂ : ℝ,
        MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂)) :=
  rfl

/-- Characterization of membership in `MemWeightedCaputoSpace`. -/
@[simp, grind =]
theorem memWeightedCaputoSpace_iff {α : ℝ} {x : ℝ → ℝ} :
    MemWeightedCaputoSpace α x ↔
      LocallyAbsCont x ∧ ∃ b₂ : ℝ,
        MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) :=
  Iff.rfl

end WeightedCaputoSpace

/-! ### 2. Initial Value Problem and Volterra Representation -/

section InitialValueProblem

/-- Caputo fractional initial value problem on $[0, \infty)$ with non-fractional source $f$:
$x \in AC[0, \infty)$, the continuous extension of ${}^C D_{0^+}^\alpha x$ taking value $b_2$ at
$0$ lies in $C_{1 - \alpha}^1[0, \infty)$, $({}^C D_{0^+}^\alpha x)'(\tau) = f(\tau, x(\tau))$
for all $\tau > 0$, and $x(0) = b_1$. -/
def IsNonFractionalCaputoIVP (α b₁ b₂ : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  LocallyAbsCont x ∧
    MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) ∧
    (∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ)) ∧
    x 0 = b₁

/-- Definitional unfolding of `IsNonFractionalCaputoIVP`. -/
theorem isNonFractionalCaputoIVP_def (α b₁ b₂ : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    IsNonFractionalCaputoIVP α b₁ b₂ f x =
      (LocallyAbsCont x ∧
        MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) ∧
        (∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ)) ∧
        x 0 = b₁) :=
  rfl

/-- Characterization of `IsNonFractionalCaputoIVP`. -/
@[simp, grind =]
theorem isNonFractionalCaputoIVP_iff {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} :
    IsNonFractionalCaputoIVP α b₁ b₂ f x ↔
      LocallyAbsCont x ∧
        MemWeightedContDiffHalfLine 1 (1 - α) (Function.update (caputoDeriv α 0 x) 0 b₂) ∧
        (∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ)) ∧
        x 0 = b₁ :=
  Iff.rfl

/-- Every solution of `IsNonFractionalCaputoIVP α b₁ b₂ f x` belongs to
`MemWeightedCaputoSpace α x`. -/
theorem IsNonFractionalCaputoIVP.memWeightedCaputoSpace
    {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsNonFractionalCaputoIVP α b₁ b₂ f x) :
    MemWeightedCaputoSpace α x :=
  ⟨hx.1, b₂, hx.2.1⟩

private lemma deriv_update_caputoDeriv_eq {α b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hderiv : ∀ τ > 0, deriv (caputoDeriv α 0 x) τ = f τ (x τ))
    {s : ℝ} (hs : 0 < s) :
    deriv (Function.update (caputoDeriv α 0 x) 0 b₂) s = f s (x s) := by
  have hev : Function.update (caputoDeriv α 0 x) 0 b₂ =ᶠ[𝓝 s] caputoDeriv α 0 x :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun _ ht ↦
      Function.update_of_ne (ne_of_gt ht) b₂ (caputoDeriv α 0 x)
  rw [hev.deriv_eq, hderiv s hs]

/-- Equivalent integral and Volterra representations of a solution $x$ to
`IsNonFractionalCaputoIVP α b₁ b₂ f x` for $0 < \alpha < 1$:
1. $({}^C D_{0^+}^\alpha x)(\tau) = b_2 + \int_0^\tau f(s, x(s))\,\mathrm{d}s$ for all
   $\tau > 0$;
2. $x(\tau) = b_1 + \frac{b_2}{\Gamma(\alpha + 1)} \tau^\alpha +
   (I_{0^+}^{\alpha + 1} f(\cdot, x(\cdot)))(\tau)$ for all $\tau \ge 0$. -/
theorem isNonFractionalCaputoIVP_volterra_eq
    {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : IsNonFractionalCaputoIVP α b₁ b₂ f x) :
    (∀ τ > 0, caputoDeriv α 0 x τ = b₂ + ∫ s in (0 : ℝ)..τ, f s (x s)) ∧
    (∀ τ ≥ 0, x τ = b₁ + (b₂ / Real.Gamma (α + 1)) * τ ^ α +
      riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ) := by
  let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 b₂
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨hg_cont, hg_diff, hg'_mem⟩ := memWeightedContDiffOn_one_iff.mp (hx.2.1 τ hτ)
    have hg'_int : IntervalIntegrable (deriv g) volume 0 τ :=
      hg'_mem.intervalIntegrable (by linarith) (right_mem_Icc.mpr hτ.le)
    have hftc : (∫ s in (0 : ℝ)..τ, deriv g s) = g τ - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hg_cont
        (fun s hs ↦ (hg_diff s hs).hasDerivAt) hg'_int
    have hae : ∀ᵐ s, s ∈ Ι 0 τ → deriv g s = f s (x s) := by
      rw [uIoc_of_le hτ.le]
      exact Eventually.of_forall fun s hs ↦ deriv_update_caputoDeriv_eq hx.2.2.1 hs.1
    have hint_eq : (∫ s in (0 : ℝ)..τ, deriv g s) = ∫ s in (0 : ℝ)..τ, f s (x s) :=
      intervalIntegral.integral_congr_ae hae
    have hgτ : g τ = caputoDeriv α 0 x τ :=
      Function.update_of_ne hτ.ne' b₂ (caputoDeriv α 0 x)
    have hg0 : g 0 = b₂ := Function.update_self 0 b₂ (caputoDeriv α 0 x)
    linarith
  · rcases hτ.eq_or_lt with rfl | hτ_pos
    · simp [hx.2.2.2, Real.zero_rpow hα0.ne']
    · have hboot := (riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn
        hα0 hα1 hτ_pos (hx.1 τ hτ_pos) (hx.2.1 τ hτ_pos)
        (fun t ht ↦ (Function.update_of_ne ht.1.ne' b₂ (caputoDeriv α 0 x)).symm)).1
        τ (right_mem_Icc.mpr hτ_pos.le)
      have hrl_eq : riemannLiouvilleIntegral (α + 1) 0 (deriv g) τ =
          riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ :=
        riemannLiouvilleIntegral_congr fun s hs ↦ deriv_update_caputoDeriv_eq hx.2.2.1 hs.1
      rw [hboot, hx.2.2.2, Function.update_self, sub_zero, hrl_eq]
      ring

end InitialValueProblem

/-! ### 3. Structural Hypotheses `(C1)` and `(C2)` -/

section Hypotheses

/-- Structural hypothesis `(C1)`: $f$ is jointly continuous on $[0, \infty) \times \mathbb{R}$ and
maps every $x \in AC[0, \infty)$ to
$\tau \mapsto f(\tau, x(\tau)) \in C_{1 - \alpha}[0, \infty)$. -/
def CondC1 (α : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
    ∀ x : ℝ → ℝ, LocallyAbsCont x → MemWeightedContinuousHalfLine (1 - α) (fun τ ↦ f τ (x τ))

/-- Definitional unfolding of `CondC1`. -/
theorem condC1_def (α : ℝ) (f : ℝ → ℝ → ℝ) :
    CondC1 α f = (ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
      ∀ x : ℝ → ℝ, LocallyAbsCont x → MemWeightedContinuousHalfLine (1 - α) (fun τ ↦ f τ (x τ))) :=
  rfl

/-- Characterization of `CondC1`. -/
@[simp, grind =]
theorem condC1_iff {α : ℝ} {f : ℝ → ℝ → ℝ} :
    CondC1 α f ↔ ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
      ∀ x : ℝ → ℝ, LocallyAbsCont x → MemWeightedContinuousHalfLine (1 - α) (fun τ ↦ f τ (x τ)) :=
  Iff.rfl

private lemma condC1_of_continuousOn_of_le_one {α : ℝ} {f : ℝ → ℝ → ℝ}
    (hα1 : α ≤ 1) (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)) :
    CondC1 α f := by
  refine ⟨hf, fun x hx b _ ↦ ?_⟩
  have hcomp : ContinuousOn (fun τ ↦ f τ (x τ)) (Ici 0) :=
    hf.comp (continuousOn_id.prodMk hx.continuousOn_Ici) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  exact MemWeightedContinuousOn.of_continuousOn (sub_nonneg.mpr hα1)
    (hcomp.mono Icc_subset_Ici_self)

/-- Joint continuity on $[0, \infty) \times \mathbb{R}$ automatically implies `CondC1 α f` when
$0 < \alpha < 1$. -/
theorem CondC1.of_continuousOn {α : ℝ} {f : ℝ → ℝ → ℝ}
    (_hα0 : 0 < α) (hα1 : α < 1)
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)) :
    CondC1 α f :=
  condC1_of_continuousOn_of_le_one hα1.le hf

/-- Structural hypothesis `(C2)`: there exist continuous nonnegative $P$ on $[0, \infty)$ with
$s \mapsto s^\alpha P(s) \in L^1((1, \infty))$ and $\varphi \in \Phi$ such that
$|f(\tau, u)| \le \varphi(|u|) P(\tau)$ for all $\tau \ge 0$ and $u \in \mathbb{R}$. -/
def CondC2 (α : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ P φ : ℝ → ℝ,
    ContinuousOn P (Ici 0) ∧
    (∀ τ ≥ 0, 0 ≤ P τ) ∧
    IntegrableOn (fun s : ℝ ↦ s ^ α * P s) (Ioi 1) ∧
    InClassPhi φ ∧
    ∀ τ ≥ 0, ∀ u : ℝ, |f τ u| ≤ φ |u| * P τ

/-- Definitional unfolding of `CondC2`. -/
theorem condC2_def (α : ℝ) (f : ℝ → ℝ → ℝ) :
    CondC2 α f =
      (∃ P φ : ℝ → ℝ,
        ContinuousOn P (Ici 0) ∧
        (∀ τ ≥ 0, 0 ≤ P τ) ∧
        IntegrableOn (fun s : ℝ ↦ s ^ α * P s) (Ioi 1) ∧
        InClassPhi φ ∧
        ∀ τ ≥ 0, ∀ u : ℝ, |f τ u| ≤ φ |u| * P τ) :=
  rfl

/-- Characterization of `CondC2`. -/
@[simp, grind =]
theorem condC2_iff {α : ℝ} {f : ℝ → ℝ → ℝ} :
    CondC2 α f ↔
      ∃ P φ : ℝ → ℝ,
        ContinuousOn P (Ici 0) ∧
        (∀ τ ≥ 0, 0 ≤ P τ) ∧
        IntegrableOn (fun s : ℝ ↦ s ^ α * P s) (Ioi 1) ∧
        InClassPhi φ ∧
        ∀ τ ≥ 0, ∀ u : ℝ, |f τ u| ≤ φ |u| * P τ :=
  Iff.rfl

end Hypotheses

/-! ### 4. Main Asymptotic Convergence Theorem -/

section MainAsymptoticTheorem

private lemma mem_image_bihariPrimitive_of_le_aux {φ : ℝ → ℝ} (hφ : InClassPhi φ)
    {a y : ℝ} (ha : 0 < a) (hay : ODE.bihariPrimitive φ 1 a ≤ y) :
    y ∈ (ODE.bihariPrimitive φ 1) '' Ioi 0 := by
  obtain ⟨R, haR, hyR⟩ :=
    ((eventually_ge_atTop a).and ((hφ.tendsto_bihariPrimitive_atTop zero_lt_one).eventually_ge_atTop
      y)).exists
  obtain ⟨M, hM, rfl⟩ := intermediate_value_Icc haR
    (fun r hr ↦ (ODE.hasDerivAt_bihariPrimitive zero_lt_one (ha.trans_le hr.1)
      (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1).continuousAt.continuousWithinAt)
    ⟨hay, hyR⟩
  exact ⟨M, ha.trans_le hM.1, rfl⟩

private lemma abs_nonFractionalCaputoIVP_le_bihari
    {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {P φ x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hx : IsNonFractionalCaputoIVP α b₁ b₂ f x)
    (_hf_cont : ContinuousOn (fun s ↦ f s (x s)) (Ici 0))
    (hP_cont : ContinuousOn P (Ici 0)) (hP_nn : ∀ τ ≥ 0, 0 ≤ P τ)
    (hP_int : IntegrableOn (fun s : ℝ ↦ s ^ α * P s) (Ioi 1))
    (hφ : InClassPhi φ)
    (hf_bd : ∀ τ ≥ 0, ∀ u : ℝ, |f τ u| ≤ φ |u| * P τ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ τ ≥ 1, |x τ| ≤ τ ^ α * C₂ := by
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hvol2 := (isNonFractionalCaputoIVP_volterra_eq hα0 hα1 hx).2
  let z : ℝ → ℝ := fun τ ↦ |x τ|
  have hz_cont : ContinuousOn z (Ici 0) := hx.1.continuousOn_Ici.abs
  have hz_nn : ∀ τ ≥ 0, 0 ≤ z τ := fun τ _ ↦ abs_nonneg _
  let c₁ : ℝ := |b₁| + 1
  let c₂ : ℝ := |b₂| / Real.Gamma (α + 1)
  let c₃ : ℝ := 1 / Real.Gamma (α + 1)
  have hc12 : 0 < |c₁| + |c₂| := by
    have hc1_pos : 0 < |c₁| := by dsimp [c₁]; positivity
    linarith [abs_nonneg c₂]
  have hle : ∀ τ ≥ 0,
      z τ ≤ c₁ + c₂ * τ ^ α + c₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, P s * φ (z s) := by
    intro τ hτ
    have hτ_pow_nn : 0 ≤ τ ^ α := Real.rpow_nonneg hτ α
    have hrl_bd : |riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ| ≤
        c₃ * τ ^ α * ∫ s in (0 : ℝ)..τ, P s * φ (z s) := by
      rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ, smul_eq_mul,
        add_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr hGα1)]
      have hint_dom : IntervalIntegrable (fun s ↦ τ ^ α * (P s * φ (z s))) volume 0 τ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hτ]
        exact continuousOn_const.mul ((hP_cont.mono Icc_subset_Ici_self).mul
          (hφ.1.comp (hz_cont.mono Icc_subset_Ici_self) fun s hs ↦ hz_nn s hs.1))
      have hint_norm : ‖∫ s in (0 : ℝ)..τ, (τ - s) ^ α * f s (x s)‖ ≤
          ∫ s in (0 : ℝ)..τ, τ ^ α * (P s * φ (z s)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hτ (Eventually.of_forall fun s hs ↦ ?_)
          hint_dom
        have hτs_nn : 0 ≤ τ - s := sub_nonneg.mpr hs.2
        have hpow_le : (τ - s) ^ α ≤ τ ^ α :=
          Real.rpow_le_rpow hτs_nn (sub_le_self τ hs.1.le) hα0.le
        have hf_le : |f s (x s)| ≤ P s * φ (z s) := by
          simpa [z, mul_comm] using hf_bd s hs.1.le (x s)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hτs_nn α)]
        exact mul_le_mul hpow_le hf_le (abs_nonneg _) hτ_pow_nn
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint_norm
      have hmul := mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hGα1.le)
      rw [← mul_assoc] at hmul
      simp_rw [smul_eq_mul]
      dsimp [c₃]
      rw [one_div]
      exact hmul
    have htri : z τ ≤ |b₁| + |(b₂ / Real.Gamma (α + 1)) * τ ^ α| +
        |riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ| := by
      dsimp [z]
      rw [hvol2 τ hτ]
      calc |b₁ + (b₂ / Real.Gamma (α + 1)) * τ ^ α +
              riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ|
          ≤ |b₁ + (b₂ / Real.Gamma (α + 1)) * τ ^ α| +
              |riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ| :=
            abs_add_le _ _
        _ ≤ (|b₁| + |(b₂ / Real.Gamma (α + 1)) * τ ^ α|) +
              |riemannLiouvilleIntegral (α + 1) 0 (fun s ↦ f s (x s)) τ| :=
            add_le_add (abs_add_le _ _) le_rfl
    have hterm2 : |(b₂ / Real.Gamma (α + 1)) * τ ^ α| = c₂ * τ ^ α := by
      rw [abs_mul, abs_div, abs_of_pos hGα1, abs_of_nonneg hτ_pow_nn]
    have hterm1 : |b₁| ≤ c₁ := le_add_of_nonneg_right zero_le_one
    linarith
  have hbihari := (bihari_rpow_growth_bound hP_cont hP_nn hz_cont hz_nn hφ hα0.le zero_lt_one
    hc12 hle).2
  let M₀ : ℝ := ODE.bihariInv φ 1
    (ODE.bihariPrimitive φ 1 (|c₁| + |c₂|) + c₃ * ∫ s in (0 : ℝ)..1, P s)
  let A : ℝ := |c₁| + |c₂| + c₃ * φ M₀ * ∫ s in (0 : ℝ)..1, P s
  let C₂ : ℝ := ODE.bihariInv φ 1
    (ODE.bihariPrimitive φ 1 A + c₃ * ∫ s in Ioi (1 : ℝ), s ^ α * P s)
  have hc3_nn : 0 ≤ c₃ := div_nonneg zero_le_one hGα1.le
  have hI01_nn : 0 ≤ ∫ s in (0 : ℝ)..1, P s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hP_nn s hs.1
  have hy0_mem : ODE.bihariPrimitive φ 1 (|c₁| + |c₂|) + c₃ * ∫ s in (0 : ℝ)..1, P s ∈
      (ODE.bihariPrimitive φ 1) '' Ioi 0 :=
    mem_image_bihariPrimitive_of_le_aux hφ hc12 (le_add_of_nonneg_right (mul_nonneg hc3_nn hI01_nn))
  have hM₀_pos : 0 < M₀ := ODE.bihariInv_pos hy0_mem
  have hA_pos : 0 < A := by
    have hterm : 0 ≤ c₃ * φ M₀ * ∫ s in (0 : ℝ)..1, P s :=
      mul_nonneg (mul_nonneg hc3_nn (hφ.nonneg hM₀_pos.le)) hI01_nn
    linarith
  have hI1_inf_nn : 0 ≤ ∫ s in Ioi (1 : ℝ), s ^ α * P s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs.le) _)
        (hP_nn s (zero_le_one.trans hs.le))
  have hy2_mem : ODE.bihariPrimitive φ 1 A + c₃ * ∫ s in Ioi (1 : ℝ), s ^ α * P s ∈
      (ODE.bihariPrimitive φ 1) '' Ioi 0 :=
    mem_image_bihariPrimitive_of_le_aux hφ hA_pos
      (le_add_of_nonneg_right (mul_nonneg hc3_nn hI1_inf_nn))
  refine ⟨C₂, (ODE.bihariInv_pos hy2_mem).le, fun τ hτ1 ↦ ?_⟩
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
  have hI1τ_nn : 0 ≤ ∫ s in (1 : ℝ)..τ, s ^ α * P s :=
    intervalIntegral.integral_nonneg hτ1 fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs.1) _) (hP_nn s (zero_le_one.trans hs.1))
  have hy1_mem : ODE.bihariPrimitive φ 1 A + c₃ * ∫ s in (1 : ℝ)..τ, s ^ α * P s ∈
      (ODE.bihariPrimitive φ 1) '' Ioi 0 :=
    mem_image_bihariPrimitive_of_le_aux hφ hA_pos
      (le_add_of_nonneg_right (mul_nonneg hc3_nn hI1τ_nn))
  have hI_mono : (∫ s in (1 : ℝ)..τ, s ^ α * P s) ≤ ∫ s in Ioi (1 : ℝ), s ^ α * P s := by
    rw [intervalIntegral.integral_of_le hτ1]
    exact setIntegral_mono_set hP_int (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs.le) _)
        (hP_nn s (zero_le_one.trans hs.le))) Ioc_subset_Ioi_self.eventuallySubset
  have hy12 : ODE.bihariPrimitive φ 1 A + c₃ * ∫ s in (1 : ℝ)..τ, s ^ α * P s ≤
      ODE.bihariPrimitive φ 1 A + c₃ * ∫ s in Ioi (1 : ℝ), s ^ α * P s :=
    add_le_add_right (mul_le_mul_of_nonneg_left hI_mono hc3_nn) _
  have hinv_le := ODE.bihariInv_monoOn zero_lt_one (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1
    hy1_mem hy2_mem hy12
  have hbound_τ := hbihari τ hτ1
  have hc3_eq : |c₃| = c₃ := abs_of_nonneg hc3_nn
  rw [hc3_eq] at hbound_τ
  exact hbound_τ.trans (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hτ_pos.le α))

private lemma integrableOn_comp_of_nonFractionalCaputoIVP
    {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hc1 : CondC1 α f) (hc2 : CondC2 α f)
    (hx : IsNonFractionalCaputoIVP α b₁ b₂ f x) :
    IntegrableOn (fun s ↦ f s (x s)) (Ioi 0) := by
  obtain ⟨P, φ, hP_cont, hP_nn, hP_int, hφ, hf_bd⟩ := hc2
  have hf_cont : ContinuousOn (fun s ↦ f s (x s)) (Ici 0) :=
    hc1.1.comp (continuousOn_id.prodMk hx.1.continuousOn_Ici) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  obtain ⟨C₂, hC₂_nn, hx_bd⟩ := abs_nonFractionalCaputoIVP_le_bihari
    hα0 hα1 hx hf_cont hP_cont hP_nn hP_int hφ hf_bd
  have hf_meas : AEStronglyMeasurable (fun s ↦ f s (x s)) (volume.restrict (Ioi 0)) :=
    (hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hpiece1 : IntegrableOn (fun s ↦ f s (x s)) (Ioc 0 1) :=
    (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpiece2 : IntegrableOn (fun s ↦ f s (x s)) (Ioi 1) := by
    refine (hP_int.const_mul (φ C₂)).mono'
      (hf_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 ≤ s := zero_le_one.trans hs.le
    rw [Real.norm_eq_abs]
    have h1 : |f s (x s)| ≤ φ |x s| * P s := hf_bd s hs0 (x s)
    have h2 : φ |x s| ≤ φ (s ^ α * C₂) :=
      hφ.2.1 (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hs0 _) hC₂_nn) (hx_bd s hs.le)
    have h3 : φ (s ^ α * C₂) ≤ s ^ α * φ C₂ :=
      hφ.mul_le hC₂_nn (Real.one_le_rpow hs.le hα0.le)
    calc |f s (x s)|
        ≤ φ |x s| * P s := h1
      _ ≤ (s ^ α * φ C₂) * P s :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (hP_nn s hs0)
      _ = φ C₂ * (s ^ α * P s) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hpiece1.union hpiece2

/-- Main asymptotic theorem with explicit limit value: for $0 < \alpha < 1$, if $f$ satisfies
`(C1)` and `(C2)` and $x$ solves `IsNonFractionalCaputoIVP α b₁ b₂ f x`, then
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} =
\frac{b_2 + \int_{(0, \infty)} f(s, x(s))\,\mathrm{d}s}{\Gamma(1 + \alpha)}$. -/
theorem tendsto_div_rpow_of_nonFractionalCaputoIVP_eq
    {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hc1 : CondC1 α f) (hc2 : CondC2 α f)
    (hx : IsNonFractionalCaputoIVP α b₁ b₂ f x) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop
      (𝓝 ((b₂ + ∫ s in Ioi 0, f s (x s)) / Real.Gamma (1 + α))) := by
  have hf_int : IntegrableOn (fun s ↦ f s (x s)) (Ioi 0) :=
    integrableOn_comp_of_nonFractionalCaputoIVP hα0 hα1 hc1 hc2 hx
  have hvol1 := (isNonFractionalCaputoIVP_volterra_eq hα0 hα1 hx).1
  have hlim_int : Tendsto (fun τ : ℝ ↦ b₂ + ∫ s in (0 : ℝ)..τ, f s (x s)) atTop
      (𝓝 (b₂ + ∫ s in Ioi 0, f s (x s))) :=
    tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id)
  have hlim_cap : Tendsto (caputoDeriv α 0 x) atTop
      (𝓝 (b₂ + ∫ s in Ioi 0, f s (x s))) :=
    hlim_int.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ (hvol1 τ hτ).symm)
  have hcap_w : ∀ b > 0, MemWeightedContinuousOn (1 - α) 0 b (caputoDeriv α 0 x) := by
    intro b hb
    have hg_cont : ContinuousOn (Function.update (caputoDeriv α 0 x) 0 b₂) (Icc 0 b) :=
      (memWeightedContDiffOn_one_iff.mp (hx.2.1 b hb)).1
    exact (MemWeightedContinuousOn.of_continuousOn (sub_nonneg.mpr hα1.le) hg_cont).congr
      fun t ht ↦ Function.update_of_ne ht.1.ne' b₂ (caputoDeriv α 0 x)
  exact MeasureTheory.tendsto_div_rpow_of_tendsto_caputoDeriv
    hα0 hα1 (sub_nonneg.mpr hα1.le) (sub_lt_self 1 hα0) hx.1 hcap_w hlim_cap

/-- Main asymptotic theorem: for $0 < \alpha < 1$, if $f$ satisfies `(C1)` and `(C2)` and $x$
solves `IsNonFractionalCaputoIVP α b₁ b₂ f x`, then there exists $a \in \mathbb{R}$ such that
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} = a$. -/
theorem tendsto_div_rpow_of_nonFractionalCaputoIVP
    {α b₁ b₂ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hc1 : CondC1 α f) (hc2 : CondC2 α f)
    (hx : IsNonFractionalCaputoIVP α b₁ b₂ f x) :
    ∃ a : ℝ, Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 a) :=
  ⟨_, tendsto_div_rpow_of_nonFractionalCaputoIVP_eq hα0 hα1 hc1 hc2 hx⟩

end MainAsymptoticTheorem

/-! ### 5. Power-Law Exponential Source Example -/

section PowerSourceExample

/-- Power-law exponential source term $f(\tau, u) = e^{-\tau} u^r$. -/
noncomputable def nonFractionalPowerSource (r τ u : ℝ) : ℝ :=
  Real.exp (-τ) * u ^ r

/-- Definitional unfolding of `nonFractionalPowerSource`. -/
theorem nonFractionalPowerSource_def (r τ u : ℝ) :
    nonFractionalPowerSource r τ u = Real.exp (-τ) * u ^ r :=
  rfl

/-- For $0 < \alpha \le 1$ and $0 < r \le 1$, `nonFractionalPowerSource r` satisfies `(C1)`. -/
theorem condC1_nonFractionalPowerSource {α r : ℝ}
    (_hα0 : 0 < α) (hα1 : α ≤ 1) (hr0 : 0 < r) (_hr1 : r ≤ 1) :
    CondC1 α (nonFractionalPowerSource r) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.1) * p.2 ^ r) :=
    (continuous_neg.rexp.comp continuous_fst).mul
      ((Real.continuous_rpow_const hr0.le).comp continuous_snd)
  exact condC1_of_continuousOn_of_le_one hα1 hcont.continuousOn

/-- For $0 < \alpha \le 1$ and $0 < r \le 1$, `nonFractionalPowerSource r` satisfies `(C2)` with
$P(\tau) = e^{-\tau}$ and $\varphi(w) = w^r$. -/
theorem condC2_nonFractionalPowerSource {α r : ℝ}
    (hα0 : 0 < α) (_hα1 : α ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    CondC2 α (nonFractionalPowerSource r) := by
  refine ⟨fun τ ↦ Real.exp (-τ), fun w ↦ w ^ r,
    continuous_neg.rexp.continuousOn, fun τ _ ↦ (Real.exp_pos (-τ)).le, ?_,
    inClassPhi_rpow hr0 hr1, fun τ _ u ↦ ?_⟩
  · refine (Real.GammaIntegral_convergent (by linarith : 0 < α + 1)).mono_set
      (Ioi_subset_Ioi zero_le_one) |>.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, mul_comm]
  · dsimp only [nonFractionalPowerSource]
    rw [abs_mul, abs_of_pos (Real.exp_pos (-τ)), mul_comm (Real.exp (-τ))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-τ)).le
    rw [Real.rpow_def]
    exact (Complex.abs_re_le_norm _).trans_eq (by simp)

/-- Every solution $x$ of `IsNonFractionalCaputoIVP α b₁ b₂ (nonFractionalPowerSource r) x` with
$0 < \alpha < 1$ and $0 < r \le 1$ converges asymptotically to a power-type function: there exists
$a \in \mathbb{R}$ such that $\lim_{\tau \to \infty} x(\tau) / \tau^\alpha = a$. -/
theorem tendsto_div_rpow_of_nonFractionalPowerSourceIVP
    {α r b₁ b₂ : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hx : IsNonFractionalCaputoIVP α b₁ b₂ (nonFractionalPowerSource r) x) :
    ∃ a : ℝ, Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 a) :=
  tendsto_div_rpow_of_nonFractionalCaputoIVP hα0 hα1
    (condC1_nonFractionalPowerSource hα0 hα1.le hr0 hr1)
    (condC2_nonFractionalPowerSource hα0 hα1.le hr0 hr1)
    hx

end PowerSourceExample

/-! ### 6. Explicit Non-Vacuity Witness -/

section NonVacuityWitness

private lemma gamma_three_halves_eq :
    Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
  have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  norm_num at h ⊢
  exact h

private lemma integral_rpow_neg_half_eq {τ : ℝ} (_hτ : 0 ≤ τ) :
    (∫ v in (0 : ℝ)..τ, (1 / Real.Gamma (1 / 2)) * v ^ (-1 / 2 : ℝ)) =
      (1 / Real.Gamma (3 / 2)) * τ ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, gamma_three_halves_eq]
  have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG]

/-- Explicit non-degenerate witness for `IsNonFractionalCaputoIVP` with $\alpha = 1 / 2$,
$b_1 = 1$, $b_2 = 1$, and $f(\tau, u) = e^{-\tau}$: establishes joint consistency of `(C1)`,
`(C2)`, and `IsNonFractionalCaputoIVP` with nonzero initial data and nonzero asymptotic limit
$2 / \Gamma(3 / 2) \ne 0$. -/
theorem exists_nonTrivial_nonFractionalCaputoIVP_solution :
    ∃ (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ),
      CondC1 (1 / 2) f ∧
      CondC2 (1 / 2) f ∧
      IsNonFractionalCaputoIVP (1 / 2) 1 1 f x ∧
      (∀ τ > 0, caputoDeriv (1 / 2) 0 x τ = 2 - Real.exp (-τ)) ∧
      Tendsto (fun τ : ℝ ↦ x τ / τ ^ (1 / 2 : ℝ)) atTop (𝓝 ((2 : ℝ) / Real.Gamma (3 / 2))) ∧
      ((2 : ℝ) / Real.Gamma (3 / 2) ≠ 0) := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let f : ℝ → ℝ → ℝ := fun τ _ ↦ Real.exp (-τ)
  let x : ℝ → ℝ := fun τ ↦
    1 + (1 / Real.Gamma (3 / 2)) * τ ^ (1 / 2 : ℝ) + riemannLiouvilleIntegral (3 / 2) 0 h τ
  let H : ℝ → ℝ := riemannLiouvilleIntegral (1 / 2) 0 h
  let dx : ℝ → ℝ := fun v ↦ (1 / Real.Gamma (1 / 2)) * v ^ (-1 / 2 : ℝ) + H v
  have hc1 : CondC1 (1 / 2) f := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.1)) :=
      continuous_neg.rexp.comp continuous_fst
    exact CondC1.of_continuousOn (by norm_num) (by norm_num) hcont.continuousOn
  have hc2 : CondC2 (1 / 2) f := by
    refine ⟨fun τ ↦ Real.exp (-τ), fun _ ↦ 1,
      continuous_neg.rexp.continuousOn, fun τ _ ↦ (Real.exp_pos (-τ)).le, ?_,
      ⟨continuousOn_const, monotoneOn_const, fun _ _ ↦ zero_lt_one,
        fun _ _ v hv ↦ by rw [one_div, mul_one]; exact inv_le_one_of_one_le₀ hv⟩,
      fun τ _ _ ↦ ?_⟩
    · refine (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2 + 1)).mono_set
        (Ioi_subset_Ioi zero_le_one) |>.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, mul_comm]
    · simp [f, abs_of_pos (Real.exp_pos (-τ))]
  have hH_cont : ∀ b : ℝ, ContinuousOn H (Icc 0 b) := fun b ↦
    continuousOn_Icc_riemannLiouvilleIntegral_of_lt (by norm_num) (by norm_num) (by norm_num)
      (MemWeightedContinuousOn.of_continuousOn le_rfl continuous_neg.rexp.continuousOn)
  have hx_repr : ∀ τ ≥ 0,
      x τ = 1 + (1 / Real.Gamma (3 / 2)) * τ ^ (1 / 2 : ℝ) + ∫ v in (0 : ℝ)..τ, H v := by
    intro τ hτ
    have hprim := riemannLiouvilleIntegral_add_one_eq_primitive
      (by norm_num : (0 : ℝ) < 1 / 2) hτ (continuous_neg.rexp.intervalIntegrable 0 τ)
    norm_num at hprim
    dsimp only [x, H]
    rw [hprim]
  have hdx_int : ∀ b > 0, IntervalIntegrable dx volume 0 b := by
    intro b hb
    have h1 : IntervalIntegrable (fun v : ℝ ↦ (1 / Real.Gamma (1 / 2)) * v ^ (-1 / 2 : ℝ))
        volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
    have h2 : IntervalIntegrable H volume 0 b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hb.le]
      exact hH_cont b
    exact h1.add h2
  have hx_int_repr : ∀ τ ≥ 0, x τ = 1 + ∫ v in (0 : ℝ)..τ, dx v := by
    intro τ hτ
    have h1 : IntervalIntegrable (fun v : ℝ ↦ (1 / Real.Gamma (1 / 2)) * v ^ (-1 / 2 : ℝ))
        volume 0 τ :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
    have h2 : IntervalIntegrable H volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ]
      exact hH_cont τ
    dsimp only [dx]
    rw [intervalIntegral.integral_add h1 h2, integral_rpow_neg_half_eq hτ, hx_repr τ hτ, add_assoc]
  have hx_ac : LocallyAbsCont x := by
    intro b hb
    have hac_int : AbsolutelyContinuousOnInterval (fun τ ↦ ∫ v in (0 : ℝ)..τ, dx v) 0 b :=
      (hdx_int b hb).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 b :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_sum := hac_const.add hac_int
    refine hac_sum.congr ?_
    rw [uIcc_of_le hb.le]
    intro τ hτ
    exact (hx_int_repr τ hτ.1).symm
  have hx_deriv : ∀ v > 0, deriv x v = dx v := by
    intro v hv
    let F : ℝ → ℝ := fun t ↦
      1 + (1 / Real.Gamma (3 / 2)) * t ^ (1 / 2 : ℝ) + ∫ s in (0 : ℝ)..t, H s
    have hF_eq : x =ᶠ[𝓝 v] F := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
      exact hx_repr t (le_of_lt ht)
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 v := hasDerivAt_const v 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / Real.Gamma (3 / 2)) * t ^ (1 / 2 : ℝ))
        ((1 / Real.Gamma (1 / 2)) * v ^ (-1 / 2 : ℝ)) v := by
      have hp := ((hasDerivAt_id' v).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hv.ne')).const_mul
        (1 / Real.Gamma (3 / 2))
      refine hp.congr_deriv ?_
      rw [gamma_three_halves_eq]
      have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hexp : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
      rw [hexp]
      field_simp [hG]
    have hd3 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, H s) (H v) v := by
      have hH_int : IntervalIntegrable H volume 0 v := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hv.le]
        exact hH_cont v
      exact intervalIntegral.integral_hasDerivAt_right hH_int
        (((hH_cont (v + 1)).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo v ⟨hv, by linarith⟩)
        (((hH_cont (v + 1)).mono Ioo_subset_Icc_self).continuousAt
          (isOpen_Ioo.mem_nhds ⟨hv, by linarith⟩))
    have hdF : HasDerivAt F (dx v) v := by
      convert (hd1.add hd2).add hd3 using 1
      simp [dx]
    rw [hF_eq.deriv_eq, hdF.deriv]
  have hcap_eq : ∀ τ > 0, caputoDeriv (1 / 2) 0 x τ = 2 - Real.exp (-τ) := by
    intro τ hτ
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [caputoDeriv_def, h12]
    have hcongr : riemannLiouvilleIntegral (1 / 2) 0 (deriv x) τ =
        riemannLiouvilleIntegral (1 / 2) 0 dx τ :=
      riemannLiouvilleIntegral_congr fun v hv ↦ hx_deriv v hv.1
    rw [hcongr]
    let dx₁ : ℝ → ℝ := fun v ↦ (1 / Real.Gamma (1 / 2)) * v ^ ((1 / 2 : ℝ) - 1)
    have hdx_eq : dx = dx₁ + H := by
      ext v
      dsimp only [dx, dx₁, Pi.add_apply]
      norm_num
    rw [hdx_eq]
    have hint1 : RiemannLiouvilleIntegrable (1 / 2) 0 dx₁ τ := by
      have hm : MemWeightedContinuousOn (1 / 2) 0 τ dx₁ := by
        simpa [dx₁, smul_eq_mul, mul_comm] using
          memWeightedContinuousOn_sub_rpow_smul (μ := (1 / 2 : ℝ)) (δ := (1 / 2 : ℝ))
            (a := 0) (b := τ) (by norm_num) (1 / Real.Gamma (1 / 2))
      exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn
        (by norm_num) (by norm_num) hm (right_mem_Icc.mpr hτ.le)
    have hint2 : RiemannLiouvilleIntegrable (1 / 2) 0 H τ :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num) (hH_cont τ)
    rw [riemannLiouvilleIntegral_add hint1 hint2]
    have hval1 : riemannLiouvilleIntegral (1 / 2) 0 dx₁ τ = 1 := by
      have hsm : dx₁ = (1 / Real.Gamma (1 / 2)) • fun v : ℝ ↦ (v - 0) ^ ((1 / 2 : ℝ) - 1) := by
        ext v
        simp [dx₁, smul_eq_mul]
      rw [hsm, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
        rlIntegral_sub_rpow_eq (by norm_num) (by norm_num) hτ]
      norm_num
      have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      field_simp [hG]
    have hval2 : riemannLiouvilleIntegral (1 / 2) 0 H τ = 1 - Real.exp (-τ) := by
      have hsemi := rlIntegral_semigroup_of_memWeightedSpace (η := 0) (α := 1 / 2) (β := 1 / 2)
        (a := 0) (b := τ) le_rfl (by norm_num) (by norm_num) (by norm_num)
        (MemWeightedContinuousOn.of_continuousOn le_rfl continuous_neg.rexp.continuousOn)
        ⟨hτ, le_rfl⟩
      have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      dsimp only [H]
      rw [hsemi, hhalf, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := τ) (f := fun s : ℝ ↦ -Real.exp (-s)) (f' := h)
        (fun s _ ↦ by convert (hasDerivAt_neg s).exp.neg using 1; simp [h])
        (continuous_neg.rexp.intervalIntegrable 0 τ)
      dsimp only [h] at hftc ⊢
      rw [hftc, neg_zero, Real.exp_zero]
      ring
    rw [hval1, hval2]
    ring
  have hivp : IsNonFractionalCaputoIVP (1 / 2) 1 1 f x := by
    refine ⟨hx_ac, ?_, fun τ hτ ↦ ?_, ?_⟩
    · intro b _
      let g : ℝ → ℝ := Function.update (caputoDeriv (1 / 2) 0 x) 0 1
      let φ₀ : ℝ → ℝ := fun τ ↦ 2 - Real.exp (-τ)
      have hg_eq : EqOn g φ₀ (Icc 0 b) := by
        intro τ hτ
        rcases hτ.1.eq_or_lt with rfl | hτ_pos
        · simp only [g, φ₀, Function.update_self, neg_zero, Real.exp_zero]
          norm_num
        · dsimp only [g, φ₀]
          rw [Function.update_of_ne hτ_pos.ne', hcap_eq τ hτ_pos]
      have hg_ev : ∀ τ > 0, g =ᶠ[𝓝 τ] φ₀ := fun τ hτ ↦
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hτ) fun t ht ↦ by
          dsimp only [g, φ₀]
          rw [Function.update_of_ne (ne_of_gt ht), hcap_eq t ht]
      have hφ₀_deriv : ∀ τ : ℝ, HasDerivAt φ₀ (Real.exp (-τ)) τ := fun τ ↦ by
        convert (hasDerivAt_const τ 2).sub (hasDerivAt_neg τ).exp using 1
        simp
      rw [memWeightedContDiffOn_one_iff]
      refine ⟨(by fun_prop : Continuous φ₀).continuousOn.congr hg_eq, fun τ hτ ↦
        (hφ₀_deriv τ).differentiableAt.congr_of_eventuallyEq (hg_ev τ hτ.1), ?_⟩
      refine (MemWeightedContinuousOn.of_continuousOn (by norm_num)
        continuous_neg.rexp.continuousOn).congr fun τ hτ ↦ ?_
      dsimp only
      rw [(hg_ev τ hτ.1).deriv_eq, (hφ₀_deriv τ).deriv]
    · have hev : caputoDeriv (1 / 2) 0 x =ᶠ[𝓝 τ] fun t ↦ 2 - Real.exp (-t) :=
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hτ) fun t ht ↦ hcap_eq t ht
      have hderiv : HasDerivAt (fun t : ℝ ↦ 2 - Real.exp (-t)) (Real.exp (-τ)) τ := by
        convert (hasDerivAt_const τ 2).sub (hasDerivAt_neg τ).exp using 1
        simp
      rw [hev.deriv_eq, hderiv.deriv]
    · simp [x]
  have hlim := tendsto_div_rpow_of_nonFractionalCaputoIVP_eq
    (by norm_num) (by norm_num) hc1 hc2 hivp
  have hint_exp : (∫ s in Ioi (0 : ℝ), f s (x s)) = 1 := by
    simpa [f] using integral_exp_neg_Ioi_zero
  rw [hint_exp, show (1 : ℝ) + 1 = 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hlim
  exact ⟨f, x, hc1, hc2, hivp, hcap_eq, hlim,
    div_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne'⟩

end NonVacuityWitness

end Papers.arxiv_2011_09562
