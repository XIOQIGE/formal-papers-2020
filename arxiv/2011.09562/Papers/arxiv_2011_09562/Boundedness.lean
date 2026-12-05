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

/-!
# Boundedness of Solutions for Fractional Differential Equations (`arXiv:2011.09562v1`, Section 6)

Formalizes the main Section 6 (`\label{sec6}`, lines 876–1043) boundedness theory of Kassim and
Tatar (`arXiv:2011.09562v1`) under standard Lean axioms:

1. **Ambient regularity space $C^\alpha[0, \infty)$ and initial value problem**:
   - `MemCaputoContinuousHalfLine`, `memCaputoContinuousHalfLine_def`,
     `memCaputoContinuousHalfLine_iff`, `memCaputoContinuousHalfLine_rpow`: functions
     $x \in AC[0, \infty)$ whose Caputo derivative ${}^C \mathfrak{D}_{0^+}^\alpha x$ exists
     pointwise on $(0, \infty)$ and admits a continuous extension to $[0, \infty)$, together with
     the non-zero extension witness $t \mapsto t^\alpha$.
   - `caputoDeriv_lower_eq_of_memCaputoContinuousHalfLine`,
     `continuousOn_caputoDeriv_lower_of_memCaputoContinuousHalfLine`,
     `continuousOn_caputoDerivUnitOrder_lower_of_memCaputoContinuousHalfLine`: fractional
     integral representation ($0 < \beta < \alpha < 1$) and half-line continuity
     ($0 \le \beta < \alpha < 1$, where ${}^C \mathfrak{D}_{0^+}^0 x = x$) of lower-order Caputo
     derivatives for $x \in C^\alpha[0, \infty)$.
   - `IsBoundedCaputoIVP`, `isBoundedCaputoIVP_def`, `isBoundedCaputoIVP_iff`,
     `isBoundedCaputoIVP_x_eq`, `isBoundedCaputoIVP_caputoDeriv_lower_eq`: the Caputo initial
     value problem for $0 \le \beta < \alpha < 1$ (via `caputoDerivUnitOrder β 0 x`) and its
     equivalent Volterra integral representations.
2. **Continuity and growth conditions `(C5)` and `(C6)`**:
   - `CondC5`, `condC5_def`, `condC5_iff`: continuity of Nemytskii compositions
     $\tau \mapsto f(\tau, v(\tau), w(\tau))$ on $[0, \infty)$.
   - `CondC6`, `condC6_def`, `condC6_iff`: weighted sublinear-product growth bound
     $|f(\tau, u, v)| \le \tau^{1/q - \alpha} h(\tau) \varphi_1(|u|) \varphi_2(|v|)$ with
     $q > 1 / (\alpha - \beta)$ and $h \in L^q(0, \infty)$.
3. **A priori Hölder–Beta envelope lemma**:
   - `K_beta`, `K_beta_def`, `boundedEnvelopeConst`, `boundedEnvelopeConst_def`,
     `boundedEnvelope`, `boundedEnvelope_def`, `boundedCaputoIVP_envelope_without_C5`,
     `boundedCaputoIVP_envelope`: a priori envelope bound on
     $\max\{|x(\tau)|, |{}^C \mathfrak{D}_{0^+}^\beta x(\tau)|\}$ for $0 \le \beta < \alpha < 1$
     and $\tau \ge \tau_0 > 0$.
4. **Global boundedness theorem**:
   - `bounded_of_boundedCaputoIVP_without_C5`, `bounded_of_boundedCaputoIVP`: global boundedness of
     solutions and their $\beta$-order Caputo derivatives ($0 \le \beta < \alpha < 1$) under
     Bihari reciprocal divergence.

See `Papers/arxiv-2011.09562/PowerCosineExample.lean` for Example 6.3 (`\label{exsc3}`) and the
Section 6 non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2011.09562».MemCaputoContinuousHalfLine`,
  `Papers.«arxiv-2011.09562».memCaputoContinuousHalfLine_rpow`,
  `Papers.«arxiv-2011.09562».IsBoundedCaputoIVP`.
- `Papers.«arxiv-2011.09562».CondC5`, `Papers.«arxiv-2011.09562».CondC6`.
- `Papers.«arxiv-2011.09562».K_beta`, `Papers.«arxiv-2011.09562».boundedEnvelopeConst`,
  `Papers.«arxiv-2011.09562».boundedEnvelope`,
  `Papers.«arxiv-2011.09562».boundedCaputoIVP_envelope_without_C5`,
  `Papers.«arxiv-2011.09562».boundedCaputoIVP_envelope`.
- `Papers.«arxiv-2011.09562».bounded_of_boundedCaputoIVP_without_C5`,
  `Papers.«arxiv-2011.09562».bounded_of_boundedCaputoIVP`.

## Source correspondence

- `kassim.tex` (Section 6, `\label{sec6}`, lines 876–1043):
  - `\label{space decay C}`: `MemCaputoContinuousHalfLine`.
  - `\label{sc1}`: `IsBoundedCaputoIVP`.
  - `\label{sc2}`: `CondC5`, `CondC6`.
  - `\label{lem:esc}` (`\eqref{4.35}`–`\eqref{4.36}`): `boundedEnvelopeConst`, `boundedEnvelope`,
    `boundedCaputoIVP_envelope_without_C5`, `boundedCaputoIVP_envelope`.
  - `\label{thm:sc}`: `bounded_of_boundedCaputoIVP_without_C5`, `bounded_of_boundedCaputoIVP`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Ambient Space $C^\alpha[0, \infty)$ and Initial Value Problem -/

section AmbientAndIVP

/-- The space $C^\alpha[0, \infty)$ of locally absolutely continuous functions on $[0, \infty)$
whose Caputo fractional derivative of order $\alpha$ exists pointwise on $(0, \infty)$ and
admits a continuous extension to $[0, \infty)$ (explicitly guarding empty-interval totalization at
$\tau = 0$). -/
def MemCaputoContinuousHalfLine (α : ℝ) (x : ℝ → ℝ) : Prop :=
  LocallyAbsCont x ∧
    (∀ τ > 0, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) τ) ∧
    ∃ c₀ : ℝ, ContinuousOn (Function.update (caputoDeriv α 0 x) 0 c₀) (Ici 0)

/-- Definitional unfolding of `MemCaputoContinuousHalfLine`. -/
lemma memCaputoContinuousHalfLine_def (α : ℝ) (x : ℝ → ℝ) :
    MemCaputoContinuousHalfLine α x =
      (LocallyAbsCont x ∧
        (∀ τ > 0, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) τ) ∧
        ∃ c₀ : ℝ, ContinuousOn (Function.update (caputoDeriv α 0 x) 0 c₀) (Ici 0)) := rfl

/-- Characterization of membership in `MemCaputoContinuousHalfLine`. -/
@[simp, grind =]
theorem memCaputoContinuousHalfLine_iff {α : ℝ} {x : ℝ → ℝ} :
    MemCaputoContinuousHalfLine α x ↔
      LocallyAbsCont x ∧
        (∀ τ > 0, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) τ) ∧
        ∃ c₀ : ℝ, ContinuousOn (Function.update (caputoDeriv α 0 x) 0 c₀) (Ici 0) :=
  Iff.rfl

/-- Positive non-vacuity and totalization-guard witness for `MemCaputoContinuousHalfLine`: for
$0 < \alpha < 1$, $t \mapsto t^\alpha$ belongs to `MemCaputoContinuousHalfLine α` with
continuous extension value $c_0 = \Gamma(\alpha + 1) \ne 0$ at $0^+$ (even though the
totalized Bochner integral formula gives `caputoDeriv α 0 (fun t ↦ t ^ α) 0 = 0`). -/
theorem memCaputoContinuousHalfLine_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MemCaputoContinuousHalfLine α (fun t : ℝ ↦ t ^ α) := by
  refine ⟨fun b hb ↦ ?_, fun τ hτ ↦ ?_, Real.Gamma (α + 1), ?_⟩
  · have hint : IntervalIntegrable (fun s : ℝ ↦ α * s ^ (α - 1)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul α
    have hac := hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    refine hac.congr fun t ht ↦ ?_
    rw [uIcc_of_le hb.le] at ht
    dsimp only
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)),
      sub_add_cancel, Real.zero_rpow hα0.ne', sub_zero,
      mul_div_cancel₀ _ hα0.ne']
  · have hm : MemWeightedContinuousOn (1 - α) 0 τ (deriv fun t : ℝ ↦ t ^ α) := by
      refine ⟨fun _ ↦ α, continuousOn_const, fun t ht ↦ ?_⟩
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ α) (1 * α * t ^ (α - 1)) t :=
        (hasDerivAt_id' t).rpow_const (Or.inl ht.1.ne')
      dsimp only
      rw [hd.deriv, one_mul, smul_eq_mul, sub_zero, mul_left_comm, ← Real.rpow_add ht.1,
        sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one]
    exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn
      (sub_pos.mpr hα1) (by linarith) hm (right_mem_Icc.mpr hτ.le)
  · refine (continuousOn_const (c := Real.Gamma (α + 1))).congr fun t ht ↦ ?_
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · rw [Function.update_self]
    · rw [Function.update_of_ne ht_pos.ne', caputoDeriv_rpow_self hα0 hα1 ht_pos]

/-- Lower-order Caputo fractional derivative representation on $C^\alpha[0, \infty)$: for
$0 < \beta < \alpha < 1$, $x \in C^\alpha[0, \infty)$, and $\tau \ge 0$,
$({}^C \mathfrak{D}_{0^+}^\beta x)(\tau) =
(I_{0^+}^{\alpha - \beta} ({}^C \mathfrak{D}_{0^+}^\alpha x))(\tau)$. -/
theorem caputoDeriv_lower_eq_of_memCaputoContinuousHalfLine
    {α β τ : ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hx : MemCaputoContinuousHalfLine α x) (hτ : 0 ≤ τ) :
    caputoDeriv β 0 x τ = riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 x) τ := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_of_le le_rfl,
      riemannLiouvilleIntegral_of_le le_rfl]
  · exact caputoDeriv_lower_order_of_integrable hβ hβα hα (hx.2.1 τ hτ_pos)

/-- Continuity on $[0, \infty)$ of the positive-order Caputo fractional derivative
${}^C \mathfrak{D}_{0^+}^\beta x$ for $0 < \beta < \alpha < 1$ and
$x \in C^\alpha[0, \infty)$. -/
theorem continuousOn_caputoDeriv_lower_of_memCaputoContinuousHalfLine
    {α β : ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hx : MemCaputoContinuousHalfLine α x) :
    ContinuousOn (caputoDeriv β 0 x) (Ici 0) := by
  intro τ hτ
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  let g : ℝ → ℝ := Function.update (caputoDeriv α 0 x) 0 c₀
  have hmem : MemWeightedContinuousOn 0 0 (τ + 1) g :=
    MemWeightedContinuousOn.of_continuousOn le_rfl (hc₀.mono Icc_subset_Ici_self)
  have hrl_cont : ContinuousOn (riemannLiouvilleIntegral (α - β) 0 g) (Icc 0 (τ + 1)) :=
    continuousOn_Icc_riemannLiouvilleIntegral_of_lt
      (sub_pos.mpr hβα) zero_lt_one (sub_pos.mpr hβα) hmem
  have hcap_cont : ContinuousOn (caputoDeriv β 0 x) (Icc 0 (τ + 1)) := by
    refine hrl_cont.congr fun t ht ↦ ?_
    rw [caputoDeriv_lower_eq_of_memCaputoContinuousHalfLine hβ hβα hα hx ht.1]
    exact riemannLiouvilleIntegral_congr fun s hs ↦
      (Function.update_of_ne hs.1.ne' c₀ (caputoDeriv α 0 x)).symm
  have hnhds : Icc 0 (τ + 1) ∈ 𝓝[Ici 0] τ :=
    mem_nhdsWithin.mpr
      ⟨Iio (τ + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact (hcap_cont τ ⟨hτ, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Continuity on $[0, \infty)$ of the lower-order Caputo fractional derivative
${}^C \mathfrak{D}_{0^+}^\beta x$ for $0 \le \beta < \alpha < 1$ and
$x \in C^\alpha[0, \infty)$ (equals $x$ when $\beta = 0$). -/
theorem continuousOn_caputoDerivUnitOrder_lower_of_memCaputoContinuousHalfLine
    {α β : ℝ} {x : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1)
    (hx : MemCaputoContinuousHalfLine α x) :
    ContinuousOn (caputoDerivUnitOrder β 0 x) (Ici 0) := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · rw [show caputoDerivUnitOrder 0 0 x = x from funext (caputoDerivUnitOrder_zero 0 x)]
    exact hx.1.continuousOn_Ici
  · rw [show caputoDerivUnitOrder β 0 x = caputoDeriv β 0 x from
      funext (caputoDerivUnitOrder_of_pos hβ_pos 0 x)]
    exact continuousOn_caputoDeriv_lower_of_memCaputoContinuousHalfLine hβ_pos hβα hα hx

/-- Caputo fractional initial value problem on $[0, \infty)$ in $C^\alpha[0, \infty)$ for
$0 \le \beta < \alpha < 1$:
$({}^C \mathfrak{D}_{0^+}^\alpha x)(\tau) =
f(\tau, x(\tau), ({}^C \mathfrak{D}_{0^+}^\beta x)(\tau))$ for $\tau > 0$ and $x(0) = b$
(using `caputoDerivUnitOrder β 0 x`, which reduces to $x$ at $\beta = 0$ and to
`caputoDeriv β 0 x` for $0 < \beta < 1$). -/
def IsBoundedCaputoIVP (α β b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  MemCaputoContinuousHalfLine α x ∧
    (∀ τ > 0, caputoDeriv α 0 x τ = f τ (x τ) (caputoDerivUnitOrder β 0 x τ)) ∧
    x 0 = b

/-- Definitional unfolding of `IsBoundedCaputoIVP`. -/
lemma isBoundedCaputoIVP_def (α β b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    IsBoundedCaputoIVP α β b f x =
      (MemCaputoContinuousHalfLine α x ∧
        (∀ τ > 0, caputoDeriv α 0 x τ = f τ (x τ) (caputoDerivUnitOrder β 0 x τ)) ∧
        x 0 = b) := rfl

/-- Characterization of `IsBoundedCaputoIVP`. -/
@[simp, grind =]
theorem isBoundedCaputoIVP_iff {α β b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} :
    IsBoundedCaputoIVP α β b f x ↔
      MemCaputoContinuousHalfLine α x ∧
        (∀ τ > 0, caputoDeriv α 0 x τ = f τ (x τ) (caputoDerivUnitOrder β 0 x τ)) ∧
        x 0 = b := Iff.rfl

/-- Volterra fractional integral representation of a solution $x$ to `IsBoundedCaputoIVP`
for $0 \le \beta < \alpha < 1$ and $\tau \ge 0$. -/
theorem isBoundedCaputoIVP_x_eq
    {α β b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1)
    (hx : IsBoundedCaputoIVP α β b f x) {τ : ℝ} (hτ : 0 ≤ τ) :
    x τ = b + (Real.Gamma α)⁻¹ *
      ∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s) := by
  have hrl := rlIntegral_caputoDeriv_of_locallyAbsCont (hβ.trans_lt hβα) hα hτ hx.1.1
  have hcongr : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 x) τ =
      riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s) (caputoDerivUnitOrder β 0 x s)) τ :=
    riemannLiouvilleIntegral_congr fun s hs ↦ hx.2.1 s hs.1
  rw [hrl, hx.2.2, riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ] at hcongr
  simp_rw [smul_eq_mul] at hcongr
  linarith

/-- Volterra fractional integral representation of the positive-order Caputo derivative
${}^C \mathfrak{D}_{0^+}^\beta x$ for a solution $x$ to `IsBoundedCaputoIVP` with
$0 < \beta < \alpha < 1$ and $\tau \ge 0$. -/
theorem isBoundedCaputoIVP_caputoDeriv_lower_eq
    {α β b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hx : IsBoundedCaputoIVP α β b f x) {τ : ℝ} (hτ : 0 ≤ τ) :
    caputoDeriv β 0 x τ = (Real.Gamma (α - β))⁻¹ *
      ∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - β - 1) *
        f s (x s) (caputoDerivUnitOrder β 0 x s) := by
  rw [caputoDeriv_lower_eq_of_memCaputoContinuousHalfLine hβ hβα hα hx.1 hτ]
  have hcongr : riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 x) τ =
      riemannLiouvilleIntegral (α - β) 0
        (fun s ↦ f s (x s) (caputoDerivUnitOrder β 0 x s)) τ :=
    riemannLiouvilleIntegral_congr fun s hs ↦ hx.2.1 s hs.1
  rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ,
    riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ] at hcongr
  simp_rw [smul_eq_mul] at hcongr
  rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral _ hτ, smul_eq_mul]
  exact hcongr

end AmbientAndIVP

/-! ### 2. Continuity and Growth Conditions `(C5)` and `(C6)` -/

section Conditions

/-- Continuity condition `(C5)` on the nonlinearity $f : [0, \infty) \times \mathbb{R}^2 \to
\mathbb{R}$: for all $v, w \in C[0, \infty)$, $\tau \mapsto f(\tau, v(\tau), w(\tau))$ is
continuous on $[0, \infty)$. -/
def CondC5 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ v w : ℝ → ℝ, ContinuousOn v (Ici 0) → ContinuousOn w (Ici 0) →
    ContinuousOn (fun τ ↦ f τ (v τ) (w τ)) (Ici 0)

/-- Definitional unfolding of `CondC5`. -/
lemma condC5_def (f : ℝ → ℝ → ℝ → ℝ) :
    CondC5 f = (∀ v w : ℝ → ℝ, ContinuousOn v (Ici 0) → ContinuousOn w (Ici 0) →
      ContinuousOn (fun τ ↦ f τ (v τ) (w τ)) (Ici 0)) := rfl

/-- Characterization of `CondC5`. -/
@[simp, grind =]
theorem condC5_iff {f : ℝ → ℝ → ℝ → ℝ} :
    CondC5 f ↔ ∀ v w : ℝ → ℝ, ContinuousOn v (Ici 0) → ContinuousOn w (Ici 0) →
      ContinuousOn (fun τ ↦ f τ (v τ) (w τ)) (Ici 0) := Iff.rfl

/-- Growth condition `(C6)` on $f : [0, \infty) \times \mathbb{R}^2 \to \mathbb{R}$: there exist
$q > 1 / (\alpha - \beta)$, $h \in C[0, \infty) \cap L^q(0, \infty)$ nonnegative, and continuous
nondecreasing nonnegative $\varphi_1, \varphi_2$ on $[0, \infty)$ such that
$|f(\tau, u, v)| \le \tau^{1/q - \alpha} h(\tau) \varphi_1(|u|) \varphi_2(|v|)$ for all
$\tau > 0$ and $u, v \in \mathbb{R}$. -/
def CondC6 (α β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (q : ℝ) (h φ₁ φ₂ : ℝ → ℝ),
    1 / (α - β) < q ∧ ContinuousOn h (Ici 0) ∧ (∀ τ ≥ 0, 0 ≤ h τ) ∧
      IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0) ∧
      ContinuousOn φ₁ (Ici 0) ∧ MonotoneOn φ₁ (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ φ₁ r) ∧
      ContinuousOn φ₂ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ φ₂ r) ∧
      ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v|

/-- Definitional unfolding of `CondC6`. -/
lemma condC6_def (α β : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    CondC6 α β f = ∃ (q : ℝ) (h φ₁ φ₂ : ℝ → ℝ),
      1 / (α - β) < q ∧ ContinuousOn h (Ici 0) ∧ (∀ τ ≥ 0, 0 ≤ h τ) ∧
        IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0) ∧
        ContinuousOn φ₁ (Ici 0) ∧ MonotoneOn φ₁ (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ φ₁ r) ∧
        ContinuousOn φ₂ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ φ₂ r) ∧
        ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v| := rfl

/-- Characterization of `CondC6`. -/
@[simp, grind =]
theorem condC6_iff {α β : ℝ} {f : ℝ → ℝ → ℝ → ℝ} :
    CondC6 α β f ↔ ∃ (q : ℝ) (h φ₁ φ₂ : ℝ → ℝ),
      1 / (α - β) < q ∧ ContinuousOn h (Ici 0) ∧ (∀ τ ≥ 0, 0 ≤ h τ) ∧
        IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0) ∧
        ContinuousOn φ₁ (Ici 0) ∧ MonotoneOn φ₁ (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ φ₁ r) ∧
        ContinuousOn φ₂ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ φ₂ r) ∧
        ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v| := Iff.rfl

end Conditions

/-! ### 3. A Priori Hölder–Beta Envelope Lemma -/

section Envelope

/-- Euler Beta ratio $K_{u, v} = \frac{\Gamma(v + 1) \Gamma(u)}{\Gamma(u + v + 1)}$. -/
noncomputable def K_beta (u v : ℝ) : ℝ :=
  (Real.Gamma (v + 1) * Real.Gamma u) / Real.Gamma (u + v + 1)

/-- Definitional unfolding of `K_beta`. -/
lemma K_beta_def (u v : ℝ) :
    K_beta u v = (Real.Gamma (v + 1) * Real.Gamma u) / Real.Gamma (u + v + 1) := rfl

/-- Envelope prefactor $K_1(\alpha, \beta, \tau_0, q)$ for the Hölder–Beta estimate. -/
noncomputable def boundedEnvelopeConst (α β τ₀ q : ℝ) : ℝ :=
  let p : ℝ := q / (q - 1)
  max
    ((K_beta (1 + p * (α - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma α)
    ((K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) /
      (Real.Gamma (α - β) * τ₀ ^ β))

/-- Definitional unfolding of `boundedEnvelopeConst`. -/
lemma boundedEnvelopeConst_def (α β τ₀ q : ℝ) :
    boundedEnvelopeConst α β τ₀ q =
      let p : ℝ := q / (q - 1)
      max
        ((K_beta (1 + p * (α - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma α)
        ((K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) /
          (Real.Gamma (α - β) * τ₀ ^ β)) := rfl

/-- A priori Hölder–Beta integral envelope function $z(\tau)$ for Section 6. -/
noncomputable def boundedEnvelope (α β b τ₀ q : ℝ) (x h φ₁ φ₂ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  |b| + boundedEnvelopeConst α β τ₀ q *
    (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^
      (1 / q)

/-- Definitional unfolding of `boundedEnvelope`. -/
lemma boundedEnvelope_def (α β b τ₀ q : ℝ) (x h φ₁ φ₂ : ℝ → ℝ) (τ : ℝ) :
    boundedEnvelope α β b τ₀ q x h φ₁ φ₂ τ =
      |b| + boundedEnvelopeConst α β τ₀ q *
        (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^
          (1 / q) :=
  rfl

private lemma one_lt_of_one_div_sub_lt {α β q : ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1) (hq : 1 / (α - β) < q) :
    1 < q := by
  have h1 : (1 : ℝ) < 1 / (α - β) := by
    rw [one_div, one_lt_inv₀ (sub_pos.mpr hβα)]
    linarith
  exact h1.trans hq

private lemma envelope_kernel_integral_le
    {α β q υ τ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1) (hτ : 0 < τ)
    (hq1 : 1 < q) (hυ : 1 / q < υ)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ s ≥ 0, 0 ≤ h s)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_nonneg : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_nonneg : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hf_bound : ∀ s > 0, ∀ u v : ℝ, |f s u v| ≤ s ^ (1 / q - α) * h s * φ₁ |u| * φ₂ |v|)
    (hx_reg : MemCaputoContinuousHalfLine α x)
    (hmeas_src : AEStronglyMeasurable (fun s ↦ f s (x s) (caputoDerivUnitOrder β 0 x s))
      (volume.restrict (Ioo 0 τ))) :
    let p : ℝ := q / (q - 1)
    |∫ s in (0 : ℝ)..τ, (τ - s) ^ (υ - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)| ≤
      (K_beta (1 + p * (υ - 1)) (p * (1 / q - α))) ^ (1 / p) *
        τ ^ (υ + (1 / q - α) - 1 / q) *
        (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^
          (1 / q) := by
  intro p
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hp1 : 1 < p := by dsimp [p]; rw [one_lt_div hqm1]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpq : 1 / p + 1 / q = 1 := by dsimp [p]; field_simp [hq_pos.ne', hqm1.ne']; ring
  let g : ℝ → ℝ := fun s ↦ h s * φ₁ |x s| * φ₂ |caputoDerivUnitOrder β 0 x s|
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hh_cont.mul (hφ₁_cont.comp (continuous_abs.comp_continuousOn hx_reg.1.continuousOn_Ici)
      fun _ _ ↦ abs_nonneg _)).mul
      (hφ₂_cont.comp (continuous_abs.comp_continuousOn
        (continuousOn_caputoDerivUnitOrder_lower_of_memCaputoContinuousHalfLine
          hβ hβα hα hx_reg))
        fun _ _ ↦ abs_nonneg _)
  have hg_nn : ∀ s ≥ 0, 0 ≤ g s := fun s hs ↦
    mul_nonneg (mul_nonneg (hh_nonneg s hs) (hφ₁_nonneg _ (abs_nonneg _)))
      (hφ₂_nonneg _ (abs_nonneg _))
  let F : ℝ → ℝ := fun s ↦ (τ - s) ^ (υ - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)
  let G : ℝ → ℝ := fun s ↦ (τ - s) ^ (υ - 1) * s ^ (1 / q - α) * g s
  have hG_int_Ioo : IntegrableOn G (Ioo 0 τ) := by
    have hμ_lt : α - 1 / q < 1 := by
      have : 0 < 1 / q := one_div_pos.mpr hq_pos
      linarith
    have hw_mem : MemWeightedContinuousOn (α - 1 / q) 0 τ (fun s ↦ s ^ (1 / q - α) * g s) := by
      refine ⟨g, hg_cont.mono Icc_subset_Ici_self, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := hs.1
      dsimp only
      rw [smul_eq_mul, sub_zero, ← mul_assoc, ← Real.rpow_add hs_pos,
        show (α - 1 / q) + (1 / q - α) = 0 by ring, Real.rpow_zero, one_mul]
    have hint := intervalIntegrable_rpow_smul_of_memWeightedContinuousOn
      (one_div_pos.mpr hq_pos |>.trans hυ) hμ_lt hw_mem ⟨hτ.le, le_rfl⟩
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hint).congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioo
    dsimp only [G, g]
    rw [smul_eq_mul]; ring
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo 0 τ)) := by
    have hk_cont : ContinuousOn (fun s : ℝ ↦ (τ - s) ^ (υ - 1)) (Ioo 0 τ) :=
      ((continuousOn_const (s := Ioo 0 τ)).sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne'
    exact (hk_cont.aestronglyMeasurable measurableSet_Ioo).mul hmeas_src
  have hFG_le : ∀ s ∈ Ioo 0 τ, |F s| ≤ G s := by
    intro s hs
    have hts : 0 < τ - s := sub_pos.mpr hs.2
    dsimp only [F, G, g]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _)]
    calc (τ - s) ^ (υ - 1) * |f s (x s) (caputoDerivUnitOrder β 0 x s)|
        ≤ (τ - s) ^ (υ - 1) *
            (s ^ (1 / q - α) * h s * φ₁ |x s| * φ₂ |caputoDerivUnitOrder β 0 x s|) :=
          mul_le_mul_of_nonneg_left
            (hf_bound s hs.1 (x s) (caputoDerivUnitOrder β 0 x s)) (Real.rpow_nonneg hts.le _)
      _ = (τ - s) ^ (υ - 1) * s ^ (1 / q - α) *
            (h s * φ₁ |x s| * φ₂ |caputoDerivUnitOrder β 0 x s|) := by ring
  have hF_int_Ioo : IntegrableOn F (Ioo 0 τ) := by
    refine hG_int_Ioo.mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact hFG_le s hs
  have hint_abs_le : |∫ s in (0 : ℝ)..τ, F s| ≤ ∫ s in (0 : ℝ)..τ, G s := by
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    calc |∫ s in Ioo 0 τ, F s|
        ≤ ∫ s in Ioo 0 τ, |F s| := norm_integral_le_integral_norm F
      _ ≤ ∫ s in Ioo 0 τ, G s :=
          setIntegral_mono_on hF_int_Ioo.norm hG_int_Ioo measurableSet_Ioo hFG_le
  have hlam : 1 / q < (1 / q - α) + 1 := by linarith
  have hhb := integral_sub_rpow_mul_rpow_mul_le (υ := υ) (lam := 1 / q - α) (r := q) (p := p)
    hq1 hpq hυ hlam hg_cont hg_nn hτ
  have hK_eq : (Real.Gamma (p * (1 / q - α) + 1) * Real.Gamma (p * (υ - 1) + 1)) /
      Real.Gamma (p * (1 / q - α) + p * (υ - 1) + 2) =
      K_beta (1 + p * (υ - 1)) (p * (1 / q - α)) := by
    rw [K_beta_def, add_comm 1 (p * (υ - 1)), show p * (1 / q - α) + p * (υ - 1) + 2 =
      p * (υ - 1) + 1 + p * (1 / q - α) + 1 by ring]
  have hgq_congr : (∫ s in (0 : ℝ)..τ, g s ^ q) =
      ∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ.le] at hs
    dsimp only [g]
    rw [Real.mul_rpow (mul_nonneg (hh_nonneg s hs.1) (hφ₁_nonneg _ (abs_nonneg _)))
        (hφ₂_nonneg _ (abs_nonneg _)),
      Real.mul_rpow (hh_nonneg s hs.1) (hφ₁_nonneg _ (abs_nonneg _))]
  rw [hK_eq, hgq_congr] at hhb
  exact hint_abs_le.trans hhb

private lemma k_beta_rpow_nonneg {α υ q : ℝ}
    (hα : α < 1) (hq1 : 1 < q) (hυ : 1 / q < υ) :
    let p : ℝ := q / (q - 1)
    0 ≤ (K_beta (1 + p * (υ - 1)) (p * (1 / q - α))) ^ (1 / p) := by
  intro p
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hp1 : 1 < p := by dsimp [p]; rw [one_lt_div hqm1]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp [p]; field_simp [hq_pos.ne', hqm1.ne']; ring
  have hυ_pos : 0 < υ := (one_div_pos.mpr hq_pos).trans hυ
  have hqυ : 1 < q * υ :=
    (inv_lt_iff_one_lt_mul₀' hq_pos).mp (by simpa only [one_div] using hυ)
  have hu : 0 < 1 + p * (υ - 1) := by
    have hpos := (holderConjugate_mul_sub_one_add_one_pos_iff hp1 hq1 hpq hυ_pos).mpr
      (by simpa [mul_comm] using hqυ)
    linarith
  have hv : 0 < p * (1 / q - α) + 1 := by
    have hp_inv : p * (1 / q) = p - 1 := by
      have : 1 / q = 1 - 1 / p := eq_sub_of_add_eq' hpq
      rw [this, mul_sub, mul_one, mul_one_div_cancel hp_pos.ne']
    calc 0 < p * (1 - α) := mul_pos hp_pos (sub_pos.mpr hα)
      _ = p * (1 / q - α) + 1 := by linear_combination -hp_inv
  rw [K_beta_def]
  exact Real.rpow_nonneg (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hv).le
    (Real.Gamma_pos_of_pos hu).le) (Real.Gamma_pos_of_pos (by linarith)).le) (1 / p)

private lemma envelope_term_le
    {α β q υ τ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1) (hτ : 0 < τ)
    (hq1 : 1 < q) (hυ : 1 / q < υ)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ s ≥ 0, 0 ≤ h s)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_nonneg : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_nonneg : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hf_bound : ∀ s > 0, ∀ u v : ℝ, |f s u v| ≤ s ^ (1 / q - α) * h s * φ₁ |u| * φ₂ |v|)
    (hx_reg : MemCaputoContinuousHalfLine α x)
    (hmeas_src : AEStronglyMeasurable (fun s ↦ f s (x s) (caputoDerivUnitOrder β 0 x s))
      (volume.restrict (Ioo 0 τ))) :
    let p : ℝ := q / (q - 1)
    (Real.Gamma υ)⁻¹ *
        |∫ s in (0 : ℝ)..τ, (τ - s) ^ (υ - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)| ≤
      ((K_beta (1 + p * (υ - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma υ) *
        τ ^ (υ + (1 / q - α) - 1 / q) *
        (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^
          (1 / q) := by
  intro p
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hυ_pos : 0 < υ := (one_div_pos.mpr hq_pos).trans hυ
  have hGυ : 0 < Real.Gamma υ := Real.Gamma_pos_of_pos hυ_pos
  have hint := envelope_kernel_integral_le hβ hβα hα hτ hq1 hυ
    hh_cont hh_nonneg hφ₁_cont hφ₁_nonneg hφ₂_cont hφ₂_nonneg hf_bound hx_reg hmeas_src
  calc (Real.Gamma υ)⁻¹ *
        |∫ s in (0 : ℝ)..τ, (τ - s) ^ (υ - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)|
      ≤ (Real.Gamma υ)⁻¹ *
          ((K_beta (1 + p * (υ - 1)) (p * (1 / q - α))) ^ (1 / p) *
            τ ^ (υ + (1 / q - α) - 1 / q) *
            (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^
              (1 / q)) := by gcongr
    _ = ((K_beta (1 + p * (υ - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma υ) *
          τ ^ (υ + (1 / q - α) - 1 / q) *
          (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^
            (1 / q) := by rw [div_eq_inv_mul]; ring

private lemma boundedCaputoIVP_envelope_aux
    {α β b τ₀ q : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1) (hτ₀ : 0 < τ₀)
    (hq : 1 / (α - β) < q)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_nonneg : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_nonneg : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hf_bound : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v|)
    (hx : IsBoundedCaputoIVP α β b f x)
    (hmeas : ∀ τ > 0, AEStronglyMeasurable (fun s ↦ f s (x s) (caputoDerivUnitOrder β 0 x s))
      (volume.restrict (Ioo 0 τ))) :
    ∀ τ ≥ τ₀, max |x τ| |caputoDerivUnitOrder β 0 x τ| ≤
      boundedEnvelope α β b τ₀ q x h φ₁ φ₂ τ := by
  intro τ hτ
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  have hq1 : 1 < q := one_lt_of_one_div_sub_lt hβ hβα hα hq
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  have hυ_αβ : 1 / q < α - β := (one_div_lt hq_pos hαβ).mpr hq
  have hυ_α : 1 / q < α := hυ_αβ.trans_le (by linarith)
  let p : ℝ := q / (q - 1)
  let K₁ : ℝ := boundedEnvelopeConst α β τ₀ q
  let I : ℝ :=
    (∫ s in (0 : ℝ)..τ, h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q) ^ (1 / q)
  have hI_nn : 0 ≤ I := Real.rpow_nonneg
    (intervalIntegral.integral_nonneg hτ_pos.le fun s hs ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hh_nonneg s hs.1) q)
        (Real.rpow_nonneg (hφ₁_nonneg _ (abs_nonneg _)) q))
        (Real.rpow_nonneg (hφ₂_nonneg _ (abs_nonneg _)) q)) (1 / q)
  have hx_bound : |x τ| ≤ boundedEnvelope α β b τ₀ q x h φ₁ φ₂ τ := by
    have hterm := envelope_term_le hβ hβα hα hτ_pos hq1 hυ_α
      hh_cont hh_nonneg hφ₁_cont hφ₁_nonneg hφ₂_cont hφ₂_nonneg hf_bound hx.1 (hmeas τ hτ_pos)
    rw [show α + (1 / q - α) - 1 / q = 0 by ring, Real.rpow_zero] at hterm
    simp only [mul_one] at hterm
    have hK₁_left :
        (K_beta (1 + p * (α - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma α ≤ K₁ :=
      le_max_left _ _
    rw [isBoundedCaputoIVP_x_eq hβ hβα hα hx hτ_pos.le, boundedEnvelope_def]
    calc |b + (Real.Gamma α)⁻¹ *
            ∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)|
        ≤ |b| + |(Real.Gamma α)⁻¹ *
            ∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)| :=
          abs_add_le _ _
      _ = |b| + (Real.Gamma α)⁻¹ *
            |∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - 1) * f s (x s) (caputoDerivUnitOrder β 0 x s)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (hβ.trans_lt hβα)))]
      _ ≤ |b| + ((K_beta (1 + p * (α - 1)) (p * (1 / q - α))) ^ (1 / p) /
            Real.Gamma α) * I := by gcongr
      _ ≤ |b| + K₁ * I := by gcongr
  have hd_bound : |caputoDerivUnitOrder β 0 x τ| ≤ boundedEnvelope α β b τ₀ q x h φ₁ φ₂ τ := by
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · rw [caputoDerivUnitOrder_zero]
      exact hx_bound
    · rw [caputoDerivUnitOrder_of_pos hβ_pos]
      have hterm := envelope_term_le hβ hβα hα hτ_pos hq1 hυ_αβ
        hh_cont hh_nonneg hφ₁_cont hφ₁_nonneg hφ₂_cont hφ₂_nonneg hf_bound hx.1 (hmeas τ hτ_pos)
      rw [show α - β + (1 / q - α) - 1 / q = -β by ring] at hterm
      have hτ_rpow : τ ^ (-β) ≤ (τ₀ ^ β)⁻¹ := by
        rw [← Real.rpow_neg hτ₀.le]
        exact Real.rpow_le_rpow_of_nonpos hτ₀ hτ (neg_nonpos.mpr hβ)
      have hK₁_right : (K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) /
          (Real.Gamma (α - β) * τ₀ ^ β) ≤ K₁ :=
        le_max_right _ _
      have hK_nn : 0 ≤ (K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) /
          Real.Gamma (α - β) :=
        div_nonneg (k_beta_rpow_nonneg hα hq1 hυ_αβ) (Real.Gamma_pos_of_pos hαβ).le
      rw [isBoundedCaputoIVP_caputoDeriv_lower_eq hβ_pos hβα hα hx hτ_pos.le, boundedEnvelope_def,
        abs_mul, abs_of_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hαβ))]
      calc (Real.Gamma (α - β))⁻¹ *
            |∫ s in (0 : ℝ)..τ, (τ - s) ^ (α - β - 1) *
              f s (x s) (caputoDerivUnitOrder β 0 x s)|
          ≤ ((K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma (α - β)) *
              τ ^ (-β) * I := hterm
        _ ≤ ((K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) / Real.Gamma (α - β)) *
              (τ₀ ^ β)⁻¹ * I := by gcongr
        _ = ((K_beta (1 + p * (α - β - 1)) (p * (1 / q - α))) ^ (1 / p) /
              (Real.Gamma (α - β) * τ₀ ^ β)) * I := by field_simp
        _ ≤ K₁ * I := by gcongr
        _ ≤ |b| + K₁ * I := le_add_of_nonneg_left (abs_nonneg b)
  exact max_le hx_bound hd_bound

/-- A priori Hölder–Beta envelope lemma without continuity condition `(C5)`: for any solution
$x \in C^\alpha[0, \infty)$ of the Caputo initial value problem satisfying the `(C6)` growth data
and $\tau \ge \tau_0 > 0$,
$\max\{|x(\tau)|, |{}^C \mathfrak{D}_{0^+}^\beta x(\tau)|\} \le
\mathrm{boundedEnvelope}(\alpha, \beta, b, \tau_0, q, x, h, \varphi_1, \varphi_2, \tau)$. -/
theorem boundedCaputoIVP_envelope_without_C5
    {α β b τ₀ q : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1) (hτ₀ : 0 < τ₀)
    (hq : 1 / (α - β) < q)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_nonneg : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_nonneg : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hf_bound : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v|)
    (hx : IsBoundedCaputoIVP α β b f x) :
    ∀ τ ≥ τ₀, max |x τ| |caputoDerivUnitOrder β 0 x τ| ≤
      boundedEnvelope α β b τ₀ q x h φ₁ φ₂ τ := by
  obtain ⟨c₀, hc₀⟩ := hx.1.2.2
  refine boundedCaputoIVP_envelope_aux hβ hβα hα hτ₀ hq hh_cont hh_nonneg
    hφ₁_cont hφ₁_nonneg hφ₂_cont hφ₂_nonneg hf_bound hx fun τ _ ↦ ?_
  refine ((hc₀.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
    measurableSet_Ioo).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Function.update_of_ne hs.1.ne', hx.2.1 s hs.1]

/-- A priori Hölder–Beta envelope lemma under `(C5)` and `(C6)` data: for any solution
$x \in C^\alpha[0, \infty)$ of the Caputo initial value problem and $\tau \ge \tau_0 > 0$,
$\max\{|x(\tau)|, |{}^C \mathfrak{D}_{0^+}^\beta x(\tau)|\} \le
\mathrm{boundedEnvelope}(\alpha, \beta, b, \tau_0, q, x, h, \varphi_1, \varphi_2, \tau)$. -/
theorem boundedCaputoIVP_envelope
    {α β b τ₀ q : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1) (hτ₀ : 0 < τ₀)
    (hf5 : CondC5 f)
    (hq : 1 / (α - β) < q)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_nonneg : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_nonneg : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hf_bound : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v|)
    (hx : IsBoundedCaputoIVP α β b f x) :
    ∀ τ ≥ τ₀, max |x τ| |caputoDerivUnitOrder β 0 x τ| ≤
      boundedEnvelope α β b τ₀ q x h φ₁ φ₂ τ := by
  have hcont_src : ContinuousOn (fun s ↦ f s (x s) (caputoDerivUnitOrder β 0 x s)) (Ici 0) :=
    hf5 x (caputoDerivUnitOrder β 0 x) hx.1.1.continuousOn_Ici
      (continuousOn_caputoDerivUnitOrder_lower_of_memCaputoContinuousHalfLine hβ hβα hα hx.1)
  exact boundedCaputoIVP_envelope_aux hβ hβα hα hτ₀ hq hh_cont hh_nonneg
    hφ₁_cont hφ₁_nonneg hφ₂_cont hφ₂_nonneg hf_bound hx fun _ _ ↦
      (hcont_src.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioo

end Envelope

/-! ### 4. Main Global Boundedness Theorem -/

section BoundednessTheorem

private lemma nonneg_of_continuousOn_pos_Ioi {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Ici 0)) (hp : ∀ r > 0, 0 < φ r) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ φ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact ge_of_tendsto ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hp y hy).le)
  · exact (hp r hr_pos).le

private lemma mem_image_bihariPrimitive_of_tendsto_of_le {ω : ℝ → ℝ} {ξ₀ a y : ℝ}
    (hξ₀ : 0 < ξ₀) (hω_cont : ContinuousOn ω (Ioi 0)) (hω_pos : ∀ σ > 0, 0 < ω σ)
    (htend : Tendsto (ODE.bihariPrimitive ω ξ₀) atTop atTop)
    (ha : 0 < a) (hay : ODE.bihariPrimitive ω ξ₀ a ≤ y) :
    y ∈ (ODE.bihariPrimitive ω ξ₀) '' Ioi 0 := by
  obtain ⟨R, haR, hyR⟩ := ((eventually_ge_atTop a).and (htend.eventually_ge_atTop y)).exists
  obtain ⟨M, hM, rfl⟩ := intermediate_value_Icc haR
    (fun r hr ↦ (ODE.hasDerivAt_bihariPrimitive hξ₀ (ha.trans_le hr.1)
      hω_cont hω_pos).continuousAt.continuousWithinAt)
    ⟨hay, hyR⟩
  exact ⟨M, ha.trans_le hM.1, rfl⟩

private lemma bounded_of_boundedCaputoIVP_core
    {α β b ξ₀ q : ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1)
    (hq : 1 / (α - β) < q)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0))
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r)
    (hξ₀ : 0 < ξ₀)
    (hdiv : Tendsto (ODE.bihariPrimitive
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) atTop atTop)
    (hx_reg : MemCaputoContinuousHalfLine α x)
    (henv : ∀ τ ≥ (1 : ℝ),
      max |x τ| |caputoDerivUnitOrder β 0 x τ| ≤ boundedEnvelope α β b 1 q x h φ₁ φ₂ τ) :
    ∃ C > 0, ∀ τ > 0, |x τ| ≤ C ∧ |caputoDerivUnitOrder β 0 x τ| < C := by
  have hq1 : 1 < q := one_lt_of_one_div_sub_lt hβ hβα hα hq
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hυ_α : 1 / q < α := ((one_div_lt hq_pos (sub_pos.mpr hβα)).mpr hq).trans_le (by linarith)
  have hx_cont : ContinuousOn x (Ici 0) := hx_reg.1.continuousOn_Ici
  have hd_cont : ContinuousOn (caputoDerivUnitOrder β 0 x) (Ici 0) :=
    continuousOn_caputoDerivUnitOrder_lower_of_memCaputoContinuousHalfLine hβ hβα hα hx_reg
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  let M₀ : ℝ := max (max Mx Md) 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  let B₀ : ℝ := max |b| M₀ + 1
  have hB₀_pos : 0 < B₀ := by linarith [le_max_right |b| M₀]
  have hb_le_B₀ : |b| ≤ B₀ := (le_max_left |b| M₀).trans (by linarith)
  have hM₀_le_B₀ : M₀ ≤ B₀ := (le_max_right |b| M₀).trans (by linarith)
  let p : ℝ := q / (q - 1)
  let K₁ : ℝ := boundedEnvelopeConst α β 1 q
  have hK₁_nn : 0 ≤ K₁ := by
    dsimp only [K₁]
    rw [boundedEnvelopeConst_def]
    exact (div_nonneg (k_beta_rpow_nonneg hα hq1 hυ_α)
      (Real.Gamma_pos_of_pos (hβ.trans_lt hβα)).le).trans (le_max_left _ _)
  let G : ℝ → ℝ := fun s ↦ h s ^ q * φ₁ |x s| ^ q * φ₂ |caputoDerivUnitOrder β 0 x s| ^ q
  have hφ₁_nn : ∀ r ≥ 0, 0 ≤ φ₁ r := fun _ hr ↦ nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos hr
  have hφ₂_nn : ∀ r ≥ 0, 0 ≤ φ₂ r := fun _ hr ↦ nonneg_of_continuousOn_pos_Ioi hφ₂_cont hφ₂_pos hr
  have hG_cont : ContinuousOn G (Ici 0) :=
    ((hh_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
      ((hφ₁_cont.comp (continuous_abs.comp_continuousOn hx_cont)
        fun _ _ ↦ abs_nonneg _).rpow_const fun _ _ ↦ Or.inr hq_pos.le)).mul
      ((hφ₂_cont.comp (continuous_abs.comp_continuousOn hd_cont)
        fun _ _ ↦ abs_nonneg _).rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hG_nn : ∀ s ≥ 0, 0 ≤ G s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hh_nonneg s hs) q)
      (Real.rpow_nonneg (hφ₁_nn _ (abs_nonneg _)) q))
      (Real.rpow_nonneg (hφ₂_nn _ (abs_nonneg _)) q)
  let w : ℝ → ℝ := fun τ ↦ B₀ + K₁ * (∫ s in (0 : ℝ)..τ, G s) ^ (1 / q)
  have hw_cont : ContinuousOn w (Ici 0) := by
    intro τ hτ
    have hb : 0 < τ + 1 := by linarith [mem_Ici.mp hτ]
    have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, G s) (Icc 0 (τ + 1)) := by
      rw [← uIcc_of_le hb.le]
      exact intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le hb.le]; exact (hG_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hw_icc : ContinuousOn w (Icc 0 (τ + 1)) := continuousOn_const.add
      (continuousOn_const.mul (hprim.rpow_const fun _ _ ↦ Or.inr (by positivity)))
    exact (hw_icc τ ⟨hτ, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio (τ + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  have hw_nn : ∀ τ ≥ 0, 0 ≤ w τ := fun τ hτ ↦ add_nonneg hB₀_pos.le (mul_nonneg hK₁_nn
    (Real.rpow_nonneg (intervalIntegral.integral_nonneg hτ fun s hs ↦ hG_nn s hs.1) (1 / q)))
  have h_le_w : ∀ s > 0, |x s| ≤ w s ∧ |caputoDerivUnitOrder β 0 x s| ≤ w s := by
    intro s hs
    have hB₀_w : B₀ ≤ w s := le_add_of_nonneg_right (mul_nonneg hK₁_nn
      (Real.rpow_nonneg (intervalIntegral.integral_nonneg hs.le fun r hr ↦ hG_nn r hr.1) (1 / q)))
    rcases le_total s 1 with hs1 | hs1
    · have hMem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hs1⟩
      have hxM : |x s| ≤ M₀ :=
        (Real.norm_eq_abs (x s) ▸ hMx s hMem).trans
          ((le_max_left Mx Md).trans (le_max_left _ 0))
      have hdM : |caputoDerivUnitOrder β 0 x s| ≤ M₀ :=
        (Real.norm_eq_abs (caputoDerivUnitOrder β 0 x s) ▸ hMd s hMem).trans
          ((le_max_right Mx Md).trans (le_max_left _ 0))
      exact ⟨hxM.trans (hM₀_le_B₀.trans hB₀_w), hdM.trans (hM₀_le_B₀.trans hB₀_w)⟩
    · have henv_s := henv s hs1
      rw [boundedEnvelope_def] at henv_s
      have hz_w : |b| + boundedEnvelopeConst α β 1 q * (∫ r in (0 : ℝ)..s, G r) ^ (1 / q) ≤
          w s := by
        dsimp only [w, K₁, G]; linarith
      exact ⟨(le_max_left _ _).trans (henv_s.trans hz_w),
        (le_max_right _ _).trans (henv_s.trans hz_w)⟩
  have hw_ineq : ∀ s > 0,
      w s ≤ B₀ + K₁ * (∫ r in (0 : ℝ)..s, h r ^ q * φ₁ (w r) ^ q * φ₂ (w r) ^ q) ^ (1 / q) := by
    intro s hs
    have hint1 : IntervalIntegrable G volume 0 s := ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le hs.le]; exact hG_cont.mono Icc_subset_Ici_self)
    have hint2 :
        IntervalIntegrable (fun r ↦ h r ^ q * φ₁ (w r) ^ q * φ₂ (w r) ^ q) volume 0 s :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.le]
        exact (((hh_cont.mono Icc_subset_Ici_self).rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
          ((hφ₁_cont.comp (hw_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0))
            fun r hr ↦ hw_nn r hr.1).rpow_const fun _ _ ↦ Or.inr hq_pos.le)).mul
          ((hφ₂_cont.comp (hw_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0))
            fun r hr ↦ hw_nn r hr.1).rpow_const fun _ _ ↦ Or.inr hq_pos.le))
    have hint_mono : (∫ r in (0 : ℝ)..s, G r) ≤
        ∫ r in (0 : ℝ)..s, h r ^ q * φ₁ (w r) ^ q * φ₂ (w r) ^ q := by
      rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp hint1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp hint2)
        measurableSet_Ioo fun r hr ↦ ?_
      obtain ⟨hxr, hdr⟩ := h_le_w r hr.1
      have h1 : φ₁ |x r| ^ q ≤ φ₁ (w r) ^ q := Real.rpow_le_rpow
        (hφ₁_nn _ (abs_nonneg _)) (hφ₁_mono (abs_nonneg _) (hw_nn r hr.1.le) hxr) hq_pos.le
      have h2 : φ₂ |caputoDerivUnitOrder β 0 x r| ^ q ≤ φ₂ (w r) ^ q := Real.rpow_le_rpow
        (hφ₂_nn _ (abs_nonneg _)) (hφ₂_mono (abs_nonneg _) (hw_nn r hr.1.le) hdr) hq_pos.le
      have hhq : 0 ≤ h r ^ q := Real.rpow_nonneg (hh_nonneg r hr.1.le) q
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hhq) h2
        (Real.rpow_nonneg (hφ₂_nn _ (abs_nonneg _)) q)
        (mul_nonneg hhq (Real.rpow_nonneg (hφ₁_nn _ (hw_nn r hr.1.le)) q))
    have hrpow_mono : (∫ r in (0 : ℝ)..s, G r) ^ (1 / q) ≤
        (∫ r in (0 : ℝ)..s, h r ^ q * φ₁ (w r) ^ q * φ₂ (w r) ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow (intervalIntegral.integral_nonneg hs.le fun r hr ↦ hG_nn r hr.1)
        hint_mono (by positivity)
    dsimp only [w]; gcongr
  let ω : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
  have hω_cont : ContinuousOn ω (Ioi 0) :=
    ((hφ₁_cont.comp ((continuousOn_id (s := Ioi 0)).rpow_const fun _ _ ↦ Or.inr (by positivity))
      fun _ hs ↦ Real.rpow_nonneg hs.le _).rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
    ((hφ₂_cont.comp ((continuousOn_id (s := Ioi 0)).rpow_const fun _ _ ↦ Or.inr (by positivity))
      fun _ hs ↦ Real.rpow_nonneg hs.le _).rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hω_pos : ∀ σ > 0, 0 < ω σ := fun σ hσ ↦
    mul_pos (Real.rpow_pos_of_pos (hφ₁_pos _ (Real.rpow_pos_of_pos hσ _)) q)
      (Real.rpow_pos_of_pos (hφ₂_pos _ (Real.rpow_pos_of_pos hσ _)) q)
  let c : ℝ := 2 ^ (q - 1) * B₀ ^ q
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hB₀_pos q)
  let I_inf : ℝ := ∫ s in Ioi 0, h s ^ q
  have hI_inf_nn : 0 ≤ I_inf :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ Real.rpow_nonneg (hh_nonneg s hs.le) q
  let Y_max : ℝ := ODE.bihariPrimitive ω ξ₀ c + 2 ^ (q - 1) * K₁ ^ q * I_inf
  have hY_max_mem : Y_max ∈ (ODE.bihariPrimitive ω ξ₀) '' Ioi 0 :=
    mem_image_bihariPrimitive_of_tendsto_of_le hξ₀ hω_cont hω_pos hdiv hc_pos
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK₁_nn q)) hI_inf_nn))
  let M₁ : ℝ := (ODE.bihariInv ω ξ₀ Y_max) ^ (1 / q)
  have hw_le_M₁ : ∀ τ > 0, w τ ≤ M₁ := by
    intro τ hτ
    have hbih := bihari_rpow_prod_bound_of_tendsto hh_cont hh_nonneg hw_cont hw_nn
      hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos
      hq1 hB₀_pos hK₁_nn hξ₀ hτ hw_ineq hdiv
    let Y_τ : ℝ :=
      ODE.bihariPrimitive ω ξ₀ c + 2 ^ (q - 1) * K₁ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q
    have hY_τ_mem : Y_τ ∈ (ODE.bihariPrimitive ω ξ₀) '' Ioi 0 :=
      mem_image_bihariPrimitive_of_tendsto_of_le hξ₀ hω_cont hω_pos hdiv hc_pos
        (le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK₁_nn q))
          (intervalIntegral.integral_nonneg hτ.le fun s hs ↦
            Real.rpow_nonneg (hh_nonneg s hs.1) q)))
    have hint_le_inf : (∫ s in (0 : ℝ)..τ, h s ^ q) ≤ I_inf := by
      rw [intervalIntegral.integral_of_le hτ.le]
      exact setIntegral_mono_set hh_int (ae_restrict_of_forall_mem measurableSet_Ioi
        fun s hs ↦ Real.rpow_nonneg (hh_nonneg s hs.le) q) Ioc_subset_Ioi_self.eventuallySubset
    have hY_le : Y_τ ≤ Y_max := by dsimp only [Y_τ, Y_max]; gcongr
    exact hbih.trans (Real.rpow_le_rpow (ODE.bihariInv_nonneg ω ξ₀ Y_τ)
      (ODE.bihariInv_monoOn hξ₀ hω_cont hω_pos hY_τ_mem hY_max_mem hY_le) (by positivity))
  refine ⟨max M₀ M₁ + 1, by positivity, fun τ hτ ↦ ?_⟩
  obtain ⟨hxτ, hdτ⟩ := h_le_w τ hτ
  have hM₁_lt : M₁ < max M₀ M₁ + 1 := (le_max_right M₀ M₁).trans_lt (by linarith)
  exact ⟨(hxτ.trans (hw_le_M₁ τ hτ)).trans hM₁_lt.le,
    (hdτ.trans (hw_le_M₁ τ hτ)).trans_lt hM₁_lt⟩

/-- Main global boundedness theorem without continuity condition `(C5)`: if $f$ satisfies the `(C6)`
growth data with $\varphi_1, \varphi_2 > 0$ on $(0, \infty)$ and divergent Bihari reciprocal
integral $\int_{\xi_0}^\infty \frac{\mathrm{d}s}{\varphi_1^q(s^{1/q})\varphi_2^q(s^{1/q})} =
\infty$, then every solution $x \in C^\alpha[0, \infty)$ of the Caputo initial value problem
satisfies $|x(\tau)| \le C$ and $|{}^C \mathfrak{D}_{0^+}^\beta x(\tau)| < C$ for all $\tau > 0$
and some constant $C > 0$. -/
theorem bounded_of_boundedCaputoIVP_without_C5
    {α β b ξ₀ q : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1)
    (hq : 1 / (α - β) < q)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0))
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r)
    (hf_bound : ∀ τ > 0, ∀ u v : ℝ, |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v|)
    (hξ₀ : 0 < ξ₀)
    (hdiv : Tendsto (ODE.bihariPrimitive
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) atTop atTop)
    (hx : IsBoundedCaputoIVP α β b f x) :
    ∃ C > 0, ∀ τ > 0, |x τ| ≤ C ∧ |caputoDerivUnitOrder β 0 x τ| < C :=
  bounded_of_boundedCaputoIVP_core hβ hβα hα hq hh_cont hh_nonneg hh_int
    hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos hξ₀ hdiv hx.1
    (boundedCaputoIVP_envelope_without_C5 hβ hβα hα zero_lt_one hq hh_cont hh_nonneg
      hφ₁_cont (fun _ hr ↦ nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos hr)
      hφ₂_cont (fun _ hr ↦ nonneg_of_continuousOn_pos_Ioi hφ₂_cont hφ₂_pos hr) hf_bound hx)

private lemma exists_pos_witness_of_tendsto_bihariPrimitive
    {φ₁ φ₂ : ℝ → ℝ} {q ξ₀ : ℝ} (hq : 1 < q) (hξ₀ : 0 < ξ₀)
    (hφ₁_mono : MonotoneOn φ₁ (Ici 0)) (hφ₁_nn : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_mono : MonotoneOn φ₂ (Ici 0)) (hφ₂_nn : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hdiv : Tendsto (ODE.bihariPrimitive
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) atTop atTop) :
    ∃ r₁ > ξ₀, 0 < φ₁ (r₁ ^ (1 / q)) ∧ 0 < φ₂ (r₁ ^ (1 / q)) ∧
      Tendsto (ODE.bihariPrimitive
        (fun s ↦ (max (φ₁ (s ^ (1 / q))) (φ₁ (r₁ ^ (1 / q)))) ^ q *
          (max (φ₂ (s ^ (1 / q))) (φ₂ (r₁ ^ (1 / q)))) ^ q) r₁) atTop atTop := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let ω : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
  have hω_nn : ∀ s ≥ 0, 0 ≤ ω s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (hφ₁_nn _ (Real.rpow_nonneg hs _)) q)
      (Real.rpow_nonneg (hφ₂_nn _ (Real.rpow_nonneg hs _)) q)
  have hr₁_ex : ∃ r₁ > ξ₀, 0 < ω r₁ := by
    by_contra! hle
    obtain ⟨X, hX⟩ := ((eventually_ge_atTop ξ₀).and (hdiv.eventually_ge_atTop 1)).exists
    obtain ⟨hX_ge, _⟩ := hX
    have hzero : ODE.bihariPrimitive ω ξ₀ X = 0 := by
      rw [ODE.bihariPrimitive_def, intervalIntegral.integral_of_le hX_ge]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hs_gt : ξ₀ < s := hs.1
      have hω_eq : ω s = 0 := le_antisymm (hle s hs_gt) (hω_nn s (hξ₀.trans hs_gt).le)
      rw [hω_eq, inv_zero]
    linarith
  obtain ⟨r₁, hr₁_gt, hωr₁⟩ := hr₁_ex
  have hr₁_pos : 0 < r₁ := hξ₀.trans hr₁_gt
  let R₁ : ℝ := r₁ ^ (1 / q)
  have hR₁_pos : 0 < R₁ := Real.rpow_pos_of_pos hr₁_pos (1 / q)
  have hφ₁R₁ : 0 < φ₁ R₁ := by
    refine lt_of_le_of_ne (hφ₁_nn R₁ hR₁_pos.le) fun heq ↦ ?_
    have hpow0 : φ₁ R₁ ^ q = 0 := by rw [← heq, Real.zero_rpow hq_pos.ne']
    have hω0 : ω r₁ = 0 := by dsimp only [ω, R₁]; rw [hpow0, zero_mul]
    linarith
  have hφ₂R₁ : 0 < φ₂ R₁ := by
    refine lt_of_le_of_ne (hφ₂_nn R₁ hR₁_pos.le) fun heq ↦ ?_
    have hpow0 : φ₂ R₁ ^ q = 0 := by rw [← heq, Real.zero_rpow hq_pos.ne']
    have hω0 : ω r₁ = 0 := by dsimp only [ω, R₁]; rw [hpow0, mul_zero]
    linarith
  let ω' : ℝ → ℝ := fun s ↦
    (max (φ₁ (s ^ (1 / q))) (φ₁ R₁)) ^ q * (max (φ₂ (s ^ (1 / q))) (φ₂ R₁)) ^ q
  refine ⟨r₁, hr₁_gt, hφ₁R₁, hφ₂R₁, tendsto_atTop.mpr fun M ↦ ?_⟩
  let K : ℝ := max (ODE.bihariPrimitive ω ξ₀ r₁ + M) 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv K)
  refine eventually_atTop.mpr ⟨max X₀ r₁, fun X hX ↦ ?_⟩
  have hr₁X : r₁ ≤ X := (le_max_right X₀ r₁).trans hX
  have hKX : K ≤ ODE.bihariPrimitive ω ξ₀ X := hX₀ X ((le_max_left X₀ r₁).trans hX)
  have hint_ξ₀X : IntervalIntegrable (fun s ↦ (ω s)⁻¹) volume ξ₀ X := by
    by_contra hnot
    have hzero : ODE.bihariPrimitive ω ξ₀ X = 0 := intervalIntegral.integral_undef hnot
    linarith [le_max_right (ODE.bihariPrimitive ω ξ₀ r₁ + M) 1]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_ξ₀X.mono_set (by
      rw [uIcc_of_le hr₁_gt.le, uIcc_of_le (hr₁_gt.le.trans hr₁X)]
      exact Icc_subset_Icc_right hr₁X))
    (hint_ξ₀X.mono_set (by
      rw [uIcc_of_le hr₁X, uIcc_of_le (hr₁_gt.le.trans hr₁X)]
      exact Icc_subset_Icc_left hr₁_gt.le))
  have hcongr : ODE.bihariPrimitive ω' r₁ X = ∫ s in r₁..X, (ω s)⁻¹ := by
    rw [ODE.bihariPrimitive_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr₁X] at hs
    have hpow_le : R₁ ≤ s ^ (1 / q) := Real.rpow_le_rpow hr₁_pos.le hs.1 (by positivity)
    have hs_nn : 0 ≤ s ^ (1 / q) := Real.rpow_nonneg (hr₁_pos.trans_le hs.1).le _
    dsimp only [ω', ω]
    rw [max_eq_left (hφ₁_mono hR₁_pos.le hs_nn hpow_le),
      max_eq_left (hφ₂_mono hR₁_pos.le hs_nn hpow_le)]
  have hMK : ODE.bihariPrimitive ω ξ₀ r₁ + M ≤ K := le_max_left _ 1
  rw [hcongr]
  rw [ODE.bihariPrimitive_def] at hMK hKX
  linarith

/-- Main global boundedness theorem under `(C5)` and `(C6)` data: if $f$ satisfies `(C5)` and the
`(C6)` growth data with divergent Bihari reciprocal integral
$\int_{\xi_0}^\infty \frac{\mathrm{d}s}{\varphi_1^q(s^{1/q})\varphi_2^q(s^{1/q})} = \infty$ for
some $\xi_0 > 0$, then every solution $x \in C^\alpha[0, \infty)$ of the Caputo initial value
problem satisfies $|x(\tau)| \le C$ and $|{}^C \mathfrak{D}_{0^+}^\beta x(\tau)| < C$ for all
$\tau > 0$ and some constant $C > 0$. -/
theorem bounded_of_boundedCaputoIVP
    {α β b ξ₀ q : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {x h φ₁ φ₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hα : α < 1)
    (hf5 : CondC5 f)
    (hq : 1 / (α - β) < q)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ : ℝ ↦ h τ ^ q) (Ioi 0))
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_nonneg : ∀ r ≥ 0, 0 ≤ φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_nonneg : ∀ r ≥ 0, 0 ≤ φ₂ r)
    (hf_bound : ∀ τ > 0, ∀ u v : ℝ,
      |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v|)
    (hξ₀ : 0 < ξ₀)
    (hdiv : Tendsto (ODE.bihariPrimitive
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) atTop atTop)
    (hx : IsBoundedCaputoIVP α β b f x) :
    ∃ C > 0, ∀ τ > 0, |x τ| ≤ C ∧ |caputoDerivUnitOrder β 0 x τ| < C := by
  have hq1 : 1 < q := one_lt_of_one_div_sub_lt hβ hβα hα hq
  obtain ⟨r₁, hr₁_gt, hφ₁R₁, hφ₂R₁, hdiv'⟩ := exists_pos_witness_of_tendsto_bihariPrimitive
    hq1 hξ₀ hφ₁_mono hφ₁_nonneg hφ₂_mono hφ₂_nonneg hdiv
  let φ₁' : ℝ → ℝ := fun r ↦ max (φ₁ r) (φ₁ (r₁ ^ (1 / q)))
  let φ₂' : ℝ → ℝ := fun r ↦ max (φ₂ r) (φ₂ (r₁ ^ (1 / q)))
  have hφ₁'_cont : ContinuousOn φ₁' (Ici 0) := hφ₁_cont.sup continuousOn_const
  have hφ₁'_mono : MonotoneOn φ₁' (Ici 0) := fun a ha c hc hac ↦
    max_le_max (hφ₁_mono ha hc hac) le_rfl
  have hφ₁'_pos : ∀ r > 0, 0 < φ₁' r := fun r _ ↦ lt_of_lt_of_le hφ₁R₁ (le_max_right _ _)
  have hφ₁'_nn : ∀ r ≥ 0, 0 ≤ φ₁' r := fun r _ ↦ hφ₁R₁.le.trans (le_max_right _ _)
  have hφ₂'_cont : ContinuousOn φ₂' (Ici 0) := hφ₂_cont.sup continuousOn_const
  have hφ₂'_mono : MonotoneOn φ₂' (Ici 0) := fun a ha c hc hac ↦
    max_le_max (hφ₂_mono ha hc hac) le_rfl
  have hφ₂'_pos : ∀ r > 0, 0 < φ₂' r := fun r _ ↦ lt_of_lt_of_le hφ₂R₁ (le_max_right _ _)
  have hφ₂'_nn : ∀ r ≥ 0, 0 ≤ φ₂' r := fun r _ ↦ hφ₂R₁.le.trans (le_max_right _ _)
  have hf_bound' : ∀ τ > 0, ∀ u v : ℝ,
      |f τ u v| ≤ τ ^ (1 / q - α) * h τ * φ₁' |u| * φ₂' |v| := by
    intro τ hτ u v
    have hcoeff : 0 ≤ τ ^ (1 / q - α) * h τ :=
      mul_nonneg (Real.rpow_nonneg hτ.le _) (hh_nonneg τ hτ.le)
    have h1 : φ₁ |u| ≤ φ₁' |u| := le_max_left _ _
    have h2 : φ₂ |v| ≤ φ₂' |v| := le_max_left _ _
    calc |f τ u v|
        ≤ τ ^ (1 / q - α) * h τ * φ₁ |u| * φ₂ |v| := hf_bound τ hτ u v
      _ ≤ τ ^ (1 / q - α) * h τ * φ₁' |u| * φ₂ |v| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcoeff)
            (hφ₂_nonneg _ (abs_nonneg v))
      _ ≤ τ ^ (1 / q - α) * h τ * φ₁' |u| * φ₂' |v| :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hcoeff (hφ₁'_nn _ (abs_nonneg u)))
  exact bounded_of_boundedCaputoIVP_core hβ hβα hα hq hh_cont hh_nonneg hh_int
    hφ₁'_cont hφ₁'_mono hφ₁'_pos hφ₂'_cont hφ₂'_mono hφ₂'_pos (hξ₀.trans hr₁_gt) hdiv' hx.1
    (boundedCaputoIVP_envelope hβ hβα hα zero_lt_one hf5 hq hh_cont hh_nonneg
      hφ₁'_cont hφ₁'_nn hφ₂'_cont hφ₂'_nn hf_bound' hx)

end BoundednessTheorem

end Papers.arxiv_2011_09562
