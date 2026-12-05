module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishor D. Kucche, Sagar T. Sutar, "Analysis
   of Nonlinear Fractional Differential Equations Involving Atangana-Baleanu-Caputo Derivative",
   arXiv:2007.09132, https://arxiv.org/abs/2007.09132, DOI:
   https://doi.org/10.1016/j.chaos.2020.110556. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09132.LocalExistence

/-!
# Extremal Solutions for Atangana–Baleanu–Caputo FDEs (`arXiv:2007.09132v1`)

Formalizes Section 5, Theorem 5.4 (lines 551–623 of
`main.tex`) of Kishor D. Kucche and Sagar T. Sutar, *Analysis of
Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative*,
`arXiv:2007.09132v1`, on the existence of maximal and minimal (extremal) solutions on
$[0, \beta_0]$ together with discrepancy analysis and non-constant intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2007_09132.extremalExistenceHorizon`,
  `Papers.arxiv_2007_09132.extremalExistenceHorizon_def`,
  `Papers.arxiv_2007_09132.extremalExistenceHorizon_le`,
  `Papers.arxiv_2007_09132.extremalExistenceHorizon_pos`,
  `Papers.arxiv_2007_09132.extremalExistenceHorizon_le_localExistenceHorizon`: extremal-solution
  horizon $\beta_0 = \min\bigl(T, [(b B(\alpha) - (2M + b)(1 - \alpha))\Gamma(\alpha) /
  (2M + b)]^{1 / \alpha}\bigr)$, positivity, and comparison with `localExistenceHorizon`.
- `Papers.arxiv_2007_09132.not_exists_extremal_abCFDESolutionOn_of_inconsistent`,
  `Papers.arxiv_2007_09132.not_exists_perturbed_abCFDESolutionOn_of_zero_rhs`: counterexample
  to Theorem 5.4 without initial consistency $f(0, \omega_0) = 0$ and refutation of the
  $\varepsilon$-perturbed initial value problem (5.12)–(5.13) when
  $f(0, \omega_0 + \varepsilon) = 0$.
- `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_lt_of_extremalExistenceHorizon`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_le_of_extremalExistenceHorizon`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.eqOn_of_extremalExistenceHorizon`,
  `Papers.arxiv_2007_09132.exists_extremal_abCFDESolutionOn`,
  `Papers.arxiv_2007_09132.exists_extremal_abCFDESolutionOn_witness`: strict cylinder invariance
  for every solution on $[0, \beta_0]$, uniqueness on $[0, \beta_0]$, sharp repaired existence of
  maximal and minimal solutions on $[0, \beta_0]$, and a non-constant trigonometric witness.

## Source correspondence

* `main.tex`:
  - Section 5, Theorem 5.4 (lines 551–553) and Equations (5.12)–(5.13) (lines 557–623):
    `Papers.arxiv_2007_09132.extremalExistenceHorizon`,
    `Papers.arxiv_2007_09132.extremalExistenceHorizon_def`,
    `Papers.arxiv_2007_09132.extremalExistenceHorizon_le`,
    `Papers.arxiv_2007_09132.extremalExistenceHorizon_pos`,
    `Papers.arxiv_2007_09132.extremalExistenceHorizon_le_localExistenceHorizon`,
    `Papers.arxiv_2007_09132.not_exists_extremal_abCFDESolutionOn_of_inconsistent`,
    `Papers.arxiv_2007_09132.not_exists_perturbed_abCFDESolutionOn_of_zero_rhs`,
    `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_lt_of_extremalExistenceHorizon`,
    `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_le_of_extremalExistenceHorizon`,
    `Papers.arxiv_2007_09132.IsABCFDESolutionOn.eqOn_of_extremalExistenceHorizon`,
    `Papers.arxiv_2007_09132.exists_extremal_abCFDESolutionOn`,
    `Papers.arxiv_2007_09132.exists_extremal_abCFDESolutionOn_witness`.

## Formalization notes

1. **Missing initial-value consistency in Theorem 5.4 (lines 551–553,
   `arXiv:2007.09132v1`)**: Theorem 5.4 inherits the hypotheses of Theorem 5.2 (via Theorem 5.3)
   and omits the initial consistency condition $f(0, \omega_0) = 0$. For the smooth affine
   nonlinearity $f(\tau, x) = \frac{1}{2} + \frac{\tau + x}{10}$ with $T = 1$, $\alpha = 1 / 2$,
   $B \equiv 1$, $\omega_0 = 0$, $b = 4$, $M = 1$, and $L_1 = L_2 = 1 / 10$, every stated
   hypothesis holds (including $(2M + b)(1 - \alpha) = 3 < 4 = b B(\alpha)$ and $\beta_0 > 0$),
   yet no solution—and hence no extremal solution—exists on $[0, \beta_0]$
   (`Papers.arxiv_2007_09132.not_exists_extremal_abCFDESolutionOn_of_inconsistent`).
2. **Nonexistence of the $\varepsilon$-perturbed solution in the proof of Theorem 5.4 (lines
   557–622, `arXiv:2007.09132v1`)**: Equations (5.12)–(5.13) perturb the problem to
   ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha
   \omega(\tau) = f(\tau, \omega(\tau)) + \varepsilon$ with $\omega(0) = \omega_0 + \varepsilon$
   for $0 < \varepsilon \le b / 2$. Whenever $f(0, \omega_0 + \varepsilon) = 0$ (for example,
   $f \equiv 0$ or $f(\tau, x) = \tau g(x)$), the perturbed right-hand side evaluates to
   $\varepsilon > 0$ at $(0, \omega_0 + \varepsilon)$, violating initial consistency; thus no
   $H^1(0, \beta_0) \cap C([0, \beta_0])$ solution of (5.12)–(5.13) exists on $[0, \beta_0]$ for
   any $\beta_0 \ge 0$
   (`Papers.arxiv_2007_09132.not_exists_perturbed_abCFDESolutionOn_of_zero_rhs`).
   Under $f(0, \omega_0) = 0$, $0 \le b$, $(2M + b)(1 - \alpha) < b B(\alpha)$, and Theorem 5.2's
   sub-critical Lipschitz bound $L_2 < B(\alpha) / (1 - \alpha)$ on `abCylinder T ω₀ b`, a
   first-exit-time Volterra estimate proves every solution on $[0, \beta_0]$ stays strictly inside
   `abCylinder T ω₀ b` (`IsABCFDESolutionOn.abs_sub_le_of_extremalExistenceHorizon`), whence the
   unique solution is both maximal and minimal (`exists_extremal_abCFDESolutionOn`).
-/

public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Extremal Existence Horizon $\beta_0$ -/

section Horizon

/-- Extremal-solution horizon
$\beta_0 = \min\bigl(T, [(b B(\alpha) - (2M + b)(1 - \alpha)) \Gamma(\alpha) /
(2M + b)]^{1 / \alpha}\bigr)$. -/
noncomputable def extremalExistenceHorizon (B : ℝ → ℝ) (α T b M : ℝ) : ℝ :=
  min T (((b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b)) ^ (1 / α))

/-- Definitional unfolding of `Papers.arxiv_2007_09132.extremalExistenceHorizon`. -/
lemma extremalExistenceHorizon_def (B : ℝ → ℝ) (α T b M : ℝ) :
    extremalExistenceHorizon B α T b M =
      min T (((b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b)) ^ (1 / α)) :=
  (rfl)

/-- `extremalExistenceHorizon B α T b M` never exceeds the ambient horizon `T`. -/
theorem extremalExistenceHorizon_le (B : ℝ → ℝ) (α T b M : ℝ) :
    extremalExistenceHorizon B α T b M ≤ T :=
  min_le_left _ _

/-- Strict positivity of `extremalExistenceHorizon B α T b M` when $T > 0$, $0 < \alpha < 1$,
$B(\alpha) > 0$, $M \ge 0$, $b \ge 0$, and $(2M + b)(1 - \alpha) < b B(\alpha)$ (which forces
$b > 0$). -/
theorem extremalExistenceHorizon_pos {B : ℝ → ℝ} {α T b M : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hbM : (2 * M + b) * (1 - α) < b * B α) :
    0 < extremalExistenceHorizon B α T b M := by
  rw [extremalExistenceHorizon_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2Mb_nn : 0 ≤ (2 * M + b) * (1 - α) := mul_nonneg (by linarith) h1α.le
  have hb_pos : 0 < b := (mul_pos_iff_of_pos_right hB).mp (h2Mb_nn.trans_lt hbM)
  have h2Mb_pos : 0 < 2 * M + b := by linarith
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hrad : 0 < (b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b) :=
    div_pos (mul_pos (sub_pos.mpr hbM) hG) h2Mb_pos
  exact lt_min hT (Real.rpow_pos_of_pos hrad _)

/-- Under $M > 0$, $b > 0$, $\alpha > 0$, $B(\alpha) > 0$, and
$(2M + b)(1 - \alpha) < b B(\alpha)$, the extremal existence horizon does not exceed the local
existence horizon: `extremalExistenceHorizon B α T b M ≤ localExistenceHorizon B α T b M`. -/
theorem extremalExistenceHorizon_le_localExistenceHorizon {B : ℝ → ℝ} {α T b M : ℝ}
    (hα0 : 0 < α) (hB : 0 < B α) (hM : 0 < M) (hb : 0 < b)
    (hbM : (2 * M + b) * (1 - α) < b * B α) :
    extremalExistenceHorizon B α T b M ≤ localExistenceHorizon B α T b M := by
  rw [extremalExistenceHorizon_def, localExistenceHorizon_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have h2Mb_pos : 0 < 2 * M + b := by linarith
  have hdiv : b * B α / (2 * M + b) ≤ b * B α / M :=
    div_le_div_of_nonneg_left (mul_pos hb hB).le hM (by linarith)
  have hrad_le :
      (b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b) ≤
        Real.Gamma α * (b * B α - M * (1 - α)) / M := by
    have hlhs : (b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b) =
        Real.Gamma α * (b * B α / (2 * M + b) - (1 - α)) := by
      field_simp [h2Mb_pos.ne']
    have hrhs : Real.Gamma α * (b * B α - M * (1 - α)) / M =
        Real.Gamma α * (b * B α / M - (1 - α)) := by
      field_simp [hM.ne']
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hdiv _) hG.le
  have hrad_nn : 0 ≤ (b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b) :=
    div_nonneg (mul_nonneg (sub_pos.mpr hbM).le hG.le) h2Mb_pos.le
  exact min_le_min le_rfl (Real.rpow_le_rpow hrad_nn hrad_le (one_div_pos.mpr hα0).le)

end Horizon

/-! ### Part 2: Inconsistency Counterexample and Perturbed-IVP Refutation -/

section ErrataCounterexamples

/-- Counterexample without the initial consistency condition $f(0, \omega_0) = 0$: for $T = 1$,
$\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, $b = 4$, $M = 1$, $L_1 = L_2 = 1 / 10$, and the
smooth affine nonlinearity $f(\tau, x) = \frac{1}{2} + \frac{\tau + x}{10}$, all remaining
hypotheses hold with $\beta_0 = \text{extremalExistenceHorizon } B\,\alpha\,T\,b\,M > 0$, yet no
solution—and hence no extremal solution pair—exists on $[0, \beta_0]$. -/
theorem not_exists_extremal_abCFDESolutionOn_of_inconsistent :
    let B : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let T : ℝ := 1
    let ω₀ : ℝ := 0
    let b : ℝ := 4
    let M : ℝ := 1
    let L₁ : ℝ := 1 / 10
    let L₂ : ℝ := 1 / 10
    let f : ℝ → ℝ → ℝ := fun τ x ↦ 1 / 2 + (τ + x) / 10
    IsABNormalization B ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      0 ≤ M ∧
      0 ≤ b ∧
      (2 * M + b) * (1 - α) < b * B α ∧
      L₂ < B α / (1 - α) ∧
      (∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M) ∧
      (∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
        |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|) ∧
      0 < extremalExistenceHorizon B α T b M ∧
      (¬ ∃ ω : ℝ → ℝ,
        IsABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ ω) ∧
      ¬ ∃ η ξ : ℝ → ℝ,
        IsExtremalABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ η ξ := by
  dsimp only
  have hf_cd : ContDiff ℝ 1
      (Function.uncurry fun (τ : ℝ) (x : ℝ) ↦ (1 : ℝ) / 2 + (τ + x) / 10) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1 : ℝ) / 2 + (p.1 + p.2) / 10)
    fun_prop
  have hf_bdd : ∀ p ∈ abCylinder 1 0 4, |(1 : ℝ) / 2 + (p.1 + p.2) / 10| ≤ 1 := fun p hp ↦ by
    rw [mem_abCylinder_iff, sub_zero, abs_le] at hp
    rw [abs_le]
    constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hf_lip : ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      |(1 / 2 + (τ₁ + x) / 10) - (1 / 2 + (τ₂ + y) / 10)| ≤
        (1 / 10) * |τ₁ - τ₂| + (1 / 10) * |x - y| := by
    intro τ₁ _ τ₂ _ x y
    rw [show (1 : ℝ) / 2 + (τ₁ + x) / 10 - (1 / 2 + (τ₂ + y) / 10) =
        (1 / 10) * (τ₁ - τ₂) + (1 / 10) * (x - y) by ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)])
  have hβ_pos : 0 < extremalExistenceHorizon (fun _ ↦ 1) (1 / 2) 1 4 1 :=
    extremalExistenceHorizon_pos zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_le_one
      (by norm_num) (by norm_num)
  have hno : ¬ ∃ ω : ℝ → ℝ,
      IsABCFDESolutionOn (fun _ ↦ 1) (1 / 2) (extremalExistenceHorizon (fun _ ↦ 1) (1 / 2) 1 4 1)
        (fun τ x ↦ 1 / 2 + (τ + x) / 10) 0 ω := by
    rintro ⟨ω, hω⟩
    obtain ⟨-, hderiv, h0⟩ := isABCFDESolutionOn_iff.mp hω
    have hcons := hderiv 0 ⟨le_rfl, hβ_pos.le⟩
    rw [atanganaBaleanuCaputoDeriv_same, h0] at hcons
    norm_num at hcons
  exact ⟨isABNormalization_const_one, hf_cd, zero_le_one, by norm_num, by norm_num, by norm_num,
    hf_bdd, hf_lip, hβ_pos, hno, fun ⟨η, _, hη⟩ ↦ hno ⟨η, hη.1.1⟩⟩

/-- Refutation of the $\varepsilon$-perturbed auxiliary initial value problem: for any
$\beta_0 \ge 0$ and $\varepsilon > 0$, if $f(0, \omega_0 + \varepsilon) = 0$ (for example,
$f \equiv 0$ or $f(\tau, x) = \tau g(x)$), then the perturbed problem
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = f(\tau, \omega(\tau)) + \varepsilon$
with $\omega(0) = \omega_0 + \varepsilon$ admits no solution on $[0, \beta_0]$. -/
theorem not_exists_perturbed_abCFDESolutionOn_of_zero_rhs
    {B : ℝ → ℝ} {α β₀ ω₀ ε : ℝ} {f : ℝ → ℝ → ℝ}
    (hβ : 0 ≤ β₀) (hε : 0 < ε) (hf0 : f 0 (ω₀ + ε) = 0) :
    ¬ ∃ ω : ℝ → ℝ, IsABCFDESolutionOn B α β₀ (fun τ x ↦ f τ x + ε) (ω₀ + ε) ω := by
  rintro ⟨ω, hω⟩
  obtain ⟨-, hderiv, h0⟩ := isABCFDESolutionOn_iff.mp hω
  have hcons := hderiv 0 ⟨le_rfl, hβ⟩
  rw [atanganaBaleanuCaputoDeriv_same, h0, hf0, zero_add] at hcons
  exact hε.ne hcons

end ErrataCounterexamples

/-! ### Part 3: Cylinder Invariance, Uniqueness, Extremal Existence, and Witness -/

section ExtremalExistence

/-- Every solution of the Atangana–Baleanu–Caputo initial value problem on $[0, \beta_0]$
($\beta_0 = \text{extremalExistenceHorizon } B\,\alpha\,T\,b\,M$) remains strictly inside
the state cylinder: $|\omega(\tau) - \omega_0| < b$ for all $\tau \in [0, \beta_0]$. -/
theorem IsABCFDESolutionOn.abs_sub_lt_of_extremalExistenceHorizon
    {B : ℝ → ℝ} {α T ω₀ b M : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (h : IsABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ ω)
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hb : 0 ≤ b)
    (hbM : (2 * M + b) * (1 - α) < b * B α)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M) :
    ∀ τ ∈ Icc 0 (extremalExistenceHorizon B α T b M), |ω τ - ω₀| < b := by
  let β₀ : ℝ := extremalExistenceHorizon B α T b M
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hf_bdd (0, ω₀)
      (mem_abCylinder_iff.mpr ⟨⟨le_rfl, hT.le⟩, by simpa only [sub_self, abs_zero]⟩))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hb_pos : 0 < b := (mul_pos_iff_of_pos_right hB).mp
    ((mul_nonneg (by linarith : 0 ≤ 2 * M + b) h1α.le).trans_lt hbM)
  have h2Mb_pos : 0 < 2 * M + b := by linarith
  have hβ₀_pos : 0 < β₀ := extremalExistenceHorizon_pos hT hα0 hα1 hB hM0 hb hbM
  have hβ₀_le_T : β₀ ≤ T := extremalExistenceHorizon_le B α T b M
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  obtain ⟨hω_volt, -⟩ := h.isABVolterraSolutionOn hβ₀_pos.le hα0 hα1 hB
  obtain ⟨hω_cont, hω_eq⟩ := isABVolterraSolutionOn_iff.mp hω_volt
  have hω0 : ω 0 = ω₀ := (isABCFDESolutionOn_iff.mp h).2.2
  intro τ₁ hτ₁
  by_contra! hnot
  let φ : ℝ → ℝ := fun τ ↦ |ω (max 0 (min β₀ τ)) - ω₀|
  have hφ_cont : Continuous φ :=
    ((hω_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hβ₀_pos.le (min_le_left _ _)⟩).sub
      continuous_const).abs
  let s : Set ℝ := Icc 0 β₀ ∩ φ ⁻¹' Ici b
  have hs_eq : ∀ {τ : ℝ}, τ ∈ Icc 0 β₀ → (τ ∈ s ↔ b ≤ |ω τ - ω₀|) := fun {τ} hτ ↦ by
    simp [s, φ, hτ.1, hτ.2]
  have hs_closed : IsClosed s := isClosed_Icc.inter (isClosed_Ici.preimage hφ_cont)
  have hs_ne : s.Nonempty := ⟨τ₁, (hs_eq hτ₁).mpr hnot⟩
  have hs_bdd : BddBelow s := ⟨0, fun _ ht ↦ ht.1.1⟩
  let τstar : ℝ := sInf s
  have hτstar_mem : τstar ∈ s := hs_closed.csInf_mem hs_ne hs_bdd
  have hτstar_Icc : τstar ∈ Icc 0 β₀ := hτstar_mem.1
  have hτstar_ge : b ≤ |ω τstar - ω₀| := (hs_eq hτstar_Icc).mp hτstar_mem
  have hτstar_pos : 0 < τstar := by
    refine lt_of_le_of_ne hτstar_Icc.1 fun hzero ↦ ?_
    have hb_le0 : b ≤ |ω 0 - ω₀| := hzero ▸ hτstar_ge
    rw [hω0, sub_self, abs_zero] at hb_le0
    linarith
  have h_before : ∀ σ ∈ Ico 0 τstar, |ω σ - ω₀| < b := fun σ hσ ↦ by
    by_contra! hge
    have hmem : σ ∈ s := (hs_eq ⟨hσ.1, hσ.2.le.trans hτstar_Icc.2⟩).mpr hge
    exact (csInf_le hs_bdd hmem).not_gt hσ.2
  have hτstar_le : |ω τstar - ω₀| ≤ b := by
    have hnhds : Icc 0 β₀ ∈ 𝓝[<] τstar :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hτstar_pos)
        fun σ hσ ↦ ⟨hσ.1.le, hσ.2.le.trans hτstar_Icc.2⟩
    have hcont_abs : ContinuousOn (fun σ ↦ |ω σ - ω₀|) (Icc 0 β₀) :=
      (hω_cont.sub continuousOn_const).abs
    have htend : Tendsto (fun σ ↦ |ω σ - ω₀|) (𝓝[<] τstar) (𝓝 |ω τstar - ω₀|) :=
      (hcont_abs.continuousWithinAt hτstar_Icc).mono_of_mem_nhdsWithin hnhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hτstar_pos] with σ hσ
    exact (h_before σ (Ioo_subset_Ico_self hσ)).le
  have hcyl_star : ∀ σ ∈ Icc 0 τstar, |ω σ - ω₀| ≤ b := fun σ hσ ↦ by
    rcases eq_or_lt_of_le hσ.2 with rfl | hlt
    · exact hτstar_le
    · exact (h_before σ ⟨hσ.1, hlt⟩).le
  have hg_bdd : ∀ σ ∈ Icc 0 τstar, |f σ (ω σ)| ≤ M := fun σ hσ ↦
    hf_bdd (σ, ω σ) (mem_abCylinder_iff.mpr
      ⟨⟨hσ.1, (hσ.2.trans hτstar_Icc.2).trans hβ₀_le_T⟩, hcyl_star σ hσ⟩)
  let rad : ℝ := (b * B α - (2 * M + b) * (1 - α)) * Real.Gamma α / (2 * M + b)
  have hrad_pos : 0 < rad := div_pos (mul_pos (sub_pos.mpr hbM) hG) h2Mb_pos
  have hτstar_pow_le : τstar ^ α ≤ rad := by
    have hβ₀_le_rad : β₀ ≤ rad ^ (1 / α) := by
      dsimp [β₀, rad]
      rw [extremalExistenceHorizon_def]
      exact min_le_right _ _
    calc τstar ^ α
        ≤ (rad ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow hτstar_Icc.1 (hτstar_Icc.2.trans hβ₀_le_rad) hα0.le
      _ = rad := by rw [← Real.rpow_mul hrad_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hrl_norm := norm_riemannLiouvilleIntegral_le (α := α) (a := 0) (x := τstar) (M := M)
    hα0 hτstar_Icc.1 fun σ hσ ↦ by
      rw [Real.norm_eq_abs]
      exact hg_bdd σ ⟨hσ.1.le, hσ.2.le⟩
  rw [Real.norm_eq_abs, sub_zero, Real.Gamma_add_one hα0.ne'] at hrl_norm
  have hω_sub : ω τstar - ω₀ =
      (1 - α) / B α * f τstar (ω τstar) +
        α / B α * riemannLiouvilleIntegral α 0 (fun σ ↦ f σ (ω σ)) τstar := by
    have h1 := sub_eq_iff_eq_add'.mpr (hω_eq τstar hτstar_Icc)
    rw [atanganaBaleanuIntegral_def] at h1
    simpa only [smul_eq_mul] using h1
  have hstep1 : |ω τstar - ω₀| ≤
      (1 - α) / B α * M + (α / B α) * (M * τstar ^ α / (α * Real.Gamma α)) := by
    rw [hω_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (div_pos h1α hB), abs_of_pos (div_pos hα0 hB)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hg_bdd τstar ⟨hτstar_Icc.1, le_rfl⟩) (div_pos h1α hB).le)
      (mul_le_mul_of_nonneg_left hrl_norm (div_pos hα0 hB).le)
  have hstep2 : (1 - α) / B α * M + (α / B α) * (M * τstar ^ α / (α * Real.Gamma α)) ≤
      (1 - α) * M / B α + M / (B α * Real.Gamma α) * rad := by
    rw [show (1 - α) / B α * M + (α / B α) * (M * τstar ^ α / (α * Real.Gamma α)) =
        (1 - α) * M / B α + M / (B α * Real.Gamma α) * τstar ^ α by
      field_simp [hα0.ne', hB.ne', hG.ne']]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left hτstar_pow_le (div_nonneg hM0 (mul_pos hB hG).le)) _
  have hstep3 : (1 - α) * M / B α + M / (B α * Real.Gamma α) * rad = M * b / (2 * M + b) := by
    dsimp [rad]
    field_simp [hB.ne', hG.ne', h2Mb_pos.ne']
    ring
  have hlt_b : M * b / (2 * M + b) < b := by
    rw [div_lt_iff₀ h2Mb_pos]
    nlinarith [hb_pos, hM0]
  linarith [hstep1, hstep2, hstep3, hlt_b, hτstar_ge]

/-- Every solution of the Atangana–Baleanu–Caputo initial value problem on $[0, \beta_0]$
($\beta_0 = \text{extremalExistenceHorizon } B\,\alpha\,T\,b\,M$) remains inside
`abCylinder T ω₀ b`: $|\omega(\tau) - \omega_0| \le b$ for all $\tau \in [0, \beta_0]$. -/
theorem IsABCFDESolutionOn.abs_sub_le_of_extremalExistenceHorizon
    {B : ℝ → ℝ} {α T ω₀ b M : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (h : IsABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ ω)
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hb : 0 ≤ b)
    (hbM : (2 * M + b) * (1 - α) < b * B α)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M) :
    ∀ τ ∈ Icc 0 (extremalExistenceHorizon B α T b M), |ω τ - ω₀| ≤ b :=
  fun τ hτ ↦ (h.abs_sub_lt_of_extremalExistenceHorizon hT hα0 hα1 hB hb hbM hf_bdd τ hτ).le

/-- Uniqueness on $[0, \beta_0]$ ($\beta_0 = \text{extremalExistenceHorizon } B\,\alpha\,T\,b\,M$)
for solutions of the Atangana–Baleanu–Caputo initial value problem under boundedness and the
sub-critical Lipschitz bound $L_2 < B(\alpha) / (1 - \alpha)$ on `abCylinder T ω₀ b`. -/
theorem IsABCFDESolutionOn.eqOn_of_extremalExistenceHorizon
    {B : ℝ → ℝ} {α T ω₀ b M L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h₁ : IsABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ ω₁)
    (h₂ : IsABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ ω₂)
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hb : 0 ≤ b)
    (hbM : (2 * M + b) * (1 - α) < b * B α)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|) :
    EqOn ω₁ ω₂ (Icc 0 (extremalExistenceHorizon B α T b M)) := by
  have hβ₀_le_T : extremalExistenceHorizon B α T b M ≤ T :=
    extremalExistenceHorizon_le B α T b M
  have hcyl₁ := h₁.abs_sub_le_of_extremalExistenceHorizon hT hα0 hα1 hB hb hbM hf_bdd
  have hcyl₂ := h₂.abs_sub_le_of_extremalExistenceHorizon hT hα0 hα1 hB hb hbM hf_bdd
  have hsub : ∀ {p : ℝ × ℝ},
      p ∈ abCylinder (extremalExistenceHorizon B α T b M) ω₀ b → p ∈ abCylinder T ω₀ b :=
    fun {p} hp ↦ by
      rw [mem_abCylinder_iff] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hβ₀_le_T⟩, hp.2⟩
  exact h₁.eqOn_of_mem_abCylinder h₂ hα0 hα1 hB hcyl₁ hcyl₂ hL₂
    fun _ hp _ hq ↦ hf_lip _ (hsub hp) _ (hsub hq)

/-- Sharp repaired existence of extremal (maximal and minimal) solutions on $[0, \beta_0]$
($\beta_0 = \text{extremalExistenceHorizon } B\,\alpha\,T\,b\,M$): suppose $T > 0$,
$0 < \alpha < 1$, $B(\alpha) > 0$, $b \ge 0$, $(2M + b)(1 - \alpha) < b B(\alpha)$,
$|f| \le M$ on `abCylinder T ω₀ b`, $f$ satisfies the sub-critical Lipschitz bound on
`abCylinder T ω₀ b` with $L_2 < B(\alpha) / (1 - \alpha)$, and $f(0, \omega_0) = 0$. Then there
exists an extremal solution pair $(\eta, \xi)$ on $[0, \beta_0]$ with $\eta$ remaining inside
`abCylinder T ω₀ b`. -/
theorem exists_extremal_abCFDESolutionOn
    {B : ℝ → ℝ} {α T ω₀ b M L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hb : 0 ≤ b) (hbM : (2 * M + b) * (1 - α) < b * B α)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    (hf0 : f 0 ω₀ = 0) :
    ∃ η ξ : ℝ → ℝ,
      IsExtremalABCFDESolutionOn B α (extremalExistenceHorizon B α T b M) f ω₀ η ξ ∧
        ∀ τ ∈ Icc 0 (extremalExistenceHorizon B α T b M), |η τ - ω₀| ≤ b := by
  let β₀ : ℝ := extremalExistenceHorizon B α T b M
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hf_bdd (0, ω₀)
      (mem_abCylinder_iff.mpr ⟨⟨le_rfl, hT.le⟩, by simpa only [sub_self, abs_zero]⟩))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hb_pos : 0 < b := (mul_pos_iff_of_pos_right hB).mp
    ((mul_nonneg (by linarith : 0 ≤ 2 * M + b) h1α.le).trans_lt hbM)
  have hβ₀_pos : 0 < β₀ := extremalExistenceHorizon_pos hT hα0 hα1 hB hM0 hb hbM
  have hβ₀_le_T : β₀ ≤ T := extremalExistenceHorizon_le B α T b M
  have hex_sol : ∃ η : ℝ → ℝ, IsABCFDESolutionOn B α β₀ f ω₀ η := by
    rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
    · refine ⟨fun _ ↦ ω₀, isABCFDESolutionOn_iff.mpr ⟨memSobolevH1Icc_const 0 β₀ ω₀,
        fun τ hτ ↦ ?_, rfl⟩⟩
      rw [atanganaBaleanuCaputoDeriv_const]
      have hmem : (τ, ω₀) ∈ abCylinder T ω₀ b := mem_abCylinder_iff.mpr
        ⟨⟨hτ.1, hτ.2.trans hβ₀_le_T⟩, by simpa only [sub_self, abs_zero] using hb⟩
      have hbd := hf_bdd (τ, ω₀) hmem
      rw [← hM_zero] at hbd
      exact (abs_nonpos_iff.mp hbd).symm
    · have hMb : M * (1 - α) < b * B α := by
        have hlt : M * (1 - α) < (2 * M + b) * (1 - α) :=
          mul_lt_mul_of_pos_right (by linarith) h1α
        exact hlt.trans hbM
      have hβ₀_le_loc : β₀ ≤ localExistenceHorizon B α T b M :=
        extremalExistenceHorizon_le_localExistenceHorizon hα0 hB hM_pos hb_pos hbM
      obtain ⟨η, hη, -⟩ :=
        exists_local_abCFDESolutionOn hT hα0 hα1 hB hM_pos hMb hf_bdd hL₂ hf_lip hf0
      exact ⟨η, hη.mono hβ₀_pos.le hβ₀_le_loc⟩
  obtain ⟨η, hη⟩ := hex_sol
  have hη_cyl := hη.abs_sub_le_of_extremalExistenceHorizon hT hα0 hα1 hB hb hbM hf_bdd
  have hmax : IsMaximalABCFDESolutionOn B α β₀ f ω₀ η := by
    rw [isMaximalABCFDESolutionOn_iff]
    refine ⟨hη, fun ω hω τ hτ ↦ ?_⟩
    exact (hω.eqOn_of_extremalExistenceHorizon hη hT hα0 hα1 hB hb hbM hf_bdd hL₂ hf_lip hτ).le
  have hmin : IsMinimalABCFDESolutionOn B α β₀ f ω₀ η := by
    rw [isMinimalABCFDESolutionOn_iff]
    refine ⟨hη, fun ω hω τ hτ ↦ ?_⟩
    exact (hη.eqOn_of_extremalExistenceHorizon hω hT hα0 hα1 hB hb hbM hf_bdd hL₂ hf_lip hτ).le
  exact ⟨η, η, isExtremalABCFDESolutionOn_iff.mpr ⟨hmax, hmin⟩, hη_cyl⟩

/-- Concrete non-constant intended-domain witness for repaired extremal solution existence: at
$T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 1$, $b = 2$, $M = 1 / 4$, and the nonlinear
trigonometric right-hand side $f(\tau, x) = \frac{\tau \sin x}{4}$, the extremal existence horizon
$\beta_0 = \text{extremalExistenceHorizon } B\,\alpha\,T\,b\,M$ is strictly positive, an extremal
solution pair $(\eta, \xi)$ exists on $[0, \beta_0]$ with $\eta$ non-constant and staying inside
$|\eta(\tau) - 1| \le 2$, while every $\varepsilon$-perturbed initial value problem with
$\varepsilon > 0$ fails to admit any solution on $[0, \beta_0]$. -/
theorem exists_extremal_abCFDESolutionOn_witness :
    let B : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let T : ℝ := 1
    let ω₀ : ℝ := 1
    let b : ℝ := 2
    let M : ℝ := 1 / 4
    let f : ℝ → ℝ → ℝ := fun τ x ↦ (τ * Real.sin x) / 4
    let β₀ : ℝ := extremalExistenceHorizon B α T b M
    IsABNormalization B ∧
      (2 * M + b) * (1 - α) < b * B α ∧
      0 < β₀ ∧
      (∃ η ξ : ℝ → ℝ,
        IsExtremalABCFDESolutionOn B α β₀ f ω₀ η ξ ∧
          (∀ τ ∈ Icc 0 β₀, |η τ - ω₀| ≤ b) ∧
          (∃ τ ∈ Icc 0 β₀, η τ ≠ ω₀)) ∧
      (∀ ε : ℝ, 0 < ε →
        ¬ ∃ ω : ℝ → ℝ, IsABCFDESolutionOn B α β₀ (fun τ x ↦ f τ x + ε) (ω₀ + ε) ω) := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun τ x ↦ (τ * Real.sin x) / 4
  let β₀ : ℝ := extremalExistenceHorizon (fun _ ↦ 1) (1 / 2) 1 2 (1 / 4)
  have hβ₀_pos : 0 < β₀ :=
    extremalExistenceHorizon_pos zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num)
  have hf_bdd : ∀ p ∈ abCylinder 1 1 2, |f p.1 p.2| ≤ 1 / 4 := fun p hp ↦ by
    obtain ⟨⟨hp0, hp1⟩, -⟩ := mem_abCylinder_iff.mp hp
    dsimp [f]
    rw [abs_div, abs_mul, abs_of_nonneg hp0, show |(4 : ℝ)| = 4 by norm_num]
    have hsin : |Real.sin p.2| ≤ 1 := Real.abs_sin_le_one p.2
    linarith [show p.1 * |Real.sin p.2| ≤ 1 by nlinarith [abs_nonneg (Real.sin p.2)]]
  have hf_lip : ∀ p ∈ abCylinder 1 1 2, ∀ q ∈ abCylinder 1 1 2,
      |f p.1 p.2 - f q.1 q.2| ≤ (1 / 4) * |p.1 - q.1| + (1 / 4) * |p.2 - q.2| :=
    fun p _ q hq ↦ by
      obtain ⟨⟨hq0, hq1⟩, -⟩ := mem_abCylinder_iff.mp hq
      dsimp [f]
      rw [show (p.1 * Real.sin p.2) / 4 - (q.1 * Real.sin q.2) / 4 =
          ((p.1 - q.1) * Real.sin p.2) / 4 + (q.1 * (Real.sin p.2 - Real.sin q.2)) / 4 by ring]
      have hb1 : |((p.1 - q.1) * Real.sin p.2) / 4| ≤ (1 / 4) * |p.1 - q.1| := by
        rw [abs_div, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one p.2) (abs_nonneg (p.1 - q.1))]
      have hb2 : |(q.1 * (Real.sin p.2 - Real.sin q.2)) / 4| ≤ (1 / 4) * |p.2 - q.2| := by
        rw [abs_div, abs_mul, abs_of_nonneg hq0, show |(4 : ℝ)| = 4 by norm_num]
        have h1 : q.1 * |Real.sin p.2 - Real.sin q.2| ≤ 1 * |Real.sin p.2 - Real.sin q.2| :=
          mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
        linarith [Real.abs_sin_sub_sin_le p.2 q.2]
      exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  obtain ⟨η, ξ, hηξ, hη_cyl⟩ :=
    exists_extremal_abCFDESolutionOn (B := fun _ ↦ 1) (α := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) hf_bdd
      (by norm_num : (1 / 4 : ℝ) < 1 / (1 - 1 / 2)) hf_lip (by dsimp [f]; ring)
  have hη_nonconst : ∃ τ ∈ Icc 0 β₀, η τ ≠ 1 := by
    by_contra! hconst
    have hβ₀_mem : β₀ ∈ Icc 0 β₀ := ⟨hβ₀_pos.le, le_rfl⟩
    have hderiv := (isABCFDESolutionOn_iff.mp hηξ.1.1).2.1 β₀ hβ₀_mem
    rw [atanganaBaleanuCaputoDeriv_congr_Icc (fun τ hτ ↦ hconst τ hτ) hβ₀_mem,
      atanganaBaleanuCaputoDeriv_const, hconst β₀ hβ₀_mem] at hderiv
    dsimp [f] at hderiv
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith [div_pos (mul_pos hβ₀_pos hsin1) (by norm_num : (0 : ℝ) < 4)]
  refine ⟨isABNormalization_const_one, by norm_num, hβ₀_pos, ⟨η, ξ, hηξ, hη_cyl, hη_nonconst⟩,
    fun ε hε ↦ not_exists_perturbed_abCFDESolutionOn_of_zero_rhs hβ₀_pos.le hε (by ring)⟩

end ExtremalExistence

end Papers.arxiv_2007_09132
