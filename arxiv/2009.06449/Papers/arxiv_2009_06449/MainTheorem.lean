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

public import Papers.arxiv_2009_06449.DominatingSequence

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Probability.Process.Progressive

/-!
# Main Existence & Uniqueness Theorem and Lipschitz Special Case (Theorem 3.1 & Remark 3.5)

Formalizes Theorem 3.1 (`main.tex` lines 297–298, proof lines 467–537) and Remark 3.5 (line 539) of
Anas Dheyab Khalaf and Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
non-Lipschitz coefficients* (`arXiv:2009.06449v1`):

1. **Theorem 3.1 — Existence (`theorem_3_1_existence`)**:
   under Assumptions $H_1$–$H_2$, for any strongly `ℱ`-progressive initial process `φ` on `[0, T]`
   satisfying `sup_{t ≤ T} E‖φ(t)‖² ≤ Mφ`, there exists a strong $L^2$-progressive solution `x`
   (`IsVolterraJumpSDESolution`) of Eq. (1) on `[0, T]` to which the Picard iterates converge at
   every `t ≤ T` with quantitative Osgood error bound `E‖x^k(t) - x(t)‖² ≤ ψ_k(t) → 0`.
2. **Theorem 3.1 — Uniqueness (`theorem_3_1_uniqueness`,
   `theorem_3_1_uniqueness_indist_of_rightContinuous`)**:
   any two strong $L^2$-progressive solutions `x, y` of Eq. (1) on `[0, T]` satisfy
   `x(t) =ᵐ[P] y(t)` for every `t ≤ T` (via outer-$L^1$ Bihari–Osgood uniqueness on `[0, T]`), and
   sample-path indistinguishability on `[0, T]` whenever sample paths are almost surely
   right-continuous.
3. **Combined Theorem 3.1 & Norm-Monotone / Adapted Right-Continuous Variants**:
   `theorem_3_1_existence_and_uniqueness`, `theorem_3_1_of_norm_mono`, and
   `theorem_3_1_of_adapted_rightContinuous` combine existence, quantitative Picard convergence, and
   fixed-time `P`-almost-sure uniqueness under `sup_{t ≤ T} E‖φ(t)‖² ≤ Mφ`, norm-monotonicity
   `s ≤ t → ‖φ(s, ω)‖ ≤ ‖φ(t, ω)‖` (`φ(T) ∈ L²(P)`), and adapted right-continuous paths.
4. **Remark 3.5 (`remark_3_5_lipschitz_special_case`)**:
   deduces Lipschitz existence and uniqueness by specializing $H_2$ to the linear Osgood modulus
   `κ(r) = L max(r, 0)` (`L > 0`).

## Main declarations

* `Papers.arxiv_2009_06449.theorem_3_1_existence`,
  `Papers.arxiv_2009_06449.theorem_3_1_uniqueness`,
  `Papers.arxiv_2009_06449.theorem_3_1_uniqueness_indist_of_rightContinuous`,
  `Papers.arxiv_2009_06449.theorem_3_1_existence_and_uniqueness`,
  `Papers.arxiv_2009_06449.theorem_3_1_of_norm_mono`,
  `Papers.arxiv_2009_06449.theorem_3_1_of_adapted_rightContinuous`.
* `Papers.arxiv_2009_06449.remark_3_5_lipschitz_special_case`.

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Theorem 3.1 (lines 297–298, 467–537): `theorem_3_1_existence`, `theorem_3_1_uniqueness`,
    `theorem_3_1_uniqueness_indist_of_rightContinuous`, `theorem_3_1_existence_and_uniqueness`,
    `theorem_3_1_of_norm_mono`, `theorem_3_1_of_adapted_rightContinuous`.
  * Remark 3.5 (line 539): `remark_3_5_lipschitz_special_case`.

## Formalization notes

* Theorem 3.1 existence (`main.tex` lines 467–511): avoids Lemma 3.3–3.4's non-martingale Volterra
  Doob estimate, the linear overwrite `κ(η) = C₂ η` on `[0, v]` (line 411, treating
  `C₂ := 12 T̃ λ(t)` from line 408 as constant), and the non-autonomous restart from `[0, v]` to
  `[0, T]` (line 511) by constructing a strongly predictable global `L²((0, T] × Ω)` limit `v_lim`
  along a fast subsequence of the Picard iterates, applying one Picard step `x := 𝒯(v_lim)` to
  obtain a genuinely strongly `ℱ`-progressive solution, and passing to the limit in
  `E‖x^k(t) - x^m(t)‖² ≤ ψ_k(t)`.
* Theorem 3.1 uniqueness (`main.tex` lines 512–536): `main.tex` lines 515–534 use Cauchy–Schwarz,
  fixed-time Itô isometry (factor 3), Jensen's inequality, and Lemma 2.1 (Bihari) before jumping
  directly to the running supremum `E(sup_{0 ≤ s ≤ t} |x(s) - y(s)|²) = 0` without handling the
  outer `L²` weight `λ(t)` or sample-path right-continuity. Here `theorem_3_1_uniqueness` proves
  fixed-time `P`-almost-sure uniqueness `∀ t ≤ T, x t =ᵐ[P] y t` directly via `solution_diff_l2_le`
  and `bihari_osgood_outer_weight`, plus pathwise indistinguishability on `[0, T]` under
  sample-path right-continuity (`theorem_3_1_uniqueness_indist_of_rightContinuous`).
See `README.md` (`## Formalization Notes`) for full details.
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

section MainTheorem

private lemma exists_strictMono_le_inv_four_pow {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_tend : Tendsto a atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ j : ℕ, a (ns j) ≤ (1 / 4 : ℝ) ^ j := by
  have hpos (j : ℕ) : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
  have hex (j : ℕ) : ∃ N : ℕ, ∀ k ≥ N, a k ≤ (1 / 4 : ℝ) ^ j := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_tend ((1 / 4 : ℝ) ^ j) (hpos j)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)] at hlt
    exact hlt.le
  let N_fn (j : ℕ) : ℕ := Classical.choose (hex j)
  have hN_spec (j k : ℕ) (hk : N_fn j ≤ k) : a k ≤ (1 / 4 : ℝ) ^ j :=
    Classical.choose_spec (hex j) k hk
  let ns : ℕ → ℕ := Nat.rec (N_fn 0) (fun j prev ↦ max (N_fn (j + 1)) (prev + 1))
  have hns_strict : StrictMono ns := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ns j)) (le_max_right _ _)
  have hns_ge (j : ℕ) : N_fn j ≤ ns j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  exact ⟨ns, hns_strict, fun j ↦ hN_spec j (ns j) (hns_ge j)⟩

private lemma eLpNorm_two_le_of_integral_norm_sq_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {B : ℝ} (hB : 0 ≤ B)
    (hf : MemLp f 2 μ) (hle : ∫ a, ‖f a‖ ^ 2 ∂μ ≤ B ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal B := by
  have heq := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at heq
  rw [heq, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hB))

private lemma integral_norm_sq_eq_eLpNorm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ∫ a, ‖f a‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have heq := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at heq
  rw [heq, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma eLpNorm_two_tendsto_iff_integral_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E} (hf : ∀ j, MemLp (f j) 2 μ)
    (htend : Tendsto (fun j ↦ eLpNorm (f j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ a, ‖f j a‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have htr : Tendsto (fun j ↦ (eLpNorm (f j) 2 μ).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp
  have hsq : Tendsto (fun j ↦ (eLpNorm (f j) 2 μ).toReal ^ 2) atTop (𝓝 0) := by
    simpa using htr.pow 2
  exact hsq.congr fun j ↦ (integral_norm_sq_eq_eLpNorm_sq (hf j)).symm

private lemma osgood_linear_upper_bound {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) κ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    κ r ≤ κ δ + (κ δ / δ) * r := by
  have hκδ_nn : 0 ≤ κ δ := (hκ.2.2.2.1 δ hδ).le
  have hterm_nn : 0 ≤ (κ δ / δ) * r := mul_nonneg (div_nonneg hκδ_nn hδ.le) hr
  rcases le_or_gt r δ with hrδ | hδr
  · have h1 : κ r ≤ κ δ := hκ.2.1 hr hδ.le hrδ
    linarith
  · have hdiv_gt : 1 < r / δ := (one_lt_div hδ).mpr hδr
    have hmul : (r / δ) * δ = r := div_mul_cancel₀ r hδ.ne'
    have h1 := ODE.concave_mul_le_max_mul_one hconc hκ.2.1 hκ.2.2.1.ge
      (by positivity : 0 ≤ r / δ) hδ.le
    rw [hmul, max_eq_left hdiv_gt.le] at h1
    have h2 : (r / δ) * κ δ = (κ δ / δ) * r := by ring
    linarith [h1, h2, hκδ_nn]

private lemma tendsto_integral_osgood_of_tendsto_zero {κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ) (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) κ) (t : ℝ≥0)
    {g : ℕ → ℝ≥0 → ℝ}
    (hg_int : ∀ j, Integrable (g j) (TauCeti.Probability.timeMeasure t))
    (hg_nn : ∀ j s, 0 ≤ g j s)
    (hg_tend : Tendsto (fun j ↦ ∫ s, g j s ∂TauCeti.Probability.timeMeasure t) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ s, κ (g j s) ∂TauCeti.Probability.timeMeasure t) atTop (𝓝 0) := by
  have hκ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ κ r := by
    rw [← hκ.2.2.1]; exact hκ.2.1 self_mem_Ici hr hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont0 : ContinuousWithinAt κ (Set.Ici 0) 0 := hκ.1 0 self_mem_Ici
  rw [Metric.continuousWithinAt_iff] at hcont0
  have hη : 0 < ε / (2 * ((t : ℝ) + 1)) := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := hcont0 (ε / (2 * ((t : ℝ) + 1))) hη
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hκδ_lt : κ δ < ε / (2 * ((t : ℝ) + 1)) := by
    have hlt := hδ₀_spec (x := δ) hδ_pos.le (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_pos.le]; dsimp [δ]; linarith)
    rwa [hκ.2.2.1, Real.dist_eq, sub_zero, abs_of_nonneg (hκ_nn δ hδ_pos.le)] at hlt
  have htκδ : (t : ℝ) * κ δ ≤ ε / 2 := by
    have h1 : (t : ℝ) * κ δ ≤ ((t : ℝ) + 1) * (ε / (2 * ((t : ℝ) + 1))) := by
      have ht_le : (t : ℝ) ≤ (t : ℝ) + 1 := by linarith
      exact mul_le_mul ht_le hκδ_lt.le (hκ_nn δ hδ_pos.le) (by positivity)
    have h2 : ((t : ℝ) + 1) * (ε / (2 * ((t : ℝ) + 1))) = ε / 2 := by
      have hne : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hcoef_pos : 0 < κ δ / δ := div_pos (hκ.2.2.2.1 δ hδ_pos) hδ_pos
  have htarget_pos : 0 < (ε / 2) / (κ δ / δ) := div_pos (half_pos hε) hcoef_pos
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hg_tend ((ε / 2) / (κ δ / δ)) htarget_pos
  refine ⟨J, fun j hj ↦ ?_⟩
  have hκg_int : Integrable (fun s ↦ κ (g j s)) (TauCeti.Probability.timeMeasure t) :=
    integrable_osgood_comp_of_integrable hκ hconc (hg_int j) (hg_nn j)
  have hnn_int : 0 ≤ ∫ s, κ (g j s) ∂TauCeti.Probability.timeMeasure t :=
    integral_nonneg fun s ↦ hκ_nn (g j s) (hg_nn j s)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  have hlin_int : Integrable (fun s ↦ κ δ + (κ δ / δ) * g j s)
      (TauCeti.Probability.timeMeasure t) :=
    (integrable_const (κ δ)).add ((hg_int j).const_mul (κ δ / δ))
  have hle1 : (∫ s, κ (g j s) ∂TauCeti.Probability.timeMeasure t) ≤
      (t : ℝ) * κ δ + (κ δ / δ) * ∫ s, g j s ∂TauCeti.Probability.timeMeasure t := by
    have hm := integral_mono hκg_int hlin_int fun s ↦
      osgood_linear_upper_bound hκ hconc hδ_pos (hg_nn j s)
    have hmeas_t : (TauCeti.Probability.timeMeasure t).real Set.univ = (t : ℝ) := by
      rw [measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
    rwa [integral_add (integrable_const (κ δ)) ((hg_int j).const_mul (κ δ / δ)),
      integral_const, hmeas_t, smul_eq_mul, integral_const_mul] at hm
  have hgj_nn : 0 ≤ ∫ s, g j s ∂TauCeti.Probability.timeMeasure t :=
    integral_nonneg fun s ↦ hg_nn j s
  have hgj_lt : ∫ s, g j s ∂TauCeti.Probability.timeMeasure t < (ε / 2) / (κ δ / δ) := by
    have hlt := hJ j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hgj_nn] at hlt
  have hprod_lt : (κ δ / δ) * ∫ s, g j s ∂TauCeti.Probability.timeMeasure t < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hgj_lt hcoef_pos
    have h2 : (κ δ / δ) * ((ε / 2) / (κ δ / δ)) = ε / 2 := mul_div_cancel₀ _ hcoef_pos.ne'
    linarith
  linarith

/-- **Theorem 3.1 — Existence (`main.tex` lines 297–298, 467–512)**:
under Assumptions $H_1$–$H_2$, for any strongly `ℱ`-progressive initial process `φ` on `[0, T]` with
`E‖φ(s)‖² ≤ Mφ` (`s ≤ T`), there exists a strong $L^2$-progressive solution `x`
(`IsVolterraJumpSDESolution`) to Eq. (1) on `[0, T]` satisfying the uniform bound
`E‖x(t)‖² ≤ C₁` and quantitative Picard convergence `E‖x^k(t) - x(t)‖² ≤ ψ_k(t) → 0` for every
`t ≤ T`. -/
theorem theorem_3_1_existence {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ s ≤ T, MemLp (φ s) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ s ≤ T, ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ Mφ) :
    let C₁ := 4 * (1 + max Mφ 0) * Real.exp (12 * C * tildeT T ^ 2)
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      IsVolterraJumpSDESolution hW hc hN coef T φ x ∧
      (∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ C₁) ∧
      (∀ (k : ℕ) {t : ℝ≥0}, t ≤ T →
        ∫ ω, ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k t ω - x t ω‖ ^ 2 ∂P ≤
          dominatingPsi T C₁ lam κ k (t : ℝ)) ∧
      (∀ {t : ℝ≥0}, t ≤ T →
        Tendsto (fun k ↦ ∫ ω,
          ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k t ω - x t ω‖ ^ 2 ∂P)
          atTop (𝓝 0)) := by
  have := hN.isProbabilityMeasure
  intro C₁
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let xk (k : ℕ) := picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k
  have hxk_prog (k : ℕ) : IsStronglyProgressive ℱ (xk k) :=
    isStronglyProgressive_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k
  have hxk_lp_eval (k : ℕ) {s : ℝ≥0} (hs : s ≤ T) : MemLp (xk k s) 2 P :=
    memLp_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k hs
  have hxk_bdd (k : ℕ) {s : ℝ≥0} (hs : s ≤ T) : ∫ ω, ‖xk k s ω‖ ^ 2 ∂P ≤ C₁ :=
    lemma_3_2_uniform_l2_bound hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k hs
  have hxk_prod_lp (k : ℕ) :
      MemLp (Function.uncurry (xk k)) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    memLp_prod_picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k
  have hdom_diff (k m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, ‖xk (k + m) t ω - xk k t ω‖ ^ 2 ∂P ≤ dominatingPsi T C₁ lam κ k (t : ℝ) :=
    picardIterate_diff_le_dominatingPsi hW hc hN hH φ hφ_prog hφ_lp hφ_bdd k m ht
  let μT := (TauCeti.Probability.timeMeasure T).prod P
  let Iψ (k : ℕ) : ℝ := ∫ s : ℝ≥0, dominatingPsi T C₁ lam κ k (s : ℝ)
    ∂TauCeti.Probability.timeMeasure T
  have hIψ_nn (k : ℕ) : 0 ≤ Iψ k :=
    integral_nonneg fun s ↦ dominatingPsi_nonneg T C₁ lam hH.h2.osgood_κ k (s : ℝ)
  have hIψ_tend : Tendsto Iψ atTop (𝓝 0) :=
    tendsto_integral_dominatingPsi_zero hH.h2 C₁
  obtain ⟨ns, hns_mono, hns_le⟩ := exists_strictMono_le_inv_four_pow hIψ_nn hIψ_tend
  let vk (k : ℕ) :=
    (hxk_prog k).exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P) |>.choose
  have hvk_pred (k : ℕ) : IsStronglyPredictable ℱ (vk k) :=
    (hxk_prog k).exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P) |>.choose_spec.1
  have hvk_ae (k : ℕ) : Function.uncurry (vk k) =ᵐ[μT] Function.uncurry (xk k) :=
    (hxk_prog k).exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P) |>.choose_spec.2 T
  have hvk_lp (k : ℕ) : MemLp (Function.uncurry (vk k)) 2 μT :=
    (hxk_prod_lp k).ae_eq (hvk_ae k).symm
  have hψ_tm_int (k : ℕ) : Integrable (fun s : ℝ≥0 ↦ dominatingPsi T C₁ lam κ k (s : ℝ))
      (TauCeti.Probability.timeMeasure T) := by
    have hIcc : IntegrableOn (dominatingPsi T C₁ lam κ k) (Set.Icc (0 : ℝ) (T : ℝ)) := by
      refine Integrable.mono'
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max (4 * C₁) 0))
        (aestronglyMeasurable_dominatingPsi hH.h2.osgood_κ hH.h2.integrableOn_max_lam_zero k)
        (.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (dominatingPsi_nonneg T C₁ lam hH.h2.osgood_κ k r)]
      exact dominatingPsi_le T C₁ lam hH.h2.osgood_κ k r
    have hIoc : IntegrableOn (dominatingPsi T C₁ lam κ k) (Set.Ioc (0 : ℝ) (T : ℝ)) :=
      hIcc.mono_set Set.Ioc_subset_Icc_self
    rw [IntegrableOn, ← map_coe_timeMeasure T,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff] at hIoc
    exact hIoc
  have hprod_diff_le (k m : ℕ) :
      ∫ p, ‖vk (k + m) p.1 p.2 - vk k p.1 p.2‖ ^ 2 ∂μT ≤ Iψ k := by
    have hae_sub : (fun p : ℝ≥0 × Ω ↦ ‖vk (k + m) p.1 p.2 - vk k p.1 p.2‖ ^ 2) =ᵐ[μT]
        fun p ↦ ‖xk (k + m) p.1 p.2 - xk k p.1 p.2‖ ^ 2 := by
      filter_upwards [hvk_ae (k + m), hvk_ae k] with ⟨s, ω⟩ h1 h2
      simp only [Function.uncurry_apply_pair] at h1 h2
      simp [h1, h2]
    have hxk_sub_lp : MemLp (fun p : ℝ≥0 × Ω ↦ xk (k + m) p.1 p.2 - xk k p.1 p.2) 2 μT :=
      (hxk_prod_lp (k + m)).sub (hxk_prod_lp k)
    rw [integral_congr_ae hae_sub, integral_prod _ hxk_sub_lp.norm.integrable_sq]
    have hs_le : ∀ᵐ (s : ℝ≥0) ∂(TauCeti.Probability.timeMeasure T), s ≤ T := by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hs.2
    exact integral_mono_ae hxk_sub_lp.norm.integrable_sq.integral_prod_left (hψ_tm_int k)
      (hs_le.mono fun s hs ↦ hdom_diff k m hs)
  let B_seq (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 2 : ℝ) ^ j) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1))
  have hB_sum : ∑' j, B_seq j ≠ ∞ := by
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom1 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) :=
      (summable_nat_add_iff 1).mpr hgeom
    have h1 : ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
      exact ENNReal.ofReal_ne_top
    have h2 : ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom1]
      exact ENNReal.ofReal_ne_top
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  have hcau_v : ∀ J i j : ℕ, J ≤ i → J ≤ j →
      eLpNorm (Function.uncurry (vk (ns i)) - Function.uncurry (vk (ns j))) 2 μT < B_seq J := by
    intro J i j hi hj
    have hle_two : ∀ a b : ℕ, J ≤ a → a ≤ b →
        eLpNorm (Function.uncurry (vk (ns b)) - Function.uncurry (vk (ns a))) 2 μT ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ J) := by
      intro a b hJa hab
      have hns_ab : ns a ≤ ns b := hns_mono.monotone hab
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hns_ab
      have hint_le : ∫ p, ‖vk (ns b) p.1 p.2 - vk (ns a) p.1 p.2‖ ^ 2 ∂μT ≤
          ((1 / 2 : ℝ) ^ J) ^ 2 := by
        rw [hm]
        have h1 := (hprod_diff_le (ns a) m).trans (hns_le a)
        have h2 : (1 / 4 : ℝ) ^ a ≤ (1 / 4 : ℝ) ^ J :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hJa
        have h3 : (1 / 4 : ℝ) ^ J = ((1 / 2 : ℝ) ^ J) ^ 2 := by
          rw [← pow_mul, mul_comm J 2, pow_mul]; norm_num
        linarith
      exact eLpNorm_two_le_of_integral_norm_sq_le (by positivity)
        ((hvk_lp (ns b)).sub (hvk_lp (ns a))) hint_le
    have hlt_extra : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (J + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    rcases le_total i j with hij | hji
    · have hneg : Function.uncurry (vk (ns i)) - Function.uncurry (vk (ns j)) =
          -(Function.uncurry (vk (ns j)) - Function.uncurry (vk (ns i))) := by ext p; simp
      rw [hneg, eLpNorm_neg]
      exact lt_of_le_of_lt (hle_two i j hi hij)
        (ENNReal.lt_add_right ENNReal.ofReal_ne_top hlt_extra.ne')
    · exact lt_of_le_of_lt (hle_two j i hj hji)
        (ENNReal.lt_add_right ENNReal.ofReal_ne_top hlt_extra.ne')
  have hae_v_conv : ∀ᵐ p ∂μT, ∃ l : EuclideanSpace ℝ (Fin n),
      Tendsto (fun j ↦ vk (ns j) p.1 p.2) atTop (𝓝 l) :=
    MeasureTheory.Lp.ae_tendsto_of_cauchy_eLpNorm
      (fun j ↦ (hvk_lp (ns j)).aestronglyMeasurable) one_le_two hB_sum hcau_v
  let vLim : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun s ω ↦
    WithLp.toLp 2 (fun i ↦ limUnder atTop (fun j ↦ vk (ns j) s ω i))
  have hvLim_pred : IsStronglyPredictable ℱ vLim := by
    refine stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mpr fun i ↦ ?_
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hcoord (j : ℕ) : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ vk (ns j) p.1 p.2 i) :=
      stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mp (hvk_pred (ns j)) i
    exact StronglyMeasurable.limUnder hcoord
  have hvLim_ae_tend : ∀ᵐ p ∂μT, Tendsto (fun j ↦ vk (ns j) p.1 p.2) atTop (𝓝 (vLim p.1 p.2)) := by
    filter_upwards [hae_v_conv] with ⟨s, ω⟩ ⟨l, hl⟩
    have hcoord (i : Fin n) : Tendsto (fun j ↦ vk (ns j) s ω i) atTop (𝓝 (l i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto l).comp hl
    have hl_eq : vLim s ω = l := by
      ext i
      exact (hcoord i).limUnder_eq
    rwa [hl_eq]
  have hvLim_eLp : Tendsto
      (fun j ↦ eLpNorm (Function.uncurry (vk (ns j)) - Function.uncurry vLim) 2 μT) atTop (𝓝 0) :=
    MeasureTheory.Lp.cauchy_tendsto_of_tendsto
      (fun j ↦ (hvk_lp (ns j)).aestronglyMeasurable) (Function.uncurry vLim)
      hB_sum hcau_v hvLim_ae_tend
  have hvLim_lp : MemLp (Function.uncurry vLim) 2 μT :=
    MeasureTheory.Lp.memLp_of_cauchy_tendsto one_le_two (fun j ↦ hvk_lp (ns j))
      (Function.uncurry vLim) hvLim_eLp
  have hvLim_prog : IsStronglyProgressive ℱ vLim :=
    hvLim_pred.isStronglyProgressive
  let x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
    picardStep hW hc hN hH.h1 φ vLim hvLim_prog hvLim_lp
  have hx_prog : IsStronglyProgressive ℱ x :=
    isStronglyProgressive_picardStep hW hc hN hH.h1 hφ_prog hvLim_prog hvLim_lp
  have hx_step {t : ℝ≥0} (ht : t ≤ T) :=
    picardStep_ae_eq_and_memLp hW hc hN hH.h1 hφ_lp hvLim_prog hvLim_lp hvLim_pred
      EventuallyEq.rfl ht
  have hx_lp_eval {t : ℝ≥0} (ht : t ≤ T) : MemLp (x t) 2 P := (hx_step ht).2.1
  have hprod_xk_vLim_tend : Tendsto
      (fun j ↦ ∫ p, ‖xk (ns j) p.1 p.2 - vLim p.1 p.2‖ ^ 2 ∂μT) atTop (𝓝 0) := by
    have hv_sq := eLpNorm_two_tendsto_iff_integral_norm_sq
      (fun j ↦ (hvk_lp (ns j)).sub hvLim_lp) hvLim_eLp
    refine hv_sq.congr fun j ↦ integral_congr_ae ?_
    filter_upwards [hvk_ae (ns j)] with ⟨s, ω⟩ h
    simp only [Function.uncurry_apply_pair, Pi.sub_apply] at h ⊢
    rw [h]
  have hsub_x_tend {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun j ↦ ∫ ω, ‖xk (ns j + 1) t ω - x t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    let g (j : ℕ) (s : ℝ≥0) : ℝ := ∫ ω, ‖xk (ns j) s ω - vLim s ω‖ ^ 2 ∂P
    have hdiff_t (j : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ xk (ns j) p.1 p.2 - vLim p.1 p.2) 2
        ((TauCeti.Probability.timeMeasure t).prod P) :=
      ((hxk_prod_lp (ns j)).sub hvLim_lp).mono_measure (timeMeasure_prod_mono P ht)
    have hg_int (j : ℕ) : Integrable (g j) (TauCeti.Probability.timeMeasure t) :=
      (hdiff_t j).norm.integrable_sq.integral_prod_left
    have hg_nn (j : ℕ) (s : ℝ≥0) : 0 ≤ g j s := integral_nonneg fun _ ↦ sq_nonneg _
    have hg_tend : Tendsto (fun j ↦ ∫ s, g j s ∂TauCeti.Probability.timeMeasure t) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ integral_nonneg fun s ↦ hg_nn j s)
        (fun j ↦ by
          dsimp [g]
          rw [← integral_prod _ (hdiff_t j).norm.integrable_sq]
          exact integral_mono_measure (timeMeasure_prod_mono P ht)
            (.of_forall fun _ ↦ sq_nonneg _)
            ((hxk_prod_lp (ns j)).sub hvLim_lp).norm.integrable_sq)
        hprod_xk_vLim_tend
    have hκ_tend := tendsto_integral_osgood_of_tendsto_zero hH.h2.osgood_κ hH.h2.concave_κ t
      hg_int hg_nn hg_tend
    have hmul_tend : Tendsto (fun j ↦ 9 * tildeT T * max (lam (t : ℝ)) 0 *
        ∫ s, κ (g j s) ∂TauCeti.Probability.timeMeasure t) atTop (𝓝 0) := by
      simpa only [mul_zero] using hκ_tend.const_mul (9 * tildeT T * max (lam (t : ℝ)) 0)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hmul_tend
    have hstep_le := picardStep_diff_l2_le hW hc hN hH hφ_lp (hxk_prog (ns j)) hvLim_prog
      (hxk_prod_lp (ns j)) hvLim_lp ht
    dsimp only [xk, x]
    rw [picardIterate_succ]
    refine hstep_le.trans_eq ?_
    congr 1
    rw [← integral_timeMeasure_eq_intervalIntegral t
      (fun r ↦ κ (∫ ω, ‖xk (ns j) (Real.toNNReal r) ω - vLim (Real.toNNReal r) ω‖ ^ 2 ∂P))]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [g, Real.toNNReal_coe]
  have heLp_sub_x {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun j ↦ eLpNorm (xk (ns j + 1) t - x t) 2 P) atTop (𝓝 0) := by
    have h1 := hsub_x_tend ht
    have h2 : Tendsto (fun j ↦ ENNReal.ofReal (Real.sqrt (∫ ω, ‖xk (ns j + 1) t ω - x t ω‖ ^ 2 ∂P)))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun j ↦ ?_
    have hnn : 0 ≤ ∫ ω, ‖xk (ns j + 1) t ω - x t ω‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact eLpNorm_two_le_of_integral_norm_sq_le (Real.sqrt_nonneg _)
      ((hxk_lp_eval (ns j + 1) ht).sub (hx_lp_eval ht)) (Real.sq_sqrt hnn).symm.le
  have hx_diff_psi (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, ‖xk k t ω - x t ω‖ ^ 2 ∂P ≤ dominatingPsi T C₁ lam κ k (t : ℝ) := by
    let Bψ := Real.sqrt (dominatingPsi T C₁ lam κ k (t : ℝ))
    have hψ_nn : 0 ≤ dominatingPsi T C₁ lam κ k (t : ℝ) :=
      dominatingPsi_nonneg T C₁ lam hH.h2.osgood_κ k (t : ℝ)
    have hBψ_nn : 0 ≤ Bψ := Real.sqrt_nonneg _
    have heLp_le : eLpNorm (xk k t - x t) 2 P ≤ ENNReal.ofReal Bψ := by
      have htend_rhs : Tendsto
          (fun j ↦ ENNReal.ofReal Bψ + eLpNorm (xk (ns j + 1) t - x t) 2 P)
          atTop (𝓝 (ENNReal.ofReal Bψ)) := by
        simpa only [add_zero] using tendsto_const_nhds.add (heLp_sub_x ht)
      refine ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩)
      have hns_ge : k ≤ ns j + 1 := hj.trans (Nat.le_succ_of_le (hns_mono.id_le j))
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hns_ge
      have hdecomp : xk k t - x t = (xk k t - xk (ns j + 1) t) + (xk (ns j + 1) t - x t) := by
        ext ω; simp
      have htri : eLpNorm (xk k t - x t) 2 P ≤
          eLpNorm (xk k t - xk (ns j + 1) t) 2 P + eLpNorm (xk (ns j + 1) t - x t) 2 P := by
        rw [hdecomp]
        exact eLpNorm_add_le one_le_two
      have hneg_eq : xk k t - xk (ns j + 1) t = -(xk (ns j + 1) t - xk k t) := by ext ω; simp
      have h1 : eLpNorm (xk k t - xk (ns j + 1) t) 2 P ≤ ENNReal.ofReal Bψ := by
        rw [hneg_eq, eLpNorm_neg, hm]
        exact eLpNorm_two_le_of_integral_norm_sq_le hBψ_nn
          ((hxk_lp_eval (k + m) ht).sub (hxk_lp_eval k ht))
          ((hdom_diff k m ht).trans_eq (Real.sq_sqrt hψ_nn).symm)
      exact htri.trans (add_le_add_left h1 _)
    have hint_eq := integral_norm_sq_eq_eLpNorm_sq ((hxk_lp_eval k ht).sub (hx_lp_eval ht))
    dsimp only [Pi.sub_apply] at hint_eq
    rw [hint_eq]
    have htr : (eLpNorm (xk k t - x t) 2 P).toReal ≤ Bψ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
      rwa [ENNReal.toReal_ofReal hBψ_nn] at h1
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg htr 2).trans_eq (Real.sq_sqrt hψ_nn)
  have hx_tend (t : ℝ≥0) (ht : t ≤ T) :
      Tendsto (fun k ↦ ∫ ω, ‖xk k t ω - x t ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ hx_diff_psi k ht)
      (tendsto_dominatingPsi_zero hH.h2 C₁ (t : ℝ))
  have hx_bdd {t : ℝ≥0} (ht : t ≤ T) : ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ C₁ := by
    have heLp_x : eLpNorm (x t) 2 P ≤ ENNReal.ofReal (Real.sqrt C₁) := by
      have htend_rhs : Tendsto
          (fun j ↦ ENNReal.ofReal (Real.sqrt C₁) + eLpNorm (xk (ns j + 1) t - x t) 2 P)
          atTop (𝓝 (ENNReal.ofReal (Real.sqrt C₁))) := by
        simpa only [add_zero] using tendsto_const_nhds.add (heLp_sub_x ht)
      refine ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨0, fun j _ ↦ ?_⟩)
      have hdecomp : x t = xk (ns j + 1) t - (xk (ns j + 1) t - x t) := by ext ω; simp
      have htri : eLpNorm (x t) 2 P ≤
          eLpNorm (xk (ns j + 1) t) 2 P + eLpNorm (xk (ns j + 1) t - x t) 2 P := by
        conv_lhs => rw [hdecomp]
        exact eLpNorm_sub_le one_le_two
      have h1 : eLpNorm (xk (ns j + 1) t) 2 P ≤ ENNReal.ofReal (Real.sqrt C₁) :=
        eLpNorm_two_le_of_integral_norm_sq_le (Real.sqrt_nonneg _) (hxk_lp_eval (ns j + 1) ht)
          ((hxk_bdd (ns j + 1) ht).trans_eq (Real.sq_sqrt hC₁_nn).symm)
      exact htri.trans (add_le_add_left h1 _)
    rw [integral_norm_sq_eq_eLpNorm_sq (hx_lp_eval ht)]
    have htr : (eLpNorm (x t) 2 P).toReal ≤ Real.sqrt C₁ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_x
      rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg htr 2).trans_eq (Real.sq_sqrt hC₁_nn)
  have hx_prod_lp : MemLp (Function.uncurry x) 2 μT :=
    memLp_prod_of_progressive_bdd hx_prog (fun _ hs ↦ hx_lp_eval hs) (fun _ hs ↦ hx_bdd hs)
  have hvLim_ae_x : Function.uncurry vLim =ᵐ[μT] Function.uncurry x := by
    have heLp_zero : eLpNorm (Function.uncurry vLim - Function.uncurry x) 2 μT = 0 := by
      have hxk_x_prod : Tendsto
          (fun k ↦ ∫ p, ‖xk k p.1 p.2 - x p.1 p.2‖ ^ 2 ∂μT) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun k ↦ by
            have hsub_lp : MemLp (fun p : ℝ≥0 × Ω ↦ xk k p.1 p.2 - x p.1 p.2) 2 μT :=
              (hxk_prod_lp k).sub hx_prod_lp
            rw [integral_prod _ hsub_lp.norm.integrable_sq]
            have hs_le : ∀ᵐ (s : ℝ≥0) ∂(TauCeti.Probability.timeMeasure T), s ≤ T := by
              rw [timeMeasure_def]
              exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hs.2
            exact integral_mono_ae hsub_lp.norm.integrable_sq.integral_prod_left (hψ_tm_int k)
              (hs_le.mono fun s hs ↦ hx_diff_psi k hs))
          hIψ_tend
      have heLp_xk_x : Tendsto
          (fun j ↦ eLpNorm (Function.uncurry (xk (ns j)) - Function.uncurry x) 2 μT)
          atTop (𝓝 0) := by
        have hcomp := hxk_x_prod.comp hns_mono.tendsto_atTop
        have h2 : Tendsto (fun j ↦ ENNReal.ofReal
            (Real.sqrt (∫ p, ‖xk (ns j) p.1 p.2 - x p.1 p.2‖ ^ 2 ∂μT))) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hcomp)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
          (fun _ ↦ zero_le) fun j ↦ ?_
        have hnn : 0 ≤ ∫ p, ‖xk (ns j) p.1 p.2 - x p.1 p.2‖ ^ 2 ∂μT :=
          integral_nonneg fun _ ↦ sq_nonneg _
        exact eLpNorm_two_le_of_integral_norm_sq_le (Real.sqrt_nonneg _)
          ((hxk_prod_lp (ns j)).sub hx_prod_lp) (Real.sq_sqrt hnn).symm.le
      have heLp_vk_x : Tendsto
          (fun j ↦ eLpNorm (Function.uncurry (vk (ns j)) - Function.uncurry x) 2 μT)
          atTop (𝓝 0) := by
        refine heLp_xk_x.congr fun j ↦ eLpNorm_congr_ae ?_
        filter_upwards [hvk_ae (ns j)] with ⟨s, ω⟩ h
        simp only [Function.uncurry_apply_pair, Pi.sub_apply] at h ⊢
        rw [h]
      have hsum_tend : Tendsto
          (fun j ↦ eLpNorm (Function.uncurry vLim - Function.uncurry (vk (ns j))) 2 μT +
            eLpNorm (Function.uncurry (vk (ns j)) - Function.uncurry x) 2 μT)
          atTop (𝓝 0) := by
        have h1 : Tendsto
            (fun j ↦ eLpNorm (Function.uncurry vLim - Function.uncurry (vk (ns j))) 2 μT)
            atTop (𝓝 0) := by
          refine hvLim_eLp.congr fun j ↦ ?_
          have hneg : Function.uncurry vLim - Function.uncurry (vk (ns j)) =
              -(Function.uncurry (vk (ns j)) - Function.uncurry vLim) := by ext p; simp
          rw [hneg, eLpNorm_neg]
        simpa only [add_zero] using h1.add heLp_vk_x
      refine le_antisymm (ge_of_tendsto hsum_tend (.of_forall fun j ↦ ?_)) zero_le
      have hdecomp : Function.uncurry vLim - Function.uncurry x =
          (Function.uncurry vLim - Function.uncurry (vk (ns j))) +
            (Function.uncurry (vk (ns j)) - Function.uncurry x) := by ext p; simp
      rw [hdecomp]
      exact eLpNorm_add_le one_le_two
    have hae_sub := (eLpNorm_eq_zero_iff two_ne_zero).mp heLp_zero
    exact hae_sub.mono fun p hp ↦ sub_eq_zero.mp hp
  have hx_sol : IsVolterraJumpSDESolution hW hc hN coef T φ x := by
    refine isVolterraJumpSDESolution_of_predictable_ae hW hc hN hH.h1 hx_prog
      (fun _ hs ↦ hx_lp_eval hs) ⟨C₁, hC₁_nn, fun _ hs ↦ hx_bdd hs⟩
      hvLim_pred hvLim_ae_x fun t ht ↦ ?_
    have hvLim_ae_t : Function.uncurry vLim =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
        Function.uncurry x := ae_mono (timeMeasure_prod_mono P ht) hvLim_ae_x
    have hae_swap : (fun q : Ω × ℝ≥0 ↦ vLim q.2 q.1) =ᵐ[P.prod (TauCeti.Probability.timeMeasure t)]
        fun q ↦ x q.2 q.1 := by
      have hmp : MeasurePreserving Prod.swap
          (P.prod (TauCeti.Probability.timeMeasure t))
          ((TauCeti.Probability.timeMeasure t).prod P) :=
        ⟨measurable_swap, Measure.prod_swap⟩
      exact hmp.quasiMeasurePreserving.ae_eq_comp hvLim_ae_t
    have hae_slice : ∀ᵐ ω ∂P, ∀ᵐ s ∂(TauCeti.Probability.timeMeasure t), vLim s ω = x s ω :=
      Measure.ae_ae_of_ae_prod hae_swap
    filter_upwards [(hx_step ht).1, hae_slice] with ω hrep hslice
    have htm_eq : TauCeti.nnvolume.restrict (Set.Ioc 0 t) = TauCeti.Probability.timeMeasure t := by
      rw [TauCeti.nnvolume_def, timeMeasure_def]
    have hdr_eq : (∫ s in Set.Ioc 0 t, coef.f t s (vLim s ω) ∂TauCeti.nnvolume) =
        ∫ s in Set.Ioc 0 t, coef.f t s (x s ω) ∂TauCeti.nnvolume := by
      rw [htm_eq]
      exact integral_congr_ae (hslice.mono fun s hs ↦ congrArg (coef.f t s) hs)
    rwa [hdr_eq] at hrep
  exact ⟨x, hx_sol, fun _ ht ↦ hx_bdd ht, fun k {_} ht ↦ hx_diff_psi k ht,
    fun {_} ht ↦ hx_tend _ ht⟩

/-- **Theorem 3.1 — Fixed-time uniqueness (`main.tex` lines 297–298, 513–536)**:
under Assumptions $H_1$–$H_2$, any two strong $L^2$-progressive solutions `x, y` of Eq. (1) on
`[0, T]` with the same free term `φ` agree `P`-almost surely at every fixed time `t ∈ [0, T]`. -/
theorem theorem_3_1_uniqueness {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    {φ x y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsVolterraJumpSDESolution hW hc hN coef T φ x)
    (hy : IsVolterraJumpSDESolution hW hc hN coef T φ y) :
    ∀ t ≤ T, x t =ᵐ[P] y t := by
  have := hN.isProbabilityMeasure
  obtain ⟨Mx, hMx_nn, hMx⟩ := hx.bdd_norm_sq
  obtain ⟨My, hMy_nn, hMy⟩ := hy.bdd_norm_sq
  have hx_prod := memLp_prod_of_progressive_bdd hx.progressive hx.memLp_eval hMx
  have hy_prod := memLp_prod_of_progressive_bdd hy.progressive hy.memLp_eval hMy
  let u : ℝ → ℝ := fun r ↦
    if r ∈ Set.Icc (0 : ℝ) (T : ℝ) then
      ∫ ω, ‖x (Real.toNNReal r) ω - y (Real.toNNReal r) ω‖ ^ 2 ∂P
    else 0
  have hu_nn : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ u r := fun r hr ↦ by
    simp only [u, hr, ↓reduceIte]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hu_bdd : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), u r ≤ 2 * (Mx + My) := fun r hr ↦ by
    simp only [u, hr, ↓reduceIte]
    have hrT : Real.toNNReal r ≤ T := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    have hx_int : Integrable (fun ω ↦ ‖x (Real.toNNReal r) ω‖ ^ 2) P :=
      (hx.memLp_eval _ hrT).norm.integrable_sq
    have hy_int : Integrable (fun ω ↦ ‖y (Real.toNNReal r) ω‖ ^ 2) P :=
      (hy.memLp_eval _ hrT).norm.integrable_sq
    have hsub_int : Integrable (fun ω ↦ ‖x (Real.toNNReal r) ω - y (Real.toNNReal r) ω‖ ^ 2) P :=
      ((hx.memLp_eval _ hrT).sub (hy.memLp_eval _ hrT)).norm.integrable_sq
    have hsum_int : Integrable
        (fun ω ↦ 2 * (‖x (Real.toNNReal r) ω‖ ^ 2 + ‖y (Real.toNNReal r) ω‖ ^ 2)) P :=
      (hx_int.add hy_int).const_mul 2
    have h1 : ∫ ω, ‖x (Real.toNNReal r) ω - y (Real.toNNReal r) ω‖ ^ 2 ∂P ≤
        2 * (∫ ω, ‖x (Real.toNNReal r) ω‖ ^ 2 ∂P + ∫ ω, ‖y (Real.toNNReal r) ω‖ ^ 2 ∂P) := by
      have hm := integral_mono hsub_int hsum_int fun ω ↦ by
        dsimp only
        have htri : ‖x (Real.toNNReal r) ω - y (Real.toNNReal r) ω‖ ≤
            ‖x (Real.toNNReal r) ω‖ + ‖y (Real.toNNReal r) ω‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : (‖x (Real.toNNReal r) ω‖ + ‖y (Real.toNNReal r) ω‖) ^ 2 ≤
            2 * (‖x (Real.toNNReal r) ω‖ ^ 2 + ‖y (Real.toNNReal r) ω‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x (Real.toNNReal r) ω‖ - ‖y (Real.toNNReal r) ω‖)]
        exact hsq.trans h2
      rwa [integral_const_mul, integral_add hx_int hy_int] at hm
    linarith [hMx _ hrT, hMy _ hrT]
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) := by
    have hxy_tm : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ‖x s ω - y s ω‖ ^ 2 ∂P)
        (TauCeti.Probability.timeMeasure T) :=
      (hx_prod.sub hy_prod).norm.integrable_sq.integral_prod_left
    let u₀ : ℝ → ℝ := fun r ↦ ∫ ω, ‖x (Real.toNNReal r) ω - y (Real.toNNReal r) ω‖ ^ 2 ∂P
    have hu₀_Ioc : IntegrableOn u₀ (Set.Ioc (0 : ℝ) (T : ℝ)) := by
      rw [IntegrableOn, ← map_coe_timeMeasure T,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
      refine hxy_tm.congr (.of_forall fun s ↦ ?_)
      simp [u₀, Real.toNNReal_coe]
    have hres_eq : volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)) =
        volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hres_eq]
    refine hu₀_Ioc.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ Set.Icc (0 : ℝ) (T : ℝ) := Set.Ioc_subset_Icc_self hr
    simp only [u, u₀, hr_mem, ↓reduceIte]
  let w : ℝ → ℝ := fun r ↦ 9 * tildeT T * max (lam r) 0
  have hw_int : IntegrableOn w (Set.Icc (0 : ℝ) (T : ℝ)) :=
    hH.h2.integrableOn_max_lam_zero.const_mul (9 * tildeT T)
  have hw_nn : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ w r := fun r _ ↦
    mul_nonneg (mul_nonneg (by norm_num) (tildeT_pos T).le) (le_max_right _ _)
  have hu_le : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), u r ≤ w r * ∫ s in (0 : ℝ)..r, κ (u s) := by
    intro r hr
    simp only [u, hr, ↓reduceIte, w]
    have hrT : Real.toNNReal r ≤ T := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    have hdiff := solution_diff_l2_le hW hc hN hH hx hy hrT
    rw [Real.coe_toNNReal r hr.1] at hdiff
    refine hdiff.trans_eq ?_
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hr.1] at hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.trans hr.2⟩
    simp [hs_mem]
  have hu_zero := bihari_osgood_outer_weight hH.h2.osgood_κ hH.h2.concave_κ
    hu_meas hu_nn hu_bdd hw_int hw_nn hu_le
  intro t ht
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have hut := hu_zero (t : ℝ) ht_mem
  simp only [u, ht_mem, ↓reduceIte, Real.toNNReal_coe] at hut
  have hsub_lp := (hx.memLp_eval t ht).sub (hy.memLp_eval t ht)
  have hae_norm_sq : (fun ω ↦ ‖x t ω - y t ω‖ ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsub_lp.norm.integrable_sq).mp hut
  exact hae_norm_sq.mono fun ω hω ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Theorem 3.1 — Sample-path indistinguishability on `[0, T]`** for right-continuous solutions:
if two strong solutions `x, y` of Eq. (1) on `[0, T]` have `P`-almost surely right-continuous sample
paths on `[0, T)`, then `P`-almost surely `∀ t ≤ T, x t ω = y t ω`. -/
theorem theorem_3_1_uniqueness_indist_of_rightContinuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    {φ x y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsVolterraJumpSDESolution hW hc hN coef T φ x)
    (hy : IsVolterraJumpSDESolution hW hc hN coef T φ y)
    (hx_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ x u ω) (Set.Ioi t) t)
    (hy_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ y u ω) (Set.Ioi t) t) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, x t ω = y t ω := by
  have hfixed := theorem_3_1_uniqueness hW hc hN hH hx hy
  let xStop : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ x (min t T) ω
  let yStop : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ y (min t T) ω
  have hstop_rc {z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
      (hz : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ z u ω) (Set.Ioi t) t) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ z (min u T) ω) (Set.Ioi t) t := by
    filter_upwards [hz] with ω hω t
    rcases lt_or_ge t T with htT | hTt
    · refine (hω t htT).congr_of_eventuallyEq ?_ (by simp [min_eq_left htT.le])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT)] with u hu
      exact congrArg (z · ω) (min_eq_left (lt_of_lt_of_le hu le_rfl).le)
    · refine (continuousWithinAt_const (b := z T ω)).congr_of_eventuallyEq ?_
        (by simp [min_eq_right hTt])
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact congrArg (z · ω) (min_eq_right (hTt.trans (Set.mem_Ioi.mp hu).le))
  have hindist : xStop ≡ᵐ[P] yStop :=
    (indist_iff_forall_ae_eq_of_ae_rightContinuous (hstop_rc hx_rc) (hstop_rc hy_rc)).mpr
      fun t ↦ hfixed (min t T) (min_le_right t T)
  filter_upwards [hindist] with ω hω t ht
  simpa [xStop, yStop, min_eq_left ht] using hω t

/-- **Theorem 3.1 — Existence and Uniqueness (`main.tex` lines 297–298, 467–537)**:
under Assumptions $H_1$–$H_2$, for any strongly `ℱ`-progressive `φ` on `[0, T]` with
`sup_{t ≤ T} E‖φ(t)‖² ≤ Mφ`, Eq. (1) admits a strong $L^2$-progressive solution `x` on `[0, T]`
with quantitative Picard convergence `E‖x^k(t) - x(t)‖² ≤ ψ_k(t) → 0` (`t ≤ T`), unique up to
fixed-time `P`-almost-sure equality on `[0, T]`. -/
theorem theorem_3_1_existence_and_uniqueness {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ s ≤ T, MemLp (φ s) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ s ≤ T, ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ Mφ) :
    let C₁ := 4 * (1 + max Mφ 0) * Real.exp (12 * C * tildeT T ^ 2)
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      IsVolterraJumpSDESolution hW hc hN coef T φ x ∧
      (∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ C₁) ∧
      (∀ {t : ℝ≥0}, t ≤ T →
        Tendsto (fun k ↦ ∫ ω,
          ‖picardIterate hW hc hN hH.h1 φ hφ_prog hφ_lp hφ_bdd k t ω - x t ω‖ ^ 2 ∂P)
          atTop (𝓝 0)) ∧
      (∀ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
        IsVolterraJumpSDESolution hW hc hN coef T φ y → ∀ t ≤ T, y t =ᵐ[P] x t) := by
  intro C₁
  obtain ⟨x, hx_sol, hx_bdd, _, hx_tend⟩ :=
    theorem_3_1_existence hW hc hN hH φ hφ_prog hφ_lp hφ_bdd
  exact ⟨x, hx_sol, hx_bdd, hx_tend,
    fun y hy t ht ↦ theorem_3_1_uniqueness hW hc hN hH hy hx_sol t ht⟩

/-- **Theorem 3.1 under repaired norm-monotonicity (`main.tex` lines 297–298)**:
if `t ↦ ‖φ(t, ω)‖` is `P`-almost surely nondecreasing on `[0, T]` and `φ(T) ∈ L²(P)` (correcting
the paper's `φ(t)` vs. `‖φ(t)‖` monotonicity hypothesis), Eq. (1) admits a unique strong
$L^2$-progressive solution on `[0, T]`. -/
theorem theorem_3_1_of_norm_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_T_lp : MemLp (φ T) 2 P)
    (hφ_mono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ ‖φ t ω‖) (Set.Icc 0 T)) :
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      IsVolterraJumpSDESolution hW hc hN coef T φ x ∧
      (∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤
        4 * (1 + ∫ ω, ‖φ T ω‖ ^ 2 ∂P) * Real.exp (12 * C * tildeT T ^ 2)) ∧
      (∀ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
        IsVolterraJumpSDESolution hW hc hN coef T φ y → ∀ t ≤ T, y t =ᵐ[P] x t) := by
  have := hN.isProbabilityMeasure
  obtain ⟨hφ_lp, -⟩ :=
    lemma_3_2_uniform_l2_bound_of_norm_mono hW hc hN hH.h1 φ hφ_prog hφ_T_lp hφ_mono
  have hφ_bdd : ∀ s ≤ T, ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ ∫ ω, ‖φ T ω‖ ^ 2 ∂P := fun s hs ↦
    integral_mono_ae (hφ_lp s hs).norm.integrable_sq hφ_T_lp.norm.integrable_sq
      (hφ_mono.mono fun _ hω ↦
        pow_le_pow_left₀ (norm_nonneg _) (hω ⟨bot_le, hs⟩ ⟨bot_le, le_rfl⟩ hs) 2)
  obtain ⟨x, hx_sol, hx_bdd, _, hx_uniq⟩ :=
    theorem_3_1_existence_and_uniqueness hW hc hN hH φ hφ_prog hφ_lp hφ_bdd
  have hnn : 0 ≤ ∫ ω, ‖φ T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨x, hx_sol, fun t ht ↦ ?_, hx_uniq⟩
  simpa only [max_eq_left hnn] using hx_bdd t ht

/-- **Theorem 3.1 for adapted right-continuous norm-monotone initial process** (`main.tex` lines
239, 297–298): if `φ` is strongly `ℱ`-adapted with everywhere right-continuous sample paths,
`φ(T) ∈ L²(P)`, and `t ↦ ‖φ(t, ω)‖` is `P`-almost surely nondecreasing on `[0, T]`, then
`φ` is strongly `ℱ`-progressive and Eq. (1) admits a unique strong $L^2$-progressive solution on
`[0, T]`. -/
theorem theorem_3_1_of_adapted_rightContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} {lam κ : ℝ → ℝ}
    (hH : AssumptionsH1H2 coef ν T C lam κ)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_adap : StronglyAdapted ℱ φ)
    (hφ_rc : ∀ ω : Ω, IsRightContinuous (fun t ↦ φ t ω))
    (hφ_T_lp : MemLp (φ T) 2 P)
    (hφ_mono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ ‖φ t ω‖) (Set.Icc 0 T)) :
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      IsVolterraJumpSDESolution hW hc hN coef T φ x ∧
      (∀ t ≤ T, ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤
        4 * (1 + ∫ ω, ‖φ T ω‖ ^ 2 ∂P) * Real.exp (12 * C * tildeT T ^ 2)) ∧
      (∀ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
        IsVolterraJumpSDESolution hW hc hN coef T φ y → ∀ t ≤ T, y t =ᵐ[P] x t) :=
  theorem_3_1_of_norm_mono hW hc hN hH φ
    (hφ_adap.isStronglyProgressive_of_isRightContinuous hφ_rc) hφ_T_lp hφ_mono

/-- **Remark 3.5 — Lipschitz special case (`main.tex` line 539)**:
when the spatial difference bounds hold with linear modulus `L ‖x - y‖²` (`L > 0`) and weight
`λ ∈ L²([0, T])`, specializing Theorem 3.1 to `κ(r) = L max(r, 0)` yields existence and uniqueness
for Lipschitz jump SVIEs. -/
theorem remark_3_5_lipschitz_special_case {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
    {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C L : ℝ} {lam : ℝ → ℝ}
    (hH1 : AssumptionsH1 coef ν T C)
    (hL : 0 < L)
    (hlam : MemLp lam 2 (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))))
    (hh_int : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
      Integrable (fun ξ : JumpSpace n ↦ ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2) ν)
    (hf_lip : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖coef.f t s x - coef.f t s y‖ ^ 2 ≤ lam (t : ℝ) * (L * ‖x - y‖ ^ 2))
    (hg_lip : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖coef.g t s x - coef.g t s y‖ ^ 2 ≤ lam (t : ℝ) * (L * ‖x - y‖ ^ 2))
    (hh_lip : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin n),
      ∫ ξ, ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2 ∂ν ≤ lam (t : ℝ) * (L * ‖x - y‖ ^ 2))
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ s ≤ T, MemLp (φ s) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ s ≤ T, ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ Mφ) :
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
      IsVolterraJumpSDESolution hW hc hN coef T φ x ∧
      (∀ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
        IsVolterraJumpSDESolution hW hc hN coef T φ y → ∀ t ≤ T, y t =ᵐ[P] x t) := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun r ↦ L * max r 0) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hcomb0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    simp only [smul_eq_mul, max_eq_left hx0, max_eq_left hy0, max_eq_left hcomb0]
    linarith
  have hH2 : AssumptionsH2 coef ν T lam (fun r ↦ L * max r 0) :=
    { memLp_lam := hlam
      concave_κ := hconc
      osgood_κ := ODE.isOsgoodModulus_mul_max_zero hL
      integrable_h_sub_sq := hh_int
      norm_f_sub_sq_le := fun _ _ hst ht x y ↦ by
        simpa [max_eq_left (sq_nonneg ‖x - y‖)] using hf_lip hst ht x y
      norm_g_sub_sq_le := fun _ _ hst ht x y ↦ by
        simpa [max_eq_left (sq_nonneg ‖x - y‖)] using hg_lip hst ht x y
      integral_h_sub_sq_le := fun _ _ hst ht x y ↦ by
        simpa [max_eq_left (sq_nonneg ‖x - y‖)] using hh_lip hst ht x y }
  obtain ⟨x, hx_sol, _, _, hx_uniq⟩ :=
    theorem_3_1_existence_and_uniqueness hW hc hN ⟨hH1, hH2⟩ φ hφ_prog hφ_lp hφ_bdd
  exact ⟨x, hx_sol, hx_uniq⟩

end MainTheorem

end

end

end arxiv_2009_06449

end Papers
