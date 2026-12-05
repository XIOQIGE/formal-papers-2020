module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08473.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# RIS-Count Performance Analysis

This module formalizes the RIS-count energy efficiency analysis (Section V-B-2, Proposition 2, and
Appendix C) for reconfigurable intelligent surface (RIS) aided cell-free MIMO communications under
standard Lean axioms (`arXiv:2011.08473v1`), covering both the high-SNR analytical model and the
exact non-approximate multi-user zero-forcing model, joint $M \times L \to \infty$ decay thresholds,
and counterexamples documenting source discrepancies.

## Main declarations

* `highSnrEERISCount`, `risCountC1`, `risCountC2`, `risCountC3`, `risCountC3_of_beamformer`,
  `risCountC4`, `risCountC5`, `highSnrEERISCount_eq_paper_formula`, `risCountDerivNum`,
  `risCountDerivDen`, `risCountDerivNum_eq_three_terms`, `jensen_logb_sum_sub_sum_logb`,
  `jensen_paper_scaled_inequality_counterexample`, `risCountC4_add_mul_pos_of_c5_lt`,
  `exists_counterexample_appendixC_c1_lt_c2`, `exists_threshold_strictAntiOn_highSnrEERISCount`,
  `exists_prod_threshold_deriv_highSnrEERISCount_neg`: high-SNR RIS-count model, beamformer trace
  bridge, Jensen counterexamples, and marginal ($M \to \infty$) as well as joint
  ($M \times L \to \infty$) eventual decay.
* `exactZFEERISCount`, `tendsto_exactZFEERISCount_atTop`,
  `exists_threshold_strictAntiOn_exactZFEERISCount`,
  `exists_prod_threshold_deriv_exactZFEERISCount_neg`,
  `energyEfficiency_risCount_eq_exactZFEERISCount_of_aligned`: exact multi-user RIS-count vanishing,
  marginal as well as joint $M \times L \to \infty$ strict decrease, and direct bridge to
  `SystemModel.energyEfficiency`.

## Source correspondence

* `arXiv:2011.08473v1`, Section V-B-2, Proposition 2, and Appendix C,
  Equations (38)–(45), lines 631–635, 865–924: `highSnrEERISCount`,
  `risCountC3_of_beamformer`, `risCountDerivNum`, `risCountDerivDen`,
  `hasDerivAt_highSnrEERISCount`, `risCountDerivNum_eq_three_terms`,
  `jensen_logb_sum_sub_sum_logb`, `jensen_paper_scaled_inequality_counterexample`,
  `risCount_c1_lt_c2_iff_exp_sq_lt`, `risCountC4_add_mul_pos_of_c5_lt`,
  `risCountDerivNum_neg_of_conditions`, `exists_counterexample_appendixC_c1_lt_c2`,
  `eventually_deriv_highSnrEERISCount_neg`, `exists_threshold_strictAntiOn_highSnrEERISCount`,
  `exists_prod_threshold_deriv_highSnrEERISCount_neg`, `exactZFEERISCount`,
  `tendsto_exactZFEERISCount_atTop`, `exists_threshold_strictAntiOn_exactZFEERISCount`,
  `exists_prod_threshold_deriv_exactZFEERISCount_neg`,
  `energyEfficiency_risCount_eq_exactZFEERISCount_of_aligned`.

## Formalization notes

* Equation (40) (line 884) writes $(c_1 - c_2)(M c_1 c_4 + M^2 c_3)$ with an extra
  factor $c_1$ on $M c_4$ instead of $(c_1 - c_2)(M c_4 + M^2 c_3)$.
* Equation (41) (line 893) omits the factor $K$ and reverses the Jensen inequality;
  dropping the Jensen gap $K \log_2 K$ renders $L^2 \mathrm{Tr}(\mathbf{V}_D^H \mathbf{V}_D) /
  \sigma^2 > e^2$ insufficient for $c_1 < c_2$ and leaves the derivative positive at $M = 1$ even
  with every user in the high-SNR regime (`exists_counterexample_appendixC_c1_lt_c2`,
  `jensen_paper_scaled_inequality_counterexample`).
-/

public section

namespace Papers.arxiv_2011_08473

open Filter Topology Matrix Set
open scoped BigOperators ComplexOrder Matrix

/-! ## Section V-B-2 & Appendix C: Impact of the Number of RISs -/

/-- High-SNR energy efficiency as a function of the number of deployed RISs $M$. -/
noncomputable def highSnrEERISCount (c₁ c₂ c₃ c₄ c₅ M : ℝ) : ℝ :=
  (c₁ * Real.log M + c₂) / (c₃ * M ^ 2 + c₄ * M + c₅)

theorem highSnrEERISCount_def (c₁ c₂ c₃ c₄ c₅ M : ℝ) :
    highSnrEERISCount c₁ c₂ c₃ c₄ c₅ M =
      (c₁ * Real.log M + c₂) / (c₃ * M ^ 2 + c₄ * M + c₅) := by rfl

/-- Parameter $c_1 = \frac{2 B K}{\ln 2}$ in the RIS-count energy efficiency model. -/
noncomputable def risCountC1 (B : ℝ) (K : ℕ) : ℝ := 2 * B * (K : ℝ) / Real.log 2

/-- Parameter $c_2 = B \sum_{k=1}^K \log_2(L^2 g_k \sigma^{-2})$. -/
noncomputable def risCountC2 (B L σ : ℝ) {K : ℕ} (g : Fin K → ℝ) : ℝ :=
  B * ∑ k : Fin K, Real.logb 2 (L ^ 2 * g k * (σ ^ 2)⁻¹)

/-- Parameter $c_3 = \omega L^2 \sum_{k=1}^K g_k$. -/
def risCountC3 (ω L : ℝ) {K : ℕ} (g : Fin K → ℝ) : ℝ := ω * L ^ 2 * ∑ k : Fin K, g k

/-- Matrix-to-vector bridge for $c_3$: for any digital beamformer $\mathbf{V}_D$, letting
$g_k = \mathrm{Re}((\mathbf{V}_D^H \mathbf{V}_D)_{k,k})$, we have $g_k \ge 0$ for all $k$ and
`risCountC3 ω L g` equals $\omega L^2 \mathrm{Re}(\mathrm{Tr}(\mathbf{V}_D^H \mathbf{V}_D))$. -/
theorem risCountC3_of_beamformer {K N Na : ℕ} (ω L : ℝ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    (∀ k : Fin K, 0 ≤ ((V_Dᴴ * V_D) k k).re) ∧
      risCountC3 ω L (fun k : Fin K ↦ ((V_Dᴴ * V_D) k k).re) =
        ω * L ^ 2 * (V_Dᴴ * V_D).trace.re := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun na _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  · unfold risCountC3; rw [Matrix.trace, Complex.re_sum]; rfl

/-- Parameter $c_4 = L P_R - P_B$. -/
def risCountC4 (L P_R P_B : ℝ) : ℝ := L * P_R - P_B

/-- Parameter $c_5 = K P_U + N_0 P_B$, where $N_0 = N + M$. -/
def risCountC5 (K : ℕ) (P_U N₀ P_B : ℝ) : ℝ := (K : ℝ) * P_U + N₀ * P_B

/-- Equivalence between the expanded high-SNR formula with $N = N_0 - M$ and `highSnrEERISCount`. -/
theorem highSnrEERISCount_eq_paper_formula
    (B L σ ω P_R P_B P_U N₀ M : ℝ) {K : ℕ} (g : Fin K → ℝ) :
    (2 * B * (K : ℝ) * Real.logb 2 M +
        B * ∑ k : Fin K, Real.logb 2 (L ^ 2 * g k * (σ ^ 2)⁻¹)) /
      (ω * M ^ 2 * ∑ k : Fin K, (L ^ 2 * g k) + M * (L * P_R) +
        (N₀ - M) * P_B + (K : ℝ) * P_U) =
    highSnrEERISCount (risCountC1 B K) (risCountC2 B L σ g)
      (risCountC3 ω L g) (risCountC4 L P_R P_B) (risCountC5 K P_U N₀ P_B) M := by
  unfold highSnrEERISCount risCountC1 risCountC2 risCountC3 risCountC4 risCountC5 Real.logb
  rw [← Finset.mul_sum]; congr 1 <;> ring

/-- Numerator of the derivative of `highSnrEERISCount c₁ c₂ c₃ c₄ c₅` with respect to $M$. -/
noncomputable def risCountDerivNum (c₁ c₂ c₃ c₄ c₅ M : ℝ) : ℝ :=
  c₁ * c₅ + M * c₁ * c₄ - M * Real.log M * c₁ * c₄ - M * c₂ * c₄ +
    M ^ 2 * c₁ * c₃ - 2 * M ^ 2 * Real.log M * c₁ * c₃ - 2 * M ^ 2 * c₂ * c₃

theorem risCountDerivNum_def (c₁ c₂ c₃ c₄ c₅ M : ℝ) :
    risCountDerivNum c₁ c₂ c₃ c₄ c₅ M =
      c₁ * c₅ + M * c₁ * c₄ - M * Real.log M * c₁ * c₄ - M * c₂ * c₄ +
        M ^ 2 * c₁ * c₃ - 2 * M ^ 2 * Real.log M * c₁ * c₃ - 2 * M ^ 2 * c₂ * c₃ := by rfl

/-- Denominator of the derivative of `highSnrEERISCount c₁ c₂ c₃ c₄ c₅` with respect to $M$. -/
def risCountDerivDen (c₃ c₄ c₅ M : ℝ) : ℝ :=
  M * c₅ ^ 2 + (2 * M ^ 2 * c₄ + 2 * M ^ 3 * c₃) * c₅ +
    M ^ 3 * c₄ ^ 2 + 2 * M ^ 4 * c₃ * c₄ + M ^ 5 * c₃ ^ 2

theorem risCountDerivDen_def (c₃ c₄ c₅ M : ℝ) :
    risCountDerivDen c₃ c₄ c₅ M =
      M * c₅ ^ 2 + (2 * M ^ 2 * c₄ + 2 * M ^ 3 * c₃) * c₅ +
        M ^ 3 * c₄ ^ 2 + 2 * M ^ 4 * c₃ * c₄ + M ^ 5 * c₃ ^ 2 := by rfl

/-- `risCountDerivDen c₃ c₄ c₅ M` factors as $M (c_3 M^2 + c_4 M + c_5)^2$. -/
@[simp, grind =]
theorem risCountDerivDen_eq_mul_sq (c₃ c₄ c₅ M : ℝ) :
    risCountDerivDen c₃ c₄ c₅ M = M * (c₃ * M ^ 2 + c₄ * M + c₅) ^ 2 := by
  unfold risCountDerivDen; ring

/-- For $M \ge 0$, `risCountDerivDen` equals $(M^{3/2} c_4 + M^{1/2} c_5 + M^{5/2} c_3)^2$. -/
theorem risCountDerivDen_eq_rpow_sq (c₃ c₄ c₅ M : ℝ) (hM : 0 ≤ M) :
    risCountDerivDen c₃ c₄ c₅ M =
      (M ^ ((3 : ℝ) / 2) * c₄ + M ^ ((1 : ℝ) / 2) * c₅ + M ^ ((5 : ℝ) / 2) * c₃) ^ 2 := by
  rw [risCountDerivDen_eq_mul_sq]
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · simp [Real.zero_rpow]
  · have h32 : M ^ ((3 : ℝ) / 2) = M ^ ((1 : ℝ) / 2) * M := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hMpos, Real.rpow_one]
    have h52 : M ^ ((5 : ℝ) / 2) = M ^ ((1 : ℝ) / 2) * M ^ 2 := by
      rw [show (5 : ℝ) / 2 = 1 / 2 + 2 by norm_num, Real.rpow_add hMpos, Real.rpow_two]
    have hsq : (M ^ ((1 : ℝ) / 2)) ^ 2 = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
    rw [h32, h52, show (M ^ ((1 : ℝ) / 2) * M * c₄ + M ^ ((1 : ℝ) / 2) * c₅ +
      M ^ ((1 : ℝ) / 2) * M ^ 2 * c₃) ^ 2 =
      (M ^ ((1 : ℝ) / 2)) ^ 2 * (c₃ * M ^ 2 + c₄ * M + c₅) ^ 2 by ring, hsq]

/-- `risCountDerivDen` is strictly positive whenever $M > 0$ and $c_3 M^2 + c_4 M + c_5 \ne 0$. -/
theorem risCountDerivDen_pos {c₃ c₄ c₅ M : ℝ}
    (hM : 0 < M) (hden : c₃ * M ^ 2 + c₄ * M + c₅ ≠ 0) : 0 < risCountDerivDen c₃ c₄ c₅ M := by
  rw [risCountDerivDen_eq_mul_sq]; exact mul_pos hM (sq_pos_of_ne_zero hden)

/-- Derivative of `highSnrEERISCount c₁ c₂ c₃ c₄ c₅` at $M > 0$. -/
theorem hasDerivAt_highSnrEERISCount (c₁ c₂ c₃ c₄ c₅ M : ℝ)
    (hM : 0 < M) (hden : c₃ * M ^ 2 + c₄ * M + c₅ ≠ 0) :
    HasDerivAt (highSnrEERISCount c₁ c₂ c₃ c₄ c₅)
      (risCountDerivNum c₁ c₂ c₃ c₄ c₅ M / risCountDerivDen c₃ c₄ c₅ M) M := by
  unfold highSnrEERISCount
  have hnum : HasDerivAt (fun x : ℝ => c₁ * Real.log x + c₂) (c₁ * M⁻¹) M := by
    simpa using ((Real.hasDerivAt_log hM.ne').const_mul c₁).add_const c₂
  have hquad : HasDerivAt (fun x : ℝ => c₃ * x ^ 2 + c₄ * x + c₅) (2 * c₃ * M + c₄) M :=
    ((((hasDerivAt_pow 2 M).const_mul c₃).add
      ((hasDerivAt_id M).const_mul c₄)).add_const c₅).congr_deriv (by ring)
  refine (hnum.div hquad hden).congr_deriv ?_
  rw [risCountDerivDen_eq_mul_sq, risCountDerivNum]
  field_simp [hM.ne', hden]; ring

/-- Value of `deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅)` at $M > 0$. -/
theorem deriv_highSnrEERISCount (c₁ c₂ c₃ c₄ c₅ M : ℝ)
    (hM : 0 < M) (hden : c₃ * M ^ 2 + c₄ * M + c₅ ≠ 0) :
    deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) M =
      risCountDerivNum c₁ c₂ c₃ c₄ c₅ M / risCountDerivDen c₃ c₄ c₅ M :=
  (hasDerivAt_highSnrEERISCount c₁ c₂ c₃ c₄ c₅ M hM hden).deriv

/-- Exact three-term decomposition of `risCountDerivNum`. -/
theorem risCountDerivNum_eq_three_terms (c₁ c₂ c₃ c₄ c₅ M : ℝ) :
    risCountDerivNum c₁ c₂ c₃ c₄ c₅ M =
      (c₁ - c₂) * (M * c₄ + M ^ 2 * c₃) + (c₁ * c₅ - M ^ 2 * c₂ * c₃) +
        (-M * Real.log M * (c₁ * c₄ + 2 * M * c₁ * c₃)) := by
  unfold risCountDerivNum; ring

/-- Displayed three-term grouping in the source text with an extra $c_1$ factor on $M c_4$. -/
noncomputable def risCountDerivNumPaperDecomp (c₁ c₂ c₃ c₄ c₅ M : ℝ) : ℝ :=
  (c₁ - c₂) * (M * c₁ * c₄ + M ^ 2 * c₃) + (c₁ * c₅ - M ^ 2 * c₂ * c₃) +
    (-M * Real.log M * (c₁ * c₄ + 2 * M * c₁ * c₃))

/-- Difference between `risCountDerivNumPaperDecomp` and `risCountDerivNum`. -/
theorem risCountDerivNumPaperDecomp_sub_exact (c₁ c₂ c₃ c₄ c₅ M : ℝ) :
    risCountDerivNumPaperDecomp c₁ c₂ c₃ c₄ c₅ M - risCountDerivNum c₁ c₂ c₃ c₄ c₅ M =
      (c₁ - c₂) * (c₁ - 1) * M * c₄ := by
  unfold risCountDerivNumPaperDecomp risCountDerivNum; ring

/-- Counterexample showing `risCountDerivNumPaperDecomp ≠ risCountDerivNum`. -/
theorem risCountDerivNumPaperDecomp_ne_exact_counterexample :
    risCountDerivNumPaperDecomp 2 3 1 1 1 1 ≠ risCountDerivNum 2 3 1 1 1 1 := by
  intro h; have hsub := sub_eq_zero.mpr h
  rw [risCountDerivNumPaperDecomp_sub_exact] at hsub; norm_num at hsub

/-- Sharp concave Jensen inequality for the base-$2$ logarithm sum-rate gap:
$K \log_2(\sum_{k=1}^K x_k) - \sum_{k=1}^K \log_2 x_k \ge K \log_2 K$. -/
theorem jensen_logb_sum_sub_sum_logb {K : ℕ} (hK : 0 < K)
    (x : Fin K → ℝ) (hx : ∀ k : Fin K, 0 < x k) :
    (K : ℝ) * Real.logb 2 K ≤
      (K : ℝ) * Real.logb 2 (∑ k : Fin K, x k) - ∑ k : Fin K, Real.logb 2 (x k) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw_sum : ∑ _i : Fin K, (K : ℝ)⁻¹ = 1 := by simp [hKne]
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _ _ ↦ inv_nonneg.mpr hKpos.le) hw_sum (fun i _ ↦ hx i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hsum_pos : 0 < ∑ k : Fin K, x k :=
    Finset.sum_pos (fun i _ ↦ hx i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
  rw [Real.log_mul (inv_ne_zero hKne) hsum_pos.ne', Real.log_inv] at hjensen
  have hmul : ∑ i : Fin K, Real.log (x i) ≤
      (K : ℝ) * Real.log (∑ i : Fin K, x i) - (K : ℝ) * Real.log K := by
    linarith [(inv_mul_le_iff₀ hKpos).mp hjensen]
  have hdiv := div_le_div_of_nonneg_right hmul hlog2.le
  unfold Real.logb; rw [← Finset.sum_div]
  rw [sub_div, mul_div_assoc, mul_div_assoc] at hdiv; linarith

/-- Counterexample refuting the displayed inequality without the factor $K$ on the first term. -/
theorem jensen_paper_inequality_counterexample :
    ¬ (Real.logb 2 (∑ _k : Fin 2, (1 / 16 : ℝ)) -
        ∑ _k : Fin 2, Real.logb 2 (1 / 16 : ℝ) ≤ (2 : ℝ) * Real.logb 2 2) := by
  have h16 : (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ := by norm_num
  have h8 : (∑ _k : Fin 2, (1 / 16 : ℝ)) = ((2 : ℝ) ^ 3)⁻¹ := by norm_num
  have hlogb2 : Real.logb 2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  rw [h8, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    h16, Real.logb_inv, Real.logb_inv, Real.logb_pow, Real.logb_pow, hlogb2]; norm_num

/-- High-SNR counterexample refuting the $K$-scaled reversed Jensen inequality
$K \log_2(\sum_{k=1}^K x_k) - \sum_{k=1}^K \log_2 x_k \le K \log_2 K$ with $x_k \ge 1$ for
every user. -/
theorem jensen_paper_scaled_inequality_counterexample :
    ∃ x : Fin 2 → ℝ, (∀ k : Fin 2, 1 ≤ x k) ∧
      ¬ ((2 : ℝ) * Real.logb 2 (∑ k : Fin 2, x k) - ∑ k : Fin 2, Real.logb 2 (x k) ≤
        (2 : ℝ) * Real.logb 2 2) := by
  refine ⟨![(16 : ℝ), 1], fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.logb_one, add_zero]
  have hlogb2 : Real.logb 2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  have hlog16 : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow, hlogb2]; norm_num
  have hlt : (4 : ℝ) < Real.logb 2 (16 + 1) := by
    rw [← hlog16]; exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  linarith

/-- Equivalence of $\frac{2 B K}{\ln 2} < B K \log_2 S$ and $S > e^2$. -/
theorem risCount_c1_lt_c2_iff_exp_sq_lt {B S : ℝ} {K : ℕ}
    (hB : 0 < B) (hK : 0 < K) (hS : 0 < S) :
    2 * B * (K : ℝ) / Real.log 2 < B * (K : ℝ) * Real.logb 2 S ↔ Real.exp 2 < S := by
  have hBK : 0 < B * (K : ℝ) := mul_pos hB (Nat.cast_pos.mpr hK)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold Real.logb
  calc 2 * B * (K : ℝ) / Real.log 2 < B * (K : ℝ) * (Real.log S / Real.log 2)
      ↔ (B * (K : ℝ) / Real.log 2) * 2 < (B * (K : ℝ) / Real.log 2) * Real.log S := by
        constructor <;> intro h <;> linarith [
          show 2 * B * (K : ℝ) / Real.log 2 = (B * (K : ℝ) / Real.log 2) * 2 by ring,
          show B * (K : ℝ) * (Real.log S / Real.log 2) =
            (B * (K : ℝ) / Real.log 2) * Real.log S by ring]
    _ ↔ 2 < Real.log S := mul_lt_mul_iff_right₀ (div_pos hBK hlog2)
    _ ↔ Real.exp 2 < S := Real.lt_log_iff_exp_lt hS

private theorem log_nine_lt_five_halves : Real.log (9 : ℝ) < 5 / 2 := by
  have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp5 : (81 : ℝ) < Real.exp 5 := by
    have := pow_lt_pow_left₀ h1 (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : 5 ≠ 0)
    linarith [show (81 : ℝ) < (5 / 2) ^ 5 by norm_num]
  have hsq : (9 : ℝ) ^ 2 < (Real.exp (5 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num at *; exact hexp5
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq)

/-- Concrete $K = 2$ high-SNR counterexample refuting
$L^2 (\sum_k g_k) / \sigma^2 > e^2 \implies c_1 < c_2$ even when every user individually satisfies
$L^2 g_k / \sigma^2 > 1$, showing that dropping the Jensen gap renders the condition insufficient
and leaves `risCountDerivNum > 0` at $M = 1$. -/
theorem exists_counterexample_appendixC_c1_lt_c2 :
    ∃ (B L σ : ℝ) (g : Fin 2 → ℝ),
      0 < B ∧ Real.exp 1 < L ∧ 0 < σ ∧ (∀ k, 0 < g k) ∧
      (∀ k, 1 < L ^ 2 * g k / σ ^ 2) ∧
      1 < (∑ k : Fin 2, g k) / σ ^ 2 ∧
      Real.exp 2 < L ^ 2 * (∑ k : Fin 2, g k) / σ ^ 2 ∧
      risCountC2 B L σ g < risCountC1 B 2 ∧
      0 < risCountDerivNum (risCountC1 B 2) (risCountC2 B L σ g)
        (risCountC3 1 L g) (risCountC4 L 1 1) (risCountC5 2 0 3 1) 1 := by
  refine ⟨1, 3, 1, ![(1 : ℝ) / 8, (8 : ℝ) / 9], by norm_num,
    by linarith [Real.exp_one_lt_d9], by norm_num,
    fun k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num, ?_, ?_, ?_⟩
  · have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    simp [Fin.sum_univ_two]; nlinarith [Real.exp_pos 1]
  · unfold risCountC2 risCountC1 Real.logb
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, inv_one, mul_one, one_mul, Nat.cast_ofNat]
    have hprod : Real.log ((3 : ℝ) ^ 2 * (1 / 8)) + Real.log ((3 : ℝ) ^ 2 * (8 / 9)) =
        Real.log (9 : ℝ) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [← add_div, hprod, show (2 : ℝ) * 2 / Real.log 2 = 4 / Real.log 2 by ring]
    exact div_lt_div_of_pos_right (by linarith [log_nine_lt_five_halves]) (Real.log_pos one_lt_two)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc1 : risCountC1 1 2 = 4 / Real.log 2 := by unfold risCountC1; norm_num
    have hc2 : risCountC2 1 3 1 ![(1 : ℝ) / 8, (8 : ℝ) / 9] = Real.log 9 / Real.log 2 := by
      unfold risCountC2 Real.logb
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_pow, inv_one, mul_one, one_mul]
      rw [← add_div, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hc3 : risCountC3 1 3 ![(1 : ℝ) / 8, (8 : ℝ) / 9] = 73 / 8 := by
      unfold risCountC3; simp [Fin.sum_univ_two]; norm_num
    have hc4 : risCountC4 3 1 1 = 2 := by unfold risCountC4; norm_num
    have hc5 : risCountC5 2 0 3 1 = 3 := by unfold risCountC5; norm_num
    rw [hc1, hc2, hc3, hc4, hc5]
    have hnum_eq : risCountDerivNum (4 / Real.log 2) (Real.log 9 / Real.log 2) (73 / 8) 2 3 1 =
        (113 / 2 - (81 / 4) * Real.log 9) / Real.log 2 := by
      unfold risCountDerivNum
      simp only [one_pow, Real.log_one]
      field_simp [hlog2.ne']; ring
    rw [hnum_eq]
    exact div_pos (by linarith [log_nine_lt_five_halves]) hlog2

/-- Automatic positivity of $c_4 + M c_3$ on the actual static-power constants whenever
$c_5 = K P_U + (N + M) P_B < M^2 c_3$ and all hardware powers are non-negative. -/
theorem risCountC4_add_mul_pos_of_c5_lt {K : ℕ} {L P_R P_B P_U N M c₃ : ℝ}
    (hN : 0 ≤ N) (hPU : 0 ≤ P_U) (hLPR : 0 ≤ L * P_R) (hPB : 0 ≤ P_B) (hM : 0 < M)
    (hc₅ : risCountC5 K P_U (N + M) P_B < M ^ 2 * c₃) :
    0 < risCountC4 L P_R P_B + M * c₃ := by
  unfold risCountC4 risCountC5 at *
  have h1 : M * P_B < M * (M * c₃) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg K) hPU, mul_nonneg hN hPB]
  linarith [lt_of_mul_lt_mul_left h1 hM.le]

/-- Sufficient conditions ensuring `risCountDerivNum c₁ c₂ c₃ c₄ c₅ M < 0`. -/
theorem risCountDerivNum_neg_of_conditions {c₁ c₂ c₃ c₄ c₅ M : ℝ}
    (hM : 1 ≤ M) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (hc₁₂ : c₁ < c₂) (hc₅ : c₅ < M ^ 2 * c₃) (hc₄ : 0 < c₄ + M * c₃) :
    risCountDerivNum c₁ c₂ c₃ c₄ c₅ M < 0 := by
  rw [risCountDerivNum_eq_three_terms]
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have h1 : (c₁ - c₂) * (M * c₄ + M ^ 2 * c₃) < 0 := by
    rw [show M * c₄ + M ^ 2 * c₃ = M * (c₄ + M * c₃) by ring]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hc₁₂) (mul_pos hMpos hc₄)
  have h2 : c₁ * c₅ - M ^ 2 * c₂ * c₃ < 0 := by
    have hlt1 := mul_lt_mul_of_pos_left hc₅ hc₁
    have hlt2 := mul_lt_mul_of_pos_left hc₁₂ (show 0 < M ^ 2 * c₃ by positivity)
    linarith
  have h3 : -M * Real.log M * (c₁ * c₄ + 2 * M * c₁ * c₃) ≤ 0 := by
    have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
    have hpos : 0 < c₁ * c₄ + 2 * M * c₁ * c₃ := by
      rw [show c₁ * c₄ + 2 * M * c₁ * c₃ = c₁ * ((c₄ + M * c₃) + M * c₃) by ring]; positivity
    nlinarith [mul_nonneg (mul_nonneg hMpos.le hlog) hpos.le]
  linarith

/-- Under the sufficient conditions, `deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) M < 0`. -/
theorem deriv_highSnrEERISCount_neg_of_conditions {c₁ c₂ c₃ c₄ c₅ M : ℝ}
    (hM : 1 ≤ M) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (hc₁₂ : c₁ < c₂) (hc₅ : c₅ < M ^ 2 * c₃) (hc₄ : 0 < c₄ + M * c₃)
    (hden : c₃ * M ^ 2 + c₄ * M + c₅ ≠ 0) :
    deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) M < 0 := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  rw [deriv_highSnrEERISCount c₁ c₂ c₃ c₄ c₅ M hMpos hden]
  exact div_neg_of_neg_of_pos (risCountDerivNum_neg_of_conditions hM hc₁ hc₃ hc₁₂ hc₅ hc₄)
    (risCountDerivDen_pos hMpos hden)

/-- On the system static-power constants `risCountC4` and `risCountC5`, `risCountDerivNum < 0`
holds automatically without an extra positivity assumption on $c_4 + M c_3$. -/
theorem risCountDerivNum_neg_of_system_params {K : ℕ} {c₁ c₂ c₃ L P_R P_B P_U N M : ℝ}
    (hM : 1 ≤ M) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) (hc₁₂ : c₁ < c₂)
    (hN : 0 ≤ N) (hPU : 0 ≤ P_U) (hLPR : 0 ≤ L * P_R) (hPB : 0 ≤ P_B)
    (hc₅ : risCountC5 K P_U (N + M) P_B < M ^ 2 * c₃) :
    risCountDerivNum c₁ c₂ c₃ (risCountC4 L P_R P_B) (risCountC5 K P_U (N + M) P_B) M < 0 :=
  risCountDerivNum_neg_of_conditions hM hc₁ hc₃ hc₁₂ hc₅
    (risCountC4_add_mul_pos_of_c5_lt hN hPU hLPR hPB (zero_lt_one.trans_le hM) hc₅)

private theorem tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem tendsto_quad_inv_atTop (c d e : ℝ) :
    Tendsto (fun M : ℝ ↦ c + d * M⁻¹ + e * M⁻¹ * M⁻¹) atTop (𝓝 c) := by
  simpa using (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul d)).add
    ((tendsto_inv_atTop_zero.const_mul e).mul tendsto_inv_atTop_zero)

private theorem exists_threshold_strictAntiOn_of_ev_deriv_neg {f : ℝ → ℝ}
    (hev : ∀ᶠ M in atTop, deriv f M < 0) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ (∀ M ≥ M₀, deriv f M < 0) ∧ StrictAntiOn f (Ici M₀) := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
  let M₀ := max 1 M₁
  have hderiv : ∀ M ≥ M₀, deriv f M < 0 := fun M hM ↦ hM₁ M ((le_max_right 1 M₁).trans hM)
  exact ⟨M₀, zero_lt_one.trans_le (le_max_left 1 M₁), hderiv,
    strictAntiOn_of_deriv_neg (convex_Ici M₀)
      (fun x hx ↦
        (differentiableAt_of_deriv_ne_zero (hderiv x hx).ne).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (by rw [interior_Ici] at hx; exact hx.le))⟩

private theorem tendsto_log_add_div_quad_atTop (a b c d e : ℝ) (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => (a * Real.log x + b) / (c * x ^ 2 + d * x + e)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun x : ℝ => a * (Real.log x / x) * x⁻¹ + b * x⁻¹ * x⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_log_div_id_atTop.const_mul a).mul tendsto_inv_atTop_zero).add
      ((tendsto_inv_atTop_zero.const_mul b).mul tendsto_inv_atTop_zero)
  have hdiv : Tendsto (fun x : ℝ =>
      (a * (Real.log x / x) * x⁻¹ + b * x⁻¹ * x⁻¹) / (c + d * x⁻¹ + e * x⁻¹ * x⁻¹))
      atTop (𝓝 (0 / c)) := hnum.div (tendsto_quad_inv_atTop c d e) hc
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  rw [show a * (Real.log x / x) * x⁻¹ + b * x⁻¹ * x⁻¹ =
      (a * Real.log x + b) * (x⁻¹ * x⁻¹) by rw [div_eq_mul_inv]; ring,
    show c + d * x⁻¹ + e * x⁻¹ * x⁻¹ = (c * x ^ 2 + d * x + e) * (x⁻¹ * x⁻¹) by
      linear_combination (-c * x * x⁻¹ - c - d * x⁻¹) * h1,
    mul_div_mul_right _ _ (mul_ne_zero (inv_ne_zero hx.ne') (inv_ne_zero hx.ne'))]

/-- As $M \to \infty$, `highSnrEERISCount c₁ c₂ c₃ c₄ c₅ M` tends to $0$ when $c_3 \ne 0$. -/
theorem tendsto_highSnrEERISCount_atTop (c₁ c₂ c₃ c₄ c₅ : ℝ) (hc₃ : c₃ ≠ 0) :
    Tendsto (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) atTop (𝓝 0) :=
  tendsto_log_add_div_quad_atTop c₁ c₂ c₃ c₄ c₅ hc₃

/-- For $c_1 > 0$ and $c_3 > 0$, `deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) M < 0` eventually. -/
theorem eventually_deriv_highSnrEERISCount_neg {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) :
    ∀ᶠ M in atTop, deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) M < 0 := by
  have h_rem : Tendsto (fun M : ℝ =>
      (c₁ * c₃ - 2 * c₂ * c₃) + (c₁ * c₄ - c₂ * c₄) * M⁻¹ -
        c₁ * c₄ * (Real.log M / M) + c₁ * c₅ * M⁻¹ * M⁻¹)
      atTop (𝓝 (c₁ * c₃ - 2 * c₂ * c₃)) := by
    simpa using (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul _)).sub
      (tendsto_log_div_id_atTop.const_mul _)).add
      ((tendsto_inv_atTop_zero.const_mul _).mul tendsto_inv_atTop_zero))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    h_rem.eventually (gt_mem_nhds (by linarith : _ < (c₁ * c₃ - 2 * c₂ * c₃) + 1)),
    (Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < 2 * c₁ * c₃)).eventually_gt_atTop
      ((c₁ * c₃ - 2 * c₂ * c₃) + 1),
    (tendsto_quad_inv_atTop c₃ c₄ c₅).eventually (lt_mem_nhds hc₃)] with M hM hrem hlog hq
  have h1 : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
  have hden_pos : 0 < c₃ * M ^ 2 + c₄ * M + c₅ := by
    rw [show c₃ * M ^ 2 + c₄ * M + c₅ = M ^ 2 * (c₃ + c₄ * M⁻¹ + c₅ * M⁻¹ * M⁻¹) by
      linear_combination (-c₄ * M - c₅ * M * M⁻¹ - c₅) * h1]
    exact mul_pos (sq_pos_of_pos hM) hq
  have hnum_neg : risCountDerivNum c₁ c₂ c₃ c₄ c₅ M < 0 := by
    rw [show risCountDerivNum c₁ c₂ c₃ c₄ c₅ M =
        M ^ 2 * (((c₁ * c₃ - 2 * c₂ * c₃) + (c₁ * c₄ - c₂ * c₄) * M⁻¹ -
          c₁ * c₄ * (Real.log M / M) + c₁ * c₅ * M⁻¹ * M⁻¹) - 2 * c₁ * c₃ * Real.log M) by
      unfold risCountDerivNum; rw [div_eq_mul_inv]
      linear_combination (-c₁ * c₅ * M * M⁻¹ - c₁ * c₅ - M * c₁ * c₄ +
        M * Real.log M * c₁ * c₄ + M * c₂ * c₄) * h1]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hM) (by linarith)
  rw [deriv_highSnrEERISCount c₁ c₂ c₃ c₄ c₅ M hM hden_pos.ne']
  exact div_neg_of_neg_of_pos hnum_neg (risCountDerivDen_pos hM hden_pos.ne')

/-- For $c_1 > 0$ and $c_3 > 0$, `highSnrEERISCount` is strictly decreasing on $[M_0, \infty)$ for
some threshold $M_0 > 0$. -/
theorem exists_threshold_strictAntiOn_highSnrEERISCount {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      (∀ M ≥ M₀, deriv (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) M < 0) ∧
      StrictAntiOn (highSnrEERISCount c₁ c₂ c₃ c₄ c₅) (Ici M₀) :=
  exists_threshold_strictAntiOn_of_ev_deriv_neg (eventually_deriv_highSnrEERISCount_neg hc₁ hc₃)

private theorem risCountQuad_bounds_of_prod {ω P_R P_B P_U N₀ M L : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hω : 0 < ω) (hPR : 0 ≤ P_R) (hPB : 0 ≤ P_B) (hPU : 0 ≤ P_U) (hN₀ : 0 ≤ N₀)
    (hS : 0 < ∑ k : Fin K, g k) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hProd : 2 * P_B / (ω * ∑ k : Fin K, g k) ≤ M * L) :
    (ω * (∑ k : Fin K, g k) / 2) * (M ^ 2 * L ^ 2) ≤
        risCountC3 ω L g * M ^ 2 + risCountC4 L P_R P_B * M + risCountC5 K P_U N₀ P_B ∧
      risCountC3 ω L g * M ^ 2 + risCountC4 L P_R P_B * M + risCountC5 K P_U N₀ P_B ≤
        (ω * (∑ k : Fin K, g k) + P_R + risCountC5 K P_U N₀ P_B) * (M ^ 2 * L ^ 2) := by
  set S : ℝ := ∑ k : Fin K, g k
  have hc₅ : 0 ≤ risCountC5 K P_U N₀ P_B := by unfold risCountC5; positivity
  set c₅ : ℝ := risCountC5 K P_U N₀ P_B
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hML : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le hM hL
  have hM_sq2 : M ≤ M ^ 2 := by nlinarith
  have hL_sq1 : 1 ≤ L ^ 2 := by nlinarith
  have hM_sq : M ≤ M ^ 2 * L ^ 2 := hM_sq2.trans (le_mul_of_one_le_right (sq_nonneg M) hL_sq1)
  have hML_sq : M * L ≤ M ^ 2 * L ^ 2 := by nlinarith
  have h1_sq : 1 ≤ M ^ 2 * L ^ 2 := hML.trans hML_sq
  have hquad : risCountC3 ω L g * M ^ 2 + risCountC4 L P_R P_B * M + c₅ =
      ω * S * (M ^ 2 * L ^ 2) + P_R * (M * L) - P_B * M + c₅ := by
    unfold risCountC3 risCountC4; ring
  rw [hquad]
  refine ⟨?_, ?_⟩
  · have hPB1 : P_B ≤ (ω * S / 2) * (M * L) := by
      have := (div_le_iff₀ (mul_pos hω hS)).mp hProd; linarith
    have hPB2 : P_B * M ≤ (ω * S / 2) * (M ^ 2 * L ^ 2) := by
      calc P_B * M ≤ ((ω * S / 2) * (M * L)) * M := mul_le_mul_of_nonneg_right hPB1 hMpos.le
        _ = (ω * S / 2) * (M ^ 2 * L) := by ring
        _ ≤ (ω * S / 2) * (M ^ 2 * L ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg M]
    have hPR_nn : 0 ≤ P_R * (M * L) := by positivity
    linarith
  · have h1 : P_R * (M * L) ≤ P_R * (M ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_left hML_sq hPR
    have h2 : c₅ ≤ c₅ * (M ^ 2 * L ^ 2) := le_mul_of_one_le_right hc₅ h1_sq
    have h3 : 0 ≤ P_B * M := mul_nonneg hPB hMpos.le
    linarith

private theorem risCountC2_eq_add {B L σ : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hL : 0 < L) (hσ : σ ≠ 0) (hg : ∀ k, 0 < g k) :
    risCountC2 B L σ g = risCountC1 B K * Real.log L +
      (B / Real.log 2) * ∑ k : Fin K, Real.log (g k / σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  unfold risCountC2 risCountC1 Real.logb
  have hsum : ∑ k : Fin K, Real.log (L ^ 2 * g k * (σ ^ 2)⁻¹) / Real.log 2 =
      (2 * (K : ℝ) * Real.log L + ∑ k : Fin K, Real.log (g k / σ ^ 2)) / Real.log 2 := by
    rw [← Finset.sum_div]; congr 1
    have hterm : ∀ k : Fin K,
        Real.log (L ^ 2 * g k * (σ ^ 2)⁻¹) = 2 * Real.log L + Real.log (g k / σ ^ 2) := fun k ↦ by
      rw [show L ^ 2 * g k * (σ ^ 2)⁻¹ = L ^ 2 * (g k / σ ^ 2) by ring,
        Real.log_mul hL2.ne' (div_pos (hg k) hσ2).ne', Real.log_pow, Nat.cast_ofNat]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsum]; ring

/-- Joint $M \times L \to \infty$ Proposition 2 (high-SNR model): for any valid positive system
parameters, there exists a product threshold $T > 0$ such that for all $M \ge 1$ and $L \ge 1$
with $M L \ge T$, `deriv (highSnrEERISCount ...) M < 0`. -/
theorem exists_prod_threshold_deriv_highSnrEERISCount_neg
    {B σ ω P_R P_B P_U N₀ : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hB : 0 < B) (hK : 0 < K) (hσ : σ ≠ 0) (hω : 0 < ω)
    (hPR : 0 ≤ P_R) (hPB : 0 ≤ P_B) (hPU : 0 ≤ P_U) (hN₀ : 0 ≤ N₀) (hg : ∀ k, 0 < g k) :
    ∃ T : ℝ, 0 < T ∧ ∀ M L : ℝ, 1 ≤ M → 1 ≤ L → T ≤ M * L →
      deriv (highSnrEERISCount (risCountC1 B K) (risCountC2 B L σ g)
        (risCountC3 ω L g) (risCountC4 L P_R P_B) (risCountC5 K P_U N₀ P_B)) M < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS : 0 < ∑ k : Fin K, g k :=
    Finset.sum_pos (fun k _ ↦ hg k) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
  set S : ℝ := ∑ k : Fin K, g k
  have hc₁ : 0 < risCountC1 B K := by unfold risCountC1; positivity
  have hc₅ : 0 ≤ risCountC5 K P_U N₀ P_B := by unfold risCountC5; positivity
  set c₁ : ℝ := risCountC1 B K
  set c₂₀ : ℝ := (B / Real.log 2) * ∑ k : Fin K, Real.log (g k / σ ^ 2)
  set c₅ : ℝ := risCountC5 K P_U N₀ P_B
  set A : ℝ := c₁ * c₅ + c₁ * P_R + 2 * c₁ * P_B + |c₂₀| * P_R + |c₂₀| * P_B +
    c₁ * ω * S + 2 * |c₂₀| * ω * S
  set D : ℝ := 2 * c₁ * ω * S
  have hA_nn : 0 ≤ A := by positivity
  have hD_pos : 0 < D := by positivity
  refine ⟨max 1 (max (2 * P_B / (ω * S)) (Real.exp (A / D + 1))),
    zero_lt_one.trans_le (le_max_left _ _), fun M L hM hL hML ↦ ?_⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hProd_pb : 2 * P_B / (ω * S) ≤ M * L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hML
  have hProd_exp : Real.exp (A / D + 1) ≤ M * L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hML
  obtain ⟨hquad_lb, _⟩ := risCountQuad_bounds_of_prod hω hPR hPB hPU hN₀ hS hM hL hProd_pb
  have hquad_pos : 0 < risCountC3 ω L g * M ^ 2 + risCountC4 L P_R P_B * M + c₅ :=
    lt_of_lt_of_le (by positivity) hquad_lb
  have hM_sq2 : M ≤ M ^ 2 := by nlinarith
  have hL_sq1 : 1 ≤ L ^ 2 := by nlinarith
  have hM_sq : M ≤ M ^ 2 * L ^ 2 := hM_sq2.trans (le_mul_of_one_le_right (sq_nonneg M) hL_sq1)
  have hML1 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le hM hL
  have hML_sq : M * L ≤ M ^ 2 * L ^ 2 := by nlinarith
  have h1_sq : 1 ≤ M ^ 2 * L ^ 2 := hML1.trans hML_sq
  have hMlogM : M * Real.log M ≤ M ^ 2 * L ^ 2 := by
    calc M * Real.log M ≤ M * M :=
          mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos hMpos).trans (by linarith)) hMpos.le
      _ ≤ M ^ 2 * L ^ 2 := by
          rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg M) hL_sq1
  have hMlogL : M * Real.log L ≤ M ^ 2 * L ^ 2 := by
    calc M * Real.log L ≤ M * L :=
          mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos hLpos).trans (by linarith)) hMpos.le
      _ ≤ M ^ 2 * L ^ 2 := hML_sq
  have hc₂_eq : risCountC2 B L σ g = c₁ * Real.log L + c₂₀ := risCountC2_eq_add hLpos hσ hg
  have hlogML : Real.log M + Real.log L = Real.log (M * L) :=
    (Real.log_mul hMpos.ne' hLpos.ne').symm
  have hnum_eq : risCountDerivNum c₁ (risCountC2 B L σ g)
      (risCountC3 ω L g) (risCountC4 L P_R P_B) c₅ M =
      c₁ * c₅ + c₁ * P_R * (M * L) - c₁ * P_B * M -
        c₁ * P_R * (M * L) * Real.log M + c₁ * P_B * (M * Real.log M) -
        c₁ * P_R * (M * L) * Real.log L + c₁ * P_B * (M * Real.log L) -
        c₂₀ * P_R * (M * L) + c₂₀ * P_B * M +
        c₁ * ω * S * (M ^ 2 * L ^ 2) + (-2 * c₂₀) * ω * S * (M ^ 2 * L ^ 2) -
        D * (M ^ 2 * L ^ 2) * Real.log (M * L) := by
    rw [hc₂_eq, ← hlogML]
    unfold risCountDerivNum risCountC3 risCountC4; ring
  have hnum_ub : risCountDerivNum c₁ (risCountC2 B L σ g)
      (risCountC3 ω L g) (risCountC4 L P_R P_B) c₅ M ≤
      (M ^ 2 * L ^ 2) * (A - D * Real.log (M * L)) := by
    rw [hnum_eq]
    have t1 : c₁ * c₅ ≤ c₁ * c₅ * (M ^ 2 * L ^ 2) :=
      le_mul_of_one_le_right (mul_nonneg hc₁.le hc₅) h1_sq
    have t2 : c₁ * P_R * (M * L) ≤ c₁ * P_R * (M ^ 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hML_sq (mul_nonneg hc₁.le hPR)
    have t3 : 0 ≤ c₁ * P_B * M := by positivity
    have t4 : 0 ≤ c₁ * P_R * (M * L) * Real.log M :=
      mul_nonneg (by positivity) (Real.log_nonneg hM)
    have t5 : c₁ * P_B * (M * Real.log M) ≤ c₁ * P_B * (M ^ 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hMlogM (mul_nonneg hc₁.le hPB)
    have t6 : 0 ≤ c₁ * P_R * (M * L) * Real.log L :=
      mul_nonneg (by positivity) (Real.log_nonneg hL)
    have t7 : c₁ * P_B * (M * Real.log L) ≤ c₁ * P_B * (M ^ 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hMlogL (mul_nonneg hc₁.le hPB)
    have t8 : -c₂₀ * P_R * (M * L) ≤ |c₂₀| * P_R * (M ^ 2 * L ^ 2) := by
      calc -c₂₀ * P_R * (M * L) ≤ |c₂₀| * P_R * (M * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_abs c₂₀) hPR)
              (mul_pos hMpos hLpos).le
        _ ≤ |c₂₀| * P_R * (M ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hML_sq (mul_nonneg (abs_nonneg c₂₀) hPR)
    have t9 : c₂₀ * P_B * M ≤ |c₂₀| * P_B * (M ^ 2 * L ^ 2) := by
      calc c₂₀ * P_B * M ≤ |c₂₀| * P_B * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c₂₀) hPB) hMpos.le
        _ ≤ |c₂₀| * P_B * (M ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hM_sq (mul_nonneg (abs_nonneg c₂₀) hPB)
    have t10 : (-2 * c₂₀) * ω * S * (M ^ 2 * L ^ 2) ≤ 2 * |c₂₀| * ω * S * (M ^ 2 * L ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [neg_le_abs c₂₀, mul_pos hω hS]
    linarith [show (M ^ 2 * L ^ 2) * (A - D * Real.log (M * L)) =
      c₁ * c₅ * (M ^ 2 * L ^ 2) + c₁ * P_R * (M ^ 2 * L ^ 2) +
        c₁ * P_B * (M ^ 2 * L ^ 2) + c₁ * P_B * (M ^ 2 * L ^ 2) +
        |c₂₀| * P_R * (M ^ 2 * L ^ 2) + |c₂₀| * P_B * (M ^ 2 * L ^ 2) +
        c₁ * ω * S * (M ^ 2 * L ^ 2) + 2 * |c₂₀| * ω * S * (M ^ 2 * L ^ 2) -
        D * (M ^ 2 * L ^ 2) * Real.log (M * L) by dsimp only [A]; ring]
  have hlog_ge : A / D + 1 ≤ Real.log (M * L) := by
    rw [← Real.log_exp (A / D + 1)]
    exact Real.log_le_log (Real.exp_pos _) hProd_exp
  have hneg : A - D * Real.log (M * L) < 0 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hD_pos.le
    rw [mul_add, mul_div_cancel₀ _ hD_pos.ne', mul_one] at hmul; linarith
  have hnum_neg : risCountDerivNum c₁ (risCountC2 B L σ g)
      (risCountC3 ω L g) (risCountC4 L P_R P_B) c₅ M < 0 :=
    lt_of_le_of_lt hnum_ub (mul_neg_of_pos_of_neg (by positivity) hneg)
  rw [deriv_highSnrEERISCount c₁ (risCountC2 B L σ g)
    (risCountC3 ω L g) (risCountC4 L P_R P_B) c₅ M hMpos hquad_pos.ne']
  exact div_neg_of_neg_of_pos hnum_neg (risCountDerivDen_pos hMpos hquad_pos.ne')

/-! ## Section V-B-2: Exact Non-Approximate Multi-User RIS-Count Model -/

/-- Exact non-approximate multi-user zero-forcing energy efficiency as a function of RIS count $M$.
-/
noncomputable def exactZFEERISCount (B L σ : ℝ) {K : ℕ} (g : Fin K → ℝ)
    (c₃ c₄ c₅ M : ℝ) : ℝ :=
  (B * ∑ k : Fin K, Real.logb 2 (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) /
    (c₃ * M ^ 2 + c₄ * M + c₅)

theorem exactZFEERISCount_def (B L σ : ℝ) {K : ℕ} (g : Fin K → ℝ) (c₃ c₄ c₅ M : ℝ) :
    exactZFEERISCount B L σ g c₃ c₄ c₅ M =
      (B * ∑ k : Fin K, Real.logb 2 (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) /
        (c₃ * M ^ 2 + c₄ * M + c₅) := by rfl

private theorem tendsto_log_one_add_sq_div_sq (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + a * x ^ 2) / x ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun x : ℝ ↦ 1 / x ^ 2) atTop (𝓝 0) := by
    simpa [one_div, pow_two] using hinv.mul hinv
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + a * x ^ 2) / (1 + a * x ^ 2)) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simp
    · exact tendsto_log_div_id_atTop.comp (tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hapos))
  refine (by simpa using hlog.mul (hinv2.add tendsto_const_nhds) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + a * x ^ 2) / (1 + a * x ^ 2) * (1 / x ^ 2 + a))
      atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [(sq_pos_of_pos hx).ne', (by positivity : 1 + a * x ^ 2 ≠ 0)]

/-- As $M \to \infty$, `exactZFEERISCount B L σ g c₃ c₄ c₅ M` vanishes whenever $\sigma \ne 0$,
$g_k \ge 0$, and $c_3 > 0$. -/
theorem tendsto_exactZFEERISCount_atTop {B L σ c₃ c₄ c₅ : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hσ : σ ≠ 0) (hg : ∀ k, 0 ≤ g k) (hc₃ : 0 < c₃) :
    Tendsto (exactZFEERISCount B L σ g c₃ c₄ c₅) atTop (𝓝 0) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsum : Tendsto (fun M : ℝ ↦
      ∑ k ∈ (Finset.univ : Finset (Fin K)),
        Real.log (1 + (L ^ 2 * g k / σ ^ 2) * M ^ 2) / M ^ 2) atTop (𝓝 0) := by
    induction (Finset.univ : Finset (Fin K)) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      simpa using (tendsto_log_one_add_sq_div_sq (L ^ 2 * g a / σ ^ 2)
        (by have := hg a; positivity)).add ih
  have hnum : Tendsto (fun M : ℝ ↦
      (B / Real.log 2) * ∑ k : Fin K, Real.log (1 + (L ^ 2 * g k / σ ^ 2) * M ^ 2) / M ^ 2)
      atTop (𝓝 0) := by
    simpa using hsum.const_mul (B / Real.log 2)
  have hdiv : Tendsto (fun M : ℝ ↦
      ((B / Real.log 2) * ∑ k : Fin K, Real.log (1 + (L ^ 2 * g k / σ ^ 2) * M ^ 2) / M ^ 2) /
        (c₃ + c₄ * M⁻¹ + c₅ * M⁻¹ * M⁻¹)) atTop (𝓝 (0 / c₃)) :=
    hnum.div (tendsto_quad_inv_atTop c₃ c₄ c₅) hc₃.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  unfold exactZFEERISCount Real.logb
  have hnum_eq : (B / Real.log 2) *
      (∑ k : Fin K, Real.log (1 + (L ^ 2 * g k / σ ^ 2) * M ^ 2) / M ^ 2) =
      (B * ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) / Real.log 2) * (M ^ 2)⁻¹ := by
    rw [← Finset.sum_div, ← Finset.sum_div]
    simp_rw [show ∀ k : Fin K, 1 + (L ^ 2 * g k / σ ^ 2) * M ^ 2 =
      1 + M ^ 2 * L ^ 2 * g k / σ ^ 2 from fun k ↦ by ring]; ring
  have hden_eq : c₃ + c₄ * M⁻¹ + c₅ * M⁻¹ * M⁻¹ = (c₃ * M ^ 2 + c₄ * M + c₅) * (M ^ 2)⁻¹ := by
    field_simp [hM.ne']
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (inv_ne_zero (sq_pos_of_pos hM).ne')]

/-- Derivative of `exactZFEERISCount B L σ g c₃ c₄ c₅` at $M > 0$. -/
theorem hasDerivAt_exactZFEERISCount {B L σ c₃ c₄ c₅ M : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hσ : σ ≠ 0) (hg : ∀ k, 0 ≤ g k) (hM : 0 < M) (hden : c₃ * M ^ 2 + c₄ * M + c₅ ≠ 0) :
    HasDerivAt (exactZFEERISCount B L σ g c₃ c₄ c₅)
      (((B / Real.log 2) *
        ((c₃ * M ^ 2 + c₄ * M + c₅) *
          (∑ k : Fin K, (2 * M * L ^ 2 * g k / σ ^ 2) / (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) -
        (2 * c₃ * M + c₄) *
          (∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)))) /
        (c₃ * M ^ 2 + c₄ * M + c₅) ^ 2) M := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + x ^ 2 * L ^ 2 * g k / σ ^ 2))
        (((2 * M * L ^ 2 * g k / σ ^ 2) / (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) / Real.log 2) M :=
    fun k _ ↦ by
      have hpos : 0 < 1 + M ^ 2 * L ^ 2 * g k / σ ^ 2 := by have := hg k; positivity
      have harg : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 * L ^ 2 * g k / σ ^ 2)
          (2 * M * L ^ 2 * g k / σ ^ 2) M :=
        ((((((hasDerivAt_pow 2 M).mul_const (L ^ 2)).mul_const (g k)).div_const
          (σ ^ 2)).const_add 1).congr_deriv (by ring))
      unfold Real.logb; exact (harg.log hpos.ne').div_const (Real.log 2)
  have hquad : HasDerivAt (fun x : ℝ ↦ c₃ * x ^ 2 + c₄ * x + c₅) (2 * c₃ * M + c₄) M :=
    ((((hasDerivAt_pow 2 M).const_mul c₃).add
      ((hasDerivAt_id M).const_mul c₄)).add_const c₅).congr_deriv (by ring)
  unfold exactZFEERISCount
  refine (((HasDerivAt.fun_sum hterm).const_mul B).div hquad hden).congr_deriv ?_
  unfold Real.logb; simp_rw [← Finset.sum_div]; ring

/-- Exact non-approximate RIS-count decrease: for $B > 0$, $L > 0$, $\sigma \ne 0$, $K > 0$,
$g_k > 0$, and $c_3 > 0$, there exists $M_0 > 0$ such that `exactZFEERISCount` has negative
derivative and is strictly decreasing on $[M_0, \infty)$. -/
theorem exists_threshold_strictAntiOn_exactZFEERISCount
    {B L σ c₃ c₄ c₅ : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hB : 0 < B) (hL : 0 < L) (hσ : σ ≠ 0) (hK : 0 < K)
    (hg : ∀ k, 0 < g k) (hc₃ : 0 < c₃) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      (∀ M ≥ M₀, deriv (exactZFEERISCount B L σ g c₃ c₄ c₅) M < 0) ∧
      StrictAntiOn (exactZFEERISCount B L σ g c₃ c₄ c₅) (Ici M₀) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k₀ : Fin K := ⟨0, hK⟩
  have hqt := tendsto_quad_inv_atTop c₃ c₄ c₅
  have hquad_ev : ∀ᶠ M in atTop,
      0 < c₃ * M ^ 2 + c₄ * M + c₅ ∧ c₃ * M ^ 2 + c₄ * M + c₅ ≤ 2 * c₃ * M ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hqt.eventually (lt_mem_nhds hc₃),
      hqt.eventually (gt_mem_nhds (by linarith : c₃ < 2 * c₃))] with M hM hq1 hq2
    rw [show c₃ * M ^ 2 + c₄ * M + c₅ = M ^ 2 * (c₃ + c₄ * M⁻¹ + c₅ * M⁻¹ * M⁻¹) by
      field_simp [hM.ne']]
    exact ⟨mul_pos (sq_pos_of_pos hM) hq1, by nlinarith [sq_pos_of_pos hM]⟩
  have hlin_lb : ∀ᶠ M in atTop, c₃ * M ≤ 2 * c₃ * M + c₄ := by
    filter_upwards [eventually_ge_atTop ((-c₄) / c₃)] with M hM
    linarith [(div_le_iff₀ hc₃).mp hM]
  have hlog_big : ∀ᶠ M in atTop,
      4 * (K : ℝ) + 1 < Real.log (1 + M ^ 2 * L ^ 2 * g k₀ / σ ^ 2) := by
    have hcoeff : 0 < L ^ 2 * g k₀ / σ ^ 2 := div_pos (mul_pos (sq_pos_of_pos hL) (hg k₀)) hσ2
    have harg : Tendsto (fun M : ℝ ↦ 1 + M ^ 2 * L ^ 2 * g k₀ / σ ^ 2) atTop atTop :=
      (tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hcoeff)).congr (fun M ↦ by ring)
    exact (Real.tendsto_log_atTop.comp harg).eventually_gt_atTop (4 * (K : ℝ) + 1)
  refine exists_threshold_strictAntiOn_of_ev_deriv_neg ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hquad_ev, hlin_lb, hlog_big] with
    M hM ⟨hqpos, hqub⟩ hllb hlogk
  rw [(hasDerivAt_exactZFEERISCount hσ (fun k ↦ (hg k).le) hM hqpos.ne').deriv]
  have hsum_frac : ∑ k : Fin K,
      (2 * M * L ^ 2 * g k / σ ^ 2) / (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) ≤ 2 * (K : ℝ) / M := by
    calc _ ≤ ∑ _k : Fin K, (2 / M) := Finset.sum_le_sum fun k _ ↦ by
          have hgk := hg k; rw [div_le_div_iff₀ (by positivity) hM]
          have hnn : 0 ≤ M ^ 2 * L ^ 2 * g k / σ ^ 2 := by positivity
          nlinarith [show 2 * M * L ^ 2 * g k / σ ^ 2 * M = 2 * (M ^ 2 * L ^ 2 * g k / σ ^ 2)
            by ring]
      _ = 2 * (K : ℝ) / M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfirst_le : (c₃ * M ^ 2 + c₄ * M + c₅) *
      (∑ k : Fin K, (2 * M * L ^ 2 * g k / σ ^ 2) / (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) ≤
      4 * c₃ * (K : ℝ) * M := by
    calc _ ≤ (2 * c₃ * M ^ 2) * (2 * (K : ℝ) / M) :=
          mul_le_mul hqub hsum_frac (Finset.sum_nonneg fun k _ ↦ by have := hg k; positivity)
            (by positivity)
      _ = 4 * c₃ * (K : ℝ) * M := by field_simp [hM.ne']; ring
  have hlog_sum_gt : 4 * (K : ℝ) + 1 < ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) :=
    hlogk.trans_le (Finset.single_le_sum
      (f := fun k : Fin K ↦ Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2))
      (fun k _ ↦ Real.log_nonneg (le_add_of_nonneg_right (by have := hg k; positivity)))
      (Finset.mem_univ k₀))
  have h1 := mul_lt_mul_of_pos_left hlog_sum_gt (mul_pos hc₃ hM)
  have h2 := mul_le_mul_of_nonneg_right hllb (by linarith [Nat.cast_nonneg (α := ℝ) K] :
    0 ≤ ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2))
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hB hlog2)
    (by nlinarith [mul_pos hc₃ hM])) (sq_pos_of_pos hqpos)

/-- Joint $M \times L \to \infty$ Proposition 2 (exact multi-user model): for any valid positive
system parameters, there exists a product threshold $T > 0$ such that for all $M \ge 1$ and
$L \ge 1$ with $M L \ge T$, `deriv (exactZFEERISCount ...) M < 0`. -/
theorem exists_prod_threshold_deriv_exactZFEERISCount_neg
    {B σ ω P_R P_B P_U N₀ : ℝ} {K : ℕ} {g : Fin K → ℝ}
    (hB : 0 < B) (hK : 0 < K) (hσ : σ ≠ 0) (hω : 0 < ω)
    (hPR : 0 ≤ P_R) (hPB : 0 ≤ P_B) (hPU : 0 ≤ P_U) (hN₀ : 0 ≤ N₀) (hg : ∀ k, 0 < g k) :
    ∃ T : ℝ, 0 < T ∧ ∀ M L : ℝ, 1 ≤ M → 1 ≤ L → T ≤ M * L →
      deriv (exactZFEERISCount B L σ g
        (risCountC3 ω L g) (risCountC4 L P_R P_B) (risCountC5 K P_U N₀ P_B)) M < 0 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS : 0 < ∑ k : Fin K, g k :=
    Finset.sum_pos (fun k _ ↦ hg k) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
  set S : ℝ := ∑ k : Fin K, g k
  have hc₅ : 0 ≤ risCountC5 K P_U N₀ P_B := by unfold risCountC5; positivity
  set c₅ : ℝ := risCountC5 K P_U N₀ P_B
  set C_hi : ℝ := ω * S + P_R + c₅
  have hChi_pos : 0 < C_hi := by positivity
  let k₀ : Fin K := ⟨0, hK⟩
  set R : ℝ := 2 * (K : ℝ) * C_hi / (ω * S)
  have hR_nn : 0 ≤ R := by positivity
  refine ⟨max 1 (max (2 * P_B / (ω * S)) (Real.exp R * σ ^ 2 / g k₀)),
    zero_lt_one.trans_le (le_max_left _ _), fun M L hM hL hML ↦ ?_⟩
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hProd_pb : 2 * P_B / (ω * S) ≤ M * L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hML
  have hProd_exp : Real.exp R * σ ^ 2 / g k₀ ≤ M * L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hML
  obtain ⟨hquad_lb, hquad_ub⟩ := risCountQuad_bounds_of_prod hω hPR hPB hPU hN₀ hS hM hL hProd_pb
  have hquad_pos : 0 < risCountC3 ω L g * M ^ 2 + risCountC4 L P_R P_B * M + c₅ :=
    lt_of_lt_of_le (by positivity) hquad_lb
  rw [(hasDerivAt_exactZFEERISCount hσ (fun k ↦ (hg k).le) hMpos hquad_pos.ne').deriv]
  have hsum_frac : ∑ k : Fin K,
      (2 * M * L ^ 2 * g k / σ ^ 2) / (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) ≤ 2 * (K : ℝ) / M := by
    calc _ ≤ ∑ _k : Fin K, (2 / M) := Finset.sum_le_sum fun k _ ↦ by
          have hgk := hg k; rw [div_le_div_iff₀ (by positivity) hMpos]
          have hnn : 0 ≤ M ^ 2 * L ^ 2 * g k / σ ^ 2 := by positivity
          nlinarith [show 2 * M * L ^ 2 * g k / σ ^ 2 * M = 2 * (M ^ 2 * L ^ 2 * g k / σ ^ 2)
            by ring]
      _ = 2 * (K : ℝ) / M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfirst_le : (risCountC3 ω L g * M ^ 2 + risCountC4 L P_R P_B * M + c₅) *
      (∑ k : Fin K, (2 * M * L ^ 2 * g k / σ ^ 2) / (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) ≤
      2 * (K : ℝ) * C_hi * M * L ^ 2 := by
    calc _ ≤ (C_hi * (M ^ 2 * L ^ 2)) * (2 * (K : ℝ) / M) :=
          mul_le_mul hquad_ub hsum_frac
            (Finset.sum_nonneg fun k _ ↦ by have := hg k; positivity) (by positivity)
      _ = 2 * (K : ℝ) * C_hi * M * L ^ 2 := by field_simp [hMpos.ne']
  have hlin_lb : ω * S * M * L ^ 2 ≤ 2 * risCountC3 ω L g * M + risCountC4 L P_R P_B := by
    have h1 : P_B ≤ ω * S * (M * L) := by
      have := (div_le_iff₀ (mul_pos hω hS)).mp hProd_pb; linarith
    have hL_sq : L ≤ L ^ 2 := by nlinarith
    have hML_sq2 : M * L ≤ M * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq hMpos.le
    have h2 : ω * S * (M * L) ≤ ω * S * (M * L ^ 2) :=
      mul_le_mul_of_nonneg_left hML_sq2 (mul_pos hω hS).le
    have h3 : 0 ≤ L * P_R := by positivity
    unfold risCountC3 risCountC4; linarith
  have hlogk : R < Real.log (1 + M ^ 2 * L ^ 2 * g k₀ / σ ^ 2) := by
    have hML1 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le hM hL
    have hML_sq : M * L ≤ M ^ 2 * L ^ 2 := by nlinarith
    have hexp_le : Real.exp R ≤ M ^ 2 * L ^ 2 * g k₀ / σ ^ 2 := by
      calc Real.exp R = (Real.exp R * σ ^ 2 / g k₀) * (g k₀ / σ ^ 2) := by
            field_simp [(hg k₀).ne', hσ2.ne']
        _ ≤ (M ^ 2 * L ^ 2) * (g k₀ / σ ^ 2) :=
            mul_le_mul_of_nonneg_right (hProd_exp.trans hML_sq) (div_pos (hg k₀) hσ2).le
        _ = M ^ 2 * L ^ 2 * g k₀ / σ ^ 2 := by ring
    rw [← Real.log_exp R]
    exact Real.log_lt_log (Real.exp_pos R) (by linarith)
  have hlog_sum_gt : R < ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) :=
    hlogk.trans_le (Finset.single_le_sum
      (f := fun k : Fin K ↦ Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2))
      (fun k _ ↦ Real.log_nonneg (le_add_of_nonneg_right (by have := hg k; positivity)))
      (Finset.mem_univ k₀))
  have hcoeff_pos : 0 < ω * S * M * L ^ 2 := by positivity
  have hsecond_gt : 2 * (K : ℝ) * C_hi * M * L ^ 2 <
      (2 * risCountC3 ω L g * M + risCountC4 L P_R P_B) *
        ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) := by
    have hid : (ω * S * M * L ^ 2) * R = 2 * (K : ℝ) * C_hi * M * L ^ 2 := by
      dsimp only [R]; field_simp [(mul_pos hω hS).ne']
    have h1 := mul_lt_mul_of_pos_left hlog_sum_gt hcoeff_pos
    have h2 := mul_le_mul_of_nonneg_right hlin_lb (hR_nn.trans hlog_sum_gt.le)
    linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hB hlog2) (by linarith))
    (sq_pos_of_pos hquad_pos)

/-- Bridge between `SystemModel.energyEfficiency` and `exactZFEERISCount` under zero-forcing
interference cancellation, aligned RIS array gain, and uniform hardware power parameters with
fixed total BS + RIS count $N_0 = N + M$. -/
theorem energyEfficiency_risCount_eq_exactZFEERISCount_of_aligned
    {K M N Na : ℕ} (L : ℕ) (B σ ω₀ pB pR pU : ℝ)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (g : Fin K → ℝ) (h_zf : ∀ k, interferencePower H V_D k = 0)
    (h_gain : ∀ k, ‖userChannelGain H V_D k k‖ ^ 2 = (M : ℝ) ^ 2 * (L : ℝ) ^ 2 * g k)
    (h_pow : (V_Dᴴ * V_D).trace.re = (L : ℝ) ^ 2 * ∑ k : Fin K, (M : ℝ) ^ 2 * g k) :
    energyEfficiency B H V_D σ (fun _ ↦ ω₀) (fun _ ↦ pB) (fun _ : Fin M ↦ pR) L
      (fun _ ↦ pU) =
      exactZFEERISCount B (L : ℝ) σ g (risCountC3 ω₀ (L : ℝ) g)
        (risCountC4 (L : ℝ) pR pB) (risCountC5 K pU ((N : ℝ) + (M : ℝ)) pB) (M : ℝ) := by
  rw [energyEfficiency_def, sumRate_def, totalPower_const_omega, h_pow, staticPower_const,
    exactZFEERISCount_def, risCountC3, risCountC4, risCountC5]
  simp only [userRate_def, userSINR_def, h_zf, h_gain, zero_add, ← Finset.mul_sum]
  congr 1; ring

end Papers.arxiv_2011_08473

end
