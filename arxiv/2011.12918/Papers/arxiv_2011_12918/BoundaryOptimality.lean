module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. A. Khan, Z. A. Malik, A. A. Nasir, M.
   Masood, "Relay Selection & Power Allocation for Maximizing Sum-Throughput of a Buffered Relay
   Network", arXiv:2011.12918 (v1), https://arxiv.org/abs/2011.12918v1, DOI:
   https://doi.org/10.1109/LCOMM.2020.2981882. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2011_12918.SystemModel

/-!
# Rational Factorization and Boundary Optimality of Sum-Throughput

Formalizes the rational rewriting $\uptau_{i,j}(P_j) = \log_2(\mathcal{C}(P_j))$ and the
endpoint optimality theorem (Eq. (4)) from Section III of Khan, Malik, Nasir, and Masood
(`arXiv:2011.12918v1`).

## Main declarations

- `Papers.arxiv_2011_12918.alpha1`, `Papers.arxiv_2011_12918.alpha2`,
  `Papers.arxiv_2011_12918.alpha3`: normalized SNR/INR coefficients
  $\alpha_1 = P_s |g_i|^2 / N_0$, $\alpha_2 = |e_{ij}|^2 / N_0$, $\alpha_3 = |h_j|^2 / N_0$.
- `Papers.arxiv_2011_12918.quadOverLinear`: the rational objective argument
  $\mathcal{C}(P_j) = \frac{(1 + \alpha_1) + (\alpha_2 + \alpha_3 + \alpha_1\alpha_3)P_j
  + \alpha_2\alpha_3 P_j^2}{P_j\alpha_2 + 1}$.
- `Papers.arxiv_2011_12918.sumThroughput_eq_logb_quadOverLinear`: identity
  $\uptau_{i,j}(P_j) = \log_2(\mathcal{C}(P_j))$.
- `Papers.arxiv_2011_12918.quadOverLinear_convexOn_of_le`: convexity of $\mathcal{C}$ on
  $\{P \mid 0 < P\alpha_2 + 1\}$ when $\alpha_3 \le \alpha_2$.
- `Papers.arxiv_2011_12918.quadOverLinear_strictConcaveOn_of_gt`,
  `Papers.arxiv_2011_12918.not_convexOn_quadOverLinear_example`: proof that $\mathcal{C}$ is
  strictly concave (and not convex) when $\alpha_1, \alpha_2 > 0$ and $\alpha_3 > \alpha_2$.
- `Papers.arxiv_2011_12918.sumThroughput_le_max_endpoints`: unconditional boundary optimality
  $\uptau_{i,j}(P_j) \le \max\{\uptau_{i,j}(P_j^{\min}), \uptau_{i,j}(P_{i,j}^{\max})\}$ for
  every $P_j \in [P_j^{\min}, P_{i,j}^{\max}]$.

## Source correspondence

- `document.tex`, Section III (,
  lines 271–296).

## Formalization Notes

- Section III (`document.tex:275`) claims that $\mathcal{C}(P_j)$ is convex for all network
  parameters. In fact $\mathcal{C}''(P) = \frac{2\alpha_1\alpha_2(\alpha_2 - \alpha_3)}
  {(\alpha_2 P + 1)^3}$, so $\mathcal{C}$ is convex iff $\alpha_3 \le \alpha_2$ and strictly
  concave when $\alpha_1, \alpha_2 > 0$ and $\alpha_3 > \alpha_2$. However, when
  $\alpha_3 \ge \alpha_2$, $\mathcal{C}'(P) = \alpha_3 + \frac{\alpha_1(\alpha_3 - \alpha_2)}
  {(\alpha_2 P + 1)^2} \ge 0$, so $\mathcal{C}$ is monotonically non-decreasing; hence the
  endpoint optimality conclusion Eq. (4) holds unconditionally across both regimes.
-/

public section

namespace Papers.arxiv_2011_12918

/-- Normalized source-to-relay SNR coefficient $\alpha_1 = \frac{P_s}{N_0} |g_i|^2$. -/
noncomputable def alpha1 {n : ℕ} (net : RelayNetwork n) (i : Fin n) : ℝ :=
  net.Ps / net.N0 * Complex.normSq (net.g i)

theorem alpha1_def {n : ℕ} (net : RelayNetwork n) (i : Fin n) :
    alpha1 net i = net.Ps / net.N0 * Complex.normSq (net.g i) := by
  unfold alpha1; rfl

/-- Normalized inter-relay interference coefficient $\alpha_2 = \frac{|e_{ij}|^2}{N_0}$. -/
noncomputable def alpha2 {n : ℕ} (net : RelayNetwork n) (i j : Fin n) : ℝ :=
  Complex.normSq (net.e i j) / net.N0

theorem alpha2_def {n : ℕ} (net : RelayNetwork n) (i j : Fin n) :
    alpha2 net i j = Complex.normSq (net.e i j) / net.N0 := by
  unfold alpha2; rfl

/-- Normalized relay-to-destination SNR coefficient $\alpha_3 = \frac{|h_j|^2}{N_0}$. -/
noncomputable def alpha3 {n : ℕ} (net : RelayNetwork n) (j : Fin n) : ℝ :=
  Complex.normSq (net.h j) / net.N0

theorem alpha3_def {n : ℕ} (net : RelayNetwork n) (j : Fin n) :
    alpha3 net j = Complex.normSq (net.h j) / net.N0 := by
  unfold alpha3; rfl

/-- Rational objective function
$\mathcal{C}(P) = \frac{(1 + \alpha_1) + (\alpha_2 + \alpha_3 + \alpha_1\alpha_3)P
+ \alpha_2\alpha_3 P^2}{P\alpha_2 + 1}$. -/
noncomputable def quadOverLinear (a1 a2 a3 P : ℝ) : ℝ :=
  ((1 + a1) + (a2 + a3 + a1 * a3) * P + a2 * a3 * P ^ 2) / (P * a2 + 1)

theorem quadOverLinear_def (a1 a2 a3 P : ℝ) :
    quadOverLinear a1 a2 a3 P =
      ((1 + a1) + (a2 + a3 + a1 * a3) * P + a2 * a3 * P ^ 2) / (P * a2 + 1) := by
  unfold quadOverLinear; rfl

/-- Algebraic product factorization
$\mathcal{C}(P) = \left(1 + \frac{\alpha_1}{P\alpha_2 + 1}\right)(1 + P\alpha_3)$. -/
theorem quadOverLinear_eq_prod {a1 a2 a3 P : ℝ} (hden : P * a2 + 1 ≠ 0) :
    quadOverLinear a1 a2 a3 P = (1 + a1 / (P * a2 + 1)) * (1 + P * a3) := by
  rw [quadOverLinear_def, div_eq_iff hden]
  have h1 : (1 + a1 / (P * a2 + 1)) * (P * a2 + 1) = P * a2 + 1 + a1 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hden]
  calc
    (1 + a1) + (a2 + a3 + a1 * a3) * P + a2 * a3 * P ^ 2 =
        (P * a2 + 1 + a1) * (1 + P * a3) := by ring
    _ = ((1 + a1 / (P * a2 + 1)) * (P * a2 + 1)) * (1 + P * a3) := by rw [h1]
    _ = (1 + a1 / (P * a2 + 1)) * (1 + P * a3) * (P * a2 + 1) := by ring

theorem quadOverLinear_pos {a1 a2 a3 P : ℝ} (ha1 : 0 ≤ a1) (ha3 : 0 ≤ a3)
    (hP : 0 ≤ P) (hden : 0 < P * a2 + 1) :
    0 < quadOverLinear a1 a2 a3 P := by
  rw [quadOverLinear_eq_prod (ne_of_gt hden)]
  have h1 : 0 < 1 + a1 / (P * a2 + 1) := by
    have : 0 ≤ a1 / (P * a2 + 1) := div_nonneg ha1 (le_of_lt hden)
    linarith
  have h2 : 0 < 1 + P * a3 := by nlinarith
  exact mul_pos h1 h2

/-- Expresses the instantaneous sum-throughput $\uptau_{i,j}(P_j)$ as
$\log_2(\mathcal{C}(P_j))$ (Section III, `document.tex:271-274`). -/
theorem sumThroughput_eq_logb_quadOverLinear {n : ℕ} (net : RelayNetwork n)
    (hPs : 0 ≤ net.Ps) (hN0 : 0 < net.N0) (i j : Fin n) {Pj : ℝ} (hPj : 0 ≤ Pj) :
    sumThroughput net i j Pj =
      Real.logb 2 (quadOverLinear (alpha1 net i) (alpha2 net i j) (alpha3 net j) Pj) := by
  have hN0_ne : net.N0 ≠ 0 := ne_of_gt hN0
  have hden_pos : 0 < net.N0 + Pj * Complex.normSq (net.e i j) := by
    have : 0 ≤ Pj * Complex.normSq (net.e i j) := mul_nonneg hPj (Complex.normSq_nonneg _)
    linarith
  have hden_ne : net.N0 + Pj * Complex.normSq (net.e i j) ≠ 0 := ne_of_gt hden_pos
  have ha2_den_eq : Pj * alpha2 net i j + 1 =
      (net.N0 + Pj * Complex.normSq (net.e i j)) / net.N0 := by
    rw [alpha2_def, mul_div_assoc', div_add_one hN0_ne, add_comm]
  have ha2_den_pos : 0 < Pj * alpha2 net i j + 1 := by
    rw [ha2_den_eq]; exact div_pos hden_pos hN0
  have hsr_pos : 0 < 1 + sinrSR net i j Pj := by
    rw [sinrSR_def]
    have : 0 ≤ net.Ps * Complex.normSq (net.g i) / (net.N0 + Pj * Complex.normSq (net.e i j)) :=
      div_nonneg (mul_nonneg hPs (Complex.normSq_nonneg _)) (le_of_lt hden_pos)
    linarith
  have hrd_pos : 0 < 1 + snrRD net j Pj := by
    rw [snrRD_def]
    have : 0 ≤ Pj * Complex.normSq (net.h j) / net.N0 :=
      div_nonneg (mul_nonneg hPj (Complex.normSq_nonneg _)) (le_of_lt hN0)
    linarith
  have hterm1 : 1 + sinrSR net i j Pj = 1 + alpha1 net i / (Pj * alpha2 net i j + 1) := by
    rw [sinrSR_def, alpha1_def, ha2_den_eq]
    congr 1
    rw [div_eq_div_iff hden_ne (div_ne_zero hden_ne hN0_ne)]
    ring
  have hterm2 : 1 + snrRD net j Pj = 1 + Pj * alpha3 net j := by
    rw [snrRD_def, alpha3_def]
    congr 1; ring
  have hprod : (1 + sinrSR net i j Pj) * (1 + snrRD net j Pj) =
      quadOverLinear (alpha1 net i) (alpha2 net i j) (alpha3 net j) Pj := by
    rw [quadOverLinear_eq_prod (ne_of_gt ha2_den_pos), hterm1, hterm2]
  rw [sumThroughput_def, rateSR_def, rateRD_def,
    ← Real.logb_mul (ne_of_gt hsr_pos) (ne_of_gt hrd_pos), hprod]

/-- Exact finite-difference identity for $\mathcal{C}(Q) - \mathcal{C}(P)$. -/
theorem quadOverLinear_sub {a1 a2 a3 P Q : ℝ}
    (hP : P * a2 + 1 ≠ 0) (hQ : Q * a2 + 1 ≠ 0) :
    quadOverLinear a1 a2 a3 Q - quadOverLinear a1 a2 a3 P =
      (Q - P) * (a3 + a1 * (a3 - a2) / ((P * a2 + 1) * (Q * a2 + 1))) := by
  have hQP : (Q * a2 + 1) * (P * a2 + 1) ≠ 0 := mul_ne_zero hQ hP
  have hPQ : (P * a2 + 1) * (Q * a2 + 1) ≠ 0 := mul_ne_zero hP hQ
  rw [quadOverLinear_eq_prod hQ, quadOverLinear_eq_prod hP]
  have h1 : (1 + a1 / (Q * a2 + 1)) * (1 + Q * a3) - (1 + a1 / (P * a2 + 1)) * (1 + P * a3) =
      (Q - P) * a3 + a1 * ((1 + Q * a3) / (Q * a2 + 1) - (1 + P * a3) / (P * a2 + 1)) := by
    ring
  rw [h1, mul_add]
  congr 1
  rw [div_sub_div _ _ hQ hP, mul_div_assoc', mul_div_assoc', div_eq_div_iff hQP hPQ]
  ring

/-- Exact three-point secant identity for $\mathcal{C}(P)$ across $P_1, P, P_2$. -/
theorem quadOverLinear_secant_identity {a1 a2 a3 P1 P P2 : ℝ}
    (h1 : P1 * a2 + 1 ≠ 0) (h : P * a2 + 1 ≠ 0) (h2 : P2 * a2 + 1 ≠ 0) :
    (P2 - P1) * quadOverLinear a1 a2 a3 P -
      ((P2 - P) * quadOverLinear a1 a2 a3 P1 + (P - P1) * quadOverLinear a1 a2 a3 P2) =
      a1 * a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) /
        ((P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1)) := by
  have h12 : (P1 * a2 + 1) * (P2 * a2 + 1) ≠ 0 := mul_ne_zero h1 h2
  have hdenL : (P * a2 + 1) * ((P1 * a2 + 1) * (P2 * a2 + 1)) ≠ 0 := mul_ne_zero h h12
  have hdenR : (P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h) h2
  rw [quadOverLinear_eq_prod h1, quadOverLinear_eq_prod h, quadOverLinear_eq_prod h2]
  have hlin : (P2 - P1) * ((1 + a1 / (P * a2 + 1)) * (1 + P * a3)) -
      ((P2 - P) * ((1 + a1 / (P1 * a2 + 1)) * (1 + P1 * a3)) +
        (P - P1) * ((1 + a1 / (P2 * a2 + 1)) * (1 + P2 * a3))) =
      a1 * (((P2 - P1) * (1 + P * a3)) / (P * a2 + 1) -
        (((P2 - P) * (1 + P1 * a3)) / (P1 * a2 + 1) +
          ((P - P1) * (1 + P2 * a3)) / (P2 * a2 + 1))) := by
    ring
  have hrhs : a1 * a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) /
      ((P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1)) =
      a1 * (a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) /
        ((P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1))) := by
    ring
  rw [hlin, hrhs]
  congr 1
  rw [div_add_div _ _ h1 h2, div_sub_div _ _ h h12, div_eq_div_iff hdenL hdenR]
  ring

/-- Monotonicity regime ($\alpha_3 \ge \alpha_2 \ge 0$): $\mathcal{C}(P)$ is non-decreasing on
$\{P \mid 0 < P\alpha_2 + 1\}$. -/
theorem quadOverLinear_mono_of_le {a1 a2 a3 P Q : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha23 : a2 ≤ a3) (hPQ : P ≤ Q)
    (hP : 0 < P * a2 + 1) (hQ : 0 < Q * a2 + 1) :
    quadOverLinear a1 a2 a3 P ≤ quadOverLinear a1 a2 a3 Q := by
  rw [← sub_nonneg, quadOverLinear_sub (ne_of_gt hP) (ne_of_gt hQ)]
  have hdiff : 0 ≤ Q - P := sub_nonneg.mpr hPQ
  have h1 : 0 ≤ a1 * (a3 - a2) / ((P * a2 + 1) * (Q * a2 + 1)) :=
    div_nonneg (mul_nonneg ha1 (sub_nonneg.mpr ha23)) (mul_nonneg (le_of_lt hP) (le_of_lt hQ))
  have ha3 : 0 ≤ a3 := le_trans ha2 ha23
  exact mul_nonneg hdiff (by linarith)

private lemma convex_halfspace_linear (a2 : ℝ) :
    Convex ℝ {P : ℝ | 0 < P * a2 + 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
  calc
    0 < a * (x * a2 + 1) + b * (y * a2 + 1) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have : 0 ≤ b * (y * a2 + 1) := mul_nonneg hb (le_of_lt hy)
        nlinarith
    _ = (a * x + b * y) * a2 + (a + b) := by ring
    _ = (a * x + b * y) * a2 + 1 := by rw [hab]

private lemma quadOverLinear_convex_comb_of_lt {a1 a2 a3 P1 P2 a b : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha32 : a3 ≤ a2)
    (h1 : 0 < P1 * a2 + 1) (h2 : 0 < P2 * a2 + 1) (hlt : P1 < P2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    quadOverLinear a1 a2 a3 (a * P1 + b * P2) ≤
      a * quadOverLinear a1 a2 a3 P1 + b * quadOverLinear a1 a2 a3 P2 := by
  set P := a * P1 + b * P2
  have hP : 0 < P * a2 + 1 := by
    have hmem := convex_halfspace_linear a2 h1 h2 ha hb hab
    simpa [P, smul_eq_mul] using hmem
  have hP21 : 0 < P2 - P1 := sub_pos.mpr hlt
  have hP2P_eq : P2 - P = a * (P2 - P1) := by
    simp only [P]; linear_combination -hab * P2
  have hPP1_eq : P - P1 = b * (P2 - P1) := by
    simp only [P]; linear_combination hab * P1
  have hPP1 : 0 ≤ P - P1 := by rw [hPP1_eq]; exact mul_nonneg hb (le_of_lt hP21)
  have hP2P : 0 ≤ P2 - P := by rw [hP2P_eq]; exact mul_nonneg ha (le_of_lt hP21)
  have hsec := quadOverLinear_secant_identity (a1 := a1) (a3 := a3)
    (ne_of_gt h1) (ne_of_gt hP) (ne_of_gt h2)
  have hrhs : a1 * a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) /
      ((P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1)) ≤ 0 := by
    have h123 : a1 * a2 * (a3 - a2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha1 ha2) (sub_nonpos.mpr ha32)
    have hnum : a1 * a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg h123 (le_of_lt hP21)) hPP1) hP2P
    have hden : 0 < (P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1) :=
      mul_pos (mul_pos h1 hP) h2
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
  have hbound : (P2 - P1) * quadOverLinear a1 a2 a3 P ≤
      (P2 - P) * quadOverLinear a1 a2 a3 P1 + (P - P1) * quadOverLinear a1 a2 a3 P2 := by
    linarith
  rw [hP2P_eq, hPP1_eq] at hbound
  have hfactor : (P2 - P1) * quadOverLinear a1 a2 a3 P ≤
      (P2 - P1) * (a * quadOverLinear a1 a2 a3 P1 + b * quadOverLinear a1 a2 a3 P2) := by
    linarith
  exact le_of_mul_le_mul_left hfactor hP21

/-- Convexity regime ($\alpha_3 \le \alpha_2$): $\mathcal{C}(P)$ is convex on
$\{P \mid 0 < P\alpha_2 + 1\}$. -/
theorem quadOverLinear_convexOn_of_le {a1 a2 a3 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha32 : a3 ≤ a2) :
    ConvexOn ℝ {P : ℝ | 0 < P * a2 + 1} (quadOverLinear a1 a2 a3) := by
  refine ⟨convex_halfspace_linear a2, ?_⟩
  intro P1 h1 P2 h2 a b ha hb hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at h1 h2 ⊢
  rcases lt_trichotomy P1 P2 with hlt | rfl | hgt
  · exact quadOverLinear_convex_comb_of_lt ha1 ha2 ha32 h1 h2 hlt ha hb hab
  · have hP_eq : a * P1 + b * P1 = P1 := by linear_combination hab * P1
    rw [hP_eq]
    have hcomb : a * quadOverLinear a1 a2 a3 P1 + b * quadOverLinear a1 a2 a3 P1 =
        quadOverLinear a1 a2 a3 P1 := by
      linear_combination hab * quadOverLinear a1 a2 a3 P1
    linarith
  · have hab' : b + a = 1 := by linarith
    have hP' : a * P1 + b * P2 = b * P2 + a * P1 := by ring
    rw [hP', add_comm (a * quadOverLinear a1 a2 a3 P1)]
    exact quadOverLinear_convex_comb_of_lt ha1 ha2 ha32 h2 h1 hgt hb ha hab'

private lemma quadOverLinear_strictConcave_comb_of_lt {a1 a2 a3 P1 P2 a b : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha23 : a2 < a3)
    (h1 : 0 < P1 * a2 + 1) (h2 : 0 < P2 * a2 + 1) (hlt : P1 < P2)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * quadOverLinear a1 a2 a3 P1 + b * quadOverLinear a1 a2 a3 P2 <
      quadOverLinear a1 a2 a3 (a * P1 + b * P2) := by
  set P := a * P1 + b * P2
  have hP : 0 < P * a2 + 1 := by
    have hmem := convex_halfspace_linear a2 h1 h2 (le_of_lt ha) (le_of_lt hb) hab
    simpa [P, smul_eq_mul] using hmem
  have hP21 : 0 < P2 - P1 := sub_pos.mpr hlt
  have hP2P_eq : P2 - P = a * (P2 - P1) := by
    simp only [P]; linear_combination -hab * P2
  have hPP1_eq : P - P1 = b * (P2 - P1) := by
    simp only [P]; linear_combination hab * P1
  have hPP1 : 0 < P - P1 := by rw [hPP1_eq]; exact mul_pos hb hP21
  have hP2P : 0 < P2 - P := by rw [hP2P_eq]; exact mul_pos ha hP21
  have hsec := quadOverLinear_secant_identity (a1 := a1) (a3 := a3)
    (ne_of_gt h1) (ne_of_gt hP) (ne_of_gt h2)
  have hrhs : 0 < a1 * a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) /
      ((P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1)) := by
    have hnum : 0 < a1 * a2 * (a3 - a2) * (P2 - P1) * (P - P1) * (P2 - P) :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ha1 ha2) (sub_pos.mpr ha23)) hP21) hPP1) hP2P
    have hden : 0 < (P1 * a2 + 1) * (P * a2 + 1) * (P2 * a2 + 1) :=
      mul_pos (mul_pos h1 hP) h2
    exact div_pos hnum hden
  have hbound : (P2 - P) * quadOverLinear a1 a2 a3 P1 +
      (P - P1) * quadOverLinear a1 a2 a3 P2 < (P2 - P1) * quadOverLinear a1 a2 a3 P := by
    linarith
  rw [hP2P_eq, hPP1_eq] at hbound
  have hfactor : (P2 - P1) * (a * quadOverLinear a1 a2 a3 P1 +
      b * quadOverLinear a1 a2 a3 P2) < (P2 - P1) * quadOverLinear a1 a2 a3 P := by
    linarith
  exact lt_of_mul_lt_mul_left hfactor (le_of_lt hP21)

/-- Strict concavity regime ($\alpha_1, \alpha_2 > 0$ and $\alpha_3 > \alpha_2$): $\mathcal{C}(P)$
is strictly concave on $\{P \mid 0 < P\alpha_2 + 1\}$, refuting the global convexity claim in
Section III (`document.tex:275`). -/
theorem quadOverLinear_strictConcaveOn_of_gt {a1 a2 a3 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha23 : a2 < a3) :
    StrictConcaveOn ℝ {P : ℝ | 0 < P * a2 + 1} (quadOverLinear a1 a2 a3) := by
  refine ⟨convex_halfspace_linear a2, ?_⟩
  intro P1 h1 P2 h2 hne a b ha hb hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at h1 h2 ⊢
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact quadOverLinear_strictConcave_comb_of_lt ha1 ha2 ha23 h1 h2 hlt ha hb hab
  · have hab' : b + a = 1 := by linarith
    have hP' : a * P1 + b * P2 = b * P2 + a * P1 := by ring
    rw [hP', add_comm (a * quadOverLinear a1 a2 a3 P1)]
    exact quadOverLinear_strictConcave_comb_of_lt ha1 ha2 ha23 h2 h1 hgt hb ha hab'

/-- Explicit numerical counterexample to convexity of $\mathcal{C}(P)$ (`document.tex:275`):
for $\alpha_1 = 1, \alpha_2 = 1, \alpha_3 = 2$, $\mathcal{C}(1) = 9/2 > 13/3 =
\frac{1}{2}\mathcal{C}(0) + \frac{1}{2}\mathcal{C}(2)$. -/
theorem not_convexOn_quadOverLinear_example :
    ¬ ConvexOn ℝ {P : ℝ | 0 < P * 1 + 1} (quadOverLinear 1 1 2) := by
  intro hconv
  have h0 : (0 : ℝ) ∈ {P : ℝ | 0 < P * 1 + 1} := by simp
  have h2 : (2 : ℝ) ∈ {P : ℝ | 0 < P * 1 + 1} := by simp; norm_num
  have hineq := hconv.2 h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq
  have hmid : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hmid, quadOverLinear_def, quadOverLinear_def, quadOverLinear_def] at hineq
  norm_num at hineq

/-- Unconditional boundary maximum inequality for $\mathcal{C}(P)$ across both regimes
($\alpha_3 \ge \alpha_2$ monotone and $\alpha_3 \le \alpha_2$ convex): for all
$\alpha_1, \alpha_2 \ge 0$ and every $P \in [P_1, P_2]$ with $0 < P_1 \alpha_2 + 1$,
$\mathcal{C}(P) \le \max\{\mathcal{C}(P_1), \mathcal{C}(P_2)\}$. -/
theorem quadOverLinear_le_max_endpoints {a1 a2 a3 P1 P2 P : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (h1 : 0 < P1 * a2 + 1) (hP1 : P1 ≤ P) (hP2 : P ≤ P2) :
    quadOverLinear a1 a2 a3 P ≤
      max (quadOverLinear a1 a2 a3 P1) (quadOverLinear a1 a2 a3 P2) := by
  have hP : 0 < P * a2 + 1 := by nlinarith
  have h2 : 0 < P2 * a2 + 1 := by nlinarith
  rcases le_total a2 a3 with ha23 | ha32
  · exact le_trans (quadOverLinear_mono_of_le ha1 ha2 ha23 hP2 hP h2) (le_max_right _ _)
  · by_cases h12 : P1 = P2
    · have hPP1 : P = P1 := le_antisymm (h12 ▸ hP2) hP1
      rw [hPP1]
      exact le_max_left _ _
    · have hlt : P1 < P2 := lt_of_le_of_ne (le_trans hP1 hP2) h12
      have hP21 : 0 < P2 - P1 := sub_pos.mpr hlt
      set a := (P2 - P) / (P2 - P1)
      set b := (P - P1) / (P2 - P1)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hP2) (le_of_lt hP21)
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hP1) (le_of_lt hP21)
      have hab : a + b = 1 := by
        simp only [a, b]
        field_simp [ne_of_gt hP21]
        ring
      have hcomb : a * P1 + b * P2 = P := by
        simp only [a, b]
        field_simp [ne_of_gt hP21]
        ring
      have hconv := (quadOverLinear_convexOn_of_le ha1 ha2 ha32).2
        (show P1 ∈ {x | 0 < x * a2 + 1} from h1)
        (show P2 ∈ {x | 0 < x * a2 + 1} from h2) ha hb hab
      simp only [smul_eq_mul] at hconv
      rw [hcomb] at hconv
      have hmax : a * quadOverLinear a1 a2 a3 P1 + b * quadOverLinear a1 a2 a3 P2 ≤
          max (quadOverLinear a1 a2 a3 P1) (quadOverLinear a1 a2 a3 P2) := by
        calc
          a * quadOverLinear a1 a2 a3 P1 + b * quadOverLinear a1 a2 a3 P2 ≤
              a * max (quadOverLinear a1 a2 a3 P1) (quadOverLinear a1 a2 a3 P2) +
                b * max (quadOverLinear a1 a2 a3 P1) (quadOverLinear a1 a2 a3 P2) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = (a + b) * max (quadOverLinear a1 a2 a3 P1) (quadOverLinear a1 a2 a3 P2) := by ring
          _ = max (quadOverLinear a1 a2 a3 P1) (quadOverLinear a1 a2 a3 P2) := by rw [hab, one_mul]
      exact le_trans hconv hmax

/-- Endpoint optimality theorem (Eq. (4), `document.tex:276-296`): for every relay pair `(i, j)`
with $0 \le P_j^{\min}$ and every $P_j \in [P_j^{\min}, P_{i,j}^{\max}]$, the instantaneous
sum-throughput satisfies
$\uptau_{i,j}(P_j) \le \max\{\uptau_{i,j}(P_j^{\min}), \uptau_{i,j}(P_{i,j}^{\max})\}$. -/
theorem sumThroughput_le_max_endpoints {n : ℕ} (net : RelayNetwork n)
    (hPs : 0 ≤ net.Ps) (hN0 : 0 < net.N0) (i j : Fin n)
    (hPmin_nn : 0 ≤ powerMin net i j) {Pj : ℝ} (hPj : Pj ∈ feasibleRange net i j) :
    sumThroughput net i j Pj ≤
      max (sumThroughput net i j (powerMin net i j))
        (sumThroughput net i j (powerMax net i j)) := by
  rw [mem_feasibleRange_iff] at hPj
  rcases hPj with ⟨_, _, hPj_min, hPj_max⟩
  have hP_nn : 0 ≤ Pj := le_trans hPmin_nn hPj_min
  have hPmax_nn : 0 ≤ powerMax net i j := le_trans hP_nn hPj_max
  have ha1 : 0 ≤ alpha1 net i := by
    rw [alpha1_def]; exact mul_nonneg (div_nonneg hPs (le_of_lt hN0)) (Complex.normSq_nonneg _)
  have ha2 : 0 ≤ alpha2 net i j := by
    rw [alpha2_def]; exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt hN0)
  have ha3 : 0 ≤ alpha3 net j := by
    rw [alpha3_def]; exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt hN0)
  have hden1 : 0 < powerMin net i j * alpha2 net i j + 1 := by nlinarith
  have hdenP : 0 < Pj * alpha2 net i j + 1 := by nlinarith
  have hC_pos : 0 < quadOverLinear (alpha1 net i) (alpha2 net i j) (alpha3 net j) Pj :=
    quadOverLinear_pos ha1 ha3 hP_nn hdenP
  have hC_le : quadOverLinear (alpha1 net i) (alpha2 net i j) (alpha3 net j) Pj ≤
      max (quadOverLinear (alpha1 net i) (alpha2 net i j) (alpha3 net j) (powerMin net i j))
        (quadOverLinear (alpha1 net i) (alpha2 net i j) (alpha3 net j) (powerMax net i j)) :=
    quadOverLinear_le_max_endpoints ha1 ha2 hden1 hPj_min hPj_max
  rw [sumThroughput_eq_logb_quadOverLinear net hPs hN0 i j hP_nn,
    sumThroughput_eq_logb_quadOverLinear net hPs hN0 i j hPmin_nn,
    sumThroughput_eq_logb_quadOverLinear net hPs hN0 i j hPmax_nn]
  rcases le_max_iff.mp hC_le with hleft | hright
  · exact le_max_of_le_left (Real.logb_le_logb_of_le (by norm_num) hC_pos hleft)
  · exact le_max_of_le_right (Real.logb_le_logb_of_le (by norm_num) hC_pos hright)

/-- Every feasible triple `(i, j, Pj)` for Eq. (1) has `(i, j) ∈ feasiblePairs net` and
sum-throughput bounded above by the maximum over the two endpoints
$\{P_j^{\min}, P_{i,j}^{\max}\}$. -/
theorem isFeasiblePower_sumThroughput_le_endpoint_max {n : ℕ} {net : RelayNetwork n}
    (hnd : IsNonDegenerate net) {i j : Fin n} {Pj : ℝ} (hfeas : IsFeasiblePower net i j Pj) :
    (i, j) ∈ feasiblePairs net ∧
      sumThroughput net i j Pj ≤
        max (sumThroughput net i j (powerMin net i j))
          (sumThroughput net i j (powerMax net i j)) := by
  have hrange : Pj ∈ feasibleRange net i j :=
    (isFeasiblePower_iff_mem_feasibleRange hnd i j Pj).mp hfeas
  have hbounds := (mem_feasibleRange_iff net i j Pj).mp hrange
  rcases (isNonDegenerate_iff net).mp hnd with ⟨hPs, _, hN0, _, _, _, hR2, _, _, _, _⟩
  refine ⟨?_, sumThroughput_le_max_endpoints net (le_of_lt hPs) hN0 i j
    (powerMin_nonneg hN0 hR2) hrange⟩
  rw [mem_feasiblePairs_iff]
  exact ⟨hbounds.1, hbounds.2.1, le_trans hbounds.2.2.1 hbounds.2.2.2⟩

end Papers.arxiv_2011_12918
