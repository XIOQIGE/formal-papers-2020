module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Quadrature
public import Papers.arxiv_2012_11493.SphericalCapOP

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Quadrature Rule and Exact Spectral Projection Recovery on Spherical Caps

Formalizes Section 4.2 (`\label{Theorem:quadrule}`) and Section 4.3 of Snowball & Olver
(`arXiv:2012.11493`): the tensor-product Gaussian / Gauss--Chebyshev quadrature rule on
$\Omega = \{(x, y, z) \in \mathbb{S}^2 \mid \alpha < z < 1\}$ for $w_R^{(a, 0)}(z)\,\mathrm{d}A$,
exactness on polynomials of degree $\le N$, exact recovery of orthogonal expansion coefficients in
$\{Q_{n, k, i}^{(a)}\}$, and intended-domain witnesses on $\alpha = 0$ and $\alpha = 1 / 2$.

## Main declarations

* `quadNodeT`, `quadWeightT`, `quadNodeS`, `quadWeightS`: 1D Gaussian nodes/weights on $[\alpha, 1]$
  (`Polynomial.gaussNode`/`gaussWeight`) and Gauss--Chebyshev nodes/weights on $[-1, 1]$
  (`Polynomial.Chebyshev.chebyshevZeroNode`).
* `quadPoint`, `quadPointNeg`, `quadFlatEquiv`, `capQuadSum`: spherical-cap quadrature nodes, flat
  indexing equivalence $l + (j - 1) M_2$, and quadrature functional.
* `theorem_quadrule`, `theorem_quadrule_paper_bounds`: Theorem 2 (`\label{Theorem:quadrule}`).
* `capQuadCoeff`, `capQuadCoeff_eq_exact`, `capQuadCoeff_capFunQ`, `capPolyQ_quad_expansion`:
  exact projection recovery (Section 4.3).
* Concrete non-vacuity and exactness witnesses on $\alpha = 0$ and $\alpha = 1 / 2$ for
  $a \in \{0, 1, 2\}$.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 4.2, Theorem `\label{Theorem:quadrule}` (lines 867–924): `quadNodeT`–`theorem_quadrule`.
* Section 4.3 (lines 985–1022): `capQuadCoeff`–`capPolyQ_quad_expansion`.

## Formalization notes

In Section 4.3 (`spherical-caps.tex:1018-1021`):
* Line 1018 inserts an extraneous factor of $1 / 2$ in front of $(\pi \omega_R^{(a, 2k)})^{-1}$
  when substituting the quadrature sum `capQuadSum` of Theorem 2 (`\label{Theorem:quadrule}`) into
  $\langle f, Q_{n, k, i}^{(a)} \rangle_{Q^{(a)}} \|Q_{n, k, i}^{(a)}\|_{Q^{(a)}}^{-2}$.
* Line 1019 omits the radial Gaussian weight $w_j^{(t)}$ (and carries over the factor-of-$2$
  discrepancy from line 1018) when substituting $w_{\ell + (j - 1) M_2} = w_j^{(t)} \pi / M_2$.
* Line 1021 states the quadrature node counts $2 M_1 - 1 \ge N$ and $M_2 - 1 \ge N$ (choosing
  $M_1 = \lceil (N + 1) / 2 \rceil$ and $M_2 = N + 1$) for degree-$N$ expansion recovery; since
  the inner-product integrand $f \cdot Q_{n, k, i}^{(a)}$ has total degree up to $2 N$ when
  $\deg f \le N$ and $n \le N$, exact recovery requires $2 M_1 - 1 \ge 2 N$ and
  $2 M_2 - 1 \ge 2 N$, as formalized in `capQuadCoeff_eq_exact`, `capQuadCoeff_capFunQ`, and
  `capPolyQ_quad_expansion` (with compiling counterexamples in `Errata.lean`).
-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped Polynomial Real

namespace Papers.arxiv_2012_11493

/-! ### 1D Gaussian nodes and weights on $[\alpha, 1]$ for `measureR α a 0` -/

/-- The `j`-th $M_1$-point Gaussian quadrature node $t_j \in (\alpha, 1)$ for
$w_R^{(a, 0)}(t) = (t - \alpha)^a$ on $[\alpha, 1]$. -/
noncomputable def quadNodeT (α a : ℝ) (M₁ : ℕ) (j : Fin M₁) : ℝ :=
  if h : -1 ≤ α ∧ α < 1 ∧ 0 ≤ a then
    @Polynomial.gaussNode _ _ _ (isFiniteMeasure_measureR h.2.2 le_rfl) _ _ _
      (isThreeTermOrthonormalSystem_measureR h.1 h.2.1 h.2.2 le_rfl)
      _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2) j
  else 0

/-- The `j`-th $M_1$-point Gaussian quadrature weight $w_j^{(t)} > 0$ for
$w_R^{(a, 0)}(t) = (t - \alpha)^a$ on $[\alpha, 1]$. -/
noncomputable def quadWeightT (α a : ℝ) (M₁ : ℕ) (j : Fin M₁) : ℝ :=
  if h : -1 ≤ α ∧ α < 1 ∧ 0 ≤ a then
    @Polynomial.gaussWeight _ _ _ (isFiniteMeasure_measureR h.2.2 le_rfl) _ _ _
      (isThreeTermOrthonormalSystem_measureR h.1 h.2.1 h.2.2 le_rfl)
      _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2) j
  else 0

theorem quadNodeT_mem_Ioo {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ : ℕ} (j : Fin M₁) : quadNodeT α a M₁ j ∈ Set.Ioo α 1 := by
  simp only [quadNodeT, hα0, hα1, ha, and_self, ↓reduceDIte]
  exact @Polynomial.gaussNode_mem_Ioo _ _ _ (isFiniteMeasure_measureR ha le_rfl) _ _ _
    (isThreeTermOrthonormalSystem_measureR hα0 hα1 ha le_rfl)
    _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2) j

theorem quadWeightT_pos {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ : ℕ} (j : Fin M₁) : 0 < quadWeightT α a M₁ j := by
  simp only [quadWeightT, hα0, hα1, ha, and_self, ↓reduceDIte]
  exact @Polynomial.gaussWeight_pos _ _ _ (isFiniteMeasure_measureR ha le_rfl) _ _ _
    (isThreeTermOrthonormalSystem_measureR hα0 hα1 ha le_rfl)
    _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2) j

theorem sum_quadWeightT {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ : ℕ} (hM₁ : 1 ≤ M₁) : ∑ j : Fin M₁, quadWeightT α a M₁ j = omegaR α a 0 := by
  simp only [quadWeightT, hα0, hα1, ha, and_self, ↓reduceDIte]
  rw [@Polynomial.sum_gaussWeight _ _ _ (isFiniteMeasure_measureR ha le_rfl) _ _ _
    (isThreeTermOrthonormalSystem_measureR hα0 hα1 ha le_rfl) _ hM₁,
    measureR_real_Icc hα1.le ha le_rfl]

/-- Exactness of $M_1$-point Gaussian quadrature on $[\alpha, 1]$ with weight $w_R^{(a, 0)}$ for
all univariate polynomials of degree at most $2 M_1 - 1$. -/
theorem integral_eval_mul_weightR_eq_sum_quadWeightT {α a : ℝ}
    (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) {M₁ : ℕ} (hM₁ : 1 ≤ M₁)
    {q : ℝ[X]} (hq : q.natDegree ≤ 2 * M₁ - 1) :
    ∫ z in α..1, q.eval z * weightR α a 0 z =
      ∑ j : Fin M₁, quadWeightT α a M₁ j * q.eval (quadNodeT α a M₁ j) := by
  have hmem : q ∈ Polynomial.degreeLE ℝ (2 * M₁ - 1 : ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq))
  rw [← integral_measureR_eq_intervalIntegral hα1.le ha le_rfl (fun z ↦ q.eval z),
    @Polynomial.integral_eval_eq_sum_gaussWeight_mul _ _ _
      (isFiniteMeasure_measureR ha le_rfl) _ _ _
      (isThreeTermOrthonormalSystem_measureR hα0 hα1 ha le_rfl) _ hM₁ q hmem]
  simp only [quadWeightT, quadNodeT, hα0, hα1, ha, and_self, ↓reduceDIte]

/-! ### 1D Gauss--Chebyshev nodes and weights on $[-1, 1]$ -/

/-- The `l`-th $M_2$-point Gauss--Chebyshev quadrature node
$s_l = \cos\bigl(\frac{(2l + 1)\pi}{2 M_2}\bigr) \in (-1, 1)$. -/
noncomputable def quadNodeS (M₂ : ℕ) (l : Fin M₂) : ℝ :=
  Polynomial.Chebyshev.chebyshevZeroNode (M₂ - 1)
    (l.cast (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) l.2)).symm)

/-- The `l`-th $M_2$-point Gauss--Chebyshev weight $w_l^{(s)} = \pi / M_2$. -/
noncomputable def quadWeightS (M₂ : ℕ) (_l : Fin M₂) : ℝ := π / (M₂ : ℝ)

theorem quadWeightS_def (M₂ : ℕ) (l : Fin M₂) : quadWeightS M₂ l = π / (M₂ : ℝ) := rfl

theorem quadNodeS_eq_cos (M₂ : ℕ) (l : Fin M₂) :
    quadNodeS M₂ l = Real.cos (((2 * (l : ℕ) + 1 : ℝ) * π) / (2 * (M₂ : ℝ))) := by
  have hM₂ : 1 ≤ M₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) l.2
  rw [quadNodeS, Polynomial.Chebyshev.chebyshevZeroNode_def]
  have hcast : ((M₂ - 1 : ℕ) : ℝ) + 1 = (M₂ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM₂
  simp only [Fin.val_cast, hcast]

theorem quadNodeS_mem_Ioo (M₂ : ℕ) (l : Fin M₂) : quadNodeS M₂ l ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [quadNodeS_eq_cos]
  have hM₂ : 0 < (M₂ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) l.2)
  have hden : 0 < 2 * (M₂ : ℝ) := by positivity
  have hθ0 : 0 < ((2 * (l : ℕ) + 1 : ℝ) * π) / (2 * (M₂ : ℝ)) := by positivity
  have hθπ : ((2 * (l : ℕ) + 1 : ℝ) * π) / (2 * (M₂ : ℝ)) < π := by
    rw [div_lt_iff₀ hden]
    have hlt : (2 * (l : ℕ) + 1 : ℝ) < 2 * (M₂ : ℝ) := by
      exact_mod_cast (by omega : 2 * l.1 + 1 < 2 * M₂)
    nlinarith [Real.pi_pos]
  exact ⟨by simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ0.le, hθπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθπ,
    by simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθπ.le⟩ hθ0⟩

theorem quadNodeS_rev (M₂ : ℕ) (l : Fin M₂) : quadNodeS M₂ l.rev = -quadNodeS M₂ l := by
  rw [quadNodeS_eq_cos, quadNodeS_eq_cos]
  have hM₂ : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) l.2).ne'
  have hrev : ((l.rev : ℕ) : ℝ) = (M₂ : ℝ) - ((l : ℕ) : ℝ) - 1 := by
    have hnat : l.rev.1 + (l.1 + 1) = M₂ := by rw [Fin.val_rev]; omega
    have hreal : ((l.rev : ℕ) : ℝ) + ((l : ℕ) : ℝ) + 1 = (M₂ : ℝ) := by exact_mod_cast hnat
    linarith
  rw [show ((2 * (l.rev : ℕ) + 1 : ℝ) * π) / (2 * (M₂ : ℝ)) =
      π - ((2 * (l : ℕ) + 1 : ℝ) * π) / (2 * (M₂ : ℝ)) by rw [hrev]; field_simp [hM₂]; ring,
    Real.cos_pi_sub]

theorem quadWeightS_pos (M₂ : ℕ) (l : Fin M₂) : 0 < quadWeightS M₂ l :=
  div_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) l.2))

theorem sum_quadWeightS_eq_measureT_real {M₂ : ℕ} (hM₂ : 1 ≤ M₂) :
    ∑ l : Fin M₂, quadWeightS M₂ l = Polynomial.Chebyshev.measureT.real Set.univ := by
  have hne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Measure.real, TauCeti.chebyshevMeasureT_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
  simp only [quadWeightS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ π hne

/-- Exactness of $M_2$-point Gauss--Chebyshev quadrature for `Polynomial.Chebyshev.measureT` on
all univariate polynomials of degree at most $2 M_2 - 1$. -/
theorem integral_measureT_eq_sum_quadWeightS {M₂ : ℕ} (hM₂ : 1 ≤ M₂)
    {q : ℝ[X]} (hq : q.natDegree ≤ 2 * M₂ - 1) :
    ∫ s, q.eval s ∂Polynomial.Chebyshev.measureT =
      ∑ l : Fin M₂, quadWeightS M₂ l * q.eval (quadNodeS M₂ l) := by
  rw [Polynomial.Chebyshev.integral_eval_eq_sum_chebyshevZeroNode (M₂ - 1) (by omega)]
  have hcast : ((M₂ - 1 : ℕ) : ℝ) + 1 = (M₂ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM₂
  rw [hcast, Finset.mul_sum, ← (finCongr (Nat.sub_add_cancel hM₂).symm).sum_comp]; rfl

/-! ### Spherical-cap quadrature nodes, flat indexing, and quadrature sum -/

/-- Upper-semicircle spherical-cap quadrature point
$(\rho(t_j) s_l, \rho(t_j)\sqrt{1 - s_l^2}, t_j) \in \mathbb{R}^3$. -/
noncomputable def quadPoint (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![rho (quadNodeT α a M₁ j) * quadNodeS M₂ l,
    rho (quadNodeT α a M₁ j) * rho (quadNodeS M₂ l), quadNodeT α a M₁ j]

/-- Negated-$xy$ partner quadrature point
$(-\rho(t_j) s_l, -\rho(t_j)\sqrt{1 - s_l^2}, t_j) \in \mathbb{R}^3$. -/
noncomputable def quadPointNeg (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(rho (quadNodeT α a M₁ j) * quadNodeS M₂ l),
    -(rho (quadNodeT α a M₁ j) * rho (quadNodeS M₂ l)), quadNodeT α a M₁ j]

@[simp] theorem quadPoint_zero (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    quadPoint α a M₁ M₂ j l 0 = rho (quadNodeT α a M₁ j) * quadNodeS M₂ l := rfl
@[simp] theorem quadPoint_one (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    quadPoint α a M₁ M₂ j l 1 = rho (quadNodeT α a M₁ j) * rho (quadNodeS M₂ l) := rfl
@[simp] theorem quadPoint_two (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    quadPoint α a M₁ M₂ j l 2 = quadNodeT α a M₁ j := rfl
@[simp] theorem quadPointNeg_zero (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    quadPointNeg α a M₁ M₂ j l 0 = -(rho (quadNodeT α a M₁ j) * quadNodeS M₂ l) := rfl
@[simp] theorem quadPointNeg_one (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    quadPointNeg α a M₁ M₂ j l 1 = -(rho (quadNodeT α a M₁ j) * rho (quadNodeS M₂ l)) := rfl
@[simp] theorem quadPointNeg_two (α a : ℝ) (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    quadPointNeg α a M₁ M₂ j l 2 = quadNodeT α a M₁ j := rfl

theorem norm_quadPoint {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ : ℕ} (j : Fin M₁) (l : Fin M₂) : ‖quadPoint α a M₁ M₂ j l‖ = 1 := by
  have ht := quadNodeT_mem_Ioo hα0 hα1 ha j; have hs := quadNodeS_mem_Ioo M₂ l
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖quadPoint α a M₁ M₂ j l i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, quadPoint_zero, quadPoint_one, quadPoint_two,
      Real.norm_eq_abs, sq_abs]
    nlinarith [rho_sq (by linarith [ht.1]) ht.2.le, rho_sq hs.1.le hs.2.le]
  rw [hsum, Real.sqrt_one]

theorem norm_quadPointNeg {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ : ℕ} (j : Fin M₁) (l : Fin M₂) : ‖quadPointNeg α a M₁ M₂ j l‖ = 1 := by
  have ht := quadNodeT_mem_Ioo hα0 hα1 ha j; have hs := quadNodeS_mem_Ioo M₂ l
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖quadPointNeg α a M₁ M₂ j l i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, quadPointNeg_zero, quadPointNeg_one, quadPointNeg_two,
      Real.norm_eq_abs, sq_abs]
    nlinarith [rho_sq (by linarith [ht.1]) ht.2.le, rho_sq hs.1.le hs.2.le]
  rw [hsum, Real.sqrt_one]

theorem quadPoint_mem_sphericalCap {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ : ℕ} (j : Fin M₁) (l : Fin M₂) :
    (⟨quadPoint α a M₁ M₂ j l, by simp [norm_quadPoint hα0 hα1 ha j l]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ sphericalCap α :=
  quadNodeT_mem_Ioo hα0 hα1 ha j

theorem quadPointNeg_mem_sphericalCap {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ : ℕ} (j : Fin M₁) (l : Fin M₂) :
    (⟨quadPointNeg α a M₁ M₂ j l, by simp [norm_quadPointNeg hα0 hα1 ha j l]⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ sphericalCap α :=
  quadNodeT_mem_Ioo hα0 hα1 ha j

/-- Flat indexing equivalence `(j, l) ↦ l + j * M₂` on `Fin (M₁ * M₂)` corresponding to 1-based
index $l + (j - 1) M_2$. -/
def quadFlatEquiv (M₁ M₂ : ℕ) : Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂) where
  toFun p := ⟨p.2.1 + p.1.1 * M₂, by
    calc p.2.1 + p.1.1 * M₂ < M₂ + p.1.1 * M₂ := Nat.add_lt_add_right p.2.2 _
      _ = (p.1.1 + 1) * M₂ := by ring
      _ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ p.1.2⟩
  invFun m :=
    let k : ℕ := m.1
    have hk : k < M₁ * M₂ := m.2
    have hM₂ : 0 < M₂ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hk; exact Nat.not_lt_zero _ hk
    (⟨k / M₂, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)⟩, ⟨k % M₂, Nat.mod_lt _ hM₂⟩)
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨l, hl⟩⟩
    have hM₂ : 0 < M₂ := Nat.lt_of_le_of_lt (Nat.zero_le l) hl
    ext
    · change (l + j * M₂) / M₂ = j
      rw [Nat.add_mul_div_right _ _ hM₂, Nat.div_eq_of_lt hl, zero_add]
    · change (l + j * M₂) % M₂ = l
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  right_inv m := by
    ext; change m.1 % M₂ + m.1 / M₂ * M₂ = m.1; rw [add_comm, mul_comm, Nat.div_add_mod]

theorem quadFlatEquiv_apply_val (M₁ M₂ : ℕ) (j : Fin M₁) (l : Fin M₂) :
    (quadFlatEquiv M₁ M₂ (j, l)).1 = l.1 + j.1 * M₂ := rfl

/-- Flat-indexed quadrature point `(x_m, y_m, z_m)` for `m : Fin (M₁ * M₂)`. -/
noncomputable def quadPointFlat (α a : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    EuclideanSpace ℝ (Fin 3) :=
  let p := (quadFlatEquiv M₁ M₂).symm m; quadPoint α a M₁ M₂ p.1 p.2

/-- Flat-indexed partner quadrature point `(-x_m, -y_m, z_m)` for `m : Fin (M₁ * M₂)`. -/
noncomputable def quadPointNegFlat (α a : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    EuclideanSpace ℝ (Fin 3) :=
  let p := (quadFlatEquiv M₁ M₂).symm m; quadPointNeg α a M₁ M₂ p.1 p.2

/-- Flat-indexed quadrature weight $w_m = w_j^{(t)} w_l^{(s)}$ for `m : Fin (M₁ * M₂)`. -/
noncomputable def quadWeightFlat (α a : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) : ℝ :=
  let p := (quadFlatEquiv M₁ M₂).symm m; quadWeightT α a M₁ p.1 * quadWeightS M₂ p.2

/-- Spherical-cap quadrature functional
$\sum_{j, l} w_j^{(t)} w_l^{(s)} [f(x_{j,l}, y_{j,l}, z_{j,l}) + f(-x_{j,l}, -y_{j,l}, z_{j,l})]$.
-/
noncomputable def capQuadSum (α a : ℝ) (M₁ M₂ : ℕ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ j : Fin M₁, ∑ l : Fin M₂,
    (quadWeightT α a M₁ j * quadWeightS M₂ l) *
      (f (quadPoint α a M₁ M₂ j l) + f (quadPointNeg α a M₁ M₂ j l))

theorem capQuadSum_def (α a : ℝ) (M₁ M₂ : ℕ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capQuadSum α a M₁ M₂ f =
      ∑ j : Fin M₁, ∑ l : Fin M₂,
        (quadWeightT α a M₁ j * quadWeightS M₂ l) *
          (f (quadPoint α a M₁ M₂ j l) + f (quadPointNeg α a M₁ M₂ j l)) := rfl

/-- Equivalence between the double-sum form and the flat `Fin (M₁ * M₂)` form of `capQuadSum`. -/
theorem capQuadSum_eq_flatSum (α a : ℝ) (M₁ M₂ : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capQuadSum α a M₁ M₂ f =
      ∑ m : Fin (M₁ * M₂), quadWeightFlat α a M₁ M₂ m *
        (f (quadPointFlat α a M₁ M₂ m) + f (quadPointNegFlat α a M₁ M₂ m)) := by
  rw [capQuadSum, ← Fintype.sum_prod_type', ← (quadFlatEquiv M₁ M₂).sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [quadWeightFlat, quadPointFlat, quadPointNegFlat]

theorem capQuadSum_add (α a : ℝ) (M₁ M₂ : ℕ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capQuadSum α a M₁ M₂ (fun x ↦ f x + g x) =
      capQuadSum α a M₁ M₂ f + capQuadSum α a M₁ M₂ g := by
  simp only [capQuadSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem capQuadSum_const_mul (α a c : ℝ) (M₁ M₂ : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capQuadSum α a M₁ M₂ (fun x ↦ c * f x) = c * capQuadSum α a M₁ M₂ f := by
  simp only [capQuadSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem capQuadSum_sum {ι : Type*} (α a : ℝ) (M₁ M₂ : ℕ) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    capQuadSum α a M₁ M₂ (fun x ↦ ∑ i ∈ s, f i x) =
      ∑ i ∈ s, capQuadSum α a M₁ M₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [capQuadSum]
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; rw [capQuadSum_add, ih]

/-! ### Exactness of the spherical-cap quadrature rule (Theorem 2, `\label{Theorem:quadrule}`) -/

private lemma integral_cos_pow_mul_sin_pow_of_odd_add {p q : ℕ} (hodd : Odd (p + q)) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ p * Real.sin θ ^ q = 0 := by
  have hc : Continuous (fun θ : ℝ ↦ Real.cos θ ^ p * Real.sin θ ^ q) :=
    (Real.continuous_cos.pow p).mul (Real.continuous_sin.pow q)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π))]
  have hshift : ∫ θ in π..(2 * π), Real.cos θ ^ p * Real.sin θ ^ q =
      -(∫ θ in (0 : ℝ)..π, Real.cos θ ^ p * Real.sin θ ^ q) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ Real.cos θ ^ p * Real.sin θ ^ q) (a := (0 : ℝ)) (b := π) π
    rw [zero_add, show π + π = 2 * π by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_add_pi, Real.sin_add_pi, neg_pow (Real.cos θ), neg_pow (Real.sin θ)]
    have hm : (-1 : ℝ) ^ p * (-1 : ℝ) ^ q = -1 := by rw [← pow_add, hodd.neg_one_pow]
    calc (-1 : ℝ) ^ p * Real.cos θ ^ p * ((-1 : ℝ) ^ q * Real.sin θ ^ q)
        = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) * (Real.cos θ ^ p * Real.sin θ ^ q) := by ring
      _ = -(Real.cos θ ^ p * Real.sin θ ^ q) := by rw [hm]; ring
  rw [hshift, add_neg_cancel]

private lemma integral_cos_pow_mul_sin_pow_of_odd_right {p q : ℕ} (hodd : Odd q) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ p * Real.sin θ ^ q = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ Real.cos θ ^ p * Real.sin θ ^ q) (a := (0 : ℝ)) (b := 2 * π) (2 * π)
  rw [sub_self, sub_zero] at hsub
  have hneg : ∫ θ in (0 : ℝ)..(2 * π), Real.cos (2 * π - θ) ^ p * Real.sin (2 * π - θ) ^ q =
      -(∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ p * Real.sin θ ^ q) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_pow, hodd.neg_one_pow]; ring
  linarith

private lemma sum_quadNodeS_pow_mul_rho_pow_of_odd {M₂ p q : ℕ} (hodd : Odd p) :
    ∑ l : Fin M₂, quadWeightS M₂ l * (quadNodeS M₂ l ^ p * rho (quadNodeS M₂ l) ^ q) = 0 := by
  have hrev := Equiv.sum_comp (Fin.revPerm (n := M₂))
    (fun l : Fin M₂ ↦ quadWeightS M₂ l * (quadNodeS M₂ l ^ p * rho (quadNodeS M₂ l) ^ q))
  have hneg :
      ∑ l : Fin M₂, quadWeightS M₂ (Fin.revPerm l) *
          (quadNodeS M₂ (Fin.revPerm l) ^ p * rho (quadNodeS M₂ (Fin.revPerm l)) ^ q) =
        -(∑ l : Fin M₂, quadWeightS M₂ l * (quadNodeS M₂ l ^ p * rho (quadNodeS M₂ l) ^ q)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Fin.revPerm_apply, quadWeightS, quadNodeS_rev, rho_neg]
    rw [neg_pow (quadNodeS M₂ l), hodd.neg_one_pow]; ring
  linarith

private lemma integral_cos_pow_mul_sin_pow_even (p' q' : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q') =
      2 * ∫ s, ((X : ℝ[X]) ^ (2 * p') * (1 - X ^ 2) ^ q').eval s
        ∂Polynomial.Chebyshev.measureT := by
  have hc : Continuous (fun θ : ℝ ↦ Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q')) :=
    (Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π))]
  have hshift : ∫ θ in π..(2 * π), Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q') =
      ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q') := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q')) (a := (0 : ℝ)) (b := π) π
    rw [zero_add, show π + π = 2 * π by ring] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_add_pi, Real.sin_add_pi, neg_pow (Real.cos θ), neg_pow (Real.sin θ),
      Even.neg_one_pow (even_two_mul p'), Even.neg_one_pow (even_two_mul q')]; ring
  rw [hshift, ← two_mul, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, hsin2, pow_mul]

private lemma natDegree_one_sub_X_sq_pow_le (k : ℕ) :
    ((1 - (X : ℝ[X]) ^ 2) ^ k).natDegree ≤ 2 * k :=
  Polynomial.natDegree_pow_le.trans
    ((Nat.mul_le_mul_left k ((Polynomial.natDegree_sub_le _ _).trans (by simp))).trans_eq
      (Nat.mul_comm _ _))

private lemma theorem_quadrule_monomial {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N p q r : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : N ≤ 2 * M₁ - 1) (hdeg₂ : N ≤ 2 * M₂ - 1) (hsum : p + q + r ≤ N) :
    ∫ u in sphericalCap α,
        ((u : EuclideanSpace ℝ (Fin 3)) 0 ^ p * (u : EuclideanSpace ℝ (Fin 3)) 1 ^ q *
          (u : EuclideanSpace ℝ (Fin 3)) 2 ^ r) *
        weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      capQuadSum α a M₁ M₂ (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) := by
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.pow p).mul
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow q)).mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow r)
  rw [integral_sphericalCap_mul_weight_eq hα0 hα1 hf (continuousOn_weightR ha le_rfl)]
  have hlhs_factor :
      ∫ z in α..1, (∫ θ in (0 : ℝ)..(2 * π),
            capParamZ z θ 0 ^ p * capParamZ z θ 1 ^ q * capParamZ z θ 2 ^ r) *
          weightR α a 0 z =
        (∫ z in α..1, rho z ^ (p + q) * z ^ r * weightR α a 0 z) *
          (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ p * Real.sin θ ^ q) := by
    have hinner : ∀ z : ℝ, (∫ θ in (0 : ℝ)..(2 * π),
          capParamZ z θ 0 ^ p * capParamZ z θ 1 ^ q * capParamZ z θ 2 ^ r) * weightR α a 0 z =
        (rho z ^ (p + q) * z ^ r * weightR α a 0 z) *
          (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ p * Real.sin θ ^ q) := fun z ↦ by
      have hfn : (fun θ : ℝ ↦
          capParamZ z θ 0 ^ p * capParamZ z θ 1 ^ q * capParamZ z θ 2 ^ r) =
          fun θ : ℝ ↦ (rho z ^ (p + q) * z ^ r) * (Real.cos θ ^ p * Real.sin θ ^ q) := by
        ext θ; simp only [capParamZ_zero, capParamZ_one, capParamZ_two, mul_pow, pow_add]; ring
      rw [hfn, intervalIntegral.integral_const_mul]; ring
    simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hrhs_factor :
      capQuadSum α a M₁ M₂ (fun x ↦ x 0 ^ p * x 1 ^ q * x 2 ^ r) =
        (1 + (-1 : ℝ) ^ (p + q)) *
          (∑ j : Fin M₁, quadWeightT α a M₁ j *
            (rho (quadNodeT α a M₁ j) ^ (p + q) * quadNodeT α a M₁ j ^ r)) *
          (∑ l : Fin M₂, quadWeightS M₂ l * (quadNodeS M₂ l ^ p * rho (quadNodeS M₂ l) ^ q)) := by
    rw [capQuadSum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [quadPoint_zero, quadPoint_one, quadPoint_two,
      quadPointNeg_zero, quadPointNeg_one, quadPointNeg_two]
    rw [neg_pow (rho _ * quadNodeS _ _), neg_pow (rho _ * rho _),
      mul_pow, mul_pow, pow_add (-1 : ℝ), pow_add (rho _)]; ring
  rw [hlhs_factor, hrhs_factor]
  rcases Nat.even_or_odd p with ⟨p', hp'⟩ | hp_odd
  · rcases Nat.even_or_odd q with ⟨q', hq'⟩ | hq_odd
    · have hp_eq : p = 2 * p' := by omega
      have hq_eq : q = 2 * q' := by omega
      subst hp_eq; subst hq_eq
      have hcoef : (1 : ℝ) + (-1 : ℝ) ^ (2 * p' + 2 * q') = 2 := by
        rw [Even.neg_one_pow (⟨p' + q', by omega⟩ : Even (2 * p' + 2 * q'))]; norm_num
      let pz : ℝ[X] := (1 - X ^ 2) ^ (p' + q') * X ^ r
      have hpz_deg : pz.natDegree ≤ 2 * M₁ - 1 := Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_X_pow]; have := natDegree_one_sub_X_sq_pow_le (p' + q'); omega)
      have hz_eq : ∫ z in α..1, rho z ^ (2 * p' + 2 * q') * z ^ r * weightR α a 0 z =
          ∑ j : Fin M₁, quadWeightT α a M₁ j *
            (rho (quadNodeT α a M₁ j) ^ (2 * p' + 2 * q') * quadNodeT α a M₁ j ^ r) := by
        have hcongr_int : EqOn (fun z : ℝ ↦ rho z ^ (2 * p' + 2 * q') * z ^ r * weightR α a 0 z)
            (fun z : ℝ ↦ pz.eval z * weightR α a 0 z) (uIcc α 1) := fun z hz ↦ by
          rw [Set.uIcc_of_le hα1.le] at hz
          have hρ : rho z ^ (2 * p' + 2 * q') = (1 - z ^ 2) ^ (p' + q') := by
            rw [show 2 * p' + 2 * q' = 2 * (p' + q') by omega, pow_mul,
              rho_sq (by linarith [hz.1]) hz.2]
          simp [pz, hρ]
        rw [intervalIntegral.integral_congr hcongr_int,
          integral_eval_mul_weightR_eq_sum_quadWeightT hα0 hα1 ha hM₁ hpz_deg]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have ht := quadNodeT_mem_Ioo hα0 hα1 ha j
        have hρ : rho (quadNodeT α a M₁ j) ^ (2 * p' + 2 * q') =
            (1 - quadNodeT α a M₁ j ^ 2) ^ (p' + q') := by
          rw [show 2 * p' + 2 * q' = 2 * (p' + q') by omega, pow_mul,
            rho_sq (by linarith [ht.1]) ht.2.le]
        simp [pz, hρ]
      let ps : ℝ[X] := X ^ (2 * p') * (1 - X ^ 2) ^ q'
      have hps_deg : ps.natDegree ≤ 2 * M₂ - 1 := Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_X_pow]; have := natDegree_one_sub_X_sq_pow_le q'; omega)
      have hs_eq : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ (2 * p') * Real.sin θ ^ (2 * q') =
          2 * ∑ l : Fin M₂, quadWeightS M₂ l *
            (quadNodeS M₂ l ^ (2 * p') * rho (quadNodeS M₂ l) ^ (2 * q')) := by
        rw [integral_cos_pow_mul_sin_pow_even p' q',
          integral_measureT_eq_sum_quadWeightS hM₂ hps_deg]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hs := quadNodeS_mem_Ioo M₂ l; simp [ps, pow_mul, rho_sq hs.1.le hs.2.le]
      rw [hcoef, hz_eq, hs_eq]; ring
    · have hodd : Odd (p + q) := by rcases hq_odd with ⟨q', rfl⟩; exact ⟨p' + q', by omega⟩
      rw [integral_cos_pow_mul_sin_pow_of_odd_add hodd, hodd.neg_one_pow]; ring
  · rcases Nat.even_or_odd q with ⟨q', hq'⟩ | hq_odd
    · have hodd : Odd (p + q) := by rcases hp_odd with ⟨p', rfl⟩; exact ⟨p' + q', by omega⟩
      rw [integral_cos_pow_mul_sin_pow_of_odd_add hodd, hodd.neg_one_pow]; ring
    · rw [integral_cos_pow_mul_sin_pow_of_odd_right hq_odd,
        sum_quadNodeS_pow_mul_rho_pow_of_odd hp_odd]; ring

/-- The $(M_1 M_2)$-node spherical-cap quadrature rule integrates every trivariate polynomial
$P \in \mathbb{R}[x, y, z]$ of total degree at most $N$ against $w_R^{(a, 0)}(z)\,\mathrm{d}A$ on
$\Omega$ exactly whenever $2 M_1 - 1 \ge N$ and $2 M_2 - 1 \ge N$. -/
theorem theorem_quadrule {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : N ≤ 2 * M₁ - 1) (hdeg₂ : N ≤ 2 * M₂ - 1)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N) :
    ∫ u in sphericalCap α, MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P *
        weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      capQuadSum α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) := by
  have hPeq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x P) =
      fun x ↦ ∑ d ∈ P.support, P.coeff d * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    ext x; rw [MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun d _ ↦ by simp [Fin.prod_univ_three, mul_assoc]
  have hcont : ∀ d ∈ P.support, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      P.coeff d * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2)) := fun d _ ↦
    continuous_const.mul ((((EuclideanSpace.proj (0 : Fin 3)).continuous.pow (d 0)).mul
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow (d 1))).mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow (d 2)))
  have hlhs : ∫ u in sphericalCap α, MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P *
        weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      capInner α a (fun x ↦ MvPolynomial.eval x P) (fun _ ↦ 1) := by simp [capInner_def]
  rw [hlhs, hPeq, capInner_sum_left hα0 hα1 ha P.support _ hcont continuous_const, capQuadSum_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_deg : d 0 + d 1 + d 2 ≤ N := by
    have h1 : d.sum (fun _ e ↦ e) ≤ P.totalDegree :=
      Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
    have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    omega
  rw [capInner_smul_left, capQuadSum_const_mul]; congr 1
  simpa [capInner_def] using theorem_quadrule_monomial hα0 hα1 ha hM₁ hM₂ hdeg₁ hdeg₂ hd_deg

/-- Exactness of `capQuadSum` on trivariate polynomials of total degree at most $N$ under the
node-count bounds $N + 1 \le 2 M_1$ and $N + 1 \le M_2$. -/
theorem theorem_quadrule_paper_bounds {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N : ℕ} (hM₁ : N + 1 ≤ 2 * M₁) (hM₂ : N + 1 ≤ M₂)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N) :
    ∫ u in sphericalCap α, MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P *
        weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      capQuadSum α a M₁ M₂ (fun x ↦ MvPolynomial.eval x P) :=
  theorem_quadrule hα0 hα1 ha (by omega) (by omega) (by omega) (by omega) P hP

/-! ### Exact quadrature projection recovery (Section 4.3) -/

/-- Spectral expansion coefficient $f_{n, k, i}$ computed via the spherical-cap quadrature rule. -/
noncomputable def capQuadCoeff (α a : ℝ) (M₁ M₂ n k : ℕ) (i : Fin 2)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (π * omegaR α a ((2 * k : ℕ) : ℝ))⁻¹ *
    capQuadSum α a M₁ M₂ (fun x ↦ f x * capFunQ α a n k i x)

theorem capQuadCoeff_def (α a : ℝ) (M₁ M₂ n k : ℕ) (i : Fin 2)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capQuadCoeff α a M₁ M₂ n k i f =
      (π * omegaR α a ((2 * k : ℕ) : ℝ))⁻¹ *
        capQuadSum α a M₁ M₂ (fun x ↦ f x * capFunQ α a n k i x) := rfl

/-- Exact recovery of orthogonal projection coefficients by `capQuadCoeff` for every polynomial
$P$ of total degree $\le N$ when $2 M_1 - 1 \ge 2 N$ and $2 M_2 - 1 \ge 2 N$. -/
theorem capQuadCoeff_eq_exact {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N n k : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * N ≤ 2 * M₁ - 1) (hdeg₂ : 2 * N ≤ 2 * M₂ - 1)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N)
    (hn : n ≤ N) (hk : k ≤ n) (i : Fin 2) :
    capQuadCoeff α a M₁ M₂ n k i (fun x ↦ MvPolynomial.eval x P) =
      capInner α a (fun x ↦ MvPolynomial.eval x P) (capFunQ α a n k i) /
        (π * omegaR α a ((2 * k : ℕ) : ℝ)) := by
  have hQdeg : (P * capPolyQ α a n k i).totalDegree ≤ 2 * N :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by have := totalDegree_capPolyQ_le hα0 hα1 ha hk i; omega)
  have hquad := theorem_quadrule hα0 hα1 ha hM₁ hM₂ hdeg₁ hdeg₂ (P * capPolyQ α a n k i) hQdeg
  have heval : (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x (P * capPolyQ α a n k i)) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x P * capFunQ α a n k i x := by
    ext x; simp [capFunQ_def]
  rw [capQuadCoeff, ← heval, ← hquad]
  have hinner : ∫ u in sphericalCap α,
        MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) (P * capPolyQ α a n k i) *
        weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      capInner α a (fun x ↦ MvPolynomial.eval x P) (capFunQ α a n k i) := by
    simp [capInner_def, capFunQ_def]
  rw [hinner, inv_mul_eq_div]

/-- Discrete Kronecker-delta orthogonality of the spherical-cap basis under `capQuadCoeff`. -/
theorem capQuadCoeff_capFunQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N n m k j : ℕ} {i h : Fin 2} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * N ≤ 2 * M₁ - 1) (hdeg₂ : 2 * N ≤ 2 * M₂ - 1)
    (hn : n ≤ N) (hm : m ≤ N) (hk : k ≤ n) (hj : j ≤ m)
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    capQuadCoeff α a M₁ M₂ n k i (capFunQ α a m j h) =
      if m = n ∧ j = k ∧ h = i then 1 else 0 := by
  have heq := capQuadCoeff_eq_exact hα0 hα1 ha hM₁ hM₂ hdeg₁ hdeg₂ (capPolyQ α a m j h)
    ((totalDegree_capPolyQ_le hα0 hα1 ha hj h).trans hm) hn hk i
  change capQuadCoeff α a M₁ M₂ n k i (capFunQ α a m j h) =
    capInner α a (capFunQ α a m j h) (capFunQ α a n k i) /
      (π * omegaR α a ((2 * k : ℕ) : ℝ)) at heq
  rw [heq, capInner_capFunQ hα0 hα1 ha hj hk hh hi]
  have hne : π * omegaR α a ((2 * k : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (omegaR_ne_zero hα0 hα1 ha (Nat.cast_nonneg _))
  split_ifs with hcond
  · rcases hcond with ⟨-, rfl, -⟩; exact div_self hne
  · simp

/-- Exact quadrature-based orthogonal expansion of every trivariate polynomial $P$ of total degree
$\le N$ on the entire unit sphere $\mathbb{S}^2$. -/
theorem capPolyQ_quad_expansion {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {M₁ M₂ N : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hdeg₁ : 2 * N ≤ 2 * M₁ - 1) (hdeg₂ : 2 * N ≤ 2 * M₂ - 1)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P =
      ∑ idx : CapIdxLE N,
        capQuadCoeff α a M₁ M₂ idx.1.n idx.1.k idx.1.i (fun x ↦ MvPolynomial.eval x P) *
          capFunQ α a idx.1.n idx.1.k idx.1.i (u : EuclideanSpace ℝ (Fin 3)) := by
  rw [capPolyQ_basis_expansion hα0 hα1 ha N P hP u]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [capQuadCoeff_eq_exact hα0 hα1 ha hM₁ hM₂ hdeg₁ hdeg₂ P hP idx.2 idx.1.hk idx.1.i]

/-! ### Intended-domain non-vacuity and exactness witnesses ($\alpha = 0$ and $\alpha = 1 / 2$) -/

/-- The upper hemisphere $\mathrm{sphericalCap}\ 0$ and polar cap
$\mathrm{sphericalCap}\ (1 / 2)$ are both nonempty. -/
theorem sphericalCap_hemisphere_and_polarCap_nonempty :
    (sphericalCap (0 : ℝ)).Nonempty ∧ (sphericalCap (1 / 2 : ℝ)).Nonempty := by
  refine ⟨⟨⟨capParamZ (1 / 2) 0, ?_⟩, ?_⟩, ⟨⟨capParamZ (3 / 4) 0, ?_⟩, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, norm_capParamZ (by norm_num) (by norm_num)]
  · simp [mem_sphericalCap_iff]; norm_num
  · rw [mem_sphere_zero_iff_norm, norm_capParamZ (by norm_num) (by norm_num)]
  · simp [mem_sphericalCap_iff]; norm_num

/-- Non-vacuity and exactness witness on the hemisphere ($\alpha = 0$) for any $a \in \mathbb{N}$
(covering $a = 0, 1, 2$). -/
theorem hemisphere_quadrule_witness (a : ℕ) :
    0 < omegaR 0 (a : ℝ) 0 ∧
      0 < capInner 0 (a : ℝ) (capFunQ 0 (a : ℝ) 1 1 0) (capFunQ 0 (a : ℝ) 1 1 0) ∧
      capQuadSum 0 (a : ℝ) 1 1 (fun _ ↦ (1 : ℝ)) = 2 * π * omegaR 0 (a : ℝ) 0 := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  refine ⟨omegaR_pos (by norm_num) (by norm_num) ha le_rfl, ?_, ?_⟩
  · rw [capInner_capFunQ (by norm_num) (by norm_num) ha le_rfl le_rfl (by decide) (by decide)]
    simp only [and_self, ↓reduceIte]
    exact mul_pos Real.pi_pos (omegaR_pos (by norm_num) (by norm_num) ha (by norm_num))
  · have hq := theorem_quadrule (α := 0) (a := (a : ℝ)) (by norm_num) (by norm_num) ha
      (M₁ := 1) (M₂ := 1) (N := 0) le_rfl le_rfl (by omega) (by omega)
      (1 : MvPolynomial (Fin 3) ℝ) (by simp)
    simp only [map_one] at hq
    rw [← hq, integral_sphericalCap_mul_weight_eq (α := 0) (by norm_num) (by norm_num)
      continuous_const (continuousOn_weightR ha le_rfl)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, ← omegaR_def]

/-- Non-vacuity and degree-2 polynomial exactness witness on the polar cap ($\alpha = 1 / 2$)
for any $a \in \mathbb{N}$ (covering $a = 0, 1, 2$) and $P(x, y, z) = x^2 + z$ with
$M_1 = M_2 = 2$. -/
theorem polarCap_quadrule_witness (a : ℕ) :
    0 < omegaR (1 / 2) (a : ℝ) 0 ∧
      0 < capInner (1 / 2) (a : ℝ) (capFunQ (1 / 2) (a : ℝ) 1 1 0)
        (capFunQ (1 / 2) (a : ℝ) 1 1 0) ∧
      ∫ u in sphericalCap (1 / 2),
          MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3))
            ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + MvPolynomial.X 2) *
          weightR (1 / 2) (a : ℝ) 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        capQuadSum (1 / 2) (a : ℝ) 2 2
          (fun x ↦ MvPolynomial.eval x
            ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + MvPolynomial.X 2)) := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  refine ⟨omegaR_pos (by norm_num) (by norm_num) ha le_rfl, ?_, ?_⟩
  · rw [capInner_capFunQ (by norm_num) (by norm_num) ha le_rfl le_rfl (by decide) (by decide)]
    simp only [and_self, ↓reduceIte]
    exact mul_pos Real.pi_pos (omegaR_pos (by norm_num) (by norm_num) ha (by norm_num))
  · have hdeg : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 +
        MvPolynomial.X 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_pow _ 2).trans (by simp)) (by simp))
    exact theorem_quadrule (by norm_num) (by norm_num) ha
      (by omega) (by omega) (by omega) (by omega) _ hdeg

/-- Concrete instantiation of the hemisphere and polar cap witnesses at $a = 0, 1, 2$. -/
theorem quadrule_witness_hemisphere_and_polarCap_012 :
    (0 < omegaR 0 0 0 ∧ 0 < omegaR 0 1 0 ∧ 0 < omegaR 0 2 0) ∧
      (0 < omegaR (1 / 2) 0 0 ∧ 0 < omegaR (1 / 2) 1 0 ∧ 0 < omegaR (1 / 2) 2 0) ∧
      capQuadSum 0 0 1 1 (fun _ ↦ (1 : ℝ)) = 2 * π := by
  have h0 := hemisphere_quadrule_witness 0; have h1 := hemisphere_quadrule_witness 1
  have h2 := hemisphere_quadrule_witness 2; have p0 := polarCap_quadrule_witness 0
  have p1 := polarCap_quadrule_witness 1; have p2 := polarCap_quadrule_witness 2
  norm_num at h0 h1 h2 p0 p1 p2
  exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨p0.1, p1.1, p2.1⟩, by rw [h0.2.2, omegaR_zero_zero_zero, mul_one]⟩

end Papers.arxiv_2012_11493
