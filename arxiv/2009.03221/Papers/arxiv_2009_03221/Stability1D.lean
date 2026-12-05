module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Russell, Louis F. Rossi,
   "Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis",
   arXiv:2009.03221 (v2), https://arxiv.org/abs/2009.03221. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2009_03221.Defs
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Fourier Stability Analysis and High-Wavenumber Asymptotics

This module formalizes the one-dimensional Fourier linear stability reduction, the $3 \times 3$
dispersion matrix and cubic characteristic polynomial, the continuity and Routh–Hurwitz bounds of
the spectral abscissa $R(k)$, and the high-wavenumber asymptotic limit $\lim_{k \to \infty} R(k) =
-1 / 2$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_03221.stabilityMatrix1D`: Fourier stability matrix of the linearized 1D
  autochemotactic system at wavenumber $k$.
- `Papers.arxiv_2009_03221.IsFourierModeSol1D`,
  `Papers.arxiv_2009_03221.hasDerivAt_stabilityMatrix1D_iff`: componentwise Fourier ODE system
  and its equivalence with vector multiplication by `stabilityMatrix1D`.
- `Papers.arxiv_2009_03221.charPoly1D`,
  `Papers.arxiv_2009_03221.charpoly_stabilityMatrix1D`: real cubic characteristic polynomial and
  its identity with the characteristic polynomial of `stabilityMatrix1D` at a constant steady
  state.
- `Papers.arxiv_2009_03221.charRootReSet1D`, `Papers.arxiv_2009_03221.maxRealRoot1D`:
  real-part spectrum and spectral abscissa $R(k) = \max_i \mathrm{Re}(\lambda_i(k))$, together
  with `maxRealRoot1D_zero`, `maxRealRoot1D_lt_iff_routhHurwitz`,
  `maxRealRoot1D_le_iff_routhHurwitz`, and `continuous_maxRealRoot1D`.
- `Papers.arxiv_2009_03221.eventually_charPoly1D_root_decomposition`,
  `Papers.arxiv_2009_03221.prop1_tendsto_maxRealRoot1D`,
  `Papers.arxiv_2009_03221.prop1_tendsto_stabilityMatrix1D`: large-wavenumber asymptotic root
  splitting into one diffusive real mode $-d_1 k^2 + d_3 + O(k^{-2})$ and two damped acoustic
  conjugate modes $-1/2 \pm i k + O(k^{-1})$, establishing $\lim_{k \to \infty} R(k) = -1/2$
  whenever $d_1 > 0$.

## Source correspondence

- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 4.1: Eqs. (15a)–(15c), (16), (17), definition of
  $R(k)$, and Proposition 1.
- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Appendix B.1 and Appendix B.2 Eq. (45): high-wavenumber
  dominant-balance root expansion (Eqs. (40)–(43)) and zero-wavenumber spectrum $\{0, -1, d_3\}$.
- Typographical note: Eq. (15c) writes $i k A^+$ for the advection term of $(A^-)'$, whereas
  Eq. (14c) and the third row of Eq. (16) carry the consistent term $i k A^-$;
  `IsFourierModeSol1D` uses $i k A^-$ matching Eq. (14c) and Eq. (16).
-/

public section

namespace Papers.arxiv_2009_03221

open Filter Polynomial Topology

/-! ### Fourier ODE System and $3 \times 3$ Stability Matrix -/

/-- The $3 \times 3$ complex Fourier stability matrix for the linearized 1D run-and-tumble
autochemotaxis system at wavenumber $k$. -/
noncomputable def stabilityMatrix1D (d₁ d₃ fBar ψBar δ k : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((d₃ - d₁ * k ^ 2 : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => (fBar : ℂ)
    | ⟨0, _⟩, ⟨2, _⟩ => (fBar : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => -Complex.I * (k : ℂ) - (1 / 2 : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ => (1 / 2 : ℂ)
    | ⟨2, _⟩, ⟨0, _⟩ => -Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ)
    | ⟨2, _⟩, ⟨1, _⟩ => (1 / 2 : ℂ)
    | ⟨2, _⟩, ⟨2, _⟩ => Complex.I * (k : ℂ) - (1 / 2 : ℂ)

theorem stabilityMatrix1D_def (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((d₃ - d₁ * k ^ 2 : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => (fBar : ℂ)
        | ⟨0, _⟩, ⟨2, _⟩ => (fBar : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ => Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ)
        | ⟨1, _⟩, ⟨1, _⟩ => -Complex.I * (k : ℂ) - (1 / 2 : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ => (1 / 2 : ℂ)
        | ⟨2, _⟩, ⟨0, _⟩ => -Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ)
        | ⟨2, _⟩, ⟨1, _⟩ => (1 / 2 : ℂ)
        | ⟨2, _⟩, ⟨2, _⟩ => Complex.I * (k : ℂ) - (1 / 2 : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_zero_zero (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 0 0 = ((d₃ - d₁ * k ^ 2 : ℝ) : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_zero_one (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 0 1 = (fBar : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_zero_two (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 0 2 = (fBar : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_one_zero (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 1 0 =
      Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_one_one (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 1 1 = -Complex.I * (k : ℂ) - (1 / 2 : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_one_two (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 1 2 = (1 / 2 : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_two_zero (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 2 0 =
      -Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_two_one (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 2 1 = (1 / 2 : ℂ) := by rfl

@[simp] theorem stabilityMatrix1D_two_two (d₁ d₃ fBar ψBar δ k : ℝ) :
    stabilityMatrix1D d₁ d₃ fBar ψBar δ k 2 2 = Complex.I * (k : ℂ) - (1 / 2 : ℂ) := by rfl

/-- Componentwise Fourier-transformed ODE system for the chemical perturbation amplitude $B$ and
directional plankton amplitudes $A^+, A^-$ at wavenumber $k$. -/
def IsFourierModeSol1D (d₁ d₃ fBar ψBar δ k : ℝ) (B APos ANeg : ℝ → ℂ) : Prop :=
  (∀ t, HasDerivAt B
    (-(k : ℂ) ^ 2 * (d₁ : ℂ) * B t + (d₃ : ℂ) * B t + (fBar : ℂ) * (APos t + ANeg t)) t) ∧
    (∀ t, HasDerivAt APos
      (-Complex.I * (k : ℂ) * APos t + (1 / 2 : ℂ) * (ANeg t - APos t) +
        Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t) t) ∧
    (∀ t, HasDerivAt ANeg
      (Complex.I * (k : ℂ) * ANeg t - (1 / 2 : ℂ) * (ANeg t - APos t) -
        Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t) t)

theorem isFourierModeSol1D_def (d₁ d₃ fBar ψBar δ k : ℝ) (B APos ANeg : ℝ → ℂ) :
    IsFourierModeSol1D d₁ d₃ fBar ψBar δ k B APos ANeg =
      ((∀ t, HasDerivAt B
        (-(k : ℂ) ^ 2 * (d₁ : ℂ) * B t + (d₃ : ℂ) * B t + (fBar : ℂ) * (APos t + ANeg t)) t) ∧
        (∀ t, HasDerivAt APos (-Complex.I * (k : ℂ) * APos t + (1 / 2 : ℂ) * (ANeg t - APos t) +
          Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t) t) ∧
        (∀ t, HasDerivAt ANeg (Complex.I * (k : ℂ) * ANeg t - (1 / 2 : ℂ) * (ANeg t - APos t) -
          Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t) t)) := by rfl

@[simp] theorem isFourierModeSol1D_iff {d₁ d₃ fBar ψBar δ k : ℝ} {B APos ANeg : ℝ → ℂ} :
    IsFourierModeSol1D d₁ d₃ fBar ψBar δ k B APos ANeg ↔
      (∀ t, HasDerivAt B
        (-(k : ℂ) ^ 2 * (d₁ : ℂ) * B t + (d₃ : ℂ) * B t + (fBar : ℂ) * (APos t + ANeg t)) t) ∧
        (∀ t, HasDerivAt APos (-Complex.I * (k : ℂ) * APos t + (1 / 2 : ℂ) * (ANeg t - APos t) +
          Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t) t) ∧
        (∀ t, HasDerivAt ANeg (Complex.I * (k : ℂ) * ANeg t - (1 / 2 : ℂ) * (ANeg t - APos t) -
          Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t) t) := by exact Iff.rfl

/-- Equivalence between the vector ODE $y'(t) = M(k) y(t)$ and the componentwise Fourier mode
system for $(B, A^+, A^-)$. -/
theorem hasDerivAt_stabilityMatrix1D_iff (d₁ d₃ fBar ψBar δ k : ℝ) (B APos ANeg : ℝ → ℂ) :
    (∀ t, HasDerivAt (fun s : ℝ ↦ ![B s, APos s, ANeg s])
      ((stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t]) t) ↔
      IsFourierModeSol1D d₁ d₃ fBar ψBar δ k B APos ANeg := by
  rw [isFourierModeSol1D_iff]
  have h0 (t : ℝ) : (stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t] 0 =
      -(k : ℂ) ^ 2 * (d₁ : ℂ) * B t + (d₃ : ℂ) * B t + (fBar : ℂ) * (APos t + ANeg t) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have h1 (t : ℝ) : (stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t] 1 =
      -Complex.I * (k : ℂ) * APos t + (1 / 2 : ℂ) * (ANeg t - APos t) +
        Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have h2 (t : ℝ) : (stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t] 2 =
      Complex.I * (k : ℂ) * ANeg t - (1 / 2 : ℂ) * (ANeg t - APos t) -
        Complex.I * (k : ℂ) * (ψBar : ℂ) / (δ : ℂ) * B t := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  refine ⟨fun hall ↦ ⟨fun t ↦ h0 t ▸ (hasDerivAt_pi.mp (hall t)) 0,
    fun t ↦ h1 t ▸ (hasDerivAt_pi.mp (hall t)) 1,
    fun t ↦ h2 t ▸ (hasDerivAt_pi.mp (hall t)) 2⟩, ?_⟩
  rintro ⟨hB, hAP, hAN⟩ t; rw [hasDerivAt_pi]; rintro ⟨_ | _ | _ | i, hi⟩
  · change HasDerivAt B
      ((stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t] 0) t
    rw [h0 t]; exact hB t
  · change HasDerivAt APos
      ((stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t] 1) t
    rw [h1 t]; exact hAP t
  · change HasDerivAt ANeg
      ((stabilityMatrix1D d₁ d₃ fBar ψBar δ k).mulVec ![B t, APos t, ANeg t] 2) t
    rw [h2 t]; exact hAN t
  · omega

/-! ### Cubic Characteristic Polynomial -/

/-- Real cubic characteristic polynomial
$\lambda^3 + (d_1 k^2 - d_3 + 1)\lambda^2 + ((d_1 + 1)k^2 - d_3)\lambda +
k^2 (d_1 k^2 - d_3 - \overline{c} d_2 / \delta)$ of the linearized 1D autochemotactic system. -/
noncomputable def charPoly1D (d₁ d₂ d₃ cBar δ k : ℝ) : Polynomial ℝ :=
  X ^ 3 + C (d₁ * k ^ 2 - d₃ + 1) * X ^ 2 + C ((d₁ + 1) * k ^ 2 - d₃) * X +
    C (k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ))

theorem charPoly1D_def (d₁ d₂ d₃ cBar δ k : ℝ) :
    charPoly1D d₁ d₂ d₃ cBar δ k =
      X ^ 3 + C (d₁ * k ^ 2 - d₃ + 1) * X ^ 2 + C ((d₁ + 1) * k ^ 2 - d₃) * X +
        C (k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ)) := by rfl

@[simp] theorem charPoly1D_neg (d₁ d₂ d₃ cBar δ k : ℝ) :
    charPoly1D d₁ d₂ d₃ cBar δ (-k) = charPoly1D d₁ d₂ d₃ cBar δ k := by simp [charPoly1D_def]

/-- Factored uncoupled-plus-chemotactic decomposition of `charPoly1D`. -/
theorem charPoly1D_eq_sub_coupling (d₁ d₂ d₃ cBar δ k : ℝ) :
    charPoly1D d₁ d₂ d₃ cBar δ k =
      (X + C (d₁ * k ^ 2 - d₃)) * (X ^ 2 + X + C (k ^ 2)) - C (k ^ 2 * (cBar * d₂ / δ)) := by
  rw [charPoly1D_def]
  simp only [sub_eq_add_neg, map_add, map_neg, map_mul, map_pow, map_one]; ring

/-- Real polynomial evaluation of `charPoly1D`. -/
theorem eval_charPoly1D (d₁ d₂ d₃ cBar δ k r : ℝ) :
    (charPoly1D d₁ d₂ d₃ cBar δ k).eval r =
      r ^ 3 + (d₁ * k ^ 2 - d₃ + 1) * r ^ 2 +
        ((d₁ + 1) * k ^ 2 - d₃) * r + k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) := by
  rw [charPoly1D_def]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Factored real evaluation formula for `charPoly1D`. -/
theorem eval_charPoly1D_factored (d₁ d₂ d₃ cBar δ k r : ℝ) :
    (charPoly1D d₁ d₂ d₃ cBar δ k).eval r =
      (r + d₁ * k ^ 2 - d₃) * (r ^ 2 + r + k ^ 2) - k ^ 2 * (cBar * d₂ / δ) := by
  rw [eval_charPoly1D]; ring

/-- Complex algebra evaluation of `charPoly1D`. -/
theorem aeval_charPoly1D (d₁ d₂ d₃ cBar δ k : ℝ) (z : ℂ) :
    aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) =
      z ^ 3 + ((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) * z ^ 2 +
        (((d₁ + 1) * k ^ 2 - d₃ : ℝ) : ℂ) * z +
        ((k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) := by
  rw [charPoly1D_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C,
    Complex.coe_algebraMap]
  push_cast; ring

/-- `charPoly1D` has degree $3$. -/
theorem natDegree_charPoly1D (d₁ d₂ d₃ cBar δ k : ℝ) :
    (charPoly1D d₁ d₂ d₃ cBar δ k).natDegree = 3 := by
  rw [charPoly1D_def]
  have hlow : (C (d₁ * k ^ 2 - d₃ + 1) * X ^ 2 + C ((d₁ + 1) * k ^ 2 - d₃) * X +
      C (k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ)) : ℝ[X]).natDegree <
      (X ^ 3 : ℝ[X]).natDegree := by rw [natDegree_X_pow]; compute_degree!
  rw [add_assoc (X ^ 3), add_assoc (X ^ 3), natDegree_add_eq_left_of_natDegree_lt hlow,
    natDegree_X_pow]

/-- `charPoly1D` is monic. -/
theorem monic_charPoly1D (d₁ d₂ d₃ cBar δ k : ℝ) : (charPoly1D d₁ d₂ d₃ cBar δ k).Monic := by
  rw [Monic, leadingCoeff, natDegree_charPoly1D, charPoly1D_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- At any constant 1D steady state $d_2 \overline{c} = f(\overline{c})(2 \overline{\psi})$ with
$\delta \neq 0$, the characteristic polynomial of `stabilityMatrix1D` equals `charPoly1D` mapped
to $\mathbb{C}[X]$. -/
theorem charpoly_stabilityMatrix1D {d₁ d₂ d₃ cBar ψBar δ k : ℝ} {f : ℝ → ℝ}
    (hδ : δ ≠ 0) (hst : IsConstSteadyState1D d₂ f cBar ψBar) :
    (stabilityMatrix1D d₁ d₃ (f cBar) ψBar δ k).charpoly =
      (charPoly1D d₁ d₂ d₃ cBar δ k).map (algebraMap ℝ ℂ) := by
  let M := stabilityMatrix1D d₁ d₃ (f cBar) ψBar δ k
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hδ1 : (δ : ℂ)⁻¹ * (δ : ℂ) = 1 := inv_mul_cancel₀ hδC
  have hstC : (f cBar : ℂ) * (2 * (ψBar : ℂ)) = (d₂ * cBar : ℂ) := by
    exact_mod_cast (isConstSteadyState1D_iff.mp hst).symm
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have htr : M.trace = -((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) := by
    simp only [M, Matrix.trace_fin_three, stabilityMatrix1D_zero_zero,
      stabilityMatrix1D_one_one, stabilityMatrix1D_two_two]; push_cast; ring
  have hmin : (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = (((d₁ + 1) * k ^ 2 - d₃ : ℝ) : ℂ) := by
    simp only [M, stabilityMatrix1D_zero_zero, stabilityMatrix1D_zero_one,
      stabilityMatrix1D_zero_two, stabilityMatrix1D_one_zero, stabilityMatrix1D_one_one,
      stabilityMatrix1D_one_two, stabilityMatrix1D_two_zero, stabilityMatrix1D_two_one,
      stabilityMatrix1D_two_two, div_eq_mul_inv]; push_cast
    linear_combination (-(k : ℂ) ^ 2) * hI2
  have hdet : M.det = -((k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) := by
    rw [← mul_left_inj' hδC]
    simp only [M, Matrix.det_fin_three, stabilityMatrix1D_zero_zero, stabilityMatrix1D_zero_one,
      stabilityMatrix1D_zero_two, stabilityMatrix1D_one_zero, stabilityMatrix1D_one_one,
      stabilityMatrix1D_one_two, stabilityMatrix1D_two_zero, stabilityMatrix1D_two_one,
      stabilityMatrix1D_two_two, div_eq_mul_inv]; push_cast
    linear_combination -(((d₃ : ℂ) - (d₁ : ℂ) * (k : ℂ) ^ 2) * (k : ℂ) ^ 2 * (δ : ℂ) +
      (f cBar : ℂ) * (2 * (ψBar : ℂ)) * (k : ℂ) ^ 2) * hI2 -
      ((f cBar : ℂ) * (2 * (ψBar : ℂ)) * Complex.I ^ 2 + (cBar : ℂ) * (d₂ : ℂ)) *
        (k : ℂ) ^ 2 * hδ1 + (k : ℂ) ^ 2 * hstC
  change M.charpoly = (charPoly1D d₁ d₂ d₃ cBar δ k).map (algebraMap ℝ ℂ)
  rw [Matrix.charpoly_fin_three_eq, htr, hmin, hdet, charPoly1D_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap, map_neg]; ring

/-! ### Spectral Abscissa $R(k)$ and Routh–Hurwitz Semicontinuity -/

/-- Set of real parts of the complex roots of `charPoly1D` at wavenumber $k$. -/
def charRootReSet1D (d₁ d₂ d₃ cBar δ k : ℝ) : Set ℝ :=
  Complex.re '' {z : ℂ | aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0}

theorem charRootReSet1D_def (d₁ d₂ d₃ cBar δ k : ℝ) :
    charRootReSet1D d₁ d₂ d₃ cBar δ k =
      Complex.re '' {z : ℂ | aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0} := by rfl

@[simp] theorem mem_charRootReSet1D_iff {d₁ d₂ d₃ cBar δ k x : ℝ} :
    x ∈ charRootReSet1D d₁ d₂ d₃ cBar δ k ↔
      ∃ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ∧ z.re = x := by exact Iff.rfl

/-- Spectral abscissa $R(k) = \max_i \mathrm{Re}(\lambda_i(k))$ of the 1D dispersion relation. -/
noncomputable def maxRealRoot1D (d₁ d₂ d₃ cBar δ k : ℝ) : ℝ :=
  sSup (charRootReSet1D d₁ d₂ d₃ cBar δ k)

theorem maxRealRoot1D_def (d₁ d₂ d₃ cBar δ : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ = fun k ↦ sSup (charRootReSet1D d₁ d₂ d₃ cBar δ k) := by rfl

theorem maxRealRoot1D_apply (d₁ d₂ d₃ cBar δ k : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k = sSup (charRootReSet1D d₁ d₂ d₃ cBar δ k) := by rfl

@[simp] theorem maxRealRoot1D_neg (d₁ d₂ d₃ cBar δ k : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ (-k) = maxRealRoot1D d₁ d₂ d₃ cBar δ k := by
  simp [maxRealRoot1D_apply, charRootReSet1D_def]

/-- `charRootReSet1D` is nonempty since every real cubic has at least one real root. -/
theorem charRootReSet1D_nonempty (d₁ d₂ d₃ cBar δ k : ℝ) :
    (charRootReSet1D d₁ d₂ d₃ cBar δ k).Nonempty := by
  obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic (d₁ * k ^ 2 - d₃ + 1)
    ((d₁ + 1) * k ^ 2 - d₃) (k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ))
  refine ⟨r, (r : ℂ), ?_, Complex.ofReal_re r⟩
  change aeval (r : ℂ) (charPoly1D d₁ d₂ d₃ cBar δ k) = 0
  rw [aeval_charPoly1D]; exact_mod_cast hr

/-- `charRootReSet1D` is finite since `charPoly1D` is monic and hence nonzero over
$\mathbb{C}$. -/
theorem charRootReSet1D_finite (d₁ d₂ d₃ cBar δ k : ℝ) :
    (charRootReSet1D d₁ d₂ d₃ cBar δ k).Finite := by
  let pC : ℂ[X] := (charPoly1D d₁ d₂ d₃ cBar δ k).map (algebraMap ℝ ℂ)
  have hp0 : pC ≠ 0 := ((monic_charPoly1D d₁ d₂ d₃ cBar δ k).map (algebraMap ℝ ℂ)).ne_zero
  have hsub :
      {z : ℂ | aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0} ⊆ (pC.roots.toFinset : Set ℂ) := by
    intro z hz
    have hz0 : aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 := hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    simpa only [pC, eval_map_algebraMap] using hz0
  exact ((pC.roots.toFinset.finite_toSet).subset hsub).image Complex.re

theorem charRootReSet1D_bddAbove (d₁ d₂ d₃ cBar δ k : ℝ) :
    BddAbove (charRootReSet1D d₁ d₂ d₃ cBar δ k) := by
  exact (charRootReSet1D_finite d₁ d₂ d₃ cBar δ k).bddAbove

/-- `maxRealRoot1D` is attained by at least one complex root of `charPoly1D`. -/
theorem exists_root_re_eq_maxRealRoot1D (d₁ d₂ d₃ cBar δ k : ℝ) :
    ∃ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ∧
      z.re = maxRealRoot1D d₁ d₂ d₃ cBar δ k := by
  exact (charRootReSet1D_finite d₁ d₂ d₃ cBar δ k).isCompact.sSup_mem
    (charRootReSet1D_nonempty d₁ d₂ d₃ cBar δ k)

/-- Every complex root of `charPoly1D` has real part at most `maxRealRoot1D`. -/
theorem re_le_maxRealRoot1D {d₁ d₂ d₃ cBar δ k : ℝ} {z : ℂ}
    (hz : aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0) :
    z.re ≤ maxRealRoot1D d₁ d₂ d₃ cBar δ k := by
  exact le_csSup (charRootReSet1D_bddAbove d₁ d₂ d₃ cBar δ k) ⟨z, hz, rfl⟩

/-- Every real root of `charPoly1D` is bounded above by `maxRealRoot1D`. -/
theorem real_root_le_maxRealRoot1D {d₁ d₂ d₃ cBar δ k r : ℝ}
    (hr : (charPoly1D d₁ d₂ d₃ cBar δ k).eval r = 0) :
    r ≤ maxRealRoot1D d₁ d₂ d₃ cBar δ k := by
  simpa only [Complex.ofReal_re] using re_le_maxRealRoot1D (z := (r : ℂ)) (by
    rw [aeval_charPoly1D]; rw [eval_charPoly1D] at hr; exact_mod_cast hr)

/-- Universal upper-bound characterization of `maxRealRoot1D ≤ c`. -/
theorem maxRealRoot1D_le_iff (d₁ d₂ d₃ cBar δ k c : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k ≤ c ↔
      ∀ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 → z.re ≤ c := by
  refine ⟨fun hle z hz ↦ (re_le_maxRealRoot1D hz).trans hle, fun hall ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := exists_root_re_eq_maxRealRoot1D d₁ d₂ d₃ cBar δ k
  exact hre ▸ hall z hz

/-- Universal strict upper-bound characterization of `maxRealRoot1D < c`. -/
theorem maxRealRoot1D_lt_iff (d₁ d₂ d₃ cBar δ k c : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k < c ↔
      ∀ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 → z.re < c := by
  refine ⟨fun hlt z hz ↦ (re_le_maxRealRoot1D hz).trans_lt hlt, fun hall ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := exists_root_re_eq_maxRealRoot1D d₁ d₂ d₃ cBar δ k
  exact hre ▸ hall z hz

/-- Existential witness characterization of `c < maxRealRoot1D`. -/
theorem lt_maxRealRoot1D_iff (d₁ d₂ d₃ cBar δ k c : ℝ) :
    c < maxRealRoot1D d₁ d₂ d₃ cBar δ k ↔
      ∃ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ∧ c < z.re := by
  rw [← not_iff_not, not_lt, maxRealRoot1D_le_iff]; push Not; rfl

/-- Bridge expressing `maxRealRoot1D` directly in terms of eigenvalues (roots of the
characteristic polynomial) of `stabilityMatrix1D` at a constant steady state ($\delta \neq 0$). -/
theorem maxRealRoot1D_eq_sSup_stabilityMatrix1D {d₁ d₂ d₃ cBar ψBar δ k : ℝ} {f : ℝ → ℝ}
    (hδ : δ ≠ 0) (hst : IsConstSteadyState1D d₂ f cBar ψBar) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k =
      sSup (Complex.re ''
        {z : ℂ | (stabilityMatrix1D d₁ d₃ (f cBar) ψBar δ k).charpoly.eval z = 0}) := by
  rw [maxRealRoot1D_apply, charRootReSet1D_def, charpoly_stabilityMatrix1D hδ hst]
  congr 2; ext z; simp only [Set.mem_ofPred_eq, eval_map_algebraMap]

/-- At wavenumber $k = 0$, the complex roots of `charPoly1D` are $0$, $-1$, and $d_3$. -/
theorem aeval_charPoly1D_zero_eq_zero_iff (d₁ d₂ d₃ cBar δ : ℝ) (z : ℂ) :
    aeval z (charPoly1D d₁ d₂ d₃ cBar δ 0) = 0 ↔ z = 0 ∨ z = -1 ∨ z = (d₃ : ℂ) := by
  rw [aeval_charPoly1D]
  have hfac : z ^ 3 + ((d₁ * (0 : ℝ) ^ 2 - d₃ + 1 : ℝ) : ℂ) * z ^ 2 +
      (((d₁ + 1) * (0 : ℝ) ^ 2 - d₃ : ℝ) : ℂ) * z +
      (((0 : ℝ) ^ 2 * (d₁ * (0 : ℝ) ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) =
      z * (z + 1) * (z - (d₃ : ℂ)) := by push_cast; ring
  rw [hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc]

/-- At wavenumber $k = 0$, the spectral abscissa equals $\max(0, d_3)$. -/
@[simp] theorem maxRealRoot1D_zero (d₁ d₂ d₃ cBar δ : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ 0 = max 0 d₃ := by
  apply le_antisymm
  · rw [maxRealRoot1D_le_iff]; intro z hz
    rcases (aeval_charPoly1D_zero_eq_zero_iff d₁ d₂ d₃ cBar δ z).mp hz with rfl | rfl | rfl
    · simp
    · simp only [Complex.neg_re, Complex.one_re]; linarith [le_max_left (0 : ℝ) d₃]
    · simp
  · exact max_le (real_root_le_maxRealRoot1D (r := 0) (by rw [eval_charPoly1D]; ring))
      (real_root_le_maxRealRoot1D (r := d₃) (by rw [eval_charPoly1D]; ring))

private theorem forall_re_nonpos_of_quadratic_iff (p q : ℝ) :
    (∀ mu : ℂ, mu ^ 2 + (p : ℂ) * mu + (q : ℂ) = 0 → mu.re ≤ 0) ↔ 0 ≤ p ∧ 0 ≤ q := by
  constructor
  · intro hall
    by_cases hdisc : p ^ 2 - 4 * q < 0
    · have hpos : 0 < 4 * q - p ^ 2 := by linarith
      let s : ℝ := Real.sqrt (4 * q - p ^ 2)
      let mu : ℂ := ((-p / 2 : ℝ) : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)
      have hsq : (s : ℂ) ^ 2 = 4 * (q : ℂ) - (p : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hpos.le
      have hroot : mu ^ 2 + (p : ℂ) * mu + (q : ℂ) = 0 := by
        dsimp [mu]; push_cast; linear_combination ((s : ℂ) ^ 2 / 4) * Complex.I_sq - hsq / 4
      have hre : mu.re = -p / 2 := by simp [mu]
      exact ⟨by linarith [hall mu hroot, hre], by nlinarith [sq_nonneg p]⟩
    · push Not at hdisc
      let s : ℝ := Real.sqrt (p ^ 2 - 4 * q)
      have hs2 : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
      let r₁ : ℝ := (-p + s) / 2
      let r₂ : ℝ := (-p - s) / 2
      have hr₁ : (r₁ : ℂ) ^ 2 + (p : ℂ) * (r₁ : ℂ) + (q : ℂ) = 0 := by
        exact_mod_cast (show r₁ ^ 2 + p * r₁ + q = 0 by dsimp [r₁]; linear_combination hs2 / 4)
      have hr₂ : (r₂ : ℂ) ^ 2 + (p : ℂ) * (r₂ : ℂ) + (q : ℂ) = 0 := by
        exact_mod_cast (show r₂ ^ 2 + p * r₂ + q = 0 by dsimp [r₂]; linear_combination hs2 / 4)
      have hle₁ : r₁ ≤ 0 := by simpa only [Complex.ofReal_re] using hall (r₁ : ℂ) hr₁
      have hle₂ : r₂ ≤ 0 := by simpa only [Complex.ofReal_re] using hall (r₂ : ℂ) hr₂
      have hp : 0 ≤ p := by dsimp [r₁, r₂] at hle₁ hle₂; linarith
      have hs_le : s ≤ p := by dsimp [r₁] at hle₁; linarith
      exact ⟨hp, by nlinarith [Real.sqrt_nonneg (p ^ 2 - 4 * q), hs2]⟩
  · rintro ⟨hp, hq⟩ mu hmu
    have him : (2 * mu.re + p) * mu.im = 0 := by
      have h := congrArg Complex.im hmu
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at h; linarith
    rcases mul_eq_zero.mp him with hlin | hy0
    · linarith
    · have hre : mu.re ^ 2 + p * mu.re + q = 0 := by
        have h := congrArg Complex.re hmu
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, hy0] at h; linarith
      by_contra hpos; push Not at hpos; nlinarith

private theorem forall_re_nonpos_of_cubic_iff (a₁ a₂ a₃ : ℝ) :
    (∀ z : ℂ, z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 → z.re ≤ 0) ↔
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₃ ≤ a₁ * a₂ := by
  obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic a₁ a₂ a₃
  set s : ℝ := -r; set p : ℝ := a₁ + r; set q : ℝ := a₂ + r * (a₁ + r)
  have hrC : (r : ℂ) ^ 3 + (a₁ : ℂ) * (r : ℂ) ^ 2 + (a₂ : ℂ) * (r : ℂ) + (a₃ : ℂ) = 0 := by
    exact_mod_cast hr
  have hfac (z : ℂ) : z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) =
      (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    simpa only [p, q, Complex.ofReal_add, Complex.ofReal_mul] using
      Polynomial.cubic_factor_of_root hrC z
  have ha₁_eq : a₁ = s + p := by dsimp [s, p]; ring
  have ha₂_eq : a₂ = q + s * p := by dsimp [s, p, q]; ring
  have ha₃_eq : a₃ = s * q := by dsimp [s, q]; linear_combination hr
  have hrouth_eq : a₁ * a₂ - a₃ = p * (s ^ 2 + a₂) := by rw [ha₁_eq, ha₂_eq, ha₃_eq]; ring
  constructor
  · intro hall
    have hs : 0 ≤ s := neg_nonneg.mpr (by simpa only [Complex.ofReal_re] using hall (r : ℂ) hrC)
    obtain ⟨hp, hq⟩ := (forall_re_nonpos_of_quadratic_iff p q).mp fun mu hmu ↦
      hall mu (by rw [hfac mu, hmu, mul_zero])
    have ha₂ : 0 ≤ a₂ := by rw [ha₂_eq]; positivity
    exact ⟨by rw [ha₁_eq]; positivity, ha₂, by rw [ha₃_eq]; positivity, by
      linarith [show 0 ≤ a₁ * a₂ - a₃ by rw [hrouth_eq]; positivity]⟩
  · rintro ⟨ha₁, ha₂, ha₃, hprod⟩ z hz
    have hr_le : r ≤ 0 := by
      by_contra h; push Not at h
      linarith [hr, (by positivity : 0 < r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃)]
    have hs : 0 ≤ s := neg_nonneg.mpr hr_le
    have hpq : 0 ≤ p ∧ 0 ≤ q := by
      rcases eq_or_lt_of_le hs with hs0 | hs_pos
      · exact ⟨by linarith [ha₁_eq, hs0], by nlinarith [ha₂_eq, hs0]⟩
      · exact ⟨by nlinarith [hrouth_eq, sq_pos_of_pos hs_pos], by nlinarith [ha₃_eq]⟩
    rw [hfac z, mul_eq_zero] at hz
    rcases hz with hlin | hquad
    · simpa only [sub_eq_zero.mp hlin, Complex.ofReal_re] using hr_le
    · exact (forall_re_nonpos_of_quadratic_iff p q).mpr hpq z hquad

private theorem shifted_charPoly1D_iff (d₁ d₂ d₃ cBar δ k c : ℝ) (w : ℂ) :
    aeval (w + (c : ℂ)) (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ↔
      w ^ 3 + ((3 * c + (d₁ * k ^ 2 - d₃ + 1) : ℝ) : ℂ) * w ^ 2 +
        ((3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃) : ℝ) : ℂ) * w +
        ((c ^ 3 + (d₁ * k ^ 2 - d₃ + 1) * c ^ 2 + ((d₁ + 1) * k ^ 2 - d₃) * c +
            k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) = 0 := by
  rw [aeval_charPoly1D]
  have hid : (w + (c : ℂ)) ^ 3 + ((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) * (w + (c : ℂ)) ^ 2 +
      (((d₁ + 1) * k ^ 2 - d₃ : ℝ) : ℂ) * (w + (c : ℂ)) +
      ((k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) =
      w ^ 3 + ((3 * c + (d₁ * k ^ 2 - d₃ + 1) : ℝ) : ℂ) * w ^ 2 +
        ((3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃) : ℝ) : ℂ) * w +
        ((c ^ 3 + (d₁ * k ^ 2 - d₃ + 1) * c ^ 2 + ((d₁ + 1) * k ^ 2 - d₃) * c +
            k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) := by push_cast; ring
  rw [hid]

/-- Shifted cubic Routh–Hurwitz characterization of `maxRealRoot1D < c`. -/
theorem maxRealRoot1D_lt_iff_routhHurwitz (d₁ d₂ d₃ cBar δ k c : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k < c ↔
      0 < 3 * c + (d₁ * k ^ 2 - d₃ + 1) ∧
        0 < 3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃) ∧
        0 < (charPoly1D d₁ d₂ d₃ cBar δ k).eval c ∧
        (charPoly1D d₁ d₂ d₃ cBar δ k).eval c <
          (3 * c + (d₁ * k ^ 2 - d₃ + 1)) *
            (3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃)) := by
  rw [maxRealRoot1D_lt_iff, eval_charPoly1D, ← Polynomial.forall_re_neg_of_cubic_iff]
  refine ⟨fun hall w hw ↦ ?_, fun hall z hz ↦ ?_⟩
  · have hz := hall (w + (c : ℂ)) ((shifted_charPoly1D_iff d₁ d₂ d₃ cBar δ k c w).mpr hw)
    simp only [Complex.add_re, Complex.ofReal_re] at hz; linarith
  · have hw := hall (z - (c : ℂ)) ((shifted_charPoly1D_iff d₁ d₂ d₃ cBar δ k c (z - (c : ℂ))).mp
      ((sub_add_cancel z (c : ℂ)).symm ▸ hz))
    simp only [Complex.sub_re, Complex.ofReal_re] at hw; linarith

/-- Shifted cubic Routh–Hurwitz characterization of `maxRealRoot1D ≤ c`. -/
theorem maxRealRoot1D_le_iff_routhHurwitz (d₁ d₂ d₃ cBar δ k c : ℝ) :
    maxRealRoot1D d₁ d₂ d₃ cBar δ k ≤ c ↔
      0 ≤ 3 * c + (d₁ * k ^ 2 - d₃ + 1) ∧
        0 ≤ 3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃) ∧
        0 ≤ (charPoly1D d₁ d₂ d₃ cBar δ k).eval c ∧
        (charPoly1D d₁ d₂ d₃ cBar δ k).eval c ≤
          (3 * c + (d₁ * k ^ 2 - d₃ + 1)) *
            (3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃)) := by
  rw [maxRealRoot1D_le_iff, eval_charPoly1D, ← forall_re_nonpos_of_cubic_iff]
  refine ⟨fun hall w hw ↦ ?_, fun hall z hz ↦ ?_⟩
  · have hz := hall (w + (c : ℂ)) ((shifted_charPoly1D_iff d₁ d₂ d₃ cBar δ k c w).mpr hw)
    simp only [Complex.add_re, Complex.ofReal_re] at hz; linarith
  · have hw := hall (z - (c : ℂ)) ((shifted_charPoly1D_iff d₁ d₂ d₃ cBar δ k c (z - (c : ℂ))).mp
      ((sub_add_cancel z (c : ℂ)).symm ▸ hz))
    simp only [Complex.sub_re, Complex.ofReal_re] at hw; linarith

/-- The spectral abscissa $k \mapsto R(k)$ is continuous on $\mathbb{R}$. -/
theorem continuous_maxRealRoot1D (d₁ d₂ d₃ cBar δ : ℝ) :
    Continuous (maxRealRoot1D d₁ d₂ d₃ cBar δ) := by
  have hcA₁ (c : ℝ) : Continuous fun k : ℝ ↦ 3 * c + (d₁ * k ^ 2 - d₃ + 1) := by fun_prop
  have hcA₂ (c : ℝ) :
      Continuous fun k : ℝ ↦
        3 * c ^ 2 + 2 * (d₁ * k ^ 2 - d₃ + 1) * c + ((d₁ + 1) * k ^ 2 - d₃) := by fun_prop
  have hcA₃ (c : ℝ) : Continuous fun k : ℝ ↦ (charPoly1D d₁ d₂ d₃ cBar δ k).eval c := by
    simp only [eval_charPoly1D]; fun_prop
  have hclosed (c : ℝ) : IsClosed {k : ℝ | maxRealRoot1D d₁ d₂ d₃ cBar δ k ≤ c} := by
    simp_rw [maxRealRoot1D_le_iff_routhHurwitz]
    exact (isClosed_le continuous_const (hcA₁ c)).inter
      ((isClosed_le continuous_const (hcA₂ c)).inter
        ((isClosed_le continuous_const (hcA₃ c)).inter
          (isClosed_le (hcA₃ c) ((hcA₁ c).mul (hcA₂ c)))))
  have hopen_lt (c : ℝ) : IsOpen {k : ℝ | maxRealRoot1D d₁ d₂ d₃ cBar δ k < c} := by
    simp_rw [maxRealRoot1D_lt_iff_routhHurwitz]
    exact (isOpen_lt continuous_const (hcA₁ c)).inter
      ((isOpen_lt continuous_const (hcA₂ c)).inter
        ((isOpen_lt continuous_const (hcA₃ c)).inter
          (isOpen_lt (hcA₃ c) ((hcA₁ c).mul (hcA₂ c)))))
  rw [continuous_iff_continuousAt]
  intro k₀; rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ (hopen_lt b).mem_nhds hb⟩
  have hopen_gt : IsOpen {k : ℝ | a < maxRealRoot1D d₁ d₂ d₃ cBar δ k} := by
    convert (hclosed a).isOpen_compl using 1
    ext k; exact (@not_le ℝ _ (maxRealRoot1D d₁ d₂ d₃ cBar δ k) a).symm
  exact hopen_gt.mem_nhds ha

/-! ### High-Wavenumber Asymptotic Root Decomposition and Limit -/

private theorem charPoly1D_root_decomposition_at_k {d₁ d₂ d₃ cBar δ C M k : ℝ}
    (hd₁ : 0 < d₁) (hC_pos : 0 < C) (hC_def : C * d₁ ^ 2 = 4 * |cBar * d₂ / δ| + 1)
    (hM_ge1 : C ≤ M) (hM_ge2 : d₁ * C + (|d₃| + 3) * C + 2 ≤ M)
    (hk_ge2 : 2 ≤ k) (hk2_C : 2 * C + 1 ≤ k ^ 2) (hd1k2 : 2 * |d₃| + 4 ≤ d₁ * k ^ 2)
    (hk2_M : 2 * M + 4 ≤ k ^ 2) :
    ∃ (r : ℝ) (zPos zNeg : ℂ),
      (∀ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ↔
        z = (r : ℂ) ∨ z = zPos ∨ z = zNeg) ∧
        zNeg = starRingEnd ℂ zPos ∧ |r - (-d₁ * k ^ 2 + d₃)| ≤ M / k ^ 2 ∧
        |zPos.re - (-1 / 2)| ≤ M / k ^ 2 ∧ |zPos.im - k| ≤ M / k ∧
        maxRealRoot1D d₁ d₂ d₃ cBar δ k = zPos.re := by
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk_pos
  have hCk2_le_half : C / k ^ 2 ≤ 1 / 2 := (div_le_iff₀ hk2_pos).mpr (by linarith)
  have hQ_lb : ∀ η : ℝ, |η| ≤ 1 →
      (1 / 4 : ℝ) * d₁ ^ 2 * k ^ 4 <
        (-d₁ * k ^ 2 + d₃ + η) ^ 2 + (-d₁ * k ^ 2 + d₃ + η) + k ^ 2 := by
    intro η hη
    have hu_half : -d₁ * k ^ 2 + d₃ + η + 1 / 2 ≤ -(1 / 2 : ℝ) * d₁ * k ^ 2 := by
      linarith [(abs_le.mp hη).2, le_abs_self d₃]
    have hneg : -(1 / 2 : ℝ) * d₁ * k ^ 2 < 0 := by nlinarith
    have hsq : (1 / 4 : ℝ) * d₁ ^ 2 * k ^ 4 ≤ (-d₁ * k ^ 2 + d₃ + η + 1 / 2) ^ 2 := by nlinarith
    nlinarith
  have hC_eta : |C / k ^ 2| ≤ 1 := by rw [abs_of_pos (div_pos hC_pos hk2_pos)]; linarith
  have hC_prod : (C / k ^ 2) * ((1 / 4 : ℝ) * d₁ ^ 2 * k ^ 4) =
      (|cBar * d₂ / δ| + 1 / 4) * k ^ 2 := by
    have h1 : (C / k ^ 2) * ((1 / 4 : ℝ) * d₁ ^ 2 * k ^ 4) =
        (1 / 4) * (C * d₁ ^ 2) * k ^ 2 := by field_simp [hk2_pos.ne']
    rw [h1, hC_def]; ring
  have h_eval_neg : (charPoly1D d₁ d₂ d₃ cBar δ k).eval (-d₁ * k ^ 2 + d₃ - C / k ^ 2) < 0 := by
    have hQ := hQ_lb (-(C / k ^ 2)) (by simpa only [abs_neg] using hC_eta)
    rw [eval_charPoly1D_factored]
    have h1 : -d₁ * k ^ 2 + d₃ - C / k ^ 2 + d₁ * k ^ 2 - d₃ = -(C / k ^ 2) := by ring
    rw [h1, sub_eq_add_neg (-d₁ * k ^ 2 + d₃) (C / k ^ 2)]
    have hmul := mul_lt_mul_of_pos_left hQ (div_pos hC_pos hk2_pos)
    linarith [hC_prod, show -(|cBar * d₂ / δ| * k ^ 2) ≤ k ^ 2 * (cBar * d₂ / δ) by
      nlinarith [neg_abs_le (cBar * d₂ / δ)]]
  have h_eval_pos : 0 < (charPoly1D d₁ d₂ d₃ cBar δ k).eval (-d₁ * k ^ 2 + d₃ + C / k ^ 2) := by
    have hQ := hQ_lb (C / k ^ 2) hC_eta
    rw [eval_charPoly1D_factored]
    have h1 : -d₁ * k ^ 2 + d₃ + C / k ^ 2 + d₁ * k ^ 2 - d₃ = C / k ^ 2 := by ring
    rw [h1]
    have hmul := mul_lt_mul_of_pos_left hQ (div_pos hC_pos hk2_pos)
    linarith [hC_prod, show k ^ 2 * (cBar * d₂ / δ) ≤ |cBar * d₂ / δ| * k ^ 2 by
      nlinarith [le_abs_self (cBar * d₂ / δ)]]
  obtain ⟨r, ⟨hr_lb, hr_ub⟩, hr_eval⟩ := intermediate_value_Icc
    (by linarith [div_pos hC_pos hk2_pos] :
      -d₁ * k ^ 2 + d₃ - C / k ^ 2 ≤ -d₁ * k ^ 2 + d₃ + C / k ^ 2)
    (charPoly1D d₁ d₂ d₃ cBar δ k).continuous.continuousOn ⟨h_eval_neg.le, h_eval_pos.le⟩
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = r - (-d₁ * k ^ 2 + d₃) := ⟨_, rfl⟩
  have hη_abs : |η| ≤ C / k ^ 2 := abs_le.mpr
    ⟨by linarith [hr_lb, hη_def], by linarith [hr_ub, hη_def]⟩
  have hη_M : |η| ≤ M / k ^ 2 := hη_abs.trans (div_le_div_of_nonneg_right hM_ge1 hk2_pos.le)
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = (d₁ * k ^ 2 - d₃ + 1) + r := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = ((d₁ + 1) * k ^ 2 - d₃) + r * p := ⟨_, rfl⟩
  have hp_eq : p = 1 + η := by linear_combination hp_def - hη_def
  have hq_eq : q = k ^ 2 + η + r * η := by
    linear_combination hq_def + r * hp_def - (1 + r) * hη_def
  have hr_abs : |r| ≤ d₁ * k ^ 2 + |d₃| + 1 := by
    have hr_sum : r = (d₃ + -(d₁ * k ^ 2)) + η := by linarith [hη_def]
    have h1 : |d₃ + -(d₁ * k ^ 2)| ≤ d₁ * k ^ 2 + |d₃| := by
      calc |d₃ + -(d₁ * k ^ 2)| ≤ |d₃| + |-(d₁ * k ^ 2)| := abs_add_le _ _
        _ = d₁ * k ^ 2 + |d₃| := by rw [abs_neg, abs_of_pos (mul_pos hd₁ hk2_pos), add_comm]
    rw [hr_sum]; linarith [abs_add_le (d₃ + -(d₁ * k ^ 2)) η, show |η| ≤ 1 by linarith]
  have hq_diff : |q - p ^ 2 / 4 - k ^ 2| ≤ M := by
    have hrem : q - p ^ 2 / 4 - k ^ 2 = (1 / 2) * η - (1 / 4) * η ^ 2 + r * η - 1 / 4 := by
      rw [hp_eq, hq_eq]; ring
    have hrη : |r * η| ≤ d₁ * C + (|d₃| + 1) * C := by
      rw [abs_mul]
      have hmul := mul_le_mul hr_abs hη_abs (abs_nonneg _) (by positivity)
      have hsimp : (d₁ * k ^ 2 + |d₃| + 1) * (C / k ^ 2) = d₁ * C + (|d₃| + 1) * (C / k ^ 2) := by
        field_simp [hk2_pos.ne']; ring
      have hCk : C / k ^ 2 ≤ C := div_le_self hC_pos.le (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hCk (by positivity : (0 : ℝ) ≤ |d₃| + 1)]
    have hη_le1 : |η| ≤ 1 := hη_abs.trans (by linarith)
    have hη2 : |η ^ 2| ≤ 1 := by
      rw [abs_pow]; simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg η) hη_le1 2
    have htri : |(1 / 2 : ℝ) * η - (1 / 4) * η ^ 2 + r * η - 1 / 4| ≤
        (1 / 2) * |η| + (1 / 4) * |η ^ 2| + |r * η| + 1 / 4 := by
      have t1 := abs_sub ((1 / 2 : ℝ) * η - (1 / 4) * η ^ 2 + r * η) (1 / 4)
      have t2 := abs_add_le ((1 / 2 : ℝ) * η - (1 / 4) * η ^ 2) (r * η)
      have t3 := abs_sub ((1 / 2 : ℝ) * η) ((1 / 4) * η ^ 2)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at t1 t2 t3 ⊢; linarith
    rw [hrem]; linarith [show (|d₃| + 1) * C + 2 * C = (|d₃| + 3) * C by ring]
  have hdisc_pos : 0 < 4 * q - p ^ 2 := by
    linarith [(abs_le.mp hq_diff).1, le_trans hC_pos.le hM_ge1]
  obtain ⟨ω, hω_def⟩ : ∃ ω : ℝ, ω = Real.sqrt (4 * q - p ^ 2) / 2 := ⟨_, rfl⟩
  have hω_pos : 0 < ω := hω_def ▸ half_pos (Real.sqrt_pos.mpr hdisc_pos)
  have hω_sq : ω ^ 2 = q - p ^ 2 / 4 := by rw [hω_def, div_pow, Real.sq_sqrt hdisc_pos.le]; ring
  let zPos : ℂ := ((-p / 2 : ℝ) : ℂ) + Complex.I * (ω : ℂ)
  let zNeg : ℂ := ((-p / 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)
  have hr_cubic : r ^ 3 + (d₁ * k ^ 2 - d₃ + 1) * r ^ 2 + ((d₁ + 1) * k ^ 2 - d₃) * r +
      k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) = 0 := by
    have hr_eval' : (charPoly1D d₁ d₂ d₃ cBar δ k).eval r = 0 := hr_eval
    rwa [eval_charPoly1D] at hr_eval'
  have hrC : (r : ℂ) ^ 3 + ((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) * (r : ℂ) ^ 2 +
      (((d₁ + 1) * k ^ 2 - d₃ : ℝ) : ℂ) * (r : ℂ) +
      ((k ^ 2 * (d₁ * k ^ 2 - d₃ - cBar * d₂ / δ) : ℝ) : ℂ) = 0 := by exact_mod_cast hr_cubic
  have hquad_fac (z : ℂ) : z ^ 2 + (p : ℂ) * z + (q : ℂ) = (z - zPos) * (z - zNeg) := by
    have hωC : (ω : ℂ) ^ 2 = (q : ℂ) - (p : ℂ) ^ 2 / 4 := by exact_mod_cast hω_sq
    dsimp [zPos, zNeg]; push_cast; linear_combination (ω : ℂ) ^ 2 * Complex.I_sq - hωC
  have hall_roots (z : ℂ) :
      aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ↔ z = (r : ℂ) ∨ z = zPos ∨ z = zNeg := by
    rw [aeval_charPoly1D, Polynomial.cubic_factor_of_root hrC z]
    have hpC : ((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) + (r : ℂ) = (p : ℂ) := by
      rw [hp_def]; push_cast; ring
    have hqC : (((d₁ + 1) * k ^ 2 - d₃ : ℝ) : ℂ) +
        (r : ℂ) * (((d₁ * k ^ 2 - d₃ + 1 : ℝ) : ℂ) + (r : ℂ)) = (q : ℂ) := by
      rw [hq_def, hp_def]; push_cast; ring
    rw [hqC, hpC, hquad_fac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  have hzPos_re : zPos.re = -p / 2 := by simp [zPos]
  have hzNeg_re : zNeg.re = -p / 2 := by simp [zNeg]
  have hzPos_im : zPos.im = ω := by simp [zPos]
  have hr_lt_re : r < zPos.re := by
    have hr_ub_val : r ≤ -(1 / 2 : ℝ) * d₁ * k ^ 2 := by
      linarith [hη_def, (abs_le.mp hη_abs).2, le_abs_self d₃]
    have hzre_lb : -1 < zPos.re := by rw [hzPos_re, hp_eq]; linarith [(abs_le.mp hη_abs).1]
    linarith [abs_nonneg d₃]
  have hmax_eq : maxRealRoot1D d₁ d₂ d₃ cBar δ k = zPos.re := by
    apply le_antisymm
    · rw [maxRealRoot1D_le_iff]; intro z hz
      rcases (hall_roots z).mp hz with rfl | rfl | rfl
      · simpa only [Complex.ofReal_re] using hr_lt_re.le
      · exact le_rfl
      · rw [hzNeg_re, hzPos_re]
    · exact re_le_maxRealRoot1D ((hall_roots zPos).mpr (Or.inr (Or.inl rfl)))
  refine ⟨r, zPos, zNeg, hall_roots, ?_, hη_def ▸ hη_M, ?_, ?_, hmax_eq⟩
  · simp only [zPos, zNeg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [hzPos_re, hp_eq]
    have hrew : -(1 + η) / 2 - (-1 / 2 : ℝ) = -η / 2 := by ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg η, hη_M]
  · rw [hzPos_im, le_div_iff₀ hk_pos]
    have hdiff_sq : (ω - k) * (ω + k) = q - p ^ 2 / 4 - k ^ 2 := by linear_combination hω_sq
    have habs_prod : |ω - k| * (ω + k) = |q - p ^ 2 / 4 - k ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < ω + k), ← abs_mul, hdiff_sq]
    linarith [hq_diff, mul_le_mul_of_nonneg_left (by linarith : k ≤ ω + k) (abs_nonneg (ω - k))]

/-- Dominant-balance asymptotic root decomposition of `charPoly1D` as $k \to \infty$ for
$d_1 > 0$: there exists a constant $M > 0$ such that eventually `charPoly1D` has one real
diffusive root $r = -d_1 k^2 + d_3 + O(k^{-2})$ and two complex conjugate roots $z_\pm$ with real
part $-1/2 + O(k^{-2})$, imaginary parts $\pm k + O(k^{-1})$, and $R(k) = \mathrm{Re}(z_+)$. -/
theorem eventually_charPoly1D_root_decomposition {d₁ d₂ d₃ cBar δ : ℝ} (hd₁ : 0 < d₁) :
    ∃ M > 0, ∀ᶠ k : ℝ in atTop,
      ∃ (r : ℝ) (zPos zNeg : ℂ),
        (∀ z : ℂ, aeval z (charPoly1D d₁ d₂ d₃ cBar δ k) = 0 ↔
          z = (r : ℂ) ∨ z = zPos ∨ z = zNeg) ∧
          zNeg = starRingEnd ℂ zPos ∧
          |r - (-d₁ * k ^ 2 + d₃)| ≤ M / k ^ 2 ∧
          |zPos.re - (-1 / 2)| ≤ M / k ^ 2 ∧
          |zPos.im - k| ≤ M / k ∧
          maxRealRoot1D d₁ d₂ d₃ cBar δ k = zPos.re := by
  let C : ℝ := (4 * |cBar * d₂ / δ| + 1) / d₁ ^ 2
  have hC_pos : 0 < C := div_pos (by positivity) (sq_pos_of_pos hd₁)
  have hC_def : C * d₁ ^ 2 = 4 * |cBar * d₂ / δ| + 1 := div_mul_cancel₀ _ (sq_pos_of_pos hd₁).ne'
  let M : ℝ := max C (d₁ * C + (|d₃| + 3) * C + 2)
  refine ⟨M, lt_of_lt_of_le hC_pos (le_max_left _ _), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    Filter.eventually_ge_atTop (Real.sqrt (2 * C + 1)),
    Filter.eventually_ge_atTop (Real.sqrt ((2 * |d₃| + 4) / d₁)),
    Filter.eventually_ge_atTop (Real.sqrt (2 * M + 4))] with k hk2 hkC hkd3 hkM
  have sq_of_sqrt_le {a : ℝ} (ha : 0 ≤ a) (h : Real.sqrt a ≤ k) : a ≤ k ^ 2 := by
    simpa only [Real.mul_self_sqrt ha, ← sq] using mul_self_le_mul_self (Real.sqrt_nonneg a) h
  have hd1k2 : 2 * |d₃| + 4 ≤ d₁ * k ^ 2 := by
    linarith [(div_le_iff₀ hd₁).mp (sq_of_sqrt_le (by positivity) hkd3)]
  exact charPoly1D_root_decomposition_at_k hd₁ hC_pos hC_def (le_max_left _ _) (le_max_right _ _)
    hk2 (sq_of_sqrt_le (by positivity) hkC) hd1k2 (sq_of_sqrt_le (by positivity) hkM)

/-- High-wavenumber limit $\lim_{k \to \infty} R(k) = -1 / 2$ whenever $d_1 > 0$. -/
theorem prop1_tendsto_maxRealRoot1D {d₁ d₂ d₃ cBar δ : ℝ} (hd₁ : 0 < d₁) :
    Tendsto (maxRealRoot1D d₁ d₂ d₃ cBar δ) atTop (𝓝 (-1 / 2)) := by
  obtain ⟨M, hM_pos, hdecomp⟩ := eventually_charPoly1D_root_decomposition (d₂ := d₂) (d₃ := d₃)
    (cBar := cBar) (δ := δ) hd₁
  have hbound : ∀ᶠ k : ℝ in atTop, |maxRealRoot1D d₁ d₂ d₃ cBar δ k - (-1 / 2)| ≤ M / k ^ 2 := by
    filter_upwards [hdecomp] with k ⟨_, zPos, _, _, _, _, hre, _, hmax⟩
    exact hmax ▸ hre
  have htend_zero : Tendsto (fun k : ℝ ↦ M / k ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := M)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound, (Metric.tendsto_nhds.mp htend_zero) ε hε] with k hk hM
  rw [Real.dist_eq] at hM ⊢
  rw [sub_zero, abs_of_nonneg (div_nonneg hM_pos.le (sq_nonneg k))] at hM
  exact lt_of_le_of_lt hk hM

/-- Matrix-level high-wavenumber limit: at any constant 1D steady state with $\delta \neq 0$, the
maximal real part of the eigenvalues of `stabilityMatrix1D` converges to $-1 / 2$ as
$k \to \infty$ when $d_1 > 0$. -/
theorem prop1_tendsto_stabilityMatrix1D {d₁ d₂ d₃ cBar ψBar δ : ℝ} {f : ℝ → ℝ}
    (hd₁ : 0 < d₁) (hδ : δ ≠ 0) (hst : IsConstSteadyState1D d₂ f cBar ψBar) :
    Tendsto
      (fun k : ℝ ↦ sSup (Complex.re ''
        {z : ℂ | (stabilityMatrix1D d₁ d₃ (f cBar) ψBar δ k).charpoly.eval z = 0}))
      atTop (𝓝 (-1 / 2)) := by
  simpa only [← maxRealRoot1D_eq_sSup_stabilityMatrix1D hδ hst] using
    prop1_tendsto_maxRealRoot1D (d₂ := d₂) (d₃ := d₃) (cBar := cBar) (δ := δ) hd₁

end Papers.arxiv_2009_03221
