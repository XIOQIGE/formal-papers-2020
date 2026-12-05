module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houwang Tu, Yongxian Wang, Qiang Lan, Wei
   Liu, Wenbin Xiao, Shuqing Ma, "A Chebyshev-Tau spectral method for normal modes of underwater
   sound propagation with a layered marine environment", arXiv:2010.06228 (v1),
   https://arxiv.org/abs/2010.06228, DOI: https://doi.org/10.1016/j.jsv.2020.115784. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.LobattoTransform
public import PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.SpectralMatrices
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Chebyshev Spectral Calculus, Gauss--Lobatto Transforms, and Quadrature

This module formalizes Section 3.1 of Tu et al. (`arXiv:2010.06228v1`), linking the paper's
Chebyshev trial basis, continuous weighted orthogonality, discrete Gauss--Lobatto forward and
inverse transforms, spectral differentiation matrix $\mathbf{D}$, product convolution matrix
$\mathbf{C}_v$, and Clenshaw--Curtis definite integral formula to canonical `TauCeti` and
`PaperLib` Chebyshev operators.

## Main declarations

* `Papers.arxiv_2010_06228.chebyshevTrialFun`,
  `Papers.arxiv_2010_06228.chebyshevTrialFun_eq_cos_arccos`: first-kind Chebyshev trial
  functions $T_k(x) = \cos(k \cos^{-1}(x))$ on $[-1, 1]$ (`Eq. (13)`).
* `Papers.arxiv_2010_06228.chebyshevNormConst`,
  `Papers.arxiv_2010_06228.continuousChebyshevCoeff`,
  `Papers.arxiv_2010_06228.continuousChebyshevCoeff_sum`: continuous forward Chebyshev transform
  with normalization $c_0 = 2$, $c_k = 1$ ($k > 0$) and exact coefficient extraction
  (`Eqs. (14)-(15)`).
* `Papers.arxiv_2010_06228.gaussLobattoNode`,
  `Papers.arxiv_2010_06228.gaussLobattoWeight`,
  `Papers.arxiv_2010_06228.gaussLobattoNorm`,
  `Papers.arxiv_2010_06228.forwardChebyshevTransform`,
  `Papers.arxiv_2010_06228.inverseChebyshevTransform`,
  `Papers.arxiv_2010_06228.forward_inverse_chebyshev_transform`,
  `Papers.arxiv_2010_06228.inverse_forward_chebyshev_transform`: Gauss--Lobatto nodes
  $x_j = \cos(j\pi/N)$, quadrature weights $\omega_j$, normalization constants $d_k$, discrete
  transforms, and exact round-trip recovery (`Eqs. (16)-(18)`).
* `Papers.arxiv_2010_06228.diffMatrix`,
  `Papers.arxiv_2010_06228.deriv_inverseChebyshevTransform_eq`: Chebyshev differentiation matrix
  $\mathbf{D}$ and exact spectral derivative identity (`Eqs. (19)-(21)`).
* `Papers.arxiv_2010_06228.productMatrix`,
  `Papers.arxiv_2010_06228.inverseChebyshevTransform_mul_eq_productMatrix`: Chebyshev product
  convolution matrix $\mathbf{C}_v$ and exact polynomial product identity (`Eqs. (22)-(23)`).
* `Papers.arxiv_2010_06228.chebyshevDefiniteIntegral`,
  `Papers.arxiv_2010_06228.integral_inverseChebyshevTransform_eq`: Clenshaw--Curtis definite
  integral formula $\int_{-1}^1 u(x)\,\mathrm{d}x = -2 \sum_{n \text{ even}} \hat{u}_n / (n^2 - 1)$
  (`Eq. (24)`).

## Source correspondence

`main.tex` (`arXiv:2010.06228v1`, Section 3.1):
* Chebyshev trial functions (`Eq. (13)`): `chebyshevTrialFun`,
  `chebyshevTrialFun_eq_cos_arccos`.
* Continuous Chebyshev expansion and forward transform (`Eq. (14)`, `Eq. (15)`):
  `chebyshevNormConst`, `continuousChebyshevCoeff`, `continuousChebyshevCoeff_sum`.
* Gauss--Lobatto nodes and discrete forward/inverse transforms (`Eqs. (16)-(18)`):
  `gaussLobattoNode`, `gaussLobattoWeight`, `gaussLobattoNorm`, `forwardChebyshevTransform`,
  `inverseChebyshevTransform`, `forward_inverse_chebyshev_transform`,
  `inverse_forward_chebyshev_transform`.
* Spectral differentiation matrix (`Eqs. (19)-(21)`):
  `diffMatrix`, `deriv_inverseChebyshevTransform_eq`.
* Spectral product convolution matrix (`Eqs. (22)-(23)`):
  `productMatrix`, `inverseChebyshevTransform_mul_eq_productMatrix`.
* Chebyshev definite integral formula (`Eq. (24)`):
  `chebyshevDefiniteIntegral`, `integral_inverseChebyshevTransform_eq`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2010_06228

open Polynomial.Chebyshev
open PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Chebyshev Trial Functions and Continuous Orthogonality -/

/-- The `k`-th Chebyshev trial function $T_k(x)$ (`Eq. (13)`). -/
noncomputable def chebyshevTrialFun (k : ℕ) (x : ℝ) : ℝ :=
  (T ℝ k).eval x

theorem chebyshevTrialFun_def (k : ℕ) (x : ℝ) :
    chebyshevTrialFun k x = (T ℝ k).eval x := by
  rfl

/-- Trigonometric characterization $T_k(x) = \cos(k \cos^{-1}(x))$ for $x \in [-1, 1]$
(`Eq. (13)`). -/
theorem chebyshevTrialFun_eq_cos_arccos (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chebyshevTrialFun k x = Real.cos ((k : ℝ) * Real.arccos x) := by
  rw [chebyshevTrialFun_def]
  conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
  simp [T_real_cos]

/-- Continuous Chebyshev normalization constant $c_k$: $c_0 = 2$ and $c_k = 1$ for $k > 0$
(`Eq. (15)`). -/
def chebyshevNormConst (k : ℕ) : ℝ :=
  if k = 0 then 2 else 1

@[simp]
theorem chebyshevNormConst_zero : chebyshevNormConst 0 = 2 := by
  rfl

@[simp]
theorem chebyshevNormConst_of_ne_zero {k : ℕ} (hk : k ≠ 0) : chebyshevNormConst k = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- Continuous forward Chebyshev transform $\hat{u}_k = \frac{2}{\pi c_k}
\int_{-1}^1 \frac{u(x) T_k(x)}{\sqrt{1 - x^2}}\,\mathrm{d}x$ (`Eq. (15)`). -/
noncomputable def continuousChebyshevCoeff (u : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / (Real.pi * chebyshevNormConst k)) *
    ∫ x, u x * chebyshevTrialFun k x ∂measureT

theorem continuousChebyshevCoeff_def (u : ℝ → ℝ) (k : ℕ) :
    continuousChebyshevCoeff u k =
      (2 / (Real.pi * chebyshevNormConst k)) *
        ∫ x, u x * chebyshevTrialFun k x ∂measureT := by
  rfl

/-- Exact continuous coefficient recovery for finite Chebyshev expansions
$u(x) = \sum_{j=0}^N \hat{u}_j T_j(x)$ (`Eqs. (14)-(15)`). -/
theorem continuousChebyshevCoeff_sum (N : ℕ) (c : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    continuousChebyshevCoeff (fun x ↦ ∑ j : Fin (N + 1), c j * chebyshevTrialFun j.1 x) k.1 =
      c k := by
  have hint :
      ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        MeasureTheory.Integrable
          (fun x ↦ c j * ((T ℝ j.1).eval x * (T ℝ k.1).eval x)) measureT := by
    intro j _
    exact integrable_measureT (by fun_prop)
  have hfun :
      (fun x ↦ (∑ j : Fin (N + 1), c j * chebyshevTrialFun j.1 x) * chebyshevTrialFun k.1 x) =
        fun x ↦ ∑ j : Fin (N + 1), c j * ((T ℝ j.1).eval x * (T ℝ k.1).eval x) := by
    ext x
    simp only [chebyshevTrialFun_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [continuousChebyshevCoeff_def, hfun, MeasureTheory.integral_finsetSum _ hint]
  have hterm :
      ∀ j : Fin (N + 1),
        (∫ x, c j * ((T ℝ j.1).eval x * (T ℝ k.1).eval x) ∂measureT) =
          if j = k then c k * TauCeti.chebyshevTNormSq k.1 else 0 := by
    intro j
    rw [MeasureTheory.integral_const_mul,
      TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      simp [hjk, hval]
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · rw [hk0, chebyshevNormConst_zero, TauCeti.chebyshevTNormSq_zero]
      field_simp [Real.pi_ne_zero]
    · have hkne : k.1 ≠ 0 := hkpos.ne'
      rw [chebyshevNormConst_of_ne_zero hkne, TauCeti.chebyshevTNormSq_of_ne_zero hkne]
      field_simp [Real.pi_ne_zero]
  · intro j _ hjk
    simp [hjk]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-! ### Section 2: Gauss--Lobatto Nodes, Weights, and Discrete Chebyshev Transforms -/

/-- Gauss--Lobatto collocation nodes $x_j = \cos(j\pi / N)$ for $j = 0, \dots, N$ (`Eq. (16)`). -/
noncomputable def gaussLobattoNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  clenshawCurtisNode N j

theorem gaussLobattoNode_def (N : ℕ) (j : Fin (N + 1)) :
    gaussLobattoNode N j = Real.cos ((j.1 : ℝ) * Real.pi / N) :=
  clenshawCurtisNode_def N j

theorem gaussLobattoNode_mem_Icc (N : ℕ) (j : Fin (N + 1)) :
    gaussLobattoNode N j ∈ Set.Icc (-1 : ℝ) 1 :=
  clenshawCurtisNode_mem_Icc N j

/-- Gauss--Lobatto quadrature weights $\omega_j$: $\pi/(2N)$ at endpoints $j = 0, N$ and $\pi/N$
at interior nodes (`Eq. (17)`). -/
noncomputable def gaussLobattoWeight (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  lobattoQuadWeight N j

theorem gaussLobattoWeight_def (N : ℕ) (j : Fin (N + 1)) :
    gaussLobattoWeight N j =
      if j.1 = 0 ∨ j.1 = N then Real.pi / (2 * N) else Real.pi / N :=
  lobattoQuadWeight_def N j

/-- Discrete Chebyshev normalization constants $d_k$: $\pi$ at $k = 0, N$ and $\pi/2$ for
$0 < k < N$ (`Eq. (17)`). -/
noncomputable def gaussLobattoNorm (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  lobattoDiscreteNorm N k

theorem gaussLobattoNorm_def (N : ℕ) (k : Fin (N + 1)) :
    gaussLobattoNorm N k = if k.1 = 0 ∨ k.1 = N then Real.pi else Real.pi / 2 :=
  lobattoDiscreteNorm_def N k

/-- Discrete forward Chebyshev transform $\hat{u}_k = \frac{1}{d_k}\sum_{j=0}^N
u(x_j) T_k(x_j) \omega_j$ (`Eq. (17)`). -/
noncomputable def forwardChebyshevTransform (N : ℕ) (u : ℝ → ℝ) (k : Fin (N + 1)) : ℝ :=
  discreteChebyshevCoeff N u k

theorem forwardChebyshevTransform_def (N : ℕ) (u : ℝ → ℝ) (k : Fin (N + 1)) :
    forwardChebyshevTransform N u k =
      (gaussLobattoNorm N k)⁻¹ *
        ∑ j : Fin (N + 1),
          u (gaussLobattoNode N j) * chebyshevTrialFun k.1 (gaussLobattoNode N j) *
            gaussLobattoWeight N j :=
  discreteChebyshevCoeff_def N u k

/-- Discrete inverse Chebyshev transform $u(x) = \sum_{k=0}^N \hat{u}_k T_k(x)$ (`Eq. (18)`). -/
noncomputable def inverseChebyshevTransform (N : ℕ) (c : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), c k * chebyshevTrialFun k.1 x

theorem inverseChebyshevTransform_def (N : ℕ) (c : Fin (N + 1) → ℝ) (x : ℝ) :
    inverseChebyshevTransform N c x = ∑ k : Fin (N + 1), c k * chebyshevTrialFun k.1 x := by
  rfl

theorem inverseChebyshevTransform_eq_eval_discreteChebyshevPoly
    (N : ℕ) (c : Fin (N + 1) → ℝ) (x : ℝ) :
    inverseChebyshevTransform N c x = (discreteChebyshevPoly N c).eval x := by
  rw [inverseChebyshevTransform_def, eval_discreteChebyshevPoly]
  rfl

/-- Round-trip recovery of Chebyshev spectral coefficients under the discrete forward-inverse
transform pair for $N \ge 1$ (`Eqs. (17)-(18)`). -/
theorem forward_inverse_chebyshev_transform {N : ℕ} (hN : 1 ≤ N) (c : Fin (N + 1) → ℝ) :
    forwardChebyshevTransform N (inverseChebyshevTransform N c) = c := by
  have hfun :
      inverseChebyshevTransform N c = fun x ↦ (discreteChebyshevPoly N c).eval x := by
    ext x
    exact inverseChebyshevTransform_eq_eval_discreteChebyshevPoly N c x
  change discreteChebyshevCoeff N (inverseChebyshevTransform N c) = c
  rw [hfun]
  exact discreteChebyshevCoeff_discreteChebyshevPoly hN c

/-- Nodal interpolation exactness at every Gauss--Lobatto collocation point $x_j$ for $N \ge 1$
(`Eqs. (17)-(18)`). -/
theorem inverse_forward_chebyshev_transform {N : ℕ} (hN : 1 ≤ N) (u : ℝ → ℝ) (j : Fin (N + 1)) :
    inverseChebyshevTransform N (forwardChebyshevTransform N u) (gaussLobattoNode N j) =
      u (gaussLobattoNode N j) := by
  rw [inverseChebyshevTransform_eq_eval_discreteChebyshevPoly]
  change (discreteChebyshevPoly N (discreteChebyshevCoeff N u)).eval (clenshawCurtisNode N j) =
    u (clenshawCurtisNode N j)
  rw [← discreteChebyshevInterp_def]
  exact eval_discreteChebyshevInterp_clenshawCurtisNode hN u j

/-! ### Section 3: Spectral Differentiation Matrix, Product Matrix, and Definite Integral -/

/-- The `(N + 1) × (N + 1)` Chebyshev spectral differentiation matrix $\mathbf{D}$
(`Eqs. (20)-(21)`). -/
def diffMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  chebyshevDiffMatrix ℝ N

theorem diffMatrix_def (N : ℕ) :
    diffMatrix N = chebyshevDiffMatrix ℝ N := by
  rfl

/-- Entrywise representation of $\mathbf{D}$ using the paper's normalization factor $2 / c_k$:
$D_{k,j} = (2 / c_k) j$ when $k < j$ and $j + k$ is odd, and $0$ otherwise (`Eq. (20)`). -/
theorem diffMatrix_apply_eq_normConst (N : ℕ) (k j : Fin (N + 1)) :
    diffMatrix N k j =
      if k.1 < j.1 ∧ Odd (j.1 + k.1) then
        (2 / chebyshevNormConst k.1) * (j.1 : ℝ)
      else 0 := by
  rw [diffMatrix_def, chebyshevDiffMatrix_apply]
  split_ifs with hcond hk0
  · rw [hk0, chebyshevNormConst_zero]
    ring
  · rw [chebyshevNormConst_of_ne_zero hk0]
    ring
  · rfl

/-- Exact spectral differentiation identity: the derivative of a finite Chebyshev expansion
$u(x) = \sum_{k=0}^N \hat{u}_k T_k(x)$ has Chebyshev coefficients $\mathbf{D}\hat{\mathbf{u}}$
(`Eqs. (19)-(21)`). -/
theorem deriv_inverseChebyshevTransform_eq (N : ℕ) (c : Fin (N + 1) → ℝ) (x : ℝ) :
    deriv (inverseChebyshevTransform N c) x =
      inverseChebyshevTransform N (diffMatrix N *ᵥ c) x := by
  have hfun :
      inverseChebyshevTransform N c =
        fun y : ℝ ↦ ∑ k : Fin (N + 1), c k * (T ℝ k.1).eval y := by
    ext y
    rfl
  have hhas :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin (N + 1), c k * (T ℝ k.1).eval y)
        (∑ k : Fin (N + 1), c k * (T ℝ k.1).derivative.eval x) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (Polynomial.hasDerivAt (T ℝ k.1) x).const_mul (c k)
  have hpoly_deriv :
      (∑ k : Fin (N + 1), c k * (T ℝ k.1).derivative.eval x) =
        (∑ j : Fin (N + 1), Polynomial.C (c j) * T ℝ j.1).derivative.eval x := by
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hfun, hhas.deriv, hpoly_deriv, eval_derivative_sum_chebyshevT ℝ N c x,
    inverseChebyshevTransform_def, diffMatrix_def]
  rfl

/-- The `(N + 1) × (N + 1)` Chebyshev product convolution matrix $\mathbf{C}_v$
(`Eqs. (22)-(23)`). -/
noncomputable def productMatrix (N : ℕ) (v : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  chebyshevMulMatrix ℝ N v

theorem productMatrix_def (N : ℕ) (v : Fin (N + 1) → ℝ) :
    productMatrix N v = chebyshevMulMatrix ℝ N v := by
  rfl

/-- Exact spectral product theorem: when $\hat{\mathbf{u}}$ has degree $\le M$, $\hat{\mathbf{v}}$
has degree $\le K$, and $M + K \le N$, the pointwise product $u(x) v(x)$ is represented without
truncation error by $\mathbf{C}_v \hat{\mathbf{u}}$ (`Eqs. (22)-(23)`). -/
theorem inverseChebyshevTransform_mul_eq_productMatrix {N M K : ℕ} (hMK : M + K ≤ N)
    {u v : Fin (N + 1) → ℝ}
    (hu : ∀ m : Fin (N + 1), M < m.1 → u m = 0)
    (hv : ∀ n : Fin (N + 1), K < n.1 → v n = 0) (x : ℝ) :
    inverseChebyshevTransform N u x * inverseChebyshevTransform N v x =
      inverseChebyshevTransform N (productMatrix N v *ᵥ u) x := by
  have hpoly := congrArg (Polynomial.eval x)
    (mul_sum_chebyshevT_eq_of_support_le ℝ hMK hu hv)
  simpa only [inverseChebyshevTransform_def, chebyshevTrialFun_def, productMatrix_def,
    Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C] using hpoly

/-- Clenshaw--Curtis Chebyshev definite integral functional
$-2 \sum_{n=0,\,n\text{ even}}^N \hat{u}_n / (n^2 - 1)$ (`Eq. (24)`). -/
noncomputable def chebyshevDefiniteIntegral (N : ℕ) (c : Fin (N + 1) → ℝ) : ℝ :=
  -2 * ∑ k : Fin (N + 1), if Even k.1 then c k / ((k.1 : ℝ) ^ 2 - 1) else 0

theorem chebyshevDefiniteIntegral_def (N : ℕ) (c : Fin (N + 1) → ℝ) :
    chebyshevDefiniteIntegral N c =
      -2 * ∑ k : Fin (N + 1), if Even k.1 then c k / ((k.1 : ℝ) ^ 2 - 1) else 0 := by
  rfl

/-- Exact definite integral identity on $[-1, 1]$ for a finite Chebyshev expansion:
$\int_{-1}^1 u(x)\,\mathrm{d}x = -2 \sum_{n=0,\,n\text{ even}}^N \hat{u}_n / (n^2 - 1)$
(`Eq. (24)`). -/
theorem integral_inverseChebyshevTransform_eq (N : ℕ) (c : Fin (N + 1) → ℝ) :
    ∫ x in (-1 : ℝ)..1, inverseChebyshevTransform N c x =
      chebyshevDefiniteIntegral N c := by
  have hfun :
      inverseChebyshevTransform N c =
        fun x : ℝ ↦ ∑ k : Fin (N + 1), c k * chebyshevTrialFun k.1 x := by
    ext x
    rfl
  have hint :
      ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))),
        IntervalIntegrable (fun x ↦ c k * chebyshevTrialFun k.1 x) MeasureTheory.volume (-1) 1 := by
    intro k _
    have hcont : Continuous (fun x : ℝ ↦ c k * chebyshevTrialFun k.1 x) := by
      unfold chebyshevTrialFun
      fun_prop
    exact hcont.intervalIntegrable (-1) 1
  rw [hfun, intervalIntegral.integral_finsetSum hint,
    chebyshevDefiniteIntegral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  simp_rw [chebyshevTrialFun_def]
  split_ifs with heven
  · obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp heven
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hk0 : k.1 = 0 := by omega
      rw [hk0, Nat.cast_zero, integral_eval_T_zero]
      ring
    · have hkm : (k.1 : ℤ) = 2 * (m : ℤ) := by omega
      have hkR : (k.1 : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
      rw [hkm, integral_eval_T_even hmpos, hkR]
      ring
  · rw [mul_zero]
    have hodd : Odd k.1 := Nat.not_even_iff_odd.mp heven
    obtain ⟨m, hm⟩ := hodd
    have hkm : (k.1 : ℤ) = 2 * (m : ℤ) + 1 := by omega
    rw [hkm, integral_eval_T_odd m, mul_zero]

end Papers.arxiv_2010_06228

end
