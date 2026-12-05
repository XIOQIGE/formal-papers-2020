module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqiang Zhang, Liming Ling, Zhenya Yan,
   Vladimir V. Konotop, "Parity-time-symmetric vector rational rogue wave solutions in any
   n-component nonlinear Schr\"odinger models", arXiv:2012.15538 (v1),
   https://arxiv.org/abs/2012.15538, DOI: https://doi.org/10.1063/5.0048922. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15538.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Spectral Algebra and Maximal-Multiplicity Eigenvalues for $n$-NLS

Formalizes the continuous-wave (CW) background verification, Galilean and scaling invariance of
the $n$-component focusing nonlinear Schr\"odinger ($n$-NLS) system, the Schur-complement
determinant formula relating $\det(\mathbf{H} - (\mathrm{i}\chi - \lambda_0)\mathbb{I}_{n+1})$
to the characteristic rational function $P(\chi)$, the iterated derivative identity for
$P^{(s)}(\chi)$, the roots-of-unity vanishing $P(1) = P^{(1)}(1) = \cdots = P^{(n)}(1) = 0$ at
the maximal-multiplicity parameters $a_j = \csc\theta_j$, $k_j = \cot\theta_j$,
$\lambda_0 = \frac{\mathrm{i}}{2}(n+1)$, and the Jordan chain, basis property, and nilpotency
$\mathbf{B}^{n+1} = \mathbf{0}$ of the shifted spectral matrix $\mathbf{B}$.

## Main declarations

- `Papers.arxiv_2012_15538.cwBackground_isNLSSolution`: every CW background solves $n$-NLS.
- `Papers.arxiv_2012_15538.isNLSSolution_galilean_scaling`: Galilean boost and scaling invariance.
- `Papers.arxiv_2012_15538.det_laxH_sub_eq_charRational`: characteristic determinant identity.
- `Papers.arxiv_2012_15538.hasDerivAt_charRational`,
  `Papers.arxiv_2012_15538.hasDerivAt_charRationalDeriv`: derivatives of $P(\chi)$ and
  $P^{(s)}(\chi)$.
- `Papers.arxiv_2012_15538.sum_exp_thetaParam_eq_neg_one`,
  `Papers.arxiv_2012_15538.charRational_one_eq_zero`,
  `Papers.arxiv_2012_15538.charRationalDeriv_one_eq_zero`: maximal root multiplicity at
  $\chi_0 = 1$.
- `Papers.arxiv_2012_15538.matrixB_mulVec_genEigenvector_zero`,
  `Papers.arxiv_2012_15538.matrixB_mulVec_genEigenvector_succ`,
  `Papers.arxiv_2012_15538.genEigenvector_linearIndependent`,
  `Papers.arxiv_2012_15538.genEigenvector_span_eq_top`,
  `Papers.arxiv_2012_15538.matrixB_pow_succ_eq_zero`: Jordan chain, completeness, and
  nilpotency $\mathbf{B}^{n+1} = \mathbf{0}$.

## Source correspondence

- Source: `v48.tex` (`arXiv:2012.15538v1`), lines 117–189.
- Eq.: `cwBackground_isNLSSolution`, `isNLSSolution_galilean_scaling`.
- Eqs.,: `det_laxH_sub_eq_charRational`,
  `hasDerivAt_charRational`, `hasDerivAt_charRationalDeriv`.
- Eq.: `sin_thetaParam_pos`, `ampParam_pos`,
  `ampParam_sq_sub_waveNumParam_sq`, `complex_I_add_waveNumParam`,
  `sum_exp_thetaParam_eq_neg_one`, `sum_cot_thetaParam_eq_zero`, `sum_sin_sq_thetaParam`,
  `sum_sin_pow_four_thetaParam`, `charRational_one_eq_zero`, `charRationalDeriv_one_eq_zero`.
- Eq. & lines 180–184: `laxH_sub_eq_matrixB`,
  `matrixB_mulVec_genEigenvector_zero`, `matrixB_mulVec_genEigenvector_succ`,
  `matrixB_pow_mulVec_genEigenvector`, `genEigenvector_linearIndependent`,
  `genEigenvector_span_eq_top`, `matrixB_pow_succ_eq_zero`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

/-! ### CW Background and Galilean/Scaling Invariance -/

private lemma hasDerivAt_cexp_phase (α β γ : ℝ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((α * s + β : ℝ) : ℂ)) * (γ : ℂ))
      (Complex.I * (α : ℂ) *
        (Complex.exp (Complex.I * ((α * u + β : ℝ) : ℂ)) * (γ : ℂ))) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ α * s + β) α u := by
    simpa using ((hasDerivAt_id u).const_mul α).add_const β
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((α * s + β : ℝ) : ℂ))
      (Complex.I * (α : ℂ)) u := by
    simpa using (h1.ofReal_comp).const_mul Complex.I
  have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((α * s + β : ℝ) : ℂ)) * (γ : ℂ))
      (Complex.exp (Complex.I * ((α * u + β : ℝ) : ℂ)) * (Complex.I * (α : ℂ)) * (γ : ℂ)) u :=
    ((Complex.hasDerivAt_exp _).comp u h2).mul_const (γ : ℂ)
  exact h3.congr_deriv (by ring)

private lemma hasDerivAt_cwBackground_t {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) (x t : ℝ) :
    HasDerivAt (fun τ ↦ cwBackground a k j x τ)
      (-Complex.I * (cwFrequency a k j : ℂ) * cwBackground a k j x t) t := by
  have h := hasDerivAt_cexp_phase (-cwFrequency a k j) (k j * x) (a j) t
  have hfun : (fun τ ↦ cwBackground a k j x τ) =
      (fun τ ↦ Complex.exp (Complex.I *
        ((-cwFrequency a k j * τ + k j * x : ℝ) : ℂ)) * (a j : ℂ)) := by
    ext τ
    rw [cwBackground_def, cwPhase_def,
      show k j * x - cwFrequency a k j * τ = -cwFrequency a k j * τ + k j * x by ring, mul_comm]
  rw [hfun]
  convert h using 1
  rw [cwBackground_def, cwPhase_def,
    show k j * x - cwFrequency a k j * t = -cwFrequency a k j * t + k j * x by ring]
  push_cast
  ring

private lemma hasDerivAt_cwBackground_x {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ cwBackground a k j ξ t)
      (Complex.I * (k j : ℂ) * cwBackground a k j x t) x := by
  have h := hasDerivAt_cexp_phase (k j) (-cwFrequency a k j * t) (a j) x
  have hfun : (fun ξ ↦ cwBackground a k j ξ t) =
      (fun ξ ↦ Complex.exp (Complex.I *
        ((k j * ξ + -cwFrequency a k j * t : ℝ) : ℂ)) * (a j : ℂ)) := by
    ext ξ
    rw [cwBackground_def, cwPhase_def,
      show k j * ξ - cwFrequency a k j * t = k j * ξ + -cwFrequency a k j * t by ring, mul_comm]
  rw [hfun]
  convert h using 1
  rw [cwBackground_def, cwPhase_def,
    show k j * x - cwFrequency a k j * t = k j * x + -cwFrequency a k j * t by ring]
  ring

private lemma normSq_exp_I_ofReal (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

public section

/-- Every constant-amplitude continuous-wave (CW) plane-wave background
$q_{0j}(x,t) = a_j \mathrm{e}^{\mathrm{i}(k_j x - \omega_j t)}$ with
$\omega_j = \frac{1}{2}k_j^2 - |\mathbf{a}|^2$ is a classical solution of the $n$-component
focusing NLS system. -/
theorem cwBackground_isNLSSolution {n : ℕ} (a k : Fin n → ℝ) :
    isNLSSolution n (cwBackground a k) := by
  rw [isNLSSolution_def]
  have hderiv1 : ∀ j x t, deriv (fun ζ ↦ cwBackground a k j ζ t) x =
      Complex.I * (k j : ℂ) * cwBackground a k j x t :=
    fun j x t ↦ (hasDerivAt_cwBackground_x a k j x t).deriv
  have hderiv2 : ∀ j x t,
      HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ cwBackground a k j ζ t) ξ)
        (-(k j : ℂ) ^ 2 * cwBackground a k j x t) x := by
    intro j x t
    have hfun : (fun ξ ↦ deriv (fun ζ ↦ cwBackground a k j ζ t) ξ) =
        (fun ξ ↦ Complex.I * (k j : ℂ) * cwBackground a k j ξ t) :=
      funext fun ξ ↦ hderiv1 j ξ t
    rw [hfun]
    refine ((hasDerivAt_cwBackground_x a k j x t).const_mul
      (Complex.I * (k j : ℂ))).congr_deriv ?_
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (k j : ℂ) ^ 2 * cwBackground a k j x t * hI2
  refine ⟨fun j x t ↦ (hasDerivAt_cwBackground_t a k j x t).differentiableAt,
    fun j x t ↦ (hasDerivAt_cwBackground_x a k j x t).differentiableAt,
    fun j x t ↦ (hderiv2 j x t).differentiableAt, ?_⟩
  intro j x t
  have hnorm : vecNormSq (fun m ↦ cwBackground a k m x t) = ∑ m : Fin n, (a m) ^ 2 := by
    rw [vecNormSq_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [cwBackground_def, map_mul, Complex.normSq_ofReal, normSq_exp_I_ofReal, mul_one, sq]
  rw [(hasDerivAt_cwBackground_t a k j x t).deriv, (hderiv2 j x t).deriv, hnorm,
    cwFrequency_def]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    Complex.I * (-Complex.I * (((k j : ℂ) ^ 2 / 2 - ∑ m : Fin n, (a m : ℂ) ^ 2)) *
        cwBackground a k j x t) +
      (1 / 2 : ℂ) * (-(k j : ℂ) ^ 2 * cwBackground a k j x t) +
      (∑ m : Fin n, (a m : ℂ) ^ 2) * cwBackground a k j x t
      = (-(Complex.I * Complex.I) * ((k j : ℂ) ^ 2 / 2 - ∑ m : Fin n, (a m : ℂ) ^ 2) -
          (1 / 2 : ℂ) * (k j : ℂ) ^ 2 + ∑ m : Fin n, (a m : ℂ) ^ 2) *
          cwBackground a k j x t := by ring
    _ = 0 := by rw [hI2]; ring

/-- Galilean boost and scaling invariance of the $n$-component focusing NLS system: if
$\mathbf{q}(x,t)$ is a jointly differentiable classical solution of $n$-NLS, then for any
$c, v \in \mathbb{R}$,
$\tilde{q}_j(x,t) = c\, q_j(c(x - vt), c^2 t)\, \mathrm{e}^{\mathrm{i}(vx - \frac{1}{2}v^2 t)}$
also solves $n$-NLS. -/
theorem isNLSSolution_galilean_scaling {n : ℕ} {q : Fin n → ℝ → ℝ → ℂ}
    (hq : isNLSSolution n q) (hq_diff : ∀ j, Differentiable ℝ (Function.uncurry (q j)))
    (c v : ℝ) :
    isNLSSolution n (fun j x t ↦
      (c : ℂ) * q j (c * (x - v * t)) (c ^ 2 * t) *
        Complex.exp (Complex.I * ((v * x - v ^ 2 * t / 2 : ℝ) : ℂ))) := by
  rw [isNLSSolution_def] at hq ⊢
  rcases hq with ⟨hqt, hqx, hqxx, hpde⟩
  let X : ℝ → ℝ → ℝ := fun x t ↦ c * (x - v * t)
  let T : ℝ → ℝ := fun t ↦ c ^ 2 * t
  let E : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (Complex.I * ((v * x - v ^ 2 * t / 2 : ℝ) : ℂ))
  let qx : Fin n → ℝ → ℝ → ℂ := fun j u s ↦ deriv (fun ζ ↦ q j ζ s) u
  let qxx : Fin n → ℝ → ℝ → ℂ := fun j u s ↦ deriv (fun ξ ↦ qx j ξ s) u
  let qt : Fin n → ℝ → ℝ → ℂ := fun j u s ↦ deriv (fun τ ↦ q j u τ) s
  have hEx : ∀ x t, HasDerivAt (fun ξ ↦ E ξ t) (Complex.I * (v : ℂ) * E x t) x := by
    intro x t
    have h1 : HasDerivAt (fun ξ : ℝ ↦ v * ξ - v ^ 2 * t / 2) v x := by
      simpa using ((hasDerivAt_id x).const_mul v).sub_const (v ^ 2 * t / 2)
    have h2 : HasDerivAt (fun ξ : ℝ ↦ Complex.I * ((v * ξ - v ^ 2 * t / 2 : ℝ) : ℂ))
        (Complex.I * (v : ℂ)) x := by
      simpa using (h1.ofReal_comp).const_mul Complex.I
    exact ((Complex.hasDerivAt_exp _).comp x h2).congr_deriv (by ring)
  have hEt : ∀ x t, HasDerivAt (fun τ ↦ E x τ)
      (Complex.I * (-(v : ℂ) ^ 2 / 2) * E x t) t := by
    intro x t
    have h := hasDerivAt_cexp_phase (-(v ^ 2 / 2)) (v * x) 1 t
    have hfun : (fun τ ↦ E x τ) = (fun τ ↦ Complex.exp (Complex.I *
        ((-(v ^ 2 / 2) * τ + v * x : ℝ) : ℂ)) * (1 : ℂ)) := by
      ext τ
      simp only [E, mul_one,
        show v * x - v ^ 2 * τ / 2 = -(v ^ 2 / 2) * τ + v * x by ring]
    rw [hfun]
    convert h using 1
    simp only [E, show v * x - v ^ 2 * t / 2 = -(v ^ 2 / 2) * t + v * x by ring]
    push_cast
    ring
  have hux : ∀ j x t, HasDerivAt (fun ξ ↦ q j (X ξ t) (T t))
      ((c : ℂ) * qx j (X x t) (T t)) x := by
    intro j x t
    have hX : HasDerivAt (fun ξ ↦ X ξ t) c x := by
      simpa [X] using ((hasDerivAt_id x).sub_const (v * t)).const_mul c
    have hq0 : HasDerivAt (fun u ↦ q j u (T t)) (qx j (X x t) (T t)) (X x t) :=
      (hqx j (X x t) (T t)).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul] using hq0.scomp x hX
  have hut : ∀ j x t, HasDerivAt (fun τ ↦ q j (X x τ) (T τ))
      ((-(c : ℂ) * (v : ℂ)) * qx j (X x t) (T t) + (c : ℂ) ^ 2 * qt j (X x t) (T t)) t := by
    intro j x t
    let F := Function.uncurry (q j)
    let p0 : ℝ × ℝ := (X x t, T t)
    have hF : HasFDerivAt F (fderiv ℝ F p0) p0 := (hq_diff j p0).hasFDerivAt
    have hF1 : fderiv ℝ F p0 (1, 0) = qx j (X x t) (T t) := by
      have hp1 : HasDerivAt (fun ξ ↦ (ξ, T t)) (1, 0) (X x t) :=
        (hasDerivAt_id (X x t)).prodMk (hasDerivAt_const (X x t) (T t))
      exact (hF.comp_hasDerivAt (X x t) hp1).deriv.symm
    have hF2 : fderiv ℝ F p0 (0, 1) = qt j (X x t) (T t) := by
      have hp2 : HasDerivAt (fun τ ↦ (X x t, τ)) (0, 1) (T t) :=
        (hasDerivAt_const (T t) (X x t)).prodMk (hasDerivAt_id (T t))
      exact (hF.comp_hasDerivAt (T t) hp2).deriv.symm
    have hγ : HasDerivAt (fun τ ↦ (X x τ, T τ)) (-c * v, c ^ 2) t := by
      have hX : HasDerivAt (fun τ ↦ X x τ) (-c * v) t := by
        simpa [X] using (((hasDerivAt_id t).const_mul v).const_sub x).const_mul c
      have hT : HasDerivAt T (c ^ 2) t := by
        simpa [T] using (hasDerivAt_id t).const_mul (c ^ 2)
      exact hX.prodMk hT
    have hcomp := hF.comp_hasDerivAt t hγ
    have hlin : fderiv ℝ F p0 (-c * v, c ^ 2) =
        (-(c : ℂ) * (v : ℂ)) * qx j (X x t) (T t) + (c : ℂ) ^ 2 * qt j (X x t) (T t) := by
      have hdecomp : (-c * v, c ^ 2) = (-c * v) • ((1 : ℝ), (0 : ℝ)) + (c ^ 2) • (0, 1) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, hF1, hF2, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    exact hcomp.congr_deriv hlin
  have hdt : ∀ j x t, HasDerivAt
      (fun τ ↦ (c : ℂ) * q j (X x τ) (T τ) * E x τ)
      ((c : ℂ) * ((-(c : ℂ) * (v : ℂ)) * qx j (X x t) (T t) +
        (c : ℂ) ^ 2 * qt j (X x t) (T t) +
        Complex.I * (-(v : ℂ) ^ 2 / 2) * q j (X x t) (T t)) * E x t) t := by
    intro j x t
    exact (((hut j x t).const_mul (c : ℂ)).mul (hEt x t)).congr_deriv (by ring)
  have hdx : ∀ j x t, HasDerivAt
      (fun ξ ↦ (c : ℂ) * q j (X ξ t) (T t) * E ξ t)
      ((c : ℂ) * ((c : ℂ) * qx j (X x t) (T t) +
        Complex.I * (v : ℂ) * q j (X x t) (T t)) * E x t) x := by
    intro j x t
    exact (((hux j x t).const_mul (c : ℂ)).mul (hEx x t)).congr_deriv (by ring)
  have hdxx : ∀ j x t, HasDerivAt
      (fun ξ ↦ deriv (fun ζ ↦ (c : ℂ) * q j (X ζ t) (T t) * E ζ t) ξ)
      ((c : ℂ) * ((c : ℂ) ^ 2 * qxx j (X x t) (T t) +
        2 * Complex.I * (c : ℂ) * (v : ℂ) * qx j (X x t) (T t) -
        (v : ℂ) ^ 2 * q j (X x t) (T t)) * E x t) x := by
    intro j x t
    have hfun : (fun ξ ↦ deriv (fun ζ ↦ (c : ℂ) * q j (X ζ t) (T t) * E ζ t) ξ) =
        (fun ξ ↦ ((c : ℂ) * ((c : ℂ) * qx j (X ξ t) (T t) +
          Complex.I * (v : ℂ) * q j (X ξ t) (T t))) * E ξ t) :=
      funext fun ξ ↦ (hdx j ξ t).deriv
    rw [hfun]
    have hqxx0 : HasDerivAt (fun u ↦ qx j u (T t)) (qxx j (X x t) (T t)) (X x t) :=
      (hqxx j (X x t) (T t)).hasDerivAt
    have hX : HasDerivAt (fun ξ ↦ X ξ t) c x := by
      simpa [X] using ((hasDerivAt_id x).sub_const (v * t)).const_mul c
    have hqxx_x : HasDerivAt (fun ξ ↦ qx j (X ξ t) (T t))
        ((c : ℂ) * qxx j (X x t) (T t)) x := by
      simpa [Function.comp_def, smul_eq_mul] using hqxx0.scomp x hX
    have hinner : HasDerivAt
        (fun ξ ↦ (c : ℂ) * ((c : ℂ) * qx j (X ξ t) (T t) +
          Complex.I * (v : ℂ) * q j (X ξ t) (T t)))
        ((c : ℂ) * ((c : ℂ) * ((c : ℂ) * qxx j (X x t) (T t)) +
          Complex.I * (v : ℂ) * ((c : ℂ) * qx j (X x t) (T t)))) x :=
      ((hqxx_x.const_mul (c : ℂ)).add ((hux j x t).const_mul (Complex.I * (v : ℂ)))).const_mul
        (c : ℂ)
    refine (hinner.mul (hEx x t)).congr_deriv ?_
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (c : ℂ) * (v : ℂ) ^ 2 * q j (X x t) (T t) * E x t * hI2
  refine ⟨fun j x t ↦ (hdt j x t).differentiableAt,
    fun j x t ↦ (hdx j x t).differentiableAt,
    fun j x t ↦ (hdxx j x t).differentiableAt, ?_⟩
  intro j x t
  have hnorm : vecNormSq (fun m ↦ (c : ℂ) * q m (X x t) (T t) * E x t) =
      c ^ 2 * vecNormSq (fun m ↦ q m (X x t) (T t)) := by
    rw [vecNormSq_def, vecNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [E, map_mul, Complex.normSq_ofReal, normSq_exp_I_ofReal, mul_one, sq]
  change Complex.I * deriv (fun τ ↦ (c : ℂ) * q j (X x τ) (T τ) * E x τ) t +
      (1 / 2 : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ (c : ℂ) * q j (X ζ t) (T t) * E ζ t) ξ) x +
      ((vecNormSq (fun m ↦ (c : ℂ) * q m (X x t) (T t) * E x t) : ℝ) : ℂ) *
        ((c : ℂ) * q j (X x t) (T t) * E x t) = 0
  rw [(hdt j x t).deriv, (hdxx j x t).deriv, hnorm, Complex.ofReal_mul, Complex.ofReal_pow]
  have hpde0 := hpde j (X x t) (T t)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (c : ℂ) ^ 3 * E x t * hpde0 -
    (c : ℂ) * ((v : ℂ) ^ 2 / 2) * q j (X x t) (T t) * E x t * hI2

/-! ### Characteristic Rational Function and Derivatives -/

/-- Schur-complement determinant formula relating the characteristic polynomial of $\mathbf{H}$
at eigenvalue $\mathrm{i}\chi - \lambda_0$ to the characteristic rational function $P(\chi)$:
$\det(\mathbf{H} - (\mathrm{i}\chi - \lambda_0)\mathbb{I}_{n+1}) = (-1)^n \left(\prod_{j=1}^n
(\mathrm{i}\chi + k_j)\right) P(\chi)$ whenever $\mathrm{i}\chi + k_j \neq 0$ for all $j$. -/
theorem det_laxH_sub_eq_charRational {n : ℕ} (a k : Fin n → ℝ) (lam0 χ : ℂ)
    (hk : ∀ j : Fin n, Complex.I * χ + (k j : ℂ) ≠ 0) :
    (laxH a k lam0 - (Complex.I * χ - lam0) •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det =
    (-1 : ℂ) ^ n * (∏ j : Fin n, (Complex.I * χ + (k j : ℂ))) *
      charRational a k lam0 χ := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    laxH a k lam0 - (Complex.I * χ - lam0) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hM00 : M 0 0 = 2 * lam0 - Complex.I * χ := by simp [M]; ring
  have hM0s : ∀ j : Fin n, M 0 j.succ = (a j : ℂ) :=
    fun j ↦ by simp [M, (Fin.succ_ne_zero j).symm]
  have hMs0 : ∀ i : Fin n, M i.succ 0 = (a i : ℂ) :=
    fun i ↦ by simp [M, Fin.succ_ne_zero i]
  have hMss : ∀ i j : Fin n,
      M i.succ j.succ = if i = j then -(Complex.I * χ + (k i : ℂ)) else 0 := by
    intro i j
    simp only [M, Matrix.sub_apply, laxH_succ_succ, Matrix.smul_apply, Matrix.one_apply,
      Fin.succ_inj, smul_eq_mul]
    split_ifs <;> ring
  let coeff : Fin n → ℂ := fun j ↦ (a j : ℂ) / (Complex.I * χ + (k j : ℂ))
  let M' : Finset (Fin n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun s ↦ Matrix.updateRow M 0 (M 0 + ∑ j ∈ s, coeff j • M j.succ)
  have hdet : ∀ s : Finset (Fin n), (M' s).det = M.det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : M' ∅ = M := by
        ext i j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;> simp [M']
      rw [hemp]
    | @insert j s hj ih =>
      have hstep : M' (insert j s) =
          Matrix.updateRow (M' s) 0 ((M' s) 0 + coeff j • (M' s) j.succ) := by
        ext r col
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp [M', Finset.sum_insert hj, add_left_comm, add_comm]
        · simp [M']
      rw [hstep, Matrix.det_updateRow_add_smul_self (M' s) (Fin.succ_ne_zero j).symm (coeff j), ih]
  let L := M' Finset.univ
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (lt_irrefl 0 hij).elim
      · dsimp only [L, M']
        simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [hM0s, Finset.sum_eq_single j']
        · rw [hMss, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          have hkj := hk j'
          dsimp only [coeff]
          field_simp [hkj]
          ring
        · intro m _ hm
          rw [hMss, ite_eq_right_iff.mpr fun h ↦ (hm h).elim, mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ j')).elim
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (Nat.not_lt_zero _ hij).elim
      · have hij' : i' ≠ j' := Fin.ne_of_lt (Fin.succ_lt_succ_iff.mp hij)
        dsimp only [L, M']
        change M i'.succ j'.succ = 0
        rw [hMss, ite_eq_right_iff.mpr fun h ↦ (hij' h).elim]
  have hL_zero : L 0 0 = charRational a k lam0 χ := by
    dsimp only [L, M']
    simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM00, charRational_def]
    have hsum : ∑ j : Fin n, coeff j * M j.succ 0 =
        ∑ j : Fin n, (a j : ℂ) ^ 2 / (Complex.I * χ + (k j : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hMs0]
      dsimp only [coeff]
      ring
    rw [hsum]
  have hL_succ : ∀ j : Fin n, L j.succ j.succ = -(Complex.I * χ + (k j : ℂ)) := by
    intro j
    dsimp only [L, M']
    change M j.succ j.succ = -(Complex.I * χ + (k j : ℂ))
    rw [hMss, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hmain := (hdet Finset.univ).symm.trans (Matrix.det_of_isLowerTriangular L hL_tri)
  rw [Fin.prod_univ_succ, hL_zero] at hmain
  have hprod : ∏ j : Fin n, L j.succ j.succ =
      (-1 : ℂ) ^ n * ∏ j : Fin n, (Complex.I * χ + (k j : ℂ)) := by
    have h1 : ∏ j : Fin n, L j.succ j.succ =
        ∏ j : Fin n, (-1 : ℂ) * (Complex.I * χ + (k j : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hL_succ]; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at hmain
  change M.det = (-1 : ℂ) ^ n * (∏ j : Fin n, (Complex.I * χ + (k j : ℂ))) *
      charRational a k lam0 χ
  linear_combination hmain

private lemma hasDerivAt_inv_pow_term (c k0 χ : ℂ) (hk : Complex.I * χ + k0 ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    HasDerivAt (fun z : ℂ ↦ c / (Complex.I * z + k0) ^ m)
      (-Complex.I * (m : ℂ) * (c / (Complex.I * χ + k0) ^ (m + 1))) χ := by
  have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * z + k0) Complex.I χ := by
    simpa using ((hasDerivAt_id χ).const_mul Complex.I).add_const k0
  have hpow : HasDerivAt (fun z : ℂ ↦ (Complex.I * z + k0) ^ m)
      ((m : ℂ) * (Complex.I * χ + k0) ^ (m - 1) * Complex.I) χ :=
    hlin.pow m
  have hdiv := (hasDerivAt_const χ c).div hpow (pow_ne_zero m hk)
  refine hdiv.congr_deriv ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [Nat.succ_eq_add_one]
  simp only [Nat.add_sub_cancel, zero_mul, zero_sub]
  have hr1 : r + 1 + 1 = r + 2 := rfl
  have hr2 : (r + 1) * 2 = r + (r + 2) := by ring
  rw [hr1, ← pow_mul, hr2, pow_add _ r (r + 2)]
  field_simp [hk]

/-- First complex derivative of the characteristic rational function $P(\chi)$:
$P'(\chi) = -\mathrm{i}\, P^{(1)}(\chi)$ wherever $\mathrm{i}\chi + k_j \neq 0$ for all $j$. -/
theorem hasDerivAt_charRational {n : ℕ} (a k : Fin n → ℝ) (lam0 χ : ℂ)
    (hk : ∀ j : Fin n, Complex.I * χ + (k j : ℂ) ≠ 0) :
    HasDerivAt (charRational a k lam0) (-Complex.I * charRationalDeriv a k 1 χ) χ := by
  have hfun : charRational a k lam0 = fun z : ℂ ↦ 2 * lam0 - Complex.I * z +
      ∑ j : Fin n, (a j : ℂ) ^ 2 / (Complex.I * z + (k j : ℂ)) ^ 1 := by
    ext z
    simp [charRational_def]
  rw [hfun]
  have hlin : HasDerivAt (fun z : ℂ ↦ 2 * lam0 - Complex.I * z) (-Complex.I) χ := by
    simpa using ((hasDerivAt_id χ).const_mul Complex.I).const_sub (2 * lam0)
  have hsum0 := HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_inv_pow_term ((a j : ℂ) ^ 2) (k j : ℂ) χ (hk j) 1 le_rfl
  have hsum : HasDerivAt
      (fun z : ℂ ↦ ∑ j : Fin n, (a j : ℂ) ^ 2 / (Complex.I * z + (k j : ℂ)) ^ 1)
      (∑ j : Fin n,
        -Complex.I * ((1 : ℕ) : ℂ) *
          ((a j : ℂ) ^ 2 / (Complex.I * χ + (k j : ℂ)) ^ (1 + 1))) χ := by
    convert hsum0 using 1
    ext z
    simp [Finset.sum_apply]
  refine (hlin.add hsum).congr_deriv ?_
  rw [charRationalDeriv_def]
  simp only [↓reduceIte, Nat.reduceAdd, Nat.cast_one, mul_add, mul_one, Finset.mul_sum]

/-- Iterated complex derivative identity for the normalized expressions $P^{(s)}(\chi)$:
$\frac{\mathrm{d}}{\mathrm{d}\chi} P^{(s)}(\chi) = -\mathrm{i}(s+1) P^{(s+1)}(\chi)$ for all
$s \ge 1$ wherever $\mathrm{i}\chi + k_j \neq 0$ for all $j$. -/
theorem hasDerivAt_charRationalDeriv {n : ℕ} (a k : Fin n → ℝ) {s : ℕ} (hs : 1 ≤ s) (χ : ℂ)
    (hk : ∀ j : Fin n, Complex.I * χ + (k j : ℂ) ≠ 0) :
    HasDerivAt (charRationalDeriv a k s)
      (-Complex.I * ((s : ℂ) + 1) * charRationalDeriv a k (s + 1) χ) χ := by
  have hfun : charRationalDeriv a k s = fun z : ℂ ↦ (if s = 1 then (1 : ℂ) else 0) +
      ∑ j : Fin n, (a j : ℂ) ^ 2 / (Complex.I * z + (k j : ℂ)) ^ (s + 1) := by
    ext z
    rw [charRationalDeriv_def]
  rw [hfun]
  have hsum0 := HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_inv_pow_term ((a j : ℂ) ^ 2) (k j : ℂ) χ (hk j) (s + 1) (Nat.le_add_left 1 s)
  have hsum : HasDerivAt
      (fun z : ℂ ↦ ∑ j : Fin n, (a j : ℂ) ^ 2 / (Complex.I * z + (k j : ℂ)) ^ (s + 1))
      (∑ j : Fin n, -Complex.I * (((s + 1 : ℕ) : ℂ)) *
        ((a j : ℂ) ^ 2 / (Complex.I * χ + (k j : ℂ)) ^ (s + 2))) χ := by
    convert hsum0 using 1
    ext z
    simp [Finset.sum_apply]
  refine ((hasDerivAt_const χ (if s = 1 then (1 : ℂ) else 0)).add hsum).congr_deriv ?_
  have hs1 : s + 1 ≠ 1 := by omega
  rw [charRationalDeriv_def, ite_eq_right_iff.mpr fun h ↦ (hs1 h).elim]
  simp only [Nat.cast_add, Nat.cast_one, Finset.mul_sum, zero_add]

/-! ### Maximal-Multiplicity Background Parameters and Root Multiplicity -/

/-- Positivity of $\sin \theta_j$ for $\theta_j = \frac{\pi(j+1)}{n+1}$ ($0 \le j < n$). -/
theorem sin_thetaParam_pos (n : ℕ) (j : Fin n) : 0 < Real.sin (thetaParam n j) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · rw [thetaParam_def]
    positivity
  · rw [thetaParam_def, div_lt_iff₀ (by positivity)]
    have hj : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ j.isLt
    nlinarith [Real.pi_pos]

private lemma sin_thetaParam_ne_zero (n : ℕ) (j : Fin n) : Real.sin (thetaParam n j) ≠ 0 :=
  (sin_thetaParam_pos n j).ne'

/-- Positivity of the maximal-multiplicity CW background amplitude $a_j = \csc \theta_j$. -/
theorem ampParam_pos (n : ℕ) (j : Fin n) : 0 < ampParam n j := by
  rw [ampParam_def]
  exact one_div_pos.mpr (sin_thetaParam_pos n j)

/-- Hyperbola identity $a_j^2 - k_j^2 = 1$ for $a_j = \csc \theta_j$ and $k_j = \cot \theta_j$. -/
theorem ampParam_sq_sub_waveNumParam_sq (n : ℕ) (j : Fin n) :
    (ampParam n j) ^ 2 - (waveNumParam n j) ^ 2 = 1 := by
  rw [ampParam_def, waveNumParam_def]
  have hsin := sin_thetaParam_ne_zero n j
  have hpyth := Real.sin_sq_add_cos_sq (thetaParam n j)
  field_simp [hsin]
  linarith

/-- Complex phase representation
$\mathrm{i} + k_j = \mathrm{e}^{\mathrm{i}\theta_j} / \sin\theta_j$. -/
theorem complex_I_add_waveNumParam (n : ℕ) (j : Fin n) :
    Complex.I + (waveNumParam n j : ℂ) =
      Complex.exp (Complex.I * (thetaParam n j : ℂ)) / (Real.sin (thetaParam n j) : ℂ) := by
  rw [waveNumParam_def, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_div,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsin : (Real.sin (thetaParam n j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_thetaParam_ne_zero n j)
  field_simp [hsin]
  ring

/-- Non-vanishing of $\mathrm{i} + k_j$ for the maximal-multiplicity wavenumbers
$k_j = \cot\theta_j$. -/
theorem complex_I_add_waveNumParam_ne_zero (n : ℕ) (j : Fin n) :
    Complex.I + (waveNumParam n j : ℂ) ≠ 0 := by
  rw [complex_I_add_waveNumParam]
  exact div_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (sin_thetaParam_ne_zero n j))

/-- Roots-of-unity sum $\sum_{j=1}^n \mathrm{e}^{2\pi\mathrm{i} m j / (n+1)} = -1$ whenever
$(n+1) \nmid m$. -/
theorem sum_exp_thetaParam_eq_neg_one (n : ℕ) {m : ℤ} (hm : ¬ (((n + 1 : ℕ) : ℤ) ∣ m)) :
    ∑ j : Fin n, Complex.exp
      (2 * Real.pi * Complex.I * (m : ℂ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) = -1 := by
  let N : ℕ := n + 1
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hζN : ζ ^ N = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hN0]
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hζ1 : ζ ≠ 1 := by
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨q, hq⟩
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmq : (m : ℂ) = ((N : ℤ) * q : ℤ) := by
      have hmul : 2 * Real.pi * Complex.I * (m : ℂ) =
          2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) := by
        calc
          2 * Real.pi * Complex.I * (m : ℂ) =
              (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hN0]
          _ = q * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hq]
          _ = 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) := by push_cast; ring
      exact mul_left_cancel₀ h2pi hmul
    exact hm ⟨q, Int.cast_injective hmq⟩
  have hgeom : ∑ r ∈ Finset.range N, ζ ^ r = 0 := by
    rw [geom_sum_eq hζ1 N, hζN, sub_self, zero_div]
  rw [Finset.sum_range_succ', pow_zero] at hgeom
  have hsum_eq : ∑ r ∈ Finset.range n, ζ ^ (r + 1) =
      ∑ j : Fin n, Complex.exp
        (2 * Real.pi * Complex.I * (m : ℂ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ζ, N, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hsum_eq] at hgeom
  exact eq_neg_of_add_eq_zero_left hgeom

/-- Odd reflection symmetry $\theta_{n - 1 - j} = \pi - \theta_j$ of the maximal-multiplicity
angles. -/
theorem thetaParam_rev (n : ℕ) (j : Fin n) :
    thetaParam n j.rev = Real.pi - thetaParam n j := by
  rw [thetaParam_def, thetaParam_def, Fin.val_rev]
  have hj : j.val + 1 ≤ n := j.isLt
  have hcast : ((n - (j.val + 1) : ℕ) : ℝ) + 1 = (n : ℝ) - (j.val : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    ring
  have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast]
  field_simp [hn0]
  ring

/-- Vanishing of the wavenumber sum $\sum_{j=1}^n \cot\theta_j = 0$. -/
theorem sum_cot_thetaParam_eq_zero (n : ℕ) :
    ∑ j : Fin n, waveNumParam n j = 0 := by
  have hrev : ∀ j : Fin n, waveNumParam n j.rev = -waveNumParam n j := by
    intro j
    rw [waveNumParam_def, waveNumParam_def, thetaParam_rev, Real.cos_pi_sub, Real.sin_pi_sub,
      neg_div]
  have hsum : ∑ j : Fin n, waveNumParam n j.rev = ∑ j : Fin n, waveNumParam n j :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  simp_rw [hrev, Finset.sum_neg_distrib] at hsum
  linarith

private lemma sin_ofReal_eq_exp_sub_inv (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) /
        (2 * Complex.I) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have h2 : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [← Complex.exp_neg, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [h2, h1]
  field_simp [Complex.I_ne_zero]
  rw [Complex.ofReal_sin]
  ring

/-- Quadratic sine sum $\sum_{j=1}^n \sin^2\theta_j = \frac{n+1}{2}$ for $n \ge 1$. -/
theorem sum_sin_sq_thetaParam {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, (Real.sin (thetaParam n j)) ^ 2 = ((n : ℝ) + 1) / 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ j : Fin n, ((Real.sin (thetaParam n j) : ℂ)) ^ 2 =
      (1 / 2 : ℂ) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (-1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
    intro j
    let w := Complex.exp (Complex.I * (thetaParam n j : ℂ))
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hsin : (Real.sin (thetaParam n j) : ℂ) = (w - w⁻¹) / (2 * Complex.I) :=
      sin_ofReal_eq_exp_sub_inv (thetaParam n j)
    have hw2 : w ^ 2 = Complex.exp
        (2 * Real.pi * Complex.I * (1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      simp only [w, ← Complex.exp_nat_mul, thetaParam_def]; congr 1; push_cast; ring
    have hwm2 : (w⁻¹) ^ 2 = Complex.exp
        (2 * Real.pi * Complex.I * (-1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      simp only [w, ← Complex.exp_neg, ← Complex.exp_nat_mul, thetaParam_def]
      congr 1; push_cast; ring
    rw [hsin, ← hw2, ← hwm2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hw0, Complex.I_ne_zero]
    rw [hI2]
    ring
  have hd1 : ¬ (((n + 1 : ℕ) : ℤ) ∣ (1 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd zero_lt_one h; omega
  have hdm1 : ¬ (((n + 1 : ℕ) : ℤ) ∣ (-1 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd zero_lt_one (Int.dvd_neg.mp h); omega
  have hterm' : ∀ j : Fin n, Complex.sin (thetaParam n j : ℂ) ^ 2 =
      (1 / 2 : ℂ) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (-1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := fun j ↦ by
    rw [← Complex.ofReal_sin]
    exact hterm j
  rw [Finset.sum_congr rfl fun j _ ↦ hterm' j]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_exp_thetaParam_eq_neg_one n hd1, sum_exp_thetaParam_eq_neg_one n hdm1]
  ring

/-- Quartic sine sum $\sum_{j=1}^n \sin^4\theta_j = \frac{3(n+1)}{8}$ for $n \ge 2$. -/
theorem sum_sin_pow_four_thetaParam {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin n, (Real.sin (thetaParam n j)) ^ 4 = 3 * ((n : ℝ) + 1) / 8 := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ j : Fin n, ((Real.sin (thetaParam n j) : ℂ)) ^ 4 =
      (3 / 8 : ℂ) +
        (1 / 16 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (2 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (-1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) +
        (1 / 16 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (-2 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
    intro j
    let w := Complex.exp (Complex.I * (thetaParam n j : ℂ))
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hsin : (Real.sin (thetaParam n j) : ℂ) = (w - w⁻¹) / (2 * Complex.I) :=
      sin_ofReal_eq_exp_sub_inv (thetaParam n j)
    have hw2 : w ^ 2 = Complex.exp
        (2 * Real.pi * Complex.I * (1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      simp only [w, ← Complex.exp_nat_mul, thetaParam_def]; congr 1; push_cast; ring
    have hw4 : w ^ 4 = Complex.exp
        (2 * Real.pi * Complex.I * (2 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      simp only [w, ← Complex.exp_nat_mul, thetaParam_def]; congr 1; push_cast; ring
    have hwm2 : (w⁻¹) ^ 2 = Complex.exp
        (2 * Real.pi * Complex.I * (-1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      simp only [w, ← Complex.exp_neg, ← Complex.exp_nat_mul, thetaParam_def]
      congr 1; push_cast; ring
    have hwm4 : (w⁻¹) ^ 4 = Complex.exp
        (2 * Real.pi * Complex.I * (-2 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      simp only [w, ← Complex.exp_neg, ← Complex.exp_nat_mul, thetaParam_def]
      congr 1; push_cast; ring
    rw [hsin, ← hw2, ← hw4, ← hwm2, ← hwm4]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]
      norm_num
    have hw4_ne : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have hI4_ne : (2 * Complex.I) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hlhs : ((w - w⁻¹) / (2 * Complex.I)) ^ 4 =
        (w ^ 8 - 4 * w ^ 6 + 6 * w ^ 4 - 4 * w ^ 2 + 1) / (16 * w ^ 4) := by
      field_simp [hw0, hw4_ne, hI4_ne]
      rw [hI4]
      ring
    have hrhs : (3 / 8 : ℂ) + (1 / 16 : ℂ) * w ^ 4 - (1 / 4 : ℂ) * w ^ 2 -
        (1 / 4 : ℂ) * (w⁻¹) ^ 2 + (1 / 16 : ℂ) * (w⁻¹) ^ 4 =
        (w ^ 8 - 4 * w ^ 6 + 6 * w ^ 4 - 4 * w ^ 2 + 1) / (16 * w ^ 4) := by
      field_simp [hw0, hw4_ne]
      ring
    rw [hlhs, hrhs]
  have hd1 : ¬ (((n + 1 : ℕ) : ℤ) ∣ (1 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd zero_lt_one h; omega
  have hdm1 : ¬ (((n + 1 : ℕ) : ℤ) ∣ (-1 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd zero_lt_one (Int.dvd_neg.mp h); omega
  have hd2 : ¬ (((n + 1 : ℕ) : ℤ) ∣ (2 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd (by norm_num) h; omega
  have hdm2 : ¬ (((n + 1 : ℕ) : ℤ) ∣ (-2 : ℤ)) := fun h ↦ by
    have := Int.le_of_dvd (by norm_num) (Int.dvd_neg.mp h); omega
  have hterm' : ∀ j : Fin n, Complex.sin (thetaParam n j : ℂ) ^ 4 =
      (3 / 8 : ℂ) +
        (1 / 16 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (2 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) -
        (1 / 4 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (-1 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) +
        (1 / 16 : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (-2 : ℤ) * ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := fun j ↦ by
    rw [← Complex.ofReal_sin]
    exact hterm j
  rw [Finset.sum_congr rfl fun j _ ↦ hterm' j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_exp_thetaParam_eq_neg_one n hd2, sum_exp_thetaParam_eq_neg_one n hd1,
    sum_exp_thetaParam_eq_neg_one n hdm1, sum_exp_thetaParam_eq_neg_one n hdm2]
  ring

private lemma ampParam_sq_div_I_add_waveNumParam (n : ℕ) (j : Fin n) :
    ((ampParam n j : ℂ) ^ 2) / (Complex.I * 1 + (waveNumParam n j : ℂ)) =
      (waveNumParam n j : ℂ) - Complex.I := by
  have hhyp : (ampParam n j : ℂ) ^ 2 - (waveNumParam n j : ℂ) ^ 2 = 1 := by
    exact_mod_cast ampParam_sq_sub_waveNumParam_sq n j
  have hne : Complex.I + (waveNumParam n j : ℂ) ≠ 0 := complex_I_add_waveNumParam_ne_zero n j
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [mul_one]
  field_simp [hne]
  linear_combination hhyp + hI2

/-- Vanishing of the characteristic rational function $P(1) = 0$ at $\chi_0 = 1$ for the
maximal-multiplicity parameters $a_j = \csc\theta_j$, $k_j = \cot\theta_j$,
$\lambda_0 = \frac{\mathrm{i}}{2}(n+1)$. -/
theorem charRational_one_eq_zero (n : ℕ) :
    charRational (ampParam n) (waveNumParam n) (spectralParam n) 1 = 0 := by
  rw [charRational_def, spectralParam_def]
  simp_rw [ampParam_sq_div_I_add_waveNumParam, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumk : ∑ j : Fin n, (waveNumParam n j : ℂ) = 0 := by
    exact_mod_cast sum_cot_thetaParam_eq_zero n
  rw [hsumk]
  ring

/-- Vanishing of all normalized derivatives $P^{(s)}(1) = 0$ for $1 \le s \le n$ at
$\chi_0 = 1$, establishing $(n+1)$-fold root multiplicity. -/
theorem charRationalDeriv_one_eq_zero (n : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    charRationalDeriv (ampParam n) (waveNumParam n) s 1 = 0 := by
  rw [charRationalDeriv_def]
  have hsub : s - 1 + 1 = s := Nat.sub_add_cancel hs1
  have hterm : ∀ j : Fin n,
      ((ampParam n j : ℂ) ^ 2) / ((Complex.I * 1 + (waveNumParam n j : ℂ)) ^ (s + 1)) =
      ((2 * Complex.I)⁻¹) ^ (s - 1) * ∑ r ∈ Finset.range s,
        ((s - 1).choose r : ℂ) * (-1 : ℂ) ^ r *
          Complex.exp (2 * Real.pi * Complex.I * (-((r + 1 : ℕ) : ℤ) : ℤ) *
            ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
    intro j
    let w := Complex.exp (Complex.I * (thetaParam n j : ℂ))
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hsin0 : (Real.sin (thetaParam n j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_thetaParam_ne_zero n j)
    have hpow_eq : ((ampParam n j : ℂ) ^ 2) /
        ((Complex.I * 1 + (waveNumParam n j : ℂ)) ^ (s + 1)) =
        ((Real.sin (thetaParam n j) : ℂ)) ^ (s - 1) * (w⁻¹) ^ (s + 1) := by
      have ha : (ampParam n j : ℂ) = 1 / (Real.sin (thetaParam n j) : ℂ) := by
        rw [ampParam_def, Complex.ofReal_div, Complex.ofReal_one]
      have hIk : Complex.I * 1 + (waveNumParam n j : ℂ) =
          w / (Real.sin (thetaParam n j) : ℂ) := by
        rw [mul_one, complex_I_add_waveNumParam]
      rw [ha, hIk, one_div, div_pow, div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow]
      calc
        ((Real.sin (thetaParam n j) : ℂ))⁻¹ ^ 2 *
            (Real.sin (thetaParam n j) : ℂ) ^ (s + 1) * (w⁻¹) ^ (s + 1)
          = ((Real.sin (thetaParam n j) : ℂ) ^ (s + 1) *
              ((Real.sin (thetaParam n j) : ℂ))⁻¹ ^ 2) * (w⁻¹) ^ (s + 1) := by ring
        _ = ((Real.sin (thetaParam n j) : ℂ) ^ (s + 1) /
              (Real.sin (thetaParam n j) : ℂ) ^ 2) * (w⁻¹) ^ (s + 1) := by
            rw [inv_pow, div_eq_mul_inv]
        _ = (Real.sin (thetaParam n j) : ℂ) ^ (s - 1) * (w⁻¹) ^ (s + 1) := by
            rw [show s + 1 = (s - 1) + 2 by omega, pow_add,
              mul_div_cancel_right₀ _ (pow_ne_zero 2 hsin0)]
    have hsin_w : ((Real.sin (thetaParam n j) : ℂ)) ^ (s - 1) * (w⁻¹) ^ (s + 1) =
        ((2 * Complex.I)⁻¹) ^ (s - 1) * (w⁻¹) ^ 2 * (-(w⁻¹ ^ 2) + 1) ^ (s - 1) := by
      have h1 : (w - w⁻¹) / (2 * Complex.I) =
          (2 * Complex.I)⁻¹ * w * (-(w⁻¹ ^ 2) + 1) := by
        field_simp [hw0, Complex.I_ne_zero]; ring
      rw [sin_ofReal_eq_exp_sub_inv (thetaParam n j)]
      change ((w - w⁻¹) / (2 * Complex.I)) ^ (s - 1) * (w⁻¹) ^ (s + 1) = _
      rw [h1, mul_pow, mul_pow, (by omega : s + 1 = (s - 1) + 2), pow_add (w⁻¹) (s - 1) 2]
      calc
        ((2 * Complex.I)⁻¹) ^ (s - 1) * w ^ (s - 1) * (-(w⁻¹ ^ 2) + 1) ^ (s - 1) *
            ((w⁻¹) ^ (s - 1) * (w⁻¹) ^ 2)
          = ((2 * Complex.I)⁻¹) ^ (s - 1) * (w ^ (s - 1) * (w⁻¹) ^ (s - 1)) *
              (w⁻¹) ^ 2 * (-(w⁻¹ ^ 2) + 1) ^ (s - 1) := by ring
        _ = ((2 * Complex.I)⁻¹) ^ (s - 1) * (w⁻¹) ^ 2 * (-(w⁻¹ ^ 2) + 1) ^ (s - 1) := by
          rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow, mul_one]
    have hadd := add_pow (-(w⁻¹ ^ 2)) (1 : ℂ) (s - 1)
    rw [hsub] at hadd
    rw [hpow_eq, hsin_w, hadd]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : (w⁻¹) ^ 2 * (-(w⁻¹ ^ 2)) ^ r = (-1 : ℂ) ^ r *
        Complex.exp (2 * Real.pi * Complex.I * (-((r + 1 : ℕ) : ℤ) : ℤ) *
          ((j.val : ℂ) + 1) / ((n : ℂ) + 1)) := by
      have hneg : (-(w⁻¹ ^ 2)) ^ r = (-1 : ℂ) ^ r * (w⁻¹) ^ (2 * r) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      rw [hneg]
      have hprod : (w⁻¹) ^ 2 * ((-1 : ℂ) ^ r * (w⁻¹) ^ (2 * r)) =
          (-1 : ℂ) ^ r * (w⁻¹) ^ (2 * (r + 1)) := by
        rw [mul_left_comm, ← pow_add]; congr 2; ring
      rw [hprod]
      congr 1
      simp only [w, ← Complex.exp_neg, ← Complex.exp_nat_mul, thetaParam_def]
      congr 1; push_cast; ring
    calc
      (2 * Complex.I)⁻¹ ^ (s - 1) * (w⁻¹) ^ 2 *
          ((-(w⁻¹ ^ 2)) ^ r * ((s - 1).choose r : ℂ))
        = (2 * Complex.I)⁻¹ ^ (s - 1) * ((s - 1).choose r : ℂ) *
            ((w⁻¹) ^ 2 * (-(w⁻¹ ^ 2)) ^ r) := by ring
      _ = (2 * Complex.I)⁻¹ ^ (s - 1) *
            (((s - 1).choose r : ℂ) * (-1 : ℂ) ^ r *
              Complex.exp (2 * Real.pi * Complex.I * (-((r + 1 : ℕ) : ℤ) : ℤ) *
                ((j.val : ℂ) + 1) / ((n : ℂ) + 1))) := by
        rw [hexp]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range s,
      (∑ j : Fin n, ((s - 1).choose r : ℂ) * (-1 : ℂ) ^ r *
        Complex.exp (2 * Real.pi * Complex.I * (-((r + 1 : ℕ) : ℤ) : ℤ) *
          ((j.val : ℂ) + 1) / ((n : ℂ) + 1))) =
      -((s - 1).choose r : ℂ) * (-1 : ℂ) ^ r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hndvd : ¬ (((n + 1 : ℕ) : ℤ) ∣ (-((r + 1 : ℕ) : ℤ) : ℤ)) := fun hd ↦ by
      have hle := Int.le_of_dvd (by positivity : (0 : ℤ) < ((r + 1 : ℕ) : ℤ))
        (Int.dvd_neg.mp hd)
      omega
    rw [← Finset.mul_sum, sum_exp_thetaParam_eq_neg_one n hndvd]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hbinom : (∑ r ∈ Finset.range s, -((s - 1).choose r : ℂ) * (-1 : ℂ) ^ r) =
      -(((-1 : ℂ) + 1) ^ (s - 1)) := by
    have h1 := add_pow (-1 : ℂ) (1 : ℂ) (s - 1)
    rw [hsub] at h1
    simp only [one_pow, mul_one] at h1
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hbinom, neg_add_cancel]
  by_cases hs_eq : s = 1
  · subst hs_eq
    simp
  · have hpos : s - 1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hs_eq h).elim, zero_pow hpos]
    ring

/-! ### Spectral Matrix $\mathbf{B}$, Jordan Chain, Basis Property, and Nilpotency -/

/-- At the maximal-multiplicity parameters and eigenvalue $\mathrm{i} - \lambda_0$, the
shifted Lax matrix $\mathbf{H} - (\mathrm{i} - \lambda_0)\mathbb{I}_{n+1}$ coincides with the
nilpotent spectral matrix $\mathbf{B}$. -/
theorem laxH_sub_eq_matrixB (n : ℕ) :
    laxH (ampParam n) (waveNumParam n) (spectralParam n) -
      (Complex.I - spectralParam n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
    matrixB n := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [spectralParam_def]
    ring
  · simp [(Fin.succ_ne_zero j').symm]
  · simp [Fin.succ_ne_zero i']
  · simp only [Matrix.sub_apply, laxH_succ_succ, Matrix.one_apply, Fin.succ_inj,
      Matrix.smul_apply, smul_eq_mul, matrixB_succ_succ]
    split_ifs with hij
    · ring
    · simp

/-- The first generalized eigenvector $\mathbf{s}_0$ lies in the kernel of $\mathbf{B}$:
$\mathbf{B}\mathbf{s}_0 = \mathbf{0}$. -/
theorem matrixB_mulVec_genEigenvector_zero (n : ℕ) :
    (matrixB n).mulVec (genEigenvector n ⟨0, Nat.succ_pos n⟩) = 0 := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrixB_zero_zero,
      genEigenvector_zero, ↓reduceIte, mul_one, matrixB_zero_succ, genEigenvector_succ,
      zero_add, pow_one, Pi.zero_apply]
    have hterm : ∀ j : Fin n,
        (ampParam n j : ℂ) * ((ampParam n j : ℂ) / (Complex.I + (waveNumParam n j : ℂ))) =
        (waveNumParam n j : ℂ) - Complex.I := by
      intro j
      have h1 := ampParam_sq_div_I_add_waveNumParam n j
      rw [mul_one] at h1
      calc
        (ampParam n j : ℂ) * ((ampParam n j : ℂ) / (Complex.I + (waveNumParam n j : ℂ))) =
            ((ampParam n j : ℂ) ^ 2) / (Complex.I + (waveNumParam n j : ℂ)) := by ring
        _ = (waveNumParam n j : ℂ) - Complex.I := h1
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsumk : ∑ j : Fin n, (waveNumParam n j : ℂ) = 0 := by
      exact_mod_cast sum_cot_thetaParam_eq_zero n
    rw [hsumk]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrixB_succ_zero,
      genEigenvector_zero, ↓reduceIte, mul_one, matrixB_succ_succ, genEigenvector_succ,
      zero_add, pow_one, Pi.zero_apply]
    rw [Finset.sum_eq_single i']
    · simp only [↓reduceIte]
      have hne := complex_I_add_waveNumParam_ne_zero n i'
      field_simp [hne]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact (hmem (Finset.mem_univ i')).elim

/-- Jordan chain recurrence $\mathbf{B}\mathbf{s}_{\ell+1} = -\mathbf{s}_\ell$ for
$0 \le \ell < n$. -/
theorem matrixB_mulVec_genEigenvector_succ (n : ℕ) (ell : Fin n) :
    (matrixB n).mulVec (genEigenvector n ell.succ) = -genEigenvector n ell.castSucc := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrixB_zero_zero,
      genEigenvector_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, mul_zero,
      matrixB_zero_succ, genEigenvector_succ, zero_add, Pi.neg_apply, Fin.val_castSucc]
    have hderiv := charRationalDeriv_one_eq_zero n (s := ell.val + 1) (by omega) (by omega)
    rw [charRationalDeriv_def] at hderiv
    have hsum : ∑ j : Fin n,
        (ampParam n j : ℂ) * ((ampParam n j : ℂ) /
          (Complex.I + (waveNumParam n j : ℂ)) ^ (ell.val + 2)) =
        ∑ j : Fin n,
          ((ampParam n j : ℂ) ^ 2) /
            ((Complex.I * 1 + (waveNumParam n j : ℂ)) ^ (ell.val + 2)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_one]
      ring
    rw [hsum]
    have hite : (if ell.val + 1 = 1 then (1 : ℂ) else 0) =
        if ell.val = 0 then (1 : ℂ) else 0 := by
      by_cases h0 : ell.val = 0 <;> simp [h0]
    rw [hite] at hderiv
    exact eq_neg_of_add_eq_zero_right hderiv
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrixB_succ_zero,
      genEigenvector_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, mul_zero,
      matrixB_succ_succ, genEigenvector_succ, zero_add, Pi.neg_apply, Fin.val_castSucc]
    rw [Finset.sum_eq_single i']
    · simp only [↓reduceIte]
      have hne := complex_I_add_waveNumParam_ne_zero n i'
      have hpow : ell.val + 2 = (ell.val + 1) + 1 := rfl
      rw [hpow, pow_succ]
      field_simp [hne]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact (hmem (Finset.mem_univ i')).elim

/-- Action of $\mathbf{B}^\ell$ along the Jordan chain:
$\mathbf{B}^\ell \mathbf{s}_\ell = (-1)^\ell \mathbf{s}_0$ for all $0 \le \ell \le n$. -/
theorem matrixB_pow_mulVec_genEigenvector (n : ℕ) (ell : Fin (n + 1)) :
    ((matrixB n) ^ ell.val).mulVec (genEigenvector n ell) =
      (-1 : ℂ) ^ ell.val • genEigenvector n ⟨0, Nat.succ_pos n⟩ := by
  obtain ⟨m, hm⟩ := ell
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    let ell0 : Fin n := ⟨m, hm'⟩
    have hpow : (matrixB n) ^ (m + 1) = (matrixB n) ^ m * matrixB n := pow_succ (matrixB n) m
    rw [hpow, ← Matrix.mulVec_mulVec]
    have hsucc : (⟨m + 1, hm⟩ : Fin (n + 1)) = ell0.succ := rfl
    have hcast : ell0.castSucc = (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (n + 1)) := rfl
    rw [hsucc, matrixB_mulVec_genEigenvector_succ n ell0, Matrix.mulVec_neg,
      hcast, ih (Nat.lt_of_succ_lt hm)]
    dsimp only [ell0]
    simp [pow_succ]

/-- Non-vanishing of $\mathbf{B}^\ell \mathbf{s}_\ell$ for all $0 \le \ell \le n$. -/
theorem matrixB_pow_mulVec_genEigenvector_ne_zero (n : ℕ) (ell : Fin (n + 1)) :
    ((matrixB n) ^ ell.val).mulVec (genEigenvector n ell) ≠ 0 := by
  rw [matrixB_pow_mulVec_genEigenvector]
  intro h
  have h0 := congr_fun h 0
  simp [pow_ne_zero ell.val (by norm_num : (-1 : ℂ) ≠ 0)] at h0

/-- Annihilation $\mathbf{B}^{\ell+1} \mathbf{s}_\ell = \mathbf{0}$ for all $0 \le \ell \le n$. -/
theorem matrixB_pow_succ_mulVec_genEigenvector (n : ℕ) (ell : Fin (n + 1)) :
    ((matrixB n) ^ (ell.val + 1)).mulVec (genEigenvector n ell) = 0 := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, matrixB_pow_mulVec_genEigenvector, Matrix.mulVec_smul,
    matrixB_mulVec_genEigenvector_zero, smul_zero]

private lemma matrixB_pow_mulVec_genEigenvector_of_lt (n : ℕ) (ell : Fin (n + 1))
    {k : ℕ} (hk : ell.val < k) :
    ((matrixB n) ^ k).mulVec (genEigenvector n ell) = 0 := by
  have hk_eq : k = (k - (ell.val + 1)) + (ell.val + 1) := by omega
  rw [hk_eq, pow_add, ← Matrix.mulVec_mulVec, matrixB_pow_succ_mulVec_genEigenvector,
    Matrix.mulVec_zero]

/-- Linear independence of the generalized eigenvectors $\{\mathbf{s}_0, \ldots, \mathbf{s}_n\}$
over $\mathbb{C}$. -/
theorem genEigenvector_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (genEigenvector n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hdown : ∀ d : ℕ, ∀ ell : Fin (n + 1), n - d ≤ ell.val → g ell = 0 := by
    intro d
    induction d with
    | zero =>
      intro ell hell
      have helleq : ell.val = n := by have := ell.isLt; omega
      have happ := congr_arg ((matrixB n) ^ ell.val).mulVec hg
      rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at happ
      simp_rw [Matrix.mulVec_smul] at happ
      rw [Finset.sum_eq_single ell] at happ
      · exact (smul_eq_zero.mp happ).resolve_right
          (matrixB_pow_mulVec_genEigenvector_ne_zero n ell)
      · intro j _ hj
        have hjlt : j.val < ell.val := by
          have := j.isLt
          have hne : j.val ≠ ell.val := fun h ↦ hj (Fin.ext h)
          omega
        rw [matrixB_pow_mulVec_genEigenvector_of_lt n j hjlt, smul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ ell)).elim
    | succ d ih =>
      intro ell hell
      by_cases hgt : n - d ≤ ell.val
      · exact ih ell hgt
      · have heq_val : ell.val = n - (d + 1) := by omega
        have happ := congr_arg ((matrixB n) ^ ell.val).mulVec hg
        rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at happ
        simp_rw [Matrix.mulVec_smul] at happ
        rw [Finset.sum_eq_single ell] at happ
        · exact (smul_eq_zero.mp happ).resolve_right
            (matrixB_pow_mulVec_genEigenvector_ne_zero n ell)
        · intro j _ hj
          by_cases hjlt : j.val < ell.val
          · rw [matrixB_pow_mulVec_genEigenvector_of_lt n j hjlt, smul_zero]
          · have hjgt : n - d ≤ j.val := by
              have hne : j.val ≠ ell.val := fun h ↦ hj (Fin.ext h)
              omega
            rw [ih j hjgt, zero_smul]
        · intro hmem
          exact (hmem (Finset.mem_univ ell)).elim
  intro ell
  exact hdown n ell (by omega)

/-- Completeness of the generalized eigenvector basis:
$\mathrm{span}_{\mathbb{C}}\{\mathbf{s}_0, \ldots, \mathbf{s}_n\} = \mathbb{C}^{n+1}$. -/
theorem genEigenvector_span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (genEigenvector n)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp (genEigenvector_linearIndependent n)
  rw [Fintype.card_fin] at hcard
  exact hcard.symm.trans (by rw [Module.finrank_pi, Fintype.card_fin])

/-- Nilpotency of the shifted spectral matrix $\mathbf{B}$ of index $n + 1$:
$\mathbf{B}^{n+1} = \mathbf{0}$. -/
theorem matrixB_pow_succ_eq_zero (n : ℕ) :
    (matrixB n) ^ (n + 1) = 0 := by
  have hvec : ∀ v : Fin (n + 1) → ℂ, ((matrixB n) ^ (n + 1)).mulVec v = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℂ (Set.range (genEigenvector n)) := by
      rw [genEigenvector_span_eq_top]
      trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨ell, rfl⟩
      exact matrixB_pow_mulVec_genEigenvector_of_lt n ell ell.isLt
    | zero =>
      exact Matrix.mulVec_zero _
    | add x y _ _ ihx ihy =>
      rw [Matrix.mulVec_add, ihx, ihy, add_zero]
    | smul c x _ ihx =>
      rw [Matrix.mulVec_smul, ihx, smul_zero]
  ext i j
  have hcol := congr_fun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hcol

end

end

end Papers.arxiv_2012_15538
