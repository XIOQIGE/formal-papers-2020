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

public import Papers.arxiv_2012_11493.DifferentialOperators
public import Papers.arxiv_2012_11493.Quadrature

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Counterexamples and Repairs for Compiled-Source Discrepancies in `arXiv:2012.11493`

Compiling counterexamples on genuine canonical carriers ($\alpha = 0$ and general $-1 < \alpha < 1$,
genuine `polyR`, `capFunQ`, `recAlphaR`, `recBetaR`, `capQuadSum`, `capQuadCoeff`,
`TauCeti.Manifold.laplaceBeltrami`, and `TauCeti.Manifold.mgradient`) together with sharp repaired
identities for eight compiled-source discrepancies in `arXiv:2012.11493`:

1. `erratum_lemma2_odd_alpha_normalization` (Lemma 2, lines 220–225): missing normalization ratio
   $\omega_R^{(a, 2k)} / \omega_R^{(a, 2(k-1))}$ in odd recurrence coefficients $\alpha$.
2. `erratum_theorem1_laplace_bandwidth_at_aTilde_three` (Theorem 1, lines 594–595):
   sub-block-bandwidths of $\mathcal{L}^{(a)\to(a+\tilde a)}$ and
   $\mathcal{L}_W^{(a)\to(a-\tilde a)}$ are $(0, 2\tilde a)$ and $(2\tilde a, 0)$, refuted for
   hardcoded $(0, 4)$ and $(4, 0)$ at $\tilde a = 3$.
3. `erratum_block_bandwidth_inequality_reversed` (Section 2.2, lines 314–316): reversed
   block-bandwidth inequality refuted by $J_z^{(0)}$ at block $(0, 0)$ ($\alpha_0^{(0, 0)} = 1/2$).
4. `erratum_eta0_index_collision_at_n_one` (Section 2.3, lines 506–511): 1-based branches
   $j = 2(2n + 1)$ and $j = 3(2n + 1) - 3$ collide at $j = 6$ when $n = 1$, missing row $7$.
5. `erratum_section5_boundary_lifting_laplacian` (Section 5.2, lines 1207–1210): omitted
   colatitudinal $\varphi$-derivative in $\Delta_S c(x, y)$, refuted at
   $c(x, y) = x = Q_{1, 1, 0}^{(1)}$ and $p = (\sqrt{3}/2, 0, 1/2) \in \Omega$.
6. `erratum_eqn_woplaplacian_rho_exponent` (`\label{eqn:woplaplacian}`, line 699): radial
   $\rho$-exponent $k + 1$ instead of $k + 2$ in $a(a - 1) R_{n - k}^{(a, 2k)}(z)
   w_R^{(a - 2, k + 2)}(z)$, refuted at $a = 2, n = k = i = 0$ and $p = (\sqrt{3}/2, 0, 1/2)$.
7. `erratum_section4_3_quadrature_coeff_normalization_and_degree` (Section 4.3, lines 1018–1021):
   extraneous factor of $1/2$ in line 1018, omitted radial weight $w_j^{(t)}$ in line 1019, and
   degree threshold $2 M_1 - 1 \ge N, M_2 - 1 \ge N$ instead of $2 M_1 - 1 \ge 2 N,
   2 M_2 - 1 \ge 2 N$ in line 1021.
8. `erratum_biharmonic_normal_vector` (Section 3.1, lines 841–843; Section 5.3, lines 1220–1224):
   states the boundary unit normal on $\partial\Omega = \{z = \alpha\} \cap \mathbb{S}^2$ as the
   ambient sphere normal $\mathbf{n}(\mathbf{x}) = \mathbf{x} / \|\mathbf{x}\| = \mathbf{x}$ rather
   than the intrinsic outward unit conormal $\bm{\nu}(\mathbf{x}) \in T_{\mathbf{x}}\mathbb{S}^2$.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`): lines 220–225, 314–316,
506–511, 594–595, 698–701, 841–843, 1018–1021, 1207–1210, and 1220–1224.

-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped Manifold Matrix Polynomial Real

namespace Papers.arxiv_2012_11493

/-! ### Shared helpers for low-degree basis functions, hemisphere integrals, and Laplacian -/

private lemma capFunQ_000 (x : EuclideanSpace ℝ (Fin 3)) : capFunQ 0 0 0 0 0 x = Y0 := by
  rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR]
  have hR : polyR 0 0 0 0 = 1 := polyR_zero (by norm_num) (by norm_num) le_rfl le_rfl
  have hH : circHarmHomog 0 0 = MvPolynomial.C Y0 := rfl
  simp [hR, hH]

private lemma capFunQ_a110 {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin 3)) :
    capFunQ 0 a 1 1 0 x = x 0 := by
  rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR]
  have hR : polyR 0 a 2 0 = 1 := polyR_zero (by norm_num) (by norm_num) ha (by norm_num)
  have hH : circHarmHomog 1 0 = MvPolynomial.X 0 := rfl
  simp [hR, hH]

private lemma capFunQ_0111 (x : EuclideanSpace ℝ (Fin 3)) : capFunQ 0 0 1 1 1 x = x 1 := by
  rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR]
  have hR : polyR 0 0 2 0 = 1 := polyR_zero (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hH : circHarmHomog 1 1 = MvPolynomial.X 1 := rfl
  simp [hR, hH]

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * Real.cos θ = π := by
  simpa [circHarmAngle_succ_zero] using
    integral_circHarmAngle_mul (k := 1) (j := 1) (i := 0) (h := 0) (by decide) (by decide)

private lemma integral_hemisphere_poly_mul_x_sq {a : ℝ} (ha : 0 ≤ a) (p : ℝ[X]) :
    ∫ u in sphericalCap 0,
        (p.eval ((u : EuclideanSpace ℝ (Fin 3)) 2) * (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
        weightR 0 a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      π * ∫ z in (0 : ℝ)..1, p.eval z * (1 - z ^ 2) * weightR 0 a 0 z := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ p.eval (x 2) * x 0 ^ 2) :=
    (p.continuous.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).mul
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2)
  rw [integral_sphericalCap_mul_weight_eq (by norm_num) (by norm_num) hcont
    (continuousOn_weightR ha le_rfl)]
  have hinner : EqOn
      (fun z : ℝ ↦ (∫ θ in (0 : ℝ)..(2 * π),
        p.eval (capParamZ z θ 2) * capParamZ z θ 0 ^ 2) * weightR 0 a 0 z)
      (fun z : ℝ ↦ π * (p.eval z * (1 - z ^ 2) * weightR 0 a 0 z)) (uIcc 0 1) := fun z hz ↦ by
    dsimp only; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have hfn : (fun θ : ℝ ↦ p.eval (capParamZ z θ 2) * capParamZ z θ 0 ^ 2) =
        fun θ : ℝ ↦ (p.eval z * rho z ^ 2) * (Real.cos θ * Real.cos θ) := by
      ext θ; simp only [capParamZ_zero, capParamZ_two]; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_cos_sq_two_pi,
      rho_sq (by linarith [hz.1]) hz.2]; ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]

private lemma capInner_z_mul_capFunQ {n₁ k₁ n₂ k₂ : ℕ} {i₁ i₂ : Fin 2}
    (hi₁ : k₁ = 0 → i₁ = 0) (hi₂ : k₂ = 0 → i₂ = 0) :
    capInner 0 0 (fun x ↦ x 2 * capFunQ 0 0 n₁ k₁ i₁ x) (capFunQ 0 0 n₂ k₂ i₂) =
      if k₁ = k₂ ∧ i₁ = i₂ then
        π * ∫ z in (0 : ℝ)..1,
          (X * polyR 0 0 ((2 * k₂ : ℕ) : ℝ) (n₁ - k₂)).eval z *
          (polyR 0 0 ((2 * k₂ : ℕ) : ℝ) (n₂ - k₂)).eval z *
          weightR 0 0 ((2 * k₂ : ℕ) : ℝ) z
      else 0 := by
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 * capFunQ 0 0 n₁ k₁ i₁ x) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.mul (continuous_capFunQ 0 0 n₁ k₁ i₁)
  rw [capInner_eq_iterated_z_theta (by norm_num) (by norm_num) le_rfl hf
    (continuous_capFunQ 0 0 n₂ k₂ i₂)]
  have hstep : ∀ z : ℝ, (∫ θ in (0 : ℝ)..(2 * π),
        (capParamZ z θ 2 * capFunQ 0 0 n₁ k₁ i₁ (capParamZ z θ)) *
          capFunQ 0 0 n₂ k₂ i₂ (capParamZ z θ)) * weightR 0 0 0 z =
      (z * (polyR 0 0 ((2 * k₁ : ℕ) : ℝ) (n₁ - k₁)).eval z *
        (polyR 0 0 ((2 * k₂ : ℕ) : ℝ) (n₂ - k₂)).eval z *
        (rho z ^ (k₁ + k₂) * weightR 0 0 0 z)) *
      (∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k₁ i₁ θ * circHarmAngle k₂ i₂ θ) := fun z ↦ by
    have hfn : (fun θ : ℝ ↦ (capParamZ z θ 2 * capFunQ 0 0 n₁ k₁ i₁ (capParamZ z θ)) *
          capFunQ 0 0 n₂ k₂ i₂ (capParamZ z θ)) =
        fun θ : ℝ ↦ (z * (polyR 0 0 ((2 * k₁ : ℕ) : ℝ) (n₁ - k₁)).eval z *
            (polyR 0 0 ((2 * k₂ : ℕ) : ℝ) (n₂ - k₂)).eval z * rho z ^ (k₁ + k₂)) *
          (circHarmAngle k₁ i₁ θ * circHarmAngle k₂ i₂ θ) := by
      ext θ; rw [capParamZ_two, capFunQ_capParamZ, capFunQ_capParamZ, pow_add]; ring
    rw [hfn, intervalIntegral.integral_const_mul]; ring
  simp_rw [hstep, intervalIntegral.integral_mul_const, integral_circHarmAngle_mul hi₁ hi₂]
  split_ifs with hkj
  · rcases hkj with ⟨rfl, rfl⟩; rw [mul_comm]; congr 1
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [eval_mul, eval_X, mul_one, weightR_def, sub_zero, Real.rpow_zero, one_mul,
      Real.rpow_natCast, show k₁ + k₁ = 2 * k₁ by omega]
  · simp

private lemma integral_sin_sq_mul_circHarmAngle {m : ℕ} {i : Fin 2} (hi : m = 0 → i = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ ^ 2 * circHarmAngle m i θ =
      (if m = 0 ∧ i = 0 then Y0 * π else 0) - (if m = 2 ∧ i = 0 then π / 2 else 0) := by
  have hfn : (fun θ : ℝ ↦ Real.sin θ ^ 2 * circHarmAngle m i θ) =
      fun θ : ℝ ↦ Y0 * (circHarmAngle 0 0 θ * circHarmAngle m i θ) -
        (1 / 2 : ℝ) * (circHarmAngle 2 0 θ * circHarmAngle m i θ) := by
    ext θ; have hY : Y0 * Y0 = 1 / 2 := by rw [← sq, Y0_sq]
    have hsin : Real.sin θ ^ 2 = Y0 * Y0 - (1 / 2 : ℝ) * Real.cos (2 * θ) := by
      linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ, hY]
    rw [circHarmAngle_zero_zero, circHarmAngle_succ_zero]; push_cast; rw [hsin]; ring
  have hcY : Continuous (circHarmAngle m i) := by
    cases m with
    | zero => fin_cases i <;> exact continuous_const
    | succ k => fin_cases i <;>
        [exact Real.continuous_cos.comp (continuous_const.mul continuous_id);
         exact Real.continuous_sin.comp (continuous_const.mul continuous_id)]
  have hi1 : IntervalIntegrable (fun θ ↦ Y0 * (circHarmAngle 0 0 θ * circHarmAngle m i θ))
      volume 0 (2 * π) := (continuous_const.mul (continuous_const.mul hcY)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ ↦ (1 / 2 : ℝ) * (circHarmAngle 2 0 θ * circHarmAngle m i θ)) volume 0 (2 * π) :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      hcY)).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_circHarmAngle_mul (k := 0) (j := m) (i := 0) (h := i) (fun _ ↦ rfl) hi,
    integral_circHarmAngle_mul (k := 2) (j := m) (i := 0) (h := i) (by decide) hi]
  by_cases h0 : m = 0 ∧ i = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · by_cases h2 : m = 2 ∧ i = 0
    · rcases h2 with ⟨rfl, rfl⟩; simp; ring
    · have h0' : ¬ (0 = m ∧ (0 : Fin 2) = i) := fun h ↦ h0 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬ (2 = m ∧ (0 : Fin 2) = i) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
      simp [h0, h2, h0', h2']

private lemma integral_poly_mul_polyR_eq {b : ℝ} (hb : 0 ≤ b) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    ∫ z in (0 : ℝ)..1, p.eval z * (polyR 0 0 b n).eval z * weightR 0 0 b z =
      (p.coeff n / (polyR 0 0 b n).leadingCoeff) * omegaR 0 0 b := by
  set Rn : ℝ[X] := polyR 0 0 b n; set κ : ℝ := Rn.leadingCoeff
  have hκ_pos : 0 < κ := leadingCoeff_polyR_pos (by norm_num) (by norm_num) le_rfl hb n
  have hRn_deg : Rn.natDegree = n := natDegree_polyR (by norm_num) (by norm_num) le_rfl hb n
  let s : ℝ[X] := p - C (p.coeff n / κ) * Rn
  have hs_le : s.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans
    (max_le hp <| Polynomial.natDegree_mul_le.trans (by simp [hRn_deg]))
  have hs_cn : s.coeff n = 0 := by
    have hRn_cn : Rn.coeff n = κ := by rw [← hRn_deg]; rfl
    simp only [s, coeff_sub, coeff_C_mul, hRn_cn]; field_simp [hκ_pos.ne']; ring
  have hs_lt : s = 0 ∨ s.natDegree < n := by
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · refine Or.inr (lt_of_le_of_ne hs_le fun heq ↦ hs0 (Polynomial.leadingCoeff_eq_zero.mp ?_))
      rw [Polynomial.leadingCoeff, heq, hs_cn]
  have horth := integral_eval_mul_polyR_eq_zero_of_natDegree_lt
    (α := 0) (a := 0) (b := b) (by norm_num) (by norm_num) le_rfl hb hs_lt
  have hcongr : EqOn (fun z : ℝ ↦ p.eval z * Rn.eval z * weightR 0 0 b z)
      (fun z : ℝ ↦ s.eval z * Rn.eval z * weightR 0 0 b z +
        (p.coeff n / κ) * (Rn.eval z * Rn.eval z * weightR 0 0 b z)) (uIcc 0 1) := fun z _ ↦ by
    simp only [s, eval_sub, eval_mul, eval_C]; ring
  have hi1 : IntervalIntegrable (fun z ↦ s.eval z * Rn.eval z * weightR 0 0 b z) volume 0 1 := by
    simpa [eval_mul] using intervalIntegrable_eval_mul_weightR (α := 0) (a := 0) (b := b)
      (by norm_num) le_rfl hb (s * Rn)
  have hi2 : IntervalIntegrable (fun z ↦ Rn.eval z * Rn.eval z * weightR 0 0 b z) volume 0 1 := by
    simpa [eval_mul] using intervalIntegrable_eval_mul_weightR (α := 0) (a := 0) (b := b)
      (by norm_num) le_rfl hb (Rn * Rn)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul, horth, zero_add,
    integral_polyR_mul (by norm_num) (by norm_num) le_rfl hb n n]
  simp

/-- Intrinsic spherical Laplace--Beltrami formula for $u \mapsto p(z)\, x$ on $\mathbb{S}^2$:
$\Delta_{\mathbb{S}^2}(p(z)\, x) = \bigl[(1 - z^2) p''(z) - 4 z p'(z) - 2 p(z)\bigr] x$. -/
theorem laplaceBeltrami_poly_mul_x (p : ℝ[X])
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 2)
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        p.eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) u =
      ((1 - (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) *
          (Polynomial.derivative (Polynomial.derivative p)).eval
            ((u : EuclideanSpace ℝ (Fin 3)) 2) -
        4 * (u : EuclideanSpace ℝ (Fin 3)) 2 *
          (Polynomial.derivative p).eval ((u : EuclideanSpace ℝ (Fin 3)) 2) -
        2 * p.eval ((u : EuclideanSpace ℝ (Fin 3)) 2)) *
        (u : EuclideanSpace ℝ (Fin 3)) 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hcm : ∀ q : ℝ[X], ContMDiff (𝓡 2) 𝓘(ℝ) 2
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        q.eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) := fun q ↦ by
    have heq : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        q.eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) =
        MvPolynomial.sphereEval (Polynomial.aeval (MvPolynomial.X 2) q * MvPolynomial.X 0) := by
      ext w; simp [MvPolynomial.sphereEval_apply, eval_poly_aeval]
    rw [heq]; exact (MvPolynomial.contMDiff_sphereEval _).of_le (by simp)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (p + q).eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) =
        (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          p.eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) +
        (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          q.eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) := by
      ext w; simp [add_mul]
    rw [hadd, TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) (hcm p) (hcm q) u, hp, hq]
    simp only [Polynomial.derivative_add, eval_add]; ring
  | monomial m c =>
    let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.C c * MvPolynomial.X 2 ^ m * MvPolynomial.X 0
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ MvPolynomial.eval y P
    have hFeq : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (Polynomial.monomial m c).eval ((w : EuclideanSpace ℝ (Fin 3)) 2) *
          (w : EuclideanSpace ℝ (Fin 3)) 0) = F ∘ Subtype.val := by
      ext w; simp [F, P, eval_monomial]
    have hF : ContDiff ℝ 2 F :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap P).contDiff
    have hhom : ∀ t : ℝ, 0 < t → F (t • (u : EuclideanSpace ℝ (Fin 3))) =
        t ^ (m + 1) * F (u : EuclideanSpace ℝ (Fin 3)) := fun t _ ↦ by
      simp [F, P, PiLp.smul_apply, smul_eq_mul, mul_pow]; ring
    rw [hFeq, TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous (n := 2) (ℓ := m + 1)
      hF.contDiffAt hhom]
    have hΔ : Laplacian.laplacian F (u : EuclideanSpace ℝ (Fin 3)) =
        c * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (u : EuclideanSpace ℝ (Fin 3)) 2 ^ (m - 2) *
          (u : EuclideanSpace ℝ (Fin 3)) 0 := by
      change Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval y P) _ = _
      rw [MvPolynomial.laplacian_eval_euclidean P, MvPolynomial.laplacian_apply, Fin.sum_univ_three]
      have h0 : MvPolynomial.pderiv (0 : Fin 3) P = MvPolynomial.C c * MvPolynomial.X 2 ^ m := by
        simp [P, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
      have h00 : MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv 0 P) = 0 := by
        rw [h0]; simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
      have h1 : MvPolynomial.pderiv (1 : Fin 3) P = 0 := by
        simp [P, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
      have h2 : MvPolynomial.pderiv (2 : Fin 3) P =
          MvPolynomial.C c * (m • MvPolynomial.X 2 ^ (m - 1)) * MvPolynomial.X 0 := by
        simp [P, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X]; ring
      have h22 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv 2 P) =
          MvPolynomial.C c * (m • ((m - 1) • MvPolynomial.X 2 ^ (m - 2))) * MvPolynomial.X 0 := by
        rw [h2]
        simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Nat.sub_sub]; ring
      rw [h00, h1, map_zero, h22]
      simp only [map_mul, map_pow, map_natCast, MvPolynomial.eval_C, MvPolynomial.eval_X,
        zero_add, nsmul_eq_mul]; ring
    rw [hΔ]
    simp only [F, P, Polynomial.derivative_monomial, eval_monomial, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.sub_sub]
    rcases m with _ | _ | k <;> [ (simp; ring); (simp; ring); (push_cast; ring) ]

/-! ### Erratum 1: Odd $\alpha_{n, k, j}^{(a)}$ normalization in Lemma 2 (lines 220–225) -/

/-- Counterexample and repair for the odd recurrence normalization on the upper hemisphere: at
$\alpha = 0, a = 0, n = 1, k = 1, i = 0$, omitting the ratio
$\omega_R^{(0, 2)} / \omega_R^{(0, 0)}$ gives $Y_0$, whereas the exact coefficient is
$(\omega_R^{(0, 2)} / \omega_R^{(0, 0)}) Y_0 = \frac{2}{3} Y_0 \ne Y_0$. -/
theorem erratum_lemma2_odd_alpha_normalization :
    Y0 * innerR 0 0 2 (polyR 0 0 2 0) (polyR 0 0 0 0) = Y0 ∧
      capInner 0 0 (fun x ↦ x 0 * capFunQ 0 0 1 1 0 x) (capFunQ 0 0 0 0 0) /
        (π * omegaR 0 0 0) = (2 / 3 : ℝ) * Y0 ∧ (2 / 3 : ℝ) * Y0 ≠ Y0 ∧
      capInner 0 0 (fun x ↦ x 0 * capFunQ 0 0 1 1 0 x) (capFunQ 0 0 0 0 0) /
        (π * omegaR 0 0 0) = (omegaR 0 0 2 / omegaR 0 0 0) *
          (Y0 * innerR 0 0 2 (polyR 0 0 2 0) (polyR 0 0 0 0)) := by
  have hlit : Y0 * innerR 0 0 2 (polyR 0 0 2 0) (polyR 0 0 0 0) = Y0 := by
    rw [polyR_zero (by norm_num) (by norm_num) le_rfl (by norm_num),
      polyR_zero (by norm_num) (by norm_num) le_rfl le_rfl,
      innerR_one_one (by norm_num) (by norm_num) le_rfl (by norm_num), mul_one]
  have hexact : capInner 0 0 (fun x ↦ x 0 * capFunQ 0 0 1 1 0 x) (capFunQ 0 0 0 0 0) /
      (π * omegaR 0 0 0) = (2 / 3 : ℝ) * Y0 := by
    rw [capInner_def, setIntegral_congr_fun (measurableSet_sphericalCap 0)
      (g := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((C Y0).eval ((u : EuclideanSpace ℝ (Fin 3)) 2) * (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
          weightR 0 0 0 ((u : EuclideanSpace ℝ (Fin 3)) 2))
      (fun u _ ↦ by dsimp only; rw [capFunQ_a110 le_rfl, capFunQ_000, eval_C]; ring),
      integral_hemisphere_poly_mul_x_sq le_rfl (C Y0)]
    have hz : EqOn (fun z : ℝ ↦ (C Y0).eval z * (1 - z ^ 2) * weightR 0 0 0 z)
        (fun z : ℝ ↦ Y0 * weightR 0 0 2 z) (uIcc 0 1) := fun z hz ↦ by
      dsimp only; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
      rw [eval_C, weightR_zero_zero, mul_one, weightR_def, sub_zero, Real.rpow_zero, one_mul,
        Real.rpow_two, rho_sq (by linarith [hz.1]) hz.2]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_const_mul, ← omegaR_def,
      omegaR_zero_zero_two, omegaR_zero_zero_zero]
    have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  refine ⟨hlit, hexact, by linarith [Y0_pos], ?_⟩
  rw [hlit, hexact, omegaR_zero_zero_two, omegaR_zero_zero_zero]; ring

/-! ### Erratum 2: Sub-block-bandwidths of $\mathcal{L}^{(a)\to(a+\tilde a)}$ and
$\mathcal{L}_W^{(a)\to(a-\tilde a)}$ at $\tilde a = 3$ (Theorem 1, lines 594–595) -/

/-- Radial Sturm--Liouville operator $L_1(p)(z) = (1 - z^2) p''(z) - 4 z p'(z) - 2 p(z)$
appearing in $\Delta_{\mathbb{S}^2}(p(z)\, x) = L_1(p)(z)\, x$. -/
noncomputable def sturmOp1 (p : ℝ[X]) : ℝ[X] :=
  (1 - X ^ 2) * Polynomial.derivative (Polynomial.derivative p) -
    C 4 * X * Polynomial.derivative p - C 2 * p

private lemma sturmOp1_X_cube : sturmOp1 (X ^ 3) = C 6 * X - C 20 * X ^ 3 := by
  have hd1 : Polynomial.derivative ((X : ℝ[X]) ^ 3) = C 3 * X ^ 2 := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]; simp [map_ofNat]
  have hd2 : Polynomial.derivative (Polynomial.derivative ((X : ℝ[X]) ^ 3)) = C 6 * X := by
    rw [hd1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    simp only [Nat.cast_ofNat, C_ofNat]; ring
  rw [sturmOp1, hd2, hd1]; simp only [C_ofNat]; ring

private lemma integral_laplace_poly_mul_x {a : ℝ} (ha : 0 ≤ a) (p q : ℝ[X]) :
    ∫ u in sphericalCap 0,
        TauCeti.Manifold.laplaceBeltrami (𝓡 2)
          (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            p.eval ((w : EuclideanSpace ℝ (Fin 3)) 2) * (w : EuclideanSpace ℝ (Fin 3)) 0) u *
        (q.eval ((u : EuclideanSpace ℝ (Fin 3)) 2) * (u : EuclideanSpace ℝ (Fin 3)) 0) *
        weightR 0 a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      π * ∫ z in (0 : ℝ)..1, (sturmOp1 p).eval z * q.eval z * (1 - z ^ 2) * weightR 0 a 0 z := by
  rw [setIntegral_congr_fun (measurableSet_sphericalCap 0)
    (g := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((sturmOp1 p * q).eval ((u : EuclideanSpace ℝ (Fin 3)) 2) *
        (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) * weightR 0 a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2))
    (fun u _ ↦ by
      dsimp only; rw [laplaceBeltrami_poly_mul_x p u]
      simp only [sturmOp1, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C]; ring),
    integral_hemisphere_poly_mul_x_sq ha (sturmOp1 p * q)]
  simp only [eval_mul]

private lemma integral_sturmOp1_mul_cube (p : ℝ[X]) :
    ∫ z in (0 : ℝ)..1, (sturmOp1 p).eval z * z ^ 3 * (1 - z ^ 2) =
      ∫ z in (0 : ℝ)..1, p.eval z * (sturmOp1 (X ^ 3)).eval z * (1 - z ^ 2) := by
  let G : ℝ[X] :=
    (1 - X * X) * (1 - X * X) * (Polynomial.derivative p * (X * X * X) - p * (C 3 * (X * X)))
  have hG' : G.derivative = (sturmOp1 p * X ^ 3 - p * sturmOp1 (X ^ 3)) * (1 - X ^ 2) := by
    dsimp only [G]; rw [sturmOp1_X_cube, sturmOp1]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_C]
    simp only [C_ofNat]; ring
  have hzero : ∫ z in (0 : ℝ)..1, G.derivative.eval z = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ G.hasDerivAt z)
      (G.derivative.continuous.intervalIntegrable 0 1)]; simp [G]
  have hsplit : (fun z ↦ G.derivative.eval z) = fun z ↦
      (sturmOp1 p).eval z * z ^ 3 * (1 - z ^ 2) -
        p.eval z * (sturmOp1 (X ^ 3)).eval z * (1 - z ^ 2) := by
    ext z; rw [hG']; simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_X]; ring
  rw [hsplit, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun z ↦ (sturmOp1 p).eval z * z ^ 3 * (1 - z ^ 2)).intervalIntegrable
      0 1)
    ((by fun_prop : Continuous fun z ↦ p.eval z * (sturmOp1 (X ^ 3)).eval z *
      (1 - z ^ 2)).intervalIntegrable 0 1)] at hzero
  linarith

private lemma integral_polyR_three_mul_sturm_cube_eq :
    ∫ z in (0 : ℝ)..1, (polyR 0 0 2 3).eval z * (sturmOp1 (X ^ 3)).eval z * (1 - z ^ 2) =
      -(20 / (polyR 0 0 2 3).leadingCoeff) * omegaR 0 0 2 := by
  have hdeg : (sturmOp1 (X ^ 3)).natDegree ≤ 3 := by
    rw [sturmOp1_X_cube]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by simp)) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hc3 : (sturmOp1 (X ^ 3)).coeff 3 = -20 := by
    rw [sturmOp1_X_cube]; simp [coeff_C_mul, coeff_X_pow]
  have hcongr : EqOn (fun z : ℝ ↦ (polyR 0 0 2 3).eval z * (sturmOp1 (X ^ 3)).eval z * (1 - z ^ 2))
      (fun z : ℝ ↦ (sturmOp1 (X ^ 3)).eval z * (polyR 0 0 2 3).eval z * weightR 0 0 2 z)
      (uIcc 0 1) := fun z hz ↦ by
    dsimp only; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have hw : weightR 0 0 2 z = 1 - z ^ 2 := by
      simpa [weightR_def, Real.rpow_two] using rho_sq (by linarith [hz.1]) hz.2
    rw [hw]; ring
  rw [intervalIntegral.integral_congr hcongr, integral_poly_mul_polyR_eq (by norm_num) hdeg, hc3]
  ring

private lemma weightR_030_eq_cube (z : ℝ) : weightR 0 3 0 z = z ^ 3 := by
  rw [weightR_def, sub_zero, Real.rpow_zero, mul_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Counterexample to fixed sub-block-bandwidths $(0, 4)$ and $(4, 0)$ for the surface Laplacian
operators: at $\alpha = 0$, Fourier mode $k = 1$, and $\tilde a = 3 \ge 2$, the $(m = 1, n = 4)$
entry of $\mathcal{L}^{(0)\to(3)}$ (sub-block offset $+6 > 4$) and the $(m = 4, n = 1)$ entry of
$\mathcal{L}_W^{(3)\to(0)}$ (sub-block offset $-6 < -4$) are both strictly nonzero. -/
theorem erratum_theorem1_laplace_bandwidth_at_aTilde_three :
    let cUnweighted : ℝ :=
      (π * omegaR 0 3 2)⁻¹ *
        ∫ u in sphericalCap 0,
          TauCeti.Manifold.laplaceBeltrami (𝓡 2)
            (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              capFunQ 0 0 4 1 0 (w : EuclideanSpace ℝ (Fin 3))) u *
          capFunQ 0 3 1 1 0 (u : EuclideanSpace ℝ (Fin 3)) *
          weightR 0 3 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    let cWeighted : ℝ :=
      (π * omegaR 0 0 2)⁻¹ *
        ∫ u in sphericalCap 0,
          TauCeti.Manifold.laplaceBeltrami (𝓡 2)
            (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              weightR 0 3 0 ((w : EuclideanSpace ℝ (Fin 3)) 2) *
                capFunQ 0 3 1 1 0 (w : EuclideanSpace ℝ (Fin 3))) u *
          capFunQ 0 0 4 1 0 (u : EuclideanSpace ℝ (Fin 3)) *
          weightR 0 0 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    let r1 : Fin (modeBlockSize 4 1) :=
      modeIdxEquiv 4 1 (by decide) ⟨⟨⟨1, 1, 0, le_rfl, by decide⟩, by decide⟩, rfl⟩
    let r4 : Fin (modeBlockSize 4 1) :=
      modeIdxEquiv 4 1 (by decide) ⟨⟨⟨4, 1, 0, by decide, by decide⟩, le_rfl⟩, rfl⟩
    cUnweighted ≠ 0 ∧ cWeighted ≠ 0 ∧
      (r4.1 : ℤ) - (r1.1 : ℤ) = 6 ∧ (r1.1 : ℤ) - (r4.1 : ℤ) = -6 ∧
      (∀ M : Matrix (Fin (modeBlockSize 4 1)) (Fin (modeBlockSize 4 1)) ℝ,
        M r1 r4 = cUnweighted → ¬ HasBandwidth M 0 4) ∧
      (∀ M : Matrix (Fin (modeBlockSize 4 1)) (Fin (modeBlockSize 4 1)) ℝ,
        M r4 r1 = cWeighted → ¬ HasBandwidth M 4 0) := by
  intro cUnweighted cWeighted r1 r4
  have hQ4 : ∀ x : EuclideanSpace ℝ (Fin 3),
      capFunQ 0 0 4 1 0 x = (polyR 0 0 2 3).eval (x 2) * x 0 := fun x ↦ by
    have hH : circHarmHomog 1 0 = MvPolynomial.X 0 := rfl
    rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR, hH]; simp
  have hκ_pos : 0 < (polyR 0 0 2 3).leadingCoeff :=
    leadingCoeff_polyR_pos (by norm_num) (by norm_num) le_rfl (by norm_num) 3
  have hω32_pos : 0 < omegaR 0 3 2 :=
    omegaR_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hω02_pos : 0 < omegaR 0 0 2 :=
    omegaR_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hc1_eq : cUnweighted =
      -(20 / (polyR 0 0 2 3).leadingCoeff) * (omegaR 0 0 2 / omegaR 0 3 2) := by
    have hfun : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        capFunQ 0 0 4 1 0 (w : EuclideanSpace ℝ (Fin 3))) =
        fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (polyR 0 0 2 3).eval ((w : EuclideanSpace ℝ (Fin 3)) 2) *
          (w : EuclideanSpace ℝ (Fin 3)) 0 := funext fun w ↦ hQ4 w
    have hq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        capFunQ 0 3 1 1 0 (u : EuclideanSpace ℝ (Fin 3)) =
          (1 : ℝ[X]).eval ((u : EuclideanSpace ℝ (Fin 3)) 2) *
            (u : EuclideanSpace ℝ (Fin 3)) 0 := fun u ↦ by rw [capFunQ_a110 (by norm_num)]; simp
    dsimp only [cUnweighted]; simp_rw [hfun, hq]
    rw [integral_laplace_poly_mul_x (by norm_num) (polyR 0 0 2 3) 1]
    have hz : EqOn (fun z : ℝ ↦ (sturmOp1 (polyR 0 0 2 3)).eval z * (1 : ℝ[X]).eval z *
          (1 - z ^ 2) * weightR 0 3 0 z)
        (fun z : ℝ ↦ (sturmOp1 (polyR 0 0 2 3)).eval z * z ^ 3 * (1 - z ^ 2)) (uIcc 0 1) :=
      fun z _ ↦ by dsimp only; rw [eval_one, weightR_030_eq_cube]; ring
    rw [intervalIntegral.integral_congr hz, integral_sturmOp1_mul_cube,
      integral_polyR_three_mul_sturm_cube_eq]
    have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi, hω32_pos.ne']
  have hc2_eq : cWeighted = -(20 / (polyR 0 0 2 3).leadingCoeff) := by
    have hfun : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        weightR 0 3 0 ((w : EuclideanSpace ℝ (Fin 3)) 2) *
          capFunQ 0 3 1 1 0 (w : EuclideanSpace ℝ (Fin 3))) =
        fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ((X : ℝ[X]) ^ 3).eval ((w : EuclideanSpace ℝ (Fin 3)) 2) *
          (w : EuclideanSpace ℝ (Fin 3)) 0 := by
      ext w; rw [weightR_030_eq_cube, capFunQ_a110 (by norm_num)]; simp
    dsimp only [cWeighted]; simp_rw [hfun, hQ4]
    rw [integral_laplace_poly_mul_x le_rfl (X ^ 3) (polyR 0 0 2 3)]
    have hz : EqOn (fun z : ℝ ↦ (sturmOp1 (X ^ 3)).eval z * (polyR 0 0 2 3).eval z *
          (1 - z ^ 2) * weightR 0 0 0 z)
        (fun z : ℝ ↦ (polyR 0 0 2 3).eval z * (sturmOp1 (X ^ 3)).eval z * (1 - z ^ 2))
        (uIcc 0 1) := fun z _ ↦ by dsimp only; rw [weightR_zero_zero]; ring
    rw [intervalIntegral.integral_congr hz, integral_polyR_three_mul_sturm_cube_eq]
    have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi, hω02_pos.ne']
  have hc1_ne : cUnweighted ≠ 0 := by
    rw [hc1_eq]
    have := mul_pos (div_pos (by norm_num : (0 : ℝ) < 20) hκ_pos) (div_pos hω02_pos hω32_pos)
    linarith
  have hc2_ne : cWeighted ≠ 0 := by
    rw [hc2_eq]; have := div_pos (by norm_num : (0 : ℝ) < 20) hκ_pos; linarith
  have hr1 : r1.1 = 0 := modeIdxEquiv_pos_apply 4 1 1 0 le_rfl le_rfl (by decide)
  have hr4 : r4.1 = 6 := modeIdxEquiv_pos_apply 4 1 4 0 le_rfl (by decide) le_rfl
  refine ⟨hc1_ne, hc2_ne, by omega, by omega,
    fun M hM hbw ↦ by have ⟨_, hU⟩ := hbw r1 r4 (by rwa [hM]); omega,
    fun M hM hbw ↦ by have ⟨hL, _⟩ := hbw r4 r1 (by rwa [hM]); omega⟩

/-! ### Erratum 3: Reversed block-bandwidth inequality (Section 2.2, lines 314–316) -/

/-- Reversed block-bandwidth condition $A_{i, j} = 0$ for $-L \le j - i \le U$. -/
def LiteralReversedBlockBandwidth {R C : ℕ → ℕ}
    (M : ∀ i j : ℕ, Matrix (Fin (R i)) (Fin (C j)) ℝ) (L U : ℕ) : Prop :=
  ∀ i j : ℕ, -(L : ℤ) ≤ (j : ℤ) - (i : ℤ) → (j : ℤ) - (i : ℤ) ≤ (U : ℤ) → M i j = 0

/-- Exact $(i, j)$ block of the $z$-multiplication Jacobi matrix $J_z^{(0)}$ at $\alpha = 0$
in the degree-grouped ordering `degIdxEquiv`. -/
noncomputable def jzBlockZero (i j : ℕ) : Matrix (Fin (2 * i + 1)) (Fin (2 * j + 1)) ℝ :=
  fun r c ↦
    let idxI := ((degIdxEquiv i).symm r).1; let idxJ := ((degIdxEquiv j).symm c).1
    capInner 0 0 (fun x ↦ x 2 * capFunQ 0 0 idxI.n idxI.k idxI.i x)
      (capFunQ 0 0 idxJ.n idxJ.k idxJ.i) / (π * omegaR 0 0 ((2 * idxJ.k : ℕ) : ℝ))

private lemma integral_X_mul_one_weightR_zero :
    ∫ z in (0 : ℝ)..1, (X : ℝ[X]).eval z * (1 : ℝ[X]).eval z * weightR 0 0 0 z = 1 / 2 := by
  have hcongr : EqOn (fun x : ℝ ↦ (X : ℝ[X]).eval x * (1 : ℝ[X]).eval x * weightR 0 0 0 x)
      (fun x : ℝ ↦ x ^ 1) (uIcc 0 1) := fun x _ ↦ by simp [weightR_zero_zero]
  rw [intervalIntegral.integral_congr hcongr, integral_pow]; norm_num

theorem recAlphaR_zero_zero_zero_zero : recAlphaR 0 0 0 0 = 1 / 2 := by
  have hrec := X_mul_polyR_zero (α := 0) (a := 0) (b := 0) (by norm_num) (by norm_num) le_rfl le_rfl
  have hinner := congrArg (fun p ↦ innerR 0 0 0 p (polyR 0 0 0 0)) hrec
  rw [innerR_add_left (by norm_num) le_rfl le_rfl, innerR_C_mul_left, innerR_C_mul_left,
    innerR_polyR (by norm_num) (by norm_num) le_rfl le_rfl 1 0,
    innerR_polyR (by norm_num) (by norm_num) le_rfl le_rfl 0 0] at hinner
  simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one] at hinner
  rw [← hinner, polyR_zero (by norm_num) (by norm_num) le_rfl le_rfl, mul_one,
    innerR_def, omegaR_zero_zero_zero, inv_one, one_mul, integral_X_mul_one_weightR_zero]

private lemma integral_X_mul_polyR_eq_zero_of_gap {b : ℝ} (hb : 0 ≤ b) {m n : ℕ}
    (hgap : m + 1 < n ∨ n + 1 < m) :
    ∫ z in (0 : ℝ)..1, (X * polyR 0 0 b m).eval z * (polyR 0 0 b n).eval z * weightR 0 0 b z =
      0 := by
  have hlt : ∀ p q : ℕ, p + 1 < q →
      ∫ z in (0 : ℝ)..1, (X * polyR 0 0 b p).eval z * (polyR 0 0 b q).eval z * weightR 0 0 b z =
        0 := fun p q hpq ↦ by
    have hdeg : (X * polyR 0 0 b p).natDegree < q := Polynomial.natDegree_mul_le.trans_lt (by
      rw [Polynomial.natDegree_X, natDegree_polyR (by norm_num) (by norm_num) le_rfl hb]; omega)
    exact integral_eval_mul_polyR_eq_zero_of_natDegree_lt
      (by norm_num) (by norm_num) le_rfl hb (Or.inr hdeg)
  rcases hgap with h1 | h2
  · exact hlt m n h1
  · have hcomm : (fun z : ℝ ↦ (X * polyR 0 0 b m).eval z * (polyR 0 0 b n).eval z *
        weightR 0 0 b z) =
        fun z : ℝ ↦ (X * polyR 0 0 b n).eval z * (polyR 0 0 b m).eval z * weightR 0 0 b z := by
      ext z; simp only [eval_mul, eval_X]; ring
    rw [hcomm, hlt n m h2]

/-- Counterexample showing that at $\alpha = 0, a = 0$, the $(0, 0)$ block of $J_z^{(0)}$ has
entry $\alpha_0^{(0, 0)} = 1 / 2 \ne 0$, refuting `LiteralReversedBlockBandwidth jzBlockZero 1 1`
while satisfying `HasBlockBandwidth`. -/
theorem erratum_block_bandwidth_inequality_reversed :
    recAlphaR 0 0 0 0 = 1 / 2 ∧ jzBlockZero 0 0 0 0 = 1 / 2 ∧
      ¬ LiteralReversedBlockBandwidth jzBlockZero 1 1 ∧ HasBlockBandwidth jzBlockZero 1 1 := by
  have h00 : jzBlockZero 0 0 0 0 = 1 / 2 := by
    change capInner 0 0 (fun x ↦ x 2 * capFunQ 0 0 0 0 0 x) (capFunQ 0 0 0 0 0) /
      (π * omegaR 0 0 ((2 * 0 : ℕ) : ℝ)) = 1 / 2
    have hR0 : polyR 0 0 0 0 = 1 := polyR_zero (by norm_num) (by norm_num) le_rfl le_rfl
    rw [capInner_z_mul_capFunQ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp only [and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, Nat.cast_zero, hR0,
      omegaR_zero_zero_zero, mul_one, integral_X_mul_one_weightR_zero]
    have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  have hnot_lit : ¬ LiteralReversedBlockBandwidth jzBlockZero 1 1 := fun hlit ↦ by
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (hlit 0 0 (by omega) (by omega))
    rw [h00, Matrix.zero_apply] at hval; norm_num at hval
  have hrep : HasBlockBandwidth jzBlockZero 1 1 := fun i j hij ↦ by
    by_contra hout; apply hij; ext r c
    dsimp only [jzBlockZero, Matrix.zero_apply]
    set idxI := ((degIdxEquiv i).symm r).1; set idxJ := ((degIdxEquiv j).symm c).1
    have hi_eq : idxI.n = i := ((degIdxEquiv i).symm r).2
    have hj_eq : idxJ.n = j := ((degIdxEquiv j).symm c).2
    rw [capInner_z_mul_capFunQ idxI.hi idxJ.hi]
    split_ifs with hkj
    · rcases hkj with ⟨hk_eq, _⟩
      have := idxI.hk; have := idxJ.hk
      rw [integral_X_mul_polyR_eq_zero_of_gap (Nat.cast_nonneg _) (by omega), mul_zero, zero_div]
    · simp
  exact ⟨recAlphaR_zero_zero_zero_zero, h00, hnot_lit, hrep⟩

/-! ### Erratum 4: Index collision in $\bm{\eta}_0$ at $n = 1$ (Section 2.3, lines 506–511) -/

/-- Stacked upper block $A_1 \in \mathbb{R}^{9 \times 5}$ of $J_x^{(0)}, J_y^{(0)}, J_z^{(0)}$ at
$\alpha = 0, a = 0, n = 1$ (rows `0..2`: $A_{x, 1}^{(0)}$, rows `3..5`: $A_{y, 1}^{(0)}$,
rows `6..8`: $A_{z, 1}^{(0)}$). -/
noncomputable def stackedA1Zero : Matrix (Fin 9) (Fin 5) ℝ :=
  fun r c ↦
    let coord : Fin 3 := ⟨r.1 / 3, by omega⟩
    let rowIdx := ((degIdxEquiv 1).symm ⟨r.1 % 3, Nat.mod_lt _ (by decide)⟩).1
    let colIdx := ((degIdxEquiv 2).symm c).1
    capInner 0 0 (fun x ↦ x coord * capFunQ 0 0 rowIdx.n rowIdx.k rowIdx.i x)
      (capFunQ 0 0 colIdx.n colIdx.k colIdx.i) / (π * omegaR 0 0 ((2 * colIdx.k : ℕ) : ℝ))

/-- Counterexample for the explicit $D_n^\top$ row at $n = 1$: the 1-based branches
$j = 2(2n + 1)$ and $j = 3(2n + 1) - 3$ collide at $j = 6$ when $n = 1$, missing row $7$ of
$A_{z, 1}^{(0)}$. No vector supported solely at 0-based index `5` satisfies
$\bm{\eta}_0^\top A_1 = e_4^\top$, whereas placing the cancellation entry at index `6` (1-based `7`)
gives an exact left-inverse row. -/
theorem erratum_eta0_index_collision_at_n_one :
    (2 * (2 * 1 + 1) = 6 ∧ 3 * (2 * 1 + 1) - 3 = 6 ∧ 2 * (2 * 1 + 1) + 1 = 7) ∧
      stackedA1Zero 5 0 = -(Y0 / (polyR 0 0 0 2).leadingCoeff) ∧
      stackedA1Zero 5 3 = -(1 / 2 : ℝ) ∧
      stackedA1Zero 6 0 = recBetaR 0 0 0 1 ∧
      (∀ η : Fin 9 → ℝ, (∀ j : Fin 9, j ≠ 5 → η j = 0) →
        ¬ ∀ c : Fin 5, (η ᵥ* stackedA1Zero) c = if c = 3 then 1 else 0) ∧
      (∃ η : Fin 9 → ℝ, (∀ j : Fin 9, j ≠ 5 → j ≠ 6 → η j = 0) ∧
        ∀ c : Fin 5, (η ᵥ* stackedA1Zero) c = if c = 3 then 1 else 0) := by
  have hκ_pos : 0 < (polyR 0 0 0 2).leadingCoeff :=
    leadingCoeff_polyR_pos (by norm_num) (by norm_num) le_rfl le_rfl 2
  have hβ_pos : 0 < recBetaR 0 0 0 1 := recBetaR_pos (by norm_num) (by norm_num) le_rfl le_rfl 1
  have hrow5 : ∀ c : Fin 5, stackedA1Zero 5 c =
      let colIdx := ((degIdxEquiv 2).symm c).1
      (∫ z in (0 : ℝ)..1, rho z ^ (2 + colIdx.k) *
          (polyR 0 0 ((2 * colIdx.k : ℕ) : ℝ) (2 - colIdx.k)).eval z) *
        ((if colIdx.k = 0 ∧ colIdx.i = 0 then Y0 * π else 0) -
          (if colIdx.k = 2 ∧ colIdx.i = 0 then π / 2 else 0)) /
        (π * omegaR 0 0 ((2 * colIdx.k : ℕ) : ℝ)) := fun c ↦ by
    set colIdx := ((degIdxEquiv 2).symm c).1
    have hcoln : colIdx.n = 2 := ((degIdxEquiv 2).symm c).2
    change capInner 0 0 (fun x ↦ x 1 * capFunQ 0 0 1 1 1 x)
      (capFunQ 0 0 colIdx.n colIdx.k colIdx.i) / (π * omegaR 0 0 ((2 * colIdx.k : ℕ) : ℝ)) = _
    rw [hcoln]
    have hf : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 * capFunQ 0 0 1 1 1 x) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.mul (continuous_capFunQ 0 0 1 1 1)
    rw [capInner_eq_iterated_z_theta (by norm_num) (by norm_num) le_rfl hf
      (continuous_capFunQ 0 0 2 colIdx.k colIdx.i)]
    have hstep : ∀ z : ℝ, (∫ θ in (0 : ℝ)..(2 * π),
          (capParamZ z θ 1 * capFunQ 0 0 1 1 1 (capParamZ z θ)) *
            capFunQ 0 0 2 colIdx.k colIdx.i (capParamZ z θ)) * weightR 0 0 0 z =
        (rho z ^ (2 + colIdx.k) * (polyR 0 0 ((2 * colIdx.k : ℕ) : ℝ) (2 - colIdx.k)).eval z) *
          (∫ θ in (0 : ℝ)..(2 * π), Real.sin θ ^ 2 * circHarmAngle colIdx.k colIdx.i θ) :=
      fun z ↦ by
        have hfn : (fun θ : ℝ ↦ (capParamZ z θ 1 * capFunQ 0 0 1 1 1 (capParamZ z θ)) *
              capFunQ 0 0 2 colIdx.k colIdx.i (capParamZ z θ)) =
            fun θ : ℝ ↦ (rho z ^ (2 + colIdx.k) *
                (polyR 0 0 ((2 * colIdx.k : ℕ) : ℝ) (2 - colIdx.k)).eval z) *
              (Real.sin θ ^ 2 * circHarmAngle colIdx.k colIdx.i θ) := by
          ext θ; rw [capFunQ_0111, capFunQ_capParamZ, capParamZ_one, pow_add]; ring
        rw [hfn, intervalIntegral.integral_const_mul, weightR_zero_zero, mul_one]
    simp_rw [hstep, intervalIntegral.integral_mul_const,
      integral_sin_sq_mul_circHarmAngle colIdx.hi]
  have h50 : stackedA1Zero 5 0 = -(Y0 / (polyR 0 0 0 2).leadingCoeff) := by
    rw [hrow5 0]
    change (∫ z in (0 : ℝ)..1, rho z ^ (2 + 0) * (polyR 0 0 ((2 * 0 : ℕ) : ℝ) (2 - 0)).eval z) *
      ((if (0 : ℕ) = 0 ∧ (0 : Fin 2) = 0 then Y0 * π else 0) -
        (if (0 : ℕ) = 2 ∧ (0 : Fin 2) = 0 then π / 2 else 0)) /
      (π * omegaR 0 0 ((2 * 0 : ℕ) : ℝ)) = _
    simp only [and_self, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, false_and, sub_zero,
      Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.cast_zero]
    have hcongr : EqOn (fun z : ℝ ↦ rho z ^ 2 * (polyR 0 0 0 2).eval z)
        (fun z : ℝ ↦ (1 - X ^ 2 : ℝ[X]).eval z * (polyR 0 0 0 2).eval z * weightR 0 0 0 z)
        (uIcc 0 1) := fun z hz ↦ by
      dsimp only; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
      simp [rho_sq (by linarith [hz.1]) hz.2, weightR_zero_zero]
    have hc2 : (1 - (X : ℝ[X]) ^ 2).coeff 2 = (-1 : ℝ) := by
      simp [coeff_one, coeff_X_pow]
    rw [intervalIntegral.integral_congr hcongr, integral_poly_mul_polyR_eq le_rfl
      ((Polynomial.natDegree_sub_le _ _).trans (by simp)), hc2, omegaR_zero_zero_zero]
    have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi, hκ_pos.ne']
  have h53 : stackedA1Zero 5 3 = -(1 / 2 : ℝ) := by
    rw [hrow5 3]
    change (∫ z in (0 : ℝ)..1, rho z ^ (2 + 2) * (polyR 0 0 ((2 * 2 : ℕ) : ℝ) (2 - 2)).eval z) *
      ((if (2 : ℕ) = 0 ∧ (0 : Fin 2) = 0 then Y0 * π else 0) -
        (if (2 : ℕ) = 2 ∧ (0 : Fin 2) = 0 then π / 2 else 0)) /
      (π * omegaR 0 0 ((2 * 2 : ℕ) : ℝ)) = _
    simp only [show (2 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte, and_self, zero_sub, Nat.sub_self]
    have hR0 : polyR 0 0 ((2 * 2 : ℕ) : ℝ) 0 = 1 :=
      polyR_zero (by norm_num) (by norm_num) le_rfl (by norm_num)
    have hcongr : EqOn (fun z : ℝ ↦ rho z ^ (2 + 2) * (polyR 0 0 ((2 * 2 : ℕ) : ℝ) 0).eval z)
        (weightR 0 0 ((2 * 2 : ℕ) : ℝ)) (uIcc 0 1) := fun z _ ↦ by
      dsimp only
      rw [hR0, eval_one, mul_one, weightR_def, sub_zero, Real.rpow_zero, one_mul, Real.rpow_natCast]
    rw [intervalIntegral.integral_congr hcongr, ← omegaR_def]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hω4 := omegaR_ne_zero (α := 0) (a := 0) (b := ((2 * 2 : ℕ) : ℝ))
      (by norm_num) (by norm_num) le_rfl (by norm_num)
    field_simp [hpi, hω4]
  have h5_zero : ∀ c : Fin 5, c ≠ 0 → c ≠ 3 → stackedA1Zero 5 c = 0 := fun c hc0 hc3 ↦ by
    rw [hrow5 c]; fin_cases c
    · exact (hc0 rfl).elim
    · have h : ((degIdxEquiv 2).symm 1).1.k = 1 := rfl; simp [h]
    · have h : ((degIdxEquiv 2).symm 2).1.k = 1 := rfl; simp [h]
    · exact (hc3 rfl).elim
    · have h : ((degIdxEquiv 2).symm 4).1.i = 1 := rfl; simp [h]
  have h60 : stackedA1Zero 6 0 = recBetaR 0 0 0 1 := by
    change capInner 0 0 (fun x ↦ x 2 * capFunQ 0 0 1 0 0 x) (capFunQ 0 0 2 0 0) /
      (π * omegaR 0 0 ((2 * 0 : ℕ) : ℝ)) = _
    rw [capInner_z_mul_capFunQ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp only [and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, Nat.cast_zero,
      omegaR_zero_zero_zero, mul_one]
    have hproj := congrArg (fun p ↦ innerR 0 0 0 p (polyR 0 0 0 2))
      (X_mul_polyR_succ (α := 0) (a := 0) (b := 0) (by norm_num) (by norm_num) le_rfl le_rfl 0)
    rw [innerR_add_left (by norm_num) le_rfl le_rfl, innerR_add_left (by norm_num) le_rfl le_rfl,
      innerR_C_mul_left, innerR_C_mul_left, innerR_C_mul_left,
      innerR_polyR (by norm_num) (by norm_num) le_rfl le_rfl 2 2,
      innerR_polyR (by norm_num) (by norm_num) le_rfl le_rfl 1 2,
      innerR_polyR (by norm_num) (by norm_num) le_rfl le_rfl 0 2] at hproj
    simp only [↓reduceIte, mul_one, show (1 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 2 by decide,
      mul_zero, add_zero, innerR_def, omegaR_zero_zero_zero, inv_one, one_mul] at hproj
    rw [hproj]; have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  have h6_zero : ∀ c : Fin 5, c ≠ 0 → stackedA1Zero 6 c = 0 := fun c hc0 ↦ by
    set colIdx := ((degIdxEquiv 2).symm c).1
    have hcolk : colIdx.k ≠ 0 := fun hk0 ↦ hc0 (by
      have heq : (degIdxEquiv 2).symm c = ⟨⟨2, 0, 0, Nat.zero_le 2, fun _ ↦ rfl⟩, rfl⟩ :=
        Subtype.ext (CapIdx.ext ((degIdxEquiv 2).symm c).2 hk0 (colIdx.hi hk0))
      have := congrArg (degIdxEquiv 2) heq
      rwa [Equiv.apply_symm_apply, degIdxEquiv_apply_zero] at this)
    change capInner 0 0 (fun x ↦ x 2 * capFunQ 0 0 1 0 0 x)
      (capFunQ 0 0 colIdx.n colIdx.k colIdx.i) / _ = 0
    rw [capInner_z_mul_capFunQ (fun _ ↦ rfl) colIdx.hi]; simp [Ne.symm hcolk]
  refine ⟨⟨rfl, rfl, rfl⟩, h50, h53, h60, ?_, ?_⟩
  · intro η hsupp hinv
    have h3 := hinv 3; have h0 := hinv 0
    simp only [↓reduceIte, show (0 : Fin 5) ≠ 3 by decide] at h3 h0
    have hsum : ∀ c, (η ᵥ* stackedA1Zero) c = η 5 * stackedA1Zero 5 c := fun c ↦ by
      rw [Matrix.vecMul, dotProduct]
      exact Finset.sum_eq_single (5 : Fin 9) (fun j _ hj ↦ by rw [hsupp j hj, zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim)
    rw [hsum, h53] at h3; rw [hsum, h50] at h0
    have hη5 : η 5 = -2 := by linarith
    rw [hη5] at h0; have := div_pos Y0_pos hκ_pos; linarith
  · let η : Fin 9 → ℝ := fun j ↦
      if j = 5 then (stackedA1Zero 5 3)⁻¹
      else if j = 6 then -stackedA1Zero 5 0 / (stackedA1Zero 5 3 * stackedA1Zero 6 0) else 0
    refine ⟨η, fun j hj5 hj6 ↦ by simp [η, hj5, hj6], fun c ↦ ?_⟩
    rw [Matrix.vecMul, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({5, 6} : Finset _))
      (fun j _ hj ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                       simp [η, hj.1, hj.2]), Finset.sum_pair (by decide : (5 : Fin 9) ≠ 6)]
    have h53_ne : stackedA1Zero 5 3 ≠ 0 := by rw [h53]; norm_num
    have h60_ne : stackedA1Zero 6 0 ≠ 0 := by rw [h60]; exact hβ_pos.ne'
    simp only [η, ↓reduceIte, show (6 : Fin 9) ≠ 5 by decide]
    by_cases hc0 : c = 0
    · subst hc0; simp only [show (0 : Fin 5) ≠ 3 by decide, ↓reduceIte]
      field_simp [h53_ne, h60_ne]; ring
    · by_cases hc3 : c = 3
      · subst hc3; rw [h6_zero 3 (by decide), mul_zero, add_zero, inv_mul_cancel₀ h53_ne]; simp
      · rw [h5_zero c hc0 hc3, h6_zero c hc0]; simp [hc3]

/-! ### Erratum 5: Boundary-lifting Laplacian formula in Section 5.2 (lines 1207–1210) -/

/-- Concrete interior hemisphere point $p = (\sqrt{3}/2, 0, 1/2) \in \mathrm{sphericalCap}\ 0$. -/
noncomputable def erratum5Point : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨capParamZ (1 / 2) 0, by
    rw [mem_sphere_zero_iff_norm, norm_capParamZ (by norm_num) (by norm_num)]⟩

/-- Counterexample for the boundary-lifting Laplacian formula on the upper hemisphere: at
$\alpha = 0$, the function $c(x, y, z) = x = Q_{1, 1, 0}^{(1)}(x, y, z)$ depends only on $(x, y)$,
yet at $p = (\sqrt{3}/2, 0, 1/2) \in \Omega$, $\Delta_{\mathbb{S}^2} c(p) = -\sqrt{3}$, whereas
the azimuthal-only formula $-\rho(z)^{-2} \cdot 1^2 \cdot \cos\theta$ gives $-4 / 3 \ne -\sqrt{3}$
(and multiplying by $\rho(z)$ gives $-2 / \sqrt{3} \ne -\sqrt{3}$). -/
theorem erratum_section5_boundary_lifting_laplacian :
    erratum5Point ∈ sphericalCap (0 : ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), capFunQ 0 1 1 1 0 x = x 0) ∧
      TauCeti.Manifold.laplaceBeltrami (𝓡 2)
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          capFunQ 0 1 1 1 0 (u : EuclideanSpace ℝ (Fin 3))) erratum5Point = -Real.sqrt 3 ∧
      -(rho (1 / 2 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) ^ 2 * Real.cos 0) = -(4 / 3 : ℝ) ∧
      -Real.sqrt 3 ≠ -(4 / 3 : ℝ) ∧
      -(rho (1 / 2 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) ^ 2 * (rho (1 / 2 : ℝ) * Real.cos 0)) =
        -(2 / Real.sqrt 3) ∧
      -Real.sqrt 3 ≠ -(2 / Real.sqrt 3) := by
  have hQ1 : ∀ x : EuclideanSpace ℝ (Fin 3), capFunQ 0 1 1 1 0 x = x 0 := capFunQ_a110 (by norm_num)
  have hrho_sq : rho (1 / 2 : ℝ) ^ 2 = 3 / 4 := by
    rw [rho_sq (by norm_num) (by norm_num)]; norm_num
  have hrho_val : rho (1 / 2 : ℝ) = Real.sqrt 3 / 2 := by
    rw [rho_def, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hlap : TauCeti.Manifold.laplaceBeltrami (𝓡 2)
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        capFunQ 0 1 1 1 0 (u : EuclideanSpace ℝ (Fin 3))) erratum5Point = -Real.sqrt 3 := by
    have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        capFunQ 0 1 1 1 0 (u : EuclideanSpace ℝ (Fin 3))) =
        (MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) := by
      ext u; rw [hQ1, MvPolynomial.sphereEval_apply, MvPolynomial.eval_X]
    rw [hfun, MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three,
      MvPolynomial.sphereEval_apply, MvPolynomial.eval_X]
    change -2 * (capParamZ (1 / 2) 0 0) = -Real.sqrt 3
    rw [capParamZ_zero, hrho_val, Real.cos_zero]; ring
  refine ⟨by simp [erratum5Point, mem_sphericalCap_iff]; norm_num, hQ1, hlap,
    by rw [hrho_sq, Real.cos_zero]; norm_num,
    fun heq ↦ by
      have hsq : Real.sqrt 3 ^ 2 = (4 / 3 : ℝ) ^ 2 := by rw [show Real.sqrt 3 = 4 / 3 by linarith]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq; norm_num at hsq,
    by rw [hrho_sq, hrho_val, Real.cos_zero]; field_simp [hs3]
       rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
    fun heq ↦ by
      have hmul : Real.sqrt 3 * Real.sqrt 3 = 2 := (eq_div_iff hs3).mp (by linarith)
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hmul; norm_num at hmul⟩

/-! ### Erratum 6: Exponent typo in `\label{eqn:woplaplacian}` (`spherical-caps.tex:699`) -/

/-- Counterexample and repair for the weighted spherical Laplacian identity: at $\alpha = 0,
a = 2, n = k = i = 0$ and the interior hemisphere point
`erratum5Point` $= (\sqrt{3}/2, 0, 1/2) \in \Omega$, the exact spherical Laplacian of
$(z - 0)^2 Q_{0, 0, 0}^{(2)}(x, y, z) = Y_0 z^2$ equals $Y_0 / 2$, whereas substituting the
exponent $k + 1$ ($w_R^{(0, 1)}$) evaluates to $Y_0 (\sqrt{3} - 1) \ne Y_0 / 2$; replacing
$w_R^{(0, 1)}$ by $w_R^{(0, 2)}$ recovers $Y_0 / 2$. -/
theorem erratum_eqn_woplaplacian_rho_exponent :
    erratum5Point ∈ sphericalCap (0 : ℝ) ∧
      TauCeti.Manifold.laplaceBeltrami (𝓡 2)
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ((u : EuclideanSpace ℝ (Fin 3)) 2 - 0) ^ 2 *
            capFunQ 0 2 0 0 0 (u : EuclideanSpace ℝ (Fin 3))) erratum5Point = Y0 / 2 ∧
      circHarmAngle 0 0 0 *
        ((polyR 0 2 0 0).eval (1 / 2) *
            (-0 * weightR 0 2 0 (1 / 2) - 4 * (1 / 2) * weightR 0 1 0 (1 / 2)) +
          2 * (polyR 0 2 0 0).eval (1 / 2) * weightR 0 0 1 (1 / 2)) =
        Y0 * (Real.sqrt 3 - 1) ∧
      Y0 / 2 ≠ Y0 * (Real.sqrt 3 - 1) ∧
      circHarmAngle 0 0 0 *
        ((polyR 0 2 0 0).eval (1 / 2) *
            (-0 * weightR 0 2 0 (1 / 2) - 4 * (1 / 2) * weightR 0 1 0 (1 / 2)) +
          2 * (polyR 0 2 0 0).eval (1 / 2) * weightR 0 0 2 (1 / 2)) =
        Y0 / 2 := by
  have hmem : erratum5Point ∈ sphericalCap (0 : ℝ) := by
    simp [erratum5Point, mem_sphericalCap_iff]; norm_num
  have hR0 : polyR 0 2 0 0 = 1 := polyR_zero (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hlap : TauCeti.Manifold.laplaceBeltrami (𝓡 2)
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((u : EuclideanSpace ℝ (Fin 3)) 2 - 0) ^ 2 *
          capFunQ 0 2 0 0 0 (u : EuclideanSpace ℝ (Fin 3))) erratum5Point = Y0 / 2 := by
    have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((u : EuclideanSpace ℝ (Fin 3)) 2 - 0) ^ 2 *
          capFunQ 0 2 0 0 0 (u : EuclideanSpace ℝ (Fin 3))) =
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦
          (X ^ 2 : ℝ[X]).eval (x 2) * MvPolynomial.eval ![x 0, x 1] (circHarmHomog 0 0)) ∘
            Subtype.val) := by
      ext u
      rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR, Nat.sub_zero]
      simp only [Nat.mul_zero, Nat.cast_zero, hR0, eval_one, one_mul, Function.comp_apply,
        sub_zero, eval_pow, eval_X]
    have hz : (erratum5Point : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2 := rfl
    have hH0 : MvPolynomial.eval ![(erratum5Point : EuclideanSpace ℝ (Fin 3)) 0,
        (erratum5Point : EuclideanSpace ℝ (Fin 3)) 1] (circHarmHomog 0 0) = Y0 := by
      have hpolar := eval_circHarmHomog_polar 0 0 (rho (1 / 2)) 0
      change MvPolynomial.eval ![capParamZ (1 / 2) 0 0, capParamZ (1 / 2) 0 1]
          (circHarmHomog 0 0) = Y0
      rw [capParamZ_zero, capParamZ_one, hpolar, pow_zero, one_mul, circHarmAngle_zero_zero]
    rw [hfun, laplaceBeltrami_polyZ_mul_circHarmHomog, eval_sturmLiouvillePoly, hH0, hz]
    have hd1 : Polynomial.derivative (X ^ 2 : ℝ[X]) = C 2 * X := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]; simp [map_ofNat]
    have hd2 : Polynomial.derivative (C 2 * X : ℝ[X]) = C 2 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one]
    rw [hd1, hd2, eval_C, eval_mul, eval_C, eval_pow, eval_X]
    norm_num; ring
  have hrho : rho (1 / 2 : ℝ) = Real.sqrt 3 / 2 := by
    rw [rho_def, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hw20 : weightR 0 2 0 (1 / 2) = 1 / 4 := by
    rw [weightR_def, sub_zero, Real.rpow_zero, mul_one]; norm_num
  have hw10 : weightR 0 1 0 (1 / 2) = 1 / 2 := by
    rw [weightR_def, sub_zero, Real.rpow_zero, mul_one, Real.rpow_one]
  have hw01 : weightR 0 0 1 (1 / 2) = Real.sqrt 3 / 2 := by
    rw [weightR_def, sub_zero, Real.rpow_zero, one_mul, Real.rpow_one, hrho]
  have hw02 : weightR 0 0 2 (1 / 2) = 3 / 4 := by
    rw [weightR_def, sub_zero, Real.rpow_zero, one_mul, Real.rpow_two,
      rho_sq (by norm_num) (by norm_num)]; norm_num
  have hlit : circHarmAngle 0 0 0 *
      ((polyR 0 2 0 0).eval (1 / 2) *
          (-0 * weightR 0 2 0 (1 / 2) - 4 * (1 / 2) * weightR 0 1 0 (1 / 2)) +
        2 * (polyR 0 2 0 0).eval (1 / 2) * weightR 0 0 1 (1 / 2)) =
      Y0 * (Real.sqrt 3 - 1) := by
    rw [circHarmAngle_zero_zero, hR0, eval_one, hw20, hw10, hw01]; ring
  have hne : Y0 / 2 ≠ Y0 * (Real.sqrt 3 - 1) := by
    intro heq
    have hs : Real.sqrt 3 = 3 / 2 := by
      have hY0 : Y0 ≠ 0 := Y0_pos.ne'
      have hmul : Y0 * (Real.sqrt 3 - 3 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact (hY0 h0).elim
      · linarith
    have hsq : Real.sqrt 3 ^ 2 = (3 / 2 : ℝ) ^ 2 := by rw [hs]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    norm_num at hsq
  have hrep : circHarmAngle 0 0 0 *
      ((polyR 0 2 0 0).eval (1 / 2) *
          (-0 * weightR 0 2 0 (1 / 2) - 4 * (1 / 2) * weightR 0 1 0 (1 / 2)) +
        2 * (polyR 0 2 0 0).eval (1 / 2) * weightR 0 0 2 (1 / 2)) =
      Y0 / 2 := by
    rw [circHarmAngle_zero_zero, hR0, eval_one, hw20, hw10, hw02]; ring
  exact ⟨hmem, hlap, hlit, hne, hrep⟩

/-! ### Erratum 7: Normalization, radial weight, and degree threshold (Section 4.3, lines 1018–1021)
-/

/-- Counterexamples and repairs for the quadrature projection coefficient formula on the upper
hemisphere $\alpha = 0, a = 0$:
1. Dividing by $2 \pi \omega_R^{(0, 0)}$ gives $1 / 2 \ne 1$ at $N = 0, M_1 = M_2 = 1$ for
   $f = Q_{0, 0, 0}^{(0)}$, whereas `capQuadCoeff` recovers $1$.
2. Omitting the radial Gaussian weight $w_j^{(t)}$ at $N = 0, M_1 = 2, M_2 = 1$ yields $2 \ne 1$
   for $f = Q_{0, 0, 0}^{(0)}$, whereas `capQuadCoeff` recovers $1$.
3. At $N = 1, M_1 = 1, M_2 = 2$, the bounds $2 M_1 - 1 \ge N$ and $M_2 - 1 \ge N$ hold, yet
   $Q_{1, 0, 0}^{(0)}$ vanishes at every quadrature node so `capQuadCoeff` yields $0 \ne 1$,
   while the repaired bounds $2 M_1 - 1 \ge 2 N$ and $2 M_2 - 1 \ge 2 N$ ($M_1 = M_2 = 2$) recover
   $1$. -/
theorem erratum_section4_3_quadrature_coeff_normalization_and_degree :
    (capQuadCoeff 0 0 1 1 0 0 0 (capFunQ 0 0 0 0 0) = 1 ∧
      (2 * omegaR 0 0 0 * π)⁻¹ *
          capQuadSum 0 0 1 1 (fun x ↦ capFunQ 0 0 0 0 0 x * capFunQ 0 0 0 0 0 x) = 1 / 2 ∧
      (1 / 2 : ℝ) ≠ 1) ∧
    (capQuadCoeff 0 0 2 1 0 0 0 (capFunQ 0 0 0 0 0) = 1 ∧
      (1 * omegaR 0 0 0)⁻¹ * ∑ j : Fin 2, ∑ l : Fin 1,
          (capFunQ 0 0 0 0 0 (quadPoint 0 0 2 1 j l) ^ 2 +
            capFunQ 0 0 0 0 0 (quadPointNeg 0 0 2 1 j l) ^ 2) = 2 ∧
      (2 : ℝ) ≠ 1) ∧
    ((1 ≤ 2 * 1 - 1 ∧ 1 ≤ 2 - 1) ∧
      (polyR 0 0 0 1).eval (quadNodeT 0 0 1 0) = 0 ∧
      capQuadCoeff 0 0 1 2 1 0 0 (capFunQ 0 0 1 0 0) = 0 ∧
      capQuadCoeff 0 0 2 2 1 0 0 (capFunQ 0 0 1 0 0) = 1 ∧
      (0 : ℝ) ≠ 1) := by
  have hq00 : capQuadCoeff 0 0 1 1 0 0 0 (capFunQ 0 0 0 0 0) = 1 := by
    rw [capQuadCoeff_capFunQ (by norm_num) (by norm_num) le_rfl (N := 0) le_rfl le_rfl
      (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp
  have h1018 : (2 * omegaR 0 0 0 * π)⁻¹ *
      capQuadSum 0 0 1 1 (fun x ↦ capFunQ 0 0 0 0 0 x * capFunQ 0 0 0 0 0 x) = 1 / 2 := by
    have hcoeff := hq00
    rw [capQuadCoeff_def, Nat.mul_zero, Nat.cast_zero] at hcoeff
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hsum : capQuadSum 0 0 1 1 (fun x ↦ capFunQ 0 0 0 0 0 x * capFunQ 0 0 0 0 0 x) = π := by
      rw [omegaR_zero_zero_zero, mul_one] at hcoeff
      calc capQuadSum 0 0 1 1 (fun x ↦ capFunQ 0 0 0 0 0 x * capFunQ 0 0 0 0 0 x)
          = π * (π⁻¹ * capQuadSum 0 0 1 1 (fun x ↦ capFunQ 0 0 0 0 0 x * capFunQ 0 0 0 0 0 x)) := by
            field_simp [hpi]
        _ = π := by rw [hcoeff, mul_one]
    rw [omegaR_zero_zero_zero, hsum]
    field_simp [hpi]
  have hq00_2 : capQuadCoeff 0 0 2 1 0 0 0 (capFunQ 0 0 0 0 0) = 1 := by
    rw [capQuadCoeff_capFunQ (by norm_num) (by norm_num) le_rfl (N := 0) (by omega) le_rfl
      (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp
  have h1019 : (1 * omegaR 0 0 0)⁻¹ * ∑ j : Fin 2, ∑ l : Fin 1,
      (capFunQ 0 0 0 0 0 (quadPoint 0 0 2 1 j l) ^ 2 +
        capFunQ 0 0 0 0 0 (quadPointNeg 0 0 2 1 j l) ^ 2) = 2 := by
    simp only [omegaR_zero_zero_zero, mul_one, inv_one, one_mul, capFunQ_000, Y0_sq]
    norm_num
  have hroot : (polyR 0 0 0 1).eval (quadNodeT 0 0 1 0) = 0 := by
    have hquad := integral_eval_mul_weightR_eq_sum_quadWeightT (α := 0) (a := 0)
      (by norm_num) (by norm_num) le_rfl (M₁ := 1) le_rfl (q := polyR 0 0 0 1)
      (by rw [natDegree_polyR (by norm_num) (by norm_num) le_rfl le_rfl 1])
    have hint : ∫ z in (0 : ℝ)..1, (polyR 0 0 0 1).eval z * weightR 0 0 0 z = 0 := by
      have h0 : polyR 0 0 0 0 = 1 := polyR_zero (by norm_num) (by norm_num) le_rfl le_rfl
      have hir := innerR_polyR (α := 0) (a := 0) (b := 0)
        (by norm_num) (by norm_num) le_rfl le_rfl 1 0
      rw [innerR_def, omegaR_zero_zero_zero, inv_one, one_mul, h0] at hir
      simpa using hir
    rw [hint, Fin.sum_univ_one] at hquad
    have hwpos : 0 < quadWeightT 0 0 1 0 :=
      quadWeightT_pos (by norm_num) (by norm_num) le_rfl 0
    exact (mul_eq_zero.mp hquad.symm).resolve_left hwpos.ne'
  have hzero : capQuadCoeff 0 0 1 2 1 0 0 (capFunQ 0 0 1 0 0) = 0 := by
    have hvan : ∀ l : Fin 2, capFunQ 0 0 1 0 0 (quadPoint 0 0 1 2 0 l) = 0 ∧
        capFunQ 0 0 1 0 0 (quadPointNeg 0 0 1 2 0 l) = 0 := fun l ↦ by
      have hqt : ∀ z θ : ℝ, capFunQ 0 0 1 0 0 (capParamZ z θ) =
          (polyR 0 0 0 1).eval z * Y0 := fun z θ ↦ by
        rw [capFunQ_capParamZ, Nat.sub_zero, Nat.mul_zero, Nat.cast_zero, pow_zero, mul_one,
          circHarmAngle_zero_zero]
      have hs := quadNodeS_mem_Ioo 2 l
      have hθ : ∃ θ : ℝ, Real.cos θ = quadNodeS 2 l ∧ Real.sin θ = rho (quadNodeS 2 l) := by
        refine ⟨Real.arccos (quadNodeS 2 l), Real.cos_arccos hs.1.le hs.2.le, ?_⟩
        rw [Real.sin_arccos, rho_def]
      obtain ⟨θ, hcθ, hsθ⟩ := hθ
      have hp1 : quadPoint 0 0 1 2 0 l = capParamZ (quadNodeT 0 0 1 0) θ := by
        ext i; fin_cases i
        · simp [quadPoint_zero, capParamZ_zero, hcθ]
        · simp [quadPoint_one, capParamZ_one, hsθ]
        · simp [quadPoint_two, capParamZ_two]
      have hp2 : quadPointNeg 0 0 1 2 0 l = capParamZ (quadNodeT 0 0 1 0) (θ + π) := by
        ext i; fin_cases i
        · simp [quadPointNeg_zero, capParamZ_zero, Real.cos_add_pi, hcθ]
        · simp [quadPointNeg_one, capParamZ_one, Real.sin_add_pi, hsθ]
        · simp [quadPointNeg_two, capParamZ_two]
      constructor
      · rw [hp1, hqt, hroot, zero_mul]
      · rw [hp2, hqt, hroot, zero_mul]
    rw [capQuadCoeff_def, capQuadSum_def, Fin.sum_univ_one]
    simp [hvan]
  have hrep : capQuadCoeff 0 0 2 2 1 0 0 (capFunQ 0 0 1 0 0) = 1 := by
    rw [capQuadCoeff_capFunQ (by norm_num) (by norm_num) le_rfl (N := 1) (by omega) (by omega)
      (by omega) (by omega) le_rfl le_rfl (Nat.zero_le 1) (Nat.zero_le 1)
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp
  exact ⟨⟨hq00, h1018, by norm_num⟩, ⟨hq00_2, h1019, by norm_num⟩,
    ⟨⟨by omega, by omega⟩, hroot, hzero, hrep, by norm_num⟩⟩

/-! ### Erratum 8: Boundary normal vector in Sections 3.1 and 5.3 (lines 841–843, 1220–1224) -/

section

open scoped Bundle

private local instance instFinrankE3FactErrata :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

/-- Intrinsic outward unit conormal vector $\bm{\nu}(p) \in T_p \mathbb{S}^2$ along the boundary
circle $z = \alpha \in (-1, 1)$ of the spherical cap $\Omega = \{z > \alpha\}$, equal to
$-\nabla_{\mathbb{S}^2} z(p) / \rho(z(p))$. -/
noncomputable def capOutwardConormal
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : TangentSpace (𝓡 2) p :=
  (-(rho ((p : EuclideanSpace ℝ (Fin 3)) 2))⁻¹) •
    TauCeti.Manifold.mgradient (𝓡 2)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 2) p

/-- Universal triviality, counterexample, and repair for the boundary normal vector typo in
Sections 3.1 and 5.3 (`spherical-caps.tex:841-843, 1220-1224`):
1. The ambient sphere normal $\mathbf{n}(\mathbf{x}) = \mathbf{x} / \|\mathbf{x}\| = \mathbf{x}$
   is orthogonal to $\mathrm{d}\iota_p(\nabla_{\mathbb{S}^2} u(p))$ for *every* $u : \mathbb{S}^2
   \to \mathbb{R}$ and every $p \in \mathbb{S}^2$.
2. On every spherical cap $-1 < \alpha < 1$, the boundary circle $\partial\Omega = \{p \in
   \mathbb{S}^2 \mid p_2 = \alpha\}$ is nonempty; at every $p \in \partial\Omega$,
   `capOutwardConormal p` is a unit tangent vector in $T_p\mathbb{S}^2$ pointing outward from
   $\Omega$ ($\langle \mathrm{d}\iota_p(\bm{\nu}(p)), \mathbf{e}_3 \rangle = -\rho(\alpha) < 0$)
   and orthogonal to the boundary tangent $(-p_1, p_0, 0)$.
3. The $a = 1$ weighted basis function $u_1(x, y, z) = (z - \alpha) Q_{0, 0, 0}^{(1)}(x, y, z)$
   vanishes on $\partial\Omega$ and satisfies $\nabla_{\mathbb{S}^2} u_1(p) \cdot \mathbf{n}(p) = 0$
   with $\mathbf{n}(p) = \|\mathbf{p}\|^{-1} \mathbf{p}$, yet has nonzero genuine normal derivative
   $\langle \nabla_{\mathbb{S}^2} u_1(p), \bm{\nu}(p) \rangle = -Y_0 \rho(\alpha) \ne 0$.
4. Every $a = 2$ weighted expansion `weightedModeExpansion α 2 N f` vanishes together with its
   spherical gradient and intrinsic conormal derivative on $\partial\Omega$. -/
theorem erratum_biharmonic_normal_vector :
    (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
        (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      inner ℝ
        (mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p (TauCeti.Manifold.mgradient (𝓡 2) u p))
        ((‖(p : EuclideanSpace ℝ (Fin 3))‖)⁻¹ • (p : EuclideanSpace ℝ (Fin 3))) = 0) ∧
    (∀ {α : ℝ}, -1 < α → α < 1 →
      (∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (p : EuclideanSpace ℝ (Fin 3)) 2 = α) ∧
      ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (p : EuclideanSpace ℝ (Fin 3)) 2 = α →
        let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
        let tau : EuclideanSpace ℝ (Fin 3) :=
          WithLp.toLp 2 ![-(p : EuclideanSpace ℝ (Fin 3)) 1, (p : EuclideanSpace ℝ (Fin 3)) 0, 0]
        let u1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 2 - α) * capFunQ α 1 0 0 0 x
        ‖capOutwardConormal p‖ = 1 ∧
        inner ℝ
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (capOutwardConormal p)) e2 = -rho α ∧
        inner ℝ
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (capOutwardConormal p)) tau = 0 ∧
        u1 (p : EuclideanSpace ℝ (Fin 3)) = 0 ∧
        inner ℝ
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (TauCeti.Manifold.mgradient (𝓡 2) (u1 ∘ Subtype.val) p))
          ((‖(p : EuclideanSpace ℝ (Fin 3))‖)⁻¹ • (p : EuclideanSpace ℝ (Fin 3))) = 0 ∧
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (u1 ∘ Subtype.val) p)
          (capOutwardConormal p) = -(Y0 * rho α) ∧
        -(Y0 * rho α) ≠ 0 ∧
        ∀ (N : ℕ) (f : ModeVec N),
          weightedModeExpansion α 2 N f (p : EuclideanSpace ℝ (Fin 3)) = 0 ∧
          TauCeti.Manifold.mgradient (𝓡 2)
            (weightedModeExpansion α 2 N f ∘ Subtype.val) p = 0 ∧
          inner ℝ
            (TauCeti.Manifold.mgradient (𝓡 2)
              (weightedModeExpansion α 2 N f ∘ Subtype.val) p)
            (capOutwardConormal p) = 0) := by
  refine ⟨fun u p ↦ ?_, fun {α} hα0 hα1 ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
  · have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [hnorm, inv_one, one_smul, real_inner_comm]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p _
  · refine ⟨⟨capParamZ α 0, ?_⟩, by simp⟩
    rw [mem_sphere_zero_iff_norm]
    exact norm_capParamZ hα0.le hα1.le 0
  · let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let tau : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-(p : EuclideanSpace ℝ (Fin 3)) 1, (p : EuclideanSpace ℝ (Fin 3)) 0, 0]
    let u1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 2 - α) * capFunQ α 1 0 0 0 x
    have he2_norm : ‖e2‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e2, Fin.sum_univ_three]
    have he2_inner : ∀ x : EuclideanSpace ℝ (Fin 3), inner ℝ e2 x = x 2 := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e2, dotProduct, Fin.sum_univ_three]
    have hz_eq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 2) =
        fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          inner ℝ e2 (q : EuclideanSpace ℝ (Fin 3)) :=
      funext fun q ↦ (he2_inner (q : EuclideanSpace ℝ (Fin 3))).symm
    have hρ_pos : 0 < rho α := rho_pos hα0 hα1
    have hρ_sq : rho α ^ 2 = 1 - α ^ 2 := rho_sq hα0.le hα1.le
    have hgradz_norm :
        ‖TauCeti.Manifold.mgradient (𝓡 2)
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (q : EuclideanSpace ℝ (Fin 3)) 2) p‖ = rho α := by
      rw [hz_eq]
      have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) e2 p
      rw [he2_norm, one_pow, he2_inner, hp, ← hρ_sq] at hsq
      have hnonneg : 0 ≤ ‖TauCeti.Manifold.mgradient (𝓡 2)
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            inner ℝ e2 (q : EuclideanSpace ℝ (Fin 3))) p‖ := norm_nonneg _
      nlinarith [mul_self_nonneg
        (‖TauCeti.Manifold.mgradient (𝓡 2)
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            inner ℝ e2 (q : EuclideanSpace ℝ (Fin 3))) p‖ - rho α)]
    have hν_norm : ‖capOutwardConormal p‖ = 1 := by
      rw [capOutwardConormal, hp, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hρ_pos.le,
        hgradz_norm, inv_mul_cancel₀ hρ_pos.ne']
    have hν_push :
        mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p (capOutwardConormal p) =
          (-(rho α)⁻¹) • (e2 - α • (p : EuclideanSpace ℝ (Fin 3))) := by
      rw [capOutwardConormal, hp, map_smul, hz_eq]
      congr 1
      simpa [he2_inner, hp] using TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere (n := 2) e2 p
    have hν_e2 :
        inner ℝ
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (capOutwardConormal p)) e2 = -rho α := by
      rw [hν_push, inner_smul_left, inner_sub_left, he2_inner, inner_smul_left,
        real_inner_comm e2 _, he2_inner, hp]
      have he2_2 : e2 2 = 1 := by simp [e2]
      have hsub : (1 : ℝ) - α * α = rho α ^ 2 := by rw [hρ_sq]; ring
      simp only [conj_trivial, he2_2, hsub]
      field_simp [hρ_pos.ne']
    have hν_tau :
        inner ℝ
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (capOutwardConormal p)) tau = 0 := by
      have hp_tau : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) tau = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [tau, dotProduct, Fin.sum_univ_three]; ring
      have he2_tau : inner ℝ e2 tau = 0 := by
        rw [he2_inner]; simp [tau]
      rw [hν_push, inner_smul_left, inner_sub_left, inner_smul_left, he2_tau, hp_tau]
      simp
    have hQ0 : ∀ x : EuclideanSpace ℝ (Fin 3), capFunQ α 1 0 0 0 x = Y0 := fun x ↦ by
      rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR, Nat.sub_self, Nat.mul_zero, Nat.cast_zero,
        polyR_zero hα0.le hα1 zero_le_one le_rfl]
      have hH : circHarmHomog 0 0 = MvPolynomial.C Y0 := rfl
      simp [hH]
    have hu1_dir : u1 (p : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [u1, hp]
    have hu1_sphere :
        inner ℝ
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (TauCeti.Manifold.mgradient (𝓡 2) (u1 ∘ Subtype.val) p))
          ((‖(p : EuclideanSpace ℝ (Fin 3))‖)⁻¹ • (p : EuclideanSpace ℝ (Fin 3))) = 0 := by
      have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
      rw [hnorm, inv_one, one_smul, real_inner_comm]
      exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p _
    have hu1_conormal :
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (u1 ∘ Subtype.val) p)
          (capOutwardConormal p) = -(Y0 * rho α) := by
      let prj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
      have hlin : u1 = fun x : EuclideanSpace ℝ (Fin 3) ↦ Y0 * prj x - Y0 * α := funext fun x ↦ by
        change (x 2 - α) * capFunQ α 1 0 0 0 x = Y0 * x 2 - Y0 * α
        rw [hQ0]; ring
      have hu1_diff : DifferentiableAt ℝ u1 (p : EuclideanSpace ℝ (Fin 3)) := by
        rw [hlin]
        exact (prj.differentiableAt.const_mul Y0).sub_const _
      have hfderiv : fderiv ℝ u1 (p : EuclideanSpace ℝ (Fin 3)) = Y0 • prj := by
        rw [hlin]
        ext v
        have hd := ((prj.hasFDerivAt (x := (p : EuclideanSpace ℝ (Fin 3)))).const_mul Y0).sub_const
          (Y0 * α)
        rw [hd.fderiv]
      rw [TauCeti.Manifold.inner_mgradient, TauCeti.mvfderiv_comp_apply_of_differentiableAt hu1_diff
        ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero), hfderiv,
        smul_apply, smul_eq_mul,
        show prj (mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p (capOutwardConormal p)) =
          (mvfderiv (𝓡 2)
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p (capOutwardConormal p)) 2 from rfl,
        ← he2_inner, real_inner_comm _ e2, hν_e2]
      ring
    have hne0 : -(Y0 * rho α) ≠ 0 := by linarith [mul_pos Y0_pos hρ_pos]
    refine ⟨hν_norm, hν_e2, hν_tau, hu1_dir, hu1_sphere, hu1_conormal, hne0, fun N f ↦ ?_⟩
    have hdir2 := weightedModeExpansion_eq_zero_on_boundary α (by decide : 1 ≤ 2) N f hp
    have hgrad2 := mgradient_weightedModeExpansion_eq_zero_on_boundary α (by decide : 2 ≤ 2) N f hp
    refine ⟨hdir2, hgrad2, ?_⟩
    rw [hgrad2, inner_zero_left]

end

end Papers.arxiv_2012_11493
