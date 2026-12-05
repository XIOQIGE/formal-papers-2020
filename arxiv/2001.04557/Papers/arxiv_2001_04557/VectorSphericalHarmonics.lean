module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.ScalarSphericalHarmonicsL2
public import Papers.arxiv_2001_04557.SurfaceOperators

/-!
# Divergence-Free Vector Spherical Harmonics and Nodal Unisolvence on $\mathbb{S}^2$

Formalizes the divergence-free vector spherical harmonic theory, $L^2(\mathbb{S}^2)$ spectral
structure, meridional/zonal evaluation matrices, and nodal unisolvence from Section 2.3 and
Section 3 of Drake & Wright (`arXiv:2001.04557v2`).

1. **Divergence-free VSH (`divFreeVSH`)**: Extrinsic Cartesian definition $\mathbf{w}_\mu^\nu =
   \mathbf{L}_{\mathbf{x}} Y_\mu^\nu$, smoothness, tangency, surface divergence-freeness on
   $\mathbb{S}^2$, polynomial angular-momentum representation $(L_{12}, L_{20}, L_{01})$, invariance
   of `harmonicSubmodule` under `angularDeriv`, and uniform sup bounds on $\mathbb{S}^2$.
2. **Exact $L^2(\mathbb{S}^2)$ inner products, normalization discrepancy, and $L^2_{\mathrm{div}}$
   completeness**: Skew-symmetry of `angularDeriv`, $\int_{\mathbb{S}^2} \mathbf{w}_{\mu_1}^{\nu_1}
   \cdot \mathbf{w}_{\mu_2}^{\nu_2}\,dS = \mu_1(\mu_1 + 1) \int_{\mathbb{S}^2}
   Y_{\mu_1}^{\nu_1} Y_{\mu_2}^{\nu_2}\,dS$, explicit witness `paperNormalizedDivFreeVSH` ($1/2
   \ne 1$ at $\mu = 1, \nu = 0$), and the repaired `unitDivFreeVSH` `HilbertBasis` on
   `divFreeL2Subspace`.
3. **Meridional/zonal components, matrices $Y$ and $V_{\mu_0}$, frame-invariant unisolvence, and
   4-node witness**: Components $G_\mu^\nu, H_\mu^\nu$, `vshEvalMatrixY`, `vshNodalMatrix`,
   orthogonal frame-change invariance of `IsDivFreeVSHUnisolvent`, $2n = \mu_0(\mu_0 + 2)$, node
   distinctness, unique smooth interpolant `vshInterpolant`, bridge to `Matrix.leftSquareBlock`,
   and a 4-node rational witness on $\mathbb{S}^2$ at $\mu_0 = 2$.

## Main declarations

* `SphericalHarmonic.divFreeVSH`, `SphericalHarmonic.divFreeVSH_eq_aeval_angularDeriv`,
  `SphericalHarmonic.norm_divFreeVSH_sphere_le_sqrt`,
  `SphericalHarmonic.norm_divFreeVSH_sphere_le_pow`.
* `SphericalHarmonic.integral_toSphere_dotProduct_divFreeVSH`,
  `SphericalHarmonic.paperNormalizedDivFreeVSH`,
  `SphericalHarmonic.integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_zero`,
  `SphericalHarmonic.unitDivFreeVSH`, `SphericalHarmonic.divFreeVSHHilbertBasis`,
  `SphericalHarmonic.hasSum_unitDivFreeVSHLp`.
* `SphericalHarmonic.meridionalDivFreeVSH`, `SphericalHarmonic.zonalDivFreeVSH`,
  `SphericalHarmonic.vshEvalMatrixY`, `SphericalHarmonic.vshNodalMatrix`,
  `SphericalHarmonic.IsDivFreeVSHUnisolvent`,
  `SphericalHarmonic.isFrameDivFreeVSHUnisolvent_iff_isDivFreeVSHUnisolvent`,
  `SphericalHarmonic.vshInterpolant`, `SphericalHarmonic.fourSphereNodes`,
  `SphericalHarmonic.isDivFreeVSHUnisolvent_fourSphereNodes`.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Sections 2.3 & 3 (Eqs. (10)–(12) and Eqs. (19)–(23)).

## Formalization notes

* Section 2.3, line 512 and Eq. (11) (line 524) of `arXiv:2001.04557v2`
  scale $\overline{\mathbf{w}}_\mu^\nu = \frac{1}{\mu(\mu + 1)} \mathbf{w}_\mu^\nu$ and assert
  $L^2(\mathbb{S}^2)$ orthonormality (also inheriting Eq. (8)'s omission of
  $\sqrt{2}$ for $\nu \ne 0$). Since $\int_{\mathbb{S}^2} \|\mathbf{w}_\mu^\nu\|^2\,dS =
  \mu(\mu + 1) \int_{\mathbb{S}^2} (Y_\mu^\nu)^2\,dS$, $\overline{\mathbf{w}}_\mu^0$ has squared
  norm $1 / (\mu(\mu + 1))$ ($= 1/2 \ne 1$ at $\mu = 1$). Scaling `unitCartesianRealHarmonic` by
  $1 / \sqrt{\mu(\mu + 1)}$ (`unitDivFreeVSH`) restores exact vector orthonormality and Eq. (11).
  In addition, Eq. (11) prints `\mathbf{f(\vx)}^T` where $\mathbf{u}(\mathbf{x})^\mathrm{T}$ is
  meant.
-/

public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557


noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Divergence-Free Vector Spherical Harmonics and Angular Derivations -/

/-- Extrinsic Cartesian divergence-free vector spherical harmonic
$\mathbf{w}_\mu^\nu(\mathbf{x}) = \mathbf{L}_{\mathbf{x}} Y_\mu^\nu(\mathbf{x})$ on $\mathbb{R}^3$.
-/
def divFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  TangentialCalculus.surfaceCurl (cartesianRealHarmonic μ ν) x
theorem divFreeVSH_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    divFreeVSH μ ν x = TangentialCalculus.surfaceCurl (cartesianRealHarmonic μ ν) x := by rfl
@[simp, grind =] theorem divFreeVSH_zero_left (ν : ℤ) (x : Fin 3 → ℝ) :
    divFreeVSH 0 ν x = 0 := by
  rw [divFreeVSH_def]; by_cases hν : ν = 0
  · subst hν; rw [show cartesianRealHarmonic 0 0 = fun _ ↦ Real.sqrt (1 / (4 * π)) from
      funext cartesianRealHarmonic_zero_zero, TangentialCalculus.surfaceCurl_const]
  · rw [show cartesianRealHarmonic 0 ν = fun _ ↦ 0 from
      funext (cartesianRealHarmonic_eq_zero_of_abs_gt (abs_pos.mpr hν)),
      TangentialCalculus.surfaceCurl_const]
@[simp, grind =] theorem divFreeVSH_eq_zero_of_lt {μ : ℕ} {ν : ℤ} (hν : ν < -(μ : ℤ))
    (x : Fin 3 → ℝ) : divFreeVSH μ ν x = 0 := by
  rw [divFreeVSH_def, show cartesianRealHarmonic μ ν = fun _ ↦ 0 from
    funext (cartesianRealHarmonic_eq_zero_of_lt hν), TangentialCalculus.surfaceCurl_const]
@[simp, grind =] theorem divFreeVSH_eq_zero_of_gt {μ : ℕ} {ν : ℤ} (hν : (μ : ℤ) < ν)
    (x : Fin 3 → ℝ) : divFreeVSH μ ν x = 0 := by
  rw [divFreeVSH_def, show cartesianRealHarmonic μ ν = fun _ ↦ 0 from
    funext (cartesianRealHarmonic_eq_zero_of_gt hν), TangentialCalculus.surfaceCurl_const]
/-- Vanishing of `divFreeVSH μ ν` outside `|ν| ≤ μ`. -/
theorem divFreeVSH_eq_zero_of_abs_gt {μ : ℕ} {ν : ℤ} (hν : (μ : ℤ) < |ν|) (x : Fin 3 → ℝ) :
    divFreeVSH μ ν x = 0 := by
  rw [divFreeVSH_def, show cartesianRealHarmonic μ ν = fun _ ↦ 0 from
    funext (cartesianRealHarmonic_eq_zero_of_abs_gt hν), TangentialCalculus.surfaceCurl_const]
/-- Global $C^\infty$ smoothness of `divFreeVSH μ ν` on `Fin 3 → ℝ`. -/
theorem contDiff_divFreeVSH (μ : ℕ) (ν : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (divFreeVSH μ ν) :=
  TangentialCalculus.contDiff_top_surfaceCurl (contDiff_cartesianRealHarmonic μ ν)
@[simp, grind =] theorem dotProduct_self_divFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    dotProduct x (divFreeVSH μ ν x) = 0 :=
  TangentialCalculus.dotProduct_self_surfaceCurl (cartesianRealHarmonic μ ν) x
/-- Exact pointwise surface divergence-freeness of `divFreeVSH μ ν` on $\mathbb{S}^2$. -/
@[simp, grind =] theorem vecSurfaceDiv_divFreeVSH_sphere (μ : ℕ) (ν : ℤ) (x : S2) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp (divFreeVSH μ ν) x.1.ofLp = 0 :=
  TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top
    (contDiff_cartesianRealHarmonic μ ν) x
private lemma ambientGrad_aeval_mvPoly (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    TangentialCalculus.ambientGrad (fun y ↦ MvPolynomial.aeval y P) x i =
      MvPolynomial.aeval x (MvPolynomial.pderiv i P) := by
  have heq : (fun y : Fin 3 → ℝ ↦ MvPolynomial.aeval y P) = fun y ↦ MvPolynomial.eval y P :=
    funext fun y ↦ congrFun (MvPolynomial.aeval_eq_eval y) P
  rw [TangentialCalculus.ambientGrad_apply, heq, (P.hasFDerivAt_eval x).fderiv,
    congrFun (MvPolynomial.aeval_eq_eval x) (MvPolynomial.pderiv i P)]; simp [Pi.single_apply]
/-- For any polynomial `P : MvPolynomial (Fin 3) ℝ`, `surfaceCurl (fun y ↦ aeval y P) x` equals
`(L_{12} P, L_{20} P, L_{01} P)` evaluated at `x`. -/
theorem surfaceCurl_aeval_mvPoly (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    TangentialCalculus.surfaceCurl (fun y ↦ MvPolynomial.aeval y P) x =
      ![MvPolynomial.aeval x (MvPolynomial.angularDeriv 1 2 P),
        MvPolynomial.aeval x (MvPolynomial.angularDeriv 2 0 P),
        MvPolynomial.aeval x (MvPolynomial.angularDeriv 0 1 P)] := by
  ext k; rw [TangentialCalculus.surfaceCurl_eq_cross]; fin_cases k
  · change x 1 * TangentialCalculus.ambientGrad _ x 2 -
        x 2 * TangentialCalculus.ambientGrad _ x 1 = _
    rw [ambientGrad_aeval_mvPoly, ambientGrad_aeval_mvPoly, MvPolynomial.angularDeriv_apply]; simp
  · change x 2 * TangentialCalculus.ambientGrad _ x 0 -
        x 0 * TangentialCalculus.ambientGrad _ x 2 = _
    rw [ambientGrad_aeval_mvPoly, ambientGrad_aeval_mvPoly, MvPolynomial.angularDeriv_apply]; simp
  · change x 0 * TangentialCalculus.ambientGrad _ x 1 -
        x 1 * TangentialCalculus.ambientGrad _ x 0 = _
    rw [ambientGrad_aeval_mvPoly, ambientGrad_aeval_mvPoly, MvPolynomial.angularDeriv_apply]; simp
/-- **Polynomial angular-momentum derivation identity**: at every `x : Fin 3 → ℝ`,
`divFreeVSH μ ν x` is `(L_{12}, L_{20}, L_{01})` applied to `cartesianRealHarmonicMvPoly μ ν`. -/
theorem divFreeVSH_eq_aeval_angularDeriv (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    divFreeVSH μ ν x =
      ![MvPolynomial.aeval x (MvPolynomial.angularDeriv 1 2 (cartesianRealHarmonicMvPoly μ ν)),
        MvPolynomial.aeval x (MvPolynomial.angularDeriv 2 0 (cartesianRealHarmonicMvPoly μ ν)),
        MvPolynomial.aeval x
          (MvPolynomial.angularDeriv 0 1 (cartesianRealHarmonicMvPoly μ ν))] := by
  rw [divFreeVSH_def, show cartesianRealHarmonic μ ν =
    fun y ↦ MvPolynomial.aeval y (cartesianRealHarmonicMvPoly μ ν) from
    funext fun y ↦ (aeval_cartesianRealHarmonicMvPoly μ ν y).symm]
  exact surfaceCurl_aeval_mvPoly (cartesianRealHarmonicMvPoly μ ν) x
/-- Pointwise identity expressing `divFreeVSH μ₁ ν₁ x ⬝ᵥ divFreeVSH μ₂ ν₂ x` as
$\frac{1}{2} \sum_{i,j} (L_{ij} Y_{\mu_1}^{\nu_1})(x)\,(L_{ij} Y_{\mu_2}^{\nu_2})(x)$. -/
theorem dotProduct_divFreeVSH_eq_sum_angularDeriv (μ₁ μ₂ : ℕ) (ν₁ ν₂ : ℤ) (x : Fin 3 → ℝ) :
    dotProduct (divFreeVSH μ₁ ν₁ x) (divFreeVSH μ₂ ν₂ x) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        MvPolynomial.aeval x (MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ₁ ν₁)) *
          MvPolynomial.aeval x
            (MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ₂ ν₂)) := by
  have hself (a : Fin 3) (Q : MvPolynomial (Fin 3) ℝ) :
      MvPolynomial.angularDeriv a a Q = 0 := by rw [MvPolynomial.angularDeriv_self]; rfl
  have hswap (a b : Fin 3) (Q : MvPolynomial (Fin 3) ℝ) :
      MvPolynomial.angularDeriv a b Q = -MvPolynomial.angularDeriv b a Q := by
    rw [MvPolynomial.angularDeriv_swap]; rfl
  rw [divFreeVSH_eq_aeval_angularDeriv, divFreeVSH_eq_aeval_angularDeriv, dotProduct]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hself, map_zero, mul_zero, hswap 1 0, hswap 0 2, hswap 2 1, map_neg]; ring
/-- Commutation of `MvPolynomial.laplacian` with `MvPolynomial.angularDeriv i j`. -/
theorem laplacian_angularDeriv (i j : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.laplacian (MvPolynomial.angularDeriv i j P) =
      MvPolynomial.angularDeriv i j (MvPolynomial.laplacian P) := by
  have hmul (a b : Fin 3) : MvPolynomial.laplacian (MvPolynomial.X a * MvPolynomial.pderiv b P) =
      2 * MvPolynomial.pderiv a (MvPolynomial.pderiv b P) +
        MvPolynomial.X a * MvPolynomial.pderiv b (MvPolynomial.laplacian P) := by
    rw [MvPolynomial.laplacian_mul, MvPolynomial.laplacian_X, zero_mul, zero_add]
    have hsum : ∑ k : Fin 3, MvPolynomial.pderiv k (MvPolynomial.X a : MvPolynomial (Fin 3) ℝ) *
        MvPolynomial.pderiv k (MvPolynomial.pderiv b P) =
        MvPolynomial.pderiv a (MvPolynomial.pderiv b P) := by
      simp [MvPolynomial.pderiv_X, Pi.single_apply]
    have hcomm : MvPolynomial.laplacian (MvPolynomial.pderiv b P) =
        MvPolynomial.pderiv b (MvPolynomial.laplacian P) := by
      rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [MvPolynomial.pderiv_comm k b, MvPolynomial.pderiv_comm k b]
    rw [hsum, hcomm]
  rw [MvPolynomial.angularDeriv_apply, map_sub, hmul i j, hmul j i, MvPolynomial.pderiv_comm i j,
    MvPolynomial.angularDeriv_apply]; ring
/-- Every planar angular-momentum derivation preserves `MvPolynomial.harmonicSubmodule (Fin 3) ℝ d`.
-/
theorem angularDeriv_mem_harmonicSubmodule {d : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) (i j : Fin 3) :
    MvPolynomial.angularDeriv i j P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d := by
  obtain ⟨hhom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  exact MvPolynomial.mem_harmonicSubmodule_iff.mpr
    ⟨hhom.angularDeriv i j, by rw [laplacian_angularDeriv, hlap, map_zero]⟩
/-- Closed form for $\mathbf{w}_1^0(\mathbf{x}) = \sqrt{3 / (4\pi)}\,(x_1, -x_0, 0)$. -/
theorem divFreeVSH_one_zero (x : Fin 3 → ℝ) :
    divFreeVSH 1 0 x = Real.sqrt (3 / (4 * π)) • ![x 1, -x 0, 0] := by
  have heq : cartesianRealHarmonic 1 0 = fun y ↦ Real.sqrt (3 / (4 * π)) *
      MvPolynomial.aeval y (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) := by
    funext y; rw [cartesianRealHarmonic_one_zero]; simp
  rw [divFreeVSH_def, heq, TangentialCalculus.surfaceCurl_const_smul, surfaceCurl_aeval_mvPoly]
  ext k
  have h0 := MvPolynomial.angularDeriv_X (R := ℝ) (1 : Fin 3) 2 2
  have h1 := MvPolynomial.angularDeriv_X (R := ℝ) (2 : Fin 3) 0 2
  have h2 := MvPolynomial.angularDeriv_X (R := ℝ) (0 : Fin 3) 1 2
  fin_cases k <;> simp [h0, h1, h2]

/-! ## Section 2: $L^2(\mathbb{S}^2)$ Inner Products, Normalization Discrepancy, and Completeness -/

private lemma integrable_aeval_sphere (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : S2 ↦ MvPolynomial.aeval x.1.ofLp P) (volume : Measure E3).toSphere := by
  have heq : (fun x : S2 ↦ MvPolynomial.aeval x.1.ofLp P) =
      fun x ↦ MvPolynomial.sphereEval P x := funext fun x ↦ by
    rw [congrFun (MvPolynomial.aeval_eq_eval x.1.ofLp) P, ← MvPolynomial.sphereEval_apply]
  rw [heq]; exact (MvPolynomial.sphereEval P).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- Every angular-momentum derivative `angularDeriv i j P` has zero integral over $\mathbb{S}^2$. -/
theorem integral_toSphere_aeval_angularDeriv_eq_zero (i j : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P)
      ∂(volume : Measure E3).toSphere = 0 := by
  let K : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
    { carrier := {Q | ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j Q)
        ∂(volume : Measure E3).toSphere = 0}
      zero_mem' := by simp
      add_mem' := fun {Q₁ Q₂} h₁ h₂ ↦ by
        change ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j (Q₁ + Q₂))
          ∂(volume : Measure E3).toSphere = 0
        simp_rw [map_add]
        rw [integral_add (integrable_aeval_sphere _) (integrable_aeval_sphere _), h₁, h₂, add_zero]
      smul_mem' := fun c {Q} hQ ↦ by
        change ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j (c • Q))
          ∂(volume : Measure E3).toSphere = 0
        simp_rw [Derivation.map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply]; rw [integral_const_mul, hQ, mul_zero] }
  have hharm (d : ℕ) : MvPolynomial.harmonicSubmodule (Fin 3) ℝ d ≤ K := fun h hh ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · have hhom0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hh).1
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hhom0
      change ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j h)
        ∂(volume : Measure E3).toSphere = 0
      rw [hhom0, MvPolynomial.angularDeriv_apply, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C]
      simp
    · have hq := angularDeriv_mem_harmonicSubmodule hh i j
      have h1 : (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 :=
        MvPolynomial.mem_harmonicSubmodule_iff.mpr
          ⟨MvPolynomial.isHomogeneous_one _ _, by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩
      have horth := MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hq h1 hd
      change ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j h)
        ∂(volume : Measure E3).toSphere = 0
      have hcongr (u : S2) : MvPolynomial.sphereEval (MvPolynomial.angularDeriv i j h) u *
          MvPolynomial.sphereEval 1 u = MvPolynomial.aeval u.1.ofLp
          (MvPolynomial.angularDeriv i j h) := by
        rw [map_one, ContinuousMap.one_apply, mul_one, MvPolynomial.sphereEval_apply,
          ← congrFun (MvPolynomial.aeval_eq_eval u.1.ofLp) _]
      simpa only [hcongr] using horth
  have hnormSq_mul (Q : MvPolynomial (Fin 3) ℝ) (hQ : Q ∈ K) :
      MvPolynomial.normSq (Fin 3) ℝ * Q ∈ K := by
    change ∫ x : S2, MvPolynomial.aeval x.1.ofLp
        (MvPolynomial.angularDeriv i j (MvPolynomial.normSq (Fin 3) ℝ * Q))
        ∂(volume : Measure E3).toSphere = 0
    have hns : MvPolynomial.angularDeriv i j (MvPolynomial.normSq (Fin 3) ℝ) = 0 := by
      rw [MvPolynomial.angularDeriv_apply, MvPolynomial.pderiv_normSq, MvPolynomial.pderiv_normSq]
      ring
    have hleib : MvPolynomial.angularDeriv i j (MvPolynomial.normSq (Fin 3) ℝ * Q) =
        MvPolynomial.normSq (Fin 3) ℝ * MvPolynomial.angularDeriv i j Q := by
      rw [Derivation.leibniz, hns, smul_zero, add_zero, smul_eq_mul]
    have hcongr (x : S2) : MvPolynomial.aeval x.1.ofLp
        (MvPolynomial.normSq (Fin 3) ℝ * MvPolynomial.angularDeriv i j Q) =
        MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j Q) := by
      have hR : MvPolynomial.aeval x.1.ofLp (MvPolynomial.normSq (Fin 3) ℝ) = 1 := by
        rw [congrFun (MvPolynomial.aeval_eq_eval x.1.ofLp) _, ← MvPolynomial.sphereEval_apply,
          MvPolynomial.sphereEval_normSq, ContinuousMap.one_apply]
      rw [map_mul, hR, one_mul]
    simp_rw [hleib, hcongr]; exact hQ
  have hnormSq_pow (k : ℕ) (Q : MvPolynomial (Fin 3) ℝ) (hQ : Q ∈ K) :
      MvPolynomial.normSq (Fin 3) ℝ ^ k * Q ∈ K := by
    induction k with
    | zero => simpa using hQ
    | succ k ih => rw [pow_succ', mul_assoc]; exact hnormSq_mul _ ih
  have hhom_le (m : ℕ) : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ m ≤ K := by
    rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]
    refine iSup_le fun k ↦ iSup_le fun _ ↦ ?_
    rintro _ ⟨h, hh, rfl⟩; exact hnormSq_pow k h (hharm (m - 2 * k) hh)
  rw [(MvPolynomial.sum_homogeneousComponent (φ := P)).symm]
  exact K.sum_mem fun m _ ↦ hhom_le m (MvPolynomial.homogeneousComponent_isHomogeneous m P)
/-- **Skew-symmetry of `MvPolynomial.angularDeriv i j` on $\mathbb{S}^2$**. -/
theorem integral_toSphere_aeval_angularDeriv_mul (i j : Fin 3) (P Q : MvPolynomial (Fin 3) ℝ) :
    ∫ x : S2, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P) *
        MvPolynomial.aeval x.1.ofLp Q ∂(volume : Measure E3).toSphere =
      -∫ x : S2, MvPolynomial.aeval x.1.ofLp P *
        MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j Q)
        ∂(volume : Measure E3).toSphere := by
  have hz := integral_toSphere_aeval_angularDeriv_eq_zero i j (P * Q)
  have hleib (x : S2) : MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j (P * Q)) =
      MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P) *
        MvPolynomial.aeval x.1.ofLp Q + MvPolynomial.aeval x.1.ofLp P *
        MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j Q) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring
  simp_rw [hleib] at hz
  rw [integral_add
    (by simpa [map_mul] using integrable_aeval_sphere (MvPolynomial.angularDeriv i j P * Q))
    (by simpa [map_mul] using integrable_aeval_sphere (P * MvPolynomial.angularDeriv i j Q))] at hz
  linarith
/-- **Exact $L^2(\mathbb{S}^2; \mathbb{R}^3)$ vector inner product identity**:
$\int_{\mathbb{S}^2} \mathbf{w}_{\mu_1}^{\nu_1} \cdot \mathbf{w}_{\mu_2}^{\nu_2}\,dS =
\mu_1(\mu_1 + 1) \int_{\mathbb{S}^2} Y_{\mu_1}^{\nu_1} Y_{\mu_2}^{\nu_2}\,dS$. -/
theorem integral_toSphere_dotProduct_divFreeVSH (μ₁ μ₂ : ℕ) (ν₁ ν₂ : ℤ) :
    ∫ x : S2, dotProduct (divFreeVSH μ₁ ν₁ x.1.ofLp) (divFreeVSH μ₂ ν₂ x.1.ofLp)
        ∂(volume : Measure E3).toSphere =
      (μ₁ : ℝ) * (μ₁ + 1) * ∫ x : S2,
        cartesianRealHarmonic μ₁ ν₁ x.1.ofLp * cartesianRealHarmonic μ₂ ν₂ x.1.ofLp
        ∂(volume : Measure E3).toSphere := by
  set P₁ := cartesianRealHarmonicMvPoly μ₁ ν₁; set P₂ := cartesianRealHarmonicMvPoly μ₂ ν₂
  simp_rw [dotProduct_divFreeVSH_eq_sum_angularDeriv]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ by
    simpa [map_sum, map_mul] using integrable_aeval_sphere
      (∑ j : Fin 3, MvPolynomial.angularDeriv i j P₁ * MvPolynomial.angularDeriv i j P₂)]
  have hrow (i : Fin 3) :
      ∫ x : S2, (∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P₁) *
            MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P₂))
          ∂(volume : Measure E3).toSphere =
        -∫ x : S2, ∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp
            (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁)) *
            MvPolynomial.aeval x.1.ofLp P₂ ∂(volume : Measure E3).toSphere := by
    rw [integral_finsetSum _ fun j _ ↦ by
          simpa [map_mul] using integrable_aeval_sphere
            (MvPolynomial.angularDeriv i j P₁ * MvPolynomial.angularDeriv i j P₂),
      integral_finsetSum _ fun j _ ↦ by
          simpa [map_mul] using integrable_aeval_sphere
            (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁) * P₂),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have h := integral_toSphere_aeval_angularDeriv_mul i j (MvPolynomial.angularDeriv i j P₁) P₂
      linarith
  have hsum_row : ∑ i : Fin 3,
      ∫ x : S2, (∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P₁) *
            MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P₂))
          ∂(volume : Measure E3).toSphere =
      -∫ x : S2, ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁)) *
          MvPolynomial.aeval x.1.ofLp P₂ ∂(volume : Measure E3).toSphere := by
    simp_rw [hrow, Finset.sum_neg_distrib]; congr 1
    exact (integral_finsetSum _ fun i _ ↦ by
      simpa [map_sum, map_mul] using integrable_aeval_sphere
        (∑ j : Fin 3, MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁) * P₂)).symm
  rw [hsum_row, mul_neg, ← neg_mul, ← integral_const_mul]
  have hcasimir (x : S2) : -(1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁)) *
          MvPolynomial.aeval x.1.ofLp P₂ = (μ₁ : ℝ) * (μ₁ + 1) *
        (cartesianRealHarmonic μ₁ ν₁ x.1.ofLp * cartesianRealHarmonic μ₂ ν₂ x.1.ofLp) := by
    have hmul : ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁)) *
          MvPolynomial.aeval x.1.ofLp P₂ = (∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P₁))) *
        MvPolynomial.aeval x.1.ofLp P₂ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    have hsum := sum_sq_angularDeriv_cartesianRealHarmonicMvPoly_sphere μ₁ ν₁ x
    rw [hmul, aeval_cartesianRealHarmonicMvPoly]
    linear_combination -cartesianRealHarmonic μ₂ ν₂ x.1.ofLp * hsum
  simp_rw [hcasimir]; rw [integral_const_mul]
/-- Closed-form $L^2(\mathbb{S}^2; \mathbb{R}^3)$ vector inner product of `divFreeVSH` for valid
orders $|\nu_1| \le \mu_1$ and $|\nu_2| \le \mu_2$. -/
theorem integral_toSphere_dotProduct_divFreeVSH_of_abs_le {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hν₁ : |ν₁| ≤ (μ₁ : ℤ)) (hν₂ : |ν₂| ≤ (μ₂ : ℤ)) :
    ∫ x : S2, dotProduct (divFreeVSH μ₁ ν₁ x.1.ofLp) (divFreeVSH μ₂ ν₂ x.1.ofLp)
        ∂(volume : Measure E3).toSphere =
      if (μ₁, ν₁) = (μ₂, ν₂) then
        (μ₁ : ℝ) * (μ₁ + 1) * (if ν₁ = 0 then 1 else 1 / 2) else 0 := by
  rw [integral_toSphere_dotProduct_divFreeVSH,
    integral_toSphere_cartesianRealHarmonic_mul hν₁ hν₂]; split_ifs <;> ring
/-- Unconditional $L^2(\mathbb{S}^2; \mathbb{R}^3)$ orthogonality of `divFreeVSH` for distinct
mode pairs. -/
theorem integral_toSphere_dotProduct_divFreeVSH_eq_zero_of_ne {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hne : (μ₁, ν₁) ≠ (μ₂, ν₂)) :
    ∫ x : S2, dotProduct (divFreeVSH μ₁ ν₁ x.1.ofLp) (divFreeVSH μ₂ ν₂ x.1.ofLp)
        ∂(volume : Measure E3).toSphere = 0 := by
  rw [integral_toSphere_dotProduct_divFreeVSH,
    integral_toSphere_cartesianRealHarmonic_mul_eq_zero_of_ne hne, mul_zero]
private lemma aeval_angularDeriv_sq_sphere_le (μ : ℕ) (ν : ℤ) (x : S2) (i j : Fin 3) :
    (MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^
        2 ≤ ((2 * (μ : ℝ) + 1) / (4 * π)) * ∫ u : S2, (MvPolynomial.aeval u.1.ofLp
          (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^ 2
          ∂(volume : Measure E3).toSphere := by
  let Q := MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν)
  have hQ : Q ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ μ :=
    angularDeriv_mem_harmonicSubmodule (solidRealHarmonicMvPoly_mem_harmonicSubmodule μ ν) i j
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ :=
    ⟨MvPolynomial.sphereEval Q, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hQ⟩
  have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp μ Y
  set fLp := ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure E3) ℝ Y.1
  have habs : |Y.1 x| ≤ Real.sqrt (2 * (μ : ℝ) + 1) * ‖fLp‖ := by
    rw [MvPolynomial.finrank_harmonicSubmodule_fin_three] at hnik
    exact (ContinuousMap.norm_coe_le_norm Y.1 x).trans
      (by simpa [Nat.cast_add, Nat.cast_mul, fLp] using hnik)
  have hsq : (Y.1 x) ^ 2 ≤ (Real.sqrt (2 * (μ : ℝ) + 1) * ‖fLp‖) ^ 2 := by
    rw [← sq_abs (Y.1 x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, L2.inner_def] at hsq
  have hint_eq : ∫ u : S2, ⟪fLp u, fLp u⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E3 =
      (1 / (4 * π)) * ∫ u : S2, (Y.1 u) ^ 2 ∂(volume : Measure E3).toSphere := by
    have hae : ∫ u : S2, ⟪fLp u, fLp u⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E3 =
        ∫ u : S2, (Y.1 u) ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
        (TauCeti.Probability.uniformSphereMeasure E3) (𝕜 := ℝ) Y.1] with u hu
      rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hae, MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  rw [hint_eq] at hsq
  have hYx (u : S2) : Y.1 u = MvPolynomial.aeval u.1.ofLp Q := by
    change MvPolynomial.sphereEval Q u = _
    rw [MvPolynomial.sphereEval_apply, ← congrFun (MvPolynomial.aeval_eq_eval u.1.ofLp) Q]
  simp_rw [hYx] at hsq; exact hsq.trans_eq (by ring)
/-- **Sharp uniform $L^\infty(\mathbb{S}^2)$ bound on `divFreeVSH`**:
$\|\mathbf{w}_\mu^\nu(x)\|_2 \le \sqrt{(2\mu + 1)\mu(\mu + 1) / (4\pi)}$. -/
theorem norm_divFreeVSH_sphere_le_sqrt (μ : ℕ) (ν : ℤ) (x : S2) :
    ‖WithLp.toLp 2 (divFreeVSH μ ν x.1.ofLp)‖ ≤
      Real.sqrt ((2 * (μ : ℝ) + 1) * (μ : ℝ) * ((μ : ℝ) + 1) / (4 * π)) := by
  have hnorm_sq : ‖(WithLp.toLp 2 (divFreeVSH μ ν x.1.ofLp) : E3)‖ ^ 2 ≤
      (2 * (μ : ℝ) + 1) * (μ : ℝ) * ((μ : ℝ) + 1) / (4 * π) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ i : Fin 3, ‖(WithLp.toLp 2 (divFreeVSH μ ν x.1.ofLp) : E3) i‖ ^ 2 =
        dotProduct (divFreeVSH μ ν x.1.ofLp) (divFreeVSH μ ν x.1.ofLp) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, dotProduct_divFreeVSH_eq_sum_angularDeriv]
    simp_rw [← sq, ← aeval_angularDeriv_solidRealHarmonicMvPoly_sphere]
    have hsum_le : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^ 2 ≤
        ((2 * (μ : ℝ) + 1) / (4 * π)) * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ u : S2, (MvPolynomial.aeval u.1.ofLp
            (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^ 2
            ∂(volume : Measure E3).toSphere) := by
      calc (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (MvPolynomial.aeval x.1.ofLp
              (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^ 2
          ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ((2 * (μ : ℝ) + 1) / (4 * π)) *
              ∫ u : S2, (MvPolynomial.aeval u.1.ofLp
                (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^ 2
                ∂(volume : Measure E3).toSphere :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ aeval_angularDeriv_sq_sphere_le μ ν x i j)
              (by positivity)
        _ = _ := by simp_rw [← Finset.mul_sum]; ring
    have hint_tot : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∫ u : S2, (MvPolynomial.aeval u.1.ofLp
            (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) ^ 2
            ∂(volume : Measure E3).toSphere =
        ∫ u : S2, dotProduct (divFreeVSH μ ν u.1.ofLp) (divFreeVSH μ ν u.1.ofLp)
          ∂(volume : Measure E3).toSphere := by
      simp_rw [aeval_angularDeriv_solidRealHarmonicMvPoly_sphere, sq]
      rw [← Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ by
          simpa [map_mul] using integrable_aeval_sphere
            (MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν) *
              MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν)),
        ← integral_finsetSum _ fun i _ ↦ by
          simpa [map_sum, map_mul] using integrable_aeval_sphere
            (∑ j : Fin 3, MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν) *
              MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν)),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u ↦
        (dotProduct_divFreeVSH_eq_sum_angularDeriv μ μ ν ν u.1.ofLp).symm)
    have hscalar_le : ∫ u : S2,
        cartesianRealHarmonic μ ν u.1.ofLp * cartesianRealHarmonic μ ν u.1.ofLp
          ∂(volume : Measure E3).toSphere ≤ 1 := by
      by_cases hν : |ν| ≤ (μ : ℤ)
      · rw [integral_toSphere_cartesianRealHarmonic_mul hν hν]; split_ifs <;> norm_num
      · simp [cartesianRealHarmonic_eq_zero_of_abs_gt (not_le.mp hν)]
    refine hsum_le.trans ?_; rw [hint_tot, integral_toSphere_dotProduct_divFreeVSH]
    calc ((2 * (μ : ℝ) + 1) / (4 * π)) * ((μ : ℝ) * ((μ : ℝ) + 1) * ∫ u : S2,
            cartesianRealHarmonic μ ν u.1.ofLp * cartesianRealHarmonic μ ν u.1.ofLp
              ∂(volume : Measure E3).toSphere)
        ≤ ((2 * (μ : ℝ) + 1) / (4 * π)) * ((μ : ℝ) * ((μ : ℝ) + 1) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscalar_le (by positivity))
            (by positivity)
      _ = (2 * (μ : ℝ) + 1) * (μ : ℝ) * ((μ : ℝ) + 1) / (4 * π) := by ring
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hnorm_sq
/-- Explicit polynomial-growth uniform bound on $\mathbb{S}^2$:
$\|\mathbf{w}_\mu^\nu(x)\|_2 \le (\mu + 1)^2$. -/
theorem norm_divFreeVSH_sphere_le_pow (μ : ℕ) (ν : ℤ) (x : S2) :
    ‖WithLp.toLp 2 (divFreeVSH μ ν x.1.ofLp)‖ ≤ ((μ : ℝ) + 1) ^ 2 := by
  refine (norm_divFreeVSH_sphere_le_sqrt μ ν x).trans ?_
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((μ : ℝ) + 1) ^ 2)]
  refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ (by positivity : 0 < 4 * π)]
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi; have hμ : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
  nlinarith [sq_nonneg (μ : ℝ), pow_nonneg hμ 3, pow_nonneg hμ 4]

/-! ### Normalization Discrepancy Witness (`paperNormalizedDivFreeVSH`) -/

/-- The $1 / (\mu(\mu + 1))$-scaled divergence-free vector spherical harmonic
$\overline{\mathbf{w}}_\mu^\nu(\mathbf{x}) = \frac{1}{\mu(\mu + 1)} \mathbf{w}_\mu^\nu(\mathbf{x})$
with squared $L^2(\mathbb{S}^2)$ norm $1 / (\mu(\mu + 1))$ at $\nu = 0$. -/
def paperNormalizedDivFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / ((μ : ℝ) * ((μ : ℝ) + 1))) • divFreeVSH μ ν x
theorem paperNormalizedDivFreeVSH_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    paperNormalizedDivFreeVSH μ ν x =
      (1 / ((μ : ℝ) * ((μ : ℝ) + 1))) • divFreeVSH μ ν x := by rfl
/-- For every degree $1 \le \mu$, `paperNormalizedDivFreeVSH μ 0` has squared
$L^2(\mathbb{S}^2; \mathbb{R}^3)$ norm $1 / (\mu(\mu + 1)) \ne 1$. -/
theorem integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_zero {μ : ℕ} (hμ : 1 ≤ μ) :
    ∫ x : S2, dotProduct (paperNormalizedDivFreeVSH μ 0 x.1.ofLp)
        (paperNormalizedDivFreeVSH μ 0 x.1.ofLp) ∂(volume : Measure E3).toSphere =
      1 / ((μ : ℝ) * ((μ : ℝ) + 1)) := by
  have hM : ((μ : ℝ) * ((μ : ℝ) + 1)) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (μ : ℝ) := Nat.one_le_cast.mpr hμ; positivity
  simp_rw [paperNormalizedDivFreeVSH_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ← mul_assoc]
  rw [integral_const_mul, integral_toSphere_dotProduct_divFreeVSH_of_abs_le (by simp) (by simp)]
  simp only [↓reduceIte, mul_one]; field_simp [hM]
/-- At $\mu = 1, \nu = 0$, `paperNormalizedDivFreeVSH 1 0` has squared norm $1 / 2 \ne 1$. -/
theorem integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_one_zero_ne_one :
    ∫ x : S2, dotProduct (paperNormalizedDivFreeVSH 1 0 x.1.ofLp)
        (paperNormalizedDivFreeVSH 1 0 x.1.ofLp) ∂(volume : Measure E3).toSphere = 1 / 2 ∧
      ∫ x : S2, dotProduct (paperNormalizedDivFreeVSH 1 0 x.1.ofLp)
          (paperNormalizedDivFreeVSH 1 0 x.1.ofLp) ∂(volume : Measure E3).toSphere ≠ 1 := by
  have h := integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_zero (μ := 1) le_rfl
  norm_num at h; exact ⟨h, by rw [h]; norm_num⟩
/-- Evaluating the unweighted normalized VSH expansion on $\mathbf{u} = \overline{\mathbf{w}}_1^0$
at $(1, 0, 0) \in \mathbb{S}^2$ yields $\frac{1}{2} \overline{\mathbf{w}}_1^0(1, 0, 0) \ne
\overline{\mathbf{w}}_1^0(1, 0, 0)$. -/
theorem tsum_paperNormalizedDivFreeVSH_one_zero_ne_self :
    let x₀ : S2 := ⟨WithLp.toLp 2 ![1, 0, 0],
      (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
        (by rw [TangentialCalculus.isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three])⟩
    Summable (fun μ : ℕ ↦ if μ = 0 then (0 : Fin 3 → ℝ) else
      ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, (∫ y : S2, dotProduct (paperNormalizedDivFreeVSH 1 0 y.1.ofLp)
          (paperNormalizedDivFreeVSH μ ν y.1.ofLp) ∂(volume : Measure E3).toSphere) •
          paperNormalizedDivFreeVSH μ ν x₀.1.ofLp) ∧
    (∑' μ : ℕ, if μ = 0 then (0 : Fin 3 → ℝ) else
      ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, (∫ y : S2, dotProduct (paperNormalizedDivFreeVSH 1 0 y.1.ofLp)
          (paperNormalizedDivFreeVSH μ ν y.1.ofLp) ∂(volume : Measure E3).toSphere) •
          paperNormalizedDivFreeVSH μ ν x₀.1.ofLp) ≠ paperNormalizedDivFreeVSH 1 0 x₀.1.ofLp := by
  intro x₀
  have hterm (μ : ℕ) : (if μ = 0 then (0 : Fin 3 → ℝ) else ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        (∫ y : S2, dotProduct (paperNormalizedDivFreeVSH 1 0 y.1.ofLp)
          (paperNormalizedDivFreeVSH μ ν y.1.ofLp) ∂(volume : Measure E3).toSphere) •
          paperNormalizedDivFreeVSH μ ν x₀.1.ofLp) =
      if μ = 1 then (1 / 2 : ℝ) • paperNormalizedDivFreeVSH 1 0 x₀.1.ofLp else 0 := by
    by_cases hμ1 : μ = 1
    · subst hμ1; simp only [one_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : ℤ) (fun ν _ hν ↦ by
          simp_rw [paperNormalizedDivFreeVSH_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            ← mul_assoc]
          rw [integral_const_mul, integral_toSphere_dotProduct_divFreeVSH_eq_zero_of_ne
            (fun h ↦ hν (Prod.ext_iff.mp h).2.symm), mul_zero, zero_smul])
        (fun h0 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0),
        integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_one_zero_ne_one.1]
    · by_cases hμ0 : μ = 0
      · subst hμ0; simp
      · simp only [hμ0, hμ1, ↓reduceIte]; refine Finset.sum_eq_zero fun ν _ ↦ ?_
        simp_rw [paperNormalizedDivFreeVSH_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          ← mul_assoc]
        rw [integral_const_mul, integral_toSphere_dotProduct_divFreeVSH_eq_zero_of_ne
          (fun h ↦ hμ1 (Prod.ext_iff.mp h).1.symm), mul_zero, zero_smul]
  simp_rw [hterm]
  have hsum := hasSum_ite_eq (1 : ℕ) ((1 / 2 : ℝ) • paperNormalizedDivFreeVSH 1 0 x₀.1.ofLp)
  refine ⟨hsum.summable, ?_⟩; rw [hsum.tsum_eq]; intro heq; have hcoord := congrFun heq 1
  simp only [paperNormalizedDivFreeVSH_def, divFreeVSH_one_zero, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
  have hx0 : x₀.1.ofLp 0 = 1 := rfl; rw [hx0] at hcoord
  exact (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (3 / (4 * π))).ne' (by linarith)

/-! ### Repaired Unit-Orthonormal Divergence-Free VSH and $L^2_{\mathrm{div}}(\mathbb{S}^2)$ -/

/-- Repaired unit-$L^2(\mathbb{S}^2; \mathbb{R}^3)$-orthonormal divergence-free vector spherical
harmonic $\widetilde{\mathbf{w}}_\mu^\nu(\mathbf{x})$, equal to `0` at $\mu = 0$ and to
$\frac{1}{\sqrt{\mu(\mu + 1)}}\,\mathbf{L}_{\mathbf{x}} \widetilde{Y}_\mu^\nu(\mathbf{x})$ for
$\mu \ge 1$. -/
def unitDivFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if μ = 0 then 0 else (1 / Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1))) •
    TangentialCalculus.surfaceCurl (unitCartesianRealHarmonic μ ν) x
theorem unitDivFreeVSH_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    unitDivFreeVSH μ ν x = if μ = 0 then 0 else (1 / Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1))) •
      TangentialCalculus.surfaceCurl (unitCartesianRealHarmonic μ ν) x := by rfl
@[simp, grind =] theorem unitDivFreeVSH_zero_left (ν : ℤ) (x : Fin 3 → ℝ) :
    unitDivFreeVSH 0 ν x = 0 := by simp [unitDivFreeVSH_def]
/-- Explicit scaling relation between `unitDivFreeVSH` and `divFreeVSH` for `1 ≤ μ`. -/
theorem unitDivFreeVSH_eq_smul_divFreeVSH {μ : ℕ} (hμ : 1 ≤ μ) (ν : ℤ) (x : Fin 3 → ℝ) :
    unitDivFreeVSH μ ν x =
      ((1 / Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1))) * (if ν = 0 then 1 else Real.sqrt 2)) •
        divFreeVSH μ ν x := by
  rw [unitDivFreeVSH_def, ite_eq_right (Nat.ne_of_gt hμ)]
  have hcurl : TangentialCalculus.surfaceCurl (unitCartesianRealHarmonic μ ν) x =
      (if ν = 0 then 1 else Real.sqrt 2) • divFreeVSH μ ν x := by
    rw [divFreeVSH_def, show unitCartesianRealHarmonic μ ν =
      fun y ↦ (if ν = 0 then 1 else Real.sqrt 2) * cartesianRealHarmonic μ ν y from
      funext (unitCartesianRealHarmonic_def μ ν), TangentialCalculus.surfaceCurl_const_smul]
  rw [hcurl, smul_smul]
/-- Global $C^\infty$ smoothness of `unitDivFreeVSH μ ν` on `Fin 3 → ℝ`. -/
theorem contDiff_unitDivFreeVSH (μ : ℕ) (ν : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (unitDivFreeVSH μ ν) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [show unitDivFreeVSH 0 ν = fun _ ↦ 0 from funext (unitDivFreeVSH_zero_left ν)]
    exact contDiff_const
  · rw [show unitDivFreeVSH μ ν = fun x ↦ (1 / Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1))) •
        TangentialCalculus.surfaceCurl (unitCartesianRealHarmonic μ ν) x from
      funext fun x ↦ by simp [unitDivFreeVSH_def, hμ]]
    exact (TangentialCalculus.contDiff_top_surfaceCurl
      (contDiff_unitCartesianRealHarmonic μ ν)).const_smul _
@[simp, grind =] theorem dotProduct_self_unitDivFreeVSH (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    dotProduct x (unitDivFreeVSH μ ν x) = 0 := by
  rw [unitDivFreeVSH_def]; split_ifs
  · simp
  · rw [dotProduct_smul, TangentialCalculus.dotProduct_self_surfaceCurl, smul_zero]
/-- Exact surface divergence-freeness of `unitDivFreeVSH μ ν` on $\mathbb{S}^2$. -/
@[simp, grind =] theorem vecSurfaceDiv_unitDivFreeVSH_sphere (μ : ℕ) (ν : ℤ) (x : S2) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp (unitDivFreeVSH μ ν) x.1.ofLp = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [show unitDivFreeVSH 0 ν = fun _ ↦ 0 from funext (unitDivFreeVSH_zero_left ν)]
    exact TangentialCalculus.vecSurfaceDiv_const x.1.ofLp 0 x.1.ofLp
  · have heq : unitDivFreeVSH μ ν = TangentialCalculus.surfaceCurl
        (fun y ↦ (1 / Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1))) * unitCartesianRealHarmonic μ ν y) := by
      funext y; rw [unitDivFreeVSH_def, ite_eq_right hμ, TangentialCalculus.surfaceCurl_const_smul]
    rw [heq]; exact TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top
      (contDiff_const.mul (contDiff_unitCartesianRealHarmonic μ ν)) x
/-- **Full Kronecker-delta $L^2(\mathbb{S}^2; \mathbb{R}^3)$ vector orthonormality** of
`unitDivFreeVSH`. -/
theorem integral_toSphere_dotProduct_unitDivFreeVSH {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hμ₁ : 1 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) (hν₁ : |ν₁| ≤ (μ₁ : ℤ)) (hν₂ : |ν₂| ≤ (μ₂ : ℤ)) :
    ∫ x : S2, dotProduct (unitDivFreeVSH μ₁ ν₁ x.1.ofLp) (unitDivFreeVSH μ₂ ν₂ x.1.ofLp)
        ∂(volume : Measure E3).toSphere = if (μ₁, ν₁) = (μ₂, ν₂) then 1 else 0 := by
  simp_rw [unitDivFreeVSH_eq_smul_divFreeVSH hμ₁, unitDivFreeVSH_eq_smul_divFreeVSH hμ₂,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
  rw [integral_const_mul, integral_toSphere_dotProduct_divFreeVSH_of_abs_le hν₁ hν₂]
  by_cases heq : (μ₁, ν₁) = (μ₂, ν₂)
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; simp only [↓reduceIte]
    have hM_pos : 0 < (μ₁ : ℝ) * ((μ₁ : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (μ₁ : ℝ) := Nat.one_le_cast.mpr hμ₁; positivity
    have hsqM := Real.mul_self_sqrt hM_pos.le
    have hsq_ne : Real.sqrt ((μ₁ : ℝ) * ((μ₁ : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    by_cases h0 : ν₁ = 0
    · simp only [h0, ↓reduceIte, mul_one]; field_simp [hsq_ne]; nlinarith [hsqM]
    · simp only [h0, ↓reduceIte]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq_ne]; nlinarith [hsqM, hs2]
  · simp [heq]
/-- Bundled continuous vector field on $\mathbb{S}^2$ for `unitDivFreeVSH μ ν`. -/
def unitDivFreeVSHSphere (μ : ℕ) (ν : ℤ) : C(S2, E3) :=
  ⟨fun x ↦ WithLp.toLp 2 (unitDivFreeVSH μ ν x.1.ofLp),
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <|
      (contDiff_unitDivFreeVSH μ ν).continuous.comp <|
        (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val⟩
theorem unitDivFreeVSHSphere_def (μ : ℕ) (ν : ℤ) :
    unitDivFreeVSHSphere μ ν =
      ⟨fun x ↦ WithLp.toLp 2 (unitDivFreeVSH μ ν x.1.ofLp),
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <|
          (contDiff_unitDivFreeVSH μ ν).continuous.comp <|
            (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val⟩ := by
  rfl
@[simp, grind =] theorem unitDivFreeVSHSphere_apply (μ : ℕ) (ν : ℤ) (x : S2) :
    unitDivFreeVSHSphere μ ν x = WithLp.toLp 2 (unitDivFreeVSH μ ν x.1.ofLp) := by rfl
/-- Bundled $L^2(\mathbb{S}^2; \mathbb{R}^3)$ vector spherical harmonic element. -/
def unitDivFreeVSHLp (p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)}) :
    Lp E3 2 (volume : Measure E3).toSphere :=
  ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (unitDivFreeVSHSphere p.1.1 p.1.2)
theorem unitDivFreeVSHLp_def (p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)}) :
    unitDivFreeVSHLp p = ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
      (unitDivFreeVSHSphere p.1.1 p.1.2) := by rfl
/-- Exact Kronecker-delta $L^2(\mathbb{S}^2; \mathbb{R}^3)$ inner product of `unitDivFreeVSHLp`. -/
theorem inner_unitDivFreeVSHLp (p q : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)}) :
    ⟪unitDivFreeVSHLp p, unitDivFreeVSHLp q⟫_ℝ = if p = q then 1 else 0 := by
  rw [unitDivFreeVSHLp_def, unitDivFreeVSHLp_def, L2.inner_def]
  have hcongr : ∫ x : S2,
        ⟪ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
            (unitDivFreeVSHSphere p.1.1 p.1.2) x,
          ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
            (unitDivFreeVSHSphere q.1.1 q.1.2) x⟫_ℝ ∂(volume : Measure E3).toSphere =
      ∫ x : S2, dotProduct (unitDivFreeVSH p.1.1 p.1.2 x.1.ofLp)
        (unitDivFreeVSH q.1.1 q.1.2 x.1.ofLp) ∂(volume : Measure E3).toSphere := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
        (unitDivFreeVSHSphere p.1.1 p.1.2), ContinuousMap.coeFn_toLp (p := 2)
        (volume : Measure E3).toSphere (𝕜 := ℝ) (unitDivFreeVSHSphere q.1.1 q.1.2)] with x hp hq
    rw [hp, hq, PiLp.inner_apply, dotProduct]
    change ∑ i : Fin 3, unitDivFreeVSH q.1.1 q.1.2 x.1.ofLp i *
        unitDivFreeVSH p.1.1 p.1.2 x.1.ofLp i =
      ∑ i : Fin 3, unitDivFreeVSH p.1.1 p.1.2 x.1.ofLp i * unitDivFreeVSH q.1.1 q.1.2 x.1.ofLp i
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcongr, integral_toSphere_dotProduct_unitDivFreeVSH p.2.1 q.2.1 p.2.2 q.2.2]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [ite_eq_right fun h ↦ hpq (Subtype.ext h), ite_eq_right hpq]
/-- Orthonormality of `unitDivFreeVSHLp` in `Lp E3 2 (volume.toSphere)`. -/
theorem orthonormal_unitDivFreeVSHLp : Orthonormal ℝ unitDivFreeVSHLp :=
  orthonormal_iff_ite.mpr inner_unitDivFreeVSHLp
/-- Explicit integral formula for `⟪unitDivFreeVSHLp p, u⟫_ℝ`. -/
theorem inner_unitDivFreeVSHLp_eq_integral
    (p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)})
    (u : Lp E3 2 (volume : Measure E3).toSphere) :
    ⟪unitDivFreeVSHLp p, u⟫_ℝ =
      ∫ x : S2, dotProduct (u x).ofLp (unitDivFreeVSH p.1.1 p.1.2 x.1.ofLp)
        ∂(volume : Measure E3).toSphere := by
  rw [unitDivFreeVSHLp_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
    (unitDivFreeVSHSphere p.1.1 p.1.2)] with x hx
  rw [hx, PiLp.inner_apply, dotProduct]; rfl
/-- Closed Hilbert subspace $L^2_{\mathrm{div}}(\mathbb{S}^2)$ generated by `unitDivFreeVSHLp`. -/
def divFreeL2Subspace : Submodule ℝ (Lp E3 2 (volume : Measure E3).toSphere) :=
  (Submodule.span ℝ (Set.range unitDivFreeVSHLp)).topologicalClosure
theorem divFreeL2Subspace_def :
    divFreeL2Subspace = (Submodule.span ℝ (Set.range unitDivFreeVSHLp)).topologicalClosure := by rfl
/-- Completeness instance on `divFreeL2Subspace` inherited from its topological closure. -/
instance instCompleteSpaceDivFreeL2Subspace : CompleteSpace divFreeL2Subspace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
/-- Every `unitDivFreeVSHLp p` belongs to `divFreeL2Subspace`. -/
theorem unitDivFreeVSHLp_mem_divFreeL2Subspace
    (p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)}) :
    unitDivFreeVSHLp p ∈ divFreeL2Subspace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)
private lemma orthogonal_span_unitDivFreeVSHLp_in_subspace :
    (Submodule.span ℝ (Set.range fun p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)} ↦
      (⟨unitDivFreeVSHLp p, unitDivFreeVSHLp_mem_divFreeL2Subspace p⟩ : divFreeL2Subspace)))ᗮ =
      ⊥ := by
  rw [eq_bot_iff]; intro w hw
  have hmem_orth : ∀ p, ⟪unitDivFreeVSHLp p, (w : Lp E3 2 (volume : Measure E3).toSphere)⟫_ℝ = 0 :=
    fun p ↦ by
      have h := (Submodule.mem_orthogonal _ _).mp hw
        ⟨unitDivFreeVSHLp p, unitDivFreeVSHLp_mem_divFreeL2Subspace p⟩
        (Submodule.subset_span ⟨p, rfl⟩)
      simpa [Submodule.coe_inner] using h
  let Z : Submodule ℝ (Lp E3 2 (volume : Measure E3).toSphere) :=
    LinearMap.ker (innerSL ℝ (w : Lp E3 2 (volume : Measure E3).toSphere)).toLinearMap
  have hZ_closed : IsClosed (Z : Set (Lp E3 2 (volume : Measure E3).toSphere)) :=
    isClosed_eq (innerSL ℝ (w : Lp E3 2 (volume : Measure E3).toSphere)).continuous continuous_const
  have hspan_le : Submodule.span ℝ (Set.range unitDivFreeVSHLp) ≤ Z := by
    rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩
    change ⟪(w : Lp E3 2 (volume : Measure E3).toSphere), unitDivFreeVSHLp p⟫_ℝ = 0
    rw [real_inner_comm, hmem_orth p]
  exact Subtype.ext (inner_self_eq_zero.mp
    ((Submodule.topologicalClosure_minimal _ hspan_le hZ_closed) w.2))
/-- Orthonormal `HilbertBasis` of `divFreeL2Subspace` ($L^2_{\mathrm{div}}(\mathbb{S}^2)$). -/
def divFreeVSHHilbertBasis :
    HilbertBasis {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)} ℝ divFreeL2Subspace :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_iff_ite.mpr fun p q ↦ by
      change ⟪(⟨unitDivFreeVSHLp p, unitDivFreeVSHLp_mem_divFreeL2Subspace p⟩ : divFreeL2Subspace),
        ⟨unitDivFreeVSHLp q, unitDivFreeVSHLp_mem_divFreeL2Subspace q⟩⟫_ℝ = _
      rw [Submodule.coe_inner, inner_unitDivFreeVSHLp])
    orthogonal_span_unitDivFreeVSHLp_in_subspace
@[simp, grind =] theorem divFreeVSHHilbertBasis_coe
    (p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)}) :
    (divFreeVSHHilbertBasis p : Lp E3 2 (volume : Measure E3).toSphere) = unitDivFreeVSHLp p := by
  rw [divFreeVSHHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
/-- **Repaired modal expansion of $L^2_{\mathrm{div}}(\mathbb{S}^2)$**. -/
theorem hasSum_unitDivFreeVSHLp {u : Lp E3 2 (volume : Measure E3).toSphere}
    (hu : u ∈ divFreeL2Subspace) :
    HasSum (fun p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)} ↦
      ⟪unitDivFreeVSHLp p, u⟫_ℝ • unitDivFreeVSHLp p) u := by
  have hsub := (divFreeVSHHilbertBasis.hasSum_repr ⟨u, hu⟩).mapL divFreeL2Subspace.subtypeL
  simpa only [divFreeVSHHilbertBasis.repr_apply_apply, Submodule.coe_inner,
    divFreeL2Subspace.subtypeL_apply, Submodule.coe_smul_of_tower,
    divFreeVSHHilbertBasis_coe] using hsub
/-- Degree-by-degree $L^2_{\mathrm{div}}(\mathbb{S}^2)$ expansion over $\mu = k + 1 \ge 1$ and
$\nu \in [-\mu, \mu]$ matching $\sum_{\mu=1}^\infty \sum_{\nu=-\mu}^\mu \hat{u}_{\mu,\nu}
\widetilde{\mathbf{w}}_\mu^\nu$. -/
theorem hasSum_degree_unitDivFreeVSHLp {u : Lp E3 2 (volume : Measure E3).toSphere}
    (hu : u ∈ divFreeL2Subspace) :
    HasSum (fun k : ℕ ↦ let μ := k + 1
      ∑ ν ∈ (Finset.Icc (-(μ : ℤ)) μ).attach, (∫ x : S2, dotProduct (u x).ofLp
          (unitDivFreeVSH μ ν.1 x.1.ofLp) ∂(volume : Measure E3).toSphere) •
        unitDivFreeVSHLp ⟨(μ, ν.1), Nat.succ_pos k, abs_le.mpr (Finset.mem_Icc.mp ν.2)⟩) u := by
  let e : (Σ k : ℕ, {ν : ℤ // ν ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1)}) ≃
      {p : ℕ × ℤ // 1 ≤ p.1 ∧ |p.2| ≤ (p.1 : ℤ)} :=
    { toFun := fun s ↦ ⟨(s.1 + 1, s.2.1), Nat.succ_pos s.1, abs_le.mpr (Finset.mem_Icc.mp s.2.2)⟩
      invFun := fun p ↦ ⟨p.1.1 - 1, ⟨p.1.2, Finset.mem_Icc.mpr <| by
        have h1 := p.2.1; have h2 := abs_le.mp p.2.2; exact ⟨by omega, by omega⟩⟩⟩
      left_inv := fun ⟨k, ν, hν⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨μ, ν⟩, hμ, hν⟩ ↦ by ext <;> [exact Nat.sub_add_cancel hμ; rfl] }
  refine ((e.hasSum_iff).mpr (hasSum_unitDivFreeVSHLp hu)).sigma fun k ↦ ?_; dsimp only
  let g : {ν : ℤ // ν ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)} →
      Lp E3 2 (volume : Measure E3).toSphere := fun ν ↦
    ⟪unitDivFreeVSHLp (e ⟨k, ν⟩), u⟫_ℝ • unitDivFreeVSHLp (e ⟨k, ν⟩)
  have hsum_eq : (∑ ν ∈ (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).attach,
        (∫ x : S2, dotProduct (u x).ofLp (unitDivFreeVSH (k + 1) ν.1 x.1.ofLp)
          ∂(volume : Measure E3).toSphere) •
          unitDivFreeVSHLp ⟨(k + 1, ν.1), Nat.succ_pos k, abs_le.mpr (Finset.mem_Icc.mp ν.2)⟩) =
      ∑ ν : {ν : ℤ // ν ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)}, g ν := by
    rw [Finset.sum_coe_sort_eq_attach]
    exact Finset.sum_congr rfl fun ν _ ↦ congrArg (· • unitDivFreeVSHLp (e ⟨k, ν⟩))
      (inner_unitDivFreeVSHLp_eq_integral (e ⟨k, ν⟩) u).symm
  rw [hsum_eq]; exact hasSum_fintype g


end SphericalHarmonic


end

end Papers.arxiv_2001_04557
