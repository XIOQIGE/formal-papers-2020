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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2001_04557.DivFreeDirectSystem
public import Papers.arxiv_2001_04557.DivFreeSphereIBP
public import Papers.arxiv_2001_04557.RadialKernelMercer

/-!
# Vector Spherical Harmonic Mercer Expansion (Eq. (14)) and Matrix Semidefiniteness

Formalizes the pointwise divergence-free vector spherical harmonic Mercer expansion of
$\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})\mathbf{v}$ from Section 2.4 (Eq. (14),
lines 580–586), its instantiations for the four Table 1 radial kernels (MQ, IMQ, IQ, GA),
the quadratic-form series of `rbfDirectMatrix`, and global positive/negative semidefiniteness from
Section 2.2 of Kathryn P. Drake and Grady B. Wright, *A stable algorithm for divergence-free radial
basis functions in the flat limit* (`arXiv:2001.04557v2`).

## Main declarations

* `RadialBasis.hasSum_divFreeRbfKernel_mulVec_vsh`: general VSH Mercer expansion (Eq. (14)).
* `RadialBasis.hasSum_mqDivFreeKernel_mulVec_vsh`,
  `RadialBasis.hasSum_imqDivFreeKernel_mulVec_vsh`,
  `RadialBasis.hasSum_iqDivFreeKernel_mulVec_vsh`,
  `RadialBasis.hasSum_gaDivFreeKernel_mulVec_vsh`: Table 1 VSH Mercer expansions.
* `RadialBasis.hasSum_rbfDirectMatrix_quadForm`: quadratic-form modal expansion of $A$.
* `RadialBasis.posSemidef_rbfDirectMatrix_imq`, `RadialBasis.posSemidef_rbfDirectMatrix_iq`,
  `RadialBasis.posSemidef_rbfDirectMatrix_ga`, `RadialBasis.neg_posSemidef_rbfDirectMatrix_mq`:
  semidefiniteness of the RBF-Direct matrix $A$ for all $\varepsilon \in \mathbb{R}$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Sections 2.2 & 2.4 (Eq. (5), Eq. (14), Table 1).

## Formalization notes

* Section 2.2 (line 239) of `arXiv:2001.04557v2` (which cross-references the label of
  Eq. (13) instead of Table 1) asserts that the RBF-Direct matrix $A$ in Eq. (5)
  is positive definite for all listed radial kernels. Under Eq. (2) and Table 1's multiquadric (MQ)
  profile, all active modes $\mu \ge 1$ have strictly negative spherical coefficients, so every
  diagonal entry of $A_{\mathrm{MQ}}$ equals $-\varepsilon^2$ (`rbfDirectMatrix_mq_zero_zero_eq`)
  and $A_{\mathrm{MQ}}$ is strictly negative definite for $\varepsilon \ne 0$
  (`neg_posDef_rbfDirectMatrix_mq`, with refutations `not_posSemidef_rbfDirectMatrix_mq` and
  `not_posDef_rbfDirectMatrix_mq`). Negating the MQ profile restores positive definiteness, while
  IMQ, IQ, and GA are strictly positive definite as written.
-/

public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557

noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Vector Spherical Harmonic Mercer Expansion (Section 2.4, Eq. (14)) -/

private noncomputable def divFreeVSHSphere (μ : ℕ) (ν : ℤ) : C(S2, E3) where
  toFun x := WithLp.toLp 2 (SphericalHarmonic.divFreeVSH μ ν x.1.ofLp)
  continuous_toFun := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    ((SphericalHarmonic.contDiff_divFreeVSH μ ν).continuous.comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))

private noncomputable def vshKernelTermSphere (c : ℕ → ℝ) (ε : ℝ) (y : S2) (v : Fin 3 → ℝ)
    (k : ℕ) : C(S2, E3) :=
  let μ := k + 1
  ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
    ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
      dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
      divFreeVSHSphere μ ν)

/-- **Vector Spherical Harmonic Mercer Expansion**:
$$\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})\mathbf{v} = \sum_{\mu=1}^\infty
\sum_{\nu=-\mu}^{\mu}{}' \varepsilon^{2\mu} c_{\mu,\varepsilon}
\bigl(\mathbf{w}_\mu^\nu(\mathbf{y}) \cdot \mathbf{v}\bigr)\,\mathbf{w}_\mu^\nu(\mathbf{x})$$
for every $\mathbf{x}, \mathbf{y} \in \mathbb{S}^2$ and $\mathbf{v} \in \mathbb{R}^3$. -/
theorem hasSum_divFreeRbfKernel_mulVec_vsh {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (x y : S2) (v : Fin 3 → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            SphericalHarmonic.divFreeVSH μ ν x.1.ofLp))
      (divFreeRbfKernel ψ x.1.ofLp y.1.ofLp *ᵥ v) := by
  let u := ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
    (divFreeRbfKernelSphere hψ_c3 y v)
  have hu : u ∈ SphericalHarmonic.divFreeL2Subspace :=
    divFreeRbfKernelSphere_mem_divFreeL2Subspace hψ_c3 y v
  have hsum_lp := SphericalHarmonic.hasSum_degree_unitDivFreeVSHLp hu
  have hterm_lp (k : ℕ) :
      (let μ := k + 1
        ∑ ν ∈ (Finset.Icc (-(μ : ℤ)) μ).attach,
          (∫ z : S2, dotProduct (u z).ofLp
            (SphericalHarmonic.unitDivFreeVSH μ ν.1 z.1.ofLp)
            ∂(volume : Measure E3).toSphere) •
            SphericalHarmonic.unitDivFreeVSHLp
              ⟨(μ, ν.1), Nat.succ_pos k, abs_le.mpr (Finset.mem_Icc.mp ν.2)⟩) =
      ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (vshKernelTermSphere c ε y v k) := by
    dsimp only [vshKernelTermSphere]; set μ := k + 1
    rw [map_sum]
    refine Finset.sum_bij (fun ν _ ↦ ν.1) (fun ν _ ↦ ν.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ν hν ↦ ⟨⟨ν, hν⟩, Finset.mem_attach _ _, rfl⟩)
      (fun ν _ ↦ ?_)
    have hμ_pos : 1 ≤ μ := Nat.succ_pos k
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
    have hν_abs : |ν.1| ≤ (μ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ν.2)
    let α : ℝ := (Real.sqrt ((μ : ℝ) + 1))⁻¹ * (Real.sqrt (μ : ℝ))⁻¹ *
      (if ν.1 = 0 then 1 else Real.sqrt 2)
    have hunit_vec (z : Fin 3 → ℝ) :
        SphericalHarmonic.unitDivFreeVSH μ ν.1 z = α • SphericalHarmonic.divFreeVSH μ ν.1 z := by
      rw [SphericalHarmonic.unitDivFreeVSH_eq_smul_divFreeVSH hμ_pos ν.1 z]
      congr 1; dsimp only [α]
      rw [one_div, Real.sqrt_mul hμ0, mul_inv, mul_comm (Real.sqrt (μ : ℝ))⁻¹]
    have hcoeff_int :
        ∫ z : S2, dotProduct (u z).ofLp (SphericalHarmonic.unitDivFreeVSH μ ν.1 z.1.ofLp)
          ∂(volume : Measure E3).toSphere =
        α * ((μ : ℝ) * ((μ : ℝ) + 1) * ((1 / 2 : ℝ) * ε ^ (2 * μ) *
          c μ * dotProduct (SphericalHarmonic.divFreeVSH μ ν.1 y.1.ofLp) v)) := by
      have hae : ∀ᵐ z ∂(volume : Measure E3).toSphere,
          dotProduct (u z).ofLp (SphericalHarmonic.unitDivFreeVSH μ ν.1 z.1.ofLp) =
          dotProduct (divFreeRbfKernel ψ z.1.ofLp y.1.ofLp *ᵥ v)
            (SphericalHarmonic.unitDivFreeVSH μ ν.1 z.1.ofLp) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
          (divFreeRbfKernelSphere hψ_c3 y v)] with z hz
        dsimp only [u]; rw [hz, divFreeRbfKernelSphere_apply']
      rw [integral_congr_ae hae]
      have hint_eq :
          (∫ z : S2, dotProduct (divFreeRbfKernel ψ z.1.ofLp y.1.ofLp *ᵥ v)
              (SphericalHarmonic.unitDivFreeVSH μ ν.1 z.1.ofLp)
              ∂(volume : Measure E3).toSphere) =
            α * ∫ z : S2, dotProduct (divFreeRbfKernel ψ z.1.ofLp y.1.ofLp *ᵥ v)
              (SphericalHarmonic.divFreeVSH μ ν.1 z.1.ofLp)
              ∂(volume : Measure E3).toSphere := by
        simp_rw [hunit_vec, dotProduct_smul, smul_eq_mul]
        exact MeasureTheory.integral_const_mul _ _
      rw [hint_eq]
      congr 1
      have hcurl_eq (z : S2) : divFreeRbfKernel ψ z.1.ofLp y.1.ofLp *ᵥ v =
          TangentialCalculus.surfaceCurl (kernelColumnStreamFunction ψ y.1.ofLp v) z.1.ofLp :=
        (surfaceCurl_kernelColumnStreamFunction
          ((hψ_c3 _ (dotProduct_sub_sphere_mem_Icc z y)).of_le (by norm_num)) v).symm
      simp_rw [hcurl_eq]
      rw [integral_toSphere_dotProduct_surfaceCurl_divFreeVSH
        (fun z hz ↦ (contDiffAt_kernelColumnStreamFunction
          (hψ_c3 _ (dotProduct_closedBall2_sub_sphere_mem_Icc hz y)) v).of_le (by norm_num)) μ ν.1,
        integral_toSphere_kernelColumnStreamFunction_mul_cartesianRealHarmonic
          hψ_c3 hmercer (hsumm 1) y v μ hν_abs]
    have hunit_sp : SphericalHarmonic.unitDivFreeVSHLp ⟨(μ, ν.1), hμ_pos, hν_abs⟩ =
        α • ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (divFreeVSHSphere μ ν.1) := by
      rw [SphericalHarmonic.unitDivFreeVSHLp_def, ← map_smul]
      congr 1; ext z i
      rw [SphericalHarmonic.unitDivFreeVSHSphere_apply, ContinuousMap.smul_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [divFreeVSHSphere]
      rw [WithLp.ofLp_toLp, hunit_vec, Pi.smul_apply, smul_eq_mul]; rfl
    rw [hcoeff_int, hunit_sp, smul_smul, map_smul]; congr 1
    have hμ1 : (0 : ℝ) ≤ (μ : ℝ) + 1 := by positivity
    have hsq_μ : (Real.sqrt (μ : ℝ))⁻¹ * (Real.sqrt (μ : ℝ))⁻¹ * (μ : ℝ) = 1 := by
      by_cases h0 : (μ : ℝ) = 0
      · exfalso; linarith [show (1 : ℝ) ≤ (μ : ℝ) by exact_mod_cast hμ_pos]
      · rw [← mul_inv, Real.mul_self_sqrt hμ0, inv_mul_cancel₀ h0]
    have hsq_μ1 :
        (Real.sqrt ((μ : ℝ) + 1))⁻¹ * (Real.sqrt ((μ : ℝ) + 1))⁻¹ * ((μ : ℝ) + 1) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hμ1, inv_mul_cancel₀ (by positivity)]
    have hsq_ν : (if ν.1 = 0 then (1 : ℝ) else Real.sqrt 2) *
        (if ν.1 = 0 then (1 : ℝ) else Real.sqrt 2) * (1 / 2 : ℝ) =
        SphericalHarmonic.halvedOrderWeight ν.1 := by
      by_cases hν0 : ν.1 = 0 <;> simp [hν0, SphericalHarmonic.halvedOrderWeight_def]
    calc α * ((μ : ℝ) * ((μ : ℝ) + 1) * ((1 / 2 : ℝ) * ε ^ (2 * μ) *
          c μ * dotProduct (SphericalHarmonic.divFreeVSH μ ν.1 y.1.ofLp) v)) * α
        = (((Real.sqrt (μ : ℝ))⁻¹ * (Real.sqrt (μ : ℝ))⁻¹ * (μ : ℝ)) *
          ((Real.sqrt ((μ : ℝ) + 1))⁻¹ * (Real.sqrt ((μ : ℝ) + 1))⁻¹ * ((μ : ℝ) + 1)) *
          ((if ν.1 = 0 then (1 : ℝ) else Real.sqrt 2) *
            (if ν.1 = 0 then (1 : ℝ) else Real.sqrt 2) * (1 / 2 : ℝ))) *
          (ε ^ (2 * μ) * c μ * dotProduct (SphericalHarmonic.divFreeVSH μ ν.1 y.1.ofLp) v) := by
          dsimp only [α]; ring
      _ = SphericalHarmonic.halvedOrderWeight ν.1 * (ε ^ (2 * μ) * c μ *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν.1 y.1.ofLp) v) := by
          rw [hsq_μ, hsq_μ1, hsq_ν, one_mul, one_mul]
  simp_rw [hterm_lp] at hsum_lp
  have hnorm_bound (k : ℕ) : ‖vshKernelTermSphere c ε y v k‖ ≤
      (2 * ‖WithLp.toLp 2 v‖) *
        (|c (k + 1) * ε ^ (2 * (k + 1))| * (((k + 1 : ℕ) : ℝ) + 1) ^ 5) := by
    dsimp only [vshKernelTermSphere]; set μ := k + 1
    rw [ContinuousMap.norm_le _ (by positivity)]; intro z
    calc ‖(∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            divFreeVSHSphere μ ν)) z‖
        ≤ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
            ‖(((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
              dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
              divFreeVSHSphere μ ν)) z‖ := by
          simpa [Finset.sum_apply] using norm_sum_le (Finset.Icc (-(μ : ℤ)) μ)
            fun ν ↦ (((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
              dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
              divFreeVSHSphere μ ν)) z
      _ ≤ ∑ _ν ∈ Finset.Icc (-(μ : ℤ)) μ,
            ‖WithLp.toLp 2 v‖ * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4) := by
          refine Finset.sum_le_sum fun ν _ ↦ ?_
          simp only [ContinuousMap.smul_apply, divFreeVSHSphere, norm_smul, Real.norm_eq_abs]
          have hw : |SphericalHarmonic.halvedOrderWeight ν| ≤ 1 := by
            rw [abs_of_pos (SphericalHarmonic.halvedOrderWeight_pos ν),
              SphericalHarmonic.halvedOrderWeight_def]; split_ifs <;> norm_num
          have hdot_le : |dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v| ≤
              ((μ : ℝ) + 1) ^ 2 * ‖WithLp.toLp 2 v‖ := by
            have hcs := abs_real_inner_le_norm
              (WithLp.toLp 2 (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp)) (WithLp.toLp 2 v)
            have hinner : ⟪(WithLp.toLp 2 (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) : E3),
                WithLp.toLp 2 v⟫_ℝ = dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v := by
              simp [PiLp.inner_apply, dotProduct, mul_comm]
            rw [hinner] at hcs
            exact hcs.trans (mul_le_mul_of_nonneg_right
              (SphericalHarmonic.norm_divFreeVSH_sphere_le_pow μ ν y) (norm_nonneg _))
          rw [abs_mul, abs_mul, mul_comm (ε ^ (2 * μ)) (c μ)]
          calc |SphericalHarmonic.halvedOrderWeight ν| *
                (|c μ * ε ^ (2 * μ)| * |dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v|) *
                ‖(WithLp.toLp 2 (SphericalHarmonic.divFreeVSH μ ν z.1.ofLp) : E3)‖
              ≤ 1 * (|c μ * ε ^ (2 * μ)| * (((μ : ℝ) + 1) ^ 2 * ‖WithLp.toLp 2 v‖)) *
                  ((μ : ℝ) + 1) ^ 2 := by
                gcongr; exact SphericalHarmonic.norm_divFreeVSH_sphere_le_pow μ ν z
            _ = ‖WithLp.toLp 2 v‖ * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4) := by ring
      _ ≤ (2 * ‖WithLp.toLp 2 v‖) * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 5) := by
          rw [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul]
          have hcard : (((μ + 1 + (μ : ℤ)).toNat : ℕ) : ℝ) ≤ 2 * ((μ : ℝ) + 1) := by
            have hnat : (μ + 1 + (μ : ℤ)).toNat = 2 * μ + 1 := by omega
            rw [hnat]; push_cast; linarith
          calc (((μ + 1 + (μ : ℤ)).toNat : ℕ) : ℝ) *
                (‖WithLp.toLp 2 v‖ * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4))
              ≤ (2 * ((μ : ℝ) + 1)) *
                  (‖WithLp.toLp 2 v‖ * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4)) := by gcongr
            _ = (2 * ‖WithLp.toLp 2 v‖) * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 5) := by ring
  have hsumm_c : Summable (vshKernelTermSphere c ε y v) :=
    Summable.of_norm_bounded
      (((hsumm 5).comp_injective (add_left_injective 1)).mul_left (2 * ‖WithLp.toLp 2 v‖))
      hnorm_bound
  let S : C(S2, E3) := ∑' k : ℕ, vshKernelTermSphere c ε y v k
  have hS_lp : HasSum
      (fun k : ℕ ↦ ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
        (vshKernelTermSphere c ε y v k))
      (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ S) :=
    ((ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ).hasSum hsumm_c.hasSum)
  have hS_eq_u : ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ S = u :=
    hS_lp.unique hsum_lp
  have hae_S : (S : S2 → E3) =ᵐ[(volume : Measure E3).toSphere]
      divFreeRbfKernelSphere hψ_c3 y v := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ) S,
      ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
        (divFreeRbfKernelSphere hψ_c3 y v)] with z hz1 hz2
    rw [← hz1, ← hz2, hS_eq_u]
  have hS_eq : S = divFreeRbfKernelSphere hψ_c3 y v :=
    DFunLike.ext' ((Continuous.ae_eq_iff_eq (volume : Measure E3).toSphere S.continuous
      (divFreeRbfKernelSphere hψ_c3 y v).continuous).mp hae_S)
  have hhas_x : HasSum (fun k ↦ (ContinuousMap.evalCLM ℝ x) (vshKernelTermSphere c ε y v k))
      ((ContinuousMap.evalCLM ℝ x) S) :=
    (ContinuousMap.evalCLM ℝ x).hasSum hsumm_c.hasSum
  rw [hS_eq] at hhas_x
  have hofLp :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.hasSum hhas_x)
  rw [ContinuousMap.evalCLM_apply, divFreeRbfKernelSphere_apply'] at hofLp
  refine hofLp.congr_fun fun k ↦ ?_
  dsimp only [vshKernelTermSphere]
  simp only [ContinuousMap.evalCLM_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rfl

/-! ### Table 1 VSH Mercer Expansions (MQ, IMQ, IQ, GA) -/

/-- Rewrites a Mercer spherical harmonic expansion in chordal distance `‖x - y‖` into one in
squared chordal distance `dotProduct (x - y) (x - y)` for a squared profile `ψ (r ^ 2) = g r`. -/
theorem mercer_sq_of_mercer_profile {ψ g : ℝ → ℝ} (hsq : ∀ r : ℝ, ψ (r ^ 2) = g r)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (g ‖(x : E3) - (y : E3)‖)) (x y : S2) :
    HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))) := by
  have heq : ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp)) =
      g ‖(x : E3) - (y : E3)‖ := by
    rw [dotProduct_eq_norm_sq_e3, hsq]; rfl
  rw [heq]; exact hmercer x y

/-- Polynomial-weight summability of the Gaussian spherical harmonic Mercer coefficients using
`|ε|` for sign consistency across arbitrary `ε : ℝ`. -/
theorem summable_ga_abs_pow (ε : ℝ) (p : ℕ) :
    Summable (fun μ : ℕ ↦ |gaSphericalCoeff μ |ε| * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p) :=
  (summable_gaSphericalCoeff_mul_pow_mul_deg_pow |ε| p).congr fun μ ↦ by
    rw [pow_mul, pow_mul, sq_abs]

/-- Vector spherical harmonic Mercer expansion for the multiquadric (MQ) surface divergence-free
kernel. -/
theorem hasSum_mqDivFreeKernel_mulVec_vsh (ε : ℝ) (x y : S2) (v : Fin 3 → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * mqSphericalCoeff μ ε *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            SphericalHarmonic.divFreeVSH μ ν x.1.ofLp))
      (mqDivFreeKernel ε x.1.ofLp y.1.ofLp *ᵥ v) := by
  rw [mqDivFreeKernel_def]
  exact hasSum_divFreeRbfKernel_mulVec_vsh
    (fun _ hs ↦ (contDiffAt_mqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (mqSqProfile_sq ε) (hasSum_mercer_mqProfile ε))
    (summable_mqSphericalCoeff_mul_pow_mul_deg_pow ε) x y v

/-- Vector spherical harmonic Mercer expansion for the inverse multiquadric (IMQ) surface
divergence-free kernel. -/
theorem hasSum_imqDivFreeKernel_mulVec_vsh (ε : ℝ) (x y : S2) (v : Fin 3 → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * imqSphericalCoeff μ ε *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            SphericalHarmonic.divFreeVSH μ ν x.1.ofLp))
      (imqDivFreeKernel ε x.1.ofLp y.1.ofLp *ᵥ v) := by
  rw [imqDivFreeKernel_def]
  exact hasSum_divFreeRbfKernel_mulVec_vsh
    (fun _ hs ↦ (contDiffAt_imqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (imqSqProfile_sq ε) (hasSum_mercer_imqProfile ε))
    (summable_imqSphericalCoeff_mul_pow_mul_deg_pow ε) x y v

/-- Vector spherical harmonic Mercer expansion for the inverse quadratic (IQ) surface
divergence-free kernel. -/
theorem hasSum_iqDivFreeKernel_mulVec_vsh (ε : ℝ) (x y : S2) (v : Fin 3 → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * iqSphericalCoeff μ ε *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            SphericalHarmonic.divFreeVSH μ ν x.1.ofLp))
      (iqDivFreeKernel ε x.1.ofLp y.1.ofLp *ᵥ v) := by
  rw [iqDivFreeKernel_def]
  exact hasSum_divFreeRbfKernel_mulVec_vsh
    (fun _ hs ↦ (contDiffAt_iqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (iqSqProfile_sq ε) (hasSum_mercer_iqProfile ε))
    (summable_iqSphericalCoeff_mul_pow_mul_deg_pow ε) x y v

/-- Vector spherical harmonic Mercer expansion for the Gaussian (GA) surface divergence-free
kernel for arbitrary `ε : ℝ` (via `|ε|`). -/
theorem hasSum_gaDivFreeKernel_mulVec_vsh_abs (ε : ℝ) (x y : S2) (v : Fin 3 → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * gaSphericalCoeff μ |ε| *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            SphericalHarmonic.divFreeVSH μ ν x.1.ofLp))
      (gaDivFreeKernel ε x.1.ofLp y.1.ofLp *ᵥ v) := by
  rw [gaDivFreeKernel_def]
  exact hasSum_divFreeRbfKernel_mulVec_vsh
    (fun _ _ ↦ (contDiff_gaSqProfile ε).contDiffAt.of_le (by norm_num))
    (mercer_sq_of_mercer_profile (gaSqProfile_sq ε) (hasSum_mercer_gaProfile_abs ε))
    (summable_ga_abs_pow ε) x y v

/-- Vector spherical harmonic Mercer expansion for the Gaussian (GA) surface divergence-free
kernel for nonnegative shape parameters `0 ≤ ε`. -/
theorem hasSum_gaDivFreeKernel_mulVec_vsh {ε : ℝ} (hε : 0 ≤ ε) (x y : S2) (v : Fin 3 → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          ((SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * gaSphericalCoeff μ ε *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν y.1.ofLp) v)) •
            SphericalHarmonic.divFreeVSH μ ν x.1.ofLp))
      (gaDivFreeKernel ε x.1.ofLp y.1.ofLp *ᵥ v) := by
  simpa only [abs_of_nonneg hε] using hasSum_gaDivFreeKernel_mulVec_vsh_abs ε x y v

/-! ### Semidefiniteness of the RBF-Direct Interpolation Matrix (Section 2.2) -/

private lemma fin_half_two_mul_zero {n : ℕ} (i : Fin n) :
    (⟨(2 * i.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
  ext; change (2 * i.1) / 2 = i.1; omega

private lemma fin_half_two_mul_one {n : ℕ} (i : Fin n) :
    (⟨(2 * i.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
  ext; change (2 * i.1 + 1) / 2 = i.1; omega

private lemma sum_fin_two_mul_eq {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ t : Fin (2 * n), f t = ∑ i : Fin n, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨i, p⟩ ↦ ⟨2 * i.1 + p.1, by omega⟩
      invFun := fun t ↦ (⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩, ⟨t.1 % 2, Nat.mod_lt t.1 two_pos⟩)
      left_inv := fun ⟨i, p⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun t ↦ by ext; simp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; rfl

private lemma finsupp_quadForm_eq_dotProduct_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m →₀ ℝ) :
    (w.sum fun i xi ↦ w.sum fun j xj ↦ star xi * M i j * xj) =
      dotProduct (⇑w) (M *ᵥ (⇑w)) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_trivial]; ring

/-- Modal VSH expansion of the quadratic form `w ⬝ᵥ rbfDirectMatrix ψ y a b *ᵥ w`. -/
theorem hasSum_rbfDirectMatrix_quadForm {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) (w : Fin (2 * n) → ℝ) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        (ε ^ (2 * μ) * c μ) *
          ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
            SphericalHarmonic.halvedOrderWeight ν *
              (∑ i : Fin n, dotProduct (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp)
                (w ⟨2 * i.1, by omega⟩ • a i + w ⟨2 * i.1 + 1, by omega⟩ • b i)) ^ 2)
      (dotProduct w (rbfDirectMatrix ψ y a b *ᵥ w)) := by
  let u (i : Fin n) : Fin 3 → ℝ :=
    w ⟨2 * i.1, by omega⟩ • a i + w ⟨2 * i.1 + 1, by omega⟩ • b i
  have hquad : dotProduct w (rbfDirectMatrix ψ y a b *ᵥ w) =
      ∑ i : Fin n, ∑ j : Fin n,
        dotProduct (u i) (divFreeRbfKernel ψ (y i).1.ofLp (y j).1.ofLp *ᵥ u j) := by
    rw [dotProduct, sum_fin_two_mul_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec, dotProduct, rbfDirectMatrix_def, Matrix.of_apply]
    rw [sum_fin_two_mul_eq, sum_fin_two_mul_eq, fin_half_two_mul_zero, fin_half_two_mul_one,
      frameBasisVec_even, frameBasisVec_odd]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fin_half_two_mul_zero, fin_half_two_mul_one, frameBasisVec_even, frameBasisVec_odd]
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hquad]
  have hpair (p : Fin n × Fin n) :
      HasSum (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν (y p.2).1.ofLp) (u p.2)) *
            dotProduct (u p.1) (SphericalHarmonic.divFreeVSH μ ν (y p.1).1.ofLp))
        (dotProduct (u p.1) (divFreeRbfKernel ψ (y p.1).1.ofLp (y p.2).1.ofLp *ᵥ u p.2)) := by
    let Llin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ dotProduct (u p.1) z
        map_add' := fun z₁ z₂ ↦ dotProduct_add _ z₁ z₂
        map_smul' := fun r z ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ := Llin.toContinuousLinearMap
    have hL (z : Fin 3 → ℝ) : L z = dotProduct (u p.1) z := rfl
    have hs :=
      L.hasSum (hasSum_divFreeRbfKernel_mulVec_vsh hψ_c3 hmercer hsumm (y p.1) (y p.2) (u p.2))
    rw [hL] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [hL]; simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hsum_all := hasSum_sum fun (p : Fin n × Fin n) (_ : p ∈ Finset.univ) ↦ hpair p
  rw [Fintype.sum_prod_type] at hsum_all
  refine hsum_all.congr_fun fun k ↦ ?_
  dsimp only; set μ := k + 1
  symm; rw [Fintype.sum_prod_type]; dsimp only
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
          dotProduct (SphericalHarmonic.divFreeVSH μ ν (y j).1.ofLp) (u j)) *
          dotProduct (u i) (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp)
      = ∑ i : Fin n, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, ∑ j : Fin n,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν (y j).1.ofLp) (u j)) *
            dotProduct (u i) (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, ∑ i : Fin n, ∑ j : Fin n,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ *
            dotProduct (SphericalHarmonic.divFreeVSH μ ν (y j).1.ofLp) (u j)) *
            dotProduct (u i) (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp) :=
        Finset.sum_comm
    _ = (ε ^ (2 * μ) * c μ) * ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (∑ i : Fin n, dotProduct (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp)
              (u i)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [sq]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomm : dotProduct (u i) (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp) =
            dotProduct (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp) (u i) :=
          dotProduct_comm _ _
        rw [hcomm]; dsimp only [u]; ring

private lemma posSemidef_smul_rbfDirectMatrix {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (s : ℝ) (hc : ∀ μ : ℕ, 1 ≤ μ → 0 ≤ s * c μ)
    {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    (s • rbfDirectMatrix ψ y a b).PosSemidef := by
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    congr 1
    exact transpose_rbfDirectMatrix ψ y a b
      fun i j ↦ (hψ_c3 _ (dotProduct_sub_sphere_mem_Icc (y i) (y j))).of_le (by norm_num)
  · rw [finsupp_quadForm_eq_dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← (hasSum_rbfDirectMatrix_quadForm hψ_c3 hmercer hsumm y a b (⇑w)).tsum_eq,
      ← tsum_mul_left]
    refine tsum_nonneg fun k ↦ ?_
    dsimp only; set μ := k + 1
    have h1 : 0 ≤ s * (ε ^ (2 * μ) * c μ) := by
      have : s * (ε ^ (2 * μ) * c μ) = (ε ^ 2) ^ μ * (s * c μ) := by rw [pow_mul]; ring
      rw [this]; exact mul_nonneg (pow_nonneg (sq_nonneg ε) μ) (hc μ (Nat.succ_pos k))
    rw [← mul_assoc]
    exact mul_nonneg h1
      (Finset.sum_nonneg fun ν _ ↦
        mul_nonneg (SphericalHarmonic.halvedOrderWeight_pos ν).le (sq_nonneg _))

/-- Positive semidefiniteness of `rbfDirectMatrix` when all spherical Mercer coefficients
$c_{\mu,\varepsilon}$ ($\mu \ge 1$) are nonnegative. -/
theorem posSemidef_rbfDirectMatrix_of_nonneg {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (hc : ∀ μ : ℕ, 1 ≤ μ → 0 ≤ c μ)
    {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    (rbfDirectMatrix ψ y a b).PosSemidef := by
  simpa only [one_smul] using posSemidef_smul_rbfDirectMatrix hψ_c3 hmercer hsumm 1
    (fun μ hμ ↦ by simpa using hc μ hμ) y a b

/-- Negative semidefiniteness of `rbfDirectMatrix` when all spherical Mercer coefficients
$c_{\mu,\varepsilon}$ ($\mu \ge 1$) are nonpositive (as holds for the multiquadric kernel). -/
theorem neg_posSemidef_rbfDirectMatrix_of_nonpos {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (hc : ∀ μ : ℕ, 1 ≤ μ → c μ ≤ 0)
    {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    (-rbfDirectMatrix ψ y a b).PosSemidef := by
  simpa only [neg_one_smul] using posSemidef_smul_rbfDirectMatrix hψ_c3 hmercer hsumm (-1)
    (fun μ hμ ↦ by simpa using hc μ hμ) y a b

/-- Positive semidefiniteness of the IMQ RBF-Direct matrix for all shape parameters `ε : ℝ`. -/
theorem posSemidef_rbfDirectMatrix_imq (ε : ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) :
    (rbfDirectMatrix (imqSqProfile ε) y a b).PosSemidef :=
  posSemidef_rbfDirectMatrix_of_nonneg
    (fun _ hs ↦ (contDiffAt_imqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (imqSqProfile_sq ε) (hasSum_mercer_imqProfile ε))
    (summable_imqSphericalCoeff_mul_pow_mul_deg_pow ε)
    (fun μ _ ↦ (imqSphericalCoeff_pos μ ε).le) y a b

/-- Positive semidefiniteness of the IQ RBF-Direct matrix for all shape parameters `ε : ℝ`. -/
theorem posSemidef_rbfDirectMatrix_iq (ε : ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) :
    (rbfDirectMatrix (iqSqProfile ε) y a b).PosSemidef :=
  posSemidef_rbfDirectMatrix_of_nonneg
    (fun _ hs ↦ (contDiffAt_iqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (iqSqProfile_sq ε) (hasSum_mercer_iqProfile ε))
    (summable_iqSphericalCoeff_mul_pow_mul_deg_pow ε)
    (fun μ _ ↦ (iqSphericalCoeff_pos μ ε).le) y a b

/-- Positive semidefiniteness of the Gaussian RBF-Direct matrix for all shape parameters
`ε : ℝ`. -/
theorem posSemidef_rbfDirectMatrix_ga (ε : ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) :
    (rbfDirectMatrix (gaSqProfile ε) y a b).PosSemidef :=
  posSemidef_rbfDirectMatrix_of_nonneg
    (fun _ _ ↦ (contDiff_gaSqProfile ε).contDiffAt.of_le (by norm_num))
    (mercer_sq_of_mercer_profile (gaSqProfile_sq ε) (hasSum_mercer_gaProfile_abs ε))
    (summable_ga_abs_pow ε)
    (fun μ _ ↦ (gaSphericalCoeff_pos μ (abs_nonneg ε)).le) y a b

/-- Negative semidefiniteness of the multiquadric RBF-Direct matrix for all shape parameters
`ε : ℝ`. -/
theorem neg_posSemidef_rbfDirectMatrix_mq (ε : ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) :
    (-rbfDirectMatrix (mqSqProfile ε) y a b).PosSemidef :=
  neg_posSemidef_rbfDirectMatrix_of_nonpos
    (fun _ hs ↦ (contDiffAt_mqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (mqSqProfile_sq ε) (hasSum_mercer_mqProfile ε))
    (summable_mqSphericalCoeff_mul_pow_mul_deg_pow ε)
    (fun _ hμ ↦ (mqSphericalCoeff_neg_of_one_le hμ ε).le) y a b

/-! ### Strict Positive / Negative Definiteness and MQ Counterexample (Section 2.2) -/

private lemma contDiff_top_aeval_mvPoly (Q : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ MvPolynomial.aeval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [contDiff_const]
  | add p q ihp ihq => simp_rw [map_add]; exact ihp.add ihq
  | mul_X p j ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    exact ih.mul (ContinuousLinearMap.contDiff
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j))

private lemma posDef_smul_rbfDirectMatrix {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (s : ℝ) (hc : ∀ μ : ℕ, 1 ≤ μ → 0 < s * c μ)
    {n : ℕ} {y : Fin n → S2} (hy : Function.Injective y)
    {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (s • rbfDirectMatrix ψ y a b).PosDef := by
  have hpsd := posSemidef_smul_rbfDirectMatrix hψ_c3 hmercer hsumm s
    (fun μ hμ ↦ (hc μ hμ).le) y a b
  refine ⟨hpsd.isHermitian, fun w hw ↦ lt_of_le_of_ne (hpsd.2 w) (fun hq0 ↦ ?_)⟩
  have hquad0 : dotProduct (⇑w) ((s • rbfDirectMatrix ψ y a b) *ᵥ (⇑w)) = 0 := by
    rw [← finsupp_quadForm_eq_dotProduct_mulVec]; exact hq0.symm
  let u (i : Fin n) : Fin 3 → ℝ :=
    w ⟨2 * i.1, by omega⟩ • a i + w ⟨2 * i.1 + 1, by omega⟩ • b i
  let term : ℕ → ℝ := fun k ↦ let μ := k + 1
    s * ((ε ^ (2 * μ) * c μ) *
      ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (∑ i : Fin n, dotProduct (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp) (u i)) ^ 2)
  have hhas : HasSum term 0 := by
    have hs := (hasSum_rbfDirectMatrix_quadForm hψ_c3 hmercer hsumm y a b (⇑w)).mul_left s
    have hval : s * dotProduct (⇑w) (rbfDirectMatrix ψ y a b *ᵥ (⇑w)) = 0 := by
      calc s * dotProduct (⇑w) (rbfDirectMatrix ψ y a b *ᵥ (⇑w))
          = dotProduct (⇑w) ((s • rbfDirectMatrix ψ y a b) *ᵥ (⇑w)) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = 0 := hquad0
    rwa [hval] at hs
  have hterm_nn (k : ℕ) : 0 ≤ term k := by
    dsimp only [term]; set μ := k + 1
    have h1 : 0 ≤ s * (ε ^ (2 * μ) * c μ) := by
      have : s * (ε ^ (2 * μ) * c μ) = (ε ^ 2) ^ μ * (s * c μ) := by rw [pow_mul]; ring
      rw [this]; exact mul_nonneg (pow_nonneg (sq_nonneg ε) μ) (hc μ (Nat.succ_pos k)).le
    rw [← mul_assoc]
    exact mul_nonneg h1 (Finset.sum_nonneg fun ν _ ↦
      mul_nonneg (SphericalHarmonic.halvedOrderWeight_pos ν).le (sq_nonneg _))
  have hdiv_zero (μ : ℕ) (ν : ℤ) :
      ∑ i : Fin n, dotProduct (SphericalHarmonic.divFreeVSH μ ν (y i).1.ofLp) (u i) = 0 := by
    rcases Nat.eq_zero_or_pos μ with rfl | hμ_pos
    · simp
    · by_cases hν : |ν| ≤ (μ : ℤ)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ_pos.ne'
        have hk0 : term k = 0 :=
          le_antisymm (le_hasSum hhas k fun m _ ↦ hterm_nn m) (hterm_nn k)
        dsimp only [term] at hk0
        have hpos_coeff : 0 < s * (ε ^ (2 * (k + 1)) * c (k + 1)) := by
          have : s * (ε ^ (2 * (k + 1)) * c (k + 1)) = (ε ^ 2) ^ (k + 1) * (s * c (k + 1)) := by
            rw [pow_mul]; ring
          rw [this]
          exact mul_pos (pow_pos (sq_pos_of_ne_zero hε) (k + 1)) (hc (k + 1) (Nat.succ_pos k))
        rw [← mul_assoc] at hk0
        have hsum_zero :
            ∑ ν' ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1),
              SphericalHarmonic.halvedOrderWeight ν' *
                (∑ i : Fin n,
                  dotProduct (SphericalHarmonic.divFreeVSH (k + 1) ν' (y i).1.ofLp) (u i)) ^ 2 =
              0 :=
          (mul_eq_zero.mp hk0).resolve_left hpos_coeff.ne'
        have hmem := Finset.mem_Icc.mpr (abs_le.mp hν)
        have htermν := (Finset.sum_eq_zero_iff_of_nonneg fun ν' _ ↦
          mul_nonneg (SphericalHarmonic.halvedOrderWeight_pos ν').le (sq_nonneg _)).mp
            hsum_zero ν hmem
        exact sq_eq_zero_iff.mp
          ((mul_eq_zero.mp htermν).resolve_left (SphericalHarmonic.halvedOrderWeight_pos ν).ne')
      · simp [SphericalHarmonic.divFreeVSH_eq_zero_of_abs_gt (not_le.mp hν)]
  have hunit_zero (μ : ℕ) (ν : ℤ) :
      ∑ i : Fin n, dotProduct (TangentialCalculus.surfaceCurl
        (SphericalHarmonic.unitCartesianRealHarmonic μ ν) (y i).1.ofLp) (u i) = 0 := by
    have hcurl (z : Fin 3 → ℝ) :
        TangentialCalculus.surfaceCurl (SphericalHarmonic.unitCartesianRealHarmonic μ ν) z =
          (if ν = 0 then 1 else Real.sqrt 2) • SphericalHarmonic.divFreeVSH μ ν z := by
      have heq : SphericalHarmonic.unitCartesianRealHarmonic μ ν =
          fun w' ↦ (if ν = 0 then 1 else Real.sqrt 2) *
            SphericalHarmonic.cartesianRealHarmonic μ ν w' :=
        funext (SphericalHarmonic.unitCartesianRealHarmonic_def μ ν)
      rw [heq, TangentialCalculus.surfaceCurl_const_smul, SphericalHarmonic.divFreeVSH_def]
    simp_rw [hcurl, smul_dotProduct, smul_eq_mul, ← Finset.mul_sum, hdiv_zero, mul_zero]
  let M : Submodule ℝ C(S2, ℝ) :=
    { carrier := {f : C(S2, ℝ) | ∃ (F : (Fin 3 → ℝ) → ℝ) (_hF : ContDiff ℝ 1 F),
        (∀ x : S2, F x.1.ofLp = f x) ∧
          ∑ i : Fin n, dotProduct (TangentialCalculus.surfaceCurl F (y i).1.ofLp) (u i) = 0}
      zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl, by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨F₁, hF₁, hf₁, hs₁⟩ ⟨F₂, hF₂, hf₂, hs₂⟩
        refine ⟨fun z ↦ F₁ z + F₂ z, hF₁.add hF₂, fun x ↦ by simp [hf₁ x, hf₂ x], ?_⟩
        have hadd (i : Fin n) :
            TangentialCalculus.surfaceCurl (fun z ↦ F₁ z + F₂ z) (y i).1.ofLp =
              TangentialCalculus.surfaceCurl F₁ (y i).1.ofLp +
                TangentialCalculus.surfaceCurl F₂ (y i).1.ofLp :=
          TangentialCalculus.surfaceCurl_add ((hF₁.differentiable (by norm_num)) (y i).1.ofLp)
            ((hF₂.differentiable (by norm_num)) (y i).1.ofLp)
        simp_rw [hadd, add_dotProduct, Finset.sum_add_distrib, hs₁, hs₂, add_zero]
      smul_mem' := by
        rintro r f ⟨F, hF, hf, hs⟩
        refine ⟨fun z ↦ r * F z, contDiff_const.mul hF, fun x ↦ by simp [hf x], ?_⟩
        simp_rw [TangentialCalculus.surfaceCurl_const_smul, smul_dotProduct, smul_eq_mul,
          ← Finset.mul_sum, hs, mul_zero] }
  have hpoly_zero (P : MvPolynomial (Fin 3) ℝ) :
      ∑ i : Fin n, dotProduct (TangentialCalculus.surfaceCurl (fun z ↦ MvPolynomial.aeval z P)
        (y i).1.ofLp) (u i) = 0 := by
    have hle : (⨆ (d : ℕ) (_ : d ≤ P.totalDegree),
        MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d) ≤ M := by
      refine iSup₂_le fun μ _ ↦ ?_
      rw [← SphericalHarmonic.span_unitCartesianRealHarmonicSphere_eq μ, Submodule.span_le]
      rintro _ ⟨⟨ν, _hν⟩, rfl⟩
      exact ⟨SphericalHarmonic.unitCartesianRealHarmonic μ ν,
        (SphericalHarmonic.contDiff_unitCartesianRealHarmonic μ ν).of_le (by norm_num),
        fun x ↦ (SphericalHarmonic.unitCartesianRealHarmonicSphere_apply μ ν x).symm,
        hunit_zero μ ν⟩
    have hmem : MvPolynomial.sphereEval P ∈
        ⨆ (d : ℕ) (_ : d ≤ P.totalDegree), MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d :=
      MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule (le_refl P.totalDegree)
    rcases hle hmem with ⟨F, hF, hFeq, hFsum⟩
    have hcurl_eq := (TangentialCalculus.surfaceCurl_eq_on_sphere_iff_sub_eq_const
      (fun x : S2 ↦ (contDiff_top_aeval_mvPoly P).differentiable (by norm_num) x.1.ofLp)
      (fun x : S2 ↦ (hF.differentiable (by norm_num)) x.1.ofLp)).mpr ⟨0, fun x ↦ by
        rw [sub_eq_zero, hFeq x, MvPolynomial.sphereEval_apply,
          ← congrFun (MvPolynomial.aeval_eq_eval x.1.ofLp) P]⟩
    simpa only [funext fun i ↦ congrArg (dotProduct · (u i)) (hcurl_eq (y i))] using hFsum
  apply hw; ext r
  let i₀ : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  let q (j : Fin n) : MvPolynomial (Fin 3) ℝ :=
    ∑ k : Fin 3, (MvPolynomial.X k - MvPolynomial.C ((y j).1.ofLp k)) ^ 2
  let hpoly : MvPolynomial (Fin 3) ℝ := ∏ j ∈ Finset.univ.erase i₀, q j
  let v : Fin 3 → ℝ := crossProduct (u i₀) (y i₀).1.ofLp
  let ℓ : MvPolynomial (Fin 3) ℝ :=
    ∑ k : Fin 3, MvPolynomial.C (v k) * (MvPolynomial.X k - MvPolynomial.C ((y i₀).1.ofLp k))
  let P : MvPolynomial (Fin 3) ℝ := ℓ * hpoly
  have hq_eval (j : Fin n) : MvPolynomial.aeval (y j).1.ofLp (q j) = 0 := by
    simp [q]
  have hq_pderiv (j : Fin n) (k : Fin 3) :
      MvPolynomial.aeval (y j).1.ofLp (MvPolynomial.pderiv k (q j)) = 0 := by
    simp [q]
  have hℓ_eval : MvPolynomial.aeval (y i₀).1.ofLp ℓ = 0 := by
    simp [ℓ]
  have hℓ_pderiv (k : Fin 3) :
      MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.pderiv k ℓ) = v k := by
    simp only [ℓ, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      map_sub, MvPolynomial.pderiv_X, sub_zero, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hP_ne (m : Fin n) (hm : m ≠ i₀) :
      TangentialCalculus.surfaceCurl (fun z ↦ MvPolynomial.aeval z P) (y m).1.ofLp = 0 := by
    have hm_mem : m ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩
    have hh_eq : hpoly = q m * ∏ j ∈ (Finset.univ.erase i₀).erase m, q j :=
      (Finset.mul_prod_erase (Finset.univ.erase i₀) q hm_mem).symm
    have hP_eq : P = q m * (ℓ * ∏ j ∈ (Finset.univ.erase i₀).erase m, q j) := by
      dsimp only [P]; rw [hh_eq]; ring
    have hp_zero (k : Fin 3) : MvPolynomial.aeval (y m).1.ofLp (MvPolynomial.pderiv k P) = 0 := by
      rw [hP_eq, MvPolynomial.pderiv_mul]
      simp only [map_add, map_mul, hq_pderiv, hq_eval, zero_mul, add_zero]
    have hang (a b : Fin 3) :
        MvPolynomial.aeval (y m).1.ofLp (MvPolynomial.angularDeriv a b P) = 0 := by
      have h1 :
          MvPolynomial.aeval (y m).1.ofLp (MvPolynomial.X a * MvPolynomial.pderiv b P) = 0 := by
        rw [map_mul, hp_zero, mul_zero]
      have h2 :
          MvPolynomial.aeval (y m).1.ofLp (MvPolynomial.X b * MvPolynomial.pderiv a P) = 0 := by
        rw [map_mul, hp_zero, mul_zero]
      rw [MvPolynomial.angularDeriv_apply, map_sub, h1, h2, sub_zero]
    rw [SphericalHarmonic.surfaceCurl_aeval_mvPoly]
    ext c; fin_cases c
    · exact hang 1 2
    · exact hang 2 0
    · exact hang 0 1
  have hP_at :
      TangentialCalculus.surfaceCurl (fun z ↦ MvPolynomial.aeval z P) (y i₀).1.ofLp =
        MvPolynomial.aeval (y i₀).1.ofLp hpoly • u i₀ := by
    have hp_at (k : Fin 3) :
        MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.pderiv k P) =
          v k * MvPolynomial.aeval (y i₀).1.ofLp hpoly := by
      rw [show P = ℓ * hpoly from rfl, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
        hℓ_pderiv, hℓ_eval, zero_mul, add_zero]
    have hcross : crossProduct (y i₀).1.ofLp v = u i₀ := by
      have horth : dotProduct (u i₀) (y i₀).1.ofLp = 0 := by
        simp only [u, add_dotProduct, smul_dotProduct, smul_eq_mul,
          (hf i₀).dotProduct_first_normal, (hf i₀).dotProduct_second_normal, mul_zero, add_zero]
      dsimp only [v]
      rw [cross_cross_eq_smul_sub_smul', TangentialCalculus.dotProduct_ofLp_mem_sphere_self,
        horth, one_smul, zero_smul, sub_zero]
    have hang (a b : Fin 3) :
        MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.angularDeriv a b P) =
          (y i₀).1.ofLp a * (v b * MvPolynomial.aeval (y i₀).1.ofLp hpoly) -
            (y i₀).1.ofLp b * (v a * MvPolynomial.aeval (y i₀).1.ofLp hpoly) := by
      have h1 : MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.X a * MvPolynomial.pderiv b P) =
          (y i₀).1.ofLp a * (v b * MvPolynomial.aeval (y i₀).1.ofLp hpoly) := by
        rw [map_mul, MvPolynomial.aeval_X, hp_at]
      have h2 : MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.X b * MvPolynomial.pderiv a P) =
          (y i₀).1.ofLp b * (v a * MvPolynomial.aeval (y i₀).1.ofLp hpoly) := by
        rw [map_mul, MvPolynomial.aeval_X, hp_at]
      rw [MvPolynomial.angularDeriv_apply, map_sub, h1, h2]
    rw [SphericalHarmonic.surfaceCurl_aeval_mvPoly, ← hcross]
    ext c; fin_cases c
    · change MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.angularDeriv 1 2 P) =
        MvPolynomial.aeval (y i₀).1.ofLp hpoly * crossProduct (y i₀).1.ofLp v 0
      rw [hang 1 2, cross_apply]; dsimp; ring
    · change MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.angularDeriv 2 0 P) =
        MvPolynomial.aeval (y i₀).1.ofLp hpoly * crossProduct (y i₀).1.ofLp v 1
      rw [hang 2 0, cross_apply]; dsimp; ring
    · change MvPolynomial.aeval (y i₀).1.ofLp (MvPolynomial.angularDeriv 0 1 P) =
        MvPolynomial.aeval (y i₀).1.ofLp hpoly * crossProduct (y i₀).1.ofLp v 2
      rw [hang 0 1, cross_apply]; dsimp; ring
  have hsum_P := hpoly_zero P
  rw [Finset.sum_eq_single i₀ (fun m _ hm ↦ by rw [hP_ne m hm, zero_dotProduct])
    (fun hi ↦ absurd (Finset.mem_univ i₀) hi), hP_at, smul_dotProduct, smul_eq_mul] at hsum_P
  have hhpoly_pos : 0 < MvPolynomial.aeval (y i₀).1.ofLp hpoly := by
    rw [map_prod]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hne : (y i₀).1.ofLp ≠ (y j).1.ofLp := fun heq ↦ hj_ne (hy (Subtype.ext <|
      WithLp.equiv 2 (Fin 3 → ℝ) |>.injective heq)).symm
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 3, (y i₀).1.ofLp k ≠ (y j).1.ofLp k := by
      by_contra h; push Not at h; exact hne (funext h)
    have hpos_k : 0 < ((y i₀).1.ofLp k₀ - (y j).1.ofLp k₀) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀)
    have hsum_q : MvPolynomial.aeval (y i₀).1.ofLp (q j) =
        ∑ k : Fin 3, ((y i₀).1.ofLp k - (y j).1.ofLp k) ^ 2 := by
      simp [q]
    rw [hsum_q]
    exact lt_of_lt_of_le hpos_k
      (Finset.single_le_sum (f := fun k : Fin 3 ↦ ((y i₀).1.ofLp k - (y j).1.ofLp k) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
  have hu0 : u i₀ = 0 :=
    dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hsum_P).resolve_left hhpoly_pos.ne')
  have hu_eq : w ⟨2 * i₀.1, by omega⟩ • a i₀ + w ⟨2 * i₀.1 + 1, by omega⟩ • b i₀ = u i₀ := rfl
  obtain ⟨hw0, hw1⟩ := (hf i₀).coeff_eq_dotProduct hu_eq
  rw [hu0, dotProduct_zero] at hw0 hw1
  rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
  · have hr : r = ⟨2 * i₀.1, by change 2 * (r.1 / 2) < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
    rw [hr]; exact hw0
  · have hr : r = ⟨2 * i₀.1 + 1, by change 2 * (r.1 / 2) + 1 < 2 * n; omega⟩ :=
      Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
    rw [hr]; exact hw1

/-- Strict positive definiteness of `rbfDirectMatrix` when `ε ≠ 0`, nodes `y` are distinct,
`(y i, a i, b i)` are orthonormal tangent frames, and all Mercer coefficients $c_{\mu,\varepsilon}$
($\mu \ge 1$) are strictly positive. -/
theorem posDef_rbfDirectMatrix_of_pos {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (hc : ∀ μ : ℕ, 1 ≤ μ → 0 < c μ)
    {n : ℕ} {y : Fin n → S2} (hy : Function.Injective y)
    {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (rbfDirectMatrix ψ y a b).PosDef := by
  simpa only [one_smul] using posDef_smul_rbfDirectMatrix hψ_c3 hε hmercer hsumm 1
    (fun μ hμ ↦ by simpa using hc μ hμ) hy hf

/-- Strict negative definiteness of `rbfDirectMatrix` when `ε ≠ 0`, nodes `y` are distinct,
`(y i, a i, b i)` are orthonormal tangent frames, and all Mercer coefficients $c_{\mu,\varepsilon}$
($\mu \ge 1$) are strictly negative. -/
theorem neg_posDef_rbfDirectMatrix_of_neg {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (hc : ∀ μ : ℕ, 1 ≤ μ → c μ < 0)
    {n : ℕ} {y : Fin n → S2} (hy : Function.Injective y)
    {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (-rbfDirectMatrix ψ y a b).PosDef := by
  simpa only [neg_one_smul] using posDef_smul_rbfDirectMatrix hψ_c3 hε hmercer hsumm (-1)
    (fun μ hμ ↦ by simpa using hc μ hμ) hy hf

/-- Strict positive definiteness of the IMQ RBF-Direct matrix for distinct nodes, orthonormal
tangent frames, and nonzero shape parameters `ε ≠ 0`. -/
theorem posDef_rbfDirectMatrix_imq {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} {y : Fin n → S2}
    (hy : Function.Injective y) {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (rbfDirectMatrix (imqSqProfile ε) y a b).PosDef :=
  posDef_rbfDirectMatrix_of_pos
    (fun _ hs ↦ (contDiffAt_imqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    hε (mercer_sq_of_mercer_profile (imqSqProfile_sq ε) (hasSum_mercer_imqProfile ε))
    (summable_imqSphericalCoeff_mul_pow_mul_deg_pow ε) (fun μ _ ↦ imqSphericalCoeff_pos μ ε) hy hf

/-- Strict positive definiteness of the IQ RBF-Direct matrix for distinct nodes, orthonormal
tangent frames, and nonzero shape parameters `ε ≠ 0`. -/
theorem posDef_rbfDirectMatrix_iq {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} {y : Fin n → S2}
    (hy : Function.Injective y) {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (rbfDirectMatrix (iqSqProfile ε) y a b).PosDef :=
  posDef_rbfDirectMatrix_of_pos
    (fun _ hs ↦ (contDiffAt_iqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    hε (mercer_sq_of_mercer_profile (iqSqProfile_sq ε) (hasSum_mercer_iqProfile ε))
    (summable_iqSphericalCoeff_mul_pow_mul_deg_pow ε) (fun μ _ ↦ iqSphericalCoeff_pos μ ε) hy hf

/-- Strict positive definiteness of the Gaussian RBF-Direct matrix for distinct nodes, orthonormal
tangent frames, and nonzero shape parameters `ε ≠ 0`. -/
theorem posDef_rbfDirectMatrix_ga {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} {y : Fin n → S2}
    (hy : Function.Injective y) {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (rbfDirectMatrix (gaSqProfile ε) y a b).PosDef :=
  posDef_rbfDirectMatrix_of_pos
    (fun _ _ ↦ (contDiff_gaSqProfile ε).contDiffAt.of_le (by norm_num))
    hε (mercer_sq_of_mercer_profile (gaSqProfile_sq ε) (hasSum_mercer_gaProfile_abs ε))
    (summable_ga_abs_pow ε) (fun μ _ ↦ gaSphericalCoeff_pos μ (abs_nonneg ε)) hy hf

/-- Strict negative definiteness of the multiquadric RBF-Direct matrix for distinct nodes,
orthonormal tangent frames, and nonzero shape parameters `ε ≠ 0`. -/
theorem neg_posDef_rbfDirectMatrix_mq {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} {y : Fin n → S2}
    (hy : Function.Injective y) {a b : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i)) :
    (-rbfDirectMatrix (mqSqProfile ε) y a b).PosDef :=
  neg_posDef_rbfDirectMatrix_of_neg
    (fun _ hs ↦ (contDiffAt_mqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    hε (mercer_sq_of_mercer_profile (mqSqProfile_sq ε) (hasSum_mercer_mqProfile ε))
    (summable_mqSphericalCoeff_mul_pow_mul_deg_pow ε)
    (fun _ hμ ↦ mqSphericalCoeff_neg_of_one_le hμ ε) hy hf

/-- First derivative of the squared-distance multiquadric profile `mqSqProfile ε` at `s = 0`. -/
theorem deriv_mqSqProfile_zero (ε : ℝ) : deriv (mqSqProfile ε) 0 = ε ^ 2 / 2 := by
  have heq : mqSqProfile ε = fun s : ℝ ↦ Real.sqrt (1 + ε ^ 2 * s) :=
    funext (mqSqProfile_def ε)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + ε ^ 2 * s) (ε ^ 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ε ^ 2)).const_add 1
  have hsqrt := h1.sqrt (by norm_num : (1 + ε ^ 2 * 0 : ℝ) ≠ 0)
  rw [heq]; simpa using hsqrt.deriv

/-- Every diagonal entry of the multiquadric RBF-Direct matrix `rbfDirectMatrix (mqSqProfile ε)` at
a node `p₀` with orthonormal tangent frame `(p₀, a₀, b₀)` equals `-(ε ^ 2)`. -/
theorem rbfDirectMatrix_mq_zero_zero_eq (ε : ℝ) (p₀ : S2) {a₀ b₀ : Fin 3 → ℝ}
    (hf : TangentialCalculus.IsSphereTangentFrame p₀.1.ofLp a₀ b₀) :
    rbfDirectMatrix (mqSqProfile ε) ![p₀] ![a₀] ![b₀] 0 0 = -(ε ^ 2) := by
  have h00 : rbfDirectMatrix (mqSqProfile ε) ![p₀] ![a₀] ![b₀] 0 0 =
      dotProduct a₀ (divFreeRbfKernel (mqSqProfile ε) p₀.1.ofLp p₀.1.ofLp *ᵥ a₀) := by
    rw [rbfDirectMatrix_def, Matrix.of_apply]; dsimp only
    have hidx : (⟨((0 : Fin 2).1) / 2, Nat.div_lt_of_lt_mul (0 : Fin 2).2⟩ : Fin 1) = 0 := rfl
    have hf0 : frameBasisVec ![a₀] ![b₀] (0 : Fin 2) = a₀ := frameBasisVec_even ![a₀] ![b₀] 0
    rw [hidx, hf0]; rfl
  have hker : divFreeRbfKernel (mqSqProfile ε) p₀.1.ofLp p₀.1.ofLp =
      (-(ε ^ 2)) • TangentialCalculus.tangentProj p₀.1.ofLp := by
    rw [divFreeRbfKernel_eq_of_contDiffAt
      ((contDiffAt_mqSqProfile ε (by norm_num : (0 : ℝ) < 1 + ε ^ 2 * _)).of_le (by norm_num))]
    dsimp only
    rw [sub_self, zero_dotProduct, deriv_mqSqProfile_zero, cross_self,
      TangentialCalculus.crossProductMatrix_mul_crossProductMatrix
        (TangentialCalculus.isUnitNormal_ofLp_mem_sphere p₀)]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
      Pi.zero_apply, mul_zero, sub_zero, smul_eq_mul]
    ring
  rw [h00, hker, smul_mulVec, dotProduct_smul, smul_eq_mul,
    TangentialCalculus.tangentProj_mulVec_eq_self hf.dotProduct_normal_first,
    hf.isUnitNormal_first.dotProduct_self, mul_one]

/-- Refutation witness for positive semidefiniteness and positive definiteness of the multiquadric
RBF-Direct matrix: at `n = 1` and `ε ≠ 0`, the matrix has strictly negative diagonal entry
`-(ε ^ 2) < 0`. -/
theorem not_posSemidef_rbfDirectMatrix_mq {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (p₀ : S2) (a₀ b₀ : Fin 3 → ℝ),
      TangentialCalculus.IsSphereTangentFrame p₀.1.ofLp a₀ b₀ ∧
        ¬ (rbfDirectMatrix (mqSqProfile ε) ![p₀] ![a₀] ![b₀]).PosSemidef ∧
        ¬ (rbfDirectMatrix (mqSqProfile ε) ![p₀] ![a₀] ![b₀]).PosDef := by
  let p₀ : S2 := ⟨WithLp.toLp 2 ![1, 0, 0],
    (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
      (by rw [TangentialCalculus.isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three])⟩
  let a₀ : Fin 3 → ℝ := ![0, 0, 1]
  let b₀ : Fin 3 → ℝ := ![0, 1, 0]
  have hf : TangentialCalculus.IsSphereTangentFrame p₀.1.ofLp a₀ b₀ := by
    rw [TangentialCalculus.isSphereTangentFrame_iff]
    refine ⟨TangentialCalculus.isUnitNormal_ofLp_mem_sphere p₀, ?_, ?_, ?_⟩
    · rw [TangentialCalculus.isUnitNormal_def]; simp [b₀, dotProduct, Fin.sum_univ_three]
    · simp [p₀, b₀, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [p₀, a₀, b₀, cross_apply]
  have hnpsd : ¬ (rbfDirectMatrix (mqSqProfile ε) ![p₀] ![a₀] ![b₀]).PosSemidef := fun hpsd ↦ by
    have h0 := hpsd.diag_nonneg (i := (0 : Fin 2))
    rw [rbfDirectMatrix_mq_zero_zero_eq ε p₀ hf] at h0
    nlinarith [sq_pos_of_ne_zero hε]
  exact ⟨p₀, a₀, b₀, hf, hnpsd, fun hpd ↦ hnpsd hpd.posSemidef⟩

/-- Explicit refutation of `PosDef` for the multiquadric RBF-Direct matrix at any single node
`p₀ : S2`, any orthonormal tangent frame `(p₀, a₀, b₀)`, and any nonzero `ε ≠ 0`. -/
theorem not_posDef_rbfDirectMatrix_mq {ε : ℝ} (hε : ε ≠ 0) (p₀ : S2) {a₀ b₀ : Fin 3 → ℝ}
    (hf : TangentialCalculus.IsSphereTangentFrame p₀.1.ofLp a₀ b₀) :
    ¬ (rbfDirectMatrix (mqSqProfile ε) ![p₀] ![a₀] ![b₀]).PosDef := fun hpd ↦ by
  have h0 := hpd.posSemidef.diag_nonneg (i := (0 : Fin 2))
  rw [rbfDirectMatrix_mq_zero_zero_eq ε p₀ hf] at h0
  nlinarith [sq_pos_of_ne_zero hε]

end RadialBasis

end

end Papers.arxiv_2001_04557
