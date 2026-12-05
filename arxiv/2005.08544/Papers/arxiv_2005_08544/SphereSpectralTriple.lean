module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Papers.arxiv_2005_08544.OperatorSystemSpectralTriple
public import Papers.arxiv_2005_08544.SphereOrbital

import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# The Round Two-Sphere Spectral Triple

This module formalizes the round two-sphere spectral triple
`(C^∞(S²), ℂ² ⊗ L²(S²), D_{S²})` from Section 3.3 (`L584-612, 715`) of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- Unbounded self-adjoint Dirac operator `sphereDirac : SphereSpinorH →ₗ.[ℂ] SphereSpinorH`,
  self-adjointness (`isSelfAdjoint_sphereDirac`), compact resolvent
  (`hasCompactResolvent_sphereDirac`), and agreement with `sphereDiracOnSmooth` on smooth spinors.
- Operator system spectral triple `sphereSpectralTriple`, exact commutator formula
  `[D_{S²}, f] = i Γ ∑_{j < k} σ_j σ_k ⊗ X_{jk}(f)` (`commutatorCLM_sphereSpectralTriple`), and
  Lipschitz seminorm `‖f‖₁ = ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖`
  (`lipSeminorm_sphereSpectralTriple`).
- Geodesic Lipschitz bound `‖f x - f y‖ ≤ ‖f‖₁ * Metric.sphericalDist x y`
  (`norm_sub_le_lipSeminorm_mul_sphericalDist`), the complex-valued `L715` counterexample
  `f(x) = x₀ + i x₁` (`sphereComplexLipCounterexample`,
  `lipSeminorm_sphereComplexLipCounterexample`),
  and weak-`*` agreement of the Connes metric (`sphereSpectralTriple_agreesWithWeakStar`).

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.3 (`arXiv:2005.08544`):
  - Eq. (7) (`L598`): `sphereSpectralTriple`, `sphereDirac`.
  - `[Tra92]` (`L606`): `isSelfAdjoint_sphereDirac`, `hasCompactResolvent_sphereDirac`,
    `commutatorCLM_sphereSpectralTriple`, `lipSeminorm_sphereSpectralTriple`.
  - `L715`: `norm_sub_le_lipSeminorm_mul_sphericalDist`, `sphereComplexLipCounterexample`,
    `sphereComplexLipCounterexample_lipschitz`, `lipSeminorm_sphereComplexLipCounterexample`,
    `sphereSpectralTriple_agreesWithWeakStar`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. Unbounded Dirac Operator `sphereDirac`, Self-Adjointness, and Compact Resolvent -/

section DiracOperator

/-- Trautman's unbounded self-adjoint Dirac operator `D_{S²} = i Γ (B - 1)` on `SphereSpinorH`,
diagonalized in `sphereDiracBasis` with eigenvalues `sphereDiracEigenval` (`±(d + 1)`). -/
def sphereDirac : SphereSpinorH →ₗ.[ℂ] SphereSpinorH :=
  LinearPMap.unitaryConj sphereDiracBasis.repr.symm
    (MeasureTheory.lpDiagonalOp (fun idx : SphereDiracIdx ↦ (sphereDiracEigenval idx : ℂ)))

theorem mem_sphereDirac_domain_iff (ψ : SphereSpinorH) :
    ψ ∈ sphereDirac.domain ↔
      Memℓp (fun idx : SphereDiracIdx ↦
        (sphereDiracEigenval idx : ℂ) * sphereDiracBasis.repr ψ idx) 2 := by
  change ψ ∈ (LinearPMap.unitaryConj _ _).domain ↔ _
  rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]

theorem sphereDiracBasis_repr_sphereDirac (ψ : sphereDirac.domain) (idx : SphereDiracIdx) :
    sphereDiracBasis.repr (sphereDirac ψ) idx =
      (sphereDiracEigenval idx : ℂ) * sphereDiracBasis.repr (ψ : SphereSpinorH) idx := by
  have h := LinearPMap.unitaryConj_apply sphereDiracBasis.repr.symm
    (MeasureTheory.lpDiagonalOp (fun j : SphereDiracIdx ↦ (sphereDiracEigenval j : ℂ))) ψ
  change sphereDiracBasis.repr (LinearPMap.unitaryConj sphereDiracBasis.repr.symm
    (MeasureTheory.lpDiagonalOp (fun j : SphereDiracIdx ↦ (sphereDiracEigenval j : ℂ))) ψ) idx = _
  rw [h, LinearIsometryEquiv.apply_symm_apply]
  exact MeasureTheory.lpDiagonalOp_apply _ _ idx

theorem sphereDiracBasis_mem_sphereDirac_domain (idx : SphereDiracIdx) :
    sphereDiracBasis idx ∈ sphereDirac.domain := by
  rw [mem_sphereDirac_domain_iff]
  have hsingle : (fun j : SphereDiracIdx ↦
      (sphereDiracEigenval j : ℂ) * sphereDiracBasis.repr (sphereDiracBasis idx) j) =
      (lp.single (E := fun _ : SphereDiracIdx ↦ ℂ) 2 idx (sphereDiracEigenval idx : ℂ) :
        SphereDiracIdx → ℂ) := by
    ext j; rw [HilbertBasis.repr_self, lp.single_apply]
    by_cases hji : j = idx <;> simp [lp.single_apply, hji]
  rw [hsingle]; exact lp.memℓp _

@[simp]
theorem sphereDirac_sphereDiracBasis (idx : SphereDiracIdx) :
    sphereDirac ⟨sphereDiracBasis idx, sphereDiracBasis_mem_sphereDirac_domain idx⟩ =
      (sphereDiracEigenval idx : ℂ) • sphereDiracBasis idx := by
  apply sphereDiracBasis.repr.injective; ext j
  rw [sphereDiracBasis_repr_sphereDirac, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self]
  by_cases hji : j = idx <;> simp [lp.single_apply, hji]

/-- Self-adjointness of Trautman's Dirac operator `D_{S²}` on `SphereSpinorH`. -/
theorem isSelfAdjoint_sphereDirac : IsSelfAdjoint sphereDirac :=
  MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal sphereDiracEigenval
    sphereDiracBasis.repr.symm

/-- Compact resolvent of Trautman's Dirac operator `D_{S²}` on `SphereSpinorH`. -/
theorem hasCompactResolvent_sphereDirac : sphereDirac.HasCompactResolvent := by
  rw [isSelfAdjoint_sphereDirac.hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := Complex.I) (by simp)]
  have hreal : ∀ idx : SphereDiracIdx, ((sphereDiracEigenval idx : ℂ)).im = 0 :=
    fun idx ↦ Complex.ofReal_im _
  have hres := LinearPMap.resolvent_unitaryConj
    (D := MeasureTheory.lpDiagonalOp (fun idx : SphereDiracIdx ↦ (sphereDiracEigenval idx : ℂ)))
    sphereDiracBasis.repr.symm
    (MeasureTheory.lpDiagonalOp_mem_resolventSet hreal (by simp : Complex.I.im ≠ 0))
  change IsCompactOperator (sphereDirac.resolvent Complex.I)
  rw [sphereDirac, hres]
  have hd_mem : Memℓp (fun idx : SphereDiracIdx ↦
      (Complex.I - (sphereDiracEigenval idx : ℂ))⁻¹) (⊤ : ℝ≥0∞) := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨idx, rfl⟩
    dsimp only; rw [norm_inv]
    exact inv_le_one_of_one_le₀
      ((show (1 : ℝ) = |(Complex.I - (sphereDiracEigenval idx : ℂ)).im| by simp).trans_le
        (Complex.abs_im_le_norm _))
  let d : lp (fun _ : SphereDiracIdx ↦ ℂ) (⊤ : ℝ≥0∞) :=
    ⟨fun idx ↦ (Complex.I - (sphereDiracEigenval idx : ℂ))⁻¹, hd_mem⟩
  have hdiag : (MeasureTheory.lpDiagonalOp
      (fun idx : SphereDiracIdx ↦ (sphereDiracEigenval idx : ℂ))).resolvent Complex.I =
      lp.diagonalCLM d := by
    ext x idx
    rw [MeasureTheory.lpDiagonalOp_resolvent_apply hreal (by simp) x idx, lp.diagonalCLM_apply]
  have hd_tendsto : Tendsto (fun idx : SphereDiracIdx ↦ ‖d idx‖) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_cofinite]
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    let F : Finset SphereDiracIdx :=
      (Finset.range N).sigma (fun k ↦ (Finset.univ : Finset (Fin (negEigSpinorDim k) × Bool)))
    refine F.finite_toSet.subset fun idx hidx ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt]
      at hidx
    have hre : ((idx.1 + 1 : ℕ) : ℝ) ≤ ‖Complex.I - (sphereDiracEigenval idx : ℂ)‖ := by
      rw [← abs_sphereDiracEigenval idx]
      simpa using Complex.abs_re_le_norm (Complex.I - (sphereDiracEigenval idx : ℂ))
    have hlt : ((idx.1 + 1 : ℕ) : ℝ) < (N : ℝ) := by
      have h1 : ‖Complex.I - (sphereDiracEigenval idx : ℂ)‖ ≤ ε⁻¹ := by
        simpa [d] using inv_anti₀ hε hidx
      exact (hre.trans h1).trans_lt hN
    have hnat : idx.1 < N := by
      have : idx.1 + 1 < N := by exact_mod_cast hlt
      omega
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hnat, Finset.mem_univ _⟩)
  let U := sphereDiracBasis.repr.symm
  have hconj : (U.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d) :
        SphereSpinorH →L[ℂ] SphereSpinorH) =
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) d).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
    ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [hdiag, hconj]
  exact ((lp.isCompactOperator_diagonalCLM d hd_tendsto).comp_clm
    U.symm.toLinearIsometry.toContinuousLinearMap).clm_comp U.toLinearIsometry.toContinuousLinearMap

/-- Every smooth spinor belongs to `sphereDirac.domain`, and `sphereDirac` acts on it by
`sphereDiracOnSmooth`. -/
theorem toSpinorH_mem_sphereDirac_domain {η : Fin 2 → C(SphereSpace, ℂ)}
    (hη : ∀ i, η i ∈ sphereSmoothSubmodule) :
    toSpinorH η ∈ sphereDirac.domain := by
  rw [mem_sphereDirac_domain_iff]
  have hcoeff : (fun idx : SphereDiracIdx ↦
      (sphereDiracEigenval idx : ℂ) * sphereDiracBasis.repr (toSpinorH η) idx) =
      (sphereDiracBasis.repr (toSpinorH (sphereDiracOnSmooth η)) : SphereDiracIdx → ℂ) := by
    funext idx
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, sphereDiracBasis_apply,
      ← inner_sphereDiracOnSmooth_eq (sphereDiracBasisSmooth_mem_smooth idx) hη,
      sphereDiracOnSmooth_sphereDiracBasisSmooth, map_smul, inner_smul_left, Complex.conj_ofReal]
  rw [hcoeff]
  exact lp.memℓp _

theorem sphereDirac_toSpinorH {η : Fin 2 → C(SphereSpace, ℂ)}
    (hη : ∀ i, η i ∈ sphereSmoothSubmodule) :
    sphereDirac ⟨toSpinorH η, toSpinorH_mem_sphereDirac_domain hη⟩ =
      toSpinorH (sphereDiracOnSmooth η) := by
  apply sphereDiracBasis.repr.injective; ext idx
  rw [sphereDiracBasis_repr_sphereDirac, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, sphereDiracBasis_apply,
    ← inner_sphereDiracOnSmooth_eq (sphereDiracBasisSmooth_mem_smooth idx) hη,
    sphereDiracOnSmooth_sphereDiracBasisSmooth, map_smul, inner_smul_left, Complex.conj_ofReal]

end DiracOperator

/-! ### 2. Bounded Commutators, `sphereSpectralTriple`, and Lipschitz Seminorm -/

section SpectralTripleConstruction

private lemma tendsto_partialSum_sphereDiracBasis (ψ : SphereSpinorH) :
    Tendsto (fun n : ℕ ↦
        ∑ idx ∈ (Finset.range n).sigma (fun d ↦
            (Finset.univ : Finset (Fin (negEigSpinorDim d) × Bool))),
          sphereDiracBasis.repr ψ idx • sphereDiracBasis idx) atTop (𝓝 ψ) := by
  have hsum : HasSum (fun idx : SphereDiracIdx ↦
      sphereDiracBasis.repr ψ idx • sphereDiracBasis idx) ψ :=
    sphereDiracBasis.hasSum_repr ψ
  have hcof : Tendsto (fun n : ℕ ↦ (Finset.range n).sigma (fun d ↦
      (Finset.univ : Finset (Fin (negEigSpinorDim d) × Bool)))) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup (fun idx : SphereDiracIdx ↦ idx.1 + 1), fun n hn idx hidx ↦ ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
    have hle : idx.1 + 1 ≤ S.sup (fun j : SphereDiracIdx ↦ j.1 + 1) :=
      Finset.le_sup (f := fun j : SphereDiracIdx ↦ j.1 + 1) hidx
    omega
  exact hsum.comp hcof

/-- Every smooth function `f ∈ C^∞(S², ℂ)` preserves `sphereDirac.domain` and has bounded
commutator `[D_{S²}, f] = i Γ ∑_{j < k} σ_j σ_k ⊗ X_{jk}(f)`. -/
theorem isOperatorLipschitz_sphereOpMul {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereDirac.IsOperatorLipschitz (sphereOpMul f) := by
  let T : SphereSpinorH →L[ℂ] SphereSpinorH :=
    Complex.I • sphereChirality.comp (matrixFuncSpinorOp (sphereOrbitalCommMat f))
  have hbasis_dom (idx : SphereDiracIdx) :
      sphereOpMul f (sphereDiracBasis idx) ∈ sphereDirac.domain := by
    rw [sphereDiracBasis_apply, ← toSpinorH_func_mul]
    exact toSpinorH_mem_sphereDirac_domain fun i ↦
      mul_mem_sphereSmoothSubmodule hf (sphereDiracBasisSmooth_mem_smooth idx i)
  have hbasis_eq (idx : SphereDiracIdx) :
      sphereDirac ⟨sphereOpMul f (sphereDiracBasis idx), hbasis_dom idx⟩ =
        sphereOpMul f (sphereDirac ⟨sphereDiracBasis idx,
          sphereDiracBasis_mem_sphereDirac_domain idx⟩) + T (sphereDiracBasis idx) := by
    have h1 : (⟨sphereOpMul f (sphereDiracBasis idx), hbasis_dom idx⟩ : sphereDirac.domain) =
        ⟨toSpinorH (fun i ↦ f * sphereDiracBasisSmooth idx i),
          toSpinorH_mem_sphereDirac_domain fun i ↦
            mul_mem_sphereSmoothSubmodule hf (sphereDiracBasisSmooth_mem_smooth idx i)⟩ := by
      apply Subtype.ext; dsimp only; rw [sphereDiracBasis_apply, ← toSpinorH_func_mul]
    have h2 : (⟨sphereDiracBasis idx, sphereDiracBasis_mem_sphereDirac_domain idx⟩ :
          sphereDirac.domain) =
        ⟨toSpinorH (sphereDiracBasisSmooth idx),
          toSpinorH_mem_sphereDirac_domain (sphereDiracBasisSmooth_mem_smooth idx)⟩ := by
      apply Subtype.ext; exact sphereDiracBasis_apply idx
    rw [h1, h2,
      sphereDirac_toSpinorH fun i ↦
        mul_mem_sphereSmoothSubmodule hf (sphereDiracBasisSmooth_mem_smooth idx i),
      sphereDirac_toSpinorH (sphereDiracBasisSmooth_mem_smooth idx),
      sphereDiracOnSmooth_smul_func hf (sphereDiracBasisSmooth_mem_smooth idx),
      sphereDiracBasis_apply]
    rfl
  have hdom_and_eq : ∀ ψ : sphereDirac.domain,
      ∃ hmem : sphereOpMul f (ψ : SphereSpinorH) ∈ sphereDirac.domain,
        sphereDirac ⟨sphereOpMul f (ψ : SphereSpinorH), hmem⟩ -
          sphereOpMul f (sphereDirac ψ) = T (ψ : SphereSpinorH) := by
    intro ψ
    let c : SphereDiracIdx → ℂ := fun idx ↦ sphereDiracBasis.repr (ψ : SphereSpinorH) idx
    let S (n : ℕ) : Finset SphereDiracIdx :=
      (Finset.range n).sigma (fun d ↦ (Finset.univ : Finset (Fin (negEigSpinorDim d) × Bool)))
    let ψn (n : ℕ) : SphereSpinorH := ∑ idx ∈ S n, c idx • sphereDiracBasis idx
    have hψn_dom (n : ℕ) : ψn n ∈ sphereDirac.domain :=
      Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (sphereDiracBasis_mem_sphereDirac_domain idx)
    have hfψn_dom (n : ℕ) : sphereOpMul f (ψn n) ∈ sphereDirac.domain := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      rw [map_smul]; exact Submodule.smul_mem _ _ (hbasis_dom idx)
    have hDψn (n : ℕ) : sphereDirac ⟨ψn n, hψn_dom n⟩ =
        ∑ idx ∈ S n, sphereDiracBasis.repr (sphereDirac ψ) idx • sphereDiracBasis idx := by
      have heq : (⟨ψn n, hψn_dom n⟩ : sphereDirac.domain) =
          ∑ idx ∈ S n, c idx •
            (⟨sphereDiracBasis idx, sphereDiracBasis_mem_sphereDirac_domain idx⟩ :
              sphereDirac.domain) := by
        apply Subtype.ext; simp [ψn]
      change sphereDirac.toFun ⟨ψn n, hψn_dom n⟩ = _
      rw [heq, map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change sphereDirac (c idx •
        (⟨sphereDiracBasis idx, sphereDiracBasis_mem_sphereDirac_domain idx⟩ :
          sphereDirac.domain)) = _
      rw [LinearPMap.map_smul, sphereDirac_sphereDiracBasis, sphereDiracBasis_repr_sphereDirac,
        smul_smul, mul_comm]
    have hDfψn (n : ℕ) : sphereDirac ⟨sphereOpMul f (ψn n), hfψn_dom n⟩ =
        sphereOpMul f (sphereDirac ⟨ψn n, hψn_dom n⟩) + T (ψn n) := by
      have heq : (⟨sphereOpMul f (ψn n), hfψn_dom n⟩ : sphereDirac.domain) =
          ∑ idx ∈ S n, c idx •
            (⟨sphereOpMul f (sphereDiracBasis idx), hbasis_dom idx⟩ : sphereDirac.domain) := by
        apply Subtype.ext; simp [ψn, map_sum, map_smul]
      have heq2 : (⟨ψn n, hψn_dom n⟩ : sphereDirac.domain) =
          ∑ idx ∈ S n, c idx •
            (⟨sphereDiracBasis idx, sphereDiracBasis_mem_sphereDirac_domain idx⟩ :
              sphereDirac.domain) := by
        apply Subtype.ext; simp [ψn]
      change sphereDirac.toFun ⟨sphereOpMul f (ψn n), hfψn_dom n⟩ =
        sphereOpMul f (sphereDirac.toFun ⟨ψn n, hψn_dom n⟩) + T (ψn n)
      rw [heq, heq2, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change sphereDirac (c idx • _) = sphereOpMul f (sphereDirac (c idx • _)) + T (c idx • _)
      rw [LinearPMap.map_smul, LinearPMap.map_smul, map_smul, map_smul, hbasis_eq idx, smul_add]
    have hψn_tend : Tendsto ψn atTop (𝓝 (ψ : SphereSpinorH)) :=
      tendsto_partialSum_sphereDiracBasis (ψ : SphereSpinorH)
    have hDψn_tend : Tendsto (fun n ↦ sphereDirac ⟨ψn n, hψn_dom n⟩) atTop (𝓝 (sphereDirac ψ)) := by
      simp_rw [hDψn]
      exact tendsto_partialSum_sphereDiracBasis (sphereDirac ψ)
    have hpair_mem (n : ℕ) :
        (sphereOpMul f (ψn n), sphereDirac ⟨sphereOpMul f (ψn n), hfψn_dom n⟩) ∈
          sphereDirac.graph :=
      Submodule.mem_map.mpr
        ⟨(⟨sphereOpMul f (ψn n), hfψn_dom n⟩, sphereDirac ⟨sphereOpMul f (ψn n), hfψn_dom n⟩),
          rfl, rfl⟩
    have hpair_tend :
        Tendsto (fun n ↦ (sphereOpMul f (ψn n), sphereDirac ⟨sphereOpMul f (ψn n), hfψn_dom n⟩))
          atTop (𝓝 (sphereOpMul f (ψ : SphereSpinorH),
            sphereOpMul f (sphereDirac ψ) + T (ψ : SphereSpinorH))) := by
      refine Tendsto.prodMk_nhds ((sphereOpMul f).continuous.tendsto _ |>.comp hψn_tend) ?_
      simp_rw [hDfψn]
      exact ((sphereOpMul f).continuous.tendsto _ |>.comp hDψn_tend).add
        (T.continuous.tendsto _ |>.comp hψn_tend)
    have hgraph_mem := isSelfAdjoint_sphereDirac.isClosed.mem_of_tendsto hpair_tend
      (Eventually.of_forall hpair_mem)
    rcases Submodule.mem_map.mp hgraph_mem with ⟨⟨⟨u, hu⟩, v⟩, hv, heq⟩
    have hv_eq : v = sphereDirac ⟨u, hu⟩ := hv
    have h1 : u = sphereOpMul f (ψ : SphereSpinorH) := congrArg Prod.fst heq
    have h2 : v = sphereOpMul f (sphereDirac ψ) + T (ψ : SphereSpinorH) := congrArg Prod.snd heq
    subst h1
    refine ⟨hu, ?_⟩
    rw [← hv_eq, h2, add_sub_cancel_left]
  refine ⟨fun ψ ↦ (hdom_and_eq ψ).1, ‖T‖, norm_nonneg T, fun ψ ↦ ?_⟩
  rw [(hdom_and_eq ψ).2]
  exact T.le_opNorm (ψ : SphereSpinorH)

/-- The **round two-sphere spectral triple** `(C^∞(S²), ℂ² ⊗ L²(S²), D_{S²})` (eq. (7), `L598`). -/
@[expose] def sphereSpectralTriple : OperatorSystemSpectralTriple SphereSpinorH where
  opSys := sphereOpSys
  denseSubspace := sphereSmoothSubspace
  dense_denseSubspace := dense_sphereSmoothSubspace
  dirac := sphereDirac
  isSelfAdjoint_dirac := isSelfAdjoint_sphereDirac
  hasCompactResolvent_dirac := hasCompactResolvent_sphereDirac
  isOperatorLipschitz_mem := fun ⟨x, hx⟩ ↦ by
    have hf : continuousOfSphereOp x ∈ sphereSmoothSubmodule :=
      (mem_sphereSmoothSubspace_iff x).mp hx
    have hEq : (x : SphereSpinorH →L[ℂ] SphereSpinorH) = sphereOpMul (continuousOfSphereOp x) :=
      (sphereOpMul_continuousOfSphereOp x).symm
    rw [hEq]
    exact isOperatorLipschitz_sphereOpMul hf

/-- Exact commutator formula `[D_{S²}, f] = i Γ ∑_{j < k} σ_j σ_k ⊗ X_{jk}(f)` for
`f ∈ C^∞(S², ℂ)`. -/
theorem commutatorCLM_sphereSpectralTriple {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereSpectralTriple.commutatorCLM
        ⟨sphereOpOfContinuous f, (mem_sphereSmoothSubspace_iff _).mpr (by simpa using hf)⟩ =
      Complex.I • sphereChirality.comp (matrixFuncSpinorOp (sphereOrbitalCommMat f)) := by
  let x : sphereSpectralTriple.denseSubspace :=
    ⟨sphereOpOfContinuous f, (mem_sphereSmoothSubspace_iff _).mpr (by simpa using hf)⟩
  let T : SphereSpinorH →L[ℂ] SphereSpinorH :=
    Complex.I • sphereChirality.comp (matrixFuncSpinorOp (sphereOrbitalCommMat f))
  have hT_eq : sphereSpectralTriple.commutatorCLM x = T := by
    refine ContinuousLinearMap.ext_on dense_span_range_sphereDiracBasis ?_
    rintro _ ⟨idx, rfl⟩
    have hmem := sphereDiracBasis_mem_sphereDirac_domain idx
    rw [sphereSpectralTriple.commutatorCLM_apply_coe x ⟨sphereDiracBasis idx, hmem⟩]
    have hact : ((x.1 : sphereOpSys) : SphereSpinorH →L[ℂ] SphereSpinorH) = sphereOpMul f :=
      coe_sphereOpOfContinuous f
    have h1 : (⟨((x.1 : sphereOpSys) : SphereSpinorH →L[ℂ] SphereSpinorH) (sphereDiracBasis idx),
          (sphereSpectralTriple.isOperatorLipschitz_mem x).map_mem_domain
            ⟨sphereDiracBasis idx, hmem⟩⟩ : sphereDirac.domain) =
        ⟨toSpinorH (fun i ↦ f * sphereDiracBasisSmooth idx i),
          toSpinorH_mem_sphereDirac_domain fun i ↦
            mul_mem_sphereSmoothSubmodule hf (sphereDiracBasisSmooth_mem_smooth idx i)⟩ := by
      apply Subtype.ext; dsimp only; rw [hact, sphereDiracBasis_apply, ← toSpinorH_func_mul]
    have h2 : (⟨sphereDiracBasis idx, hmem⟩ : sphereDirac.domain) =
        ⟨toSpinorH (sphereDiracBasisSmooth idx),
          toSpinorH_mem_sphereDirac_domain (sphereDiracBasisSmooth_mem_smooth idx)⟩ := by
      apply Subtype.ext; exact sphereDiracBasis_apply idx
    change sphereDirac ⟨_, _⟩ -
      ((x.1 : sphereOpSys) : SphereSpinorH →L[ℂ] SphereSpinorH)
        (sphereDirac ⟨sphereDiracBasis idx, hmem⟩) = _
    rw [h1, h2, hact,
      sphereDirac_toSpinorH fun i ↦
        mul_mem_sphereSmoothSubmodule hf (sphereDiracBasisSmooth_mem_smooth idx i),
      sphereDirac_toSpinorH (sphereDiracBasisSmooth_mem_smooth idx),
      sphereDiracOnSmooth_smul_func hf (sphereDiracBasisSmooth_mem_smooth idx),
      add_sub_cancel_left, sphereDiracBasis_apply]
    rfl
  exact hT_eq

/-- Exact Lipschitz seminorm formula on `S²`:
`‖f‖₁ = ‖[D_{S²}, f]‖ = ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖` for `f ∈ C^∞(S², ℂ)`. -/
theorem lipSeminorm_sphereSpectralTriple {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) =
      ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖ := by
  have hmem : sphereOpOfContinuous f ∈ sphereSpectralTriple.denseSubspace :=
    (mem_sphereSmoothSubspace_iff _).mpr (by simpa using hf)
  rw [sphereSpectralTriple.lipSeminorm_of_mem hmem, commutatorCLM_sphereSpectralTriple hf,
    norm_smul, Complex.norm_I, one_mul, norm_sphereChirality_comp]

/-- Pointwise characterization of the operator norm bound for `matrixFuncSpinorOp M`. -/
theorem norm_matrixFuncSpinorOp_le_iff (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    {C : ℝ} (hC : 0 ≤ C) :
    ‖matrixFuncSpinorOp M‖ ≤ C ↔
      ∀ x : SphereSpace, (open scoped Matrix.Norms.L2Operator in ‖M x‖) ≤ C := by
  constructor
  · intro hle x
    rw [norm_matrixFuncSpinorOp_eq_iSup] at hle
    have hcont : Continuous fun y : SphereSpace ↦
        (open scoped Matrix.Norms.L2Operator in ‖M y‖) := by
      have heq : (fun y : SphereSpace ↦ (open scoped Matrix.Norms.L2Operator in ‖M y‖)) =
          fun y ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M y)‖ := by
        funext y
        open scoped Matrix.Norms.L2Operator in exact (Matrix.l2_opNorm_toEuclideanCLM (M y)).symm
      rw [heq]
      let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
        { toFun := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          map_add' := map_add _
          map_smul' := map_smul _ }
      exact ((LinearMap.continuous_of_finiteDimensional L).comp M.continuous).norm
    exact (le_ciSup (isCompact_range hcont).bddAbove x).trans hle
  · exact norm_matrixFuncSpinorOp_le M hC

/-- Pointwise operator-norm upper bound on `sphereOrbitalCommMat f x` via `lipSeminorm`. -/
theorem norm_sphereOrbitalCommMat_le_lipSeminorm {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x : SphereSpace) :
    (open scoped Matrix.Norms.L2Operator in ‖sphereOrbitalCommMat f x‖) ≤
      sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) := by
  rw [lipSeminorm_sphereSpectralTriple hf]
  exact (norm_matrixFuncSpinorOp_le_iff (sphereOrbitalCommMat f) (norm_nonneg _)).mp le_rfl x

end SpectralTripleConstruction

/-! ### 3. Geodesic Lipschitz Bound, Complex-Valued `L715` Example, and Weak-`*` Agreement -/

section GeodesicLipschitzAndWeakStar

/-- For any unit tangent vector `v ⊥ x` at `x ∈ S²`, the directional derivative of `f ∈ C^∞(S², ℂ)`
along `v` is bounded by the `L²`-operator norm of `sphereOrbitalCommMat f x`. -/
theorem norm_fderiv_le_norm_sphereOrbitalCommMat {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x : SphereSpace) {v : SphereAmbient}
    (hv_orth : ⟪(x : SphereAmbient), v⟫_ℝ = 0) (hv_norm : ‖v‖ = 1) :
    ‖fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) v‖ ≤
      (open scoped Matrix.Norms.L2Operator in ‖sphereOrbitalCommMat f x‖) := by
  let a : Fin 3 → ℝ :=
    ![(x : SphereAmbient) 1 * v 2 - (x : SphereAmbient) 2 * v 1,
      (x : SphereAmbient) 2 * v 0 - (x : SphereAmbient) 0 * v 2,
      (x : SphereAmbient) 0 * v 1 - (x : SphereAmbient) 1 * v 0]
  have hx_sq : (x : SphereAmbient) 0 ^ 2 + (x : SphereAmbient) 1 ^ 2 +
      (x : SphereAmbient) 2 ^ 2 = 1 := by
    have h1 : ‖(x : SphereAmbient)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  have hxv : (x : SphereAmbient) 0 * v 0 + (x : SphereAmbient) 1 * v 1 +
      (x : SphereAmbient) 2 * v 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hv_orth
    simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hv_orth
  have ha_dot : a ⬝ᵥ a = 1 := by
    simp only [a, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hlag :
        ((x : SphereAmbient) 1 * v 2 - (x : SphereAmbient) 2 * v 1) *
          ((x : SphereAmbient) 1 * v 2 - (x : SphereAmbient) 2 * v 1) +
        ((x : SphereAmbient) 2 * v 0 - (x : SphereAmbient) 0 * v 2) *
          ((x : SphereAmbient) 2 * v 0 - (x : SphereAmbient) 0 * v 2) +
        ((x : SphereAmbient) 0 * v 1 - (x : SphereAmbient) 1 * v 0) *
          ((x : SphereAmbient) 0 * v 1 - (x : SphereAmbient) 1 * v 0) =
        ((x : SphereAmbient) 0 ^ 2 + (x : SphereAmbient) 1 ^ 2 + (x : SphereAmbient) 2 ^ 2) *
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        ((x : SphereAmbient) 0 * v 0 + (x : SphereAmbient) 1 * v 1 +
          (x : SphereAmbient) 2 * v 2) ^ 2 := by ring
    rw [hlag, hx_sq, hv_sq, hxv]; norm_num
  have hv_eq : v = a 0 • sphereRotVec 1 2 x - a 1 • sphereRotVec 0 2 x +
      a 2 • sphereRotVec 0 1 x := by
    ext r
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a,
      sphereRotVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases r <;> simp
    · linear_combination -v 0 * hx_sq + (x : SphereAmbient) 0 * hxv
    · linear_combination -v 1 * hx_sq + (x : SphereAmbient) 1 * hxv
    · linear_combination -v 2 * hx_sq + (x : SphereAmbient) 2 * hxv
  have hderiv_eq : fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) v =
      (a 0 : ℂ) * sphereRotDeriv 1 2 f x - (a 1 : ℂ) * sphereRotDeriv 0 2 f x +
        (a 2 : ℂ) * sphereRotDeriv 0 1 f x := by
    rw [hv_eq, map_add, map_sub, map_smul, map_smul, map_smul,
      ← sphereRotDeriv_apply_of_mem 1 2 hf x, ← sphereRotDeriv_apply_of_mem 0 2 hf x,
      ← sphereRotDeriv_apply_of_mem 0 1 hf x, Complex.real_smul, Complex.real_smul,
      Complex.real_smul]
  let P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli a
  let M : Matrix (Fin 2) (Fin 2) ℂ := sphereOrbitalCommMat f x
  have hP_herm : Pᴴ = P := TauCeti.isHermitian_pauli a
  have hP_sq : P * P = 1 := by
    rw [TauCeti.pauli_mul_self, ha_dot, Complex.ofReal_one, one_smul]
  have htrace : (P * M) 0 0 + (P * M) 1 1 =
      (2 * Complex.I) * ((a 0 : ℂ) * sphereRotDeriv 1 2 f x -
        (a 1 : ℂ) * sphereRotDeriv 0 2 f x + (a 2 : ℂ) * sphereRotDeriv 0 1 f x) := by
    dsimp only [P, M]
    rw [sphereOrbitalCommMat_apply, pauliMat_01, pauliMat_02, pauliMat_12, pauliMat_zero,
      pauliMat_one, pauliMat_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.pauli_apply]
    ring
  have hP_norm (w : EuclideanSpace ℂ (Fin 2)) :
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w‖ = ‖w‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w)
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
      have hinner : ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w,
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w⟫_ℂ = ⟪w, w⟫_ℂ := by
        have hmul : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w).ofLp = P.mulVec w.ofLp := by
          funext i; simp [Matrix.mulVec, dotProduct]
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hmul,
          dotProduct_comm, dotProduct_comm w.ofLp]
        have hdot : star (P.mulVec w.ofLp) ⬝ᵥ P.mulVec w.ofLp =
            star w.ofLp ⬝ᵥ (Pᴴ * P).mulVec w.ofLp := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            Matrix.dotProduct_mulVec]
        rw [hdot, hP_herm, hP_sq, Matrix.one_mulVec]
      have h3 : ((‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P w‖ ^ 2 : ℝ) : ℂ) =
          ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; exact h1.symm.trans (hinner.trans h2)
      exact Complex.ofReal_injective h3
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hentry (i : Fin 2) :
      ‖(P * M) i i‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
    let ei : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i 1
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    have hval : (P * M) i i =
        ⟪ei, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P * M) ei⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, ei, Matrix.toEuclideanCLM_apply]
      fin_cases i <;> simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval]
    calc ‖⟪ei, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P * M) ei⟫_ℂ‖
      _ ≤ ‖ei‖ * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P * M) ei‖ :=
        norm_inner_le_norm _ _
      _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M ei)‖ := by
        rw [hei_norm, one_mul]
        congr 1; ext j
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec_mulVec]
      _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M ei‖ := hP_norm _
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ * ‖ei‖ :=
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm ei
      _ = (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
        rw [hei_norm, mul_one]
        open scoped Matrix.Norms.L2Operator in exact (Matrix.l2_opNorm_toEuclideanCLM M).symm
  have h2 : 2 * ‖fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) v‖ ≤
      2 * (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
    calc 2 * ‖fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) v‖
      _ = ‖(2 * Complex.I) * ((a 0 : ℂ) * sphereRotDeriv 1 2 f x -
            (a 1 : ℂ) * sphereRotDeriv 0 2 f x + (a 2 : ℂ) * sphereRotDeriv 0 1 f x)‖ := by
        rw [hderiv_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      _ = ‖(P * M) 0 0 + (P * M) 1 1‖ := by rw [htrace]
      _ ≤ ‖(P * M) 0 0‖ + ‖(P * M) 1 1‖ := norm_add_le _ _
      _ ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) +
          (open scoped Matrix.Norms.L2Operator in ‖M‖) := add_le_add (hentry 0) (hentry 1)
      _ = 2 * (open scoped Matrix.Norms.L2Operator in ‖M‖) := by ring
  linarith

/-- **Geodesic Lipschitz bound on `S²`**: for every smooth function `f ∈ C^∞(S², ℂ)` and all
`x, y ∈ S²`, `‖f x - f y‖ ≤ ‖[D_{S²}, f]‖ · d_{S²}(x, y)`. -/
theorem norm_sub_le_lipSeminorm_mul_sphericalDist {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x y : SphereSpace) :
    ‖f x - f y‖ ≤
      sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) * Metric.sphericalDist x y := by
  set L := sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f)
  have hL_nonneg : 0 ≤ L := sphereSpectralTriple.lipSeminorm_nonneg _
  by_cases hxy : x = y
  · subst hxy; simp [Metric.sphericalDist_self]
  set θ := Metric.sphericalDist x y
  have hθ_nonneg : 0 ≤ θ := Metric.sphericalDist_nonneg x y
  have hθ_le_pi : θ ≤ Real.pi := Metric.sphericalDist_le_pi x y
  have hcos : Real.cos θ = ⟪(x : SphereAmbient), (y : SphereAmbient)⟫_ℝ :=
    Metric.cos_sphericalDist x y
  have hx_norm : ‖(x : SphereAmbient)‖ = 1 := norm_eq_of_mem_sphere x
  have hy_norm : ‖(y : SphereAmbient)‖ = 1 := norm_eq_of_mem_sphere y
  have hu_ex : ∃ u : SphereAmbient, ⟪(x : SphereAmbient), u⟫_ℝ = 0 ∧ ‖u‖ = 1 ∧
      Real.cos θ • (x : SphereAmbient) + Real.sin θ • u = (y : SphereAmbient) := by
    by_cases hanti : y = -x
    · subst hanti
      have hθpi : θ = Real.pi := by
        simpa [θ, Metric.sphericalDist_self] using Metric.sphericalDist_neg_right x x
      have hfin : 2 ≤ Module.finrank ℝ (ℝ ∙ (x : SphereAmbient))ᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : SphereAmbient))
        have hspan : Module.finrank ℝ (ℝ ∙ (x : SphereAmbient)) ≤ 1 :=
          (finrank_span_le_card ({(x : SphereAmbient)} : Set SphereAmbient)).trans (by simp)
        have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
        rw [htot] at hsum
        omega
      have hne : (ℝ ∙ (x : SphereAmbient))ᗮ ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hfin; omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let u : SphereAmbient := (‖w‖⁻¹) • w
      refine ⟨u, ?_, ?_, ?_⟩
      · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem,
          mul_zero]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      · rw [hθpi, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]; rfl
    · have hθ_pos : 0 < θ :=
        lt_of_le_of_ne hθ_nonneg (Ne.symm (mt (Metric.sphericalDist_eq_zero_iff x y).mp hxy))
      have hθ_lt_pi : θ < Real.pi := by
        refine lt_of_le_of_ne hθ_le_pi fun hpi ↦ hanti ?_
        have hneg : Metric.sphericalDist x (-y) = 0 := by
          rw [Metric.sphericalDist_neg_right]
          change Real.pi - θ = 0; rw [hpi, sub_self]
        have heq := (Metric.sphericalDist_eq_zero_iff x (-y)).mp hneg
        simpa using congrArg Neg.neg heq.symm
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      let u : SphereAmbient :=
        (Real.sin θ)⁻¹ • ((y : SphereAmbient) - Real.cos θ • (x : SphereAmbient))
      refine ⟨u, ?_, ?_, ?_⟩
      · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hx_norm, one_pow, mul_one, ← hcos, sub_self, mul_zero]
      · have hsq : ‖(y : SphereAmbient) - Real.cos θ • (x : SphereAmbient)‖ ^ 2 =
            Real.sin θ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx_norm, hy_norm, mul_one,
            inner_smul_right, real_inner_comm, ← hcos]
          have hcs := Real.cos_sq_add_sin_sq θ
          nlinarith [sq_abs (Real.cos θ)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos)]
        have hnorm : ‖(y : SphereAmbient) - Real.cos θ • (x : SphereAmbient)‖ = Real.sin θ :=
          (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq
        rw [hnorm, inv_mul_cancel₀ hsin_pos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
  obtain ⟨u, hu_orth, hu_norm, hu_end⟩ := hu_ex
  let γ : ℝ → SphereAmbient := fun t ↦ Real.cos t • (x : SphereAmbient) + Real.sin t • u
  have hγ_norm (t : ℝ) : ‖γ t‖ = 1 := by
    have hsq : ‖γ t‖ ^ 2 = 1 ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hx_norm, hu_norm, mul_one, mul_one,
        inner_smul_left, inner_smul_right, hu_orth]
      simp only [Real.norm_eq_abs, sq_abs, mul_zero, RCLike.conj_to_real]
      linarith [Real.cos_sq_add_sin_sq t]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hγ_mem (t : ℝ) : γ t ∈ Metric.sphere (0 : SphereAmbient) 1 :=
    mem_sphere_zero_iff_norm.mpr (hγ_norm t)
  have hγ_deriv (t : ℝ) :
      HasDerivAt γ ((-Real.sin t) • (x : SphereAmbient) + Real.cos t • u) t :=
    ((Real.hasDerivAt_cos t).smul_const (x : SphereAmbient)).add
      ((Real.hasDerivAt_sin t).smul_const u)
  let v (t : ℝ) : SphereAmbient := (-Real.sin t) • (x : SphereAmbient) + Real.cos t • u
  have hv_orth (t : ℝ) : ⟪γ t, v t⟫_ℝ = 0 := by
    dsimp only [γ, v]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hx_norm, hu_norm, hu_orth, real_inner_comm (x : SphereAmbient) u, hu_orth]
    simp; ring
  have hv_norm (t : ℝ) : ‖v t‖ = 1 := by
    have hsq : ‖v t‖ ^ 2 = 1 ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hx_norm, hu_norm, mul_one, mul_one,
        inner_smul_left, inner_smul_right, hu_orth]
      simp only [Real.norm_eq_abs, abs_neg, sq_abs, mul_zero, RCLike.conj_to_real]
      linarith [Real.sin_sq_add_cos_sq t]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
    (isSmoothSphere_iff_contDiffOn_radialExt f).mp ((mem_sphereSmoothSubmodule_iff f).mp hf)
  have hcomp_deriv (t : ℝ) :
      HasDerivAt (fun s ↦ sphereRadialExt f (γ s))
        (fderiv ℝ (sphereRadialExt f) (γ t) (v t)) t := by
    have hne : γ t ∈ ({0}ᶜ : Set SphereAmbient) := by
      intro h0
      have h1 := hγ_norm t
      rw [Set.mem_singleton_iff.mp h0, norm_zero] at h1
      norm_num at h1
    have hdiff : DifferentiableAt ℝ (sphereRadialExt f) (γ t) :=
      (hcd.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      ‖deriv (fun s ↦ sphereRadialExt f (γ s)) t‖ ≤ L := fun t _ ↦ by
    rw [(hcomp_deriv t).deriv]
    exact (norm_fderiv_le_norm_sphereOrbitalCommMat hf ⟨γ t, hγ_mem t⟩ (hv_orth t)
      (hv_norm t)).trans (norm_sphereOrbitalCommMat_le_lipSeminorm hf ⟨γ t, hγ_mem t⟩)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ sphereRadialExt f (γ s))
    (fun t _ ↦ (hcomp_deriv t).differentiableAt) hbound (convex_Icc 0 θ)
    (Set.left_mem_Icc.mpr hθ_nonneg) (Set.right_mem_Icc.mpr hθ_nonneg)
  have h0 : sphereRadialExt f (γ 0) = f x := by
    have hγ0 : γ 0 = (x : SphereAmbient) := by simp [γ]
    rw [hγ0, sphereRadialExt_coe]
  have hθ_val : sphereRadialExt f (γ θ) = f y := by
    rw [show γ θ = (y : SphereAmbient) from hu_end, sphereRadialExt_coe]
  rw [h0, hθ_val, Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ_nonneg, norm_sub_rev] at hmvt
  exact hmvt

/-- The `L715` complex-valued smooth function `f(x) = x₀ + i x₁` on `S²`. It is `1`-Lipschitz
with respect to the round geodesic metric `Metric.sphericalDist`, yet has
`‖[D_{S²}, f]‖ = 2 > 1`. -/
def sphereComplexLipCounterexample : C(SphereSpace, ℂ) :=
  sphereCoord 0 + Complex.I • sphereCoord 1

theorem sphereComplexLipCounterexample_mem_smooth :
    sphereComplexLipCounterexample ∈ sphereSmoothSubmodule :=
  sphereSmoothSubmodule.add_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
    (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1))

/-- `f(x) = x₀ + i x₁` is `1`-Lipschitz for the geodesic distance `Metric.sphericalDist`. -/
theorem sphereComplexLipCounterexample_lipschitz (x y : SphereSpace) :
    ‖sphereComplexLipCounterexample x - sphereComplexLipCounterexample y‖ ≤
      Metric.sphericalDist x y := by
  have h1 : ‖sphereComplexLipCounterexample x - sphereComplexLipCounterexample y‖ ^ 2 ≤
      ‖(x : SphereAmbient) - (y : SphereAmbient)‖ ^ 2 := by
    have hval : sphereComplexLipCounterexample x - sphereComplexLipCounterexample y =
        (((x : SphereAmbient) 0 - (y : SphereAmbient) 0 : ℝ) : ℂ) +
        (((x : SphereAmbient) 1 - (y : SphereAmbient) 1 : ℝ) : ℂ) * Complex.I := by
      simp only [sphereComplexLipCounterexample, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        sphereCoord_apply, smul_eq_mul]
      push_cast; ring
    rw [hval, Complex.sq_norm, Complex.normSq_add_mul_I, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((x : SphereAmbient) 2 - (y : SphereAmbient) 2)]
  have h2 : ‖(x : SphereAmbient) - (y : SphereAmbient)‖ ^ 2 ≤ Metric.sphericalDist x y ^ 2 := by
    set θ := Metric.sphericalDist x y
    have hx : ‖(x : SphereAmbient)‖ = 1 := norm_eq_of_mem_sphere x
    have hy : ‖(y : SphereAmbient)‖ = 1 := norm_eq_of_mem_sphere y
    rw [norm_sub_sq_real, hx, hy, ← Metric.cos_sphericalDist x y]
    have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (Metric.sphericalDist_nonneg x y)).mp (h1.trans h2)

/-- **`L715` complex-valued counterexample**: `‖[D_{S²}, x₀ + i x₁]‖ = 2`, strictly larger than
its geodesic Lipschitz constant `1`. -/
theorem lipSeminorm_sphereComplexLipCounterexample :
    sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous sphereComplexLipCounterexample) = 2 := by
  rw [lipSeminorm_sphereSpectralTriple sphereComplexLipCounterexample_mem_smooth]
  have hmat (x : SphereSpace) :
      sphereOrbitalCommMat sphereComplexLipCounterexample x =
        !![-(((x : SphereAmbient) 0 : ℂ) + Complex.I * ((x : SphereAmbient) 1 : ℂ)),
           (2 : ℂ) * ((x : SphereAmbient) 2 : ℂ);
           0,
           ((x : SphereAmbient) 0 : ℂ) + Complex.I * ((x : SphereAmbient) 1 : ℂ)] := by
    have hd (a b : Fin 3) :
        sphereRotDeriv a b sphereComplexLipCounterexample =
          sphereRotDeriv a b (sphereCoord 0) + Complex.I • sphereRotDeriv a b (sphereCoord 1) := by
      rw [sphereComplexLipCounterexample,
        sphereRotDeriv_add a b (sphereCoord_mem_sphereSmoothSubmodule 0)
          (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)),
        sphereRotDeriv_smul a b Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)]
    have h01 : sphereRotDeriv 0 1 sphereComplexLipCounterexample x =
        -((x : SphereAmbient) 1 : ℂ) + Complex.I * ((x : SphereAmbient) 0 : ℂ) := by
      rw [hd 0 1]; simp [sphereRotDeriv_coord, sphereCoord_apply]
    have h02 : sphereRotDeriv 0 2 sphereComplexLipCounterexample x =
        -((x : SphereAmbient) 2 : ℂ) := by
      rw [hd 0 2]; simp [sphereRotDeriv_coord, sphereCoord_apply]
    have h12 : sphereRotDeriv 1 2 sphereComplexLipCounterexample x =
        -(Complex.I * ((x : SphereAmbient) 2 : ℂ)) := by
      rw [hd 1 2]; simp [sphereRotDeriv_coord, sphereCoord_apply]
    rw [sphereOrbitalCommMat_apply, h01, h02, h12, pauliMat_01, pauliMat_02, pauliMat_12,
      pauliMat_zero, pauliMat_one, pauliMat_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    · ring_nf; simp only [Complex.I_sq]; ring
    · ring_nf; simp only [Complex.I_sq]; ring
    · ring
    · ring_nf; simp only [Complex.I_sq]; ring
  refine le_antisymm ?_ ?_
  · rw [norm_matrixFuncSpinorOp_le_iff _ (by norm_num)]
    intro x
    open scoped Matrix.Norms.L2Operator in rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (sphereOrbitalCommMat sphereComplexLipCounterexample x) v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [hmat x, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      set z : ℂ := ((x : SphereAmbient) 0 : ℂ) + Complex.I * ((x : SphereAmbient) 1 : ℂ)
      set r : ℝ := ‖z‖
      set w : ℝ := |(x : SphereAmbient) 2|
      have hrw : r ^ 2 + w ^ 2 = 1 := by
        have h1 : ‖(x : SphereAmbient)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        have hrz : r ^ 2 = (x : SphereAmbient) 0 ^ 2 + (x : SphereAmbient) 1 ^ 2 := by
          dsimp only [r, z]
          rw [show ((x : SphereAmbient) 0 : ℂ) + Complex.I * ((x : SphereAmbient) 1 : ℂ) =
              ((x : SphereAmbient) 0 : ℂ) + ((x : SphereAmbient) 1 : ℂ) * Complex.I by ring,
            Complex.sq_norm, Complex.normSq_add_mul_I]
        simp only [Real.norm_eq_abs, sq_abs] at h1
        dsimp only [w]; rw [sq_abs, hrz]; exact h1
      have hc0 : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            !![-z, (2 : ℂ) * ((x : SphereAmbient) 2 : ℂ); 0, z] v) 0‖ ≤
            r * ‖v 0‖ + 2 * w * ‖v 1‖ := by
        simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul]
        calc ‖-(z * v 0) + (2 : ℂ) * ((x : SphereAmbient) 2 : ℂ) * v 1‖
          _ ≤ ‖-(z * v 0)‖ + ‖(2 : ℂ) * ((x : SphereAmbient) 2 : ℂ) * v 1‖ := norm_add_le _ _
          _ = r * ‖v 0‖ + 2 * w * ‖v 1‖ := by
            simp [r, w, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hc1 : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            !![-z, (2 : ℂ) * ((x : SphereAmbient) 2 : ℂ); 0, z] v) 1‖ = r * ‖v 1‖ := by
        simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, norm_mul, r]
      have hsq0 : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            !![-z, (2 : ℂ) * ((x : SphereAmbient) 2 : ℂ); 0, z] v) 0‖ ^ 2 ≤
            (r * ‖v 0‖ + 2 * w * ‖v 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc0 2
      rw [hc1]
      nlinarith [sq_nonneg (2 * w * ‖v 0‖ - r * ‖v 1‖), sq_nonneg (r * ‖v 0‖),
        sq_nonneg (r * ‖v 1‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · let xN : SphereSpace := ⟨EuclideanSpace.single 2 1, by simp⟩
    have hle := (norm_matrixFuncSpinorOp_le_iff
      (sphereOrbitalCommMat sphereComplexLipCounterexample) (norm_nonneg _)).mp le_rfl xN
    refine le_trans ?_ hle
    open scoped Matrix.Norms.L2Operator in rw [← Matrix.l2_opNorm_toEuclideanCLM]
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he1 : ‖e1‖ = 1 := by simp [e1]
    have happly := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (sphereOrbitalCommMat sphereComplexLipCounterexample xN)).le_opNorm e1
    rw [he1, mul_one] at happly
    refine le_trans ?_ happly
    have hval : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (sphereOrbitalCommMat sphereComplexLipCounterexample xN) e1‖ ^ 2 = 2 ^ 2 := by
      rw [hmat xN, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [xN, e1]
    exact ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hval).symm.le

/-- The round two-sphere spectral triple's Connes metric is finite, separates states, and induces
the weak-`*` topology on `sphereOpSys.stateSpace` (`AgreesWithWeakStar`). -/
theorem sphereSpectralTriple_agreesWithWeakStar : sphereSpectralTriple.AgreesWithWeakStar := by
  let x₀ : SphereSpace := ⟨EuclideanSpace.single 0 1, by simp⟩
  let B₀ : Set C(SphereSpace, ℂ) :=
    { g : C(SphereSpace, ℂ) | ∃ f ∈ sphereSmoothSubmodule,
      ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖ ≤ 1 ∧
      g = f - (f x₀) • (1 : C(SphereSpace, ℂ)) }
  have hB₀_val : ∀ g ∈ B₀, ∀ x : SphereSpace, g x ∈ Metric.closedBall (0 : ℂ) Real.pi := by
    rintro g ⟨f, hf, hder, rfl⟩ x
    simp only [Metric.mem_closedBall, dist_zero_right, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    calc ‖f x - f x₀‖
      _ ≤ sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) *
            Metric.sphericalDist x x₀ := norm_sub_le_lipSeminorm_mul_sphericalDist hf x x₀
      _ = ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖ * Metric.sphericalDist x x₀ := by
        rw [lipSeminorm_sphereSpectralTriple hf]
      _ ≤ 1 * Metric.sphericalDist x x₀ :=
        mul_le_mul_of_nonneg_right hder (Metric.sphericalDist_nonneg x x₀)
      _ ≤ Real.pi := by rw [one_mul]; exact Metric.sphericalDist_le_pi x x₀
  let K₀ : Set (BoundedContinuousFunction SphereSpace ℂ) :=
    BoundedContinuousFunction.mkOfCompact '' B₀
  have hK₀_compact : IsCompact (closure K₀) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) Real.pi)
      (isCompact_closedBall 0 Real.pi) K₀
      (fun _ x ⟨g, hg, hgx⟩ ↦ hgx ▸ hB₀_val g hg x) ?_
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hcont_d : Continuous fun y : SphereSpace ↦ Metric.sphericalDist x y :=
      Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id)
    have hnhds := Metric.continuousAt_iff.mp (hcont_d.continuousAt (x := x)) ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := hnhds
    refine ⟨δ, hδ, ?_⟩
    rintro y hy ⟨_, g, ⟨f, hf, hder, rfl⟩, rfl⟩
    rw [dist_eq_norm]
    change ‖(f x - f x₀ * 1) - (f y - f x₀ * 1)‖ < ε
    rw [show (f x - f x₀ * 1) - (f y - f x₀ * 1) = f x - f y by ring]
    have hdlt : Metric.sphericalDist x y < ε := by
      have h := hδ_lt hy
      rwa [Metric.sphericalDist_self, Real.dist_eq, sub_zero,
        abs_of_nonneg (Metric.sphericalDist_nonneg x y)] at h
    calc ‖f x - f y‖
      _ ≤ sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) *
            Metric.sphericalDist x y := norm_sub_le_lipSeminorm_mul_sphericalDist hf x y
      _ = ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖ * Metric.sphericalDist x y := by
        rw [lipSeminorm_sphereSpectralTriple hf]
      _ ≤ 1 * Metric.sphericalDist x y :=
        mul_le_mul_of_nonneg_right hder (Metric.sphericalDist_nonneg x y)
      _ < ε := by simpa using hdlt
  let eIso := (ContinuousMap.linearIsometryBoundedOfCompact SphereSpace ℂ ℂ).symm
  let eBCF : BoundedContinuousFunction SphereSpace ℂ →L[ℂ] sphereOpSys :=
    (sphereOpOfContinuous.comp eIso.toLinearMap).mkContinuous 1 fun g ↦ by
      change ‖sphereOpOfContinuous (eIso g)‖ ≤ 1 * ‖g‖
      rw [norm_sphereOpOfContinuous, one_mul, eIso.norm_map]
  let B₁ : Set sphereOpSys := sphereOpOfContinuous '' B₀
  have hB₁_tb : TotallyBounded B₁ := by
    have hB₁_eq : B₁ = eBCF '' K₀ := by
      ext x; simp only [B₁, K₀, Set.mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨BoundedContinuousFunction.mkOfCompact g, ⟨g, hg, rfl⟩, ?_⟩
        change sphereOpOfContinuous (eIso (BoundedContinuousFunction.mkOfCompact g)) =
          sphereOpOfContinuous g
        congr 1
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, rfl⟩
    rw [hB₁_eq]
    exact (hK₀_compact.image eBCF.continuous).totallyBounded.subset (Set.image_mono subset_closure)
  refine sphereSpectralTriple.agreesWithWeakStar_of_totallyBounded hB₁_tb fun x hx ↦ ?_
  let x_op : sphereOpSys := x.1
  let f : C(SphereSpace, ℂ) := continuousOfSphereOp x_op
  have hf : f ∈ sphereSmoothSubmodule := (mem_sphereSmoothSubspace_iff x_op).mp x.2
  have hder : ‖matrixFuncSpinorOp (sphereOrbitalCommMat f)‖ ≤ 1 := by
    have hxeq : (sphereOpOfContinuous f : sphereOpSys) = x_op :=
      sphereOpOfContinuous_continuousOfSphereOp x_op
    rwa [← lipSeminorm_sphereSpectralTriple hf, hxeq]
  let g : C(SphereSpace, ℂ) := f - (f x₀) • (1 : C(SphereSpace, ℂ))
  refine ⟨sphereOpOfContinuous g, ⟨g, ⟨f, hf, hder, rfl⟩, rfl⟩, f x₀, ?_⟩
  change x_op = sphereOpOfContinuous g + (f x₀) • (1 : sphereOpSys)
  dsimp only [g]
  rw [map_sub, map_smul, sphereOpOfContinuous_one, sphereOpOfContinuous_continuousOfSphereOp,
    sub_add_cancel]

end GeodesicLipschitzAndWeakStar

end

end Papers.arxiv_2005_08544
