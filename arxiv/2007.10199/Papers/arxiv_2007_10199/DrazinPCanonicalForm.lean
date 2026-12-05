module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2007_10199.MatrixPCanonicalForm
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Projection

/-!
# $\mathcal{P}$-Canonical Forms and Drazin Inverses

This module formalizes Section 4 (Part 1: operators $\theta, \theta_\Psi, \theta_0,
\widetilde{\theta}, \widetilde{\theta}_\Psi, \widetilde{\theta}_0$, Theorem 4.1, Remarks
4.2–4.3, Theorem 4.4, and Theorem 4.5) of Mohammed Mouçouf,
*$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`), under standard Lean
axioms.

## Main results

* **Sequence and matrix operators**: `thetaAlgEquiv`, `thetaPsiLinearMap`, `thetaZeroBase`,
  `thetaMatrixAlgEquiv`, `geomMatrixToSeq`, `thetaMatrixSeq`, `seqThetaGeomAlgEquiv`,
  `seqThetaPsiLinearMap`, `seqThetaZeroLinearMap`, `matrixThetaPsiLinearMap`,
  `matrixThetaZeroLinearMap`, `matrixThetaPsiLinearMap_pCf`,
  `matrixThetaZeroLinearMap_matrixPowerSeq`.
* **Theorem 4.1**: `sum_binomSeq_mul_dualBinomSeq`, `matrixPowerSeq_mul_thetaZeroMatrix`,
  `isDrazinInverseOf_matrixPowerSeq_thetaZeroMatrix_add`,
  `drazinPowerSeq_eq_thetaZeroMatrix_add`,
  `drazinPowerSeq_eq_thetaZeroMatrix_add_of_charpoly`,
  `drazinPowerSeq_eq_matrixThetaZeroLinearMap_add`.
* **Remarks 4.2 and 4.3**: `splits_charpoly_map_algebraicClosure_fractionRing`,
  `drazinPowerSeq_map_algebraicClosure_fractionRing`, `drazinInverse_eq_thetaZeroMatrix_one`,
  `drazinInverse_eq_sum_spectralProj`.
* **Theorem 4.4**: `binomPoly`, `exists_poly_of_mem_binomSubspace`,
  `existsUnique_poly_of_mem_binomSubspace`, `poly_eval_mem_binomSubalgebra`,
  `chiAlgEquiv_eq_poly_eval_neg`, `seqThetaGeomAlgEquiv_eq_poly_eval_neg`,
  `seqThetaZeroLinearMap_eq_poly_eval_neg`, `exists_matrixPCf_repr_of_basis`,
  `drazinPowerSeq_sub_deltaZero_of_poly_repr`, `drazinPowerSeq_sub_deltaZero_of_poly_basis_repr`.
* **Theorem 4.5**: `gammaSeq_pow_eq_sum_stirlingSecond_binomSeq`, `gammaPowBasis`,
  `gammaPowBasis_mem_binomSubspace`, `drazinPowerSeq_sub_deltaZero_of_gammaPow_repr`.
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

/-! ### Module structure on $F_{\mathcal{S}^*}[\mathcal{T}]$ over $F_{\mathcal{S}^*}$ -/

section GeomBinomModule

/-- Canonical $F_{\mathcal{S}^*}$-algebra structure on $F_{\mathcal{S}^*}[\mathcal{T}]$ induced
by the inclusion $F_{\mathcal{S}^*} \subseteq F_{\mathcal{S}^*}[\mathcal{T}]$. -/
scoped instance instAlgebraGeomSubalgebraGeomBinomSubalgebra (F : Type*) [CommSemiring F] :
    Algebra (geomSubalgebra F) (geomBinomSubalgebra F) :=
  (Subalgebra.inclusion (show geomSubalgebra F ≤ geomBinomSubalgebra F by
    rw [geomBinomSubalgebra_def]; exact le_sup_left)).toRingHom.toAlgebra

/-- The scalar tower $F \subseteq F_{\mathcal{S}^*} \subseteq F_{\mathcal{S}^*}[\mathcal{T}]$. -/
scoped instance instIsScalarTowerGeomSubalgebraGeomBinomSubalgebra (F : Type*) [CommSemiring F] :
    IsScalarTower F (geomSubalgebra F) (geomBinomSubalgebra F) :=
  IsScalarTower.of_algebraMap_eq' rfl

@[simp]
theorem geomSubalgebra_smul_geomBinomSubalgebra_val {F : Type*} [CommSemiring F]
    (g : geomSubalgebra F) (x : geomBinomSubalgebra F) :
    ((g • x : geomBinomSubalgebra F) : ℕ → F) = (g : ℕ → F) * (x : ℕ → F) := by rfl

end GeomBinomModule

/-! ### Operators $\theta$, $\theta_\Psi$, $\theta_0$, $\widetilde{\theta}$,
$\widetilde{\theta}_\Psi$, and $\widetilde{\theta}_0$ -/

section ThetaOperators

variable {F n : Type*}

private noncomputable def involAlgEquivOfBasis {F A ι : Type*} [Field F] [Ring A] [Algebra F A]
    (b : Module.Basis ι F A) (f : A →ₗ[F] A) (hinv : ∀ i, f (f (b i)) = b i)
    (hone : f 1 = 1) (hmul : ∀ i j, f (b i * b j) = f (b i) * f (b j)) : A ≃ₐ[F] A where
  toFun := f
  invFun := f
  left_inv x := LinearMap.congr_fun (b.ext (f₁ := f ∘ₗ f) (f₂ := LinearMap.id) hinv) x
  right_inv x := LinearMap.congr_fun (b.ext (f₁ := f ∘ₗ f) (f₂ := LinearMap.id) hinv) x
  map_mul' x y :=
    LinearMap.congr_fun (b.ext (f₁ := f ∘ₗ LinearMap.mulLeft F x)
      (f₂ := LinearMap.mulLeft F (f x) ∘ₗ f) fun j ↦
        LinearMap.congr_fun (b.ext (f₁ := f ∘ₗ LinearMap.mulRight F (b j))
          (f₂ := LinearMap.mulRight F (f (b j)) ∘ₗ f) fun i ↦ hmul i j) x) y
  map_add' := f.map_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, ← Algebra.algebraMap_eq_smul_one]

/-- Every Kronecker delta sequence $\pmb{0}_i$ lies in $F_{\mathcal{S}^\circ}$. -/
theorem deltaSeq_mem_nonGeomSubspace (F : Type*) [CommSemiring F] (i : ℕ) :
    deltaSeq F i ∈ nonGeomSubspace F := by
  rw [nonGeomSubspace_def]; exact Submodule.subset_span (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩)

/-- Every Kronecker delta sequence $\pmb{0}_i$ lies in $F_{\mathcal{S}}$. -/
theorem deltaSeq_mem_totalBaseSubspace (F : Type*) [CommSemiring F] (i : ℕ) :
    deltaSeq F i ∈ totalBaseSubspace F := by
  rw [← nonGeomSubspace_sup_geomSubspace]
  exact Submodule.mem_sup_left (deltaSeq_mem_nonGeomSubspace F i)

/-- Every nonzero geometric sequence $\pmb{a}$ lies in $F_{\mathcal{S}}$. -/
theorem geomSeq_mem_totalBaseSubspace (F : Type*) [CommSemiring F] [Nontrivial F] (a : Fˣ) :
    geomSeq (a : F) ∈ totalBaseSubspace F := by
  rw [totalBaseSubspace_def]
  exact Submodule.subset_span
    (mem_basisSeqSet_iff.mpr (Or.inl (mem_nonzeroGeomSet_iff.mpr ⟨a, a.ne_zero, rfl⟩)))

private noncomputable def thetaLinearMap (F : Type*) [Field F] :
    geomSubalgebra F →ₗ[F] geomSubalgebra F :=
  (geomSubalgebra_basis F).constr F fun a ↦ geomSubalgebra_basis F a⁻¹

/-- The involutory $F$-algebra automorphism $\theta : F_{\mathcal{S}^*} \to F_{\mathcal{S}^*}$
sending each geometric basis sequence $\pmb{\lambda}$ to $\pmb{\lambda}^{-1}$. -/
noncomputable def thetaAlgEquiv (F : Type*) [Field F] :
    geomSubalgebra F ≃ₐ[F] geomSubalgebra F :=
  involAlgEquivOfBasis (geomSubalgebra_basis F) (thetaLinearMap F)
    (fun a ↦ by simp [thetaLinearMap])
    (by
      have h1 : (1 : geomSubalgebra F) = geomSubalgebra_basis F 1 := Subtype.ext (by simp)
      rw [h1]; simp [thetaLinearMap])
    (fun a b ↦ by
      have hab : geomSubalgebra_basis F a * geomSubalgebra_basis F b =
          geomSubalgebra_basis F (a * b) := Subtype.ext (by simp [geomSeq_mul])
      have hinv : geomSubalgebra_basis F a⁻¹ * geomSubalgebra_basis F b⁻¹ =
          geomSubalgebra_basis F (a * b)⁻¹ := by
        rw [mul_inv]; exact Subtype.ext (by simp [geomSeq_mul])
      simp [thetaLinearMap, hab, hinv])

@[simp]
theorem thetaAlgEquiv_geomSubalgebra_basis (F : Type*) [Field F] (a : Fˣ) :
    thetaAlgEquiv F (geomSubalgebra_basis F a) = geomSubalgebra_basis F a⁻¹ := by
  change thetaLinearMap F (geomSubalgebra_basis F a) = _; simp [thetaLinearMap]

theorem thetaAlgEquiv_geomSeq (F : Type*) [Field F] (a : Fˣ) :
    (thetaAlgEquiv F (geomSubalgebra_basis F a) : ℕ → F) = geomSeq (a : F)⁻¹ := by
  rw [thetaAlgEquiv_geomSubalgebra_basis, geomSubalgebra_basis_apply, Units.val_inv_eq_inv_val]

/-- The $F$-algebra automorphism $\theta$ is an involution ($\theta \circ \theta = \mathrm{id}$). -/
theorem thetaAlgEquiv_involutive (F : Type*) [Field F] :
    Function.Involutive (thetaAlgEquiv F) := fun x ↦ (thetaAlgEquiv F).left_inv x

@[simp]
theorem thetaAlgEquiv_symm (F : Type*) [Field F] :
    (thetaAlgEquiv F).symm = thetaAlgEquiv F := by ext x; rfl

private noncomputable def totalBaseNonGeomPart (F : Type*) [Field F] :
    totalBaseSubspace F →ₗ[F] nonGeomSubspace F :=
  (Submodule.comapSubtypeEquivOfLe (show nonGeomSubspace F ≤ totalBaseSubspace F by
    rw [← nonGeomSubspace_sup_geomSubspace]; exact le_sup_left)).toLinearMap
    ∘ₗ Submodule.projectionOnto _ _ (isCompl_nonGeomSubspace_geomSubspace F)

private noncomputable def totalBaseGeomPart (F : Type*) [Field F] :
    totalBaseSubspace F →ₗ[F] geomSubalgebra F :=
  (LinearEquiv.ofEq _ _ (geomSubalgebra_toSubmodule_eq F).symm).toLinearMap
    ∘ₗ (Submodule.comapSubtypeEquivOfLe (show geomSubspace F ≤ totalBaseSubspace F by
      rw [← nonGeomSubspace_sup_geomSubspace]; exact le_sup_right)).toLinearMap
    ∘ₗ Submodule.projectionOnto _ _ (isCompl_nonGeomSubspace_geomSubspace F).symm

private lemma totalBase_decomp_unique (F : Type*) [Field F] {u : totalBaseSubspace F}
    {v : nonGeomSubspace F} {w : geomSubalgebra F}
    (h : (u : ℕ → F) = (v : ℕ → F) + (w : ℕ → F)) :
    totalBaseNonGeomPart F u = v ∧ totalBaseGeomPart F u = w := by
  have hsum : (totalBaseNonGeomPart F u : ℕ → F) + (totalBaseGeomPart F u : ℕ → F) = u :=
    congr_arg Subtype.val
      (Submodule.projection_add_projection_eq_self (isCompl_nonGeomSubspace_geomSubspace F) u)
  have hsub : (totalBaseNonGeomPart F u : ℕ → F) - (v : ℕ → F) =
      (w : ℕ → F) - (totalBaseGeomPart F u : ℕ → F) :=
    sub_eq_iff_eq_add.mpr (by
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm (w : ℕ → F), hsum.trans h])
  have h0 : (totalBaseNonGeomPart F u : ℕ → F) - (v : ℕ → F) = 0 :=
    Submodule.disjoint_def.mp (disjoint_nonGeomSubspace_geomSubspace F) _
      (Submodule.sub_mem _ (totalBaseNonGeomPart F u).2 v.2)
      (hsub ▸ by rw [← geomSubalgebra_toSubmodule_eq]
                 exact Submodule.sub_mem _ w.2 (totalBaseGeomPart F u).2)
  exact ⟨Subtype.ext (sub_eq_zero.mp h0), Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm⟩

/-- The direct-sum endomorphism $\theta_\Psi = \Psi \oplus \theta : F_{\mathcal{S}} \to
F_{\mathcal{S}}$ for any $F$-endomorphism $\Psi$ of $F_{\mathcal{S}^\circ}$. -/
noncomputable def thetaPsiLinearMap (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) : Module.End F (totalBaseSubspace F) :=
  (Submodule.inclusion (show nonGeomSubspace F ≤ totalBaseSubspace F by
    rw [← nonGeomSubspace_sup_geomSubspace]; exact le_sup_left)) ∘ₗ Ψ ∘ₗ totalBaseNonGeomPart F
  + (Submodule.inclusion (show (geomSubalgebra F).toSubmodule ≤ totalBaseSubspace F by
      rw [geomSubalgebra_toSubmodule_eq, ← nonGeomSubspace_sup_geomSubspace]; exact le_sup_right))
    ∘ₗ (thetaAlgEquiv F).toLinearMap ∘ₗ totalBaseGeomPart F

/-- Action of $\theta_\Psi$ on a decomposed element $u = v + w$ with $v \in F_{\mathcal{S}^\circ}$
and $w \in F_{\mathcal{S}^*}$. -/
theorem thetaPsiLinearMap_eq_of_decomp (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) {u : totalBaseSubspace F}
    {v : nonGeomSubspace F} {w : geomSubalgebra F}
    (h : (u : ℕ → F) = (v : ℕ → F) + (w : ℕ → F)) :
    (thetaPsiLinearMap F Ψ u : ℕ → F) = (Ψ v : ℕ → F) + (thetaAlgEquiv F w : ℕ → F) := by
  obtain ⟨hv, hw⟩ := totalBase_decomp_unique F h
  simp only [thetaPsiLinearMap, LinearMap.add_apply, LinearMap.comp_apply,
    Submodule.coe_add, Submodule.coe_inclusion, hv, hw, AlgEquiv.toLinearMap_apply]

/-- On Kronecker delta sequences, $\theta_\Psi(\pmb{0}_i) = \Psi(\pmb{0}_i)$. -/
theorem thetaPsiLinearMap_deltaSeq (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) (i : ℕ) :
    (thetaPsiLinearMap F Ψ ⟨deltaSeq F i, deltaSeq_mem_totalBaseSubspace F i⟩ : ℕ → F) =
      (Ψ ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩ : ℕ → F) := by
  simpa using thetaPsiLinearMap_eq_of_decomp F Ψ
    (u := ⟨deltaSeq F i, deltaSeq_mem_totalBaseSubspace F i⟩)
    (v := ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩) (w := 0) (by simp)

/-- On nonzero geometric sequences, $\theta_\Psi(\pmb{\lambda}) = \pmb{\lambda}^{-1}$. -/
theorem thetaPsiLinearMap_geomSeq (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) (a : Fˣ) :
    (thetaPsiLinearMap F Ψ ⟨geomSeq (a : F), geomSeq_mem_totalBaseSubspace F a⟩ : ℕ → F) =
      geomSeq (a : F)⁻¹ := by
  simpa using thetaPsiLinearMap_eq_of_decomp F Ψ
    (u := ⟨geomSeq (a : F), geomSeq_mem_totalBaseSubspace F a⟩)
    (v := 0) (w := geomSubalgebra_basis F a) (by simp)

/-- If $\Psi$ is involutive on $F_{\mathcal{S}^\circ}$, then $\theta_\Psi = \Psi \oplus \theta$
is involutive on $F_{\mathcal{S}}$. -/
theorem thetaPsiLinearMap_involutive (F : Type*) [Field F]
    {Ψ : Module.End F (nonGeomSubspace F)} (hΨ : Function.Involutive Ψ) :
    Function.Involutive (thetaPsiLinearMap F Ψ) := fun u ↦ Subtype.ext <| by
  have hsum : (totalBaseNonGeomPart F u : ℕ → F) + (totalBaseGeomPart F u : ℕ → F) = u :=
    congr_arg Subtype.val
      (Submodule.projection_add_projection_eq_self (isCompl_nonGeomSubspace_geomSubspace F) u)
  rw [thetaPsiLinearMap_eq_of_decomp F Ψ (thetaPsiLinearMap_eq_of_decomp F Ψ hsum.symm), hΨ,
    thetaAlgEquiv_involutive F, hsum]

/-- Action of $\theta_\Psi$ on the product $\pmb{\lambda} \pmb{0}_i = \lambda^i \pmb{0}_i$:
$\theta_\Psi(\pmb{\lambda}\pmb{0}_i) = \lambda^i \Psi(\pmb{0}_i)$. -/
theorem thetaPsiLinearMap_geomSeq_mul_deltaSeq (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) (a : Fˣ) (i : ℕ) :
    (thetaPsiLinearMap F Ψ ⟨geomSeq (a : F) * deltaSeq F i, by
      rw [mul_comm, deltaSeq_mul_geomSeq]
      exact Submodule.smul_mem _ _ (deltaSeq_mem_totalBaseSubspace F i)⟩ : ℕ → F) =
      ((a : F) ^ i) • (Ψ ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩ : ℕ → F) := by
  have heq : (⟨geomSeq (a : F) * deltaSeq F i, by
      rw [mul_comm, deltaSeq_mul_geomSeq]
      exact Submodule.smul_mem _ _ (deltaSeq_mem_totalBaseSubspace F i)⟩ : totalBaseSubspace F) =
      ((a : F) ^ i) • ⟨deltaSeq F i, deltaSeq_mem_totalBaseSubspace F i⟩ :=
    Subtype.ext (by
      change geomSeq (a : F) * deltaSeq F i = ((a : F) ^ i) • deltaSeq F i
      rw [mul_comm, deltaSeq_mul_geomSeq])
  rw [heq, map_smul, SetLike.val_smul, thetaPsiLinearMap_deltaSeq]

/-- Product of images $\theta_\Psi(\pmb{\lambda}) \theta_\Psi(\pmb{0}_i) =
\pmb{\lambda}^{-1} \Psi(\pmb{0}_i)$. -/
theorem thetaPsiLinearMap_geomSeq_mul_thetaPsiLinearMap_deltaSeq (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) (a : Fˣ) (i : ℕ) :
    (thetaPsiLinearMap F Ψ ⟨geomSeq (a : F), geomSeq_mem_totalBaseSubspace F a⟩ : ℕ → F) *
        (thetaPsiLinearMap F Ψ ⟨deltaSeq F i, deltaSeq_mem_totalBaseSubspace F i⟩ : ℕ → F) =
      geomSeq (a : F)⁻¹ * (Ψ ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩ : ℕ → F) := by
  rw [thetaPsiLinearMap_geomSeq, thetaPsiLinearMap_deltaSeq]

/-- Explicit counterexample showing $\theta_{\mathrm{id}}$ is not an algebra homomorphism: for any
$a \in F^\times$ with $a^2 \ne 1$, $\theta_{\mathrm{id}}(\pmb{a}\pmb{0}_1) \ne
\theta_{\mathrm{id}}(\pmb{a})\theta_{\mathrm{id}}(\pmb{0}_1)$. -/
theorem thetaPsiLinearMap_id_not_mul_preserving (F : Type*) [Field F] (a : Fˣ)
    (ha : (a : F) ^ 2 ≠ 1) :
    (thetaPsiLinearMap F LinearMap.id ⟨geomSeq (a : F) * deltaSeq F 1, by
      rw [mul_comm, deltaSeq_mul_geomSeq]
      exact Submodule.smul_mem _ _ (deltaSeq_mem_totalBaseSubspace F 1)⟩ : ℕ → F) ≠
    (thetaPsiLinearMap F LinearMap.id ⟨geomSeq (a : F), geomSeq_mem_totalBaseSubspace F a⟩ :
        ℕ → F) *
      (thetaPsiLinearMap F LinearMap.id ⟨deltaSeq F 1, deltaSeq_mem_totalBaseSubspace F 1⟩ :
        ℕ → F) := by
  rw [thetaPsiLinearMap_geomSeq_mul_deltaSeq,
    thetaPsiLinearMap_geomSeq_mul_thetaPsiLinearMap_deltaSeq]
  intro h
  have h1 := congrFun h 1
  simp only [LinearMap.id_apply, Pi.smul_apply, Pi.mul_apply, geomSeq_apply, deltaSeq_apply,
    ↓reduceIte, smul_eq_mul, mul_one, pow_one] at h1
  exact ha (by rw [sq, congrArg ((a : F) * ·) h1, mul_inv_cancel₀ a.ne_zero])

/-- Explicit counterexample valid for every $a \in F^\times$ with $a \ne 1$: there exists an
$F$-endomorphism $\Psi$ of $F_{\mathcal{S}^\circ}$ such that
$\theta_\Psi(\pmb{a}\pmb{0}_0) \ne \theta_\Psi(\pmb{a})\theta_\Psi(\pmb{0}_0)$. -/
theorem exists_end_thetaPsiLinearMap_not_mul_preserving (F : Type*) [Field F] (a : Fˣ)
    (ha : (a : F) ≠ 1) :
    ∃ Ψ : Module.End F (nonGeomSubspace F),
      (thetaPsiLinearMap F Ψ ⟨geomSeq (a : F) * deltaSeq F 0, by
        rw [mul_comm, deltaSeq_mul_geomSeq]
        exact Submodule.smul_mem _ _ (deltaSeq_mem_totalBaseSubspace F 0)⟩ : ℕ → F) ≠
      (thetaPsiLinearMap F Ψ ⟨geomSeq (a : F), geomSeq_mem_totalBaseSubspace F a⟩ : ℕ → F) *
        (thetaPsiLinearMap F Ψ ⟨deltaSeq F 0, deltaSeq_mem_totalBaseSubspace F 0⟩ : ℕ → F) := by
  let b : Module.Basis ℕ F (nonGeomSubspace F) :=
    (Module.Basis.span (linearIndependent_deltaSeq F)).map <| LinearEquiv.ofEq _ _ <| by
      rw [nonGeomSubspace_def]; congr 1; ext s; exact mem_deltaSeqSet_iff.symm
  let Ψ : Module.End F (nonGeomSubspace F) :=
    b.constr F fun i ↦ ⟨deltaSeq F (i + 1), deltaSeq_mem_nonGeomSubspace F (i + 1)⟩
  refine ⟨Ψ, ?_⟩
  rw [thetaPsiLinearMap_geomSeq_mul_deltaSeq,
    thetaPsiLinearMap_geomSeq_mul_thetaPsiLinearMap_deltaSeq,
    show (⟨deltaSeq F 0, deltaSeq_mem_nonGeomSubspace F 0⟩ : nonGeomSubspace F) = b 0 from
      Subtype.ext (by simp only [b, Module.Basis.map_apply, Module.Basis.span_apply]; rfl)]
  simp only [Ψ, Module.Basis.constr_basis]
  intro h
  have h1 := congrFun h 1
  simp only [pow_zero, one_smul, Pi.mul_apply, geomSeq_apply, deltaSeq_apply, ↓reduceIte,
    pow_one, mul_one] at h1
  exact ha (inv_eq_one.mp h1.symm)

/-- The endomorphism $\theta_0 = 0 \oplus \theta : F_{\mathcal{S}} \to F_{\mathcal{S}}$. -/
noncomputable def thetaZeroBase (F : Type*) [Field F] : Module.End F (totalBaseSubspace F) :=
  thetaPsiLinearMap F 0

theorem thetaZeroBase_def (F : Type*) [Field F] : thetaZeroBase F = thetaPsiLinearMap F 0 := by rfl

@[simp]
theorem thetaZeroBase_deltaSeq (F : Type*) [Field F] (i : ℕ) :
    (thetaZeroBase F ⟨deltaSeq F i, deltaSeq_mem_totalBaseSubspace F i⟩ : ℕ → F) = 0 := by
  rw [thetaZeroBase_def, thetaPsiLinearMap_deltaSeq]; rfl

@[simp]
theorem thetaZeroBase_geomSeq (F : Type*) [Field F] (a : Fˣ) :
    (thetaZeroBase F ⟨geomSeq (a : F), geomSeq_mem_totalBaseSubspace F a⟩ : ℕ → F) =
      geomSeq (a : F)⁻¹ :=
  thetaPsiLinearMap_geomSeq F 0 a

/-- The entrywise $F$-algebra automorphism
$\widetilde{\theta} : \mathbf{M}_q(F_{\mathcal{S}^*}) \to \mathbf{M}_q(F_{\mathcal{S}^*})$
induced by $\theta$. -/
noncomputable def thetaMatrixAlgEquiv (F n : Type*) [Field F] [Fintype n] [DecidableEq n] :
    Matrix n n (geomSubalgebra F) ≃ₐ[F] Matrix n n (geomSubalgebra F) :=
  (thetaAlgEquiv F).mapMatrix

@[simp]
theorem thetaMatrixAlgEquiv_apply [Field F] [Fintype n] [DecidableEq n]
    (M : Matrix n n (geomSubalgebra F)) (r c : n) :
    thetaMatrixAlgEquiv F n M r c = thetaAlgEquiv F (M r c) := by rfl

/-- The matrix algebra automorphism $\widetilde{\theta}$ is an involution. -/
theorem thetaMatrixAlgEquiv_involutive (F n : Type*) [Field F] [Fintype n] [DecidableEq n] :
    Function.Involutive (thetaMatrixAlgEquiv F n) := fun M ↦
  Matrix.ext fun r c ↦ thetaAlgEquiv_involutive F (M r c)

@[simp]
theorem thetaMatrixAlgEquiv_symm (F n : Type*) [Field F] [Fintype n] [DecidableEq n] :
    (thetaMatrixAlgEquiv F n).symm = thetaMatrixAlgEquiv F n := by ext M r c; rfl

/-- View a matrix over $F_{\mathcal{S}^*}$ as a matrix sequence $\mathbb{N} \to
\mathrm{Matrix}\;n\;n\;F$. -/
def geomMatrixToSeq {F n : Type*} [CommSemiring F] (M : Matrix n n (geomSubalgebra F)) :
    ℕ → Matrix n n F :=
  fun k ↦ Matrix.of fun r c ↦ (M r c : ℕ → F) k

@[simp]
theorem geomMatrixToSeq_apply {F n : Type*} [CommSemiring F] (M : Matrix n n (geomSubalgebra F))
    (k : ℕ) (r c : n) : geomMatrixToSeq M k r c = (M r c : ℕ → F) k := by rfl

/-- The matrix sequence $\widetilde{\theta}(M) : \mathbb{N} \to \mathrm{Matrix}\;n\;n\;F$ obtained
by applying $\theta$ entrywise to $M \in \mathbf{M}_q(F_{\mathcal{S}^*})$. -/
noncomputable def thetaMatrixSeq (F n : Type*) [Field F] (M : Matrix n n (geomSubalgebra F)) :
    ℕ → Matrix n n F :=
  fun k ↦ Matrix.of fun r c ↦ (thetaAlgEquiv F (M r c) : ℕ → F) k

@[simp]
theorem thetaMatrixSeq_apply (F n : Type*) [Field F] (M : Matrix n n (geomSubalgebra F))
    (k : ℕ) (r c : n) : thetaMatrixSeq F n M k r c = (thetaAlgEquiv F (M r c) : ℕ → F) k := by rfl

theorem thetaMatrixSeq_eq_geomMatrixToSeq [Field F] [Fintype n] [DecidableEq n]
    (M : Matrix n n (geomSubalgebra F)) :
    thetaMatrixSeq F n M = geomMatrixToSeq (thetaMatrixAlgEquiv F n M) := by rfl

/-- The $F$-basis $(\Lambda_i \pmb{\lambda})_{(i, \lambda) \in \mathbb{N} \times F^\times}$ of
$F_{\mathcal{S}^*}[\mathcal{T}]$. -/
noncomputable def geomBinomBasis (F : Type*) [Field F] :
    Module.Basis (ℕ × Fˣ) F (geomBinomSubalgebra F) :=
  (Module.Basis.span (linearIndependent_geomBinomBasisFun F)).map <|
    LinearEquiv.ofEq _ (geomBinomSubalgebra F).toSubmodule <| by
      rw [geomBinomSubalgebra_toSubmodule_eq, geomBinomSubspace_def]

@[simp]
theorem geomBinomBasis_apply (F : Type*) [Field F] (p : ℕ × Fˣ) :
    (geomBinomBasis F p : ℕ → F) = binomSeq F p.1 * geomSeq (p.2 : F) := by
  simp only [geomBinomBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  exact geomBinomBasisFun_def p

private noncomputable def inclBinom (F : Type*) [CommSemiring F] :
    binomSubalgebra F →ₐ[F] geomBinomSubalgebra F :=
  Subalgebra.inclusion (show binomSubalgebra F ≤ geomBinomSubalgebra F by
    rw [geomBinomSubalgebra_def]; exact le_sup_right)

private noncomputable def inclGeom (F : Type*) [CommSemiring F] :
    geomSubalgebra F →ₐ[F] geomBinomSubalgebra F :=
  Subalgebra.inclusion (show geomSubalgebra F ≤ geomBinomSubalgebra F by
    rw [geomBinomSubalgebra_def]; exact le_sup_left)

private noncomputable def seqThetaGeomLinearMap (F : Type*) [Field F] :
    geomBinomSubalgebra F →ₗ[F] geomBinomSubalgebra F :=
  (geomBinomBasis F).constr F fun p ↦
    inclBinom F (chiAlgEquiv F (binomBasis F p.1)) *
      inclGeom F (thetaAlgEquiv F (geomSubalgebra_basis F p.2))

private lemma seqThetaGeomLinearMap_mul_binom_geom (F : Type*) [Field F]
    (b : binomSubalgebra F) (g : geomSubalgebra F) :
    seqThetaGeomLinearMap F (inclBinom F b * inclGeom F g) =
      inclBinom F (chiAlgEquiv F b) * inclGeom F (thetaAlgEquiv F g) := by
  have hbm : ∀ i a, geomBinomBasis F (i, a) =
      inclBinom F (binomBasis F i) * inclGeom F (geomSubalgebra_basis F a) :=
    fun i a ↦ Subtype.ext (by simp [inclBinom, inclGeom])
  refine LinearMap.congr_fun ((geomSubalgebra_basis F).ext
    (f₁ := seqThetaGeomLinearMap F ∘ₗ LinearMap.mulLeft F (inclBinom F b) ∘ₗ
      (inclGeom F).toLinearMap)
    (f₂ := LinearMap.mulLeft F (inclBinom F (chiAlgEquiv F b)) ∘ₗ
      (inclGeom F).toLinearMap ∘ₗ (thetaAlgEquiv F).toLinearMap) fun a ↦
    LinearMap.congr_fun ((binomBasis F).ext
      (f₁ := seqThetaGeomLinearMap F ∘ₗ
        LinearMap.mulRight F (inclGeom F (geomSubalgebra_basis F a)) ∘ₗ (inclBinom F).toLinearMap)
      (f₂ := LinearMap.mulRight F (inclGeom F (thetaAlgEquiv F (geomSubalgebra_basis F a))) ∘ₗ
        (inclBinom F).toLinearMap ∘ₗ (chiAlgEquiv F).toLinearMap) fun i ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.mulRight_apply, ← hbm, seqThetaGeomLinearMap, Module.Basis.constr_basis]) b) g

/-- The involutory $F$-algebra automorphism of $F_{\mathcal{S}^*}[\mathcal{T}]$ sending
$\Lambda_i \pmb{\lambda} \mapsto \widetilde{\Lambda}_i \pmb{\lambda}^{-1}$ (acting as $\chi$ on
$F\langle\mathcal{T}\rangle$ and $\theta$ on $F_{\mathcal{S}^*}$). -/
noncomputable def seqThetaGeomAlgEquiv (F : Type*) [Field F] :
    geomBinomSubalgebra F ≃ₐ[F] geomBinomSubalgebra F :=
  involAlgEquivOfBasis (geomBinomBasis F) (seqThetaGeomLinearMap F)
    (fun ⟨i, a⟩ ↦ by
      have hbm : geomBinomBasis F (i, a) =
          inclBinom F (binomBasis F i) * inclGeom F (geomSubalgebra_basis F a) :=
        Subtype.ext (by simp [inclBinom, inclGeom])
      rw [hbm, seqThetaGeomLinearMap_mul_binom_geom, seqThetaGeomLinearMap_mul_binom_geom,
        chiAlgEquiv_involutive F, thetaAlgEquiv_involutive F])
    (by
      rw [show (1 : geomBinomSubalgebra F) = inclBinom F 1 * inclGeom F 1 by simp,
        seqThetaGeomLinearMap_mul_binom_geom]; simp)
    (fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
      have hbm : ∀ k c, geomBinomBasis F (k, c) =
          inclBinom F (binomBasis F k) * inclGeom F (geomSubalgebra_basis F c) :=
        fun k c ↦ Subtype.ext (by simp [inclBinom, inclGeom])
      rw [hbm, hbm,
        show (inclBinom F (binomBasis F i) * inclGeom F (geomSubalgebra_basis F a)) *
          (inclBinom F (binomBasis F j) * inclGeom F (geomSubalgebra_basis F b)) =
          inclBinom F (binomBasis F i * binomBasis F j) *
            inclGeom F (geomSubalgebra_basis F a * geomSubalgebra_basis F b) by
          rw [map_mul, map_mul]; ring,
        seqThetaGeomLinearMap_mul_binom_geom, seqThetaGeomLinearMap_mul_binom_geom,
        seqThetaGeomLinearMap_mul_binom_geom, map_mul, map_mul, map_mul, map_mul]; ring)

theorem seqThetaGeomAlgEquiv_mul_binom_geom (F : Type*) [Field F]
    (b : binomSubalgebra F) (g : geomSubalgebra F) :
    (seqThetaGeomAlgEquiv F ⟨(b : ℕ → F) * (g : ℕ → F), by
      rw [geomBinomSubalgebra_def]
      exact mul_mem ((le_sup_right : binomSubalgebra F ≤ _) b.2)
        ((le_sup_left : geomSubalgebra F ≤ _) g.2)⟩ : ℕ → F) =
      (chiAlgEquiv F b : ℕ → F) * (thetaAlgEquiv F g : ℕ → F) :=
  congr_arg Subtype.val (seqThetaGeomLinearMap_mul_binom_geom F b g)

@[simp]
theorem seqThetaGeomAlgEquiv_binomSeq_mul_geomSeq (F : Type*) [Field F] (i : ℕ) (a : Fˣ) :
    (seqThetaGeomAlgEquiv F (geomBinomBasis F (i, a)) : ℕ → F) =
      dualBinomSeq F i * geomSeq (a : F)⁻¹ := by
  change (seqThetaGeomLinearMap F (geomBinomBasis F (i, a)) : ℕ → F) = _
  simp [seqThetaGeomLinearMap, inclBinom, inclGeom]

theorem seqThetaGeomAlgEquiv_binom (F : Type*) [Field F] (b : binomSubalgebra F) :
    (seqThetaGeomAlgEquiv F ⟨(b : ℕ → F), by
      rw [geomBinomSubalgebra_def]
      exact (le_sup_right : binomSubalgebra F ≤ _) b.2⟩ : ℕ → F) = (chiAlgEquiv F b : ℕ → F) := by
  simpa using seqThetaGeomAlgEquiv_mul_binom_geom F b 1

theorem seqThetaGeomAlgEquiv_geom (F : Type*) [Field F] (g : geomSubalgebra F) :
    (seqThetaGeomAlgEquiv F ⟨(g : ℕ → F), by
      rw [geomBinomSubalgebra_def]
      exact (le_sup_left : geomSubalgebra F ≤ _) g.2⟩ : ℕ → F) = (thetaAlgEquiv F g : ℕ → F) := by
  simpa using seqThetaGeomAlgEquiv_mul_binom_geom F 1 g

/-- The $F$-algebra automorphism on $F_{\mathcal{S}^*}[\mathcal{T}]$ is an involution. -/
theorem seqThetaGeomAlgEquiv_involutive (F : Type*) [Field F] :
    Function.Involutive (seqThetaGeomAlgEquiv F) := fun x ↦ (seqThetaGeomAlgEquiv F).left_inv x

@[simp]
theorem seqThetaGeomAlgEquiv_symm (F : Type*) [Field F] :
    (seqThetaGeomAlgEquiv F).symm = seqThetaGeomAlgEquiv F := by ext x; rfl

/-- The linear endomorphism on $F_{\mathcal{S}}[\mathcal{T}] = F_{\mathcal{S}^\circ} \oplus
F_{\mathcal{S}^*}[\mathcal{T}]$ acting as $\Psi$ on $F_{\mathcal{S}^\circ}$ and as
`seqThetaGeomAlgEquiv` on $F_{\mathcal{S}^*}[\mathcal{T}]$. -/
noncomputable def seqThetaPsiLinearMap (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) : Module.End F (recSubspace F) :=
  (Submodule.inclusion (show nonGeomSubspace F ≤ recSubspace F by
    rw [recSubspace_def]; exact le_sup_left)) ∘ₗ Ψ ∘ₗ seqNonGeomPart F
  + (Submodule.inclusion (show (geomBinomSubalgebra F).toSubmodule ≤ recSubspace F by
      rw [geomBinomSubalgebra_toSubmodule_eq, recSubspace_def]; exact le_sup_right))
    ∘ₗ (seqThetaGeomAlgEquiv F).toLinearMap
    ∘ₗ (LinearEquiv.ofEq _ _ (geomBinomSubalgebra_toSubmodule_eq F).symm).toLinearMap
    ∘ₗ seqGeomPart F

/-- The linear endomorphism on $F_{\mathcal{S}}[\mathcal{T}]$ dropping the non-geometric part and
acting as `seqThetaGeomAlgEquiv` on the geometric part. -/
noncomputable def seqThetaZeroLinearMap (F : Type*) [Field F] : Module.End F (recSubspace F) :=
  seqThetaPsiLinearMap F 0

theorem seqThetaZeroLinearMap_def (F : Type*) [Field F] :
    seqThetaZeroLinearMap F = seqThetaPsiLinearMap F 0 := by rfl

theorem seqThetaPsiLinearMap_eq_of_decomp (F : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) {u : recSubspace F}
    {v : nonGeomSubspace F} {w : geomBinomSubalgebra F}
    (h : (u : ℕ → F) = (v : ℕ → F) + (w : ℕ → F)) :
    (seqThetaPsiLinearMap F Ψ u : ℕ → F) =
      (Ψ v : ℕ → F) + (seqThetaGeomAlgEquiv F w : ℕ → F) := by
  have hw_sub : (w : ℕ → F) ∈ geomBinomSubspace F := by
    rw [← geomBinomSubalgebra_toSubmodule_eq]; exact w.2
  have hv : seqNonGeomPart F u = v := Subtype.ext (seqNonGeomPart_eq_of_decomp F v.2 hw_sub h)
  have hw : (LinearEquiv.ofEq _ _ (geomBinomSubalgebra_toSubmodule_eq F).symm)
      (seqGeomPart F u) = w := Subtype.ext (seqGeomPart_eq_of_decomp F v.2 hw_sub h)
  simp only [seqThetaPsiLinearMap, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add,
    Submodule.coe_inclusion, LinearEquiv.coe_toLinearMap, hv, hw, AlgEquiv.toLinearMap_apply]

theorem seqThetaZeroLinearMap_eq_of_decomp (F : Type*) [Field F] {u : recSubspace F}
    {v : nonGeomSubspace F} {w : geomBinomSubalgebra F}
    (h : (u : ℕ → F) = (v : ℕ → F) + (w : ℕ → F)) :
    (seqThetaZeroLinearMap F u : ℕ → F) = (seqThetaGeomAlgEquiv F w : ℕ → F) := by
  rw [seqThetaZeroLinearMap_def, seqThetaPsiLinearMap_eq_of_decomp F 0 h]; simp

/-- The matrix sequence endomorphism $\widetilde{\theta}_\Psi$ acting entrywise by
`seqThetaPsiLinearMap F Ψ` on $\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$. -/
noncomputable def matrixThetaPsiLinearMap (F n : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) : Module.End F (Matrix n n (recSubspace F)) :=
  (seqThetaPsiLinearMap F Ψ).mapMatrix

/-- The matrix sequence endomorphism $\widetilde{\theta}_0$ acting entrywise by
`seqThetaZeroLinearMap F` on $\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$. -/
noncomputable def matrixThetaZeroLinearMap (F n : Type*) [Field F] :
    Module.End F (Matrix n n (recSubspace F)) :=
  matrixThetaPsiLinearMap F n 0

@[simp]
theorem matrixThetaPsiLinearMap_apply (F n : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) (U : Matrix n n (recSubspace F)) (r c : n) :
    matrixThetaPsiLinearMap F n Ψ U r c = seqThetaPsiLinearMap F Ψ (U r c) := by rfl

@[simp]
theorem matrixThetaZeroLinearMap_apply (F n : Type*) [Field F]
    (U : Matrix n n (recSubspace F)) (r c : n) :
    matrixThetaZeroLinearMap F n U r c = seqThetaZeroLinearMap F (U r c) := by rfl

/-- Explicit $\mathcal{P}$-canonical form formula for $\widetilde{\theta}_\Psi$: on any
$\pmb{U} = \sum_{i=0}^{n'} \mathcal{V}_i \pmb{0}_i + \sum_{j=0}^m \mathcal{W}_j \Lambda_j$,
$\widetilde{\theta}_\Psi(\pmb{U}) = \sum_{i=0}^{n'} \mathcal{V}_i \Psi(\pmb{0}_i) +
\sum_{j=0}^m \widetilde{\theta}(\mathcal{W}_j) \widetilde{\Lambda}_j$. -/
theorem matrixThetaPsiLinearMap_pCf (F n : Type*) [Field F]
    (Ψ : Module.End F (nonGeomSubspace F)) (U : Matrix n n (recSubspace F)) {n' m : ℕ}
    (V : ℕ → Matrix n n F) (W : ℕ → Matrix n n (geomSubalgebra F))
    (hU : (fun k ↦ Matrix.of fun r c ↦ (U r c : ℕ → F) k) =
      fun k ↦ ∑ i ∈ Finset.range (n' + 1), deltaSeq F i k • V i +
        ∑ j ∈ Finset.range (m + 1), binomSeq F j k • geomMatrixToSeq (W j) k) :
    (fun k ↦ Matrix.of fun r c ↦
        ((matrixThetaPsiLinearMap F n Ψ U r c : recSubspace F) : ℕ → F) k) =
      fun k ↦ ∑ i ∈ Finset.range (n' + 1),
          (Ψ ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩ : ℕ → F) k • V i +
        ∑ j ∈ Finset.range (m + 1), dualBinomSeq F j k • thetaMatrixSeq F n (W j) k := by
  ext k r c
  rw [Matrix.of_apply, matrixThetaPsiLinearMap_apply]
  let v : nonGeomSubspace F :=
    ∑ i ∈ Finset.range (n' + 1), V i r c • ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩
  let w : geomBinomSubalgebra F :=
    ∑ j ∈ Finset.range (m + 1), inclBinom F (binomBasis F j) * inclGeom F (W j r c)
  have hdecomp : (U r c : ℕ → F) = (v : ℕ → F) + (w : ℕ → F) := by
    ext t
    have ht := congrFun (congrFun (congrFun hU t) r) c
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      geomMatrixToSeq_apply, smul_eq_mul] at ht
    rw [ht, Pi.add_apply, show (v : ℕ → F) = ∑ i ∈ Finset.range (n' + 1), V i r c • deltaSeq F i
      from map_sum (nonGeomSubspace F).subtype _ _,
      show (w : ℕ → F) = ∑ j ∈ Finset.range (m + 1), binomSeq F j * (W j r c : ℕ → F) from by
        rw [show (w : ℕ → F) = (geomBinomSubalgebra F).val w from rfl, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [inclBinom, inclGeom]]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv_act : (Ψ v : ℕ → F) = ∑ i ∈ Finset.range (n' + 1),
      V i r c • (Ψ ⟨deltaSeq F i, deltaSeq_mem_nonGeomSubspace F i⟩ : ℕ → F) := by
    rw [show (Ψ v : ℕ → F) = (nonGeomSubspace F).subtype (Ψ v) from rfl, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul]; rfl
  have hw_act : (seqThetaGeomAlgEquiv F w : ℕ → F) = ∑ j ∈ Finset.range (m + 1),
      dualBinomSeq F j * (thetaAlgEquiv F (W j r c) : ℕ → F) := by
    rw [show (seqThetaGeomAlgEquiv F w : ℕ → F) =
      (geomBinomSubalgebra F).val (seqThetaGeomAlgEquiv F w) from rfl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·)
      ((seqThetaGeomAlgEquiv_binom F (binomBasis F j)).trans (chiAlgEquiv_binomSeq F j))
      (seqThetaGeomAlgEquiv_geom F (W j r c))
  rw [congrFun (seqThetaPsiLinearMap_eq_of_decomp F Ψ hdecomp) k, Pi.add_apply, hv_act, hw_act]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, thetaMatrixSeq_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Explicit $\mathcal{P}$-canonical form formula for $\widetilde{\theta}_0$: on any
$\pmb{U} = \sum_{i=0}^{n'} \mathcal{V}_i \pmb{0}_i + \sum_{j=0}^m \mathcal{W}_j \Lambda_j$,
$\widetilde{\theta}_0(\pmb{U}) = \sum_{j=0}^m \widetilde{\theta}(\mathcal{W}_j)
\widetilde{\Lambda}_j$. -/
theorem matrixThetaZeroLinearMap_pCf (F n : Type*) [Field F]
    (U : Matrix n n (recSubspace F)) {n' m : ℕ}
    (V : ℕ → Matrix n n F) (W : ℕ → Matrix n n (geomSubalgebra F))
    (hU : (fun k ↦ Matrix.of fun r c ↦ (U r c : ℕ → F) k) =
      fun k ↦ ∑ i ∈ Finset.range (n' + 1), deltaSeq F i k • V i +
        ∑ j ∈ Finset.range (m + 1), binomSeq F j k • geomMatrixToSeq (W j) k) :
    (fun k ↦ Matrix.of fun r c ↦
        ((matrixThetaZeroLinearMap F n U r c : recSubspace F) : ℕ → F) k) =
      fun k ↦ ∑ j ∈ Finset.range (m + 1), dualBinomSeq F j k • thetaMatrixSeq F n (W j) k := by
  simpa [matrixThetaZeroLinearMap] using matrixThetaPsiLinearMap_pCf F n 0 U V W hU

/-- For any split matrix $A$, its power sequence $\pmb{A} = (A^k)_{k \ge 0}$ lies in
$\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$. -/
theorem isMatrixRecSeq_matrixPowerSeq [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    IsMatrixRecSeq (matrixPowerSeq A) := by
  rw [isMatrixRecSeq_iff]; intro r c
  rw [matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit, recSubspace_def]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left
      (isMatrixNonGeomSeq_iff.mp (isMatrixNonGeomSeq_matrixNonGeomPart A) r c))
    (Submodule.mem_sup_right (isPurelyGeometric_iff.mp
      (isPurelyGeometricMatrixSeq_iff.mp (isPurelyGeometricMatrixSeq_matrixGeomPart A) r c)))

/-- The matrix of sequences in $\mathbf{M}_q(F_{\mathcal{S}}[\mathcal{T}])$ associated to the power
sequence $\pmb{A}$ of a split matrix $A$. -/
noncomputable def matrixPowerSeqRecMatrix [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) : Matrix n n (recSubspace F) :=
  Matrix.of fun r c ↦ ⟨fun k ↦ matrixPowerSeq A k r c,
    isMatrixRecSeq_iff.mp (isMatrixRecSeq_matrixPowerSeq hsplit) r c⟩

@[simp]
theorem matrixPowerSeqRecMatrix_apply [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) (r c : n) (k : ℕ) :
    (matrixPowerSeqRecMatrix hsplit r c : ℕ → F) k = (A ^ k) r c := by
  simp [matrixPowerSeqRecMatrix, matrixPowerSeq_apply]

/-- Agreement lemma: applying the entrywise operator $\widetilde{\theta}_0$ to the power sequence
$\pmb{A}$ of a split matrix $A$ yields `thetaZeroMatrix A`. -/
theorem matrixThetaZeroLinearMap_matrixPowerSeq [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    (fun k ↦ Matrix.of fun r c ↦
      ((matrixThetaZeroLinearMap F n (matrixPowerSeqRecMatrix hsplit) r c : recSubspace F) :
        ℕ → F) k) = thetaZeroMatrix A := by
  let V : ℕ → Matrix n n F := fun i ↦
    if i < drazinIndex A then A ^ i * matrixSpectralProj A 0 else 0
  let W : ℕ → Matrix n n (geomSubalgebra F) := fun i ↦ Matrix.of fun r c ↦
    ⟨fun k ↦ matrixPCfCoeff A i k r c, by
      rw [← Subalgebra.mem_toSubmodule, geomSubalgebra_toSubmodule_eq]
      exact isMatrixGeomSeq_iff.mp (isMatrixGeomSeq_matrixPCfCoeff A i) r c⟩
  have hU : (fun k ↦ Matrix.of fun r c ↦ (matrixPowerSeqRecMatrix hsplit r c : ℕ → F) k) =
      fun k ↦ ∑ i ∈ Finset.range (drazinIndex A + 1), deltaSeq F i k • V i +
        ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
          binomSeq F j k • geomMatrixToSeq (W j) k := by
    ext k r c
    have h1 : (A ^ k) r c = (matrixNonGeomPart A k + matrixGeomPart A k) r c := by
      simpa [matrixPowerSeq_apply] using
        congrFun (congrFun (congrFun (matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit) k) r) c
    rw [Matrix.of_apply, matrixPowerSeqRecMatrix_apply, h1, Matrix.add_apply, Matrix.add_apply,
      matrixNonGeomPart_apply, matrixGeomPart_apply]
    congr 1
    · rw [Finset.sum_range_succ, Matrix.add_apply, Matrix.smul_apply,
        show V (drazinIndex A) = 0 by simp [V], Matrix.zero_apply, smul_zero, add_zero,
        Matrix.sum_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; simp [V, hi]
  rw [matrixThetaZeroLinearMap_pCf F n (matrixPowerSeqRecMatrix hsplit) V W hU]
  ext k r c
  simp only [thetaZeroMatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (dualBinomSeq F j k • ·) ?_
  rw [thetaMatrixSeq_apply, dualMatrixPCfCoeff_apply]
  let S : geomSubalgebra F := ∑ μ ∈ (nonzeroSpectrum A).attach,
    (((μ.1 ^ j)⁻¹ * ((A - Matrix.scalar n μ.1) ^ j * matrixSpectralProj A μ.1) r c) •
      geomSubalgebra_basis F (Units.mk0 μ.1 (mem_nonzeroSpectrum_iff.mp μ.2).1))
  have hW : W j r c = S := Subtype.ext <| funext fun t ↦ by
    change matrixPCfCoeff A j t r c = ((geomSubalgebra F).val S) t
    rw [map_sum, matrixPCfCoeff_apply, Matrix.sum_apply, Finset.sum_apply, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      simp only [map_smul, Pi.smul_apply, Subalgebra.coe_val, geomSubalgebra_basis_apply,
        Units.val_mk0, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hW]; change ((geomSubalgebra F).val (thetaAlgEquiv F S)) k = _; dsimp only [S]
  rw [map_sum (thetaAlgEquiv F), map_sum (geomSubalgebra F).val, Finset.sum_apply,
    Matrix.sum_apply, ← Finset.sum_attach (nonzeroSpectrum A)]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    simp only [map_smul, Pi.smul_apply, Subalgebra.coe_val, thetaAlgEquiv_geomSeq, Units.val_mk0,
      Matrix.smul_apply, smul_eq_mul]; ring

end ThetaOperators

/-! ### Theorem 4.1: $\mathcal{P}$-Canonical Form of the Drazin Inverse -/

section Theorem41

variable {F n : Type*}

/-- Binomial-dual cancellation identity (`main.tex` L401):
$\sum_{l=0}^i \Lambda_l \widetilde{\Lambda}_{i-l} = \delta_{i, 0}$. -/
theorem sum_binomSeq_mul_dualBinomSeq (F : Type*) [CommRing F] (i : ℕ) :
    ∑ l ∈ Finset.range (i + 1), binomSeq F l * dualBinomSeq F (i - l) =
      if i = 0 then 1 else 0 := by
  ext k
  have hZ : Ring.choose ((k : ℤ) + -(k : ℤ)) i =
      ∑ l ∈ Finset.range (i + 1), Ring.choose (k : ℤ) l * Ring.choose (-(k : ℤ)) (i - l) := by
    rw [Ring.add_choose_eq i (Commute.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ Ring.choose (k : ℤ) x * Ring.choose (-(k : ℤ)) y) i]
  rw [add_neg_cancel, Ring.choose_zero_ite] at hZ
  have hF := congrArg (Int.castRingHom F) hZ
  rw [map_sum] at hF
  simp only [Finset.sum_apply, Pi.mul_apply, binomSeq_apply, dualBinomSeq_apply,
    map_mul, eq_intCast] at hF ⊢
  have hsum : (∑ l ∈ Finset.range (i + 1),
      ((Ring.choose (k : ℤ) l : ℤ) : F) * ((Ring.choose (-(k : ℤ)) (i - l) : ℤ) : F)) =
      ∑ l ∈ Finset.range (i + 1),
        (Nat.choose k l : F) * ((Ring.choose (-(k : ℤ)) (i - l) : ℤ) : F) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [Ring.choose_natCast]; simp
  rw [← hsum, ← hF]; split_ifs <;> simp

variable [Field F] [Fintype n] [DecidableEq n]

private lemma thetaZeroMatrix_mem_adjoin (A : Matrix n n F) (k : ℕ) :
    thetaZeroMatrix A k ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) := by
  rw [thetaZeroMatrix_apply]
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
  rw [dualMatrixPCfCoeff_apply]
  exact Subalgebra.sum_mem _ fun μ _ ↦ Subalgebra.smul_mem _
    (mul_mem (pow_mem (sub_scalar_mem_adjoin A μ) i) (matrixSpectralProj_mem_adjoin A μ)) _

private lemma commute_proj_pow_sub_scalar (A : Matrix n n F) (ν μ : F) (i : ℕ) :
    Commute (matrixSpectralProj A ν) ((A - Matrix.scalar n μ) ^ i) :=
  commute_of_mem_adjoin (matrixSpectralProj_mem_adjoin A ν) (pow_mem (sub_scalar_mem_adjoin A μ) i)

private lemma matrixSpectralProj_zero_mul_thetaZeroMatrix {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) (k : ℕ) :
    matrixSpectralProj A 0 * thetaZeroMatrix A k = 0 := by
  rw [thetaZeroMatrix_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_smul_comm, dualMatrixPCfCoeff_apply, Finset.mul_sum]
  refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun μ hμ ↦ ?_))
  rw [mul_smul_comm, ← mul_assoc, (commute_proj_pow_sub_scalar A 0 μ i).eq, mul_assoc,
    matrixSpectralProj_mul_of_ne hsplit (mem_nonzeroSpectrum_iff.mp hμ).1.symm, mul_zero, smul_zero]

private lemma matrixPCfCoeff_mul_dualMatrixPCfCoeff {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) (l r k : ℕ) :
    matrixPCfCoeff A l k * dualMatrixPCfCoeff A r k =
      ∑ μ ∈ nonzeroSpectrum A,
        (μ ^ (l + r))⁻¹ • ((A - Matrix.scalar n μ) ^ (l + r) * matrixSpectralProj A μ) := by
  rw [matrixPCfCoeff_apply, dualMatrixPCfCoeff_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single μ]
  · rw [smul_mul_smul_comm]
    have hsc : (geomSeq μ k * (μ ^ l)⁻¹) * (geomSeq μ⁻¹ k * (μ ^ r)⁻¹) = (μ ^ (l + r))⁻¹ := by
      simp only [geomSeq_apply, inv_pow]; rw [pow_add, _root_.mul_inv_rev]
      calc μ ^ k * (μ ^ l)⁻¹ * ((μ ^ k)⁻¹ * (μ ^ r)⁻¹)
          = (μ ^ k * (μ ^ k)⁻¹) * ((μ ^ r)⁻¹ * (μ ^ l)⁻¹) := by ring
        _ = (μ ^ r)⁻¹ * (μ ^ l)⁻¹ := by
            rw [mul_inv_cancel₀ (pow_ne_zero k (mem_nonzeroSpectrum_iff.mp hμ).1), one_mul]
    have hmat : ((A - Matrix.scalar n μ) ^ l * matrixSpectralProj A μ) *
        ((A - Matrix.scalar n μ) ^ r * matrixSpectralProj A μ) =
        (A - Matrix.scalar n μ) ^ (l + r) * matrixSpectralProj A μ := by
      rw [mul_assoc, ← mul_assoc (matrixSpectralProj A μ),
        (commute_proj_pow_sub_scalar A μ μ r).eq, ← mul_assoc, ← mul_assoc, ← pow_add,
        mul_assoc, (isIdempotentElem_matrixSpectralProj hsplit μ).eq]
    rw [hsc, hmat]
  · intro ν _ hνμ
    rw [smul_mul_smul_comm, mul_assoc ((A - Matrix.scalar n μ) ^ l),
      ← mul_assoc (matrixSpectralProj A μ), (commute_proj_pow_sub_scalar A μ ν r).eq,
      mul_assoc ((A - Matrix.scalar n ν) ^ r),
      matrixSpectralProj_mul_of_ne hsplit hνμ.symm, mul_zero, mul_zero, smul_zero]
  · intro h; exact absurd hμ h

private lemma sum_range_sq_diag_eq {M : Type*} [AddCommMonoid M] [Module F M]
    (m : ℕ) (a b : ℕ → F) (g : ℕ → M) (hg0 : ∀ i, m < i → g i = 0) :
    (∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), (a l * b s) • g (l + s)) =
      ∑ i ∈ Finset.range (m + 1), (∑ l ∈ Finset.range (i + 1), a l * b (i - l)) • g i := by
  rw [← Finset.sum_product']
  have hfilt : (∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
      (a x.1 * b x.2) • g (x.1 + x.2)) =
      ∑ x ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun x ↦ x.1 + x.2 ≤ m),
        (a x.1 * b x.2) • g (x.1 + x.2) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnf ↦ ?_
    simp only [Finset.mem_filter, not_and, not_le] at hnf; rw [hg0 _ (hnf hx), smul_zero]
  rw [hfilt]
  trans ∑ y ∈ (Finset.range (m + 1)).sigma (fun i ↦ Finset.range (i + 1)),
      (a y.2 * b (y.1 - y.2)) • g y.1
  · refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ (y.2, y.1 - y.2))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        simp only [Finset.mem_sigma, Finset.mem_range]; omega)
      (fun y hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
      (fun x _ ↦ by ext <;> simp)
      (fun y hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      (fun x _ ↦ by simp)
  · rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp; rw [Finset.sum_smul]

/-- Core product identity of Theorem 4.1: $\pmb{A} \cdot \widetilde{\theta}_0(\pmb{A}) =
\mathrm{const}(I_q - \pi_0)$. -/
theorem matrixPowerSeq_mul_thetaZeroMatrix {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    matrixPowerSeq A * thetaZeroMatrix A = fun _ ↦ 1 - matrixSpectralProj A 0 := by
  ext k r c
  rw [Pi.mul_apply, matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit, Pi.add_apply, add_mul,
    show matrixNonGeomPart A k * thetaZeroMatrix A k = 0 by
      rw [matrixNonGeomPart_eq_pow_mul_spectralProj_zero hsplit k, mul_assoc,
        matrixSpectralProj_zero_mul_thetaZeroMatrix hsplit k, mul_zero], zero_add]
  set m := maxNonzeroMultPred A
  have hprod : matrixGeomPart A k * thetaZeroMatrix A k = 1 - matrixSpectralProj A 0 := by
    rw [matrixGeomPart_apply, thetaZeroMatrix_apply, Finset.sum_mul,
      ← sum_nonzeroSpectrum_matrixSpectralProj hsplit]
    let term (μ : F) (l s : ℕ) : Matrix n n F :=
      (binomSeq F l k * dualBinomSeq F s k) •
        ((μ ^ (l + s))⁻¹ • ((A - Matrix.scalar n μ) ^ (l + s) * matrixSpectralProj A μ))
    have h1 : (∑ l ∈ Finset.range (m + 1), (binomSeq F l k • matrixPCfCoeff A l k) *
        ∑ s ∈ Finset.range (m + 1), dualBinomSeq F s k • dualMatrixPCfCoeff A s k) =
        ∑ μ ∈ nonzeroSpectrum A, ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
          term μ l s := by
      trans ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), ∑ μ ∈ nonzeroSpectrum A,
          term μ l s
      · refine Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_mul_smul_comm, matrixPCfCoeff_mul_dualMatrixPCfCoeff hsplit l s k,
            Finset.smul_sum]
      · rw [Finset.sum_comm]
        calc _ = ∑ s ∈ Finset.range (m + 1), ∑ μ ∈ nonzeroSpectrum A, ∑ l ∈ Finset.range (m + 1),
              term μ l s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ μ ∈ nonzeroSpectrum A, ∑ s ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
              term μ l s := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1]; refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    let g (i : ℕ) : Matrix n n F :=
      (μ ^ i)⁻¹ • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ)
    rw [show (∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1), term μ l s) =
        ∑ i ∈ Finset.range (m + 1),
          (∑ l ∈ Finset.range (i + 1), binomSeq F l k * dualBinomSeq F (i - l) k) • g i from
      sum_range_sq_diag_eq m (fun l ↦ binomSeq F l k) (fun s ↦ dualBinomSeq F s k) g fun i hi ↦ by
        have hle : rootMult A μ ≤ i := by
          have := Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμ
          rw [← maxNonzeroMultPred_def] at this; omega
        dsimp only [g]; rw [pow_sub_scalar_mul_proj_eq_zero_of_le hsplit hle, smul_zero]]
    have hcancel : ∀ i, (∑ l ∈ Finset.range (i + 1), binomSeq F l k * dualBinomSeq F (i - l) k) =
        if i = 0 then 1 else 0 := fun i ↦ by
      have hc := congrFun (sum_binomSeq_mul_dualBinomSeq F i) k
      split_ifs at hc ⊢ <;> simpa [Finset.sum_apply, Pi.mul_apply] using hc
    simp_rw [hcancel]
    rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [hi0]) (fun h0 ↦ by simp at h0)]
    simp [g]
  rw [hprod]

/-- The sequence $\widetilde{\theta}_0(\pmb{A}) + \pmb{0}_0 \pi_0$ is a $\{1^{t_0}, 3, 5\}$-inverse
(Drazin inverse of index $t_0$) of $\pmb{A}$ in $\mathbb{N} \to \mathrm{Matrix}\;n\;n\;F$. -/
theorem isDrazinInverseOf_matrixPowerSeq_thetaZeroMatrix_add {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsDrazinInverseOf (matrixPowerSeq A)
      (thetaZeroMatrix A + fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) (drazinIndex A) := by
  set Y : ℕ → Matrix n n F := thetaZeroMatrix A + fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0
  set t₀ := drazinIndex A
  have hcomm : Commute (matrixPowerSeq A) Y := by
    change matrixPowerSeq A * Y = Y * matrixPowerSeq A
    ext k r c; rw [Pi.mul_apply, Pi.mul_apply, matrixPowerSeq_apply]
    have hYmem : Y k ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) :=
      Subalgebra.add_mem _ (thetaZeroMatrix_mem_adjoin A k)
        (Subalgebra.smul_mem _ (matrixSpectralProj_mem_adjoin A 0) _)
    exact congrFun (congrFun (commute_of_mem_adjoin
      (pow_mem (Algebra.subset_adjoin (Set.mem_singleton A)) k) hYmem).eq r) c
  have hA_d0 : matrixPowerSeq A * (fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) =
      fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
    ext k r c; cases k <;> simp [matrixPowerSeq_apply]
  have hAX : matrixPowerSeq A * Y =
      (fun _ ↦ 1 - matrixSpectralProj A 0) + fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
    dsimp only [Y]; rw [mul_add, matrixPowerSeq_mul_thetaZeroMatrix hsplit, hA_d0]
  have hYAY : Y * matrixPowerSeq A * Y = Y := by
    rw [mul_assoc, hAX]; dsimp only [Y]; ext k r c
    have hθ0 : thetaZeroMatrix A k * matrixSpectralProj A 0 = 0 := by
      rw [(commute_of_mem_adjoin (thetaZeroMatrix_mem_adjoin A k)
        (matrixSpectralProj_mem_adjoin A 0)).eq,
        matrixSpectralProj_zero_mul_thetaZeroMatrix hsplit k]
    have hidem := (isIdempotentElem_matrixSpectralProj hsplit 0).eq
    have htot : (thetaZeroMatrix A k + deltaSeq F 0 k • matrixSpectralProj A 0) *
        ((1 - matrixSpectralProj A 0) + deltaSeq F 0 k • matrixSpectralProj A 0) =
        thetaZeroMatrix A k + deltaSeq F 0 k • matrixSpectralProj A 0 := by
      rw [add_mul, mul_add, mul_add, mul_sub, mul_one, hθ0, sub_zero, mul_smul_comm, hθ0,
        smul_zero, add_zero, smul_mul_assoc, mul_sub, mul_one, hidem, sub_self, smul_zero,
        zero_add, smul_mul_smul_comm, hidem]
      cases k <;> simp
    exact congrFun (congrFun htot r) c
  have hAt0_pi0 : (matrixPowerSeq A) ^ t₀ * (fun _ ↦ matrixSpectralProj A 0) =
      fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
    ext k r c
    cases k with
    | zero => simp [matrixPowerSeq_apply]
    | succ k =>
      have hpow : (A ^ (k + 1)) ^ t₀ * matrixSpectralProj A 0 = 0 := by
        rw [← pow_mul]
        exact pow_mul_proj_zero_eq_zero_of_le hsplit (Nat.le_mul_of_pos_left t₀ (Nat.succ_pos k))
      simpa [matrixPowerSeq_apply] using congrFun (congrFun hpow r) c
  have hAt0_d0 : (matrixPowerSeq A) ^ t₀ * (fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) =
      fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
    ext k r c; cases k <;> simp [matrixPowerSeq_apply]
  have h1t0 : (matrixPowerSeq A) ^ (t₀ + 1) * Y = (matrixPowerSeq A) ^ t₀ := by
    rw [pow_succ, mul_assoc, hAX, mul_add, hAt0_d0,
      show (matrixPowerSeq A) ^ t₀ * (fun _ ↦ 1 - matrixSpectralProj A 0) =
        (matrixPowerSeq A) ^ t₀ - (matrixPowerSeq A) ^ t₀ * (fun _ ↦ matrixSpectralProj A 0) by
        ext k r c; simp [mul_sub], hAt0_pi0, sub_add_cancel]
  exact isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hcomm, hYAY, h1t0⟩

/-- **Theorem 4.1**: For any matrix $A$ whose minimal polynomial splits over
$F$, the Drazin power sequence satisfies $\pmb{A}_d = \widetilde{\theta}_0(\pmb{A}) +
\pmb{0}_0 \pi_0$. -/
theorem drazinPowerSeq_eq_thetaZeroMatrix_add {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    drazinPowerSeq A =
      thetaZeroMatrix A + fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  have hD := isDrazinInverseOf_iff_pow_succ_mul.mp
    (isDrazinInverseOf_matrixPowerSeq_thetaZeroMatrix_add hsplit)
  ext k r c; rw [drazinPowerSeq_apply]
  have hk_D : IsDrazinInverseOf (A ^ k)
      ((thetaZeroMatrix A + fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) k)
      (drazinIndex A) :=
    isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨by simpa [Commute, SemiconjBy, matrixPowerSeq_apply] using congrFun hD.1.eq k,
       by simpa [matrixPowerSeq_apply] using congrFun hD.2.1 k,
       by simpa [matrixPowerSeq_apply] using congrFun hD.2.2 k⟩
  exact congrFun (congrFun
    ((((Matrix.isDrazinInvertible A).isDrazinInverseOf_drazinInverse).pow k).unique hk_D) r) c

/-- **Theorem 4.1** (characteristic-polynomial hypothesis): if the characteristic polynomial of $A$
splits over $F$, then $\pmb{A}_d = \widetilde{\theta}_0(\pmb{A}) + \pmb{0}_0 \pi_0$. -/
theorem drazinPowerSeq_eq_thetaZeroMatrix_add_of_charpoly {A : Matrix n n F}
    (hchar : (Matrix.charpoly A).Splits) :
    drazinPowerSeq A =
      thetaZeroMatrix A + fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 :=
  drazinPowerSeq_eq_thetaZeroMatrix_add (splits_minpoly_of_splits_charpoly hchar)

/-- **Theorem 4.1** expressed directly via the entrywise operator `matrixThetaZeroLinearMap`
applied to $\pmb{A}$. -/
theorem drazinPowerSeq_eq_matrixThetaZeroLinearMap_add {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    drazinPowerSeq A =
      (fun k ↦ Matrix.of fun r c ↦
        ((matrixThetaZeroLinearMap F n (matrixPowerSeqRecMatrix hsplit) r c : recSubspace F) :
          ℕ → F) k) +
        fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  rw [matrixThetaZeroLinearMap_matrixPowerSeq hsplit]
  exact drazinPowerSeq_eq_thetaZeroMatrix_add hsplit

end Theorem41

/-! ### Remarks 4.2 and 4.3 -/

section Remarks42_43

/-- **Remark 4.2** (splitting over the algebraic closure of the fraction field): for any integral
domain $R$ and any square matrix $A \in \mathrm{Matrix}\;n\;n\;R$, the image of $A$ over
$K = \overline{\mathrm{Frac}(R)}$ has splitting characteristic polynomial. -/
theorem splits_charpoly_map_algebraicClosure_fractionRing {R n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (Matrix.charpoly (A.map (algebraMap R (AlgebraicClosure (FractionRing R))))).Splits :=
  IsAlgClosed.splits _

/-- **Remark 4.2**: Theorem 4.1 holds for any square matrix $A$ over an integral domain $R$ upon
passing to $K = \overline{\mathrm{Frac}(R)}$. -/
theorem drazinPowerSeq_map_algebraicClosure_fractionRing {R n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    let K := AlgebraicClosure (FractionRing R)
    let A_K : Matrix n n K := A.map (algebraMap R K)
    drazinPowerSeq A_K =
      thetaZeroMatrix A_K + fun k ↦ deltaSeq K 0 k • matrixSpectralProj A_K 0 :=
  drazinPowerSeq_eq_thetaZeroMatrix_add_of_charpoly
    (splits_charpoly_map_algebraicClosure_fractionRing A)

/-- **Remark 4.3** (evaluating at $k = 1$): $A_d = \widetilde{\theta}_0(\pmb{A})_1$. -/
theorem drazinInverse_eq_thetaZeroMatrix_one {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    drazinInverse A = thetaZeroMatrix A 1 := by
  simpa [drazinPowerSeq_apply] using congrFun (drazinPowerSeq_eq_thetaZeroMatrix_add hsplit) 1

/-- **Remark 4.3** (explicit spectral expansion of the Drazin inverse):
$A_d = \sum_{j=1}^p \pi_j \sum_{i=0}^m (-1)^i \lambda_j^{-i-1} (A - \lambda_j I_q)^i$. -/
theorem drazinInverse_eq_sum_spectralProj {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    drazinInverse A =
      ∑ μ ∈ nonzeroSpectrum A,
        matrixSpectralProj A μ *
          ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
            ((-1 : F) ^ i * (μ ^ (i + 1))⁻¹) • (A - Matrix.scalar n μ) ^ i := by
  have hdb : ∀ i : ℕ, dualBinomSeq F i 1 = (-1 : F) ^ i := fun i ↦ by
    rw [dualBinomSeq_apply, show Ring.choose (-((1 : ℕ) : ℤ)) i = (-1 : ℤ) ^ i by
      rw [Nat.cast_one, Ring.choose_neg', Ring.multichoose_one, Units.smul_def, smul_eq_mul,
        mul_one, Int.negOnePow_def]; simp]; simp
  rw [drazinInverse_eq_thetaZeroMatrix_one hsplit, thetaZeroMatrix_apply]
  trans ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1), ∑ μ ∈ nonzeroSpectrum A,
      matrixSpectralProj A μ *
        (((-1 : F) ^ i * (μ ^ (i + 1))⁻¹) • (A - Matrix.scalar n μ) ^ i)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdb, dualMatrixPCfCoeff_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [geomSeq_apply, pow_one, smul_smul, mul_smul_comm, pow_succ, _root_.mul_inv_rev,
      (commute_proj_pow_sub_scalar A μ μ i).symm.eq]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ ↦ (Finset.mul_sum _ _ _).symm

end Remarks42_43

/-! ### Theorem 4.4: Polynomial Basis Representations in Characteristic Zero -/

section Theorem44

variable {F : Type*}

/-- The $j$-th binomial polynomial $Q_j(X) = \frac{1}{j!} X(X-1)\cdots(X-j+1) \in F[X]$. -/
noncomputable def binomPoly (F : Type*) [Field F] (j : ℕ) : F[X] :=
  (j.factorial : F)⁻¹ • descPochhammer F j

theorem binomPoly_def (F : Type*) [Field F] (j : ℕ) :
    binomPoly F j = (j.factorial : F)⁻¹ • descPochhammer F j := by rfl

/-- In characteristic $0$, $Q_j(k) = \binom{k}{j} = (\Lambda_j)_k$ for all $k \in \mathbb{N}$. -/
theorem binomPoly_eval_natCast [Field F] [CharZero F] (j k : ℕ) :
    (binomPoly F j).eval (k : F) = binomSeq F j k := by
  rw [binomPoly_def, Polynomial.eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul, binomSeq_apply]

/-- In characteristic $0$, $Q_j(-k) = \binom{-k}{j} = (\widetilde{\Lambda}_j)_k$ for all
$k \in \mathbb{N}$. -/
theorem binomPoly_eval_neg_natCast [Field F] [CharZero F] (j k : ℕ) :
    (binomPoly F j).eval (-(k : F)) = dualBinomSeq F j k := by
  have hsmeval : ∀ (m : ℕ) (x : F), (descPochhammer ℤ m).smeval x = (descPochhammer F m).eval x :=
    fun m x ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_natCast]
        simp [pow_one, pow_zero, nsmul_eq_mul]
  rw [binomPoly_def, Polynomial.eval_smul, ← hsmeval, ← Ring.choose_eq_smul, dualBinomSeq_apply]
  simpa using (Ring.map_choose (Int.castRingHom F) (-(k : ℤ)) j).symm

/-- Over a field of characteristic $0$, two polynomials that agree on all natural numbers are
equal. -/
theorem poly_eq_of_eval_natCast_eq [Field F] [CharZero F] {P Q : F[X]}
    (h : ∀ k : ℕ, P.eval (k : F) = Q.eval (k : F)) : P = Q := by
  classical
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : ({x : F | (P - Q).IsRoot x}).Infinite :=
    (Set.infinite_range_of_injective Nat.cast_injective).mono (by
      rintro _ ⟨k, rfl⟩; simp [Polynomial.IsRoot, h k])
  exact hinf (by
    rw [show {x : F | (P - Q).IsRoot x} = ((P - Q).roots.toFinset : Set F) by ext x; simp [hsub]]
    exact Finset.finite_toSet _)

/-- **Theorem 4.4 (1)** (existence and uniqueness): in characteristic $0$, every sequence
$h \in F\langle\mathcal{T}\rangle$ is given by a unique polynomial $P \in F[X]$ via
$h(k) = P(k)$. -/
theorem existsUnique_poly_of_mem_binomSubspace [Field F] [CharZero F] {h : ℕ → F}
    (hh : h ∈ binomSubspace F) : ∃! P : F[X], h = fun k : ℕ ↦ P.eval (k : F) := by
  have hex : ∃ P : F[X], h = fun k : ℕ ↦ P.eval (k : F) := by
    rw [binomSubspace_def] at hh
    refine Submodule.span_induction ?_ ⟨0, by ext; simp⟩ ?_ ?_ hh
    · intro s hs; obtain ⟨j, rfl⟩ := mem_binomSeqSet_iff.mp hs
      exact ⟨binomPoly F j, by ext k; exact (binomPoly_eval_natCast j k).symm⟩
    · rintro _ _ _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩; exact ⟨P₁ + P₂, by ext k; simp⟩
    · rintro c _ _ ⟨P, rfl⟩; exact ⟨c • P, by ext k; simp⟩
  obtain ⟨P, hP⟩ := hex
  exact ⟨P, hP, fun Q hQ ↦ poly_eq_of_eval_natCast_eq fun k ↦
    (congrFun hQ k).symm.trans (congrFun hP k)⟩

/-- **Theorem 4.4 (1)**: in characteristic $0$, every sequence
$h \in F\langle\mathcal{T}\rangle$ has a polynomial $P \in F[X]$ with $h = (P(k))_{k \ge 0}$. -/
theorem exists_poly_of_mem_binomSubspace [Field F] [CharZero F] {h : ℕ → F}
    (hh : h ∈ binomSubspace F) : ∃ P : F[X], h = fun k : ℕ ↦ P.eval (k : F) :=
  (existsUnique_poly_of_mem_binomSubspace hh).exists

/-- In characteristic $0$, every polynomial sequence $(P(k))_{k \ge 0}$ belongs to
$F\langle\mathcal{T}\rangle$. -/
theorem poly_eval_mem_binomSubalgebra [Field F] [CharZero F] (P : F[X]) :
    (fun k : ℕ ↦ P.eval (k : F)) ∈ binomSubalgebra F := by
  rw [← adjoin_gammaSeq_eq_binomSubalgebra F,
    show (fun k : ℕ ↦ P.eval (k : F)) = Polynomial.aeval (gammaSeq F) P from funext fun k ↦ by
      have h := (Polynomial.aeval_algHom_apply
        (Pi.evalAlgHom F (fun _ : ℕ ↦ F) k) (gammaSeq F) P).symm
      simp only [Pi.evalAlgHom_apply, gammaSeq_apply] at h
      rw [h, Polynomial.aeval_def]; exact Polynomial.eval₂_id.symm]
  exact Polynomial.aeval_mem_adjoin_singleton F (gammaSeq F)

/-- **Theorem 4.4 (2)** on $F\langle\mathcal{T}\rangle$: for any polynomial $P \in F[X]$,
$\chi((P(k))_{k \ge 0}) = (P(-k))_{k \ge 0}$. -/
theorem chiAlgEquiv_eq_poly_eval_neg [Field F] [CharZero F] (P : F[X]) :
    (chiAlgEquiv F ⟨fun k : ℕ ↦ P.eval (k : F), poly_eval_mem_binomSubalgebra P⟩ : ℕ → F) =
      fun k : ℕ ↦ P.eval (-(k : F)) := by
  set u : binomSubalgebra F := ⟨fun k : ℕ ↦ P.eval (k : F), poly_eval_mem_binomSubalgebra P⟩
  set c := (binomBasis F).repr u
  have hrepr : u = ∑ j ∈ c.support, c j • binomBasis F j := by
    have h := (binomBasis F).linearCombination_repr u
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h; exact h.symm
  let Q : F[X] := ∑ j ∈ c.support, c j • binomPoly F j
  have hPQ : P = Q := poly_eq_of_eval_natCast_eq fun k ↦ by
    have hval := congrFun (congrArg (binomSubalgebra F).val hrepr) k
    rw [map_sum] at hval
    simp only [u, Subalgebra.coe_val, Finset.sum_apply, map_smul, Pi.smul_apply, binomBasis_apply,
      smul_eq_mul] at hval
    rw [hval, show Q.eval (k : F) = (Polynomial.evalRingHom (k : F)) Q from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [Polynomial.coe_evalRingHom, binomPoly_eval_natCast]
  have hchi : (chiAlgEquiv F u : ℕ → F) = ∑ j ∈ c.support, c j • dualBinomSeq F j := by
    rw [show (chiAlgEquiv F u : ℕ → F) = (binomSubalgebra F).val (chiAlgEquiv F u) from rfl,
      hrepr, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]; simp
  ext k
  rw [hchi, hPQ, show Q.eval (-(k : F)) = (Polynomial.evalRingHom (-(k : F))) Q from rfl, map_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Polynomial.coe_evalRingHom, binomPoly_eval_neg_natCast]

/-- **Theorem 4.4 (2)** on $F_{\mathcal{S}^*}[\mathcal{T}]$:
$\widetilde{\theta}((P(k))_{k \ge 0}) = (P(-k))_{k \ge 0}$. -/
theorem seqThetaGeomAlgEquiv_eq_poly_eval_neg [Field F] [CharZero F] (P : F[X]) :
    (seqThetaGeomAlgEquiv F ⟨fun k : ℕ ↦ P.eval (k : F), by
      rw [geomBinomSubalgebra_def]
      exact (le_sup_right : binomSubalgebra F ≤ _) (poly_eval_mem_binomSubalgebra P)⟩ : ℕ → F) =
      fun k : ℕ ↦ P.eval (-(k : F)) := by
  rw [seqThetaGeomAlgEquiv_binom F ⟨fun k : ℕ ↦ P.eval (k : F), poly_eval_mem_binomSubalgebra P⟩,
    chiAlgEquiv_eq_poly_eval_neg P]

/-- **Theorem 4.4 (2)** on $F_{\mathcal{S}}[\mathcal{T}]$:
$\theta_0((P(k))_{k \ge 0}) = (P(-k))_{k \ge 0}$. -/
theorem seqThetaZeroLinearMap_eq_poly_eval_neg [Field F] [CharZero F] (P : F[X]) :
    (seqThetaZeroLinearMap F ⟨fun k : ℕ ↦ P.eval (k : F), by
      rw [recSubspace_def]
      exact Submodule.mem_sup_right <| by
        rw [← geomBinomSubalgebra_toSubmodule_eq, Subalgebra.mem_toSubmodule,
          geomBinomSubalgebra_def]
        exact (le_sup_right : binomSubalgebra F ≤ _) (poly_eval_mem_binomSubalgebra P)⟩ : ℕ → F) =
      fun k : ℕ ↦ P.eval (-(k : F)) := by
  rw [seqThetaZeroLinearMap_eq_of_decomp F (v := 0)
      (w := ⟨fun k : ℕ ↦ P.eval (k : F), by
        rw [geomBinomSubalgebra_def]
        exact (le_sup_right : binomSubalgebra F ≤ _) (poly_eval_mem_binomSubalgebra P)⟩)
      (by simp), seqThetaGeomAlgEquiv_eq_poly_eval_neg P]

/-- Existence of the $(\mathcal{S}^*, \mathcal{H})$-representation for any split matrix $A$ and
any $F_{\mathcal{S}^*}$-basis $\mathcal{H} = (H_i)_{i \in \mathbb{N}}$ of
$F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem exists_matrixPCf_repr_of_basis {n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (H : Module.Basis ℕ (geomSubalgebra F) (geomBinomSubalgebra F))
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    ∃ (m : ℕ) (B : ℕ → Matrix n n (geomSubalgebra F)),
      matrixPowerSeq A = matrixNonGeomPart A +
        fun k ↦ ∑ i ∈ Finset.range (m + 1), (H i : ℕ → F) k • geomMatrixToSeq (B i) k := by
  classical
  let gEntry (r c : n) : geomBinomSubalgebra F := ⟨fun k ↦ matrixGeomPart A k r c, by
    rw [← Subalgebra.mem_toSubmodule, geomBinomSubalgebra_toSubmodule_eq]
    exact isPurelyGeometric_iff.mp
      (isPurelyGeometricMatrixSeq_iff.mp (isPurelyGeometricMatrixSeq_matrixGeomPart A) r c)⟩
  let m : ℕ := (Finset.univ.biUnion fun p : n × n ↦ (H.repr (gEntry p.1 p.2)).support).sup id
  refine ⟨m, fun i ↦ Matrix.of fun r c ↦ H.repr (gEntry r c) i, ?_⟩
  rw [matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit]; congr 1; ext k r c
  have hrepr : gEntry r c =
      ∑ i ∈ (H.repr (gEntry r c)).support, (H.repr (gEntry r c) i) • H i := by
    have h := H.linearCombination_repr (gEntry r c)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h; exact h.symm
  have hval := congrFun (congrArg (geomBinomSubalgebra F).val hrepr) k
  rw [map_sum] at hval
  simp only [gEntry, Subalgebra.coe_val, geomSubalgebra_smul_geomBinomSubalgebra_val,
    Finset.sum_apply, Pi.mul_apply] at hval
  rw [hval]
  simp only [Matrix.sum_apply, Matrix.smul_apply, geomMatrixToSeq_apply, Matrix.of_apply,
    smul_eq_mul]
  have hsub : (H.repr (gEntry r c)).support ⊆ Finset.range (m + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le <|
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, hi⟩))
  calc (∑ x ∈ (H.repr (gEntry r c)).support,
          ((H.repr (gEntry r c) x : ℕ → F) k * (H x : ℕ → F) k))
      = ∑ x ∈ Finset.range (m + 1),
          ((H.repr (gEntry r c) x : ℕ → F) k * (H x : ℕ → F) k) := by
        refine Finset.sum_subset hsub fun i _ hni ↦ ?_
        have hzero : H.repr (gEntry r c) i = 0 := Finsupp.notMem_support_iff.mp hni
        simp [hzero]
    _ = ∑ x ∈ Finset.range (m + 1),
          (H x : ℕ → F) k * (H.repr (gEntry r c) x : ℕ → F) k :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Theorem 4.4 (3)** (general polynomial representation): whenever
$\pmb{A} = N(A) + \sum_{i=0}^m \mathcal{B}_i (P_i(k))_k$ with $\mathcal{B}_i \in
\mathbf{M}_q(F_{\mathcal{S}^*})$ and $P_i \in F[X]$, plugging $-k$ for $k$ in the geometric part
yields $\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem drazinPowerSeq_sub_deltaZero_of_poly_repr {n : Type*} [Field F] [CharZero F]
    [Fintype n] [DecidableEq n] {A : Matrix n n F} (hsplit : (minpoly F A).Splits) {m : ℕ}
    (B : ℕ → Matrix n n (geomSubalgebra F)) (P : ℕ → F[X])
    (hrepr : matrixPowerSeq A = matrixNonGeomPart A +
      fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), (P i).eval (k : F) • geomMatrixToSeq (B i) k) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1),
        (P i).eval (-(k : F)) • thetaMatrixSeq F n (B i) k) =
      drazinPowerSeq A - fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  rw [← eq_sub_of_add_eq (drazinPowerSeq_eq_thetaZeroMatrix_add hsplit).symm,
    ← matrixThetaZeroLinearMap_matrixPowerSeq hsplit]
  ext k r c; rw [Matrix.of_apply, matrixThetaZeroLinearMap_apply]
  let v : nonGeomSubspace F := ⟨fun t ↦ matrixNonGeomPart A t r c,
    isMatrixNonGeomSeq_iff.mp (isMatrixNonGeomSeq_matrixNonGeomPart A) r c⟩
  let w : geomBinomSubalgebra F := ∑ i ∈ Finset.range (m + 1),
    inclBinom F ⟨fun t : ℕ ↦ (P i).eval (t : F), poly_eval_mem_binomSubalgebra (P i)⟩ *
      inclGeom F (B i r c)
  have hdecomp : (matrixPowerSeqRecMatrix hsplit r c : ℕ → F) = (v : ℕ → F) + (w : ℕ → F) := by
    ext t
    have ht := congrFun (congrFun (congrFun hrepr t) r) c
    simp only [matrixPowerSeqRecMatrix, Matrix.of_apply, Pi.add_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, geomMatrixToSeq_apply, smul_eq_mul] at ht ⊢
    rw [ht, show (w : ℕ → F) = (geomBinomSubalgebra F).val w from rfl, map_sum]
    simp [v, inclBinom, inclGeom]
  have hw_act : (seqThetaGeomAlgEquiv F w : ℕ → F) = ∑ i ∈ Finset.range (m + 1),
      (fun t : ℕ ↦ (P i).eval (-(t : F))) * (thetaAlgEquiv F (B i r c) : ℕ → F) := by
    rw [show (seqThetaGeomAlgEquiv F w : ℕ → F) =
      (geomBinomSubalgebra F).val (seqThetaGeomAlgEquiv F w) from rfl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (seqThetaGeomAlgEquiv_eq_poly_eval_neg (P i))
      (seqThetaGeomAlgEquiv_geom F (B i r c))
  rw [congrFun (seqThetaZeroLinearMap_eq_of_decomp F hdecomp) k, hw_act]
  simp [Matrix.sum_apply, Matrix.smul_apply, thetaMatrixSeq_apply]

/-- **Theorem 4.4 (3)** (basis statement): for any $F_{\mathcal{S}^*}$-basis
$\mathcal{H} = (H_i)_{i \in \mathbb{N}}$ of $F_{\mathcal{S}^*}[\mathcal{T}]$ contained in
$F\langle\mathcal{T}\rangle$, with associated polynomials $P_i \in F[X]$ satisfying
$H_i = (P_i(k))_{k \ge 0}$, plugging $-k$ for $k$ in the $(\mathcal{S}^*, \mathcal{H})$-geometric
part of a split matrix $A$ yields $\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem drazinPowerSeq_sub_deltaZero_of_poly_basis_repr {n : Type*} [Field F] [CharZero F]
    [Fintype n] [DecidableEq n]
    (H : Module.Basis ℕ (geomSubalgebra F) (geomBinomSubalgebra F))
    (P : ℕ → F[X]) (hP : ∀ i : ℕ, (H i : ℕ → F) = fun k : ℕ ↦ (P i).eval (k : F))
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) {m : ℕ}
    (B : ℕ → Matrix n n (geomSubalgebra F))
    (hrepr : matrixPowerSeq A = matrixNonGeomPart A +
      fun k ↦ ∑ i ∈ Finset.range (m + 1), (H i : ℕ → F) k • geomMatrixToSeq (B i) k) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1),
        (P i).eval (-(k : F)) • thetaMatrixSeq F n (B i) k) =
      drazinPowerSeq A - fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  refine drazinPowerSeq_sub_deltaZero_of_poly_repr hsplit B P ?_
  rw [hrepr]; congr 1; ext k r c
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hP i]

/-- Uniqueness of the $(\mathcal{S}^*, \mathcal{H})$-representation for any
$F_{\mathcal{S}^*}$-basis $\mathcal{H} = (H_i)_{i \in \mathbb{N}}$ of
$F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem matrixPCf_repr_of_basis_unique {n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (H : Module.Basis ℕ (geomSubalgebra F) (geomBinomSubalgebra F))
    {A : Matrix n n F} {m₁ m₂ : ℕ}
    {B₁ B₂ : ℕ → Matrix n n (geomSubalgebra F)}
    (h₁ : matrixPowerSeq A = matrixNonGeomPart A +
      fun k ↦ ∑ i ∈ Finset.range (m₁ + 1), (H i : ℕ → F) k • geomMatrixToSeq (B₁ i) k)
    (h₂ : matrixPowerSeq A = matrixNonGeomPart A +
      fun k ↦ ∑ i ∈ Finset.range (m₂ + 1), (H i : ℕ → F) k • geomMatrixToSeq (B₂ i) k) :
    ∀ i : ℕ, (if i ≤ m₁ then B₁ i else 0) = (if i ≤ m₂ then B₂ i else 0) := by
  intro i
  ext r c k
  let C₁ : ℕ → geomSubalgebra F := fun j ↦ if j ≤ m₁ then B₁ j r c else 0
  let C₂ : ℕ → geomSubalgebra F := fun j ↦ if j ≤ m₂ then B₂ j r c else 0
  let M := max m₁ m₂
  have hsum : ∑ j ∈ Finset.range (M + 1), (C₁ j - C₂ j) • H j = 0 := by
    apply Subtype.ext
    rw [show ((∑ j ∈ Finset.range (M + 1), (C₁ j - C₂ j) • H j : geomBinomSubalgebra F) :
        ℕ → F) = (geomBinomSubalgebra F).val _ from rfl, map_sum]
    ext t
    simp only [Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    have hdiff := congrFun (congrFun (congrFun (add_left_cancel (h₁.symm.trans h₂)) t) r) c
    simp only [Matrix.sum_apply, Matrix.smul_apply, geomMatrixToSeq_apply, smul_eq_mul] at hdiff
    have hs1 : ∑ j ∈ Finset.range (m₁ + 1), (H j : ℕ → F) t * (B₁ j r c : ℕ → F) t =
        ∑ j ∈ Finset.range (M + 1), (C₁ j : ℕ → F) t * (H j : ℕ → F) t := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega : m₁ + 1 ≤ M + 1)) fun j hj hnj ↦ ?_)
      · rw [Finset.mem_range] at hj
        have hjm : j ≤ m₁ := by omega
        simp [C₁, hjm, mul_comm]
      · rw [Finset.mem_range] at hj hnj
        have hjm : ¬ j ≤ m₁ := by omega
        simp [C₁, hjm]
    have hs2 : ∑ j ∈ Finset.range (m₂ + 1), (H j : ℕ → F) t * (B₂ j r c : ℕ → F) t =
        ∑ j ∈ Finset.range (M + 1), (C₂ j : ℕ → F) t * (H j : ℕ → F) t := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega : m₂ + 1 ≤ M + 1)) fun j hj hnj ↦ ?_)
      · rw [Finset.mem_range] at hj
        have hjm : j ≤ m₂ := by omega
        simp [C₂, hjm, mul_comm]
      · rw [Finset.mem_range] at hj hnj
        have hjm : ¬ j ≤ m₂ := by omega
        simp [C₂, hjm]
    rw [hs1, hs2] at hdiff
    have h0 : (∑ j ∈ Finset.range (M + 1), (geomBinomSubalgebra F).val ((C₁ j - C₂ j) • H j) t) =
        (∑ j ∈ Finset.range (M + 1), (C₁ j : ℕ → F) t * (H j : ℕ → F) t) -
          (∑ j ∈ Finset.range (M + 1), (C₂ j : ℕ → F) t * (H j : ℕ → F) t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (((C₁ j - C₂ j) • H j : geomBinomSubalgebra F) : ℕ → F) t = _
      simp only [geomSubalgebra_smul_geomBinomSubalgebra_val, Pi.mul_apply,
        AddSubgroupClass.coe_sub, Pi.sub_apply, sub_mul]
    rw [h0, hdiff, sub_self]
  by_cases hi : i ≤ M
  · have hcoeff := (linearIndependent_iff'.mp H.linearIndependent) (Finset.range (M + 1))
      (fun j ↦ C₁ j - C₂ j) hsum i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hceq := congrFun (congrArg (geomSubalgebra F).val (sub_eq_zero.mp hcoeff)) k
    by_cases hi1 : i ≤ m₁ <;> by_cases hi2 : i ≤ m₂
    · simp only [C₁, C₂, hi1, hi2, ↓reduceIte] at hceq ⊢; exact hceq
    · simp only [C₁, C₂, hi1, hi2, ↓reduceIte] at hceq ⊢
      exact hceq
    · simp only [C₁, C₂, hi1, hi2, ↓reduceIte] at hceq ⊢
      exact hceq
    · simp [hi1, hi2]
  · have hm1 : ¬ i ≤ m₁ := by omega
    have hm2 : ¬ i ≤ m₂ := by omega
    simp [hm1, hm2]

/-- **Theorem 4.4 (1)–(2)** for any $F_{\mathcal{S}^*}$-basis $\mathcal{H}$ of
$F_{\mathcal{S}^*}[\mathcal{T}]$ contained in $F\langle\mathcal{T}\rangle$: there exists a
unique polynomial family $P_i \in F[X]$ with $H_i = (P_i(k))_{k \ge 0}$, and
$\widetilde{\theta}(H_i) = (P_i(-k))_{k \ge 0}$. -/
theorem existsUnique_poly_of_binom_basis [Field F] [CharZero F]
    (H : Module.Basis ℕ (geomSubalgebra F) (geomBinomSubalgebra F))
    (hH : ∀ i : ℕ, (H i : ℕ → F) ∈ binomSubspace F) :
    ∃! P : ℕ → F[X],
      (∀ i : ℕ, (H i : ℕ → F) = fun k : ℕ ↦ (P i).eval (k : F)) ∧
        (∀ i : ℕ, (seqThetaGeomAlgEquiv F (H i) : ℕ → F) =
          fun k : ℕ ↦ (P i).eval (-(k : F))) := by
  have h1 : ∀ i : ℕ, ∃! p : F[X], (H i : ℕ → F) = fun k : ℕ ↦ p.eval (k : F) :=
    fun i ↦ existsUnique_poly_of_mem_binomSubspace (hH i)
  choose P hP hPuniq using h1
  have hneg : ∀ i : ℕ, (seqThetaGeomAlgEquiv F (H i) : ℕ → F) =
      fun k : ℕ ↦ (P i).eval (-(k : F)) := fun i ↦ by
    have heq : H i = ⟨fun k : ℕ ↦ (P i).eval (k : F), by
        rw [geomBinomSubalgebra_def]
        exact (le_sup_right : binomSubalgebra F ≤ _) (poly_eval_mem_binomSubalgebra (P i))⟩ :=
      Subtype.ext (hP i)
    rw [heq]
    exact seqThetaGeomAlgEquiv_eq_poly_eval_neg (P i)
  refine ⟨P, ⟨hP, hneg⟩, fun Q ⟨hQ, _⟩ ↦ funext fun i ↦ hPuniq i (Q i) (hQ i)⟩

/-- **Theorem 4.4 (3)** (basis statement from $\mathcal{H} \subseteq F\langle\mathcal{T}
\rangle$ directly): without external polynomial parameters, plugging $-k$ for $k$ in the
$(\mathcal{S}^*, \mathcal{H})$-geometric part yields $\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem drazinPowerSeq_sub_deltaZero_of_binom_basis {n : Type*} [Field F] [CharZero F]
    [Fintype n] [DecidableEq n]
    (H : Module.Basis ℕ (geomSubalgebra F) (geomBinomSubalgebra F))
    (hH : ∀ i : ℕ, (H i : ℕ → F) ∈ binomSubspace F)
    {A : Matrix n n F} (hsplit : (minpoly F A).Splits) {m : ℕ}
    (B : ℕ → Matrix n n (geomSubalgebra F))
    (hrepr : matrixPowerSeq A = matrixNonGeomPart A +
      fun k ↦ ∑ i ∈ Finset.range (m + 1), (H i : ℕ → F) k • geomMatrixToSeq (B i) k) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1),
        (seqThetaGeomAlgEquiv F (H i) : ℕ → F) k • thetaMatrixSeq F n (B i) k) =
      drazinPowerSeq A - fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  obtain ⟨P, ⟨hP, hPneg⟩, _⟩ := existsUnique_poly_of_binom_basis H hH
  have h := drazinPowerSeq_sub_deltaZero_of_poly_basis_repr H P hP hsplit B hrepr
  rw [← h]
  ext k r c
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hPneg i]

end Theorem44

/-! ### Theorem 4.5: Power Basis $\mathcal{H} = (\Gamma^i)_{i \ge 0}$ and Stirling Numbers -/

section Theorem45

/-- Stirling-number-of-the-second-kind expansion of $\Gamma^i$ in the binomial basis $\mathcal{T}$:
$\Gamma^i = \sum_{j=0}^i j!\, S(i, j)\, \Lambda_j$. -/
theorem gammaSeq_pow_eq_sum_stirlingSecond_binomSeq (F : Type*) [CommSemiring F] (i : ℕ) :
    (gammaSeq F) ^ i =
      ∑ j ∈ Finset.range (i + 1),
        ((j.factorial * Nat.stirlingSecond i j : ℕ) : F) • binomSeq F j := by
  ext k
  simp only [Pi.pow_apply, gammaSeq_apply, Finset.sum_apply, Pi.smul_apply, binomSeq_apply,
    smul_eq_mul]
  have hnat : k ^ i =
      ∑ j ∈ Finset.range (i + 1), (j.factorial * Nat.stirlingSecond i j) * Nat.choose k j := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → F) hnat

private lemma gammaSeq_pow_mem_binomSubspace (F : Type*) [CommSemiring F] (i : ℕ) :
    (gammaSeq F) ^ i ∈ binomSubspace F := by
  rw [gammaSeq_pow_eq_sum_stirlingSecond_binomSeq, binomSubspace_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_binomSeqSet_iff.mpr ⟨j, rfl⟩))

/-- The $F_{\mathcal{S}^*}$-basis $\mathcal{H} = (\Gamma^i)_{i \in \mathbb{N}}$ of the free
$F_{\mathcal{S}^*}$-module $F_{\mathcal{S}^*}[\mathcal{T}]$ in characteristic $0$. -/
noncomputable def gammaPowBasis (F : Type*) [Field F] [CharZero F] :
    Module.Basis ℕ (geomSubalgebra F) (geomBinomSubalgebra F) := by
  let v : ℕ → geomBinomSubalgebra F := fun i ↦ ⟨(gammaSeq F) ^ i, by
    rw [geomBinomSubalgebra_def]
    exact (le_sup_right : binomSubalgebra F ≤ _) (by
      rw [← Subalgebra.mem_toSubmodule, binomSubalgebra_toSubmodule_eq]
      exact gammaSeq_pow_mem_binomSubspace F i)⟩
  have hli : LinearIndependent (geomSubalgebra F) v := by
    rw [linearIndependent_iff']; intro s c hc i hi
    let p : (geomSubalgebra F)[X] := ∑ j ∈ s, Polynomial.C (c j) * X ^ j
    have hp : Polynomial.aeval (gammaSeq F) p = 0 := by
      have hval := congrArg (geomBinomSubalgebra F).val hc
      rw [map_sum, map_zero] at hval
      simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      simpa [v] using hval
    have hp0 : p = 0 := by
      by_contra hne; exact transcendental_gammaSeq_geomSubalgebra F ⟨p, hne, hp⟩
    have hcoeff : p.coeff i = c i := by
      rw [show p.coeff i = (Polynomial.lcoeff (geomSubalgebra F) i) p from rfl, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji)
        (fun hni ↦ absurd hi hni), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [← hcoeff, hp0, Polynomial.coeff_zero]
  have hspan : ⊤ ≤ Submodule.span (geomSubalgebra F) (Set.range v) := fun x _ ↦ by
    have hbin : ∀ j, inclBinom F (binomBasis F j) ∈
        Submodule.span (geomSubalgebra F) (Set.range v) := fun j ↦ by
      rw [show inclBinom F (binomBasis F j) = ∑ r ∈ Finset.range ((binomPoly F j).natDegree + 1),
          (algebraMap F (geomSubalgebra F) ((binomPoly F j).coeff r)) • v r from
        Subtype.ext <| funext fun k ↦ by
          rw [show (inclBinom F (binomBasis F j) : ℕ → F) k = binomSeq F j k by simp [inclBinom],
            show ((∑ r ∈ Finset.range ((binomPoly F j).natDegree + 1),
              (algebraMap F (geomSubalgebra F) ((binomPoly F j).coeff r)) • v r :
              geomBinomSubalgebra F) : ℕ → F) k = ((geomBinomSubalgebra F).val _) k from rfl,
            map_sum, Finset.sum_apply, ← binomPoly_eval_natCast j k, Polynomial.eval_eq_sum_range]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [v]]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hxrepr : x = ∑ p ∈ ((geomBinomBasis F).repr x).support,
        ((geomBinomBasis F).repr x p) • geomBinomBasis F p := by
      have h := (geomBinomBasis F).linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h; exact h.symm
    rw [hxrepr]
    refine Submodule.sum_mem _ fun ⟨j, a⟩ _ ↦ ?_
    rw [show ((geomBinomBasis F).repr x (j, a)) • geomBinomBasis F (j, a) =
        (algebraMap F (geomSubalgebra F) ((geomBinomBasis F).repr x (j, a)) *
          geomSubalgebra_basis F a) • inclBinom F (binomBasis F j) from
      Subtype.ext (by ext k; simp [inclBinom]; ring)]
    exact Submodule.smul_mem _ _ (hbin j)
  exact Module.Basis.mk hli hspan

@[simp]
theorem gammaPowBasis_apply (F : Type*) [Field F] [CharZero F] (i : ℕ) :
    (gammaPowBasis F i : ℕ → F) = (gammaSeq F) ^ i := by simp [gammaPowBasis]

/-- Every element $\Gamma^i$ of `gammaPowBasis F` lies in $F\langle\mathcal{T}\rangle$. -/
theorem gammaPowBasis_mem_binomSubspace (F : Type*) [Field F] [CharZero F] (i : ℕ) :
    (gammaPowBasis F i : ℕ → F) ∈ binomSubspace F := by
  rw [gammaPowBasis_apply]; exact gammaSeq_pow_mem_binomSubspace F i

/-- **Theorem 4.5**: over a field $F$ of characteristic $0$, if a split matrix $A$ has
$(\mathcal{S}^*, (\Gamma^i)_{i \ge 0})$-representation
$\pmb{A} = N(A) + \sum_{i=0}^m \mathcal{B}_i \Gamma^i$ with
$\mathcal{B}_i \in \mathbf{M}_q(F_{\mathcal{S}^*})$, then plugging $-k$ for $k$ in the geometric
part yields $\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem drazinPowerSeq_sub_deltaZero_of_gammaPow_repr {F n : Type*} [Field F] [CharZero F]
    [Fintype n] [DecidableEq n] {A : Matrix n n F} (hsplit : (minpoly F A).Splits) {m : ℕ}
    (B : ℕ → Matrix n n (geomSubalgebra F))
    (hrepr : matrixPowerSeq A = matrixNonGeomPart A +
      fun k ↦ ∑ i ∈ Finset.range (m + 1), ((gammaSeq F) ^ i) k • geomMatrixToSeq (B i) k) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), (-(k : F)) ^ i • thetaMatrixSeq F n (B i) k) =
      drazinPowerSeq A - fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  have h := drazinPowerSeq_sub_deltaZero_of_poly_basis_repr (m := m) (gammaPowBasis F)
    (fun i ↦ (X : F[X]) ^ i) (fun i ↦ by ext k; simp) hsplit B
    (by rw [hrepr]; congr 1; ext k r c; simp)
  simpa using h

/-- Existence and Drazin evaluation for the $(\mathcal{S}^*, (\Gamma^i)_{i \ge 0})$-representation
of any split matrix over a field of characteristic $0$ (Theorem 4.5). -/
theorem exists_gammaPow_repr_and_drazinPowerSeq_sub_deltaZero {F n : Type*} [Field F] [CharZero F]
    [Fintype n] [DecidableEq n] {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    ∃ (m : ℕ) (B : ℕ → Matrix n n (geomSubalgebra F)),
      (matrixPowerSeq A = matrixNonGeomPart A +
        fun k ↦ ∑ i ∈ Finset.range (m + 1), ((gammaSeq F) ^ i) k • geomMatrixToSeq (B i) k) ∧
      (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), (-(k : F)) ^ i • thetaMatrixSeq F n (B i) k) =
        drazinPowerSeq A - fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0 := by
  obtain ⟨m, B, hrepr⟩ := exists_matrixPCf_repr_of_basis (gammaPowBasis F) hsplit
  have hrepr' : matrixPowerSeq A = matrixNonGeomPart A +
      fun k ↦ ∑ i ∈ Finset.range (m + 1), ((gammaSeq F) ^ i) k • geomMatrixToSeq (B i) k := by
    rw [hrepr]; congr 1; ext k r c; simp
  exact ⟨m, B, hrepr', drazinPowerSeq_sub_deltaZero_of_gammaPow_repr hsplit B hrepr'⟩

end Theorem45

end Papers.arxiv_2007_10199

end
