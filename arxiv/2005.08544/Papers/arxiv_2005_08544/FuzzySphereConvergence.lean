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

public import Papers.arxiv_2005_08544.FuzzySphereEstimates
public import Papers.arxiv_2005_08544.SU2Isotypic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Fuzzy-Sphere Approximation Estimate and Gromov–Hausdorff Convergence

This module completes Section 3.3 of Walter D. van Suijlekom, *Gromov--Hausdorff convergence of
state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- **Section 1 (Berezin transform & isotypic eigenvalues)**: Defines the operator-level Berezin
  transform `fuzzyBerezinTransform d T = berezinQuantOp d (berezinSymbolFun d T)`, extracts its
  Schur scalar eigenvalue `fuzzyBerezinEig d k` on each spin-`k` isotypic component
  `P_k(L(V_{d+1}))`, and proves `tendsto_fuzzyBerezinEig` (`fuzzyBerezinEig d k → 1`) by
  transporting a nonzero top-weight element on `V_{k+1}` via `berezinSymbolFun` and Lemma 21.
- **Section 2 (Lemma 23, )**: Combines the class-function approximate identity
  `fuzzyClassAvg d m`, the uniform-in-`d` Casimir isotypic bounds `exists_norm_fuzzyIsoProj_le`,
  and `tendsto_fuzzyBerezinEig` (re-proving Rieffel's `[Rie02, Thm. 6.1]` bound on `SU(2)`) to
  construct `fuzzyBerezinErrorSeq d → 0` with
  `‖T - σ̆(σ_T)‖ ≤ γ'_d ‖[D_{d+1}, T]‖` (`norm_sub_berezinQuant_symbol_le`).
- **Section 3 (Proposition 24)**: Assembles `isC1ApproximateOrderIsoWith_fuzzySphere` from
  Lemmas 20–23 and deduces Gromov–Hausdorff convergence of the fuzzy-sphere state spaces
  `{(S(L(V_{d+1})), d_{d+1})}_d` to `(S(C(S²)), d)` (`tendsto_ghDist_fuzzySphere_sphere`).

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.3.2 (`L739-766`,
  `arXiv:2005.08544`):
  - Lemma 23 (, `L739-761`): `fuzzyBerezinErrorSeq`,
    `tendsto_fuzzyBerezinErrorSeq`, `norm_sub_berezinQuant_symbol_le`,
    `norm_berezinQuant_symbol_sub_le`.
  - Proposition 24 (`L763-766`): `isC1ApproximateOrderIsoWith_fuzzySphere`,
    `tendsto_ghDist_fuzzySphere_sphere`.

## Formalization Notes

None in Section 3.3.2 beyond the Section 3.3 items documented in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. Operator-Level Berezin Transform and Eigenvalue Convergence -/

section BerezinEigenvalues

private lemma clm_one_sub_smul {d : ℕ} (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ((1 : ℂ) - c) • T = T - c • T :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [smul_apply, sub_apply, smul_apply, sub_smul, one_smul]

/-- The operator-level Berezin transform `T ↦ σ̆_d(σ_d(T))` on `L(V_{d+1})`. -/
def fuzzyBerezinTransform (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →L[ℂ] FuzzyV d :=
  berezinQuantOp d (berezinSymbolFun d T)

theorem fuzzyBerezinTransform_def (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyBerezinTransform d T = berezinQuantOp d (berezinSymbolFun d T) := by rfl

theorem fuzzyBerezinTransform_add (d : ℕ) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyBerezinTransform d (S + T) = fuzzyBerezinTransform d S + fuzzyBerezinTransform d T := by
  rw [fuzzyBerezinTransform_def, berezinSymbolFun_add, berezinQuantOp_add]
  rfl

theorem fuzzyBerezinTransform_smul (d : ℕ) (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyBerezinTransform d (c • T) = c • fuzzyBerezinTransform d T := by
  rw [fuzzyBerezinTransform_def, berezinSymbolFun_smul, berezinQuantOp_smul]
  rfl

theorem fuzzyBerezinTransform_one (d : ℕ) :
    fuzzyBerezinTransform d 1 = 1 := by
  rw [fuzzyBerezinTransform_def, berezinSymbolFun_one, berezinQuantOp_one]

theorem norm_fuzzyBerezinTransform_le (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyBerezinTransform d T‖ ≤ ‖T‖ :=
  (norm_berezinQuantOp_le d (berezinSymbolFun d T)).trans (norm_berezinSymbolFun_le d T)

/-- `SU(2)`-equivariance of the operator-level Berezin transform. -/
theorem fuzzyBerezinTransform_fuzzyConjugation (d : ℕ) (g : TauCeti.SU2)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyBerezinTransform d (fuzzyConjugation d g T) =
      fuzzyConjugation d g (fuzzyBerezinTransform d T) := by
  rw [fuzzyBerezinTransform_def, fuzzyBerezinTransform_def, fuzzyConjugation_berezinQuantOp]
  congr 1
  ext x
  exact berezinSymbolFun_fuzzyConjugation d g T x

/-- Existence of a scalar eigenvalue of `fuzzyBerezinTransform d` on the `k`-th isotypic
component. -/
theorem exists_fuzzyBerezinTransform_eigenvalue (d k : ℕ) :
    ∃ c : ℂ, ∀ T : FuzzyV d →L[ℂ] FuzzyV d,
      fuzzyBerezinTransform d (fuzzyIsoProj d k T) = c • fuzzyIsoProj d k T := by
  let A : (FuzzyV d →L[ℂ] FuzzyV d) →ₗ[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    { toFun := fuzzyBerezinTransform d
      map_add' := fuzzyBerezinTransform_add d
      map_smul' := fuzzyBerezinTransform_smul d }
  exact exists_scalar_on_fuzzyIsoProj d k A (fun g T ↦ fuzzyBerezinTransform_fuzzyConjugation d g T)

/-- The scalar eigenvalue of `fuzzyBerezinTransform d` on the `k`-th isotypic component
`P_k(L(V_{d+1}))`. -/
def fuzzyBerezinEig (d k : ℕ) : ℂ :=
  Classical.choose (exists_fuzzyBerezinTransform_eigenvalue d k)

theorem fuzzyBerezinTransform_fuzzyIsoProj (d k : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyBerezinTransform d (fuzzyIsoProj d k T) = fuzzyBerezinEig d k • fuzzyIsoProj d k T :=
  Classical.choose_spec (exists_fuzzyBerezinTransform_eigenvalue d k) T

theorem fuzzyBerezinTransform_fuzzyIsoProj_zero (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyBerezinTransform d (fuzzyIsoProj d 0 T) = fuzzyIsoProj d 0 T := by
  obtain ⟨c, hc⟩ := fuzzyIsoProj_zero_eq_smul_one d T
  rw [hc, fuzzyBerezinTransform_smul, fuzzyBerezinTransform_one]

/-- Top-weight rank-one operator `|e_0⟩⟨e_k|` on `FuzzyV k`, transforming with weight `-2k` under
the maximal torus `torusHom z`. -/
private def topWeightOp (k : ℕ) : FuzzyV k →L[ℂ] FuzzyV k :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin (k + 1)) 1) (highestWeightVec k)

private lemma topWeightOp_apply (k : ℕ) (v : FuzzyV k) :
    topWeightOp k v = ⟪highestWeightVec k, v⟫_ℂ • EuclideanSpace.single (0 : Fin (k + 1)) 1 := by
  simp [topWeightOp, InnerProductSpace.rankOne_apply]

private lemma fuzzyRep_torusHom_highestWeightVec (k : ℕ) (z : Circle) :
    fuzzyRep k (TauCeti.SU2.torusHom z) (highestWeightVec k) =
      ((z : ℂ) ^ (k : ℤ)) • highestWeightVec k := by
  rw [highestWeightVec_eq_coherentVec, fuzzyRep_coherentVec]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, coherentVec_apply, coherentVec_apply]
  have h0 : ((TauCeti.SU2.torusHom z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) 0 = (z : ℂ) := by
    simp [TauCeti.SU2.coe_torusHom, TauCeti.SU2.torusMatrix_apply_zero_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : ((TauCeti.SU2.torusHom z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) 1 = 0 := by
    simp [TauCeti.SU2.coe_torusHom, TauCeti.SU2.torusMatrix_apply_one_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, h1]
  by_cases hi : i = Fin.last k
  · subst hi
    simp
  · have hlt : (i : ℕ) < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
    have hne : k - (i : ℕ) ≠ 0 := by omega
    simp [zero_pow hne]

private lemma fuzzyConjugation_torusHom_topWeightOp (k : ℕ) (z : Circle) :
    fuzzyConjugation k (TauCeti.SU2.torusHom z) (topWeightOp k) =
      ((z : ℂ) ^ (-(2 * (k : ℤ)))) • topWeightOp k := by
  ext v r
  rw [fuzzyConjugation_apply, topWeightOp_apply, smul_apply, topWeightOp_apply,
    map_smul, fuzzyRep_torusHom_single]
  have hw0 : TauCeti.SU2.weight k 0 = -(k : ℤ) := by
    rw [TauCeti.SU2.weight_def]; simp
  have hinner : ⟪highestWeightVec k, fuzzyRep k (TauCeti.SU2.torusHom z)⁻¹ v⟫_ℂ =
      ((z : ℂ) ^ (-(k : ℤ))) * ⟪highestWeightVec k, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, fuzzyRep_adjoint, inv_inv,
      fuzzyRep_torusHom_highestWeightVec, inner_smul_left, map_zpow₀, zpow_neg]
    have hconj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    rw [hconj, inv_zpow]
  rw [hinner, hw0, smul_smul, smul_smul]
  have hz_ne : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hpow : (z : ℂ) ^ (-(k : ℤ)) * ⟪highestWeightVec k, v⟫_ℂ * (z : ℂ) ^ (-(k : ℤ)) =
      (z : ℂ) ^ (-(2 * (k : ℤ))) * ⟪highestWeightVec k, v⟫_ℂ := by
    rw [mul_right_comm, ← zpow_add₀ hz_ne]
    congr 2
    omega
  rw [hpow]

private lemma fuzzyIsoProj_topWeightOp (k : ℕ) :
    fuzzyIsoProj k k (topWeightOp k) = topWeightOp k := by
  refine fuzzyIsoProj_eq_self_of_torusHom k (topWeightOp k) (-(2 * (k : ℤ))) ?_
    (fuzzyConjugation_torusHom_topWeightOp k)
  rw [abs_neg, abs_of_nonneg (by positivity)]

private lemma berezinSymbolFun_topWeightOp_ne_zero (k : ℕ) :
    berezinSymbolFun k (topWeightOp k) ≠ 0 := by
  intro h0
  let g : TauCeti.SU2 := su2RotSubgroup 0 2 (Real.pi / 2)
  have hval := congrArg (fun f : C(SphereSpace, ℂ) ↦ f (su2ToSphere g)) h0
  rw [ContinuousMap.zero_apply, berezinSymbolFun_su2ToSphere_eq_inner, topWeightOp_apply,
    inner_smul_right] at hval
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hg00 : (g.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.cos (Real.pi / 4) : ℂ) := by
    change (su2RotSubgroup 0 2 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = _
    rw [coe_su2RotSubgroup]
    simp only [h02, ↓reduceIte, su2GenMat_02]
    have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    simp [harg]
  have hg10 : (g.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (Real.sin (Real.pi / 4) : ℂ) := by
    change (su2RotSubgroup 0 2 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _
    rw [coe_su2RotSubgroup]
    simp only [h02, ↓reduceIte, su2GenMat_02]
    have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, harg]
    norm_num
    ring
  have hgv : fuzzyRep k g (highestWeightVec k) =
      coherentVec k ![(Real.cos (Real.pi / 4) : ℂ), (Real.sin (Real.pi / 4) : ℂ)] := by
    rw [highestWeightVec_eq_coherentVec, fuzzyRep_coherentVec]
    congr 1
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      exact hg00
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      exact hg10
  have h1 : ⟪highestWeightVec k, fuzzyRep k g (highestWeightVec k)⟫_ℂ =
      ((Real.cos (Real.pi / 4) : ℂ)) ^ k := by
    rw [inner_highestWeightVec_fuzzyRep, hg00]
  have h2 : ⟪fuzzyRep k g (highestWeightVec k), EuclideanSpace.single (0 : Fin (k + 1)) 1⟫_ℂ =
      ((Real.sin (Real.pi / 4) : ℂ)) ^ k := by
    rw [hgv, PiLp.inner_apply]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))
      (fun i _ hi ↦ by simp [EuclideanSpace.single, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [EuclideanSpace.single, coherentVec_apply, map_ofNat]
  rw [h1, h2] at hval
  have hcos_ne : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
    rw [Real.cos_pi_div_four]; positivity
  have hsin_ne : (Real.sin (Real.pi / 4) : ℂ) ≠ 0 := by
    rw [Real.sin_pi_div_four]; positivity
  exact mul_ne_zero (pow_ne_zero k hcos_ne) (pow_ne_zero k hsin_ne) hval

/-- Isotypic projection on `C(S², ℂ)` associated with the spin-`k` character `evenChar k`. -/
private def sphereIsoProj (k : ℕ) (f : C(SphereSpace, ℂ)) : C(SphereSpace, ℂ) where
  toFun x := (2 * k + 1 : ℂ) *
    ∫ g, evenChar k g * f (su2SphereAct g⁻¹ x) ∂TauCeti.haarProb TauCeti.SU2
  continuous_toFun := by
    refine continuous_const.mul ?_
    refine continuous_of_dominated
      (bound := fun g ↦ ‖evenChar k g‖ * ‖f‖) ?_ ?_ ?_ ?_
    · intro x
      exact ((continuous_evenChar k).mul
        (f.continuous.comp (continuous_su2SphereAct.comp
          (continuous_inv.prodMk continuous_const)))).aestronglyMeasurable
    · intro x
      refine Filter.Eventually.of_forall fun g ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
    · exact ((continuous_evenChar k).norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · refine Filter.Eventually.of_forall fun g ↦ ?_
      exact continuous_const.mul
        (f.continuous.comp (continuous_su2SphereAct_right g⁻¹))

private lemma berezinSymbolFun_fuzzyIsoProj (d k : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    berezinSymbolFun d (fuzzyIsoProj d k T) = sphereIsoProj k (berezinSymbolFun d T) := by
  ext x
  let ev : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ berezinSymbolFun d S x
        map_add' := fun S₁ S₂ ↦ by rw [berezinSymbolFun_add, ContinuousMap.add_apply]
        map_smul' := fun c S ↦ by
          rw [berezinSymbolFun_smul, ContinuousMap.smul_apply]; rfl }
  have hint : Integrable (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyConjugation d g T)
      (TauCeti.haarProb TauCeti.SU2) :=
    ((continuous_evenChar k).smul (continuous_fuzzyConjugation d T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := ContinuousLinearMap.integral_comp_comm ev hint
  change ev (fuzzyIsoProj d k T) = _
  rw [fuzzyIsoProj_def, map_smul, ← hcomm]
  change (2 * k + 1 : ℂ) *
      ∫ g, berezinSymbolFun d (evenChar k g • fuzzyConjugation d g T) x
        ∂TauCeti.haarProb TauCeti.SU2 = _
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [berezinSymbolFun_smul, ContinuousMap.smul_apply, smul_eq_mul,
    berezinSymbolFun_fuzzyConjugation]

private lemma fuzzyIsoProj_berezinQuantOp (d k : ℕ) (f : C(SphereSpace, ℂ)) :
    fuzzyIsoProj d k (berezinQuantOp d f) = berezinQuantOp d (sphereIsoProj k f) := by
  apply ContinuousLinearMap.ext
  intro u
  refine ext_inner_left ℂ fun v ↦ ?_
  let φ : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ ⟪v, S u⟫_ℂ
        map_add' := fun S₁ S₂ ↦ by simp
        map_smul' := fun c S ↦ by simp }
  let w : TauCeti.SU2 → ℂ := fun h ↦
    ⟪v, fuzzyRep d h (highestWeightVec d)⟫_ℂ * ⟪fuzzyRep d h (highestWeightVec d), u⟫_ℂ
  have hw_cont : Continuous w := by
    have hvec : Continuous fun h : TauCeti.SU2 ↦ fuzzyRep d h (highestWeightVec d) :=
      (ContinuousLinearMap.apply ℂ (FuzzyV d) (highestWeightVec d)).continuous.comp
        (continuous_fuzzyRep d)
    exact (continuous_const.inner hvec).mul (hvec.inner continuous_const)
  have hint1 : Integrable
      (fun g : TauCeti.SU2 ↦ evenChar k g • fuzzyConjugation d g (berezinQuantOp d f))
      (TauCeti.haarProb TauCeti.SU2) :=
    ((continuous_evenChar k).smul
      (continuous_fuzzyConjugation d (berezinQuantOp d f))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := ContinuousLinearMap.integral_comp_comm φ hint1
  have hlhs : ⟪v, fuzzyIsoProj d k (berezinQuantOp d f) u⟫_ℂ =
      (2 * k + 1 : ℂ) * ∫ g, evenChar k g *
        ((d + 1 : ℂ) * ∫ h, f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
            ∂TauCeti.haarProb TauCeti.SU2)
        ∂TauCeti.haarProb TauCeti.SU2 := by
    change φ (fuzzyIsoProj d k (berezinQuantOp d f)) = _
    rw [fuzzyIsoProj_def, map_smul, ← hcomm]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change ⟪v, (evenChar k g • fuzzyConjugation d g (berezinQuantOp d f)) u⟫_ℂ = _
    rw [smul_apply, inner_smul_right, fuzzyConjugation_berezinQuantOp, inner_berezinQuantOp]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only [w, ContinuousMap.coe_mk]
    ring
  rw [hlhs, inner_berezinQuantOp]
  have hrhs_eq : (d + 1 : ℂ) *
      ∫ h, sphereIsoProj k f (su2ToSphere h) * ⟪v, fuzzyRep d h (highestWeightVec d)⟫_ℂ *
          ⟪fuzzyRep d h (highestWeightVec d), u⟫_ℂ
        ∂TauCeti.haarProb TauCeti.SU2 =
      (2 * k + 1 : ℂ) * ((d + 1 : ℂ) *
        ∫ h, (∫ g, evenChar k g * f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
            ∂TauCeti.haarProb TauCeti.SU2)
          ∂TauCeti.haarProb TauCeti.SU2) := by
    have hinner_eq : ∀ h : TauCeti.SU2,
        sphereIsoProj k f (su2ToSphere h) * ⟪v, fuzzyRep d h (highestWeightVec d)⟫_ℂ *
            ⟪fuzzyRep d h (highestWeightVec d), u⟫_ℂ =
          (2 * k + 1 : ℂ) * ∫ g, evenChar k g * f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
            ∂TauCeti.haarProb TauCeti.SU2 := fun h ↦ by
      rw [mul_assoc]
      change ((2 * k + 1 : ℂ) *
          ∫ g, evenChar k g * f (su2SphereAct g⁻¹ (su2ToSphere h))
            ∂TauCeti.haarProb TauCeti.SU2) * w h = _
      rw [mul_assoc, ← MeasureTheory.integral_mul_const]
    simp_rw [hinner_eq]
    rw [MeasureTheory.integral_const_mul]
    ring
  rw [hrhs_eq]
  have hlhs_eq : (2 * k + 1 : ℂ) * ∫ g, evenChar k g *
      ((d + 1 : ℂ) * ∫ h, f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
          ∂TauCeti.haarProb TauCeti.SU2)
      ∂TauCeti.haarProb TauCeti.SU2 =
      (2 * k + 1 : ℂ) * ((d + 1 : ℂ) *
        ∫ g, (∫ h, evenChar k g * f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
            ∂TauCeti.haarProb TauCeti.SU2)
          ∂TauCeti.haarProb TauCeti.SU2) := by
    have hstep : ∀ g : TauCeti.SU2,
        evenChar k g * ((d + 1 : ℂ) * ∫ h, f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
            ∂TauCeti.haarProb TauCeti.SU2) =
          (d + 1 : ℂ) * ∫ h, evenChar k g * f (su2SphereAct g⁻¹ (su2ToSphere h)) * w h
            ∂TauCeti.haarProb TauCeti.SU2 := fun g ↦ by
      rw [← mul_assoc, mul_comm (evenChar k g), mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by ring)
    simp_rw [hstep]
    rw [MeasureTheory.integral_const_mul]
  rw [hlhs_eq]
  congr 2
  have hcont_prod : Continuous fun p : TauCeti.SU2 × TauCeti.SU2 ↦
      evenChar k p.1 * f (su2SphereAct p.1⁻¹ (su2ToSphere p.2)) * w p.2 := by
    refine (((continuous_evenChar k).comp continuous_fst).mul ?_).mul (hw_cont.comp continuous_snd)
    exact f.continuous.comp (continuous_su2SphereAct.comp
      ((continuous_inv.comp continuous_fst).prodMk (continuous_su2ToSphere.comp continuous_snd)))
  have : SecondCountableTopology TauCeti.SU2 := by
    have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
      show SecondCountableTopology (Fin 2 → Fin 2 → ℂ) from inferInstance
    change SecondCountableTopology ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  have : BorelSpace (TauCeti.SU2 × TauCeti.SU2) := Prod.borelSpace
  exact MeasureTheory.integral_integral_swap
    (hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- For each fixed spin `k`, the Berezin transform eigenvalue `fuzzyBerezinEig d k` converges to
`1` as `d → ∞`. -/
theorem tendsto_fuzzyBerezinEig (k : ℕ) :
    Tendsto (fun d ↦ fuzzyBerezinEig d k) atTop (𝓝 1) := by
  let h : C(SphereSpace, ℂ) := berezinSymbolFun k (topWeightOp k)
  have hh_smooth : h ∈ sphereSmoothSubmodule :=
    berezinSymbolFun_mem_sphereSmoothSubmodule k (topWeightOp k)
  have hh_ne : h ≠ 0 := berezinSymbolFun_topWeightOp_ne_zero k
  have hh_norm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  have hh_iso : sphereIsoProj k h = h := by
    dsimp only [h]
    rw [← berezinSymbolFun_fuzzyIsoProj k k (topWeightOp k), fuzzyIsoProj_topWeightOp]
  set L : ℝ := sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous h)
  have hL_nonneg : 0 ≤ L := sphereSpectralTriple.lipSeminorm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hγ_tendsto := tendsto_sphereBerezinFirstMoment
  rw [Metric.tendsto_atTop] at hγ_tendsto
  let δ : ℝ := min (‖h‖ / (2 * (L + 1))) (ε * ‖h‖ / (2 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := hγ_tendsto δ hδ_pos
  refine ⟨N, fun d hd ↦ ?_⟩
  have hγ_lt : sphereBerezinFirstMoment d < δ := by
    have h1 := hN d hd
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sphereBerezinFirstMoment_nonneg d)] at h1
  let T : FuzzyV d →L[ℂ] FuzzyV d := berezinQuantOp d h
  let g : C(SphereSpace, ℂ) := berezinSymbolFun d T
  have hT_iso : fuzzyIsoProj d k T = T := by
    dsimp only [T]
    rw [fuzzyIsoProj_berezinQuantOp, hh_iso]
  have hBT : fuzzyBerezinTransform d T = fuzzyBerezinEig d k • T := by
    conv_lhs => rw [← hT_iso]
    rw [fuzzyBerezinTransform_fuzzyIsoProj, hT_iso]
  have hg_smooth : g ∈ sphereSmoothSubmodule := berezinSymbolFun_mem_sphereSmoothSubmodule d T
  have hdiff1 : ‖h - g‖ ≤ sphereBerezinFirstMoment d * L := by
    have hlem := norm_sub_berezinSymbol_quant_le d hh_smooth
    rw [berezinQuant_sphereOpOfContinuous, berezinSymbol_fuzzyOpOfCLM, ← map_sub,
      norm_sphereOpOfContinuous] at hlem
    exact hlem
  have hLg_le : sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous g) ≤ L := by
    have h1 := lipSeminorm_berezinSymbol_le d T
    rw [berezinSymbol_fuzzyOpOfCLM] at h1
    have h2 := lipSeminorm_berezinQuant_le d hh_smooth
    rw [berezinQuant_sphereOpOfContinuous] at h2
    exact h1.trans h2
  have hdiff2 : ‖((1 : ℂ) - fuzzyBerezinEig d k) • g‖ ≤ sphereBerezinFirstMoment d * L := by
    have hlem := norm_sub_berezinSymbol_quant_le d hg_smooth
    rw [berezinQuant_sphereOpOfContinuous, berezinSymbol_fuzzyOpOfCLM, ← map_sub,
      norm_sphereOpOfContinuous] at hlem
    have hsym : berezinSymbolFun d (berezinQuantOp d g) = fuzzyBerezinEig d k • g := by
      change berezinSymbolFun d (fuzzyBerezinTransform d T) = _
      rw [hBT, berezinSymbolFun_smul]
    rw [hsym, show g - fuzzyBerezinEig d k • g = ((1 : ℂ) - fuzzyBerezinEig d k) • g by
      rw [sub_smul, one_smul]] at hlem
    exact hlem.trans (mul_le_mul_of_nonneg_left hLg_le (sphereBerezinFirstMoment_nonneg d))
  have hγL_le1 : sphereBerezinFirstMoment d * L ≤ ‖h‖ / 2 := by
    have hδ1 : δ ≤ ‖h‖ / (2 * (L + 1)) := min_le_left _ _
    have hγ_le : sphereBerezinFirstMoment d ≤ ‖h‖ / (2 * (L + 1)) := hγ_lt.le.trans hδ1
    calc sphereBerezinFirstMoment d * L
      _ ≤ (‖h‖ / (2 * (L + 1))) * L := mul_le_mul_of_nonneg_right hγ_le hL_nonneg
      _ ≤ (‖h‖ / (2 * (L + 1))) * (L + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ‖h‖ / 2 := by field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]
  have hnorm_g_ge : ‖h‖ / 2 ≤ ‖g‖ := by
    have htri : ‖h‖ - ‖g‖ ≤ ‖h - g‖ := norm_sub_norm_le h g
    linarith
  have hnorm_g_pos : 0 < ‖g‖ := lt_of_lt_of_le (half_pos hh_norm_pos) hnorm_g_ge
  rw [norm_smul] at hdiff2
  have hγL_lt2 : sphereBerezinFirstMoment d * L < ε * (‖h‖ / 2) := by
    have hδ2 : δ ≤ ε * ‖h‖ / (2 * (L + 1)) := min_le_right _ _
    have hγ_lt2 : sphereBerezinFirstMoment d < ε * ‖h‖ / (2 * (L + 1)) := lt_of_lt_of_le hγ_lt hδ2
    calc sphereBerezinFirstMoment d * L
      _ ≤ sphereBerezinFirstMoment d * (L + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sphereBerezinFirstMoment_nonneg d)
      _ < (ε * ‖h‖ / (2 * (L + 1))) * (L + 1) :=
        mul_lt_mul_of_pos_right hγ_lt2 (by linarith)
      _ = ε * (‖h‖ / 2) := by field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]
  have hdist_mul : ‖fuzzyBerezinEig d k - 1‖ * ‖g‖ < ε * ‖g‖ := by
    rw [norm_sub_rev]
    calc ‖(1 : ℂ) - fuzzyBerezinEig d k‖ * ‖g‖
      _ ≤ sphereBerezinFirstMoment d * L := hdiff2
      _ < ε * (‖h‖ / 2) := hγL_lt2
      _ ≤ ε * ‖g‖ := mul_le_mul_of_nonneg_left hnorm_g_ge hε.le
  rw [Complex.dist_eq]
  exact lt_of_mul_lt_mul_right hdist_mul hnorm_g_pos.le

end BerezinEigenvalues

/-! ### 2. Lemma 23: Berezin Approximation on `L(V_{d+1})` -/

section Lemma17

/-- The first moment `∫_{SU(2)} θ(g) K_m(g) dg` of the class-function kernel `su2ClassKernel m`. -/
def classKernelFirstMoment (m : ℕ) : ℝ :=
  ∫ g, so3Angle g * su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2

theorem classKernelFirstMoment_def (m : ℕ) :
    classKernelFirstMoment m =
      ∫ g, so3Angle g * su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2 := by rfl

theorem classKernelFirstMoment_nonneg (m : ℕ) : 0 ≤ classKernelFirstMoment m :=
  integral_nonneg fun g ↦ mul_nonneg (so3Angle_nonneg g) (su2ClassKernel_nonneg m g)

/-- Approximation of `T ∈ L(V_{d+1})` by its class-function kernel average `fuzzyClassAvg d m T`. -/
theorem norm_sub_fuzzyClassAvg_le (d m : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖T - fuzzyClassAvg d m T‖ ≤
      2 * Real.sqrt 3 * classKernelFirstMoment m *
        (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  have hint_ker : Integrable (fun g : TauCeti.SU2 ↦ (su2ClassKernel m g : ℂ) • T)
      (TauCeti.haarProb TauCeti.SU2) :=
    ((Complex.continuous_ofReal.comp (continuous_su2ClassKernel m)).smul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_avg : Integrable
      (fun g : TauCeti.SU2 ↦ (su2ClassKernel m g : ℂ) • fuzzyConjugation d g T)
      (TauCeti.haarProb TauCeti.SU2) :=
    ((Complex.continuous_ofReal.comp (continuous_su2ClassKernel m)).smul
      (continuous_fuzzyConjugation d T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT_eq : T = ∫ g, (su2ClassKernel m g : ℂ) • T ∂TauCeti.haarProb TauCeti.SU2 := by
    let smulT : ℂ →L[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c ↦ c • T
          map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ T
          map_smul' := fun c₁ c₂ ↦ mul_smul c₁ c₂ T }
    have hint_c : Integrable (fun g : TauCeti.SU2 ↦ (su2ClassKernel m g : ℂ))
        (TauCeti.haarProb TauCeti.SU2) :=
      (Complex.continuous_ofReal.comp (continuous_su2ClassKernel m)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm := ContinuousLinearMap.integral_comp_comm smulT hint_c
    change T = ∫ g, smulT (su2ClassKernel m g : ℂ) ∂TauCeti.haarProb TauCeti.SU2
    rw [hcomm]
    change T = (∫ g, (su2ClassKernel m g : ℂ) ∂TauCeti.haarProb TauCeti.SU2) • T
    rw [integral_complex_ofReal, integral_su2ClassKernel, Complex.ofReal_one, one_smul]
  have hdiff : T - fuzzyClassAvg d m T =
      ∫ g, (su2ClassKernel m g : ℂ) • (T - fuzzyConjugation d g T)
        ∂TauCeti.haarProb TauCeti.SU2 := by
    conv_lhs => arg 1; rw [hT_eq]
    rw [fuzzyClassAvg_def, ← MeasureTheory.integral_sub hint_ker hint_avg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [smul_sub]
  rw [hdiff]
  set L : ℝ := (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)
  have hint_norm : Integrable
      (fun g : TauCeti.SU2 ↦ ‖(su2ClassKernel m g : ℂ) • (T - fuzzyConjugation d g T)‖)
      (TauCeti.haarProb TauCeti.SU2) :=
    (((Complex.continuous_ofReal.comp (continuous_su2ClassKernel m)).smul
      (continuous_const.sub (continuous_fuzzyConjugation d T))).norm)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable
      (fun g : TauCeti.SU2 ↦ (2 * Real.sqrt 3 * L) * (so3Angle g * su2ClassKernel m g))
      (TauCeti.haarProb TauCeti.SU2) :=
    (continuous_const.mul
      (continuous_so3Angle.mul (continuous_su2ClassKernel m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ g : TauCeti.SU2,
      ‖(su2ClassKernel m g : ℂ) • (T - fuzzyConjugation d g T)‖ ≤
        (2 * Real.sqrt 3 * L) * (so3Angle g * su2ClassKernel m g) := fun g ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (su2ClassKernel_nonneg m g), norm_sub_rev]
    have hlip := norm_fuzzyConjugation_sub_le d g T
    have hmul := mul_le_mul_of_nonneg_left hlip (su2ClassKernel_nonneg m g)
    linarith
  calc ‖∫ g, (su2ClassKernel m g : ℂ) • (T - fuzzyConjugation d g T)
          ∂TauCeti.haarProb TauCeti.SU2‖
    _ ≤ ∫ g, ‖(su2ClassKernel m g : ℂ) • (T - fuzzyConjugation d g T)‖
          ∂TauCeti.haarProb TauCeti.SU2 := norm_integral_le_integral_norm _
    _ ≤ ∫ g, (2 * Real.sqrt 3 * L) * (so3Angle g * su2ClassKernel m g)
          ∂TauCeti.haarProb TauCeti.SU2 := integral_mono hint_norm hint_rhs hpt
    _ = (2 * Real.sqrt 3 * L) * classKernelFirstMoment m := by
      rw [integral_const_mul, classKernelFirstMoment_def]
    _ = 2 * Real.sqrt 3 * classKernelFirstMoment m * L := by ring

private def classKernelCoeff (m : ℕ) : Fin (m + 1) → ℝ :=
  Classical.choose (exists_fuzzyClassAvg_eq_sum_fuzzyIsoProj m)

private lemma fuzzyClassAvg_eq_sum (m d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyClassAvg d m T =
      ∑ k : Fin (m + 1),
        (classKernelCoeff m k : ℂ) • (((2 * k.1 + 1 : ℂ)⁻¹) • fuzzyIsoProj d k.1 T) :=
  Classical.choose_spec (exists_fuzzyClassAvg_eq_sum_fuzzyIsoProj m) d T

private def isoProjLipConst (k : ℕ) : ℝ :=
  if hk : 0 < k then Classical.choose (exists_norm_fuzzyIsoProj_le k hk) else 0

private lemma isoProjLipConst_nonneg (k : ℕ) : 0 ≤ isoProjLipConst k := by
  dsimp only [isoProjLipConst]
  split_ifs with hk
  · exact (Classical.choose_spec (exists_norm_fuzzyIsoProj_le k hk)).1
  · exact le_rfl

private lemma norm_fuzzyIsoProj_le_const (k : ℕ) (hk : 0 < k) (d : ℕ)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyIsoProj d k T‖ ≤
      isoProjLipConst k * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  simp only [isoProjLipConst, hk, ↓reduceDIte]
  exact (Classical.choose_spec (exists_norm_fuzzyIsoProj_le k hk)).2 d T

/-- Explicit level-`m` upper bound on the Berezin approximation constant at dimension `d + 1`. -/
def fuzzyBerezinLevelBound (m d : ℕ) : ℝ :=
  4 * Real.sqrt 3 * classKernelFirstMoment m +
    ∑ k : Fin (m + 1),
      (|classKernelCoeff m k| / (2 * (k.1 : ℝ) + 1)) * isoProjLipConst k.1 *
        ‖(1 : ℂ) - fuzzyBerezinEig d k.1‖

private lemma fuzzyBerezinLevelBound_nonneg (m d : ℕ) : 0 ≤ fuzzyBerezinLevelBound m d := by
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
  · exact mul_nonneg (by positivity) (classKernelFirstMoment_nonneg m)
  · exact mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity))
      (isoProjLipConst_nonneg k.1)) (norm_nonneg _)

private lemma norm_sub_fuzzyBerezinTransform_le_levelBound (m d : ℕ)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖T - fuzzyBerezinTransform d T‖ ≤
      fuzzyBerezinLevelBound m d * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  set L : ℝ := (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)
  set A : FuzzyV d →L[ℂ] FuzzyV d := fuzzyClassAvg d m T
  have hdecomp : T - fuzzyBerezinTransform d T =
      (T - A) + fuzzyBerezinTransform d (A - T) + (A - fuzzyBerezinTransform d A) := by
    rw [show fuzzyBerezinTransform d (A - T) =
        fuzzyBerezinTransform d A - fuzzyBerezinTransform d T by
      have h1 := fuzzyBerezinTransform_add d (A - T) T
      rw [sub_add_cancel] at h1
      exact eq_sub_of_add_eq h1.symm]
    abel
  have h1 : ‖T - A‖ ≤ 2 * Real.sqrt 3 * classKernelFirstMoment m * L :=
    norm_sub_fuzzyClassAvg_le d m T
  have h2 : ‖fuzzyBerezinTransform d (A - T)‖ ≤ 2 * Real.sqrt 3 * classKernelFirstMoment m * L := by
    calc ‖fuzzyBerezinTransform d (A - T)‖
      _ ≤ ‖A - T‖ := norm_fuzzyBerezinTransform_le d (A - T)
      _ = ‖T - A‖ := norm_sub_rev A T
      _ ≤ 2 * Real.sqrt 3 * classKernelFirstMoment m * L := h1
  have h3_eq : A - fuzzyBerezinTransform d A =
      ∑ k : Fin (m + 1),
        (classKernelCoeff m k : ℂ) • (((2 * k.1 + 1 : ℂ)⁻¹) •
          (fuzzyIsoProj d k.1 T - fuzzyBerezinTransform d (fuzzyIsoProj d k.1 T))) := by
    have hA : A = ∑ k : Fin (m + 1),
        (classKernelCoeff m k : ℂ) • (((2 * k.1 + 1 : ℂ)⁻¹) • fuzzyIsoProj d k.1 T) :=
      fuzzyClassAvg_eq_sum m d T
    have hBA : fuzzyBerezinTransform d A = ∑ k : Fin (m + 1),
        (classKernelCoeff m k : ℂ) • (((2 * k.1 + 1 : ℂ)⁻¹) •
          fuzzyBerezinTransform d (fuzzyIsoProj d k.1 T)) := by
      let B : (FuzzyV d →L[ℂ] FuzzyV d) →ₗ[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
        { toFun := fuzzyBerezinTransform d
          map_add' := fuzzyBerezinTransform_add d
          map_smul' := fuzzyBerezinTransform_smul d }
      change B A = _
      rw [hA, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul]; rfl
    conv_lhs => arg 1; rw [hA]
    rw [hBA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_sub, ← smul_sub]
  have h3 : ‖A - fuzzyBerezinTransform d A‖ ≤
      (∑ k : Fin (m + 1),
        (|classKernelCoeff m k| / (2 * (k.1 : ℝ) + 1)) * isoProjLipConst k.1 *
          ‖(1 : ℂ) - fuzzyBerezinEig d k.1‖) * L := by
    rw [h3_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases hk0 : k.1 = 0
    · rw [hk0, fuzzyBerezinTransform_fuzzyIsoProj_zero, sub_self, smul_zero, smul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity))
        (isoProjLipConst_nonneg 0)) (norm_nonneg _))
        ((fuzzySpectralTriple d).lipSeminorm_nonneg _)
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      rw [fuzzyBerezinTransform_fuzzyIsoProj, ← clm_one_sub_smul, norm_smul, norm_smul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, norm_inv]
      have hden : ‖(2 * (k.1 : ℂ) + 1)‖ = 2 * (k.1 : ℝ) + 1 := by
        rw [show (2 * (k.1 : ℂ) + 1) = ((2 * (k.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hden]
      have hproj := norm_fuzzyIsoProj_le_const k.1 hkpos d T
      calc |classKernelCoeff m k| * ((2 * (k.1 : ℝ) + 1)⁻¹ *
              (‖(1 : ℂ) - fuzzyBerezinEig d k.1‖ * ‖fuzzyIsoProj d k.1 T‖))
        _ ≤ |classKernelCoeff m k| * ((2 * (k.1 : ℝ) + 1)⁻¹ *
              (‖(1 : ℂ) - fuzzyBerezinEig d k.1‖ * (isoProjLipConst k.1 * L))) := by
          gcongr
        _ = (|classKernelCoeff m k| / (2 * (k.1 : ℝ) + 1)) * isoProjLipConst k.1 *
              ‖(1 : ℂ) - fuzzyBerezinEig d k.1‖ * L := by
          rw [div_eq_mul_inv]; ring
  calc ‖T - fuzzyBerezinTransform d T‖
    _ = ‖(T - A) + fuzzyBerezinTransform d (A - T) + (A - fuzzyBerezinTransform d A)‖ := by
      rw [hdecomp]
    _ ≤ ‖(T - A) + fuzzyBerezinTransform d (A - T)‖ + ‖A - fuzzyBerezinTransform d A‖ :=
      norm_add_le _ _
    _ ≤ ‖T - A‖ + ‖fuzzyBerezinTransform d (A - T)‖ + ‖A - fuzzyBerezinTransform d A‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ fuzzyBerezinLevelBound m d * L := by
      dsimp only [fuzzyBerezinLevelBound]
      linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    simpa [Finset.sum_insert ha] using hadd

private lemma tendsto_fuzzyBerezinLevelBound (m : ℕ) :
    Tendsto (fuzzyBerezinLevelBound m) atTop
      (𝓝 (4 * Real.sqrt 3 * classKernelFirstMoment m)) := by
  have hsum : Tendsto
      (fun d ↦ ∑ k : Fin (m + 1),
        (|classKernelCoeff m k| / (2 * (k.1 : ℝ) + 1)) * isoProjLipConst k.1 *
          ‖(1 : ℂ) - fuzzyBerezinEig d k.1‖)
      atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero Finset.univ _ fun k _ ↦ ?_
    have heig : Tendsto (fun d ↦ ‖(1 : ℂ) - fuzzyBerezinEig d k.1‖) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_fuzzyBerezinEig k.1)).norm
      simpa using h1
    simpa using heig.const_mul
      ((|classKernelCoeff m k| / (2 * (k.1 : ℝ) + 1)) * isoProjLipConst k.1)
  have htot := (tendsto_const_nhds (x := 4 * Real.sqrt 3 * classKernelFirstMoment m)).add hsum
  rw [add_zero] at htot
  exact htot

/-- The Lemma 23 (`lma:est-T`) error sequence `γ'_d` for the fuzzy sphere `L(V_{d+1})`, defined as
the infimum over all approximation levels `m` of `fuzzyBerezinLevelBound m d`. -/
def fuzzyBerezinErrorSeq (d : ℕ) : ℝ :=
  ⨅ m : ℕ, fuzzyBerezinLevelBound m d

theorem fuzzyBerezinErrorSeq_def (d : ℕ) :
    fuzzyBerezinErrorSeq d = ⨅ m : ℕ, fuzzyBerezinLevelBound m d := by rfl

theorem fuzzyBerezinErrorSeq_nonneg (d : ℕ) : 0 ≤ fuzzyBerezinErrorSeq d :=
  Real.iInf_nonneg fun m ↦ fuzzyBerezinLevelBound_nonneg m d

theorem fuzzyBerezinErrorSeq_le_levelBound (m d : ℕ) :
    fuzzyBerezinErrorSeq d ≤ fuzzyBerezinLevelBound m d :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun n ↦ fuzzyBerezinLevelBound_nonneg n d⟩ m

/-- Convergence `γ'_d → 0` of the Lemma 23 error sequence (`[Rie02, Thm. 6.1]` on `SU(2)`). -/
theorem tendsto_fuzzyBerezinErrorSeq :
    Tendsto fuzzyBerezinErrorSeq atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmom : Tendsto (fun m ↦ 4 * Real.sqrt 3 * classKernelFirstMoment m) atTop (𝓝 0) := by
    have h1 := tendsto_su2ClassKernel_firstMoment.const_mul (4 * Real.sqrt 3)
    rw [mul_zero] at h1
    exact h1
  rw [Metric.tendsto_atTop] at hmom
  obtain ⟨m, hm⟩ := hmom (ε / 2) (half_pos hε)
  have hm_lt : 4 * Real.sqrt 3 * classKernelFirstMoment m < ε / 2 := by
    have h1 := hm m le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (classKernelFirstMoment_nonneg m))] at h1
  have hlev := Metric.tendsto_atTop.mp (tendsto_fuzzyBerezinLevelBound m) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hlev
  refine ⟨N, fun d hd ↦ ?_⟩
  have hbd : fuzzyBerezinLevelBound m d < ε := by
    have h1 := hN d hd
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (fuzzyBerezinErrorSeq_nonneg d)]
  exact (fuzzyBerezinErrorSeq_le_levelBound m d).trans_lt hbd

/-- **Lemma 23**: for every `T ∈ L(V_{d+1})`,
`‖T - σ̆(σ_T)‖ ≤ γ'_d ‖[D_{d+1}, T]‖` with `γ'_d → 0`. -/
theorem norm_sub_berezinQuant_symbol_le (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyOpOfCLM d T - berezinQuant d (berezinSymbol d (fuzzyOpOfCLM d T))‖ ≤
      fuzzyBerezinErrorSeq d * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  rw [berezinSymbol_fuzzyOpOfCLM, berezinQuant_sphereOpOfContinuous, ← map_sub, norm_fuzzyOpOfCLM]
  set L : ℝ := (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)
  have hL_nonneg : 0 ≤ L := (fuzzySpectralTriple d).lipSeminorm_nonneg _
  by_cases hL0 : L = 0
  · have hzero : ‖T - fuzzyBerezinTransform d T‖ = 0 := by
      have hle : ‖T - fuzzyBerezinTransform d T‖ ≤ fuzzyBerezinLevelBound 0 d * L :=
        norm_sub_fuzzyBerezinTransform_le_levelBound 0 d T
      rw [hL0, mul_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    rw [show berezinQuantOp d (berezinSymbolFun d T) = fuzzyBerezinTransform d T from rfl, hzero,
      hL0, mul_zero]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    rw [show berezinQuantOp d (berezinSymbolFun d T) = fuzzyBerezinTransform d T from rfl,
      ← div_le_iff₀ hL_pos]
    refine le_ciInf fun m ↦ ?_
    rw [div_le_iff₀ hL_pos]
    exact norm_sub_fuzzyBerezinTransform_le_levelBound m d T

/-- Subspace-typed form of **Lemma 23** matching `IsApproximateOrderIsoWith.approx_source`. -/
theorem norm_berezinQuant_symbol_sub_le (d : ℕ) (x : fuzzyOpSys d) :
    ‖berezinQuant d (berezinSymbol d x) - x‖ ≤
      fuzzyBerezinErrorSeq d * (fuzzySpectralTriple d).lipSeminorm x := by
  have hx : x = fuzzyOpOfCLM d (clmOfFuzzyOp d x) :=
    (fuzzyOpOfCLM_clmOfFuzzyOp d x).symm
  rw [norm_sub_rev]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  exact norm_sub_berezinQuant_symbol_le d (clmOfFuzzyOp d x)

end Lemma17

/-! ### 3. Proposition 24: Gromov–Hausdorff Convergence of Fuzzy Spheres to `S²` -/

section Proposition18

private lemma nontrivial_fuzzySpinorH (d : ℕ) : Nontrivial (FuzzySpinorH d) := by
  let A : FuzzyHS d := fuzzyMatEquiv d 1
  let v : FuzzySpinorH d := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then A else 0
  refine ⟨⟨v, 0, fun h ↦ ?_⟩⟩
  have h0 : A = 0 := by
    have := congrArg (fun ψ : FuzzySpinorH d ↦ ψ 0) h
    simpa [v] using this
  have h1 : (1 : FuzzyV d →L[ℂ] FuzzyV d) = 0 := by
    apply (fuzzyMatEquiv d).injective
    simp [A] at h0
  have hv : highestWeightVec d = 0 := by
    simpa using congrArg (fun L : FuzzyV d →L[ℂ] FuzzyV d ↦ L (highestWeightVec d)) h1
  have hn := norm_highestWeightVec d
  rw [hv, norm_zero] at hn
  norm_num at hn

scoped instance instNontrivialFuzzySpinorH (d : ℕ) : Nontrivial (FuzzySpinorH d) :=
  nontrivial_fuzzySpinorH d

private lemma nontrivial_sphereSpinorH : Nontrivial SphereSpinorH := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have h1 : (1 : SphereSpinorH →L[ℂ] SphereSpinorH) = 0 :=
    ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
  have hnorm : ‖sphereOpMul (1 : C(SphereSpace, ℂ))‖ = 0 := by
    rw [map_one, h1, norm_zero]
  rw [norm_sphereOpMul] at hnorm
  have h1_ne : (1 : C(SphereSpace, ℂ)) ≠ 0 := by
    intro h0
    have := congrArg (fun f : C(SphereSpace, ℂ) ↦ f northPole) h0
    simp at this
  exact h1_ne (norm_eq_zero.mp hnorm)

scoped instance instNontrivialSphereSpinorH : Nontrivial SphereSpinorH :=
  nontrivial_sphereSpinorH

theorem isPositive_berezinQuant (d : ℕ) : OperatorSubsystem.IsPositive (berezinQuant d) :=
  fun _ hx ↦ berezinQuant_nonneg d hx

theorem isUnital_berezinQuant (d : ℕ) : OperatorSubsystem.IsUnital (berezinQuant d) :=
  berezinQuant_one d

theorem isPositive_berezinSymbol (d : ℕ) : OperatorSubsystem.IsPositive (berezinSymbol d) :=
  fun _ hx ↦ berezinSymbol_nonneg d hx

theorem isUnital_berezinSymbol (d : ℕ) : OperatorSubsystem.IsUnital (berezinSymbol d) :=
  berezinSymbol_one d

/-- Explicit-rate `C¹`-approximate order isomorphism `(σ̆, σ)` between the fuzzy-sphere spectral
triples `(L(V_{d+1}), ℂ² ⊗ L(V_{d+1}), D_{d+1})` and the round two-sphere spectral triple
`(C^∞(S²), ℂ² ⊗ L²(S²), D_{S²})`. -/
theorem isC1ApproximateOrderIsoWith_fuzzySphere :
    IsC1ApproximateOrderIsoWith
      fuzzySpectralTriple
      sphereSpectralTriple
      berezinQuant
      berezinSymbol
      sphereBerezinFirstMoment
      fuzzyBerezinErrorSeq where
  isPositive_R := isPositive_berezinQuant
  isUnital_R := isUnital_berezinQuant
  isPositive_S := isPositive_berezinSymbol
  isUnital_S := isUnital_berezinSymbol
  nonneg_gamma := sphereBerezinFirstMoment_nonneg
  nonneg_gamma' := fuzzyBerezinErrorSeq_nonneg
  tendsto_gamma := tendsto_sphereBerezinFirstMoment
  tendsto_gamma' := tendsto_fuzzyBerezinErrorSeq
  approx_target := norm_berezinSymbol_quant_sub_le
  approx_source d h := norm_berezinQuant_symbol_sub_le d h.1
  c1Contractive_R := isC1Contractive_berezinQuant
  c1Contractive_S := isC1Contractive_berezinSymbol

/-- **Proposition 24**: the sequence of fuzzy-sphere state spaces `{(S(L(V_{d+1})), d_{d+1})}_d`
converges to `(S(C(S²)), d)` in Gromov–Hausdorff distance. -/
theorem tendsto_ghDist_fuzzySphere_sphere :
    Tendsto
      (fun d ↦ ghDistStateSpaces
        (fuzzySpectralTriple d)
        sphereSpectralTriple
        (fuzzySpectralTriple_agreesWithWeakStar d)
        sphereSpectralTriple_agreesWithWeakStar)
      atTop (𝓝 0) := by
  refine squeeze_zero
    (fun d ↦ ghDistStateSpaces_nonneg
      (fuzzySpectralTriple d)
      sphereSpectralTriple
      (fuzzySpectralTriple_agreesWithWeakStar d)
      sphereSpectralTriple_agreesWithWeakStar)
    (ghDist_stateSpace_le
      fuzzySpectralTriple_agreesWithWeakStar
      sphereSpectralTriple_agreesWithWeakStar
      isC1ApproximateOrderIsoWith_fuzzySphere)
    ?_
  simpa using isC1ApproximateOrderIsoWith_fuzzySphere.tendsto_gamma.add
    isC1ApproximateOrderIsoWith_fuzzySphere.tendsto_gamma'

end Proposition18

end

end Papers.arxiv_2005_08544
