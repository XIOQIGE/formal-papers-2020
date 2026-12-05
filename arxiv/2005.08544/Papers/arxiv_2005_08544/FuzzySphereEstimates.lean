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

public import Papers.arxiv_2005_08544.BerezinQuantization
public import Papers.arxiv_2005_08544.SphereSpectralTriple

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Fuzzy-Sphere `C¹`-Contractivity and Berezin Approximation Estimates

This module formalizes Section 3.3.2 (`L685-737`) of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- Compatibility of the `SU(2)` one-parameter rotation subgroups with the round-sphere rotation flows
  (`su2SphereAct_su2RotSubgroup_inv`), smoothness of Berezin symbols
  (`berezinSymbolFun_mem_sphereSmoothSubmodule`), and infinitesimal `su(2)`-equivariance of both
  the Berezin symbol and Berezin quantization (`sphereRotDeriv_berezinSymbolFun`,
  `comm_fuzzyGen_berezinQuantOp`).
- **Lemma 20** (, `L685-698`): `C¹`-contractivity of Berezin quantization
  `σ̆ : C(S²) → L(V_{d+1})` (`lipSeminorm_berezinQuant_le`, `isC1Contractive_berezinQuant`).
- **Lemma 21** (`L701-716`): quantitative approximation bound
  `‖f - σ(σ̆_f)‖ ≤ γ_d ‖[D_{S²}, f]‖` with `γ_d = ∫ d_{S²}(e₂, g • e₂) H_P(g) dg → 0`
  (`sphereBerezinFirstMoment`, `norm_sub_berezinSymbol_quant_le`).
- **Lemma 22** (, `L719-737`): `C¹`-contractivity of the Berezin symbol
  `σ : L(V_{d+1}) → C(S²)` (`lipSeminorm_berezinSymbol_le`, `isC1Contractive_berezinSymbol`).

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal
open scoped Papers.arxiv_2005_08544

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. Rotation Flow Compatibility, Smoothness, and Infinitesimal Equivariance -/

section EquivarianceAndSmoothness

/-- Compatibility of the `SU(2)` rotation subgroups with the round-sphere rotation flows:
`u_{jk}(t)⁻¹ • x = sphereRotFlow j k t x`. -/
theorem su2SphereAct_su2RotSubgroup_inv (j k : Fin 3) (t : ℝ) (x : SphereSpace) :
    su2SphereAct (su2RotSubgroup j k t)⁻¹ x = sphereRotFlow j k t x := by
  let y : ℝ → SphereAmbient := fun s ↦ (sphereRotFlow j k s x : SphereAmbient)
  have hy_deriv (l : Fin 3) (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ y u l)
        ((if k = l then y s j else 0) - (if j = l then y s k else 0)) s := by
    have hc := hasDerivAt_sphereRotFlow j k (sphereCoord_mem_sphereSmoothSubmodule l) x s
    rw [sphereRotDeriv_coord] at hc
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
    have hfn : (Complex.reCLM ∘ fun u : ℝ ↦ sphereCoord l (sphereRotFlow j k u x)) =
        fun u : ℝ ↦ y u l := by
      funext u; simp [y, sphereCoord_apply]
    rw [hfn] at hre
    convert hre using 1
    simp only [Complex.reCLM_apply, ContinuousMap.sub_apply,
      apply_ite (f := fun g : C(SphereSpace, ℂ) ↦ g (sphereRotFlow j k s x)),
      ContinuousMap.zero_apply, sphereCoord_apply, map_sub]
    split_ifs <;> simp [y]
  let w : ℝ → SphereAmbient := fun s ↦ su2SphereIso (su2RotSubgroup j k s) (y s)
  have hw_deriv (l : Fin 3) (s : ℝ) : HasDerivAt (fun u : ℝ ↦ w u l) 0 s := by
    have hcoord (u : ℝ) : w u l =
        if j = k then y u l
        else if l = j then Real.cos u * y u j + Real.sin u * y u k
        else if l = k then -Real.sin u * y u j + Real.cos u * y u k
        else y u l := by
      have h1 := toSO3_su2RotSubgroup_inv_mulVec j k (-u) (y u).ofLp l
      rw [su2RotSubgroup_neg, inv_inv] at h1
      dsimp only [w]
      rw [su2SphereIso_apply, h1, Real.cos_neg, Real.sin_neg]
      split_ifs <;> ring
    have hfun : (fun u : ℝ ↦ w u l) = fun u : ℝ ↦
        if j = k then y u l
        else if l = j then Real.cos u * y u j + Real.sin u * y u k
        else if l = k then -Real.sin u * y u j + Real.cos u * y u k
        else y u l := funext hcoord
    rw [hfun]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      simpa using hy_deriv l s
    · simp only [hjk, ↓reduceIte]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceIte]
        have hyj : HasDerivAt (fun u : ℝ ↦ y u l) (-y s k) s := by
          simpa [Ne.symm hjk] using hy_deriv l s
        have hyk : HasDerivAt (fun u : ℝ ↦ y u k) (y s l) s := by
          simpa [hjk] using hy_deriv k s
        convert ((Real.hasDerivAt_cos s).mul hyj).add ((Real.hasDerivAt_sin s).mul hyk) using 1
        ring
      · by_cases hlk : l = k
        · subst hlk
          simp only [hlj, ↓reduceIte]
          have hyj : HasDerivAt (fun u : ℝ ↦ y u j) (-y s l) s := by
            simpa [Ne.symm hjk] using hy_deriv j s
          have hyk : HasDerivAt (fun u : ℝ ↦ y u l) (y s j) s := by
            simpa [hjk] using hy_deriv l s
          convert (((Real.hasDerivAt_sin s).neg).mul hyj).add
            ((Real.hasDerivAt_cos s).mul hyk) using 1
          simp only [Pi.neg_apply]
          ring
        · simp only [hlj, hlk, ↓reduceIte]
          have hne1 : k ≠ l := Ne.symm hlk
          have hne2 : j ≠ l := Ne.symm hlj
          simpa [hne1, hne2] using hy_deriv l s
  have hw_const (l : Fin 3) : w t l = w 0 l :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv l s).differentiableAt)
      (fun s ↦ (hw_deriv l s).deriv) t 0
  have hw_eq : w t = (x : SphereAmbient) := by
    ext l
    rw [hw_const l]
    dsimp only [w, y]
    rw [su2RotSubgroup_zero, sphereRotFlow_zero, su2SphereIso_one]
  have hact : su2SphereAct (su2RotSubgroup j k t) (sphereRotFlow j k t x) = x :=
    Subtype.ext (by rw [coe_su2SphereAct]; exact hw_eq)
  calc su2SphereAct (su2RotSubgroup j k t)⁻¹ x
    _ = su2SphereAct (su2RotSubgroup j k t)⁻¹
          (su2SphereAct (su2RotSubgroup j k t) (sphereRotFlow j k t x)) := by rw [hact]
    _ = su2SphereAct ((su2RotSubgroup j k t)⁻¹ * su2RotSubgroup j k t)
          (sphereRotFlow j k t x) := (su2SphereAct_mul _ _ _).symm
    _ = sphereRotFlow j k t x := by rw [inv_mul_cancel, su2SphereAct_one]

private lemma pow_mem_sphereSmoothSubmodule {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (n : ℕ) : f ^ n ∈ sphereSmoothSubmodule := by
  induction n with
  | zero => simpa using one_mem_sphereSmoothSubmodule
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_sphereSmoothSubmodule ih hf

/-- Every Berezin symbol `σ_T` is a polynomial of degree `≤ d` in the ambient coordinates of `S²`,
hence belongs to `C^∞(S², ℂ)`. -/
theorem berezinSymbolFun_mem_sphereSmoothSubmodule (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    berezinSymbolFun d T ∈ sphereSmoothSubmodule := by
  let pPlus : C(SphereSpace, ℂ) := ((2 : ℂ)⁻¹) • ((1 : C(SphereSpace, ℂ)) + sphereCoord 2)
  let pMinus : C(SphereSpace, ℂ) := ((2 : ℂ)⁻¹) • ((1 : C(SphereSpace, ℂ)) - sphereCoord 2)
  let zPlus : C(SphereSpace, ℂ) := ((2 : ℂ)⁻¹) • (sphereCoord 0 + Complex.I • sphereCoord 1)
  let zMinus : C(SphereSpace, ℂ) := ((2 : ℂ)⁻¹) • (sphereCoord 0 - Complex.I • sphereCoord 1)
  have hpPlus : pPlus ∈ sphereSmoothSubmodule :=
    sphereSmoothSubmodule.smul_mem _
      (sphereSmoothSubmodule.add_mem one_mem_sphereSmoothSubmodule
        (sphereCoord_mem_sphereSmoothSubmodule 2))
  have hpMinus : pMinus ∈ sphereSmoothSubmodule :=
    sphereSmoothSubmodule.smul_mem _
      (sphereSmoothSubmodule.sub_mem one_mem_sphereSmoothSubmodule
        (sphereCoord_mem_sphereSmoothSubmodule 2))
  have hzPlus : zPlus ∈ sphereSmoothSubmodule :=
    sphereSmoothSubmodule.smul_mem _
      (sphereSmoothSubmodule.add_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
        (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)))
  have hzMinus : zMinus ∈ sphereSmoothSubmodule :=
    sphereSmoothSubmodule.smul_mem _
      (sphereSmoothSubmodule.sub_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
        (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)))
  let poly (i j : Fin (d + 1)) : C(SphereSpace, ℂ) :=
    if i ≤ j then
      pPlus ^ (i : ℕ) * pMinus ^ (d - (j : ℕ)) * zMinus ^ ((j : ℕ) - (i : ℕ))
    else
      pPlus ^ (j : ℕ) * pMinus ^ (d - (i : ℕ)) * zPlus ^ ((i : ℕ) - (j : ℕ))
  have hpoly_mem (i j : Fin (d + 1)) : poly i j ∈ sphereSmoothSubmodule := by
    dsimp only [poly]
    split_ifs
    · exact mul_mem_sphereSmoothSubmodule
        (mul_mem_sphereSmoothSubmodule (pow_mem_sphereSmoothSubmodule hpPlus _)
          (pow_mem_sphereSmoothSubmodule hpMinus _))
        (pow_mem_sphereSmoothSubmodule hzMinus _)
    · exact mul_mem_sphereSmoothSubmodule
        (mul_mem_sphereSmoothSubmodule (pow_mem_sphereSmoothSubmodule hpPlus _)
          (pow_mem_sphereSmoothSubmodule hpMinus _))
        (pow_mem_sphereSmoothSubmodule hzPlus _)
  have heq : berezinSymbolFun d T =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        ((Real.sqrt (d.choose i) : ℂ) * (Real.sqrt (d.choose j) : ℂ) *
          fuzzyMatEquiv d T (i, j)) • poly i j := by
    ext x
    obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
    set a : ℂ := g.1 0 0
    set b : ℂ := g.1 1 0
    have hunit : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      have hu := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
        (Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2))
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, Fin.sum_univ_two, RCLike.star_def] at hu
      simpa only [a, b, mul_comm] using hu
    have hrot (l : Fin 3) : (su2ToSphere g : SphereAmbient) l =
        (TauCeti.pauliRotation
          (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) *ᵥ
            Pi.single 2 1) l := by
      simp [coe_su2ToSphere, TauCeti.SU2.coe_toSO3]
    have hx0 : (su2ToSphere g : SphereAmbient) 0 = 2 * (b * starRingEnd ℂ a).re := by
      rw [hrot 0, TauCeti.pauliRotation_mulVec_single_two]; rfl
    have hx1 : (su2ToSphere g : SphereAmbient) 1 = 2 * (b * starRingEnd ℂ a).im := by
      rw [hrot 1, TauCeti.pauliRotation_mulVec_single_two]; rfl
    have hx2 : (su2ToSphere g : SphereAmbient) 2 = 2 * Complex.normSq a - 1 :=
      su2ToSphere_coord_two g
    have hpPlus_val : pPlus (su2ToSphere g) = a * starRingEnd ℂ a := by
      simp only [pPlus, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
        sphereCoord_apply, smul_eq_mul, hx2, Complex.mul_conj]
      push_cast; ring
    have hpMinus_val : pMinus (su2ToSphere g) = b * starRingEnd ℂ b := by
      have h1 : pMinus (su2ToSphere g) = 1 - pPlus (su2ToSphere g) := by
        simp only [pMinus, pPlus, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.add_apply, ContinuousMap.one_apply, sphereCoord_apply, smul_eq_mul]
        ring
      rw [h1, hpPlus_val]
      linear_combination -hunit
    have hzPlus_val : zPlus (su2ToSphere g) = b * starRingEnd ℂ a := by
      have hreim : ((b * starRingEnd ℂ a).re : ℂ) +
          Complex.I * ((b * starRingEnd ℂ a).im : ℂ) = b * starRingEnd ℂ a := by
        rw [mul_comm Complex.I]; exact Complex.re_add_im (b * starRingEnd ℂ a)
      simp only [zPlus, ContinuousMap.smul_apply, ContinuousMap.add_apply, sphereCoord_apply,
        smul_eq_mul, hx0, hx1]
      push_cast
      linear_combination hreim
    have hzMinus_val : zMinus (su2ToSphere g) = a * starRingEnd ℂ b := by
      have hconj := congrArg (starRingEnd ℂ) hzPlus_val
      have hconj_rhs : starRingEnd ℂ (b * starRingEnd ℂ a) = a * starRingEnd ℂ b := by
        rw [map_mul, starRingEnd_self_apply, mul_comm]
      rw [hconj_rhs] at hconj
      rw [← hconj]
      simp only [zMinus, zPlus, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, sphereCoord_apply, smul_eq_mul, map_mul, map_add, map_inv₀,
        map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hv_apply (i : Fin (d + 1)) :
        fuzzyRep d g (highestWeightVec d) i =
          (Real.sqrt (d.choose i) : ℂ) * a ^ (i : ℕ) * b ^ (d - (i : ℕ)) := by
      rw [highestWeightVec_eq_coherentVec, fuzzyRep_coherentVec, coherentVec_apply]
      have h0 : ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) 0 = a := by
        simp [a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) 1 = b := by
        simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
    have hTv_apply (i : Fin (d + 1)) :
        T (fuzzyRep d g (highestWeightVec d)) i =
          ∑ j : Fin (d + 1), fuzzyMatEquiv d T (i, j) * fuzzyRep d g (highestWeightVec d) j := by
      have h := fuzzyMatEquiv_symm_apply d (fuzzyMatEquiv d T)
        (fuzzyRep d g (highestWeightVec d)) i
      rwa [LinearEquiv.symm_apply_apply] at h
    rw [berezinSymbolFun_su2ToSphere_eq_inner, PiLp.inner_apply]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, hTv_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_apply i, hv_apply j]
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    have hi_le : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hj_le : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
    have hmonom : (starRingEnd ℂ a) ^ (i : ℕ) * (starRingEnd ℂ b) ^ (d - (i : ℕ)) *
        (a ^ (j : ℕ) * b ^ (d - (j : ℕ))) = poly i j (su2ToSphere g) := by
      dsimp only [poly]
      split_ifs with hij
      · have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
        simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, hpPlus_val, hpMinus_val,
          hzMinus_val, mul_pow]
        have ha_exp : a ^ (j : ℕ) = a ^ (i : ℕ) * a ^ ((j : ℕ) - (i : ℕ)) := by
          rw [← pow_add, Nat.add_sub_of_le hij_nat]
        have hb_exp : (starRingEnd ℂ b) ^ (d - (i : ℕ)) =
            (starRingEnd ℂ b) ^ (d - (j : ℕ)) * (starRingEnd ℂ b) ^ ((j : ℕ) - (i : ℕ)) := by
          rw [← pow_add, show d - (j : ℕ) + ((j : ℕ) - (i : ℕ)) = d - (i : ℕ) by omega]
        rw [ha_exp, hb_exp]; ring
      · have hji_nat : (j : ℕ) ≤ (i : ℕ) := le_of_not_ge hij
        simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, hpPlus_val, hpMinus_val,
          hzPlus_val, mul_pow]
        have ha_exp : (starRingEnd ℂ a) ^ (i : ℕ) =
            (starRingEnd ℂ a) ^ (j : ℕ) * (starRingEnd ℂ a) ^ ((i : ℕ) - (j : ℕ)) := by
          rw [← pow_add, Nat.add_sub_of_le hji_nat]
        have hb_exp : b ^ (d - (j : ℕ)) =
            b ^ (d - (i : ℕ)) * b ^ ((i : ℕ) - (j : ℕ)) := by
          rw [← pow_add, show d - (i : ℕ) + ((i : ℕ) - (j : ℕ)) = d - (j : ℕ) by omega]
        rw [ha_exp, hb_exp]; ring
    linear_combination
      (Real.sqrt (d.choose i) : ℂ) * (Real.sqrt (d.choose j) : ℂ) *
        fuzzyMatEquiv d T (i, j) * hmonom
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    sphereSmoothSubmodule.smul_mem _ (hpoly_mem i j)

/-- Infinitesimal `su(2)`-equivariance of the Berezin symbol:
`X_{jk}(σ_T) = σ([L_{jk}, T])`. -/
theorem sphereRotDeriv_berezinSymbolFun (d : ℕ) (j k : Fin 3) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    sphereRotDeriv j k (berezinSymbolFun d T) =
      berezinSymbolFun d (fuzzyGen d j k * T - T * fuzzyGen d j k) := by
  ext x
  let ev : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S ↦ berezinSymbolFun d S x
        map_add' := fun S₁ S₂ ↦ by rw [berezinSymbolFun_add, ContinuousMap.add_apply]
        map_smul' := fun c S ↦ by rw [berezinSymbolFun_smul, ContinuousMap.smul_apply]; rfl }
  have hL : HasDerivAt
      (fun t : ℝ ↦ berezinSymbolFun d (fuzzyConjugation d (su2RotSubgroup j k t) T) x)
      (berezinSymbolFun d (fuzzyGen d j k * T - T * fuzzyGen d j k) x) 0 := by
    have h := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_fuzzyConjugation d j k T)
    simpa [ev, Function.comp_def] using h
  have hR : HasDerivAt (fun t : ℝ ↦ berezinSymbolFun d T (sphereRotFlow j k t x))
      (sphereRotDeriv j k (berezinSymbolFun d T) x) 0 := by
    simpa [sphereRotFlow_zero] using
      hasDerivAt_sphereRotFlow j k (berezinSymbolFun_mem_sphereSmoothSubmodule d T) x 0
  have hfun : (fun t : ℝ ↦ berezinSymbolFun d (fuzzyConjugation d (su2RotSubgroup j k t) T) x) =
      fun t : ℝ ↦ berezinSymbolFun d T (sphereRotFlow j k t x) := by
    funext t
    rw [berezinSymbolFun_fuzzyConjugation, su2SphereAct_su2RotSubgroup_inv]
  rw [hfun] at hL
  exact hR.unique hL

/-- Infinitesimal `su(2)`-equivariance of Berezin quantization:
`[L_{jk}, σ̆_f] = σ̆(X_{jk}(f))` for every `f ∈ C^∞(S², ℂ)`. -/
theorem comm_fuzzyGen_berezinQuantOp (d : ℕ) (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    fuzzyGen d j k * berezinQuantOp d f - berezinQuantOp d f * fuzzyGen d j k =
      berezinQuantOp d (sphereRotDeriv j k f) := by
  set A : FuzzyV d →L[ℂ] FuzzyV d :=
    fuzzyGen d j k * berezinQuantOp d f - berezinQuantOp d f * fuzzyGen d j k
  set B : FuzzyV d →L[ℂ] FuzzyV d := berezinQuantOp d (sphereRotDeriv j k f)
  have htr_eq (T : FuzzyV d →L[ℂ] FuzzyV d) :
      LinearMap.trace ℂ (FuzzyV d) ((A * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
      LinearMap.trace ℂ (FuzzyV d)
        ((B * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
    have hne : ((d + 1 : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero d)
    apply mul_left_cancel₀ hne
    rw [← berezin_adjoint_bilinear_sphere d (sphereRotDeriv j k f) T,
      integral_sphereRotDeriv_mul j k hf (berezinSymbolFun_mem_sphereSmoothSubmodule d T),
      sphereRotDeriv_berezinSymbolFun,
      berezin_adjoint_bilinear_sphere d f (fuzzyGen d j k * T - T * fuzzyGen d j k),
      ← mul_neg]
    congr 1
    set Q := berezinQuantOp d f
    set L := fuzzyGen d j k
    have h1 : ((Q * (L * T - T * L) : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
        ((Q * L * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) -
        ((Q * T * L : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
      rw [mul_sub, mul_assoc, mul_assoc]; rfl
    have h2 : ((A * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
        ((L * Q * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) -
        ((Q * L * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
      dsimp only [A, Q, L]
      rw [sub_mul]; rfl
    have hcyc :
        LinearMap.trace ℂ (FuzzyV d)
          ((Q * T * L : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) =
        LinearMap.trace ℂ (FuzzyV d)
          ((L * Q * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) := by
      rw [mul_assoc L Q T]
      exact LinearMap.trace_mul_comm ℂ
        ((Q * T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)
        ((L : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)
    rw [h1, h2, map_sub, map_sub, hcyc, neg_sub]
  have hzero : fuzzyMatEquiv d (A - B) = 0 := by
    have hinner : ⟪fuzzyMatEquiv d (A - B), fuzzyMatEquiv d (A - B)⟫_ℂ = 0 := by
      rw [inner_fuzzyMatEquiv_eq_trace]
      have hcomm := LinearMap.trace_mul_comm ℂ
        ((ContinuousLinearMap.adjoint (A - B) : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d)
        ((A - B : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)
      have hlhs :
          LinearMap.trace ℂ (FuzzyV d)
            ((ContinuousLinearMap.adjoint (A - B) * (A - B) : FuzzyV d →L[ℂ] FuzzyV d) :
              FuzzyV d →ₗ[ℂ] FuzzyV d) =
          LinearMap.trace ℂ (FuzzyV d)
            (((A - B) * ContinuousLinearMap.adjoint (A - B) : FuzzyV d →L[ℂ] FuzzyV d) :
              FuzzyV d →ₗ[ℂ] FuzzyV d) := hcomm
      rw [hlhs]
      have hsub : (((A - B) * ContinuousLinearMap.adjoint (A - B) : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d) =
          ((A * ContinuousLinearMap.adjoint (A - B) : FuzzyV d →L[ℂ] FuzzyV d) :
            FuzzyV d →ₗ[ℂ] FuzzyV d) -
          ((B * ContinuousLinearMap.adjoint (A - B) : FuzzyV d →L[ℂ] FuzzyV d) :
            FuzzyV d →ₗ[ℂ] FuzzyV d) := by
        rw [sub_mul]; rfl
      rw [hsub, map_sub, htr_eq, sub_self]
    exact inner_self_eq_zero.mp hinner
  exact sub_eq_zero.mp ((fuzzyMatEquiv d).injective (hzero.trans (map_zero _).symm))

end EquivarianceAndSmoothness

/-! ### 2. Lemma 20: `C¹`-Contractivity of Berezin Quantization -/

section Lemma14

private lemma pauliMat_eq_tauCeti (a : Fin 3) :
    pauliMat a = TauCeti.pauli (Pi.single a 1) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, TauCeti.pauli_apply]

/-- **Lemma 20**: Berezin quantization is contractive for the spectral-triple Lipschitz seminorm,
`‖[D_{d+1}, σ̆_f]‖ ≤ ‖[D_{S²}, f]‖` for all `f ∈ C^∞(S², ℂ)`. -/
theorem lipSeminorm_berezinQuant_le (d : ℕ) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    (fuzzySpectralTriple d).lipSeminorm (berezinQuant d (sphereOpOfContinuous f)) ≤
      sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) := by
  rw [berezinQuant_sphereOpOfContinuous, lipSeminorm_fuzzySpectralTriple,
    commutator_fuzzyDiracCLM_eq_blockOp, lipSeminorm_sphereSpectralTriple hf]
  have hblock :
      (fun i j : Fin 2 ↦
        (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1)) i j •
          (fuzzyGen d 0 1 * berezinQuantOp d f - berezinQuantOp d f * fuzzyGen d 0 1) +
        (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1)) i j •
          (fuzzyGen d 0 2 * berezinQuantOp d f - berezinQuantOp d f * fuzzyGen d 0 2) +
        (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1)) i j •
          (fuzzyGen d 1 2 * berezinQuantOp d f - berezinQuantOp d f * fuzzyGen d 1 2)) =
      fun i j : Fin 2 ↦ berezinQuantOp d
        ⟨fun x ↦ sphereOrbitalCommMat f x i j,
          (continuous_apply j).comp
            ((continuous_apply i).comp (sphereOrbitalCommMat f).continuous)⟩ := by
    funext i j
    rw [comm_fuzzyGen_berezinQuantOp d 0 1 hf, comm_fuzzyGen_berezinQuantOp d 0 2 hf,
      comm_fuzzyGen_berezinQuantOp d 1 2 hf, ← berezinQuantOp_smul, ← berezinQuantOp_smul,
      ← berezinQuantOp_smul, ← berezinQuantOp_add, ← berezinQuantOp_add]
    congr 1
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      sphereOrbitalCommMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pauliMat_eq_tauCeti]
    ring
  rw [hblock]
  exact norm_fuzzySpinorBlockOp_berezinQuant_le d (sphereOrbitalCommMat f)

/-- **Lemma 20**: Berezin quantization `berezinQuant d` is `C¹`-contractive from
`sphereSpectralTriple` to `fuzzySpectralTriple d`. -/
theorem isC1Contractive_berezinQuant (d : ℕ) :
    IsC1Contractive sphereSpectralTriple (fuzzySpectralTriple d) (berezinQuant d) where
  norm_le := norm_berezinQuant_le d
  mem_denseSubspace := fun _ ↦ trivial
  lipSeminorm_le := fun x ↦ by
    have hf : continuousOfSphereOp x.1 ∈ sphereSmoothSubmodule :=
      (mem_sphereSmoothSubspace_iff x.1).mp x.2
    have hx : x.1 = sphereOpOfContinuous (continuousOfSphereOp x.1) :=
      (sphereOpOfContinuous_continuousOfSphereOp x.1).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact lipSeminorm_berezinQuant_le d hf

end Lemma14

/-! ### 3. Lemma 21: Approximation of Smooth Functions by the Berezin Transform -/

section Lemma15

/-- The first moment `γ_d = ∫_{SU(2)} d_{S²}(e₂, g • e₂) H_P(g) dg` of the Berezin kernel
against the round geodesic distance on `S²`. -/
def sphereBerezinFirstMoment (d : ℕ) : ℝ :=
  ∫ g, Metric.sphericalDist northPole (su2ToSphere g) * berezinKernel d g
    ∂TauCeti.haarProb TauCeti.SU2

theorem sphereBerezinFirstMoment_def (d : ℕ) :
    sphereBerezinFirstMoment d =
      ∫ g, Metric.sphericalDist northPole (su2ToSphere g) * berezinKernel d g
        ∂TauCeti.haarProb TauCeti.SU2 := by rfl

theorem sphereBerezinFirstMoment_nonneg (d : ℕ) : 0 ≤ sphereBerezinFirstMoment d :=
  integral_nonneg fun g ↦ mul_nonneg (Metric.sphericalDist_nonneg _ _) (berezinKernel_nonneg d g)

theorem sphereBerezinFirstMoment_le (d : ℕ) :
    sphereBerezinFirstMoment d ≤ Real.pi / Real.sqrt (d + 2 : ℝ) :=
  berezinKernel_firstMoment_le d

theorem tendsto_sphereBerezinFirstMoment :
    Tendsto sphereBerezinFirstMoment atTop (𝓝 0) :=
  tendsto_berezinKernel_firstMoment

private lemma sphericalDist_su2ToSphere_mul_inv (g h : TauCeti.SU2) :
    Metric.sphericalDist (su2ToSphere g) (su2ToSphere (g * h⁻¹)) =
      Metric.sphericalDist northPole (su2ToSphere h⁻¹) := by
  rw [Metric.sphericalDist_def, Metric.sphericalDist_def]
  congr 1
  rw [su2ToSphere_def g, su2ToSphere_mul g h⁻¹, coe_su2SphereAct, coe_su2SphereAct]
  exact (su2SphereIso g).inner_map_map _ _

/-- **Lemma 21**: for every `f ∈ C^∞(S², ℂ)`, `‖f - σ(σ̆_f)‖ ≤ γ_d ‖[D_{S²}, f]‖`. -/
theorem norm_sub_berezinSymbol_quant_le (d : ℕ) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    ‖sphereOpOfContinuous f - berezinSymbol d (berezinQuant d (sphereOpOfContinuous f))‖ ≤
      sphereBerezinFirstMoment d * sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f) := by
  rw [berezinQuant_sphereOpOfContinuous, berezinSymbol_fuzzyOpOfCLM, ← map_sub,
    norm_sphereOpOfContinuous]
  set L : ℝ := sphereSpectralTriple.lipSeminorm (sphereOpOfContinuous f)
  have hL : 0 ≤ L := sphereSpectralTriple.lipSeminorm_nonneg _
  rw [ContinuousMap.norm_le _ (mul_nonneg (sphereBerezinFirstMoment_nonneg d) hL)]
  intro x
  obtain ⟨g, rfl⟩ := su2ToSphere_surjective x
  rw [ContinuousMap.sub_apply, berezinTransform_eq_convolution]
  have hint_ker : Integrable (fun h : TauCeti.SU2 ↦ (berezinKernel d h : ℂ))
      (TauCeti.haarProb TauCeti.SU2) :=
    (Complex.continuous_ofReal.comp (continuous_berezinKernel d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_conv : Integrable
      (fun h : TauCeti.SU2 ↦ f (su2ToSphere (g * h⁻¹)) * (berezinKernel d h : ℂ))
      (TauCeti.haarProb TauCeti.SU2) :=
    ((f.continuous.comp (continuous_su2ToSphere.comp (continuous_const.mul continuous_inv))).mul
      (Complex.continuous_ofReal.comp (continuous_berezinKernel d))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfg : f (su2ToSphere g) =
      ∫ h, f (su2ToSphere g) * (berezinKernel d h : ℂ) ∂TauCeti.haarProb TauCeti.SU2 := by
    rw [integral_const_mul, integral_complex_ofReal, integral_berezinKernel, Complex.ofReal_one,
      mul_one]
  have hdiff : f (su2ToSphere g) -
        ∫ h, f (su2ToSphere (g * h⁻¹)) * (berezinKernel d h : ℂ) ∂TauCeti.haarProb TauCeti.SU2 =
      ∫ h, (f (su2ToSphere g) - f (su2ToSphere (g * h⁻¹))) * (berezinKernel d h : ℂ)
        ∂TauCeti.haarProb TauCeti.SU2 := by
    conv_lhs => rw [hfg]
    rw [← integral_sub (hint_ker.const_mul (f (su2ToSphere g))) hint_conv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    ring
  rw [hdiff]
  have hint_norm : Integrable
      (fun h : TauCeti.SU2 ↦
        ‖(f (su2ToSphere g) - f (su2ToSphere (g * h⁻¹))) * (berezinKernel d h : ℂ)‖)
      (TauCeti.haarProb TauCeti.SU2) :=
    (((continuous_const.sub
        (f.continuous.comp
          (continuous_su2ToSphere.comp (continuous_const.mul continuous_inv)))).mul
      (Complex.continuous_ofReal.comp (continuous_berezinKernel d))).norm)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable
      (fun h : TauCeti.SU2 ↦
        L * (Metric.sphericalDist northPole (su2ToSphere h⁻¹) * berezinKernel d h))
      (TauCeti.haarProb TauCeti.SU2) :=
    (continuous_const.mul
      ((Metric.continuous_sphericalDist.comp
          (continuous_const.prodMk (continuous_su2ToSphere.comp continuous_inv))).mul
        (continuous_berezinKernel d))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt (h : TauCeti.SU2) :
      ‖(f (su2ToSphere g) - f (su2ToSphere (g * h⁻¹))) * (berezinKernel d h : ℂ)‖ ≤
        L * (Metric.sphericalDist northPole (su2ToSphere h⁻¹) * berezinKernel d h) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (berezinKernel_nonneg d h), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (berezinKernel_nonneg d h)
    rw [← sphericalDist_su2ToSphere_mul_inv g h]
    exact norm_sub_le_lipSeminorm_mul_sphericalDist hf (su2ToSphere g) (su2ToSphere (g * h⁻¹))
  have hinv_eq :
      ∫ h, Metric.sphericalDist northPole (su2ToSphere h⁻¹) * berezinKernel d h
        ∂TauCeti.haarProb TauCeti.SU2 = sphereBerezinFirstMoment d := by
    have hsub := MeasureTheory.integral_inv_eq_self
      (fun h : TauCeti.SU2 ↦ Metric.sphericalDist northPole (su2ToSphere h) * berezinKernel d h)
      (TauCeti.haarProb TauCeti.SU2)
    rw [sphereBerezinFirstMoment_def, ← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [berezinKernel_inv]
  calc ‖∫ h, (f (su2ToSphere g) - f (su2ToSphere (g * h⁻¹))) * (berezinKernel d h : ℂ)
          ∂TauCeti.haarProb TauCeti.SU2‖
    _ ≤ ∫ h, ‖(f (su2ToSphere g) - f (su2ToSphere (g * h⁻¹))) * (berezinKernel d h : ℂ)‖
          ∂TauCeti.haarProb TauCeti.SU2 := norm_integral_le_integral_norm _
    _ ≤ ∫ h, L * (Metric.sphericalDist northPole (su2ToSphere h⁻¹) * berezinKernel d h)
          ∂TauCeti.haarProb TauCeti.SU2 := integral_mono hint_norm hint_rhs hpt
    _ = L * ∫ h, Metric.sphericalDist northPole (su2ToSphere h⁻¹) * berezinKernel d h
          ∂TauCeti.haarProb TauCeti.SU2 := integral_const_mul L _
    _ = sphereBerezinFirstMoment d * L := by rw [hinv_eq, mul_comm]

/-- Subspace-typed form of **Lemma 21** matching `IsApproximateOrderIsoWith.approx_target`. -/
theorem norm_berezinSymbol_quant_sub_le (d : ℕ) (a : sphereSmoothSubspace) :
    ‖berezinSymbol d (berezinQuant d a.1) - a.1‖ ≤
      sphereBerezinFirstMoment d * sphereSpectralTriple.lipSeminorm a.1 := by
  have hf : continuousOfSphereOp a.1 ∈ sphereSmoothSubmodule :=
    (mem_sphereSmoothSubspace_iff a.1).mp a.2
  have ha : a.1 = sphereOpOfContinuous (continuousOfSphereOp a.1) :=
    (sphereOpOfContinuous_continuousOfSphereOp a.1).symm
  rw [norm_sub_rev]
  conv_lhs => rw [ha]
  conv_rhs => rw [ha]
  exact norm_sub_berezinSymbol_quant_le d hf

end Lemma15

/-! ### 4. Lemma 22: `C¹`-Contractivity of the Berezin Symbol -/

section Lemma16

/-- The Berezin symbol maps `fuzzyOpSys d` into the smooth dense subspace
`sphereSmoothSubspace`. -/
theorem berezinSymbol_mem_sphereSmoothSubspace (d : ℕ) (x : fuzzyOpSys d) :
    berezinSymbol d x ∈ sphereSmoothSubspace := by
  rw [berezinSymbol_apply]
  exact (sphereOpOfContinuous_mem_sphereSmoothSubspace_iff _).mpr
    (berezinSymbolFun_mem_sphereSmoothSubmodule d (clmOfFuzzyOp d x))

/-- **Lemma 22**: the Berezin symbol is contractive for the spectral-triple Lipschitz seminorm,
`‖[D_{S²}, σ_T]‖ ≤ ‖[D_{d+1}, T]‖` for all `T ∈ L(V_{d+1})`. -/
theorem lipSeminorm_berezinSymbol_le (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    sphereSpectralTriple.lipSeminorm (berezinSymbol d (fuzzyOpOfCLM d T)) ≤
      (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  rw [berezinSymbol_fuzzyOpOfCLM,
    lipSeminorm_sphereSpectralTriple (berezinSymbolFun_mem_sphereSmoothSubmodule d T),
    lipSeminorm_fuzzySpectralTriple, commutator_fuzzyDiracCLM_eq_blockOp]
  let B : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun i j ↦
    (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1)) i j •
      (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) +
    (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1)) i j •
      (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
    (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1)) i j •
      (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)
  have hmat : sphereOrbitalCommMat (berezinSymbolFun d T) =
      ⟨fun x i j ↦ berezinSymbolFun d (B i j) x,
        continuous_matrix fun i j ↦ (berezinSymbolFun d (B i j)).continuous⟩ := by
    refine ContinuousMap.ext fun x ↦ Matrix.ext fun i j ↦ ?_
    change sphereOrbitalCommMat (berezinSymbolFun d T) x i j = berezinSymbolFun d (B i j) x
    simp only [sphereOrbitalCommMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      sphereRotDeriv_berezinSymbolFun, B, berezinSymbolFun_add, berezinSymbolFun_smul,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, pauliMat_eq_tauCeti]
    ring
  rw [hmat]
  exact norm_matrixFuncSpinorOp_berezinSymbol_le d B

/-- **Lemma 22**: the Berezin symbol `berezinSymbol d` is `C¹`-contractive from
`fuzzySpectralTriple d` to `sphereSpectralTriple`. -/
theorem isC1Contractive_berezinSymbol (d : ℕ) :
    IsC1Contractive (fuzzySpectralTriple d) sphereSpectralTriple (berezinSymbol d) where
  norm_le := norm_berezinSymbol_le d
  mem_denseSubspace x := berezinSymbol_mem_sphereSmoothSubspace d x.1
  lipSeminorm_le x := by
    have hx : x.1 = fuzzyOpOfCLM d (clmOfFuzzyOp d x.1) :=
      (fuzzyOpOfCLM_clmOfFuzzyOp d x.1).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact lipSeminorm_berezinSymbol_le d (clmOfFuzzyOp d x.1)

end Lemma16

end

end Papers.arxiv_2005_08544
