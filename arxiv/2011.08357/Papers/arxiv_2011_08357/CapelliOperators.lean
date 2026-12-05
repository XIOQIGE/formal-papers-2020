module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.Representation
public import Papers.arxiv_2011_08357.DiffPairing
public import Papers.arxiv_2011_08357.Determinant

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Capelli Operators, Capelli Eigenvalues, and the Abstract Capelli Problem

Formalizes the projections onto the irreducible `osp(1|2n)`-summands `V_ν`, the Capelli operators
`D_ν` (Definition 2.4), the Capelli basis of `𝒫𝒟(V)^𝔤` and its order filtration, the Capelli
eigenvalues `c_ν(μ)` (Problem 2.5) and their vanishing and normalization properties, the central
UEA spanning theorem (Theorem 2.7, `MainIntroTheorem`), and the affirmative resolution of the
Abstract Capelli Problem (Problem 2.1, `AbstractCapelliProblem`) from Sections 2 and 4 of Dene
Lepine, *Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- **Projections and Capelli operators**: `irredProj`, `irredProj_apply_mem_self`,
  `irredProj_apply_mem_ne`, `irredProj_comm_osp`, `irredProj_comm_parity`, `capelliOp`,
  `capelliOp_mem_polyDiffHomog`, `capelliOp_apply_mem_irredSummand_self`,
  `capelliOp_apply_mem_irredSummand_ne`, `capelliOp_apply_homog_eq_zero_of_lt`,
  `capelliOp_isHomogeneous_zero`, `capelliOp_mem_polyDiffInvariant`,
  `capelliOp_eq_of_mem_polyDiffHomog`.
- **Capelli basis and Eq. (2.6)**: `polyDiffHomogInv`, `polyDiffOrderLeInv`,
  `capelliOp_mem_polyDiffHomogInv`, `capelliOp_mem_polyDiffOrderLeInv`,
  `linearIndependent_capelliOp_homog`, `span_capelliOp_homog`,
  `linearIndependent_capelliOp_orderLe`, `mem_span_capelliOp_orderLe`,
  `span_capelliOp_orderLe_eq_polyDiffOrderLeInv`, `mem_span_capelliOp_invariant`,
  `linearIndependent_capelliOp`, `span_capelliOp_eq_polyDiffInvariant`, `capelliBasis`,
  `polyDiffInvariantEquivDirectSum`.
- **Capelli eigenvalues**: `capelliEigenvalue`, `capelliOp_apply_mem_irredSummand`,
  `capelliEigenvalue_unique`, `capelliEigenvalue_self`,
  `capelliEigenvalue_eq_zero_of_partSize_lt`, `capelliEigenvalue_eq_zero_of_partSize_eq_ne`,
  `capelliEigenvalue_eq_kronecker_of_le`.
- **Theorem 2.7 (`MainIntroTheorem`) and Problem 2.1 (`AbstractCapelliProblem`)**:
  `casimirOp_mem_polyDiffOrderLe_two`, `basisElemUEA_mem_polyDiffOrderLe`,
  `linearIndependent_basisElemUEA_image`, `span_basisElemUEA_eq_polyDiffOrderLeInv`,
  `capelliOp_mem_span_basisElemUEA`, `exists_coeffs_capelliOp_eq_sum_basisElemUEA`,
  `centerToPolyDiffInvariant_surjective`.

## Source correspondence

- §2 (`lines 203–205`, `AbstractCapelliProblem`): `centerToPolyDiffInvariant_surjective`.
- §2 (`lines 255–267`, Eq. (2.6), Definition 2.4, `CapEvalProb`): `irredProj`, `capelliOp`,
  `capelliOp_mem_polyDiffInvariant`, `linearIndependent_capelliOp`,
  `span_capelliOp_eq_polyDiffInvariant`, `capelliBasis`, `polyDiffInvariantEquivDirectSum`,
  `capelliEigenvalue`, `capelliEigenvalue_eq_kronecker_of_le`.
- §2 (`lines 312–317`, `MainIntroTheorem`) and §4 (`lines 944–954`):
  `casimirOp_mem_polyDiffOrderLe_two`, `basisElemUEA_mem_polyDiffOrderLe`,
  `linearIndependent_basisElemUEA_image`, `capelliOp_mem_span_basisElemUEA`,
  `exists_coeffs_capelliOp_eq_sum_basisElemUEA`.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2011_08357

/-! ### Irreducible summand projections `irredProj` and Capelli operators `capelliOp` -/

private lemma coe_polyDiffOp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PolyDiffOp n) :
    ((∑ i ∈ s, f i : PolyDiffOp n) : Module.End ℂ (SuperPoly n)) =
      ∑ i ∈ s, (f i : Module.End ℂ (SuperPoly n)) :=
  map_sum (PolyDiffOp n).val f s

private noncomputable def irredSummandEquiv (n k : ℕ) :
    (⨁ ν : dualPartSet k n, (irredSummand n ν.1).comap (superPolyHomog n k).subtype) ≃ₗ[ℂ]
      superPolyHomog n k :=
  LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun ν : dualPartSet k n ↦
      (irredSummand n ν.1).comap (superPolyHomog n k).subtype)
    (irredSummand_isInternal n k)

private lemma eq_of_apply_irredSummand {n k : ℕ}
    {f g : superPolyHomog n k →ₗ[ℂ] SuperPoly n}
    (h : ∀ μ ∈ dualPartSet k n, ∀ v : superPolyHomog n k,
      (v : SuperPoly n) ∈ irredSummand n μ → f v = g v) : f = g := by
  have hle : superPolyHomog n k ≤
      Submodule.map (superPolyHomog n k).subtype (LinearMap.ker (f - g)) := by
    refine le_trans (le_of_eq (superPolyHomog_eq_iSup_irredSummand n k))
      (iSup₂_le fun μ hμ u hu ↦ ?_)
    have hμ' := mem_dualPartSet_iff.mp hμ
    have hu_hom : u ∈ superPolyHomog n k :=
      hμ'.2.1 ▸ irredSummand_le_superPolyHomog hμ'.1 hu
    exact ⟨⟨u, hu_hom⟩, sub_eq_zero.mpr (h μ hμ ⟨u, hu_hom⟩ hu), rfl⟩
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp (hle v.2)
  exact sub_eq_zero.mp ((Subtype.ext hweq : w = v) ▸ hw)

/-- Projection onto the irreducible summand `V_ν` inside `𝒫^{ν₁ + ν₂}(V)` along the internal
direct-sum decomposition `𝒫^k(V) = ⨁_{μ ∈ Λ_n^*(k)} V_μ` (and `0` when `¬ IsDualLambda n ν`). -/
noncomputable def irredProj (n : ℕ) (ν : ℕ × ℕ) :
    Module.End ℂ (superPolyHomog n (ν.1 + ν.2)) :=
  if hν_mem : ν ∈ dualPartSet (ν.1 + ν.2) n then
    (((irredSummand n ν).comap (superPolyHomog n (ν.1 + ν.2)).subtype).subtype.comp
      (DirectSum.component ℂ (dualPartSet (ν.1 + ν.2) n)
        (fun μ ↦ ↥((irredSummand n μ.1).comap (superPolyHomog n (ν.1 + ν.2)).subtype))
        ⟨ν, hν_mem⟩)).comp
      (irredSummandEquiv n (ν.1 + ν.2)).symm.toLinearMap
  else 0

private lemma irredSummandEquiv_symm_of_mem {n k : ℕ} (μ : dualPartSet k n)
    {v : superPolyHomog n k} (hv : (v : SuperPoly n) ∈ irredSummand n μ.1) :
    (irredSummandEquiv n k).symm v =
      DirectSum.lof ℂ (dualPartSet k n)
        (fun μ : dualPartSet k n ↦ ↥((irredSummand n μ.1).comap (superPolyHomog n k).subtype))
        μ ⟨v, Submodule.mem_comap.mpr hv⟩ := by
  apply (irredSummandEquiv n k).injective
  rw [LinearEquiv.apply_symm_apply]
  change v = DirectSum.coeLinearMap
      (fun μ : dualPartSet k n ↦ (irredSummand n μ.1).comap (superPolyHomog n k).subtype)
      (DirectSum.lof ℂ (dualPartSet k n) _ μ ⟨v, Submodule.mem_comap.mpr hv⟩)
  rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]

/-- For `ν ∈ Λ_n^*`, `irredProj n ν` acts as the identity on `V_ν`. -/
theorem irredProj_apply_mem_self {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν)
    {v : superPolyHomog n (ν.1 + ν.2)} (hv : (v : SuperPoly n) ∈ irredSummand n ν) :
    irredProj n ν v = v := by
  have hν_mem : ν ∈ dualPartSet (ν.1 + ν.2) n :=
    mem_dualPartSet_iff_sub_le.mpr ⟨hν.1, rfl, hν.2⟩
  dsimp only [irredProj]
  rw [dite_eq_left_of_eq_true (eq_true hν_mem)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [irredSummandEquiv_symm_of_mem ⟨ν, hν_mem⟩ hv, DirectSum.component.of]
  simp

/-- For `ν ∈ Λ_n^*` and `μ ∈ dualPartSet (ν₁ + ν₂) n` with `μ ≠ ν`, `irredProj n ν` annihilates
`V_μ`. -/
theorem irredProj_apply_mem_ne {n : ℕ} {ν μ : ℕ × ℕ} (hν : IsDualLambda n ν)
    (hμ : μ ∈ dualPartSet (ν.1 + ν.2) n) (hne : μ ≠ ν)
    {v : superPolyHomog n (ν.1 + ν.2)} (hv : (v : SuperPoly n) ∈ irredSummand n μ) :
    irredProj n ν v = 0 := by
  have hν_mem : ν ∈ dualPartSet (ν.1 + ν.2) n :=
    mem_dualPartSet_iff_sub_le.mpr ⟨hν.1, rfl, hν.2⟩
  dsimp only [irredProj]
  rw [dite_eq_left_of_eq_true (eq_true hν_mem)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [irredSummandEquiv_symm_of_mem ⟨μ, hμ⟩ hv, DirectSum.component.of]
  have hsub : (⟨μ, hμ⟩ : dualPartSet (ν.1 + ν.2) n) ≠ ⟨ν, hν_mem⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  rw [dite_eq_right_of_eq_false (eq_false hsub), map_zero]

private lemma irredProj_comm_of_mapsTo {n : ℕ} (ν : ℕ × ℕ) (T : Module.End ℂ (SuperPoly n))
    (hT_irred : ∀ μ ∈ dualPartSet (ν.1 + ν.2) n, ∀ u ∈ irredSummand n μ, T u ∈ irredSummand n μ)
    (hT_hom : ∀ u ∈ superPolyHomog n (ν.1 + ν.2), T u ∈ superPolyHomog n (ν.1 + ν.2))
    (v : superPolyHomog n (ν.1 + ν.2)) :
    (irredProj n ν ⟨T v.1, hT_hom v.1 v.2⟩ : SuperPoly n) = T (irredProj n ν v : SuperPoly n) := by
  let Tres : Module.End ℂ (superPolyHomog n (ν.1 + ν.2)) := T.restrict hT_hom
  have hfun : ((superPolyHomog n (ν.1 + ν.2)).subtype.comp (irredProj n ν)).comp Tres =
      T.comp ((superPolyHomog n (ν.1 + ν.2)).subtype.comp (irredProj n ν)) := by
    refine eq_of_apply_irredSummand fun μ hμ u hu ↦ ?_
    change (irredProj n ν ⟨T u.1, hT_hom u.1 u.2⟩ : SuperPoly n) =
      T (irredProj n ν u : SuperPoly n)
    by_cases hν_mem : ν ∈ dualPartSet (ν.1 + ν.2) n
    · have hν : IsDualLambda n ν := by
        have h := mem_dualPartSet_iff_sub_le.mp hν_mem; exact ⟨h.1, h.2.2⟩
      by_cases hμν : μ = ν
      · subst hμν
        rw [irredProj_apply_mem_self hν (hT_irred μ hμ u.1 hu), irredProj_apply_mem_self hν hu]
      · rw [irredProj_apply_mem_ne hν hμ hμν (hT_irred μ hμ u.1 hu),
          irredProj_apply_mem_ne hν hμ hμν hu, Submodule.coe_zero, map_zero]
    · simp only [irredProj, dite_eq_right_of_eq_false (eq_false hν_mem), LinearMap.zero_apply,
        Submodule.coe_zero, map_zero]
  exact LinearMap.congr_fun hfun v

/-- The parity involution `parityOp n` preserves each homogeneous space `𝒫^k(V)`. -/
theorem parityOp_mapsTo_homog (n k : ℕ) {u : SuperPoly n} (hu : u ∈ superPolyHomog n k) :
    parityOp n u ∈ superPolyHomog n k := by
  rw [superPolyHomog_eq_iSup_irredSummand n k] at hu ⊢
  refine (iSup₂_le fun μ hμ v hv ↦ Submodule.mem_iSup_of_mem μ
    (Submodule.mem_iSup_of_mem hμ ((irredSummand_isOspSubmodule n μ).parityOp_mem hv)) :
    (⨆ μ ∈ dualPartSet k n, irredSummand n μ) ≤
      (⨆ μ ∈ dualPartSet k n, irredSummand n μ).comap (parityOp n)) hu

/-- `irredProj n ν` commutes with the action of `osp(1|2n)` on `𝒫^{ν₁ + ν₂}(V)`. -/
theorem irredProj_comm_osp (n : ℕ) (ν : ℕ × ℕ) (X : Osp n)
    (v : superPolyHomog n (ν.1 + ν.2)) :
    (irredProj n ν
        ⟨glAction n X.1 v.1,
          polyDiffHomog_mapsTo_homog (glAction_mem_polyDiffHomog_one n X.1) v.2⟩ :
        SuperPoly n) =
      glAction n X.1 (irredProj n ν v : SuperPoly n) :=
  irredProj_comm_of_mapsTo ν (glAction n X.1)
    (fun μ _ _ hu ↦ irredSummand_isOspSubmodule n μ X hu)
    (fun _ hu ↦ polyDiffHomog_mapsTo_homog (glAction_mem_polyDiffHomog_one n X.1) hu) v

/-- `irredProj n ν` commutes with the parity involution `parityOp n` on `𝒫^{ν₁ + ν₂}(V)`. -/
theorem irredProj_comm_parity (n : ℕ) (ν : ℕ × ℕ) (v : superPolyHomog n (ν.1 + ν.2)) :
    (irredProj n ν ⟨parityOp n v.1, parityOp_mapsTo_homog n _ v.2⟩ : SuperPoly n) =
      parityOp n (irredProj n ν v : SuperPoly n) :=
  irredProj_comm_of_mapsTo ν (parityOp n)
    (fun μ _ _ hu ↦ (irredSummand_isOspSubmodule n μ).parityOp_mem hu)
    (fun _ hu ↦ parityOp_mapsTo_homog n _ hu) v

/-- Capelli operator `D_ν ∈ 𝒫𝒟(V)` (Definition 2.4): the unique operator in `𝒫𝒟^{ν₁ + ν₂}(V)`
whose restriction to `𝒫^{ν₁ + ν₂}(V)` is the projection `irredProj n ν` onto `V_ν`. -/
noncomputable def capelliOp (n : ℕ) (ν : ℕ × ℕ) : PolyDiffOp n :=
  ⟨((polyDiffHomogEquivEnd n (ν.1 + ν.2)).symm (irredProj n ν)).1,
    polyDiffHomog_le_polyDiffOp n (ν.1 + ν.2)
      ((polyDiffHomogEquivEnd n (ν.1 + ν.2)).symm (irredProj n ν)).2⟩

theorem capelliOp_def (n : ℕ) (ν : ℕ × ℕ) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) =
      ((polyDiffHomogEquivEnd n (ν.1 + ν.2)).symm (irredProj n ν)).1 := by rfl

/-- The underlying endomorphism of `capelliOp n ν` lies in `𝒫𝒟^{ν₁ + ν₂}(V)`. -/
theorem capelliOp_mem_polyDiffHomog (n : ℕ) (ν : ℕ × ℕ) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) ∈ polyDiffHomog n (ν.1 + ν.2) :=
  ((polyDiffHomogEquivEnd n (ν.1 + ν.2)).symm (irredProj n ν)).2

private lemma capelliOp_apply_homog (n : ℕ) (ν : ℕ × ℕ) (v : superPolyHomog n (ν.1 + ν.2)) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) v.1 = (irredProj n ν v : SuperPoly n) := by
  have h := LinearMap.congr_fun
    ((polyDiffHomogEquivEnd n (ν.1 + ν.2)).apply_symm_apply (irredProj n ν)) v
  have hv := congrArg Subtype.val h
  rwa [polyDiffHomogEquivEnd_apply, ← capelliOp_def] at hv

/-- For `ν ∈ Λ_n^*`, `capelliOp n ν` acts as the identity on `V_ν`. -/
theorem capelliOp_apply_mem_irredSummand_self {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν)
    {v : SuperPoly n} (hv : v ∈ irredSummand n ν) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) v = v := by
  have hv_hom : v ∈ superPolyHomog n (ν.1 + ν.2) := irredSummand_le_superPolyHomog hν.1 hv
  have h := capelliOp_apply_homog n ν ⟨v, hv_hom⟩
  rw [irredProj_apply_mem_self hν hv] at h
  exact h

/-- For `ν ∈ Λ_n^*` and `μ ∈ dualPartSet (ν₁ + ν₂) n` with `μ ≠ ν`, `capelliOp n ν` annihilates
`V_μ`. -/
theorem capelliOp_apply_mem_irredSummand_ne {n : ℕ} {ν μ : ℕ × ℕ} (hν : IsDualLambda n ν)
    (hμ : μ ∈ dualPartSet (ν.1 + ν.2) n) (hne : μ ≠ ν)
    {v : SuperPoly n} (hv : v ∈ irredSummand n μ) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) v = 0 := by
  have hμ_sub := mem_dualPartSet_iff.mp hμ
  have hv_hom : v ∈ superPolyHomog n (ν.1 + ν.2) :=
    hμ_sub.2.1 ▸ irredSummand_le_superPolyHomog hμ_sub.1 hv
  have h := capelliOp_apply_homog n ν ⟨v, hv_hom⟩
  rw [irredProj_apply_mem_ne hν hμ hne hv] at h
  exact h

/-- `capelliOp n ν` annihilates all homogeneous superpolynomials of degree strictly below
`ν₁ + ν₂`. -/
theorem capelliOp_apply_homog_eq_zero_of_lt {n : ℕ} {ν : ℕ × ℕ} {m : ℕ}
    (hm : m < ν.1 + ν.2) {v : SuperPoly n} (hv : v ∈ superPolyHomog n m) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) v = 0 :=
  polyDiffHomog_apply_homog_eq_zero_of_lt (capelliOp_mem_polyDiffHomog n ν) hv hm

/-- Every Capelli operator `capelliOp n ν` is parity-even (`0`-homogeneous). -/
theorem capelliOp_isHomogeneous_zero (n : ℕ) (ν : ℕ × ℕ) :
    TauCeti.LinearMap.IsHomogeneous (capelliOp n ν : Module.End ℂ (SuperPoly n))
      (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
  set F : Module.End ℂ (SuperPoly n) := (capelliOp n ν : Module.End ℂ (SuperPoly n))
  set F₀ := Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 0 F
  set F₁ := Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1 F
  have hF_sum : F₀ + F₁ = F :=
    Superalgebra.homogeneousPart_zero_add_homogeneousPart_one
      (superPolyParityGrading n) (superPolyParityGrading n) F
  have hF₁_mem : F₁ ∈ polyDiffHomog n (ν.1 + ν.2) :=
    homogeneousPart_mem_polyDiffHomog (capelliOp_mem_polyDiffHomog n ν) 1
  have hF₁_zero : F₁ = 0 := by
    have hkill : ∀ u : superPolyHomog n (ν.1 + ν.2), F₁ u.1 = 0 := by
      have hkill_par : ∀ w : superPolyHomog n (ν.1 + ν.2), F₁ (parityOp n w.1) = 0 := by
        intro w
        have hw_par : parityOp n w.1 ∈ superPolyHomog n (ν.1 + ν.2) :=
          parityOp_mapsTo_homog n _ w.2
        have hcomm : parityOp n (F w.1) = F (parityOp n w.1) := by
          rw [capelliOp_apply_homog n ν w, capelliOp_apply_homog n ν ⟨parityOp n w.1, hw_par⟩,
            irredProj_comm_parity]
        have hL : parityOp n (F w.1) = F₀ (parityOp n w.1) - F₁ (parityOp n w.1) := by
          rw [← hF_sum, LinearMap.add_apply, map_add,
            parityOp_apply_even (Superalgebra.isHomogeneous_homogeneousPart _ _ 0 F),
            parityOp_apply_odd (Superalgebra.isHomogeneous_homogeneousPart _ _ 1 F),
            sub_eq_add_neg]
        have hR : F (parityOp n w.1) = F₀ (parityOp n w.1) + F₁ (parityOp n w.1) := by
          rw [← hF_sum, LinearMap.add_apply]
        rw [hL, hR] at hcomm
        have h2 : (2 : ℂ) • F₁ (parityOp n w.1) = 0 := by
          rw [two_smul]
          have hsub := congrArg (fun z ↦ z - F₀ (parityOp n w.1) + F₁ (parityOp n w.1)) hcomm
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub.symm
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      intro u
      have hu_par := hkill_par ⟨parityOp n u.1, parityOp_mapsTo_homog n _ u.2⟩
      have hinv : parityOp n (parityOp n u.1) = u.1 :=
        LinearMap.congr_fun (parityOp_comp_parityOp n) u.1
      rwa [hinv] at hu_par
    have hres : polyDiffHomogRestrict n (ν.1 + ν.2) ⟨F₁, hF₁_mem⟩ =
        polyDiffHomogRestrict n (ν.1 + ν.2) 0 := by
      rw [map_zero]
      refine LinearMap.ext fun u ↦ Subtype.ext ?_
      rw [polyDiffHomogRestrict_apply]
      exact hkill u
    exact congrArg Subtype.val ((polyDiffHomog_restrict_bijective n (ν.1 + ν.2)).injective hres)
  rw [hF₁_zero, add_zero] at hF_sum
  exact hF_sum ▸ Superalgebra.isHomogeneous_homogeneousPart
    (superPolyParityGrading n) (superPolyParityGrading n) 0 F

/-- Every Capelli operator `capelliOp n ν` belongs to the invariant subalgebra `𝒫𝒟(V)^𝔤`. -/
theorem capelliOp_mem_polyDiffInvariant (n : ℕ) (ν : ℕ × ℕ) :
    capelliOp n ν ∈ polyDiffInvariant n := by
  set F : Module.End ℂ (SuperPoly n) := (capelliOp n ν : Module.End ℂ (SuperPoly n))
  have hF_mem : F ∈ polyDiffHomog n (ν.1 + ν.2) := capelliOp_mem_polyDiffHomog n ν
  have hF_even := capelliOp_isHomogeneous_zero n ν
  have hP0 : Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
      0 F = F := Superalgebra.homogeneousPart_of_isHomogeneous _ _ hF_even
  have hP1 : Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
      1 F = 0 :=
    Superalgebra.homogeneousPart_eq_zero_of_isHomogeneous_ne _ _ hF_even (by decide)
  change (⟨F, polyDiffHomog_le_polyDiffOp n (ν.1 + ν.2) hF_mem⟩ : PolyDiffOp n) ∈
    polyDiffInvariant n
  rw [mem_polyDiffInvariant_iff_on_homog hF_mem]
  intro d x _
  rw [hP0, hP1, Superalgebra.supercommutator_zero_left,
    Superalgebra.supercommutator_zero_arg_left]
  refine ⟨fun p hp ↦ ?_, fun _ _ ↦ rfl⟩
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, gospAction_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]
  have hFp_hom : F p ∈ superPolyHomog n (ν.1 + ν.2) := polyDiffHomog_mapsTo_homog hF_mem hp
  have heuler : F (eulerOp n p) = eulerOp n (F p) := by
    rw [eulerOp_apply_of_mem_homog hp, map_smul, eulerOp_apply_of_mem_homog hFp_hom]
  have hosp : F (glAction n x.2.1 p) = glAction n x.2.1 (F p) := by
    have hgl_hp : glAction n x.2.1 p ∈ superPolyHomog n (ν.1 + ν.2) :=
      polyDiffHomog_mapsTo_homog (glAction_mem_polyDiffHomog_one n x.2.1) hp
    rw [capelliOp_apply_homog n ν ⟨glAction n x.2.1 p, hgl_hp⟩,
      capelliOp_apply_homog n ν ⟨p, hp⟩]
    exact irredProj_comm_osp n ν x.2 ⟨p, hp⟩
  rw [heuler, hosp, sub_self]

/-- Uniqueness characterization of `capelliOp n ν`: an operator `F ∈ 𝒫𝒟^{ν₁ + ν₂}(V)` agreeing
with `capelliOp n ν` on every irreducible summand `V_μ` (`μ ∈ dualPartSet (ν₁ + ν₂) n`) equals
`capelliOp n ν`. -/
theorem capelliOp_eq_of_mem_polyDiffHomog {n : ℕ} {ν : ℕ × ℕ}
    {F : Module.End ℂ (SuperPoly n)} (hF : F ∈ polyDiffHomog n (ν.1 + ν.2))
    (hagree : ∀ μ ∈ dualPartSet (ν.1 + ν.2) n, ∀ v ∈ irredSummand n μ,
      F v = (capelliOp n ν : Module.End ℂ (SuperPoly n)) v) :
    F = (capelliOp n ν : Module.End ℂ (SuperPoly n)) := by
  have heq : F.comp (superPolyHomog n (ν.1 + ν.2)).subtype =
      (capelliOp n ν : Module.End ℂ (SuperPoly n)).comp (superPolyHomog n (ν.1 + ν.2)).subtype :=
    eq_of_apply_irredSummand fun μ hμ v hv ↦ hagree μ hμ v.1 hv
  have hres : polyDiffHomogRestrict n (ν.1 + ν.2) ⟨F, hF⟩ =
      polyDiffHomogRestrict n (ν.1 + ν.2)
        ⟨(capelliOp n ν : Module.End ℂ (SuperPoly n)), capelliOp_mem_polyDiffHomog n ν⟩ := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [polyDiffHomogRestrict_apply, polyDiffHomogRestrict_apply]
    exact LinearMap.congr_fun heq v
  exact congrArg Subtype.val ((polyDiffHomog_restrict_bijective n (ν.1 + ν.2)).injective hres)

/-! ### Capelli basis of `𝒫𝒟(V)^𝔤` and its order filtration -/

/-- Submodule of `𝔤`-invariant polynomial differential operators in diagonal degree `k`,
`𝒫𝒟^k(V)^𝔤 = 𝒫𝒟(V)^𝔤 ∩ 𝒫𝒟^k(V)`. -/
noncomputable def polyDiffHomogInv (n k : ℕ) : Submodule ℂ (PolyDiffOp n) :=
  (polyDiffInvariant n).toSubmodule ⊓
    (polyDiffHomog n k).comap (PolyDiffOp n).toSubmodule.subtype

theorem polyDiffHomogInv_def (n k : ℕ) :
    polyDiffHomogInv n k =
      (polyDiffInvariant n).toSubmodule ⊓
        (polyDiffHomog n k).comap (PolyDiffOp n).toSubmodule.subtype := by rfl

@[simp, grind =]
theorem mem_polyDiffHomogInv_iff {n k : ℕ} {D : PolyDiffOp n} :
    D ∈ polyDiffHomogInv n k ↔
      D ∈ polyDiffInvariant n ∧ (D : Module.End ℂ (SuperPoly n)) ∈ polyDiffHomog n k := Iff.rfl

/-- Submodule of `𝔤`-invariant polynomial differential operators of order at most `d`,
`⨁_{k=0}^d 𝒫𝒟^k(V)^𝔤`. -/
noncomputable def polyDiffOrderLeInv (n d : ℕ) : Submodule ℂ (PolyDiffOp n) :=
  (polyDiffInvariant n).toSubmodule ⊓
    (polyDiffOrderLe n d).comap (PolyDiffOp n).toSubmodule.subtype

theorem polyDiffOrderLeInv_def (n d : ℕ) :
    polyDiffOrderLeInv n d =
      (polyDiffInvariant n).toSubmodule ⊓
        (polyDiffOrderLe n d).comap (PolyDiffOp n).toSubmodule.subtype := by rfl

@[simp, grind =]
theorem mem_polyDiffOrderLeInv_iff {n d : ℕ} {D : PolyDiffOp n} :
    D ∈ polyDiffOrderLeInv n d ↔
      D ∈ polyDiffInvariant n ∧ (D : Module.End ℂ (SuperPoly n)) ∈ polyDiffOrderLe n d := Iff.rfl

/-- For `ν ∈ dualPartSet k n`, `capelliOp n ν` lies in `polyDiffHomogInv n k`. -/
theorem capelliOp_mem_polyDiffHomogInv {n k : ℕ} {ν : ℕ × ℕ} (hν : ν ∈ dualPartSet k n) :
    capelliOp n ν ∈ polyDiffHomogInv n k :=
  ⟨capelliOp_mem_polyDiffInvariant n ν,
    (mem_dualPartSet_iff.mp hν).2.1 ▸ capelliOp_mem_polyDiffHomog n ν⟩

/-- For `ν ∈ dualLambdaSet d n`, `capelliOp n ν` lies in `polyDiffOrderLeInv n d`. -/
theorem capelliOp_mem_polyDiffOrderLeInv {n d : ℕ} {ν : ℕ × ℕ} (hν : ν ∈ dualLambdaSet d n) :
    capelliOp n ν ∈ polyDiffOrderLeInv n d :=
  ⟨capelliOp_mem_polyDiffInvariant n ν,
    polyDiffHomog_le_polyDiffOrderLe (mem_dualLambdaSet_iff.mp hν).2.1
      (capelliOp_mem_polyDiffHomog n ν)⟩

/-- Linear independence of `{D_ν | ν ∈ dualPartSet k n}` over `ℂ`. -/
theorem linearIndependent_capelliOp_homog (n k : ℕ) :
    LinearIndependent ℂ (fun ν : dualPartSet k n ↦ capelliOp n ν.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum ν₀
  have hν₀_sub := mem_dualPartSet_iff_sub_le.mp ν₀.2
  have hν₀_dl : IsDualLambda n ν₀.1 := ⟨hν₀_sub.1, hν₀_sub.2.2⟩
  have heval := congrArg
    (fun D : PolyDiffOp n ↦ (D : Module.End ℂ (SuperPoly n)) (irredHwVec n ν₀.1)) hsum
  rw [Subalgebra.coe_zero, LinearMap.zero_apply, coe_polyDiffOp_sum, LinearMap.sum_apply,
    Finset.sum_eq_single ν₀] at heval
  · rw [SetLike.val_smul, LinearMap.smul_apply,
      capelliOp_apply_mem_irredSummand_self hν₀_dl (irredHwVec_mem_irredSummand hν₀_dl)] at heval
    exact (smul_eq_zero.mp heval).resolve_right (irredHwVec_ne_zero n ν₀.1)
  · intro ν _ hne
    have hν_sub := mem_dualPartSet_iff_sub_le.mp ν.2
    have hν_dl : IsDualLambda n ν.1 := ⟨hν_sub.1, hν_sub.2.2⟩
    have hν₀_mem : ν₀.1 ∈ dualPartSet (ν.1.1 + ν.1.2) n := hν_sub.2.1.symm ▸ ν₀.2
    rw [SetLike.val_smul, LinearMap.smul_apply,
      capelliOp_apply_mem_irredSummand_ne hν_dl hν₀_mem (fun h ↦ hne (Subtype.ext h.symm))
        (irredHwVec_mem_irredSummand hν₀_dl), smul_zero]
  · intro hna; exact absurd (Finset.mem_univ ν₀) hna

/-- The Capelli operators `{D_ν | ν ∈ dualPartSet k n}` span `polyDiffHomogInv n k`. -/
theorem span_capelliOp_homog (n k : ℕ) :
    Submodule.span ℂ (Set.range (fun ν : dualPartSet k n ↦ capelliOp n ν.1)) =
      polyDiffHomogInv n k := by
  classical
  refine le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨ν, rfl⟩; exact capelliOp_mem_polyDiffHomogInv ν.2)) ?_
  intro D hD
  have hsc : ∀ ν : dualPartSet k n,
      ∃ c : ℂ, ∀ v ∈ irredSummand n ν.1, (D : Module.End ℂ (SuperPoly n)) v = c • v := fun ν ↦ by
    have hν_sub := mem_dualPartSet_iff_sub_le.mp ν.2
    exact (polyDiffInvariant_existsUnique_scalar hD.1 ⟨hν_sub.1, hν_sub.2.2⟩).exists
  choose c hc using hsc
  let S : PolyDiffOp n := ∑ ν : dualPartSet k n, c ν • capelliOp n ν.1
  have hS_hom : (S : Module.End ℂ (SuperPoly n)) ∈ polyDiffHomog n k := by
    rw [coe_polyDiffOp_sum]
    exact Submodule.sum_mem _ fun ν _ ↦
      Submodule.smul_mem _ _ (capelliOp_mem_polyDiffHomogInv ν.2).2
  have hDS_zero : D - S = 0 := by
    have hdiff_mem : ((D - S : PolyDiffOp n) : Module.End ℂ (SuperPoly n)) ∈ polyDiffHomog n k :=
      sub_mem hD.2 hS_hom
    have hkill : ((D - S : PolyDiffOp n) : Module.End ℂ (SuperPoly n)).comp
        (superPolyHomog n k).subtype = 0 := by
      refine eq_of_apply_irredSummand fun μ hμ v hv ↦ ?_
      change ((D : Module.End ℂ (SuperPoly n)) v.1 - (S : Module.End ℂ (SuperPoly n)) v.1) = 0
      rw [hc ⟨μ, hμ⟩ v.1 hv, coe_polyDiffOp_sum, LinearMap.sum_apply,
        Finset.sum_eq_single ⟨μ, hμ⟩]
      · have hμ_sub := mem_dualPartSet_iff_sub_le.mp hμ
        rw [SetLike.val_smul, LinearMap.smul_apply,
          capelliOp_apply_mem_irredSummand_self ⟨hμ_sub.1, hμ_sub.2.2⟩ hv, sub_self]
      · intro ν _ hne
        have hν_sub := mem_dualPartSet_iff_sub_le.mp ν.2
        have hμ_mem : μ ∈ dualPartSet (ν.1.1 + ν.1.2) n := hν_sub.2.1.symm ▸ hμ
        rw [SetLike.val_smul, LinearMap.smul_apply,
          capelliOp_apply_mem_irredSummand_ne ⟨hν_sub.1, hν_sub.2.2⟩ hμ_mem
            (fun h ↦ hne (Subtype.ext h.symm)) hv, smul_zero]
      · intro hna; exact absurd (Finset.mem_univ _) hna
    have hres : polyDiffHomogRestrict n k ⟨((D - S : PolyDiffOp n) : Module.End ℂ (SuperPoly n)),
        hdiff_mem⟩ = polyDiffHomogRestrict n k 0 := by
      rw [map_zero]
      refine LinearMap.ext fun v ↦ Subtype.ext ?_
      rw [polyDiffHomogRestrict_apply]
      exact LinearMap.congr_fun hkill v
    exact Subtype.ext (congrArg (fun x : polyDiffHomog n k ↦ (x : Module.End ℂ (SuperPoly n)))
      ((polyDiffHomog_restrict_bijective n k).injective hres))
  rw [sub_eq_zero.mp hDS_zero]
  exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

private lemma polyDiffHomog_sum_eq_zero {n : ℕ} {s : Finset ℕ}
    {f : ℕ → Module.End ℂ (SuperPoly n)} (hf : ∀ k ∈ s, f k ∈ polyDiffHomog n k)
    (hsum : ∑ k ∈ s, f k = 0) : ∀ k ∈ s, f k = 0 := by
  classical
  intro k hk
  have h1 : f k ∈ polyDiffHomog n k := hf k hk
  have h2 : f k ∈ ⨆ (j : ℕ) (_ : j ≠ k), polyDiffHomog n j := by
    have heq : f k = -(∑ j ∈ s.erase k, f j) :=
      eq_neg_of_add_eq_zero_left (by rwa [Finset.add_sum_erase s f hk])
    rw [heq]
    refine neg_mem (Submodule.sum_mem _ fun j hj ↦ ?_)
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjk (hf j hjs))
  have hdisj := iSupIndep_def.mp (polyDiffHomog_iSupIndep n) k
  have hmem : f k ∈ polyDiffHomog n k ⊓ ⨆ (j : ℕ) (_ : j ≠ k), polyDiffHomog n j :=
    Submodule.mem_inf.mpr ⟨h1, h2⟩
  exact (Submodule.mem_bot ℂ).mp ((disjoint_iff.mp hdisj) ▸ hmem)

/-- Linear independence of `{D_ν | ν ∈ dualLambdaSet d n}` over `ℂ`. -/
theorem linearIndependent_capelliOp_orderLe (n d : ℕ) :
    LinearIndependent ℂ (fun ν : dualLambdaSet d n ↦ capelliOp n ν.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum ν₀
  let cExt : ℕ × ℕ → ℂ := fun ν ↦ if h : ν ∈ dualLambdaSet d n then c ⟨ν, h⟩ else 0
  let S : ℕ → PolyDiffOp n := fun k ↦ ∑ ν ∈ dualPartSet k n, cExt ν • capelliOp n ν
  have hS_hom : ∀ k ∈ Finset.range (d + 1),
      (S k : Module.End ℂ (SuperPoly n)) ∈ polyDiffHomog n k := fun k _ ↦ by
    rw [coe_polyDiffOp_sum]
    exact Submodule.sum_mem _ fun ν hν ↦
      Submodule.smul_mem _ _ (capelliOp_mem_polyDiffHomogInv hν).2
  have hsum_eq : ∑ k ∈ Finset.range (d + 1), S k = 0 := by
    have hdual : dualLambdaSet d n = (Finset.range (d + 1)).biUnion (fun k ↦ dualPartSet k n) := by
      ext ν
      simp only [mem_dualLambdaSet_iff_sub_le, Finset.mem_biUnion, Finset.mem_range,
        mem_dualPartSet_iff_sub_le]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨ν.1 + ν.2, Nat.lt_succ_of_le h2, h1, rfl, h3⟩,
        fun ⟨k, hk, h1, h2, h3⟩ ↦ ⟨h1, h2 ▸ Nat.lt_succ_iff.mp hk, h3⟩⟩
    have hbi : ∑ k ∈ Finset.range (d + 1), S k =
        ∑ ν ∈ dualLambdaSet d n, cExt ν • capelliOp n ν := by
      rw [hdual, Finset.sum_biUnion (fun _ _ _ _ hne ↦ disjoint_dualPartSet hne)]
    rw [hbi]
    have hattach : ∑ ν ∈ dualLambdaSet d n, cExt ν • capelliOp n ν =
        ∑ ν : dualLambdaSet d n, c ν • capelliOp n ν.1 := by
      rw [← Finset.sum_coe_sort (dualLambdaSet d n)]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      dsimp only [cExt]
      rw [dite_eq_left_of_eq_true (eq_true ν.2)]
    rw [hattach, hsum]
  have hsum_val : ∑ k ∈ Finset.range (d + 1), (S k : Module.End ℂ (SuperPoly n)) = 0 := by
    rw [← coe_polyDiffOp_sum, hsum_eq, Subalgebra.coe_zero]
  have hS_zero := polyDiffHomog_sum_eq_zero hS_hom hsum_val
  have hk_lt : ν₀.1.1 + ν₀.1.2 ∈ Finset.range (d + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_dualLambdaSet_iff.mp ν₀.2).2.1)
  have hSk0 : S (ν₀.1.1 + ν₀.1.2) = 0 := Subtype.ext (hS_zero _ hk_lt)
  have hSk0' : ∑ ν : dualPartSet (ν₀.1.1 + ν₀.1.2) n, cExt ν.1 • capelliOp n ν.1 = 0 := by
    rw [Finset.sum_coe_sort (dualPartSet (ν₀.1.1 + ν₀.1.2) n) (fun ν ↦ cExt ν • capelliOp n ν)]
    exact hSk0
  have hν₀_part : ν₀.1 ∈ dualPartSet (ν₀.1.1 + ν₀.1.2) n := by
    have h := mem_dualLambdaSet_iff_sub_le.mp ν₀.2
    exact mem_dualPartSet_iff_sub_le.mpr ⟨h.1, rfl, h.2.2⟩
  have hzero := (Fintype.linearIndependent_iff.mp
    (linearIndependent_capelliOp_homog n (ν₀.1.1 + ν₀.1.2))) (fun ν ↦ cExt ν.1) hSk0'
    ⟨ν₀.1, hν₀_part⟩
  dsimp only [cExt] at hzero
  rwa [dite_eq_left_of_eq_true (eq_true ν₀.2)] at hzero

private lemma mem_polyDiffOrderLe_iff_exists_sum {n d : ℕ} {F : Module.End ℂ (SuperPoly n)} :
    F ∈ polyDiffOrderLe n d ↔
      ∃ f : ℕ → Module.End ℂ (SuperPoly n),
        (∀ k ∈ Finset.range (d + 1), f k ∈ polyDiffHomog n k) ∧
        F = ∑ k ∈ Finset.range (d + 1), f k := by
  classical
  constructor
  · intro hF
    rw [polyDiffOrderLe_def] at hF
    induction d generalizing F with
    | zero =>
      have hle : (⨆ k ∈ Finset.range 1, polyDiffHomog n k) ≤ polyDiffHomog n 0 :=
        iSup₂_le fun k hk ↦ by
          rw [Finset.mem_range_succ_iff, Nat.le_zero] at hk
          subst hk
          exact le_rfl
      have hF0 : F ∈ polyDiffHomog n 0 := hle hF
      exact ⟨fun k ↦ if k = 0 then F else 0,
        fun k hk ↦ by rw [Finset.mem_range_succ_iff, Nat.le_zero] at hk; subst hk; simpa using hF0,
        by simp⟩
    | succ d ih =>
      have hle : (⨆ k ∈ Finset.range (d + 1 + 1), polyDiffHomog n k) ≤
          polyDiffHomog n (d + 1) ⊔ ⨆ k ∈ Finset.range (d + 1), polyDiffHomog n k :=
        iSup₂_le fun k hk ↦ by
          by_cases hkd : k = d + 1
          · subst hkd; exact le_sup_left
          · have hk' : k ∈ Finset.range (d + 1) :=
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
            exact le_trans (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (d + 1)) ↦
              polyDiffHomog n j) k hk') le_sup_right
      obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.mp (hle hF)
      obtain ⟨f, hf_mem, hf_eq⟩ := ih hF₂
      refine ⟨fun k ↦ if k = d + 1 then F₁ else f k, fun k hk ↦ ?_, ?_⟩
      · by_cases hkd : k = d + 1
        · subst hkd; simpa using hF₁
        · dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd]
          exact hf_mem k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      · rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm, hf_eq]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hk; omega]
  · rintro ⟨f, hf_mem, rfl⟩
    exact Submodule.sum_mem _ fun k hk ↦
      polyDiffHomog_le_polyDiffOrderLe (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (hf_mem k hk)

/-- Every `𝔤`-invariant operator of order at most `d` lies in the `ℂ`-span of
`{D_ν | ν ∈ dualLambdaSet d n}`. -/
theorem mem_span_capelliOp_orderLe {n d : ℕ} {D : PolyDiffOp n}
    (hD : D ∈ polyDiffInvariant n)
    (hord : (D : Module.End ℂ (SuperPoly n)) ∈ polyDiffOrderLe n d) :
    D ∈ Submodule.span ℂ (Set.range (fun ν : dualLambdaSet d n ↦ capelliOp n ν.1)) := by
  classical
  obtain ⟨f, hf_mem, hD_sum⟩ := mem_polyDiffOrderLe_iff_exists_sum.mp hord
  let P1 := Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) 1
  have hP1_sum (s : Finset ℕ) (g : ℕ → Module.End ℂ (SuperPoly n)) :
      P1 (∑ k ∈ s, g k) = ∑ k ∈ s, P1 (g k) := by
    simp only [P1, ← Superalgebra.proj_homogeneousSubmodule_apply, map_sum]
  have hP1_zero : ∀ k ∈ Finset.range (d + 1), P1 (f k) = 0 := by
    refine polyDiffHomog_sum_eq_zero
      (fun k hk ↦ homogeneousPart_mem_polyDiffHomog (hf_mem k hk) 1) ?_
    rw [← hP1_sum, ← hD_sum]
    exact polyDiffInvariant_oddPart_eq_zero hD
  have hf_even : ∀ k ∈ Finset.range (d + 1),
      TauCeti.LinearMap.IsHomogeneous (f k)
        (superPolyParityGrading n) (superPolyParityGrading n) 0 := fun k hk ↦ by
    have hs := Superalgebra.homogeneousPart_zero_add_homogeneousPart_one
      (superPolyParityGrading n) (superPolyParityGrading n) (f k)
    rw [show Superalgebra.homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n)
      1 (f k) = 0 from hP1_zero k hk, add_zero] at hs
    exact hs ▸ Superalgebra.isHomogeneous_homogeneousPart _ _ 0 (f k)
  have hsc_sum (p : ZMod 2) (s : Finset ℕ) (g : ℕ → Module.End ℂ (SuperPoly n))
      (Y : Module.End ℂ (SuperPoly n)) :
      Superalgebra.supercommutator 0 p (∑ k ∈ s, g k) Y =
        ∑ k ∈ s, Superalgebra.supercommutator 0 p (g k) Y := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Superalgebra.supercommutator_add_left, ih, Finset.sum_insert ha]
  have hf_inv : ∀ (k : ℕ) (hk : k ∈ Finset.range (d + 1)),
      (⟨f k, polyDiffHomog_le_polyDiffOp n k (hf_mem k hk)⟩ : PolyDiffOp n) ∈
        polyDiffHomogInv n k := fun k hk ↦ by
    refine ⟨?_, hf_mem k hk⟩
    change (⟨f k, polyDiffHomog_le_polyDiffOp n k (hf_mem k hk)⟩ : PolyDiffOp n) ∈
      polyDiffInvariant n
    rw [mem_polyDiffInvariant_iff]
    intro p x hx
    have hfk_P0 : Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 0 (f k) = f k :=
      Superalgebra.homogeneousPart_of_isHomogeneous _ _ (hf_even k hk)
    have hfk_P1 : Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 1 (f k) = 0 := hP1_zero k hk
    rw [hfk_P0, hfk_P1, Superalgebra.supercommutator_zero_arg_left]
    refine ⟨?_, rfl⟩
    refine polyDiffHomog_sum_eq_zero
      (fun j hj ↦ supercommutator_gospAction_mem_polyDiffHomog (hf_mem j hj) (hf_even j hj) hx)
      ?_ k hk
    rw [← hsc_sum, ← hD_sum]
    have hD_P0 : Superalgebra.homogeneousPart (superPolyParityGrading n)
        (superPolyParityGrading n) 0 (D : Module.End ℂ (SuperPoly n)) =
        (D : Module.End ℂ (SuperPoly n)) :=
      Superalgebra.homogeneousPart_of_isHomogeneous _ _ (polyDiffInvariant_isHomogeneous_zero hD)
    simpa [hD_P0] using (mem_polyDiffInvariant_iff.mp hD p x hx).1
  have hD_eq : D = ∑ k ∈ Finset.range (d + 1),
      (if hk : k ∈ Finset.range (d + 1) then
        (⟨f k, polyDiffHomog_le_polyDiffOp n k (hf_mem k hk)⟩ : PolyDiffOp n)
      else 0) := by
    apply Subtype.ext
    rw [hD_sum, coe_polyDiffOp_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hk)]
  rw [hD_eq]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  have hmem_k := (span_capelliOp_homog n k).symm ▸ hf_inv k hk
  refine Submodule.span_mono ?_ hmem_k
  rintro _ ⟨ν, rfl⟩
  exact ⟨⟨ν.1, dualPartSet_subset_dualLambdaSet (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ν.2⟩,
    rfl⟩

/-- The Capelli operators `{D_ν | ν ∈ dualLambdaSet d n}` span `polyDiffOrderLeInv n d`. -/
theorem span_capelliOp_orderLe_eq_polyDiffOrderLeInv (n d : ℕ) :
    Submodule.span ℂ (Set.range (fun ν : dualLambdaSet d n ↦ capelliOp n ν.1)) =
      polyDiffOrderLeInv n d :=
  le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨ν, rfl⟩; exact capelliOp_mem_polyDiffOrderLeInv ν.2))
    (fun _ hD ↦ mem_span_capelliOp_orderLe hD.1 hD.2)

/-- Every `𝔤`-invariant polynomial differential operator lies in the span of
`{D_ν | ν ∈ dualLambdaSet d n}` for some finite order bound `d`. -/
theorem mem_span_capelliOp_invariant {n : ℕ} {D : PolyDiffOp n}
    (hD : D ∈ polyDiffInvariant n) :
    ∃ d : ℕ, D ∈ Submodule.span ℂ (Set.range (fun ν : dualLambdaSet d n ↦ capelliOp n ν.1)) := by
  have hcomm_eul : eulerOp n * (D : Module.End ℂ (SuperPoly n)) =
      (D : Module.End ℂ (SuperPoly n)) * eulerOp n := by
    have hc := polyDiffInvariant_comm_gosp hD (1, 0)
    have hact : gospAction n (1, 0) = eulerOp n := by
      rw [gospAction_apply]; simp
    rw [hact] at hc
    exact hc.symm
  have hiSup : (D : Module.End ℂ (SuperPoly n)) ∈ ⨆ k : ℕ, polyDiffHomog n k :=
    mem_iSup_polyDiffHomog_of_comm_euler D.2 hcomm_eul
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hiSup
  refine ⟨s.sup id, mem_span_capelliOp_orderLe hD ?_⟩
  refine (iSup₂_le fun k hk ↦ polyDiffHomog_le_polyDiffOrderLe (Finset.le_sup (f := id) hk) :
    (⨆ k ∈ s, polyDiffHomog n k) ≤ polyDiffOrderLe n (s.sup id)) hs

/-- Linear independence of the full Capelli family `{D_ν | ν ∈ Λ_n^*}` over `ℂ`. -/
theorem linearIndependent_capelliOp (n : ℕ) :
    LinearIndependent ℂ (fun ν : {ν : ℕ × ℕ // IsDualLambda n ν} ↦ capelliOp n ν.1) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum ν₀ hν₀
  let d := s.sup fun ν ↦ ν.1.1 + ν.1.2
  have hmem (ν : {ν : ℕ × ℕ // IsDualLambda n ν}) (hν : ν ∈ s) : ν.1 ∈ dualLambdaSet d n :=
    ν.2.mem_dualLambdaSet (Finset.le_sup (f := fun x : {ν : ℕ × ℕ // IsDualLambda n ν} ↦
      x.1.1 + x.1.2) hν)
  let toDL (μ : dualLambdaSet d n) : {ν : ℕ × ℕ // IsDualLambda n ν} :=
    ⟨μ.1, (mem_dualLambdaSet_iff_isDualLambda.mp μ.2).1⟩
  let c' : dualLambdaSet d n → ℂ := fun μ ↦ if toDL μ ∈ s then c (toDL μ) else 0
  have hsum' : ∑ μ : dualLambdaSet d n, c' μ • capelliOp n μ.1 = 0 := by
    let s' : Finset (dualLambdaSet d n) := Finset.univ.filter fun μ ↦ toDL μ ∈ s
    rw [← Finset.sum_subset (Finset.subset_univ s') fun μ _ hμ ↦ by
      have hnot : toDL μ ∉ s := fun hm ↦ hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      simp [c', hnot]]
    have hbij : ∑ μ ∈ s', c' μ • capelliOp n μ.1 = ∑ ν ∈ s, c ν • capelliOp n ν.1 := by
      refine Finset.sum_bij (fun μ _ ↦ toDL μ)
        (fun μ hμ ↦ (Finset.mem_filter.mp hμ).2)
        (fun μ₁ _ μ₂ _ h ↦
          Subtype.ext (congrArg (fun x : {ν : ℕ × ℕ // IsDualLambda n ν} ↦ x.1) h))
        (fun ν hν ↦ ⟨⟨ν.1, hmem ν hν⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩, rfl⟩)
        (fun μ hμ ↦ ?_)
      simp [c', (Finset.mem_filter.mp hμ).2, toDL]
    exact hbij.trans hsum
  have h0 := (Fintype.linearIndependent_iff.mp (linearIndependent_capelliOp_orderLe n d))
    c' hsum' ⟨ν₀.1, hmem ν₀ hν₀⟩
  simpa [c', toDL, hν₀] using h0

/-- The full Capelli family `{D_ν | ν ∈ Λ_n^*}` spans `𝒫𝒟(V)^𝔤`. -/
theorem span_capelliOp_eq_polyDiffInvariant (n : ℕ) :
    Submodule.span ℂ (Set.range (fun ν : {ν : ℕ × ℕ // IsDualLambda n ν} ↦ capelliOp n ν.1)) =
      (polyDiffInvariant n).toSubmodule := by
  refine le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨ν, rfl⟩; exact capelliOp_mem_polyDiffInvariant n ν.1)) ?_
  intro D hD
  obtain ⟨d, hd⟩ := mem_span_capelliOp_invariant hD
  refine Submodule.span_mono ?_ hd
  rintro _ ⟨ν, rfl⟩
  exact ⟨⟨ν.1, (mem_dualLambdaSet_iff_isDualLambda.mp ν.2).1⟩, rfl⟩

/-- The Capelli basis `{D_ν | ν ∈ Λ_n^*}` of `𝒫𝒟(V)^𝔤`. -/
noncomputable def capelliBasis (n : ℕ) :
    Module.Basis {ν : ℕ × ℕ // IsDualLambda n ν} ℂ (polyDiffInvariant n) :=
  (Module.Basis.span (linearIndependent_capelliOp n)).map
    (LinearEquiv.ofEq _ _ (span_capelliOp_eq_polyDiffInvariant n))

@[simp]
theorem coe_capelliBasis (n : ℕ) (ν : {ν : ℕ × ℕ // IsDualLambda n ν}) :
    (capelliBasis n ν : PolyDiffOp n) = capelliOp n ν.1 := by
  simp [capelliBasis]; rfl

/-- Canonical isomorphism `𝒫𝒟(V)^𝔤 ≃ₗ[ℂ] ⨁_{ν ∈ Λ_n^*} ℂ` (Eq. (2.6)), sending `D_ν` to
the unit vector in the `ν`-th summand (identifying `Hom_𝔤(V_ν, V_ν) ≃ ℂ` via Schur's lemma). -/
noncomputable def polyDiffInvariantEquivDirectSum (n : ℕ) :
    polyDiffInvariant n ≃ₗ[ℂ] (⨁ _ : {ν : ℕ × ℕ // IsDualLambda n ν}, ℂ) :=
  (capelliBasis n).repr.trans (finsuppLEquivDirectSum ℂ ℂ {ν : ℕ × ℕ // IsDualLambda n ν})

/-! ### Capelli eigenvalues `c_ν(μ)` (Problem 2.5) -/

/-- The Capelli eigenvalue `c_ν(μ) : ℂ` by which `D_ν` acts on the irreducible summand `V_μ`
for `μ ∈ Λ_n^*` (and `0` if `¬ IsDualLambda n μ`). -/
noncomputable def capelliEigenvalue (n : ℕ) (ν μ : ℕ × ℕ) : ℂ := by
  classical
  exact if hμ : IsDualLambda n μ then
    (polyDiffInvariant_existsUnique_scalar (capelliOp_mem_polyDiffInvariant n ν) hμ).choose
  else 0

/-- For `μ ∈ Λ_n^*`, `capelliOp n ν` acts on `V_μ` by scalar multiplication by
`capelliEigenvalue n ν μ`. -/
theorem capelliOp_apply_mem_irredSummand {n : ℕ} {ν μ : ℕ × ℕ} (hμ : IsDualLambda n μ)
    {v : SuperPoly n} (hv : v ∈ irredSummand n μ) :
    (capelliOp n ν : Module.End ℂ (SuperPoly n)) v = capelliEigenvalue n ν μ • v := by
  classical
  dsimp only [capelliEigenvalue]
  rw [dite_eq_left_of_eq_true (eq_true hμ)]
  exact (polyDiffInvariant_existsUnique_scalar
    (capelliOp_mem_polyDiffInvariant n ν) hμ).choose_spec.1 v hv

/-- Uniqueness of `capelliEigenvalue n ν μ` determined by the action on `irredHwVec n μ`. -/
theorem capelliEigenvalue_unique {n : ℕ} {ν μ : ℕ × ℕ} (hμ : IsDualLambda n μ) {c : ℂ}
    (hc : (capelliOp n ν : Module.End ℂ (SuperPoly n)) (irredHwVec n μ) = c • irredHwVec n μ) :
    capelliEigenvalue n ν μ = c :=
  smul_left_injective ℂ (irredHwVec_ne_zero n μ)
    ((capelliOp_apply_mem_irredSummand hμ (irredHwVec_mem_irredSummand hμ)).symm.trans hc)

/-- Normalization of Capelli eigenvalues: `c_ν(ν) = 1` for every `ν ∈ Λ_n^*`. -/
theorem capelliEigenvalue_self {n : ℕ} {ν : ℕ × ℕ} (hν : IsDualLambda n ν) :
    capelliEigenvalue n ν ν = 1 :=
  capelliEigenvalue_unique hν (by
    rw [one_smul]
    exact capelliOp_apply_mem_irredSummand_self hν (irredHwVec_mem_irredSummand hν))

/-- Vanishing of Capelli eigenvalues below degree: `c_ν(μ) = 0` when `|μ| < |ν|`. -/
theorem capelliEigenvalue_eq_zero_of_partSize_lt {n : ℕ} {ν μ : ℕ × ℕ}
    (hμ : IsDualLambda n μ) (hlt : partSize μ < partSize ν) :
    capelliEigenvalue n ν μ = 0 :=
  capelliEigenvalue_unique hμ (by
    rw [zero_smul]
    exact capelliOp_apply_homog_eq_zero_of_lt hlt
      (irredSummand_le_superPolyHomog hμ.1 (irredHwVec_mem_irredSummand hμ)))

/-- Vanishing of off-diagonal Capelli eigenvalues of the same degree: `c_ν(μ) = 0` when
`|μ| = |ν|` and `μ ≠ ν`. -/
theorem capelliEigenvalue_eq_zero_of_partSize_eq_ne {n : ℕ} {ν μ : ℕ × ℕ}
    (hν : IsDualLambda n ν) (hμ : IsDualLambda n μ)
    (heq : partSize μ = partSize ν) (hne : μ ≠ ν) :
    capelliEigenvalue n ν μ = 0 :=
  capelliEigenvalue_unique hμ (by
    rw [zero_smul]
    exact capelliOp_apply_mem_irredSummand_ne hν
      (mem_dualPartSet_iff_sub_le.mpr ⟨hμ.1, heq, hμ.2⟩) hne (irredHwVec_mem_irredSummand hμ))

/-- Combined Kronecker-delta characterization for `|μ| ≤ |ν|`:
`c_ν(μ) = δ_{μ, ν}` for `μ, ν ∈ Λ_n^*` with `|μ| ≤ |ν|`. -/
theorem capelliEigenvalue_eq_kronecker_of_le {n : ℕ} {ν μ : ℕ × ℕ}
    (hν : IsDualLambda n ν) (hμ : IsDualLambda n μ) (hle : partSize μ ≤ partSize ν) :
    capelliEigenvalue n ν μ = if μ = ν then 1 else 0 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hne : μ ≠ ν := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact capelliEigenvalue_eq_zero_of_partSize_lt hμ hlt
  · by_cases h : μ = ν
    · subst h
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
      exact capelliEigenvalue_self hν
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact capelliEigenvalue_eq_zero_of_partSize_eq_ne hν hμ heq h

/-! ### Theorem 2.7 (`MainIntroTheorem`) and Problem 2.1 (`AbstractCapelliProblem`) -/

private lemma polyDiffOrderLe_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    polyDiffOrderLe n d₁ ≤ polyDiffOrderLe n d₂ := by
  rw [polyDiffOrderLe_def]
  exact iSup₂_le fun k hk ↦
    polyDiffHomog_le_polyDiffOrderLe (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) h)

private lemma one_mem_polyDiffOrderLe (n d : ℕ) :
    (1 : Module.End ℂ (SuperPoly n)) ∈ polyDiffOrderLe n d := by
  have h1 : (1 : Module.End ℂ (SuperPoly n)) = monomDiffOp n (0, ∅) (0, ∅) := by
    refine LinearMap.ext fun p ↦ ?_
    simp [monomDiffOp_apply, diffMonom_zero_empty, monom_zero_empty]
  rw [h1]
  refine polyDiffHomog_le_polyDiffOrderLe (Nat.zero_le d) ?_
  rw [polyDiffHomog_def]
  exact monomDiffOp_mem_polyDiffComponent n (0, ∅) (0, ∅)

private lemma polyDiffOrderLe_pow_mem {n d : ℕ} {F : Module.End ℂ (SuperPoly n)}
    (hF : F ∈ polyDiffOrderLe n d) (m : ℕ) :
    F ^ m ∈ polyDiffOrderLe n (m * d) := by
  induction m with
  | zero => simpa using one_mem_polyDiffOrderLe n 0
  | succ m ih =>
    rw [pow_succ, show (m + 1) * d = m * d + d by ring]
    exact polyDiffOrderLe_mul_mem ih hF

/-- The Casimir differential operator `casimirOp n` has order at most `2`. -/
theorem casimirOp_mem_polyDiffOrderLe_two (n : ℕ) :
    casimirOp n ∈ polyDiffOrderLe n 2 := by
  let ψ : SuperUEA n →ₐ[ℂ] Module.End ℂ (SuperPoly n) :=
    (PolyDiffOp n).val.comp (ueaToPolyDiff n)
  have hψ (X : Osp n) : ψ (ueaIota n (0, X)) = glAction n X.1 := by
    simp [ψ, coe_ueaToPolyDiff_ueaIota, gospAction_apply]
  have hmul (X Y : Osp n) :
      glAction n X.1 * glAction n Y.1 ∈ polyDiffOrderLe n 2 :=
    polyDiffHomog_mul_mem_orderLe (glAction_mem_polyDiffHomog_one n X.1)
      (glAction_mem_polyDiffHomog_one n Y.1)
  rw [casimirOp_def]
  change ψ (casimirUEA n) ∈ polyDiffOrderLe n 2
  rw [casimirUEA_def]
  simp only [map_add, map_sum, map_smul, map_sub, map_mul, hψ]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ hmul _ _
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (add_mem (hmul _ _) (hmul _ _))
  · exact Submodule.sum_mem _ fun i _ ↦ sub_mem (hmul _ _) (hmul _ _)

/-- For `μ ∈ Λ_{d,n}`, the image of `C^{μ₂} Z^{μ₁ - μ₂}` has differential order at most `d`. -/
theorem basisElemUEA_mem_polyDiffOrderLe {n d : ℕ} {μ : ℕ × ℕ} (hμ : μ ∈ lambdaSet d n) :
    (ueaToPolyDiff n (basisElemUEA n μ) : Module.End ℂ (SuperPoly n)) ∈ polyDiffOrderLe n d := by
  have hμ_mem := mem_lambdaSet_iff.mp hμ
  rw [basisElemUEA_def, map_mul, map_pow, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Subalgebra.coe_pow, ← casimirOp_def, coe_ueaToPolyDiff_zUEA]
  have hC : casimirOp n ^ μ.2 ∈ polyDiffOrderLe n (μ.2 * 2) :=
    polyDiffOrderLe_pow_mem (casimirOp_mem_polyDiffOrderLe_two n) μ.2
  have hE : eulerOp n ^ (μ.1 - μ.2) ∈ polyDiffOrderLe n ((μ.1 - μ.2) * 1) :=
    polyDiffOrderLe_pow_mem
      (polyDiffHomog_le_polyDiffOrderLe le_rfl (eulerOp_mem_polyDiffHomog_one n)) (μ.1 - μ.2)
  exact polyDiffOrderLe_mono (by omega : μ.2 * 2 + (μ.1 - μ.2) * 1 ≤ d)
    (polyDiffOrderLe_mul_mem hC hE)

/-- Linear independence of the images `{C^{μ₂} Z^{μ₁ - μ₂} | μ ∈ Λ_{d,n}}` in `𝒫𝒟(V)`
(from `det(M_d)(n) ≠ 0`, Theorem 4.7). -/
theorem linearIndependent_basisElemUEA_image (n d : ℕ) :
    LinearIndependent ℂ (fun μ : lambdaSet d n ↦ ueaToPolyDiff n (basisElemUEA n μ.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  let M : Matrix ↥(lambdaSet d n) ↥(lambdaSet d n) ℂ :=
    (matrixMd d n).map (Polynomial.aeval (n : ℂ)).toRingHom
  have hvec : Matrix.vecMul a M = 0 := by
    funext μ'
    let ν : dualLambdaSet d n := lambdaEquivDualLambda d n μ'
    have hν_dl : IsDualLambda n ν.1 := (mem_dualLambdaSet_iff_isDualLambda.mp ν.2).1
    have heval := congrArg
      (fun D : PolyDiffOp n ↦ (D : Module.End ℂ (SuperPoly n)) (irredHwVec n ν.1)) hsum
    rw [Subalgebra.coe_zero, LinearMap.zero_apply, coe_polyDiffOp_sum, LinearMap.sum_apply] at heval
    have hterm : ∀ μ : lambdaSet d n,
        ((a μ • ueaToPolyDiff n (basisElemUEA n μ.1) : PolyDiffOp n) :
          Module.End ℂ (SuperPoly n)) (irredHwVec n ν.1) =
        (a μ * M μ μ') • irredHwVec n ν.1 := fun μ ↦ by
      rw [SetLike.val_smul, LinearMap.smul_apply,
        basisElemUEA_apply_mem_irredSummand hν_dl (irredHwVec_mem_irredSummand hν_dl),
        smul_smul]
      rfl
    simp_rw [hterm, ← Finset.sum_smul] at heval
    exact (smul_eq_zero.mp heval).resolve_right (irredHwVec_ne_zero n ν.1)
  have hdet : IsUnit M.det := isUnit_det_matrixMd_eval_nat d n
  have ha0 : a = 0 := by
    calc a = Matrix.vecMul a 1 := (Matrix.vecMul_one a).symm
      _ = Matrix.vecMul a (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hdet]
      _ = Matrix.vecMul (Matrix.vecMul a M) M⁻¹ := (Matrix.vecMul_vecMul a M M⁻¹).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  intro μ
  exact congrFun ha0 μ

/-- The images of `B_{d,n} = {C^{μ₂} Z^{μ₁ - μ₂} | μ ∈ Λ_{d,n}}` span `polyDiffOrderLeInv n d`. -/
theorem span_basisElemUEA_eq_polyDiffOrderLeInv (n d : ℕ) :
    Submodule.span ℂ
        (Set.range (fun μ : lambdaSet d n ↦ ueaToPolyDiff n (basisElemUEA n μ.1))) =
      polyDiffOrderLeInv n d := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    exact ⟨ueaToPolyDiff_mem_polyDiffInvariant_of_mem_superCenter
        (basisElemUEA_mem_superCenter n μ.1),
      basisElemUEA_mem_polyDiffOrderLe μ.2⟩
  · let e := lambdaEquivDualLambda d n
    have hex : ∀ μ : lambdaSet d n, ∃ row : lambdaSet d n → ℂ,
        ueaToPolyDiff n (basisElemUEA n μ.1) =
          ∑ μ' : lambdaSet d n, row μ' • capelliOp n (e μ').1 := fun μ ↦ by
      have hmem : ueaToPolyDiff n (basisElemUEA n μ.1) ∈
          Submodule.span ℂ (Set.range (fun ν : dualLambdaSet d n ↦ capelliOp n ν.1)) :=
        mem_span_capelliOp_orderLe
          (ueaToPolyDiff_mem_polyDiffInvariant_of_mem_superCenter
            (basisElemUEA_mem_superCenter n μ.1))
          (basisElemUEA_mem_polyDiffOrderLe μ.2)
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
      refine ⟨fun μ' ↦ c (e μ'), ?_⟩
      rw [← hc, Finsupp.sum_fintype c (fun ν a ↦ a • capelliOp n ν.1) (fun _ ↦ zero_smul ℂ _)]
      exact (Equiv.sum_comp e (fun ν ↦ c ν • capelliOp n ν.1)).symm
    let A : Matrix (lambdaSet d n) (lambdaSet d n) ℂ := fun μ μ' ↦ (hex μ).choose μ'
    have hA : ∀ μ : lambdaSet d n,
        ueaToPolyDiff n (basisElemUEA n μ.1) =
          ∑ μ' : lambdaSet d n, A μ μ' • capelliOp n (e μ').1 := fun μ ↦ (hex μ).choose_spec
    have hlin : ∀ a : lambdaSet d n → ℂ,
        ∑ μ : lambdaSet d n, a μ • ueaToPolyDiff n (basisElemUEA n μ.1) =
          ∑ μ' : lambdaSet d n, Matrix.vecMul a A μ' • capelliOp n (e μ').1 := fun a ↦ by
      calc ∑ μ : lambdaSet d n, a μ • ueaToPolyDiff n (basisElemUEA n μ.1)
          = ∑ μ : lambdaSet d n, a μ • ∑ μ' : lambdaSet d n, A μ μ' • capelliOp n (e μ').1 := by
              refine Finset.sum_congr rfl fun μ _ ↦ by rw [hA μ]
        _ = ∑ μ : lambdaSet d n, ∑ μ' : lambdaSet d n, (a μ * A μ μ') • capelliOp n (e μ').1 := by
              refine Finset.sum_congr rfl fun μ _ ↦ ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun μ' _ ↦ by rw [smul_smul]
        _ = ∑ μ' : lambdaSet d n, ∑ μ : lambdaSet d n, (a μ * A μ μ') • capelliOp n (e μ').1 :=
              Finset.sum_comm
        _ = ∑ μ' : lambdaSet d n, Matrix.vecMul a A μ' • capelliOp n (e μ').1 := by
              refine Finset.sum_congr rfl fun μ' _ ↦ ?_
              rw [← Finset.sum_smul]
              rfl
    let T : Module.End ℂ (lambdaSet d n → ℂ) := Matrix.vecMulLinear A
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hsum0 : ∑ μ : lambdaSet d n, a μ • ueaToPolyDiff n (basisElemUEA n μ.1) = 0 := by
        rw [hlin a]
        refine Finset.sum_eq_zero fun μ' _ ↦ ?_
        have h0 : Matrix.vecMul a A μ' = 0 := congrFun ha μ'
        rw [h0, zero_smul]
      funext μ
      exact Fintype.linearIndependent_iff.mp (linearIndependent_basisElemUEA_image n d) a hsum0 μ
    have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
    rw [← span_capelliOp_orderLe_eq_polyDiffOrderLeInv n d, Submodule.span_le]
    rintro _ ⟨ν, rfl⟩
    obtain ⟨a, ha⟩ := hT_surj (Pi.single (e.symm ν) 1)
    have hcap : capelliOp n ν.1 =
        ∑ μ : lambdaSet d n, a μ • ueaToPolyDiff n (basisElemUEA n μ.1) := by
      rw [hlin a]
      have hsingle : ∑ μ' : lambdaSet d n, Matrix.vecMul a A μ' • capelliOp n (e μ').1 =
          ∑ μ' : lambdaSet d n,
            (Pi.single (e.symm ν) (1 : ℂ) : lambdaSet d n → ℂ) μ' • capelliOp n (e μ').1 := by
        have ha' : Matrix.vecMul a A = Pi.single (e.symm ν) 1 := ha
        refine Finset.sum_congr rfl fun μ' _ ↦ by rw [congrFun ha' μ']
      rw [hsingle, Finset.sum_eq_single (e.symm ν)]
      · rw [Pi.single_eq_same, one_smul, Equiv.apply_symm_apply]
      · intro μ' _ hne
        rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro hna; exact absurd (Finset.mem_univ _) hna
    dsimp only
    rw [hcap]
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

/-- Theorem 2.7 (`MainIntroTheorem`): for every `d : ℕ` and `ν ∈ Λ_{d,n}^*`, the Capelli operator
`D_ν` lies in the `ℂ`-span of the images of `B_{d,n} = {C^{μ₂} Z^{μ₁ - μ₂} | μ ∈ Λ_{d,n}}`. -/
theorem capelliOp_mem_span_basisElemUEA {n d : ℕ} {ν : ℕ × ℕ} (hν : ν ∈ dualLambdaSet d n) :
    capelliOp n ν ∈ Submodule.span ℂ
      (Set.range (fun μ : lambdaSet d n ↦ ueaToPolyDiff n (basisElemUEA n μ.1))) := by
  rw [span_basisElemUEA_eq_polyDiffOrderLeInv n d]
  exact capelliOp_mem_polyDiffOrderLeInv hν

/-- Explicit linear combination form of Theorem 2.7 (`MainIntroTheorem`): every `D_ν`
(`ν ∈ Λ_{d,n}^*`) equals `∑ μ ∈ Λ_{d,n}, a μ • ueaToPolyDiff n (C^{μ₂} Z^{μ₁ - μ₂})`. -/
theorem exists_coeffs_capelliOp_eq_sum_basisElemUEA {n d : ℕ} {ν : ℕ × ℕ}
    (hν : ν ∈ dualLambdaSet d n) :
    ∃ a : ℕ × ℕ → ℂ,
      capelliOp n ν = ∑ μ ∈ lambdaSet d n, a μ • ueaToPolyDiff n (basisElemUEA n μ) := by
  classical
  obtain ⟨c, hc⟩ :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (capelliOp_mem_span_basisElemUEA hν)
  refine ⟨fun μ ↦ if h : μ ∈ lambdaSet d n then c ⟨μ, h⟩ else 0, ?_⟩
  rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • ueaToPolyDiff n (basisElemUEA n i.1))
    (fun _ ↦ zero_smul ℂ _), ← Finset.sum_coe_sort (lambdaSet d n)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true μ.2)]

/-- Problem 2.1 (`AbstractCapelliProblem`): the canonical algebra homomorphism
`𝒵(𝔤) →ₐ[ℂ] 𝒫𝒟(ℂ^{1|2n})^𝔤` is surjective for every `n : ℕ`. -/
theorem centerToPolyDiffInvariant_surjective (n : ℕ) :
    Function.Surjective (centerToPolyDiffInvariant n) := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨d, hd⟩ := mem_span_capelliOp_invariant hD
  have hD_le : D ∈ polyDiffOrderLeInv n d :=
    (span_capelliOp_orderLe_eq_polyDiffOrderLeInv n d) ▸ hd
  have hD_uea : D ∈ Submodule.span ℂ
      (Set.range (fun μ : lambdaSet d n ↦ ueaToPolyDiff n (basisElemUEA n μ.1))) :=
    (span_basisElemUEA_eq_polyDiffOrderLeInv n d).symm ▸ hD_le
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hD_uea
  refine ⟨∑ μ : lambdaSet d n, c μ • ⟨basisElemUEA n μ.1, basisElemUEA_mem_superCenter n μ.1⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  have hmap_sum :
      (((centerToPolyDiffInvariant n
        (∑ μ : lambdaSet d n,
          c μ • ⟨basisElemUEA n μ.1, basisElemUEA_mem_superCenter n μ.1⟩) :
        PolyDiffOp n) : Module.End ℂ (SuperPoly n))) =
      ∑ μ : lambdaSet d n,
        (((centerToPolyDiffInvariant n
          (c μ • ⟨basisElemUEA n μ.1, basisElemUEA_mem_superCenter n μ.1⟩) :
          PolyDiffOp n) : Module.End ℂ (SuperPoly n))) := by
    rw [map_sum]
    exact map_sum ((PolyDiffOp n).val.comp (polyDiffInvariant n).val) _ _
  change (((centerToPolyDiffInvariant n
      (∑ μ : lambdaSet d n,
        c μ • ⟨basisElemUEA n μ.1, basisElemUEA_mem_superCenter n μ.1⟩) :
      PolyDiffOp n) : Module.End ℂ (SuperPoly n))) = (D : Module.End ℂ (SuperPoly n))
  rw [hmap_sum, ← hc, Finsupp.sum_fintype c (fun i a ↦ a • ueaToPolyDiff n (basisElemUEA n i.1))
    (fun _ ↦ zero_smul ℂ _), coe_polyDiffOp_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, SetLike.val_smul, SetLike.val_smul, SetLike.val_smul, coe_centerToPolyDiffInvariant]

end Papers.arxiv_2011_08357
