module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kabat, Beata Strycharz-Szemberg,
   "Diminished Fermat-type arrangements and unexpected curves", arXiv:2003.02596v1,
   https://arxiv.org/abs/2003.02596v1, DOI: https://doi.org/10.5802/crmath.77. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02596.DualLinearSystem
public import Papers.arxiv_2003_02596.VanishingIdeals

import Mathlib.Tactic.FinCases

/-!
# Boundary and Proof-Step Counterexamples for `arXiv:2003.02596v1`

Genuine-carrier counterexamples on `ℙ²(ℂ)` and `ℂ[X₀, X₁, X₂]` demonstrating the three source
boundary and proof-step adjustments documented in `README.md#formalization-notes` for
`Diminished_Fermat.tex` (`arXiv:2003.02596v1`, 2020-03-05; published in *Comptes Rendus.
Mathématique*, DOI `10.5802/crmath.77`, 2020-09-14).

## Main declarations

- `erratumA_X1_notMem_fermatSingularPoints_one`, `erratumA_X2_notMem_fermatSingularPoints_one`,
  `erratumA_X3_notMem_fermatSingularPoints_one`, `erratumA_fermatSingularPoints_one_ne`,
  `erratumA_fermatSingularPoints_one_nonempty`: `m = 1` counterexamples to `S_m = W_m ∪ X`.
- `erratumB_basePoint_one_mem_idealZeroLocus`, `erratumB_not_dualLinearSystem_one_basePointFree`,
  `erratumB_bmssDualPoly_one_eq_zero`, `erratumB_not_admitsUnexpectedMember_dualLinearSystem_one`,
  `erratumB_not_linearIndependent_dualGenPoly_one`,
  `erratumB_not_linearIndependent_zGenPoly_one`: `m = 1` counterexamples to the dual curve
  and base-point-freeness claims.
- `erratumC_beta_eval_X1_ne_zero`, `erratumC_three_beta_eval_X1_ne_zero`,
  `erratumC_neg_alpha_add_gamma_sub_beta_eval_X3_ne_zero`: counterexamples showing that writing
  `F = α f₁ + β f₂ + γ f₃ ∈ I(Z_m)` with `f₁ = X₀^{2m} - X₁^{2m}` does not force
  `β(1 : 0 : 0) = 0` or `(-α + γ - β)(0 : 0 : 1) = 0`.

## Source correspondence

- `erratumA_*`: Section 3 (`Diminished_Fermat.tex:321-323`).
- `erratumB_*`: Section 3.1 and Lemma 9 (`Diminished_Fermat.tex:362-382`).
- `erratumC_*`: Lemma 2 (`Diminished_Fermat.tex:224-233`) and Lemma 7
  (`Diminished_Fermat.tex:340-342`).

## Formalization notes

All statements in this module witness the source boundary and proof-step notes recorded in
`README.md#formalization-notes`; their sharp formulations appear under `2 ≤ m` and
`span_yGenPoly_eq_alt` in `Arrangements`, `VanishingIdeals`, `DualLinearSystem`, and
`UnexpectedCurves`.

All declarations are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2003_02596

open MvPolynomial
open PaperLib
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Singular points at `m = 1` omit the coordinate points -/

/-- At `m = 1`, `X₁ = (1 : 0 : 0)` is not a singular point of the arrangement `F₁`. -/
theorem erratumA_X1_notMem_fermatSingularPoints_one : X1 ∉ fermatSingularPoints 1 1 := by
  rw [fermatSingularPoints_one]
  exact Set.disjoint_right.mp (disjoint_fermatGrid_coordPoints (by decide)) X1_mem_coordPoints

/-- At `m = 1`, `X₂ = (0 : 1 : 0)` is not a singular point of the arrangement `F₁`. -/
theorem erratumA_X2_notMem_fermatSingularPoints_one : X2 ∉ fermatSingularPoints 1 1 := by
  rw [fermatSingularPoints_one]
  exact Set.disjoint_right.mp (disjoint_fermatGrid_coordPoints (by decide)) X2_mem_coordPoints

/-- At `m = 1`, `X₃ = (0 : 0 : 1)` is not a singular point of the arrangement `F₁`. -/
theorem erratumA_X3_notMem_fermatSingularPoints_one : X3 ∉ fermatSingularPoints 1 1 := by
  rw [fermatSingularPoints_one]
  exact Set.disjoint_right.mp (disjoint_fermatGrid_coordPoints (by decide)) X3_mem_coordPoints

/-- The unguarded identity `S_m = W_m ∪ X` fails at `m = 1`. -/
theorem erratumA_fermatSingularPoints_one_ne :
    fermatSingularPoints 1 1 ≠ fermatGrid 1 ∪ coordPoints := fun h ↦
  erratumA_X1_notMem_fermatSingularPoints_one (h ▸ Or.inr X1_mem_coordPoints)

/-- At `m = 1`, `fermatSingularPoints 1 1` is nevertheless nonempty (containing `[1 : 1 : 1]`). -/
theorem erratumA_fermatSingularPoints_one_nonempty :
    (fermatSingularPoints 1 1).Nonempty := by
  have h111 : (![(1 : ℂ), 1, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨Projectivization.mk ℂ ![1, 1, 1] h111, ?_⟩
  rw [fermatSingularPoints_one, mk_mem_fermatGrid_iff]
  simp

/-! ### 2. Failure of the BMSS dual system and `Λ_m` base-point-freeness at `m = 1` -/

/-- At `m = 1`, `[1 : 1 : 1]` lies in the projective base locus of `dualLinearSystem 1`. -/
theorem erratumB_basePoint_one_mem_idealZeroLocus :
    ∃ P : ℙ ℂ (Fin 3 → ℂ),
      P ∈ Projectivization.idealZeroLocus
        (Ideal.span (Subtype.val '' (dualLinearSystem 1 :
          Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * 1 - 1))))) := by
  have h111 : (![(1 : ℂ), 1, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let P111 : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ ![1, 1, 1] h111
  refine ⟨P111, (Projectivization.mem_idealZeroLocus_iff_eval_rep
    (Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) _
      fun p hp ↦ by rcases hp with ⟨g, _, rfl⟩; exact ⟨2 * 1 - 1, g.2⟩) P111).mpr ?_⟩
  intro p hp
  refine Submodule.span_induction (fun q hq ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
    (fun r _ _ ha ↦ by simp [smul_eq_mul, ha]) hp
  rcases hq with ⟨g, hg, rfl⟩
  obtain ⟨c, hc⟩ := (mem_dualLinearSystem_iff_of_isHomogeneous g.2).mp hg
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ ![1, 1, 1] h111
  rw [hc, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : MvPolynomial.eval (![(1 : ℂ), 1, 1]) (dualGenPoly 1 k) = 0 := by
    rw [dualGenPoly_apply, dualGenPolyR_def]
    fin_cases k <;> simp
  have hrep : MvPolynomial.eval P111.rep (dualGenPoly 1 k) = 0 := by
    rw [← hu, Units.smul_def, (dualGenPoly_isHomogeneous 1 k).eval_smul, hk0, mul_zero]
  rw [map_mul, hrep, mul_zero]

/-- For `m = 1`, `dualLinearSystem 1` is not base point free. -/
theorem erratumB_not_dualLinearSystem_one_basePointFree :
    ¬ (∀ P : ℙ ℂ (Fin 3 → ℂ),
      ∃ F ∈ dualLinearSystem 1, MvPolynomial.eval P.rep (F : MvPolynomial (Fin 3) ℂ) ≠ 0) := by
  intro h
  obtain ⟨P, hP⟩ := erratumB_basePoint_one_mem_idealZeroLocus
  obtain ⟨F, hF_mem, hF_ne⟩ := h P
  exact hF_ne ((Projectivization.mem_idealZeroLocus_iff_eval_rep
    (Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ) _
      fun p hp ↦ by rcases hp with ⟨g, _, rfl⟩; exact ⟨2 * 1 - 1, g.2⟩) P).mp hP
      F.1 (Ideal.subset_span ⟨F, hF_mem, rfl⟩))

/-- At `m = 1`, the BMSS dual polynomial `bmssDualPoly 1 w` vanishes identically for all `w`. -/
theorem erratumB_bmssDualPoly_one_eq_zero (w : Fin 3 → ℂ) : bmssDualPoly 1 w = 0 := by
  rw [bmssDualPoly_def, bmssDualPolyR_def]
  simp only [Nat.reduceSub, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one,
    map_add, map_sub, map_mul, map_pow]
  ring

/-- At `m = 1`, `dualLinearSystem 1` does not admit an unexpected triple-point member. -/
theorem erratumB_not_admitsUnexpectedMember_dualLinearSystem_one :
    ¬ Projectivization.AdmitsUnexpectedMember (dualLinearSystem 1) 3 := by
  intro hadm
  obtain ⟨U, _, ⟨P, _⟩, hdim⟩ := (Projectivization.admitsUnexpectedMember_iff).mp hadm
  have hlt := hdim P (by assumption)
  have hbot : MvPolynomial.idealHomogPiece (Projectivization.fatPointIdeal P 3) (2 * 1 - 1) = ⊥ :=
    Projectivization.idealHomogPiece_fatPointIdeal_eq_bot_of_lt (by decide : 2 * 1 - 1 < 3) P
  rw [hbot, inf_bot_eq, finrank_bot] at hlt
  omega

/-- At `m = 1`, `dualGenPoly 1 0 = dualGenPoly 1 2`, so the six dual generators are linearly
dependent. -/
theorem erratumB_not_linearIndependent_dualGenPoly_one :
    ¬ LinearIndependent ℂ (dualGenPoly 1) := by
  intro hli
  have heq : dualGenPoly 1 0 = dualGenPoly 1 2 := by
    rw [dualGenPoly_apply, dualGenPoly_apply, dualGenPolyR_def]
    simp [show (2 * 1 - 1 : ℕ) = 1 by decide]
  let c : Fin 6 → ℂ := ![1, 0, -1, 0, 0, 0]
  have hsum : ∑ k : Fin 6, c k • dualGenPoly 1 k = 0 := by
    rw [Fin.sum_univ_six, heq]
    simp [c]
  have hc0 : c 0 = 0 := (Fintype.linearIndependent_iff.mp hli) c hsum 0
  simp [c] at hc0

/-- At `m = 1`, the six generators `zGenPoly 1` satisfy `h₁ + h₃ - h₅ = 0` and are linearly
dependent. -/
theorem erratumB_not_linearIndependent_zGenPoly_one :
    ¬ LinearIndependent ℂ (zGenPoly 1) := by
  intro hli
  have hrel : zGenPoly 1 0 + zGenPoly 1 2 - zGenPoly 1 4 = 0 := by
    simp only [zGenPoly_apply, zGenPolyR_def]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  let c : Fin 6 → ℂ := ![1, 0, 1, 0, -1, 0]
  have hsum : ∑ k : Fin 6, c k • zGenPoly 1 k = 0 := by
    rw [Fin.sum_univ_six]
    dsimp [c]
    simpa [one_smul, zero_smul, neg_smul, sub_eq_add_neg, add_assoc] using hrel
  have hc0 : c 0 = 0 := (Fintype.linearIndependent_iff.mp hli) c hsum 0
  simp [c] at hc0

/-! ### 3. Basis-ordering step in `I(Z_m)` ideal membership -/

/-- For every `m ≥ 1`, using the original generator `f₁ = X₀^{2m} - X₁^{2m}`, the combination
`(-X₀) * f₁ + X₀ * f₂` equals `zGenPoly m 0 ∈ I(Z_m)` even though `β(1, 0, 0) = 1 ≠ 0` and
`β ∉ (X₁, X₂)`. -/
theorem erratumC_beta_eval_X1_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    let α : MvPolynomial (Fin 3) ℂ := -X 0
    let β : MvPolynomial (Fin 3) ℂ := X 0
    let γ : MvPolynomial (Fin 3) ℂ := 0
    α * yGenPoly m 0 + β * yGenPoly m 1 + γ * yGenPoly m 2 ∈
        Projectivization.vanishingIdeal (diminishedPoints m) ∧
      MvPolynomial.eval ![1, 0, 0] β ≠ 0 ∧
      β ∉ Ideal.span ({X 1, X 2} : Set (MvPolynomial (Fin 3) ℂ)) := by
  intro α β γ
  have hcomb : α * yGenPoly m 0 + β * yGenPoly m 1 + γ * yGenPoly m 2 = zGenPoly m 0 := by
    rw [yGenPoly_apply, yGenPoly_apply, yGenPoly_apply, yGenPolyR_def, zGenPoly_apply,
      zGenPolyR_def]
    dsimp [α, β, γ]
    ring
  refine ⟨?_, by simp [β], fun hmem ↦ ?_⟩
  · rw [hcomb, vanishingIdeal_diminishedPoints_eq_span hm]
    exact Ideal.subset_span ⟨0, rfl⟩
  · have hzero : MvPolynomial.eval (![(1 : ℂ), 0, 0]) β = 0 := by
      refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun q _ _ ha ↦ by simp [smul_eq_mul, ha]) hmem
      rcases hp with rfl | rfl <;> simp
    simp [β] at hzero

/-- Specialization of `erratumC_beta_eval_X1_ne_zero` to `m = 3` (`Z = Z₃`). -/
theorem erratumC_three_beta_eval_X1_ne_zero :
    let α : MvPolynomial (Fin 3) ℂ := -X 0
    let β : MvPolynomial (Fin 3) ℂ := X 0
    let γ : MvPolynomial (Fin 3) ℂ := 0
    α * yGenPoly 3 0 + β * yGenPoly 3 1 + γ * yGenPoly 3 2 ∈
        Projectivization.vanishingIdeal (diminishedPoints 3) ∧
      MvPolynomial.eval ![1, 0, 0] β ≠ 0 ∧
      β ∉ Ideal.span ({X 1, X 2} : Set (MvPolynomial (Fin 3) ℂ)) :=
  erratumC_beta_eval_X1_ne_zero (by decide : 1 ≤ 3)

/-- Similarly, for every `m ≥ 1`, `X₂ * f₁ + (-X₂) * f₂ + (-X₂) * f₃` belongs to `I(Z_m)` even
though `(-α + γ - β)(0, 0, 1) = -1 ≠ 0`. -/
theorem erratumC_neg_alpha_add_gamma_sub_beta_eval_X3_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    let α : MvPolynomial (Fin 3) ℂ := X 2
    let β : MvPolynomial (Fin 3) ℂ := -X 2
    let γ : MvPolynomial (Fin 3) ℂ := -X 2
    α * yGenPoly m 0 + β * yGenPoly m 1 + γ * yGenPoly m 2 ∈
        Projectivization.vanishingIdeal (diminishedPoints m) ∧
      MvPolynomial.eval ![0, 0, 1] (-α + γ - β) ≠ 0 := by
  intro α β γ
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have h2m0 : 2 * m ≠ 0 := by omega
  have hY : α * yGenPoly m 0 + β * yGenPoly m 1 + γ * yGenPoly m 2 ∈
      Projectivization.vanishingIdeal (diminishedGrid m) := by
    rw [vanishingIdeal_diminishedGrid_eq_span hm]
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩))
  have hX : α * yGenPoly m 0 + β * yGenPoly m 1 + γ * yGenPoly m 2 ∈
      Projectivization.vanishingIdeal coordPoints := by
    have hhom : (α * yGenPoly m 0 + β * yGenPoly m 1 + γ * yGenPoly m 2).IsHomogeneous
        (2 * m + 1) := by
      have hX2 : (X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 2
      rw [show 2 * m + 1 = 1 + 2 * m by omega]
      exact ((hX2.mul (yGenPoly_isHomogeneous m 0)).add
        (hX2.neg.mul (yGenPoly_isHomogeneous m 1))).add
        (hX2.neg.mul (yGenPoly_isHomogeneous m 2))
    rw [Projectivization.mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous hhom]
    intro v hv hvmem
    rw [mem_coordPoints_iff] at hvmem
    have hv0 : (![(1 : ℂ), 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hv1 : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hv2 : (![(0 : ℂ), 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    rw [yGenPoly_apply, yGenPoly_apply, yGenPoly_apply, yGenPolyR_def]
    simp only [α, β, γ, map_add, map_sub, map_neg, map_mul, map_pow, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hvmem with h1 | h2 | h3
    · rw [X1_def hv0, Projectivization.mk_eq_mk_iff] at h1
      obtain ⟨u, hu⟩ := h1
      have hv20 : v 2 = 0 := by simpa using (congrFun hu 2).symm
      simp [hv20]
    · rw [X2_def hv1, Projectivization.mk_eq_mk_iff] at h2
      obtain ⟨u, hu⟩ := h2
      have hv20 : v 2 = 0 := by simpa using (congrFun hu 2).symm
      simp [hv20]
    · rw [X3_def hv2, Projectivization.mk_eq_mk_iff] at h3
      obtain ⟨u, hu⟩ := h3
      obtain ⟨hv00, hv10⟩ : v 0 = 0 ∧ v 1 = 0 :=
        ⟨by simpa using (congrFun hu 0).symm, by simpa using (congrFun hu 1).symm⟩
      simp [hv00, hv10, zero_pow hm0, zero_pow h2m0]
      ring
  refine ⟨?_, ?_⟩
  · rw [diminishedPoints_def, Projectivization.vanishingIdeal_union]
    exact Ideal.mem_inf.mpr ⟨hY, hX⟩
  · simp [α, β, γ]

end Papers.arxiv_2003_02596
