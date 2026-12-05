module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, Amir
   G. Aghdam, "MinMax Mean-Field Team Approach for a Leader-Follower Network: A Saddle-Point
   Strategy", arXiv:2012.02838, https://arxiv.org/abs/2012.02838. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02838.Defs
public import Papers.arxiv_2012_02838.MeanFieldSaddlePoint
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Independence.Integration

/-!
# Numerical Examples, Closed-Loop Probability Realizations, and Errata Counterexamples

Concrete instantiations of the two numerical examples from Section IV of
Baharloo, Arabneydi, and Aghdam (`arXiv:2012.02838`), together with joint verification of
Assumption 1 (`AssumpConvexity`), Theorem 1's strict Riccati concavity conditions, non-degenerate
product probability-space realizations instantiating `AssumpFollowerIID`,
`AssumpPopulationInvariant`, `AdmissibleStochasticRun`, `FollowsMFSStrategy`,
`FollowsDisturbancePolicy`, `IsAdmissibleDisturbance`, and `theorem1_problem1_saddlePoint`, as
well as two genuine-carrier counterexamples documenting the typographical discrepancies in
Equation (5) and Theorem 1(2) (line 257, following Equation (7)) of `final_conf.tex`.

## Main declarations

- `example1Params`, `example1InitLeader`, `example1Disturbance`, `example1Params_isSymmetric`,
  `example1Params_assumpConvexity`, `example1Params_devRiccati_concavity`,
  `example1Params_augRiccati_concavity`: parameters, disturbance model, convexity, and strict
  Riccati concavity at $\gamma = 20$ for Example 1 ($T = 20$, $n = 100$).
- `example2Params`, `example2RefLeader`, `example2Disturbance`, `example2Params_isSymmetric`,
  `example2Params_assumpConvexity`, `example2Params_devRiccati_concavity`,
  `example2Params_augRiccati_concavity`: parameters, disturbance model, convexity, and strict
  Riccati concavity at $\gamma = 10$ for Example 2 ($T = 30$, $n = 100$).
- `ScalarShockSpace`, `scalarShockMeasure`, `scalarFollowerInit`, `scalarLeaderNoise`,
  `scalarFollowerNoise`, `scalarShock_assumpFollowerIID`, `example1Params_assumpFollowerIID`,
  `example1Params_assumpPopulationInvariant`, `example1Params_closedLoop_saddlePoint`,
  `example2Params_assumpFollowerIID`, `example2Params_closedLoop_saddlePoint`: concrete
  non-degenerate product probability spaces and closed-loop MFS saddle-point realizations for
  Examples 1 and 2.
- `erratum_eq14_printedGain_ne_devGain`: counterexample showing that the printed formula in
  Theorem 1(2) (line 257, following Equation (7)) differs from `devGain` on `example1Params` by
  the omitted factor $R_t^{-1}$ (Lean identifier retains `eq14`).
- `erratum2x2Params`, `erratum2x2Params_assumpConvexity`,
  `erratum_eq12_printedStep_ne_devRiccatiStep`: $2 \times 2$ counterexample with non-symmetric
  $A_t$ showing that the printed formula in Equation (5) (line 233) differs from `devRiccatiStep`
  (Lean identifier retains `eq12`).

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section III: Equation (5) (lines 232–241), Theorem 1 (line 242), feedback gains (line 257).
- Section IV (lines 325–368): Example 1 (lines 328–337) and Example 2 (lines 349–360).
-/

public section

namespace Papers.arxiv_2012_02838

open Matrix
open scoped Matrix MatrixOrder

/-! ### Private matrix positivity and Loewner order helpers -/

section MatrixHelpers

private abbrev Mat1 := Matrix (Fin 1) (Fin 1) ℝ
private abbrev Mat2S := Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ

private def cmat (c : ℝ) : Mat1 := Matrix.of fun _ _ ↦ c

@[simp] private lemma cmat_apply (c : ℝ) (i j : Fin 1) : cmat c i j = c := rfl

private lemma isSymm_fin1 (M : Mat1) : M.IsSymm := by
  ext i j; simp [Subsingleton.elim i j]

private lemma posSemidef_fin1_of_nonneg {M : Mat1} (h : 0 ≤ M 0 0) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_fin1 M)) fun x ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one]
  nlinarith [sq_nonneg (x 0)]

private lemma posDef_fin1_of_pos {M : Mat1} (h : 0 < M 0 0) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (isSymm_fin1 M)) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Subsingleton.elim i 0 ▸ h0)
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one]
  nlinarith [sq_pos_of_ne_zero hx0]

private lemma inv_fin1_zero {M : Mat1} (h : M 0 0 ≠ 0) : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.det_fin_one M ▸ h.isUnit)
  have hm : (M * M⁻¹) 0 0 = (1 : Mat1) 0 0 := by
    rw [Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hu)]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hm
  exact (inv_eq_of_mul_eq_one_right hm).symm

private lemma isSymm_sum_fin1 {M : Mat2S}
    (h12 : M (Sum.inl 0) (Sum.inr 0) = M (Sum.inr 0) (Sum.inl 0)) : M.IsSymm := by
  ext (i | i) (j | j) <;> simp [Subsingleton.elim i 0, Subsingleton.elim j 0, h12]

private lemma quad_sum_fin1 (M : Mat2S)
    (h12 : M (Sum.inl 0) (Sum.inr 0) = M (Sum.inr 0) (Sum.inl 0)) (x : Fin 1 ⊕ Fin 1 → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) =
      M (Sum.inl 0) (Sum.inl 0) * (x (Sum.inl 0)) ^ 2 +
        2 * M (Sum.inl 0) (Sum.inr 0) * x (Sum.inl 0) * x (Sum.inr 0) +
        M (Sum.inr 0) (Sum.inr 0) * (x (Sum.inr 0)) ^ 2 := by
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, h12]; ring

private lemma posSemidef_sum_fin1 {M : Mat2S}
    (h12 : M (Sum.inl 0) (Sum.inr 0) = M (Sum.inr 0) (Sum.inl 0))
    (ha : 0 ≤ M (Sum.inl 0) (Sum.inl 0)) (hd : 0 ≤ M (Sum.inr 0) (Sum.inr 0))
    (hdet : (M (Sum.inl 0) (Sum.inr 0)) ^ 2 ≤
      M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0)) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_sum_fin1 h12)) fun x ↦ ?_
  rw [quad_sum_fin1 M h12 x]
  set a := M (Sum.inl 0) (Sum.inl 0); set b := M (Sum.inl 0) (Sum.inr 0)
  set d := M (Sum.inr 0) (Sum.inr 0)
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    rw [← ha0, hb0]; nlinarith [sq_nonneg (x (Sum.inr 0))]
  · have hsq : 0 ≤ (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 +
        (a * d - b ^ 2) * (x (Sum.inr 0)) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    have hmul : a * (a * (x (Sum.inl 0)) ^ 2 + 2 * b * x (Sum.inl 0) * x (Sum.inr 0) +
        d * (x (Sum.inr 0)) ^ 2) =
        (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 +
          (a * d - b ^ 2) * (x (Sum.inr 0)) ^ 2 := by ring
    nlinarith

private lemma posDef_sum_fin1 {M : Mat2S}
    (h12 : M (Sum.inl 0) (Sum.inr 0) = M (Sum.inr 0) (Sum.inl 0))
    (ha : 0 < M (Sum.inl 0) (Sum.inl 0))
    (hdet : (M (Sum.inl 0) (Sum.inr 0)) ^ 2 <
      M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0)) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_sum_fin1 h12)) fun x hx ↦ ?_
  rw [quad_sum_fin1 M h12 x]
  set a := M (Sum.inl 0) (Sum.inl 0); set b := M (Sum.inl 0) (Sum.inr 0)
  set d := M (Sum.inr 0) (Sum.inr 0)
  have hmul : a * (a * (x (Sum.inl 0)) ^ 2 + 2 * b * x (Sum.inl 0) * x (Sum.inr 0) +
      d * (x (Sum.inr 0)) ^ 2) =
      (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 +
        (a * d - b ^ 2) * (x (Sum.inr 0)) ^ 2 := by ring
  by_cases hx1 : x (Sum.inr 0) = 0
  · have hx0 : x (Sum.inl 0) ≠ 0 := fun h0 ↦ hx <| by
      ext (i | i) <;> simp [Subsingleton.elim i 0, h0, hx1]
    rw [hx1]; nlinarith [sq_pos_of_ne_zero hx0]
  · have hpos : 0 < (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 +
        (a * d - b ^ 2) * (x (Sum.inr 0)) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1))
    nlinarith

private lemma inv_sum_fin1_eq (M : Mat2S)
    (hdet : M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) ≠ 0) :
    M⁻¹ =
      (M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
        M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0))⁻¹ •
        Matrix.fromBlocks (cmat (M (Sum.inr 0) (Sum.inr 0)))
          (cmat (-M (Sum.inl 0) (Sum.inr 0))) (cmat (-M (Sum.inr 0) (Sum.inl 0)))
          (cmat (M (Sum.inl 0) (Sum.inl 0))) := by
  set a := M (Sum.inl 0) (Sum.inl 0); set b := M (Sum.inl 0) (Sum.inr 0)
  set c := M (Sum.inr 0) (Sum.inl 0); set d := M (Sum.inr 0) (Sum.inr 0)
  refine Matrix.inv_eq_right_inv ?_
  ext (i | i) (j | j) <;>
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      cmat_apply, smul_eq_mul, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
  · have h1 : a * ((a * d - b * c)⁻¹ * d) + b * ((a * d - b * c)⁻¹ * -c) =
        (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
    rw [h1, mul_inv_cancel₀ hdet]
  · ring
  · ring
  · have h2 : c * ((a * d - b * c)⁻¹ * -b) + d * ((a * d - b * c)⁻¹ * a) =
        (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
    rw [h2, mul_inv_cancel₀ hdet]

private lemma posDef_inv_le_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have : Invertible A := hA.isUnit.invertible
  have : Invertible B := hB.isUnit.invertible
  have : Invertible A⁻¹ := hA.inv.isUnit.invertible
  have h1 := (PosDef.fromBlocks₁₁ (1 : Matrix n n ℝ) A⁻¹ hB).mp
  have h2 := (PosDef.fromBlocks₂₂ B (1 : Matrix n n ℝ) hA.inv).mpr
  rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at h1
  rw [Matrix.inv_inv_of_invertible, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_mul] at h2
  rw [Matrix.le_iff] at hAB ⊢
  exact h1 (h2 hAB)

private lemma augRiccatiStep_mono_of_posDef {T : ℕ}
    (sys : LeaderFollowerParams 1 1 T) (γ : ℝ) (t : Fin T) {M U : Mat2S}
    (hγ : 0 < γ) (hR : (sys.augR t).PosDef) (hM : M.PosDef) (hU : U.PosDef) (hMU : M ≤ U)
    (hconc : ((γ ^ 2) • (1 : Mat2S) - U).PosDef) :
    sys.augQ t ≤ sys.augRiccatiStep γ t M ∧
      sys.augRiccatiStep γ t M ≤ sys.augRiccatiStep γ t U := by
  set K : Mat2S := sys.augB t * (sys.augR t)⁻¹ * (sys.augB t)ᵀ - (γ ^ 2)⁻¹ • 1
  have hS : (sys.augB t * (sys.augR t)⁻¹ * (sys.augB t)ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.inv.posSemidef.mul_mul_conjTranspose_same (sys.augB t)
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hγI : ((γ ^ 2) • (1 : Mat2S)).PosDef := (PosDef.one : (1 : Mat2S).PosDef).smul hγ2
  have hInvSub : ∀ {P : Mat2S}, P.PosDef → ((γ ^ 2) • (1 : Mat2S) - P).PosDef →
      (P⁻¹ + K).PosDef := by
    intro P hP hPconc
    have hSub_psd : (P⁻¹ - (γ ^ 2)⁻¹ • 1).PosSemidef := by
      have hinv := posDef_inv_le_inv hP hγI hPconc.posSemidef
      have hγI_inv : ((γ ^ 2) • (1 : Mat2S))⁻¹ = (γ ^ 2)⁻¹ • 1 := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hγ2.ne', one_smul]
      rwa [Matrix.le_iff, hγI_inv] at hinv
    have hSub_unit : IsUnit (P⁻¹ - (γ ^ 2)⁻¹ • 1) := by
      have : Invertible P := hP.isUnit.invertible
      have heq : P⁻¹ - (γ ^ 2)⁻¹ • 1 =
          ((γ ^ 2)⁻¹ • (1 : Mat2S)) * (P⁻¹ * ((γ ^ 2) • (1 : Mat2S) - P)) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.inv_mul_of_invertible, smul_sub, smul_smul, inv_mul_cancel₀ hγ2.ne', one_smul]
      have hsc_unit : IsUnit ((γ ^ 2)⁻¹ • (1 : Mat2S)) := by
        refine ⟨⟨(γ ^ 2)⁻¹ • 1, (γ ^ 2) • 1, ?_, ?_⟩, rfl⟩ <;>
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        · rw [inv_mul_cancel₀ hγ2.ne', one_smul]
        · rw [mul_inv_cancel₀ hγ2.ne', one_smul]
      rw [heq]; exact hsc_unit.mul (hP.inv.isUnit.mul hPconc.isUnit)
    have hsum : P⁻¹ + K =
        (P⁻¹ - (γ ^ 2)⁻¹ • 1) + sys.augB t * (sys.augR t)⁻¹ * (sys.augB t)ᵀ := by
      simp only [K]; abel
    rw [hsum]; exact (hSub_psd.posDef_iff_isUnit.mpr hSub_unit).add_posSemidef hS
  have hM_conc : ((γ ^ 2) • (1 : Mat2S) - M).PosDef := by
    have hd : (γ ^ 2) • (1 : Mat2S) - M = ((γ ^ 2) • (1 : Mat2S) - U) + (U - M) := by abel
    rw [hd]; exact hconc.add_posSemidef hMU
  have hMK : (M⁻¹ + K).PosDef := hInvSub hM hM_conc
  have hUK : (U⁻¹ + K).PosDef := hInvSub hU hconc
  have hMulInv : ∀ {P : Mat2S}, P.PosDef → (P⁻¹ + K).PosDef →
      P * (sys.augDelta γ t P)⁻¹ = (P⁻¹ + K)⁻¹ := by
    intro P hP hPK
    have : Invertible P := hP.isUnit.invertible
    have : Invertible (P⁻¹ + K) := hPK.isUnit.invertible
    have hΔ : sys.augDelta γ t P = (P⁻¹ + K) * P := by
      rw [LeaderFollowerParams.augDelta_def, Matrix.add_mul, Matrix.inv_mul_of_invertible]
      simp only [K, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, add_sub_assoc]
    rw [hΔ, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hM_term : M * (sys.augDelta γ t M)⁻¹ = (M⁻¹ + K)⁻¹ := hMulInv hM hMK
  have hU_term : U * (sys.augDelta γ t U)⁻¹ = (U⁻¹ + K)⁻¹ := hMulInv hU hUK
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, LeaderFollowerParams.augRiccatiStep_def, add_sub_cancel_left,
      Matrix.mul_assoc ((sys.augA t)ᵀ) M _, hM_term,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hMK.inv.posSemidef.conjTranspose_mul_mul_same (sys.augA t)
  · rw [Matrix.le_iff, LeaderFollowerParams.augRiccatiStep_def,
      LeaderFollowerParams.augRiccatiStep_def, Matrix.mul_assoc ((sys.augA t)ᵀ) M _,
      Matrix.mul_assoc ((sys.augA t)ᵀ) U _, hM_term, hU_term,
      add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hle_inv : U⁻¹ + K ≤ M⁻¹ + K := by
      rw [Matrix.le_iff, add_sub_add_right_eq_sub, ← Matrix.le_iff]
      exact posDef_inv_le_inv hM hU hMU
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_inv_le_inv hUK hMK hle_inv).conjTranspose_mul_mul_same (sys.augA t)

private lemma augRiccati_le_upper_seq {T : ℕ}
    (sys : LeaderFollowerParams 1 1 T) (γ : ℝ) (U : ℕ → Mat2S)
    (hγ : 0 < γ) (hQ : ∀ t : Fin T, (sys.augQ t).PosDef)
    (hR : ∀ t : Fin T, (sys.augR t).PosDef) (hU : ∀ k ≤ T, (U k).PosDef)
    (hconc : ∀ k ≤ T, ((γ ^ 2) • (1 : Mat2S) - U k).PosDef)
    (hstep0 : ∀ (s : Fin T) (k : ℕ), k < T → sys.augQ s ≤ sys.augRiccatiStep γ s (U k))
    (hstepU : ∀ (s : Fin T) (k : ℕ), k < T → sys.augRiccatiStep γ s (U k) ≤ U (k + 1))
    (t : Fin (T + 1)) :
    ((γ ^ 2) • (1 : Mat2S) - sys.augRiccati γ t).PosDef := by
  have hinv : (t = Fin.last T ∧ sys.augRiccati γ t = 0) ∨
      ((∃ s : Fin T, sys.augQ s ≤ sys.augRiccati γ t) ∧ sys.augRiccati γ t ≤ U (T - t.1)) := by
    refine Fin.reverseInduction (Or.inl ⟨rfl, LeaderFollowerParams.augRiccati_last _ _⟩) ?_ t
    intro s ih; right; rw [LeaderFollowerParams.augRiccati_castSucc]
    have hs : s.1 < T := s.2
    have hk : T - s.succ.1 < T := by simp only [Fin.val_succ]; omega
    have hk1 : T - s.castSucc.1 = (T - s.succ.1) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hk1]
    rcases ih with ⟨_, hzero⟩ | ⟨⟨s', hs'Q⟩, hleU⟩
    · rw [hzero, LeaderFollowerParams.augRiccatiStep_def, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_mul, add_zero]
      exact ⟨⟨s, le_rfl⟩, (hstep0 s _ hk).trans (hstepU s _ hk)⟩
    · have hM_pd : (sys.augRiccati γ s.succ).PosDef := by
        have heq : sys.augRiccati γ s.succ =
            sys.augQ s' + (sys.augRiccati γ s.succ - sys.augQ s') := (add_sub_cancel _ _).symm
        rw [heq]; exact (hQ s').add_posSemidef hs'Q
      have ⟨hQ_le, hU_le⟩ := augRiccatiStep_mono_of_posDef sys γ s hγ (hR s)
        hM_pd (hU _ hk.le) hleU (hconc _ hk.le)
      exact ⟨⟨s, hQ_le⟩, hU_le.trans (hstepU s _ hk)⟩
  rcases hinv with ⟨_, hzero⟩ | ⟨_, hleU⟩
  · rw [hzero, sub_zero]; exact (PosDef.one : (1 : Mat2S).PosDef).smul (sq_pos_of_pos hγ)
  · have hd : (γ ^ 2) • (1 : Mat2S) - sys.augRiccati γ t =
        ((γ ^ 2) • (1 : Mat2S) - U (T - t.1)) + (U (T - t.1) - sys.augRiccati γ t) := by abel
    rw [hd]; exact (hconc _ (Nat.sub_le T t.1)).add_posSemidef hleU

private lemma devRiccati_scalar_bound {T : ℕ}
    (sys : LeaderFollowerParams 1 1 T) (γ B_ub : ℝ) (hB : 0 ≤ B_ub)
    (hstep : ∀ (s : Fin T) (m : ℝ), 0 ≤ m → m ≤ B_ub →
      0 ≤ (sys.devRiccatiStep γ s (cmat m)) 0 0 ∧ (sys.devRiccatiStep γ s (cmat m)) 0 0 ≤ B_ub)
    (t : Fin (T + 1)) :
    0 ≤ (sys.devRiccati γ t) 0 0 ∧ (sys.devRiccati γ t) 0 0 ≤ B_ub := by
  refine Fin.reverseInduction ⟨by simp, by simpa using hB⟩ ?_ t
  intro s ih
  rw [LeaderFollowerParams.devRiccati_castSucc]
  have heq : sys.devRiccati γ s.succ = cmat ((sys.devRiccati γ s.succ) 0 0) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [heq]; exact hstep s ((sys.devRiccati γ s.succ) 0 0) ih.1 ih.2

end MatrixHelpers

/-! ### Section IV, Example 1 ($T = 20$, $n = 100$) -/

section Example1

/-- System and cost parameters for Example 1 (`final_conf.tex`, lines 328–337):
$A^0_t = 0.85$, $B^0_t = 0.15$, $A_t = 0.85$, $B_t = 0.85$, $S^0_t = 0.03$, $S_t = 0.1$,
$E_t = 0.01$, $R_t = 70$, $Q_t = 8$, $F_t = 11$, $P_t = 0.4$, $R^0_t = 50$, $Q^0_t = 0.5$,
$H_t = 0.1$, $T = 20$. -/
def example1Params : LeaderFollowerParams 1 1 20 where
  A₀ _ := cmat 0.85; B₀ _ := cmat 0.15; S₀ _ := cmat 0.03; A _ := cmat 0.85; B _ := cmat 0.85
  S _ := cmat 0.1; E _ := cmat 0.01; Q _ := cmat 8; Q₀ _ := cmat 0.5; R _ := cmat 70
  R₀ _ := cmat 50; F _ := cmat 11; P _ := cmat 0.4; H _ := cmat 0.1

/-- Deterministic initial leader state $x^0_0 = 30$ in Example 1. -/
def example1InitLeader : Fin 1 → ℝ := fun _ ↦ 30

/-- Deterministic follower external disturbance $d^i_t = 0.6 \sin(t)$ for $t \in \{1, \dots, 20\}$
and $i \in \{1, \dots, 100\}$ in Example 1. -/
noncomputable def example1Disturbance (t : Fin 20) (_ : Fin 100) : Fin 1 → ℝ :=
  fun _ ↦ 0.6 * Real.sin ((t.1 + 1 : ℕ) : ℝ)

/-- Symmetry of all stage cost matrices in Example 1. -/
theorem example1Params_isSymmetric : IsSymmetricParams example1Params := fun _ ↦
  ⟨isSymm_fin1 _, isSymm_fin1 _, isSymm_fin1 _, isSymm_fin1 _,
    isSymm_fin1 _, isSymm_fin1 _, isSymm_fin1 _⟩

private lemma example1Params_augQ_posDef (t : Fin 20) : (example1Params.augQ t).PosDef := by
  refine posDef_sum_fin1 ?_ ?_ ?_ <;> simp [example1Params, Matrix.fromBlocks]; all_goals norm_num

private lemma example1Params_augR_posDef (t : Fin 20) : (example1Params.augR t).PosDef := by
  refine posDef_sum_fin1 ?_ ?_ ?_ <;> simp [example1Params, Matrix.fromBlocks]; norm_num

/-- Assumption 1 (`AssumpConvexity`) holds for Example 1 at every stage $t \in \{0, \dots, 19\}$. -/
theorem example1Params_assumpConvexity : AssumpConvexity example1Params := fun t ↦
  ⟨posSemidef_fin1_of_nonneg (by simp [example1Params]),
    (example1Params_augQ_posDef t).posSemidef,
    posDef_fin1_of_pos (by simp [example1Params]),
    example1Params_augR_posDef t⟩

private lemma example1_devDelta_apply (s : Fin 20) (M : Mat1) :
    (example1Params.devDelta 20 s M) 0 0 =
      1 + (0.85 * (70 : ℝ)⁻¹ * 0.85 - (20 ^ 2 : ℝ)⁻¹) * M 0 0 := by
  have hRinv : (example1Params.R s)⁻¹ 0 0 = (70 : ℝ)⁻¹ := inv_fin1_zero (by simp [example1Params])
  rw [LeaderFollowerParams.devDelta_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_one, smul_eq_mul, hRinv]
  have hB : example1Params.B s 0 0 = 0.85 := rfl
  rw [hB]; ring

private lemma example1Params_devRiccati_bounds (t : Fin 21) :
    0 ≤ (example1Params.devRiccati 20 t) 0 0 ∧ (example1Params.devRiccati 20 t) 0 0 ≤ 30 := by
  refine devRiccati_scalar_bound example1Params 20 30 (by norm_num) (fun s m hm0 hm30 ↦ ?_) t
  rw [LeaderFollowerParams.devRiccatiStep_def]
  have hδ_ge : 1 ≤ (example1Params.devDelta 20 s (cmat m)) 0 0 := by
    rw [example1_devDelta_apply]; simp only [cmat_apply]; nlinarith
  have hinv : (example1Params.devDelta 20 s (cmat m))⁻¹ 0 0 =
      ((example1Params.devDelta 20 s (cmat m)) 0 0)⁻¹ := inv_fin1_zero (by linarith)
  have hinv_nn : 0 ≤ (example1Params.devDelta 20 s (cmat m))⁻¹ 0 0 := by rw [hinv]; positivity
  have hinv_le : (example1Params.devDelta 20 s (cmat m))⁻¹ 0 0 ≤ 1 := by
    rw [hinv]; exact inv_le_one_of_one_le₀ hδ_ge
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    cmat_apply]
  have hQ : example1Params.Q s 0 0 = 8 := rfl
  have hA : example1Params.A s 0 0 = 0.85 := rfl
  rw [hQ, hA]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict deviation Riccati concavity $\gamma^2 I - \breve{M}_t \succ 0$ holds at every stage
$t \in \{0, \dots, 20\}$ for Example 1 with $\gamma = 20$. -/
theorem example1Params_devRiccati_concavity (t : Fin 21) :
    ((20 ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      example1Params.devRiccati 20 t).PosDef := by
  refine posDef_fin1_of_pos ?_
  have hb := (example1Params_devRiccati_bounds t).2
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  linarith

private noncomputable def example1AugUpper : Mat2S :=
  Matrix.fromBlocks (cmat 60) (cmat (-45)) (cmat (-45)) (cmat 220)

private lemma example1AugR_inv (t : Fin 20) :
    (example1Params.augR t)⁻¹ = Matrix.fromBlocks (cmat (50 : ℝ)⁻¹) 0 0 (cmat (70.1 : ℝ)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext (i | i) (j | j) <;>
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, example1Params, Matrix.fromBlocks,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]; norm_num

private lemma example1AugUpper_delta_inv (t : Fin 20) :
    (example1Params.augDelta 20 t example1AugUpper)⁻¹ =
      (example1Params.augDelta 20 t example1AugUpper (Sum.inl 0) (Sum.inl 0) *
        example1Params.augDelta 20 t example1AugUpper (Sum.inr 0) (Sum.inr 0) -
        example1Params.augDelta 20 t example1AugUpper (Sum.inl 0) (Sum.inr 0) *
        example1Params.augDelta 20 t example1AugUpper (Sum.inr 0) (Sum.inl 0))⁻¹ •
        Matrix.fromBlocks
          (cmat (example1Params.augDelta 20 t example1AugUpper (Sum.inr 0) (Sum.inr 0)))
          (cmat (-example1Params.augDelta 20 t example1AugUpper (Sum.inl 0) (Sum.inr 0)))
          (cmat (-example1Params.augDelta 20 t example1AugUpper (Sum.inr 0) (Sum.inl 0)))
          (cmat (example1Params.augDelta 20 t example1AugUpper (Sum.inl 0) (Sum.inl 0))) := by
  refine inv_sum_fin1_eq _ ?_
  rw [LeaderFollowerParams.augDelta_def, example1AugR_inv t]
  simp [example1Params, example1AugUpper, Matrix.fromBlocks, Matrix.mul_apply,
    Fintype.sum_sum_type]
  norm_num

private lemma example1AugUpper_step_bounds (t : Fin 20) :
    example1Params.augQ t ≤ example1Params.augRiccatiStep 20 t example1AugUpper ∧
      example1Params.augRiccatiStep 20 t example1AugUpper ≤ example1AugUpper := by
  constructor
  · rw [Matrix.le_iff, LeaderFollowerParams.augRiccatiStep_def, add_sub_cancel_left,
      example1AugUpper_delta_inv t, LeaderFollowerParams.augDelta_def, example1AugR_inv t]
    refine posSemidef_sum_fin1 ?_ ?_ ?_ ?_ <;>
      simp [example1Params, example1AugUpper, Matrix.fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type]; all_goals norm_num
  · rw [Matrix.le_iff, LeaderFollowerParams.augRiccatiStep_def, example1AugUpper_delta_inv t,
      LeaderFollowerParams.augDelta_def, example1AugR_inv t]
    refine posSemidef_sum_fin1 ?_ ?_ ?_ ?_ <;>
      simp [example1Params, example1AugUpper, Matrix.fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type]; all_goals norm_num

/-- Strict augmented Riccati concavity $\gamma^2 I - \bar{M}_t \succ 0$ holds at every stage
$t \in \{0, \dots, 20\}$ for Example 1 with $\gamma = 20$. -/
theorem example1Params_augRiccati_concavity (t : Fin 21) :
    ((20 ^ 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
      example1Params.augRiccati 20 t).PosDef := by
  refine augRiccati_le_upper_seq example1Params 20 (fun _ ↦ example1AugUpper) (by norm_num)
    example1Params_augQ_posDef example1Params_augR_posDef ?_ ?_
    (fun s _ _ ↦ (example1AugUpper_step_bounds s).1)
    (fun s _ _ ↦ (example1AugUpper_step_bounds s).2) t
  · intro _ _
    refine posDef_sum_fin1 ?_ ?_ ?_ <;>
      simp [example1AugUpper, Matrix.fromBlocks]; norm_num
  · intro _ _
    refine posDef_sum_fin1 ?_ ?_ ?_ <;>
      simp [example1AugUpper, Matrix.fromBlocks] <;> norm_num

end Example1

/-! ### Section IV, Example 2 ($T = 30$, $n = 100$) -/

section Example2

/-- System and cost parameters for Example 2 (`final_conf.tex`, lines 349–360):
$A^0_t = 1$, $A_t = 1$, $B^0_t = 0$, $S^0_t = 0$, $S_t = 0.04$, $B_t = 1$, $E_t = 0.001$,
$R_t = 0.11$, $Q_t = 0.01$, $F_t = 0.07$, $P_t = 0.001$, $R^0_t = 10^{-4}$, $Q^0_t = 10^{-4}$,
$H_t = 1$, $T = 30$. -/
noncomputable def example2Params : LeaderFollowerParams 1 1 30 where
  A₀ _ := cmat 1; B₀ _ := cmat 0; S₀ _ := cmat 0; A _ := cmat 1; B _ := cmat 1
  S _ := cmat 0.04; E _ := cmat 0.001; Q _ := cmat 0.01; Q₀ _ := cmat (10⁻¹ ^ 4)
  R _ := cmat 0.11; R₀ _ := cmat (10⁻¹ ^ 4); F _ := cmat 0.07; P _ := cmat 0.001; H _ := cmat 1

/-- Constant virtual-leader reference state $x^0_t = 10$ in Example 2. -/
def example2RefLeader : Fin 1 → ℝ := fun _ ↦ 10

/-- Deterministic follower external disturbance $d^i_t = 0.4 \sin(t)$ for $t \in \{1, \dots, 30\}$
and $i \in \{1, \dots, 100\}$ in Example 2. -/
noncomputable def example2Disturbance (t : Fin 30) (_ : Fin 100) : Fin 1 → ℝ :=
  fun _ ↦ 0.4 * Real.sin ((t.1 + 1 : ℕ) : ℝ)

/-- Symmetry of all stage cost matrices in Example 2. -/
theorem example2Params_isSymmetric : IsSymmetricParams example2Params := fun _ ↦
  ⟨isSymm_fin1 _, isSymm_fin1 _, isSymm_fin1 _, isSymm_fin1 _,
    isSymm_fin1 _, isSymm_fin1 _, isSymm_fin1 _⟩

private lemma example2Params_augQ_posDef (t : Fin 30) : (example2Params.augQ t).PosDef := by
  refine posDef_sum_fin1 ?_ ?_ ?_ <;> simp [example2Params, Matrix.fromBlocks]; all_goals norm_num

private lemma example2Params_augR_posDef (t : Fin 30) : (example2Params.augR t).PosDef := by
  refine posDef_sum_fin1 ?_ ?_ ?_ <;> simp [example2Params, Matrix.fromBlocks]; norm_num

/-- Assumption 1 (`AssumpConvexity`) holds for Example 2 at every stage $t \in \{0, \dots, 29\}$. -/
theorem example2Params_assumpConvexity : AssumpConvexity example2Params := fun t ↦
  ⟨posSemidef_fin1_of_nonneg (by simp [example2Params]; norm_num),
    (example2Params_augQ_posDef t).posSemidef,
    posDef_fin1_of_pos (by simp [example2Params]; norm_num),
    example2Params_augR_posDef t⟩

private lemma example2Params_devRiccati_bounds (t : Fin 31) :
    0 ≤ (example2Params.devRiccati 10 t) 0 0 ∧ (example2Params.devRiccati 10 t) 0 0 ≤ 2 := by
  refine devRiccati_scalar_bound example2Params 10 2 (by norm_num) (fun s m hm0 hm2 ↦ ?_) t
  rw [LeaderFollowerParams.devRiccatiStep_def]
  have hRinv : (example2Params.R s)⁻¹ 0 0 = (0.11 : ℝ)⁻¹ :=
    inv_fin1_zero (by simp [example2Params]; norm_num)
  have hδ : (example2Params.devDelta 10 s (cmat m)) 0 0 =
      1 + (1 * (0.11 : ℝ)⁻¹ * 1 - (10 ^ 2 : ℝ)⁻¹) * m := by
    rw [LeaderFollowerParams.devDelta_def]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_one, smul_eq_mul, cmat_apply, hRinv]
    have hB : example2Params.B s 0 0 = 1 := rfl
    rw [hB]; ring
  have hδ_pos : 0 < (example2Params.devDelta 10 s (cmat m)) 0 0 := by rw [hδ]; nlinarith
  have hinv : (example2Params.devDelta 10 s (cmat m))⁻¹ 0 0 =
      ((example2Params.devDelta 10 s (cmat m)) 0 0)⁻¹ := inv_fin1_zero hδ_pos.ne'
  have hinv_nn : 0 ≤ (example2Params.devDelta 10 s (cmat m))⁻¹ 0 0 := by rw [hinv]; positivity
  have hprod : (example2Params.devDelta 10 s (cmat m)) 0 0 *
      (example2Params.devDelta 10 s (cmat m))⁻¹ 0 0 = 1 := by
    rw [hinv, mul_inv_cancel₀ hδ_pos.ne']
  have hm_le_δ : m ≤ (example2Params.devDelta 10 s (cmat m)) 0 0 := by rw [hδ]; nlinarith
  have hm_inv_le : m * (example2Params.devDelta 10 s (cmat m))⁻¹ 0 0 ≤ 1 := by nlinarith
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    cmat_apply]
  have hQ : example2Params.Q s 0 0 = 0.01 := rfl
  have hA : example2Params.A s 0 0 = 1 := rfl
  rw [hQ, hA]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict deviation Riccati concavity $\gamma^2 I - \breve{M}_t \succ 0$ holds at every stage
$t \in \{0, \dots, 30\}$ for Example 2 with $\gamma = 10$. -/
theorem example2Params_devRiccati_concavity (t : Fin 31) :
    ((10 ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      example2Params.devRiccati 10 t).PosDef := by
  refine posDef_fin1_of_pos ?_
  have hb := (example2Params_devRiccati_bounds t).2
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  linarith

private noncomputable def example2UpperScalar (k : ℕ) : ℝ :=
  ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) / (1 - (1 / 50 : ℝ) * (k : ℝ))

private noncomputable def example2AugUpper (k : ℕ) : Mat2S :=
  Matrix.fromBlocks (cmat (example2UpperScalar k)) 0 0 (cmat 2)

private lemma example2AugR_inv (t : Fin 30) :
    (example2Params.augR t)⁻¹ =
      Matrix.fromBlocks (cmat ((10⁻¹ ^ 4 : ℝ))⁻¹) 0 0 (cmat (1.11 : ℝ)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext (i | i) (j | j) <;>
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, example2Params, Matrix.fromBlocks,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]; norm_num

private lemma example2AugUpper_delta_inv (t : Fin 30) (k : ℕ) (hk : k < 30) :
    (example2Params.augDelta 10 t (example2AugUpper k))⁻¹ =
      Matrix.fromBlocks
        (cmat ((1 - (1 / 50 : ℝ) * (k : ℝ)) /
          (9999 / 10000 - (21 / 1000 : ℝ) * (k : ℝ))))
        0 0 (cmat (11100 / 30878 : ℝ)) := by
  have hk29 : (k : ℝ) ≤ 29 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have hd1 : 1 + (k : ℝ) * (-1 / 50) ≠ 0 := by linarith
  have hd2 : 9999 / 10000 + (k : ℝ) * (-21 / 1000) ≠ 0 := by linarith
  have h1 : (1 + (k : ℝ) * (-1 / 50)) * (1 + (k : ℝ) * (-1 / 50))⁻¹ = 1 := mul_inv_cancel₀ hd1
  have h2 : (9999 / 10000 + (k : ℝ) * (-21 / 1000)) *
      (9999 / 10000 + (k : ℝ) * (-21 / 1000))⁻¹ = 1 := mul_inv_cancel₀ hd2
  refine Matrix.inv_eq_right_inv ?_
  rw [LeaderFollowerParams.augDelta_def, example2AugR_inv t]
  ext (i | i) (j | j) <;>
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0, LeaderFollowerParams.augB_apply,
      example2Params, example2AugUpper, example2UpperScalar, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      cmat_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero, add_zero, zero_add,
      sub_zero, inv_pow, inv_inv, one_div]
  · calc
      _ = ((1 + (k : ℝ) * (-1 / 50)) * (1 + (k : ℝ) * (-1 / 50))⁻¹ *
            (-1 / 1000 * (k : ℝ) - 1 / 10000) - 1 / 50 * (k : ℝ) + 1) *
            (9999 / 10000 + (k : ℝ) * (-21 / 1000))⁻¹ := by ring
      _ = (9999 / 10000 + (k : ℝ) * (-21 / 1000)) *
            (9999 / 10000 + (k : ℝ) * (-21 / 1000))⁻¹ := by
            rw [h1]; ring
      _ = 1 := h2
  · norm_num
  · norm_num
  · norm_num

private lemma example2AugUpper_step_bounds (t : Fin 30) (k : ℕ) (hk : k < 30) :
    example2Params.augQ t ≤ example2Params.augRiccatiStep 10 t (example2AugUpper k) ∧
      example2Params.augRiccatiStep 10 t (example2AugUpper k) ≤ example2AugUpper (k + 1) := by
  have hk29 : (k : ℝ) ≤ 29 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have hd1 : 0 < 1 - (1 / 50 : ℝ) * (k : ℝ) := by linarith
  have hd2 : 0 < (9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ) := by linarith
  have hd3 : 0 < 1 - (1 / 50 : ℝ) * ((k : ℝ) + 1) := by linarith
  have hm1_nn : 0 ≤ ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
      ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) := by positivity
  have hstep_gap : (1 / 100 : ℝ) ≤
      example2UpperScalar (k + 1) -
        ((701 / 10000 : ℝ) +
          ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
            ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) +
          (111 / 154390000 : ℝ)) := by
    simp only [example2UpperScalar, Nat.cast_add, Nat.cast_one]
    rw [le_sub_iff_add_le, le_div_iff₀ hd3]
    suffices h :
        ((1 / 100 : ℝ) +
            ((701 / 10000 : ℝ) +
              ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
                ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) +
              (111 / 154390000 : ℝ))) * (1 - (1 / 50 : ℝ) * ((k : ℝ) + 1)) *
          ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) ≤
        ((1 / 10 : ℝ) * ((k : ℝ) + 1) + (1 / 100 : ℝ)) *
          ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) from
      le_of_mul_le_mul_right h hd2
    have hmul :
        (((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
            ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ))) *
          ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) =
        (1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ) :=
      div_mul_cancel₀ _ hd2.ne'
    have hexp :
        ((1 / 100 : ℝ) +
            ((701 / 10000 : ℝ) +
              ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
                ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) +
              (111 / 154390000 : ℝ))) * (1 - (1 / 50 : ℝ) * ((k : ℝ) + 1)) *
          ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) =
        ((1 / 100 : ℝ) + (701 / 10000 : ℝ) + (111 / 154390000 : ℝ)) *
          (1 - (1 / 50 : ℝ) * ((k : ℝ) + 1)) *
          ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) +
        ((((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
            ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ))) *
          ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ))) *
          (1 - (1 / 50 : ℝ) * ((k : ℝ) + 1)) := by ring
    rw [hexp, hmul]
    nlinarith [sq_nonneg (k : ℝ), sq_nonneg (29 - (k : ℝ))]
  have hcancel : ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) / (1 - (1 / 50 : ℝ) * (k : ℝ)) *
      ((1 - (1 / 50 : ℝ) * (k : ℝ)) / ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ))) =
      ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
        ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) := by
    rw [div_mul_div_cancel₀ hd1.ne']
  have hcancel' : (10⁻¹ * (k : ℝ) + 100⁻¹) / (1 - 50⁻¹ * (k : ℝ)) *
      ((1 - 50⁻¹ * (k : ℝ)) / (9999 / 10000 - (21 / 1000 : ℝ) * (k : ℝ))) =
      ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
        ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) := by
    norm_num only; exact hcancel
  have hstep_gap' : (1 / 100 : ℝ) ≤
      (10⁻¹ * ((k : ℝ) + 1) + 100⁻¹) / (1 - 50⁻¹ * ((k : ℝ) + 1)) -
        ((701 / 10000 : ℝ) +
          ((1 / 10 : ℝ) * (k : ℝ) + (1 / 100 : ℝ)) /
            ((9999 / 10000 : ℝ) - (21 / 1000 : ℝ) * (k : ℝ)) +
          (111 / 154390000 : ℝ)) := by
    simp only [example2UpperScalar, Nat.cast_add, Nat.cast_one] at hstep_gap
    norm_num only; exact hstep_gap
  constructor
  · rw [Matrix.le_iff, LeaderFollowerParams.augRiccatiStep_def, add_sub_cancel_left,
      example2AugUpper_delta_inv t k hk]
    refine posSemidef_sum_fin1 ?_ ?_ ?_ ?_ <;>
      simp only [LeaderFollowerParams.augA_apply, example2Params, example2AugUpper,
        example2UpperScalar, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        cmat_apply, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, one_div, Fin.isValue]
    · norm_num
    · rw [hcancel']; linarith
    · norm_num
    · rw [hcancel']; nlinarith
  · rw [Matrix.le_iff, LeaderFollowerParams.augRiccatiStep_def,
      example2AugUpper_delta_inv t k hk]
    refine posSemidef_sum_fin1 ?_ ?_ ?_ ?_ <;>
      simp only [LeaderFollowerParams.augA_apply, LeaderFollowerParams.augQ_apply,
        example2Params, example2AugUpper, example2UpperScalar, Matrix.sub_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Fintype.sum_sum_type, Fin.sum_univ_one, cmat_apply, Nat.cast_add,
        Nat.cast_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, one_div,
        Fin.isValue]
    · norm_num
    · rw [hcancel']; linarith
    · norm_num
    · rw [hcancel']; nlinarith

/-- Strict augmented Riccati concavity $\gamma^2 I - \bar{M}_t \succ 0$ holds at every stage
$t \in \{0, \dots, 30\}$ for Example 2 with $\gamma = 10$. -/
theorem example2Params_augRiccati_concavity (t : Fin 31) :
    ((10 ^ 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
      example2Params.augRiccati 10 t).PosDef := by
  refine augRiccati_le_upper_seq example2Params 10 example2AugUpper (by norm_num)
    example2Params_augQ_posDef example2Params_augR_posDef ?_ ?_
    (fun s k hk ↦ (example2AugUpper_step_bounds s k hk).1)
    (fun s k hk ↦ (example2AugUpper_step_bounds s k hk).2) t
  · intro k hk
    have hk30 : (k : ℝ) ≤ 30 := by exact_mod_cast hk
    have hd : 0 < 1 - (1 / 50 : ℝ) * (k : ℝ) := by linarith
    have hu : 0 < example2UpperScalar k := div_pos (by positivity) hd
    refine posDef_sum_fin1 ?_ ?_ ?_ <;>
      simp only [example2AugUpper, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, cmat_apply]
    · exact hu
    · norm_num only; exact mul_pos hu zero_lt_two
  · intro k hk
    have hk30 : (k : ℝ) ≤ 30 := by exact_mod_cast hk
    have hd : 0 < 1 - (1 / 50 : ℝ) * (k : ℝ) := by linarith
    have hu_lt : example2UpperScalar k < 10 ^ 2 := by
      simp only [example2UpperScalar]; rw [div_lt_iff₀ hd]; linarith
    refine posDef_sum_fin1 ?_ ?_ ?_ <;>
      simp only [example2AugUpper, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, cmat_apply, smul_eq_mul, reduceCtorEq,
        ↓reduceIte, mul_one, mul_zero, sub_zero]
    · linarith
    · norm_num only at hu_lt ⊢; exact mul_pos (sub_pos.mpr hu_lt) (by norm_num)

end Example2

/-! ### Source discrepancy counterexamples (Equation (5) and line 257 in `final_conf.tex`) -/

section ErrataCounterexamples

/-- Counterexample for Theorem 1(2) (`final_conf.tex`, line 257, following Equation (7)): on
`example1Params` with $\gamma = 20$ and $t = 0$, the printed formula $-B_t \breve{M}_{t+1}
\breve{\Delta}_t^{-1} A_t$ omits the leading factor $R_t^{-1} = 70^{-1}$ and therefore does not
equal `example1Params.devGain 20 0` (Lean identifier retains `eq14`). -/
theorem erratum_eq14_printedGain_ne_devGain :
    let γ : ℝ := 20;
    let t : Fin 20 := 0;
    -(example1Params.B t * example1Params.devRiccati γ t.succ *
        (example1Params.devDelta γ t (example1Params.devRiccati γ t.succ))⁻¹ *
        example1Params.A t) ≠
      example1Params.devGain γ t := by
  intro γ t heq
  have h00 := congrFun (congrFun heq 0) 0
  have hRinv : (example1Params.R t)⁻¹ 0 0 = (70 : ℝ)⁻¹ := inv_fin1_zero (by simp [example1Params])
  have hB : example1Params.B t 0 0 = 0.85 := rfl
  have hA : example1Params.A t 0 0 = 0.85 := rfl
  have hm1_ge : 8 ≤ (example1Params.devRiccati γ t.succ) 0 0 := by
    have hsucc : t.succ = (1 : Fin 20).castSucc := rfl
    rw [hsucc, LeaderFollowerParams.devRiccati_castSucc, LeaderFollowerParams.devRiccatiStep_def]
    have hb2 := example1Params_devRiccati_bounds (1 : Fin 20).succ
    have hδ2 : 1 ≤ (example1Params.devDelta 20 1
        (example1Params.devRiccati 20 (1 : Fin 20).succ)) 0 0 := by
      rw [example1_devDelta_apply]; nlinarith [hb2.1]
    have hinv2 : 0 ≤ (example1Params.devDelta 20 1
        (example1Params.devRiccati 20 (1 : Fin 20).succ))⁻¹ 0 0 := by
      rw [inv_fin1_zero (by linarith)]; positivity
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    have hQ1 : example1Params.Q 1 0 0 = 8 := rfl
    have hA1 : example1Params.A 1 0 0 = 0.85 := rfl
    rw [hQ1, hA1]; nlinarith [hb2.1]
  have hb1 := example1Params_devRiccati_bounds t.succ
  have hδ0 : 1 ≤ (example1Params.devDelta 20 t (example1Params.devRiccati 20 t.succ)) 0 0 := by
    rw [example1_devDelta_apply]; nlinarith [hb1.1]
  have hinv0 : 0 < (example1Params.devDelta 20 t (example1Params.devRiccati 20 t.succ))⁻¹ 0 0 := by
    rw [inv_fin1_zero (by linarith)]; positivity
  simp only [LeaderFollowerParams.devGain_def, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_one, hRinv, hB, hA] at h00
  nlinarith

/-- Concrete $2 \times 2$ two-stage system with non-symmetric transition matrix
$A_t = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ and $Q_t = \begin{bmatrix} 1 & 0 \\ 0 & 0
\end{bmatrix}$ used to witness the transpose discrepancy in Equation (5). -/
def erratum2x2Params : LeaderFollowerParams 2 2 2 where
  A₀ _ := 0; B₀ _ := 0; S₀ _ := 0; A _ := !![1, 1; 0, 1]; B _ := 1; S _ := 0; E _ := 0
  Q _ := !![1, 0; 0, 0]; Q₀ _ := 1; R _ := 1; R₀ _ := 1; F _ := 0; P _ := 0; H _ := 0

/-- Assumption 1 (`AssumpConvexity`) holds for `erratum2x2Params`. -/
theorem erratum2x2Params_assumpConvexity : AssumpConvexity erratum2x2Params := by
  intro t
  have hQ : (erratum2x2Params.Q t).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [erratum2x2Params]
    · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, erratum2x2Params,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0)]
  have haugQ : (erratum2x2Params.augQ t).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) fun x ↦ ?_
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [erratum2x2Params, Matrix.fromBlocks]
    · simp [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        erratum2x2Params, Matrix.fromBlocks]
      nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0))]
  have haugR : (erratum2x2Params.augR t).PosDef := by
    have heq : erratum2x2Params.augR t = 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [erratum2x2Params, Matrix.fromBlocks]
    rw [heq]; exact PosDef.one
  refine ⟨hQ, haugQ, ?_, haugR⟩
  simpa [erratum2x2Params] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)

/-- Counterexample for Equation (5) (`final_conf.tex`, line 233): on `erratum2x2Params` with
$\gamma = 2$ and $t = 0$, the printed formula $Q_t + A_t \breve{M}_{t+1} \breve{\Delta}_t^{-1}
A_t^\intercal$ has $(0, 1)$-entry $0$, whereas `erratum2x2Params.devRiccatiStep` has
$(0, 1)$-entry $4 / 7$ (Lean identifier retains `eq12`). -/
theorem erratum_eq12_printedStep_ne_devRiccatiStep :
    let γ : ℝ := 2;
    let t : Fin 2 := 0;
    erratum2x2Params.Q t + erratum2x2Params.A t * erratum2x2Params.devRiccati γ t.succ *
        (erratum2x2Params.devDelta γ t (erratum2x2Params.devRiccati γ t.succ))⁻¹ *
        (erratum2x2Params.A t)ᵀ ≠
      erratum2x2Params.devRiccatiStep γ t (erratum2x2Params.devRiccati γ t.succ) := by
  intro γ t heq
  have hM1 : erratum2x2Params.devRiccati γ t.succ = !![(1 : ℝ), 0; 0, 0] := by
    have hsucc : t.succ = (1 : Fin 2).castSucc := rfl
    have hlast : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hsucc, LeaderFollowerParams.devRiccati_castSucc, LeaderFollowerParams.devRiccatiStep_def,
      hlast, LeaderFollowerParams.devRiccati_last]
    simp [erratum2x2Params]
  have hΔ0 : erratum2x2Params.devDelta γ t (erratum2x2Params.devRiccati γ t.succ) =
      !![(7 / 4 : ℝ), 0; 0, 1] := by
    rw [hM1, LeaderFollowerParams.devDelta_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ, t, erratum2x2Params]; norm_num
  have hΔ0_inv : (erratum2x2Params.devDelta γ t (erratum2x2Params.devRiccati γ t.succ))⁻¹ =
      !![(4 / 7 : ℝ), 0; 0, 1] := by
    rw [hΔ0]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 := congrFun (congrFun heq 0) 1
  rw [LeaderFollowerParams.devRiccatiStep_def, hΔ0_inv, hM1] at h01
  simp only [t, erratum2x2Params, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  norm_num at h01

end ErrataCounterexamples

/-! ### Concrete Probability-Space Realizations and Closed-Loop Saddle Points (Examples 1 & 2) -/

section StochasticExampleInstantiations

open MeasureTheory ProbabilityTheory

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * (f true + f false) := by
  simp only [fairCoinMeasure, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]

private def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Finite product sample space indexing independent Rademacher shocks across initial states
(`none`) and stages `some t` (`t : Fin T`) for the leader (`none`) and followers `some i`
(`i : Fin n`). -/
abbrev ScalarShockSpace (n T : ℕ) := (Option (Fin T) × Option (Fin n)) → Bool

/-- Product probability measure on `ScalarShockSpace n T` assigning independent fair-coin
weights to all initial-state and stage-noise shock coordinates. -/
noncomputable def scalarShockMeasure (n T : ℕ) : Measure (ScalarShockSpace n T) :=
  Measure.pi fun _ ↦ fairCoinMeasure

/-- `scalarShockMeasure n T` is a probability measure for every population size `n` and horizon
`T`. -/
instance instIsProbabilityMeasureScalarShockMeasure (n T : ℕ) :
    IsProbabilityMeasure (scalarShockMeasure n T) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma map_eval_scalarShockMeasure {n T : ℕ} (idx : Option (Fin T) × Option (Fin n)) :
    Measure.map (Function.eval idx) (scalarShockMeasure n T) = fairCoinMeasure := by
  rw [scalarShockMeasure, Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ),
    one_smul]

private lemma integral_eval_scalarShockMeasure {n T : ℕ}
    (idx : Option (Fin T) × Option (Fin n)) (f : Bool → ℝ) :
    ∫ ω, f (ω idx) ∂scalarShockMeasure n T = (1 / 2 : ℝ) * (f true + f false) := by
  have h := integral_map (measurable_pi_apply idx).aemeasurable
    (AEStronglyMeasurable.of_discrete (f := f)) (μ := scalarShockMeasure n T)
  rw [map_eval_scalarShockMeasure] at h
  rw [← h, integral_fairCoinMeasure]

/-- Follower initial-state vector with mean `m₁` and standard deviation `σx` on
`ScalarShockSpace n T`. -/
def scalarFollowerInit (m₁ σx : ℝ) (n T : ℕ) (ω : ScalarShockSpace n T)
    (i : Fin n) : Fin 1 → ℝ :=
  fun _ ↦ m₁ + σx * radSign (ω (none, some i))

/-- Zero-mean leader stage-noise vector with standard deviation `σw₀` on
`ScalarShockSpace n T`. -/
def scalarLeaderNoise (σw₀ : ℝ) (n T : ℕ) (t : Fin T)
    (ω : ScalarShockSpace n T) : Fin 1 → ℝ :=
  fun _ ↦ σw₀ * radSign (ω (some t, none))

/-- Zero-mean follower stage-noise vector with standard deviation `σw` on
`ScalarShockSpace n T`. -/
def scalarFollowerNoise (σw : ℝ) (n T : ℕ) (t : Fin T)
    (ω : ScalarShockSpace n T) (i : Fin n) : Fin 1 → ℝ :=
  fun _ ↦ σw * radSign (ω (some t, some i))

/-- General satisfaction of Assumption 2 (`AssumpFollowerIID`) on `(ScalarShockSpace n T,
scalarShockMeasure n T)` with common follower initial mean `m₁`, initial variance `σx ^ 2`, and
stage-noise variance `σw ^ 2`. -/
theorem scalarShock_assumpFollowerIID (n T : ℕ) (x₀Det : Fin 1 → ℝ) (m₁ σx σw₀ σw : ℝ) :
    AssumpFollowerIID (scalarShockMeasure n T)
      (fun _ ↦ x₀Det) (scalarFollowerInit m₁ σx n T)
      (scalarLeaderNoise σw₀ n T) (scalarFollowerNoise σw n T)
      (fun _ ↦ m₁) (Matrix.of fun _ _ ↦ σx ^ 2) (fun _ ↦ Matrix.of fun _ _ ↦ σw ^ 2) := by
  have hIndepAll : iIndepFun (fun idx (ω : ScalarShockSpace n T) ↦ ω idx)
      (scalarShockMeasure n T) :=
    iIndepFun_pi (μ := fun _ : Option (Fin T) × Option (Fin n) ↦ fairCoinMeasure)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)
  refine
    { x₀Init_memLp := fun _ ↦ MemLp.of_discrete
      xInit_memLp := fun _ _ ↦ MemLp.of_discrete
      w₀_memLp := fun _ _ ↦ MemLp.of_discrete
      w_memLp := fun _ _ _ ↦ MemLp.of_discrete
      xInit_mean := fun i ↦ by
        ext r
        rw [vecMean_apply]
        change ∫ ω, (m₁ + σx * radSign (ω (none, some i))) ∂scalarShockMeasure n T = m₁
        rw [integral_eval_scalarShockMeasure (none, some i) (fun b ↦ m₁ + σx * radSign b)]
        simp [radSign]; ring
      xInit_cov := fun i ↦ by
        ext r c
        rw [vecCov_apply, Matrix.of_apply, covariance]
        simp only [scalarFollowerInit]
        have hMean : ∫ ω, (m₁ + σx * radSign (ω (none, some i))) ∂scalarShockMeasure n T = m₁ := by
          rw [integral_eval_scalarShockMeasure (none, some i) (fun b ↦ m₁ + σx * radSign b)]
          simp [radSign]; ring
        rw [hMean]
        change ∫ ω, (m₁ + σx * radSign (ω (none, some i)) - m₁) *
          (m₁ + σx * radSign (ω (none, some i)) - m₁) ∂scalarShockMeasure n T = σx ^ 2
        rw [integral_eval_scalarShockMeasure (none, some i)
          (fun b ↦ (m₁ + σx * radSign b - m₁) * (m₁ + σx * radSign b - m₁))]
        simp [radSign]; ring
      xInit_pairwise_uncorr := fun i j hij r c ↦ by
        have hIdxNe : ((none : Option (Fin T)), some i) ≠ (none, some j) := by
          intro h; exact hij (Option.some.inj (Prod.mk.inj h).2)
        have hInd := (hIndepAll.indepFun hIdxNe).comp
          (Measurable.of_discrete (f := fun b ↦ m₁ + σx * radSign b))
          (Measurable.of_discrete (f := fun b ↦ m₁ + σx * radSign b))
        exact hInd.covariance_eq_zero MemLp.of_discrete MemLp.of_discrete
      w₀_mean := fun t ↦ by
        ext r
        rw [vecMean_apply, Pi.zero_apply]
        change ∫ ω, (σw₀ * radSign (ω (some t, none))) ∂scalarShockMeasure n T = 0
        rw [integral_eval_scalarShockMeasure (some t, none) (fun b ↦ σw₀ * radSign b)]
        simp [radSign]
      w_mean := fun t i ↦ by
        ext r
        rw [vecMean_apply, Pi.zero_apply]
        change ∫ ω, (σw * radSign (ω (some t, some i))) ∂scalarShockMeasure n T = 0
        rw [integral_eval_scalarShockMeasure (some t, some i) (fun b ↦ σw * radSign b)]
        simp [radSign]
      w_cov := fun t i ↦ by
        ext r c
        rw [vecCov_apply, Matrix.of_apply, covariance]
        simp only [scalarFollowerNoise]
        have hMean : ∫ ω, (σw * radSign (ω (some t, some i))) ∂scalarShockMeasure n T = 0 := by
          rw [integral_eval_scalarShockMeasure (some t, some i) (fun b ↦ σw * radSign b)]
          simp [radSign]
        rw [hMean]
        change ∫ ω, (σw * radSign (ω (some t, some i)) - 0) *
          (σw * radSign (ω (some t, some i)) - 0) ∂scalarShockMeasure n T = σw ^ 2
        rw [integral_eval_scalarShockMeasure (some t, some i)
          (fun b ↦ (σw * radSign b - 0) * (σw * radSign b - 0))]
        simp [radSign]; ring
      w_pairwise_uncorr := fun t i j hij r c ↦ by
        have hIdxNe : (some t, some i) ≠ (some t, some j) := by
          intro h; exact hij (Option.some.inj (Prod.mk.inj h).2)
        have hInd := (hIndepAll.indepFun hIdxNe).comp
          (Measurable.of_discrete (f := fun b ↦ σw * radSign b))
          (Measurable.of_discrete (f := fun b ↦ σw * radSign b))
        exact hInd.covariance_eq_zero MemLp.of_discrete MemLp.of_discrete
      noise_indep_past := fun t ↦ by
        classical
        let S : Finset (Option (Fin T) × Option (Fin n)) :=
          Finset.univ.filter fun p ↦ p.1 = some t
        let P : Finset (Option (Fin T) × Option (Fin n)) :=
          Finset.univ.filter fun p ↦ match p.1 with
            | none => True
            | some s => s.1 < t.1
        have hDisj : Disjoint S P := by
          rw [Finset.disjoint_filter]
          intro p _ hS hP
          rw [hS] at hP
          exact Nat.lt_irrefl t.1 hP
        have hFinInd := hIndepAll.indepFun_finset S P hDisj (fun idx ↦ measurable_pi_apply idx)
        let rebuildNow : (S → Bool) → (Fin 1 → ℝ) × (Fin n → Fin 1 → ℝ) := fun f ↦
          (fun _ ↦ σw₀ * radSign (f ⟨(some t, none), by simp [S]⟩),
           fun i _ ↦ σw * radSign (f ⟨(some t, some i), by simp [S]⟩))
        let rebuildPast : (P → Bool) → PrimitiveHistory 1 n t.1 := fun f ↦
          (x₀Det,
           fun i _ ↦ m₁ + σx * radSign (f ⟨(none, some i), by simp [P]⟩),
           fun s ↦
             let sFin : Fin T := ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_lt_succ t.castSucc.2)⟩
             (fun _ ↦ σw₀ * radSign (f ⟨(some sFin, none),
                by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact s.2⟩),
              fun i _ ↦ σw * radSign (f ⟨(some sFin, some i),
                by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact s.2⟩)))
        have hNowMeas : Measurable rebuildNow := Measurable.of_discrete
        have hPastMeas : Measurable rebuildPast := Measurable.of_discrete
        exact (hFinInd.comp hNowMeas hPastMeas).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl)
          (Filter.Eventually.of_forall fun _ ↦ rfl) }

/-- Concrete instantiation of Assumption 2 (`AssumpFollowerIID`) for Section IV's Example 1
($n = 100, T = 20, x^0_1 = 30$) matching mean $m_1 = 10$, initial variance $100 / 3 > 0$
(from $\mathrm{Uniform}[0, 20]$), and stage noise variance $0.3 > 0$ (`final_conf.tex:328-332`). -/
theorem example1Params_assumpFollowerIID :
    AssumpFollowerIID (scalarShockMeasure 100 20)
      (fun _ ↦ example1InitLeader)
      (scalarFollowerInit 10 (Real.sqrt (100 / 3)) 100 20)
      (scalarLeaderNoise 0 100 20)
      (scalarFollowerNoise (Real.sqrt 0.3) 100 20)
      (fun _ ↦ 10) (Matrix.of fun _ _ ↦ (100 / 3 : ℝ))
      (fun _ ↦ Matrix.of fun _ _ ↦ (0.3 : ℝ)) := by
  have h := scalarShock_assumpFollowerIID 100 20 example1InitLeader
    10 (Real.sqrt (100 / 3)) 0 (Real.sqrt 0.3)
  rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h

/-- Concrete instantiation of Assumption 3 (`AssumpPopulationInvariant`) for Example 1 across all
population sizes $n \in \mathbb{N}$. -/
theorem example1Params_assumpPopulationInvariant :
    AssumpPopulationInvariant (fun _ ↦ example1Params) (fun _ _ ↦ (10 : ℝ))
      (fun _ ↦ Matrix.of fun _ _ ↦ (100 / 3 : ℝ))
      (fun _ _ ↦ Matrix.of fun _ _ ↦ (0.3 : ℝ)) :=
  assumpPopulationInvariant_iff.mpr
    ⟨example1Params, fun _ ↦ 10, Matrix.of fun _ _ ↦ (100 / 3 : ℝ),
      fun _ ↦ Matrix.of fun _ _ ↦ (0.3 : ℝ), fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Closed-loop MFS saddle-point realization for Section IV's Example 1 ($n = 100, T = 20,
\gamma = 20$): instantiates `AdmissibleStochasticRun`, `FollowsMFSStrategy`,
`FollowsDisturbancePolicy`, and `IsAdmissibleDisturbance` (for the sinusoidal disturbance
`example1Disturbance`), and verifies the saddle-point inequality against `example1Disturbance`. -/
theorem example1Params_closedLoop_saddlePoint :
    let μ := scalarShockMeasure 100 20
    let x₀Init : ScalarShockSpace 100 20 → Fin 1 → ℝ := fun _ ↦ example1InitLeader
    let xInit := scalarFollowerInit 10 (Real.sqrt (100 / 3)) 100 20
    let w₀ := scalarLeaderNoise 0 100 20
    let w := scalarFollowerNoise (Real.sqrt 0.3) 100 20
    let gStar := example1Params.optimalMFSStrategy 20 100
    let dPolStar := example1Params.worstCaseDisturbance 20 100
    let fb := fun ω ↦
      mfsClosedLoopTrajectory example1Params gStar dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    let x₀Star := fun k ω ↦ (fb ω k).1
    let xStar := fun k ω ↦ (fb ω k).2
    let u₀Star := fun t ω ↦ gStar.leader t (x₀Star t.castSucc ω) (meanField (xStar t.castSucc ω))
    let uStar := fun t ω i ↦
      gStar.follower t i (xStar t.castSucc ω i) (meanField (xStar t.castSucc ω))
        (x₀Star t.castSucc ω)
    let d₀Star := fun t ω ↦ dPolStar.leader t (x₀Star t.castSucc ω) (xStar t.castSucc ω)
    let dStar := fun t ω i ↦ dPolStar.follower t i (x₀Star t.castSucc ω) (xStar t.castSucc ω)
    AdmissibleStochasticRun example1Params μ x₀Init xInit w₀ w
        x₀Star xStar u₀Star uStar d₀Star dStar ∧
      FollowsMFSStrategy gStar x₀Star xStar u₀Star uStar ∧
      FollowsDisturbancePolicy dPolStar x₀Star xStar d₀Star dStar ∧
      IsAdmissibleDisturbance μ x₀Init xInit w₀ w
        (fun _ _ _ ↦ 0) (fun t _ ↦ example1Disturbance t) ∧
      mfsExpectedCost example1Params 20 μ x₀Init xInit w₀ w gStar
          (fun _ _ _ ↦ 0) (fun t _ ↦ example1Disturbance t) ≤
        mfsExpectedCost example1Params 20 μ x₀Init xInit w₀ w gStar d₀Star dStar := by
  dsimp only
  have hIID := example1Params_assumpFollowerIID
  have hMain := theorem1_problem1_saddlePoint (n := 100) example1Params
    example1Params_isSymmetric example1Params_assumpConvexity (γ := 20) (by norm_num)
    (fun t ↦ example1Params_devRiccati_concavity t.succ)
    (fun t ↦ example1Params_augRiccati_concavity t.succ)
    (scalarShockMeasure 100 20)
    hIID.x₀Init_memLp hIID.xInit_memLp hIID.w₀_memLp hIID.w_memLp
    hIID.w₀_mean hIID.w_mean hIID.noise_indep_past
  have hDetAdm := isAdmissibleDisturbance_deterministic (scalarShockMeasure 100 20)
    (fun _ ↦ example1InitLeader)
    (scalarFollowerInit 10 (Real.sqrt (100 / 3)) 100 20)
    (scalarLeaderNoise 0 100 20)
    (scalarFollowerNoise (Real.sqrt 0.3) 100 20)
    (fun _ _ ↦ 0) example1Disturbance
  have hLe := (hMain.2.2.1.1 _ _ hDetAdm).1
  rw [← hMain.2.1] at hLe
  exact ⟨hMain.1.1, hMain.1.2.1, hMain.1.2.2, hDetAdm, hLe⟩

/-- Concrete instantiation of Assumption 2 (`AssumpFollowerIID`) for Section IV's Example 2
($n = 100, T = 30, x^0_1 = 10$) matching mean $m_1 = 4$, initial variance $16 / 3 > 0$
(from $\mathrm{Uniform}[0, 8]$), and stage noise variance $0.3 > 0$ (`final_conf.tex:349-356`). -/
theorem example2Params_assumpFollowerIID :
    AssumpFollowerIID (scalarShockMeasure 100 30)
      (fun _ ↦ example2RefLeader)
      (scalarFollowerInit 4 (Real.sqrt (16 / 3)) 100 30)
      (scalarLeaderNoise 0 100 30)
      (scalarFollowerNoise (Real.sqrt 0.3) 100 30)
      (fun _ ↦ 4) (Matrix.of fun _ _ ↦ (16 / 3 : ℝ))
      (fun _ ↦ Matrix.of fun _ _ ↦ (0.3 : ℝ)) := by
  have h := scalarShock_assumpFollowerIID 100 30 example2RefLeader
    4 (Real.sqrt (16 / 3)) 0 (Real.sqrt 0.3)
  rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h

/-- Closed-loop MFS saddle-point realization for Section IV's Example 2 ($n = 100, T = 30,
\gamma = 10$): instantiates `AdmissibleStochasticRun`, `FollowsMFSStrategy`,
`FollowsDisturbancePolicy`, and `IsAdmissibleDisturbance` (for the sinusoidal disturbance
`example2Disturbance`), and verifies the saddle-point inequality against `example2Disturbance`. -/
theorem example2Params_closedLoop_saddlePoint :
    let μ := scalarShockMeasure 100 30
    let x₀Init : ScalarShockSpace 100 30 → Fin 1 → ℝ := fun _ ↦ example2RefLeader
    let xInit := scalarFollowerInit 4 (Real.sqrt (16 / 3)) 100 30
    let w₀ := scalarLeaderNoise 0 100 30
    let w := scalarFollowerNoise (Real.sqrt 0.3) 100 30
    let gStar := example2Params.optimalMFSStrategy 10 100
    let dPolStar := example2Params.worstCaseDisturbance 10 100
    let fb := fun ω ↦
      mfsClosedLoopTrajectory example2Params gStar dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    let x₀Star := fun k ω ↦ (fb ω k).1
    let xStar := fun k ω ↦ (fb ω k).2
    let u₀Star := fun t ω ↦ gStar.leader t (x₀Star t.castSucc ω) (meanField (xStar t.castSucc ω))
    let uStar := fun t ω i ↦
      gStar.follower t i (xStar t.castSucc ω i) (meanField (xStar t.castSucc ω))
        (x₀Star t.castSucc ω)
    let d₀Star := fun t ω ↦ dPolStar.leader t (x₀Star t.castSucc ω) (xStar t.castSucc ω)
    let dStar := fun t ω i ↦ dPolStar.follower t i (x₀Star t.castSucc ω) (xStar t.castSucc ω)
    AdmissibleStochasticRun example2Params μ x₀Init xInit w₀ w
        x₀Star xStar u₀Star uStar d₀Star dStar ∧
      FollowsMFSStrategy gStar x₀Star xStar u₀Star uStar ∧
      FollowsDisturbancePolicy dPolStar x₀Star xStar d₀Star dStar ∧
      IsAdmissibleDisturbance μ x₀Init xInit w₀ w
        (fun _ _ _ ↦ 0) (fun t _ ↦ example2Disturbance t) ∧
      mfsExpectedCost example2Params 10 μ x₀Init xInit w₀ w gStar
          (fun _ _ _ ↦ 0) (fun t _ ↦ example2Disturbance t) ≤
        mfsExpectedCost example2Params 10 μ x₀Init xInit w₀ w gStar d₀Star dStar := by
  dsimp only
  have hIID := example2Params_assumpFollowerIID
  have hMain := theorem1_problem1_saddlePoint (n := 100) example2Params
    example2Params_isSymmetric example2Params_assumpConvexity (γ := 10) (by norm_num)
    (fun t ↦ example2Params_devRiccati_concavity t.succ)
    (fun t ↦ example2Params_augRiccati_concavity t.succ)
    (scalarShockMeasure 100 30)
    hIID.x₀Init_memLp hIID.xInit_memLp hIID.w₀_memLp hIID.w_memLp
    hIID.w₀_mean hIID.w_mean hIID.noise_indep_past
  have hDetAdm := isAdmissibleDisturbance_deterministic (scalarShockMeasure 100 30)
    (fun _ ↦ example2RefLeader)
    (scalarFollowerInit 4 (Real.sqrt (16 / 3)) 100 30)
    (scalarLeaderNoise 0 100 30)
    (scalarFollowerNoise (Real.sqrt 0.3) 100 30)
    (fun _ _ ↦ 0) example2Disturbance
  have hLe := (hMain.2.2.1.1 _ _ hDetAdm).1
  rw [← hMain.2.1] at hLe
  exact ⟨hMain.1.1, hMain.1.2.1, hMain.1.2.2, hDetAdm, hLe⟩

end StochasticExampleInstantiations

end Papers.arxiv_2012_02838
