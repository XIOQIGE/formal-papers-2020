module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13416.SdpDesignAndExamples

/-!
# Concrete System-Level Witnesses for Theorem 5.2

Explicit non-vacuity and regime-separation witnesses on concrete `SubsystemDynamics` and
`PrivacyMechanism` instances showing that both branches of Theorem 5.2
(`main.tex:1263-1277`) are inhabited:

- `thm_tradeoff_system_witness`: a 1-state interconnected system with noise-only mechanisms
  `simNoiseOnlyMech (Fin 1) √3 ≥ simNoiseOnlyMech (Fin 1) 1`, giving $q^{(1)} = q^{(2)} = 1$,
  $\lambda^{(2)} = 1/7 < 1/5 = \lambda^{(1)}$, and `HasSecurityPrivacyTradeoff` for all
  $P_F \in (0, 1)$.
- `thm_counter_tradeoff_system_witness`: a 2-subsystem system with selection compression
  `S₂ = [1 0]` (`mech₂ ≥ mech₁`), giving $q^{(1)} = 2 > 1 = q^{(2)}$ and
  $\lambda^{(1)} = \lambda^{(2)} = 1/5 > 0$, so detection probability strictly increases under the
  more private mechanism (`¬ HasSecurityPrivacyTradeoff`) for every $P_F \in (0, 1)$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix ProbabilityTheory TauCeti.Probability
open scoped Kronecker MatrixOrder NNReal

private noncomputable def scalarTradeoffSys :
    SubsystemDynamics (Fin 1) ((_ : Fin 1) × Fin 1) (Fin 1) (Fin 1) where
  A₁ := 1
  B₁ := Matrix.of fun _ _ ↦ 1
  C₁ := 1
  Ba₁ := 1
  covW₁ := 1
  covV₁ := 1
  covX0 := 1
  hCovW₁ := Matrix.PosDef.one
  hCovV₁ := Matrix.PosDef.one
  hCovX0 := Matrix.PosSemidef.one

private def scalarElimMatrix : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

private lemma scalarElimMatrix_apply (ti : Fin 1 × Fin 1) (j : Fin 1) :
    scalarElimMatrix ti j = 1 :=
  rfl

private lemma scalarTradeoff_sharedObs (σ : ℝ) :
    sharedObsMatrix (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 1 := by
  ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
  fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂
  simp [sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
    simNoiseOnlyMech_S, blockDiagonal'_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Matrix.one_apply, cast_eq]

private lemma scalarTradeoff_fullElim (σ : ℝ) :
    IsFullEliminationMatrix scalarTradeoffSys
      (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 scalarElimMatrix := by
  have hH : sharedObsMatrix (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 1 :=
    scalarTradeoff_sharedObs σ
  have hP : (sharedGramMatrix (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).pinv *
      sharedGramMatrix (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 1 := by
    have h1 := (pinv_mul_self_of_posDef_gram
      (sharedObsMatrix (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1)
      (sharedNoiseCov_posDef (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
        (fun _ : Fin 1 ↦ Matrix.PosDef.one) 1)).1
    rw [sharedGramMatrix_def, h1, hH, Matrix.pinv_one, Matrix.mul_one]
  refine ⟨⟨?_, ?_⟩, fun v _ ↦ ⟨fun _ ↦ v (0, 0), ?_⟩⟩
  · intro x y hxy
    have h0 := congrFun hxy (0, 0)
    ext i
    rw [Subsingleton.elim i 0]
    simpa [scalarElimMatrix, mulVec, dotProduct] using h0
  · simp [hP]
  · ext ⟨t, i⟩
    fin_cases t; fin_cases i
    simp [scalarElimMatrix, mulVec, dotProduct]

private lemma scalarTradeoff_detSnr (σ : ℝ) :
    detSnr scalarTradeoffSys (fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ)
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      1 scalarElimMatrix (fun _ ↦ 1) = (4 + σ ^ 2)⁻¹ := by
  let mech := fun _ : Fin 1 ↦ simNoiseOnlyMech (Fin 1) σ
  let C := fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let covV := fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h1s : 0 < 1 + σ ^ 2 := by positivity
  have hNoise : sharedNoiseCov mech covV 1 = (1 + σ ^ 2) • 1 := by
    ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂
    simp [mech, covV, sharedNoiseCov_def, aggSelectionMatrix_def, aggMeasNoiseCov_def,
      aggPrivNoiseCov_def, simNoiseOnlyMech_S, simNoiseOnlyMech_covRTil, blockDiagonal'_apply,
      Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply, cast_eq]
  have hNoiseInv : (sharedNoiseCov mech covV 1)⁻¹ = (1 + σ ^ 2)⁻¹ • 1 := by
    rw [hNoise]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ h1s.ne',
      one_smul]
  have hGram : sharedGramMatrix mech C covV 1 = (1 + σ ^ 2)⁻¹ • 1 := by
    rw [sharedGramMatrix_def, scalarTradeoff_sharedObs σ, transpose_one, hNoiseInv,
      Matrix.one_mul, Matrix.mul_one]
  have hGramPinv : (sharedGramMatrix mech C covV 1).pinv = (1 + σ ^ 2) • 1 := by
    let I₁ : Matrix (Fin 1 × ((_ : Fin 1) × Fin 1)) (Fin 1 × ((_ : Fin 1) × Fin 1)) ℝ := 1
    rw [hGram]
    refine (IsMoorePenroseInverse.eq_pinv (G := (1 + σ ^ 2) • I₁) ?_).symm
    have hprod : ((1 + σ ^ 2)⁻¹ • I₁) * ((1 + σ ^ 2) • I₁) = 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ h1s.ne',
        one_smul, show I₁ * I₁ = 1 from Matrix.mul_one 1]
    have hprod' : ((1 + σ ^ 2) • I₁) * ((1 + σ ^ 2)⁻¹ • I₁) = 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ h1s.ne',
        one_smul, show I₁ * I₁ = 1 from Matrix.mul_one 1]
    rw [isMoorePenroseInverse_iff]
    exact ⟨by rw [Matrix.mul_assoc, hprod', Matrix.mul_one],
      by rw [Matrix.mul_assoc, hprod, Matrix.mul_one],
      by rw [hprod]; exact isHermitian_one,
      by rw [hprod']; exact isHermitian_one⟩
  have hLoc : localNoiseCov scalarTradeoffSys 1 = (3 : ℝ) • 1 := by
    ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
    fin_cases t₁; fin_cases t₂; fin_cases i₁; fin_cases i₂
    simp [localNoiseCov_def, scalarTradeoffSys, Matrix.mul_apply, Fintype.sum_prod_type]
    norm_num
  have hProc : processedNoiseCov scalarTradeoffSys mech C covV 1 scalarElimMatrix =
      (4 + σ ^ 2) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [processedNoiseCov_def, hLoc, hGramPinv]
    simp [scalarTradeoffSys, scalarElimMatrix_apply,
      Matrix.mul_apply, Fintype.sum_prod_type]
    ring
  have h4s : 0 < 4 + σ ^ 2 := by positivity
  have hProcInv :
      (processedNoiseCov scalarTradeoffSys mech C covV 1 scalarElimMatrix)⁻¹ =
        (4 + σ ^ 2)⁻¹ • 1 := by
    rw [hProc]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ h4s.ne',
      one_smul]
  rw [detSnr_def, detSnrMatrix_def, hProcInv]
  simp [scalarTradeoffSys, scalarElimMatrix_apply, dotProduct, mulVec,
    Matrix.mul_apply, Fintype.sum_prod_type]

/-- **System-level trade-off witness (Theorem 5.2, Corollary 5.3)**:
there exists a concrete interconnected system `(sys, C, covV)`, privacy mechanisms
`mech₂ ≥ mech₁`, elimination matrices `M₁, M₂`, and attack `a` such that all standing hypotheses
hold with $q^{(1)} = q^{(2)} = 1$, $\lambda^{(2)} = 1/7 < 1/5 = \lambda^{(1)}$, and
`HasSecurityPrivacyTradeoff` holds for every false-alarm level $P_F \in (0, 1)$. -/
theorem thm_tradeoff_system_witness :
    ∃ (sys : SubsystemDynamics (Fin 1) ((_ : Fin 1) × Fin 1) (Fin 1) (Fin 1))
      (mech₁ mech₂ : Fin 1 → PrivacyMechanism (Fin 1) (Fin 1))
      (C covV : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (M₁ M₂ : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ)
      (a : Fin 1 × Fin 1 → ℝ),
      (∀ j, (covV j).PosDef) ∧
      IsFullEliminationMatrix sys mech₁ C covV 1 M₁ ∧
      IsFullEliminationMatrix sys mech₂ C covV 1 M₂ ∧
      (∀ j, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) 1) ∧
      detDof sys 1 M₁ = 1 ∧
      detDof sys 1 M₂ = 1 ∧
      detSnr sys mech₁ C covV 1 M₁ a = 1 / 5 ∧
      detSnr sys mech₂ C covV 1 M₂ a = 1 / 7 ∧
      ∀ {pf : ℝ}, 0 < pf → pf < 1 →
        HasSecurityPrivacyTradeoff sys mech₂ mech₁ C covV 1 M₁ M₂ a pf := by
  let mech₁ : Fin 1 → PrivacyMechanism (Fin 1) (Fin 1) :=
    fun _ ↦ simNoiseOnlyMech (Fin 1) 1
  let mech₂ : Fin 1 → PrivacyMechanism (Fin 1) (Fin 1) :=
    fun _ ↦ simNoiseOnlyMech (Fin 1) (Real.sqrt 3)
  let C : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let covV : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let a : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
  have h1le : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hPriv : ∀ j, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) 1 := fun _ ↦
    simNoiseOnly_morePrivate_of_le Matrix.PosDef.one 1 zero_le_one h1le
  have hq : detDof scalarTradeoffSys 1 scalarElimMatrix = 1 := by
    let B₁ := scalarElimMatrixᵀ *
      impulseToeplitz 1 scalarTradeoffSys.C₁ scalarTradeoffSys.A₁
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hRinv : B₁ * (Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [B₁, scalarElimMatrix_apply, scalarTradeoffSys, Matrix.mul_apply,
        Fintype.sum_prod_type]
    rw [detDof_def]
    refine le_antisymm ?_ ?_
    · calc B₁.rank ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
        _ = 1 := Fintype.card_fin 1
    · calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
        _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
        _ = (B₁ * _).rank := by rw [hRinv]
        _ ≤ B₁.rank := Matrix.rank_mul_le_left _ _
  have hsnr₁ : detSnr scalarTradeoffSys mech₁ C covV 1 scalarElimMatrix a = 1 / 5 := by
    have h := scalarTradeoff_detSnr 1
    norm_num at h
    exact h
  have hsnr₂ : detSnr scalarTradeoffSys mech₂ C covV 1 scalarElimMatrix a = 1 / 7 := by
    have h := scalarTradeoff_detSnr (Real.sqrt 3)
    rw [Real.sq_sqrt (by norm_num)] at h
    norm_num at h
    exact h
  refine ⟨scalarTradeoffSys, mech₁, mech₂, C, covV, scalarElimMatrix, scalarElimMatrix, a,
    fun _ ↦ Matrix.PosDef.one, scalarTradeoff_fullElim 1,
    scalarTradeoff_fullElim (Real.sqrt 3), hPriv, hq, hq, hsnr₁, hsnr₂, ?_⟩
  intro pf hpf0 hpf1
  exact (simNoiseOnly_strict_tradeoff (fun _ ↦ Matrix.PosDef.one) zero_le_one h1le
    (scalarTradeoff_fullElim 1) (scalarTradeoff_fullElim (Real.sqrt 3))).2 a hpf0 hpf1

private noncomputable def counterTradeoffSys :
    SubsystemDynamics (Fin 2) ((_ : Fin 1) × Fin 2) (Fin 2) (Fin 2) where
  A₁ := 1
  B₁ := Matrix.of fun i p ↦ if i = p.2 then 1 else 0
  C₁ := 1
  Ba₁ := 1
  covW₁ := 1
  covV₁ := 1
  covX0 := 1
  hCovW₁ := Matrix.PosDef.one
  hCovV₁ := Matrix.PosDef.one
  hCovX0 := Matrix.PosSemidef.one

private noncomputable def counterTradeoffMech₁ : Fin 1 → PrivacyMechanism (Fin 2) (Fin 2) :=
  fun _ ↦ {
    S := 1
    covRTil := 1
    hS := fun _ _ h ↦ by simpa [one_vecMul] using h
    hCovRTil := Matrix.PosSemidef.one
  }

private noncomputable def counterTradeoffMech₂ : Fin 1 → PrivacyMechanism (Fin 2) (Fin 1) :=
  fun _ ↦ {
    S := !![(1 : ℝ), 0]
    covRTil := 1
    hS := by
      intro v w hvw
      have h0 := congr_fun hvw 0
      simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, mul_one] at h0
      ext i
      rw [Subsingleton.elim i 0]
      exact h0
    hCovRTil := Matrix.PosSemidef.one
  }

private def counterTradeoffM₁ : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun ti j ↦ if ti.2 = j then 1 else 0

private def counterTradeoffM₂ : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun ti _ ↦ if ti.2 = 0 then 1 else 0

private lemma counterTradeoffM₁_apply (t : Fin 1) (i j : Fin 2) :
    counterTradeoffM₁ (t, i) j = if i = j then 1 else 0 :=
  rfl

private lemma counterTradeoffM₁_transpose_apply (j : Fin 2) (t : Fin 1) (i : Fin 2) :
    counterTradeoffM₁ᵀ j (t, i) = if i = j then 1 else 0 :=
  rfl

private lemma counterTradeoffM₂_apply (t : Fin 1) (i : Fin 2) (j : Fin 1) :
    counterTradeoffM₂ (t, i) j = if i = 0 then 1 else 0 :=
  rfl

private lemma counterTradeoff_H₂_pinv :
    (sharedGramMatrix counterTradeoffMech₂
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1).pinv =
      Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
        if p.2.2 = 0 ∧ q.2.2 = 0 then (2 : ℝ) else 0 := by
  let Htilde₂ := sharedGramMatrix counterTradeoffMech₂
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
  have hNoise :
      sharedNoiseCov counterTradeoffMech₂ (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
        (2 : ℝ) • 1 := by
    ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂
    simp [counterTradeoffMech₂, sharedNoiseCov_def, aggSelectionMatrix_def, aggMeasNoiseCov_def,
      aggPrivNoiseCov_def, blockDiagonal'_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two, Matrix.one_apply, cast_eq]
    norm_num
  have hNoiseInv :
      (sharedNoiseCov counterTradeoffMech₂ (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)⁻¹ =
        (2⁻¹ : ℝ) • 1 := by
    rw [hNoise]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num
  have hH₂_eval :
      ∀ (t₁ j₁ i₁ t₂ j₂ : Fin 1) (i₂ : Fin 2),
        sharedObsMatrix counterTradeoffMech₂ (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
          (t₁, ⟨j₁, i₁⟩) (t₂, ⟨j₂, i₂⟩) = if i₂ = 0 then 1 else 0 := by
    intro t₁ j₁ i₁ t₂ j₂ i₂
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂ <;>
      (dsimp; simp [sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
        counterTradeoffMech₂, Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply,
        Matrix.one_apply, cast_eq])
  have hGram_eval :
      Htilde₂ = Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
        if p.2.2 = 0 ∧ q.2.2 = 0 then (2⁻¹ : ℝ) else 0 := by
    ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
    rw [show Htilde₂ = sharedGramMatrix counterTradeoffMech₂
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 from rfl,
      sharedGramMatrix_def, hNoiseInv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.sum_sigma, hH₂_eval]
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
      (dsimp; simp)
  let G₂ : Matrix (Fin 1 × ((_ : Fin 1) × Fin 2)) (Fin 1 × ((_ : Fin 1) × Fin 2)) ℝ :=
    Matrix.of fun p q ↦ if p.2.2 = 0 ∧ q.2.2 = 0 then (2 : ℝ) else 0
  have hmp : IsMoorePenroseInverse Htilde₂ G₂ := by
    have hprod : Htilde₂ * G₂ =
        Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
          if p.2.2 = 0 ∧ q.2.2 = 0 then (1 : ℝ) else 0 := by
      ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
      rw [hGram_eval]
      simp only [G₂, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, Matrix.of_apply]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
        (dsimp; simp)
    have hprod' : G₂ * Htilde₂ =
        Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
          if p.2.2 = 0 ∧ q.2.2 = 0 then (1 : ℝ) else 0 := by
      ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
      rw [hGram_eval]
      simp only [G₂, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, Matrix.of_apply]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
        (dsimp; simp)
    have hherm :
        (Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
          if p.2.2 = 0 ∧ q.2.2 = 0 then (1 : ℝ) else 0).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
      simp [and_comm]
    refine ⟨?_, ?_, by rw [hprod]; exact hherm, by rw [hprod']; exact hherm⟩
    · rw [hprod, hGram_eval]
      ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, Matrix.of_apply]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
        (dsimp; simp)
    · rw [hprod']
      ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
      simp only [G₂, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, Matrix.of_apply]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
        (dsimp; simp)
  exact (IsMoorePenroseInverse.eq_pinv hmp).symm

/-- **System-level counter-trade-off witness (Theorem 5.2, `main.tex:1272-1277`)**:
there exists a concrete 2-subsystem system `(sys, C, covV)`, privacy mechanisms `mech₂ ≥ mech₁`,
full elimination bases `M₁, M₂`, and attack vector `a` satisfying all standing hypotheses with
$q^{(1)} = 2 > 1 = q^{(2)}$ and $\lambda^{(1)} = \lambda^{(2)} = 1/5 > 0$, such that for every
false-alarm probability $P_F \in (0, 1)$, detection probability *strictly increases* under the more
private mechanism (`¬ HasSecurityPrivacyTradeoff`). -/
theorem thm_counter_tradeoff_system_witness :
    ∃ (sys : SubsystemDynamics (Fin 2) ((_ : Fin 1) × Fin 2) (Fin 2) (Fin 2))
      (mech₁ : Fin 1 → PrivacyMechanism (Fin 2) (Fin 2))
      (mech₂ : Fin 1 → PrivacyMechanism (Fin 2) (Fin 1))
      (C covV : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (M₁ : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ)
      (M₂ : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ)
      (a : Fin 1 × Fin 2 → ℝ),
      (∀ j, (covV j).PosDef) ∧
      IsFullEliminationMatrix sys mech₁ C covV 1 M₁ ∧
      IsFullEliminationMatrix sys mech₂ C covV 1 M₂ ∧
      (∀ j, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) 1) ∧
      detDof sys 1 M₁ = 2 ∧
      detDof sys 1 M₂ = 1 ∧
      detSnr sys mech₁ C covV 1 M₁ a = 1 / 5 ∧
      detSnr sys mech₂ C covV 1 M₂ a = 1 / 5 ∧
      ∀ {pf : ℝ}, 0 < pf → pf < 1 →
        detProb (detDof sys 1 M₁) (detSnr sys mech₁ C covV 1 M₁ a) pf <
          detProb (detDof sys 1 M₂) (detSnr sys mech₂ C covV 1 M₂ a) pf ∧
        ¬ HasSecurityPrivacyTradeoff sys mech₂ mech₁ C covV 1 M₁ M₂ a pf := by
  let C : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let covV : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let a : Fin 1 × Fin 2 → ℝ := fun ti ↦ if ti.2 = 0 then 1 else 0
  have hPriv : ∀ j : Fin 1, MorePrivate (counterTradeoffMech₂ j) (counterTradeoffMech₁ j)
      (C j) (covV j) 1 := fun j ↦ by
    refine morePrivate_of_factor_and_noise_le Matrix.PosDef.one 1 (P := !![(1 : ℝ), 0]) ?_ ?_ ?_
    · intro v w hvw
      have h0 := congr_fun hvw 0
      simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, mul_one] at h0
      ext i; rw [Subsingleton.elim i 0]; exact h0
    · ext i k
      fin_cases i; fin_cases k <;>
        simp [counterTradeoffMech₁, counterTradeoffMech₂, Matrix.mul_apply]
    · rw [Matrix.le_iff]
      have hsub :
          (counterTradeoffMech₂ j).covRTil -
              !![(1 : ℝ), 0] * (counterTradeoffMech₁ j).covRTil * !![(1 : ℝ), 0]ᵀ = 0 := by
        rw [show (!![(1 : ℝ), 0]ᵀ : Matrix (Fin 2) (Fin 1) ℝ) = !![1; 0] by
          ext r c; fin_cases r <;> fin_cases c <;> rfl]
        ext i k; fin_cases i; fin_cases k
        simp [counterTradeoffMech₁, counterTradeoffMech₂]
      rw [hsub]
      exact Matrix.PosSemidef.zero
  have hObs₁ : sharedObsMatrix counterTradeoffMech₁ C 1 = 1 := by
    ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
      (dsimp only; simp [C, sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
        counterTradeoffMech₁, blockDiagonal'_apply, Matrix.mul_apply, Fintype.sum_sigma,
        Fin.zero_eta, Fin.mk_one, Matrix.one_apply, cast_eq])
  have hM₁_inj : Function.Injective counterTradeoffM₁.mulVec := by
    intro v w hvw; ext i
    simpa [counterTradeoffM₁, mulVec, dotProduct] using congrFun hvw (0, i)
  have hM₁_full : IsFullEliminationMatrix counterTradeoffSys counterTradeoffMech₁ C covV 1
      counterTradeoffM₁ := by
    have hP_id :
        (sharedGramMatrix counterTradeoffMech₁ C covV 1).pinv *
          sharedGramMatrix counterTradeoffMech₁ C covV 1 = 1 := by
      have h1 := (pinv_mul_self_of_posDef_gram
        (sharedObsMatrix counterTradeoffMech₁ C 1)
        (sharedNoiseCov_posDef counterTradeoffMech₁ (fun _ ↦ Matrix.PosDef.one) 1)).1
      rw [sharedGramMatrix_def, h1, hObs₁, Matrix.pinv_one, Matrix.mul_one]
    refine ⟨⟨hM₁_inj, by simp [hP_id]⟩, fun v _ ↦ ⟨fun i ↦ v (0, i), ?_⟩⟩
    ext ⟨t, i⟩; fin_cases t; simp [counterTradeoffM₁, mulVec, dotProduct]
  have hP₂_eq :
      (sharedGramMatrix counterTradeoffMech₂ C covV 1).pinv *
        sharedGramMatrix counterTradeoffMech₂ C covV 1 =
        Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
          if p.2.2 = 0 ∧ q.2.2 = 0 then (1 : ℝ) else 0 := by
    rw [counterTradeoff_H₂_pinv]
    have hGram_eval : ∀ r c : Fin 1 × ((_ : Fin 1) × Fin 2),
        sharedGramMatrix counterTradeoffMech₂ C covV 1 r c =
          if r.2.2 = 0 ∧ c.2.2 = 0 then (2⁻¹ : ℝ) else 0 := by
      intro ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
      have hNoise : sharedNoiseCov counterTradeoffMech₂ covV 1 = (2 : ℝ) • 1 := by
        ext ⟨a₁, ⟨b₁, c₁⟩⟩ ⟨a₂, ⟨b₂, c₂⟩⟩
        fin_cases a₁; fin_cases a₂; fin_cases b₁; fin_cases b₂; fin_cases c₁; fin_cases c₂
        simp [covV, counterTradeoffMech₂, sharedNoiseCov_def, aggSelectionMatrix_def,
          aggMeasNoiseCov_def, aggPrivNoiseCov_def, blockDiagonal'_apply, Matrix.mul_apply,
          Fintype.sum_sigma, Fin.sum_univ_two, Matrix.one_apply, cast_eq]
        norm_num
      have hNoiseInv : (sharedNoiseCov counterTradeoffMech₂ covV 1)⁻¹ = (2⁻¹ : ℝ) • 1 := by
        rw [hNoise]
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
      rw [sharedGramMatrix_def, hNoiseInv]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
        (dsimp; simp [C, sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
          counterTradeoffMech₂, blockDiagonal'_apply, Matrix.mul_apply, Fintype.sum_sigma,
          Fintype.sum_prod_type, Matrix.one_apply, cast_eq])
    ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, hGram_eval,
      Matrix.of_apply]
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
      (dsimp; simp)
  have hM₂_inj : Function.Injective counterTradeoffM₂.mulVec := by
    intro v w hvw; ext i; rw [Subsingleton.elim i 0]
    simpa [counterTradeoffM₂, mulVec, dotProduct] using congrFun hvw (0, 0)
  have hM₂_full : IsFullEliminationMatrix counterTradeoffSys counterTradeoffMech₂ C covV 1
      counterTradeoffM₂ := by
    refine ⟨⟨hM₂_inj, ?_⟩, fun v hv ↦ ?_⟩
    · rw [hP₂_eq]
      ext r ⟨tc, jc, ic⟩
      fin_cases r; fin_cases tc; fin_cases jc; fin_cases ic <;>
        (dsimp; simp [counterTradeoffM₂_apply, counterTradeoffSys, Matrix.mul_apply,
          Fintype.sum_prod_type, Fintype.sum_sigma, Fin.sum_univ_two])
    · have hv1 := congrFun hv ⟨0, ⟨0, 1⟩⟩
      rw [hP₂_eq] at hv1
      simp [counterTradeoffSys, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_sigma] at hv1
      refine ⟨fun _ ↦ v (0, 0), ?_⟩
      ext ⟨t, i⟩
      fin_cases t; fin_cases i
      · simp [counterTradeoffM₂, mulVec, dotProduct]
      · simp [counterTradeoffM₂, mulVec, dotProduct, hv1]
  have hq₁ : detDof counterTradeoffSys 1 counterTradeoffM₁ = 2 := by
    let B₁ := counterTradeoffM₁ᵀ *
      impulseToeplitz 1 counterTradeoffSys.C₁ counterTradeoffSys.A₁
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hRinv :
        B₁ * (Matrix.of fun (p : Fin 1 × Fin 2) (q : Fin 2) ↦ if p.2 = q then (1 : ℝ) else 0) =
          1 := by
      ext i j
      simp only [B₁, counterTradeoffM₁_apply, counterTradeoffSys, Matrix.mul_apply,
        Fintype.sum_prod_type, impulseToeplitz_apply, Matrix.of_apply, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> (dsimp; simp [Matrix.one_apply])
    rw [detDof_def]
    refine le_antisymm ?_ ?_
    · calc B₁.rank ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height _
        _ = 2 := Fintype.card_fin 2
    · calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := Matrix.rank_one.symm
        _ = (B₁ * _).rank := by rw [hRinv]
        _ ≤ B₁.rank := Matrix.rank_mul_le_left _ _
  have hq₂ : detDof counterTradeoffSys 1 counterTradeoffM₂ = 1 := by
    let A₂ : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (q : Fin 1 × Fin 2) ↦ if q.2 = 0 then (1 : ℝ) else 0
    have hprod :
        counterTradeoffM₂ᵀ *
          impulseToeplitz 1 counterTradeoffSys.C₁ counterTradeoffSys.A₁
            (1 : Matrix (Fin 2) (Fin 2) ℝ) = A₂ := by
      ext r ⟨t, i⟩; fin_cases r; fin_cases t; fin_cases i <;>
        simp [A₂, counterTradeoffM₂_apply, counterTradeoffSys, Matrix.mul_apply,
          Fintype.sum_prod_type]
    rw [detDof_def, hprod]
    refine le_antisymm ?_ ?_
    · calc A₂.rank ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
        _ = 1 := Fintype.card_fin 1
    · rw [Nat.one_le_iff_ne_zero]
      intro hr0
      have hrange : LinearMap.range A₂.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hvec : A₂ *ᵥ (fun q : Fin 1 × Fin 2 ↦ if q.2 = 0 then (1 : ℝ) else 0) = 0 := by
        have hmem :
            A₂.mulVecLin (fun q : Fin 1 × Fin 2 ↦ if q.2 = 0 then (1 : ℝ) else 0) ∈
              LinearMap.range A₂.mulVecLin :=
          LinearMap.mem_range_self _ _
        rw [hrange] at hmem
        exact hmem
      have h00 := congrFun hvec 0
      simp [A₂, mulVec, dotProduct, Fintype.sum_prod_type] at h00
  have hLoc : localNoiseCov counterTradeoffSys 1 = (3 : ℝ) • 1 := by
    ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
    fin_cases t₁; fin_cases t₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [localNoiseCov_def, counterTradeoffSys, Matrix.mul_apply, Fintype.sum_prod_type] <;>
      norm_num
  have hsnr₁ : detSnr counterTradeoffSys counterTradeoffMech₁ C covV 1 counterTradeoffM₁ a =
      1 / 5 := by
    have hGram₁ : sharedGramMatrix counterTradeoffMech₁ C covV 1 = (2⁻¹ : ℝ) • 1 := by
      have hNoise : sharedNoiseCov counterTradeoffMech₁ covV 1 = (2 : ℝ) • 1 := by
        ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
        fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂
        fin_cases i₁ <;> fin_cases i₂ <;>
          simp [covV, counterTradeoffMech₁, sharedNoiseCov_def, aggSelectionMatrix_def,
            aggMeasNoiseCov_def, aggPrivNoiseCov_def, blockDiagonal'_apply, Matrix.mul_apply,
            Fintype.sum_sigma, Matrix.one_apply, cast_eq] <;>
          norm_num
      have hNoiseInv : (sharedNoiseCov counterTradeoffMech₁ covV 1)⁻¹ = (2⁻¹ : ℝ) • 1 := by
        rw [hNoise]
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
      rw [sharedGramMatrix_def, hObs₁, transpose_one, hNoiseInv, Matrix.one_mul, Matrix.mul_one]
    have hGram₁Pinv : (sharedGramMatrix counterTradeoffMech₁ C covV 1).pinv = (2 : ℝ) • 1 := by
      let I₂ : Matrix (Fin 1 × ((_ : Fin 1) × Fin 2)) (Fin 1 × ((_ : Fin 1) × Fin 2)) ℝ := 1
      rw [hGram₁]
      refine (IsMoorePenroseInverse.eq_pinv (G := (2 : ℝ) • I₂) ?_).symm
      have hprod : ((2⁻¹ : ℝ) • I₂) * ((2 : ℝ) • I₂) = 1 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          show I₂ * I₂ = 1 from Matrix.mul_one 1]; norm_num
      have hprod' : ((2 : ℝ) • I₂) * ((2⁻¹ : ℝ) • I₂) = 1 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          show I₂ * I₂ = 1 from Matrix.mul_one 1]; norm_num
      rw [isMoorePenroseInverse_iff]
      exact ⟨by rw [Matrix.mul_assoc, hprod', Matrix.mul_one],
        by rw [Matrix.mul_assoc, hprod, Matrix.mul_one],
        by rw [hprod]; exact isHermitian_one,
        by rw [hprod']; exact isHermitian_one⟩
    have hProc₁ :
        processedNoiseCov counterTradeoffSys counterTradeoffMech₁ C covV 1 counterTradeoffM₁ =
          (5 : ℝ) • 1 := by
      ext i j
      rw [processedNoiseCov_def, hLoc, hGram₁Pinv]
      fin_cases i <;> fin_cases j <;>
        simp [counterTradeoffSys, counterTradeoffM₁_apply,
          Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma] <;>
        norm_num
    have hProc₁Inv :
        (processedNoiseCov counterTradeoffSys counterTradeoffMech₁ C covV 1 counterTradeoffM₁)⁻¹ =
          (5⁻¹ : ℝ) • 1 := by
      rw [hProc₁]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
    rw [detSnr_def, detSnrMatrix_def, hProc₁Inv]
    simp [counterTradeoffSys, counterTradeoffM₁_apply, a, dotProduct, mulVec,
      Matrix.mul_apply, Fintype.sum_prod_type]
  have hsnr₂ : detSnr counterTradeoffSys counterTradeoffMech₂ C covV 1 counterTradeoffM₂ a =
      1 / 5 := by
    have hProc₂ :
        processedNoiseCov counterTradeoffSys counterTradeoffMech₂ C covV 1 counterTradeoffM₂ =
          (5 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j
      rw [processedNoiseCov_def, hLoc, counterTradeoff_H₂_pinv]
      simp [counterTradeoffSys, counterTradeoffM₂_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
      norm_num
    have hProc₂Inv :
        (processedNoiseCov counterTradeoffSys counterTradeoffMech₂ C covV 1 counterTradeoffM₂)⁻¹ =
          (5⁻¹ : ℝ) • 1 := by
      rw [hProc₂]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
    rw [detSnr_def, detSnrMatrix_def, hProc₂Inv]
    simp [counterTradeoffSys, counterTradeoffM₂_apply, a, dotProduct, mulVec,
      Matrix.mul_apply, Fintype.sum_prod_type]
  refine ⟨counterTradeoffSys, counterTradeoffMech₁, counterTradeoffMech₂, C, covV,
    counterTradeoffM₁, counterTradeoffM₂, a, fun _ ↦ Matrix.PosDef.one, hM₁_full, hM₂_full,
    hPriv, hq₁, hq₂, hsnr₁, hsnr₂, ?_⟩
  intro pf hpf0 hpf1
  have hlt : detProb (detDof counterTradeoffSys 1 counterTradeoffM₁)
        (detSnr counterTradeoffSys counterTradeoffMech₁ C covV 1 counterTradeoffM₁ a) pf <
      detProb (detDof counterTradeoffSys 1 counterTradeoffM₂)
        (detSnr counterTradeoffSys counterTradeoffMech₂ C covV 1 counterTradeoffM₂ a) pf := by
    rw [hq₁, hq₂, hsnr₁, hsnr₂]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    exact detProb_strictAnti_dof zero_lt_one (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 5) hpf0 hpf1
  exact ⟨hlt, fun htrade ↦ not_le_of_gt hlt htrade⟩

end Papers.arxiv_2006_13416

end
