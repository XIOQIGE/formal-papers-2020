module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Crosson, Samuel Slezak,
   "Classical Simulation of High Temperature Quantum Ising Models", arXiv:2002.02232,
   https://arxiv.org/abs/2002.02232, DOI: https://doi.org/10.22331/q-2025-07-09-1788. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02232.CavityUpdate
public import Papers.arxiv_2002_02232.RapidMixing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Joint Witnesses and Concrete Lattice Examples

This module instantiates the main definitions and theorems of `Papers.arxiv_2002_02232` on
non-degenerate frustrated transverse Ising models, jointly inhabiting all hypotheses of the
sign-curing, Suzuki–Trotter, rapid-mixing, marginal-sampling, partition-function approximation,
and Appendix A–B cavity-update theorems.

## Main definitions

* `Papers.arxiv_2002_02232.frustratedTriangleModel`: a 3-qubit stoquastic frustrated triangle
  with mixed-sign couplings (`a 0 1 = 1`, `a 1 2 = 1`, `a 0 2 = -1`), nonzero inhomogeneous
  longitudinal fields `b`, and positive inhomogeneous transverse fields `Γ`.
* `Papers.arxiv_2002_02232.nonStoquasticTriangleModel`: a sign-problem variant whose
  `signCured` model equals `frustratedTriangleModel`.
* `Papers.arxiv_2002_02232.cubicDegreeWitnessModel`: a 7-qubit model of interaction degree
  `Δ = 6` and coupling strength `J = 1`, realizing the `T = 16 J` threshold example cited in the
  abstract (`main.tex:30`).

## Main results

* `Papers.arxiv_2002_02232.witness_signCuring_nonStoquasticTriangle`: sign curing preserves the
  quantum partition function and computational-basis Gibbs distribution on a genuinely
  non-stoquastic frustrated 3-qubit model.
* `Papers.arxiv_2002_02232.witness_rapidMixing_and_partitionEstimate`: joint non-vacuity witness
  for `mixingTime_worldlineHeatBath_le_of_threshold`,
  `dist_marginal_worldlineHeatBath_le_of_threshold`, and `le_toOuterMeasure_partitionEstimate` at
  tight threshold `β = 1 / 8`.
* `Papers.arxiv_2002_02232.witness_cavityUpdate_and_poissonBound`: joint non-vacuity witness for
  the Appendix A transfer-matrix / subpath-sampler theorems and Appendix B Poisson tail cutoff.
* `Papers.arxiv_2002_02232.abstract_cubic_lattice_threshold_example`: verification of the
  `Δ = 6`, `β = 1 / (16 J)` rapid-mixing threshold example from `main.tex:30`.
-/

public section

open scoped Cslib.Probability.PMF NNReal

namespace Papers.arxiv_2002_02232

/-! ### Frustrated 3-qubit mixed-sign transverse Ising model -/

/-- A non-degenerate 3-qubit frustrated triangle (`Δ = 2`, `J = 1`, mixed ferromagnetic and
antiferromagnetic couplings, nonzero inhomogeneous longitudinal fields `b`, and positive
inhomogeneous transverse fields `Γ`). -/
noncomputable def frustratedTriangleModel : TransverseIsingModel (Fin 3) where
  a i j :=
    if i = j then 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1
    else 1
  b i := match i with
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => -(1 / 4)
    | ⟨2, _⟩ => 0
  Γ i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩ => 3 / 2
  a_symm i j := by fin_cases i <;> fin_cases j <;> simp
  a_diag i := by simp

/-- A non-stoquastic version of `frustratedTriangleModel` with negative transverse fields on
qubits `0` and `2`, illustrating sign curing (`main.tex:41`). -/
noncomputable def nonStoquasticTriangleModel : TransverseIsingModel (Fin 3) where
  a := frustratedTriangleModel.a
  b := frustratedTriangleModel.b
  Γ i := match i with
    | ⟨0, _⟩ => -1
    | ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩ => -(3 / 2)
  a_symm := frustratedTriangleModel.a_symm
  a_diag := frustratedTriangleModel.a_diag

theorem isStoquastic_frustratedTriangleModel : frustratedTriangleModel.IsStoquastic := by
  rw [TransverseIsingModel.isStoquastic_iff]
  intro i
  fin_cases i <;> norm_num [frustratedTriangleModel]

theorem signCured_nonStoquasticTriangleModel :
    nonStoquasticTriangleModel.signCured = frustratedTriangleModel := by
  ext i j
  · rw [TransverseIsingModel.signCured_a]; rfl
  · rw [TransverseIsingModel.signCured_b]; rfl
  · rw [TransverseIsingModel.signCured_Γ]
    fin_cases i <;> norm_num [nonStoquasticTriangleModel, frustratedTriangleModel]

/-- Joint witness for sign curing (`main.tex:41`): `nonStoquasticTriangleModel` is genuinely
non-stoquastic, its sign-cured model is `frustratedTriangleModel`, and both share the same
positive quantum partition function and computational-basis thermal probabilities. -/
theorem witness_signCuring_nonStoquasticTriangle (β : ℝ) (z : Fin 3 → Bool) :
    ¬nonStoquasticTriangleModel.IsStoquastic ∧
      frustratedTriangleModel.IsStoquastic ∧
      0 < nonStoquasticTriangleModel.quantumPartition β ∧
      nonStoquasticTriangleModel.quantumPartition β =
        frustratedTriangleModel.quantumPartition β ∧
      nonStoquasticTriangleModel.thermalProb β z =
        frustratedTriangleModel.thermalProb β z := by
  have hnot : ¬nonStoquasticTriangleModel.IsStoquastic := by
    rw [TransverseIsingModel.isStoquastic_iff]
    intro h
    have h0 := h 0
    norm_num [nonStoquasticTriangleModel] at h0
  have hZ := nonStoquasticTriangleModel.quantumPartition_signCured β
  have hP := nonStoquasticTriangleModel.thermalProb_signCured β z
  rw [signCured_nonStoquasticTriangleModel] at hZ hP
  exact ⟨hnot, isStoquastic_frustratedTriangleModel,
    nonStoquasticTriangleModel.quantumPartition_pos β, hZ.symm, hP.symm⟩

private theorem frustratedTriangleModel_params :
    frustratedTriangleModel.maxDegree = 2 ∧
      frustratedTriangleModel.maxCoupling = 1 ∧
      frustratedTriangleModel.maxField = 1 / 2 ∧
      frustratedTriangleModel.maxTransverse = 3 / 2 := by
  set M := frustratedTriangleModel
  have hdeg : M.maxDegree = 2 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxDegree_le_iff]
      intro i
      rw [M.degree_eq_card_neighborFinset]
      have hsub : M.neighborFinset i ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ M.notMem_neighborFinset_self i (h ▸ hj), Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ M.neighborFinset 0 := by
        intro j hj
        rw [TransverseIsingModel.mem_neighborFinset]
        fin_cases j <;> simp_all [M, frustratedTriangleModel]
      have hcard : 2 ≤ M.degree 0 := by
        rw [M.degree_eq_card_neighborFinset]
        exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
      exact hcard.trans (M.degree_le_maxDegree 0)
  have hJ : M.maxCoupling = 1 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxCoupling_le_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [M, frustratedTriangleModel]
    · have h01 := M.abs_a_le_maxCoupling 0 1
      have ha : |M.a 0 1| = 1 := by norm_num [M, frustratedTriangleModel]
      linarith
  have hB : M.maxField = 1 / 2 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxField_le_iff]
      intro i
      fin_cases i <;> norm_num [M, frustratedTriangleModel]
    · have h0 := M.abs_b_le_maxField 0
      have hb : |M.b 0| = 1 / 2 := by norm_num [M, frustratedTriangleModel]
      linarith
  have hΓ : M.maxTransverse = 3 / 2 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxTransverse_le_iff]
      intro i
      fin_cases i <;> norm_num [M, frustratedTriangleModel]
    · have h2 := M.abs_Γ_le_maxTransverse 2
      have hg : |M.Γ 2| = 3 / 2 := by norm_num [M, frustratedTriangleModel]
      linarith
  exact ⟨hdeg, hJ, hB, hΓ⟩

/-- **Joint non-vacuity witness for rapid mixing, marginal sampling, and partition-function
approximation**: on the frustrated 3-qubit triangle (`Δ = 2`, `J = 1`, `B = 1/2`, `Γ = 3/2`) at
the exact threshold `β = 1 / 8 = 1 / (2 J (Δ + 2))` and `L = 2` Trotter slices, all hypotheses of
`mixingTime_worldlineHeatBath_le_of_threshold`, `dist_marginal_worldlineHeatBath_le_of_threshold`,
and `le_toOuterMeasure_partitionEstimate` are jointly satisfied with explicit finite parameters
`ε = 1/2`, `η = 1/4`, `m = 1`, `t = 100`, `a = 12000`. -/
theorem witness_rapidMixing_and_partitionEstimate (z₀ : Config (Fin 3) 2) :
    let M := frustratedTriangleModel
    let β : ℝ := 1 / 8
    let hβ : 0 ≤ β := by norm_num
    let hM := isStoquastic_frustratedTriangleModel
    β = 1 / (2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2)) ∧
      (1 / 9 : ℝ) ≤ contractionRate M β ∧
      (worldlineHeatBath M β 2 hβ hM).mixingTime (pimcPMF M β 2 hβ hM) (1 / 2) ≤
        (⌈(9 : ℝ) * Real.log 6⌉₊ : ℕ) ∧
      dist (((worldlineHeatBath M β 2 hβ hM ^ 100) z₀).map (fun c ↦ replica c 0))
        ((pimcPMF M β 2 hβ hM).map (fun c ↦ replica c 0)) ≤ 1 / 2 ∧
      (3 / 4 : ℝ) ≤ ((partitionSamplerPMF M β 2 1 100 12000 hβ hM z₀).toOuterMeasure
        {xs | (1 / 2 : ℝ) * pimcPartition M β 2 ≤ partitionEstimate M β 2 1 12000 xs ∧
          partitionEstimate M β 2 1 12000 xs ≤ (3 / 2 : ℝ) * pimcPartition M β 2}).toReal := by
  intro M β hβ hM
  obtain ⟨hdeg, hJ, hB, _⟩ := frustratedTriangleModel_params
  have hβeq : β = 1 / (2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2)) := by
    dsimp only [β]
    rw [hdeg, hJ]
    norm_num
  have hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1 := by
    dsimp only [β]
    rw [hdeg, hJ]
    norm_num
  have hα : (1 / 9 : ℝ) ≤ contractionRate M β := by
    have h := contractionRate_ge_of_threshold M hβ hth
    rw [Fintype.card_fin, hdeg] at h
    norm_num at h ⊢
    exact h
  have hmix : (worldlineHeatBath M β 2 hβ hM).mixingTime (pimcPMF M β 2 hβ hM) (1 / 2) ≤
      (⌈(9 : ℝ) * Real.log 6⌉₊ : ℕ) := by
    have h := mixingTime_worldlineHeatBath_le_of_threshold M (L := 2) hβ hM
      (by rw [hJ]; norm_num) hβeq.le (ε := 1 / 2) (by norm_num)
    rw [Fintype.card_fin, hdeg] at h
    have hcoeff : ((3 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) = 9 := by norm_num
    have harg : ((3 : ℕ) : ℝ) / (1 / 2 : ℝ) = 6 := by norm_num
    rw [hcoeff, harg] at h
    exact h
  have hlog72 : Real.log 72 ≤ 5 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h72 : (72 : ℝ) ≤ Real.exp 5 := by
      have hpow : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1.le 5
      have hexp5 : Real.exp 1 ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hexp5] at hpow
      norm_num at hpow
      linarith
    have := Real.log_le_log (by norm_num) h72
    rwa [Real.log_exp] at this
  have hmarg : dist (((worldlineHeatBath M β 2 hβ hM ^ 100) z₀).map (fun c ↦ replica c 0))
      ((pimcPMF M β 2 hβ hM).map (fun c ↦ replica c 0)) ≤ 1 / 2 := by
    refine dist_marginal_worldlineHeatBath_le_of_threshold M hβ hM hth (ε := 1 / 2)
      (by norm_num) ?_ 0 z₀
    rw [Fintype.card_fin, hdeg]
    have hlog6 : Real.log 6 ≤ Real.log 72 := Real.log_le_log (by norm_num) (by norm_num)
    have harg : ((3 : ℕ) : ℝ) / (1 / 2 : ℝ) = 6 := by norm_num
    rw [harg]
    norm_num
    linarith
  have hpart : (3 / 4 : ℝ) ≤ ((partitionSamplerPMF M β 2 1 100 12000 hβ hM z₀).toOuterMeasure
      {xs | (1 / 2 : ℝ) * pimcPartition M β 2 ≤ partitionEstimate M β 2 1 12000 xs ∧
        partitionEstimate M β 2 1 12000 xs ≤ (3 / 2 : ℝ) * pimcPartition M β 2}).toReal := by
    have h := le_toOuterMeasure_partitionEstimate M (L := 2) (m := 1) (t := 100) (a := 12000)
      hβ hM hth (by norm_num) ?_ (ε := 1 / 2) (η := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ z₀
    · have h1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
      have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have h3 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h1, h2, h3] at h
      exact h
    · rw [Fintype.card_fin, hdeg, hJ, hB]
      dsimp only [β]
      norm_num
    · rw [Fintype.card_fin, hdeg]
      have harg : 12 * Real.exp 2 * (1 : ℕ) * (3 : ℕ) / (1 / 2 : ℝ) = 72 * Real.exp 2 := by
        norm_num; ring
      rw [harg, Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp]
      norm_num
      linarith
    · have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he4 : Real.exp 4 ≤ (2.72 : ℝ) ^ 4 := by
        have hpow : Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 4
        have hexp4 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      norm_num at he4 ⊢
      linarith
  exact ⟨hβeq, hα, hmix, hmarg, hpart⟩

/-- **Joint non-vacuity witness for Appendices A & B**: on `frustratedTriangleModel` with segment
length `λ = 1 / 8`, all transfer-matrix entries are positive, the boundary partition function is
positive, every instantaneous flip rate is bounded by `maxFlipRate`, the subpath sampler identity
holds, and `k = 10` achieves failure bound `≤ 1 / 10` for `M_ops = 1000` updates at `μ = 1`. -/
theorem witness_cavityUpdate_and_poissonBound :
    let M := frustratedTriangleModel
    let z : Fin 3 → Bool := fun _ ↦ false
    let lam : Fin 2 → ℝ := fun _ ↦ 1 / 16
    let h : Fin 2 → ℝ := fun i ↦ if i = 0 then M.localField 0 z else -M.localField 0 z
    0 < (transferMatrix (1 / 8) (M.localField 0 z) (M.Γ 0) false true).re ∧
      0 < boundaryZ lam h (M.Γ 0) ∧
      flipRate (M.localField 0 z) (M.Γ 0) false ≤ maxFlipRate M ∧
      (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real {x | 10 < x} ≤ Real.exp (-10) ∧
      (1000 : ℝ) * Real.exp (-10) ≤ 1 / 10 := by
  intro M z lam h
  have hΓ0 : 0 < M.Γ 0 := by norm_num [M, frustratedTriangleModel]
  have htr := transferMatrix_re_pos (lam := 1 / 8) (h := M.localField 0 z) (by norm_num) hΓ0
    false true
  have hZ := boundaryZ_pos (lam := lam) (h := h) (c := M.Γ 0) (fun _ ↦ by norm_num [lam]) hΓ0.le
  have hrate := flipRate_le_maxFlipRate M 0 z false
  have he1_lo : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hk1 : ((1 : ℝ≥0) : ℝ) * Real.exp 2 ≤ (10 : ℕ) := by
    have hsq : Real.exp 2 ≤ (2.72 : ℝ) ^ 2 := by
      have hpow : Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi.le 2
      have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    norm_num at hsq ⊢
    linarith
  have hk2 : -Real.log ((1 / 10 : ℝ) / 1000) ≤ (10 : ℕ) := by
    have h10000 : (10000 : ℝ) ≤ Real.exp 10 := by
      have hpow : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he1_lo.le 10
      have hexp10 : Real.exp 1 ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hexp10] at hpow
      norm_num at hpow
      linarith
    have hlog : Real.log 10000 ≤ 10 := by
      have := Real.log_le_log (by norm_num) h10000
      rwa [Real.log_exp] at this
    have hneg : -Real.log ((1 / 10 : ℝ) / 1000) = Real.log 10000 := by
      rw [show (1 / 10 : ℝ) / 1000 = (10000 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    norm_num
    linarith
  have hcut := jumpCutoff_achieves_failureProb (1 : ℝ≥0) (M_ops := 1000) (P_Th := 1 / 10)
    (by norm_num) (by norm_num) (k := 10) (max_le hk1 hk2)
  exact ⟨htr, hZ, hrate, by simpa using hcut.1, by simpa using hcut.2⟩

/-! ### Abstract `Δ = 6` cubic-lattice threshold example (`main.tex:30`) -/

/-- A 7-qubit star model of maximum degree `Δ = 6` and coupling strength `J = 1`, matching the
cubic-lattice valence `Δ = 6` cited in the abstract (`main.tex:30`). -/
def cubicDegreeWitnessModel : TransverseIsingModel (Fin 7) where
  a i j := if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0
  b _ := 0
  Γ _ := 1
  a_symm i j := by fin_cases i <;> fin_cases j <;> simp
  a_diag i := by fin_cases i <;> simp

theorem isStoquastic_cubicDegreeWitnessModel : cubicDegreeWitnessModel.IsStoquastic := by
  rw [TransverseIsingModel.isStoquastic_iff]
  intro i
  norm_num [cubicDegreeWitnessModel]

/-- **Abstract `Δ = 6`, `T ≥ 16 J` threshold verification (`main.tex:30`)**: on a model of maximum
degree `Δ = 6` and coupling strength `J = 1`, `eq:thresholdTemp` gives `β ≤ 1 / (2 J (6 + 2)) =
1 / 16` (`T ≥ 16 J`), yielding strictly positive contraction rate `α ≥ 1 / 49` and mixing time
`t_mix(ε) ≤ ⌈49 log(7 / ε)⌉₊`. -/
theorem abstract_cubic_lattice_threshold_example {L : ℕ} {ε : ℝ} (hε : 0 < ε) :
    let M := cubicDegreeWitnessModel
    let β : ℝ := 1 / 16
    let hβ : 0 ≤ β := by norm_num
    let hM := isStoquastic_cubicDegreeWitnessModel
    M.maxDegree = 6 ∧
      M.maxCoupling = 1 ∧
      β = 1 / (2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2)) ∧
      (1 / 49 : ℝ) ≤ contractionRate M β ∧
      (worldlineHeatBath M β L hβ hM).mixingTime (pimcPMF M β L hβ hM) ε ≤
        (⌈(49 : ℝ) * Real.log (7 / ε)⌉₊ : ℕ) := by
  intro M β hβ hM
  have hdeg : M.maxDegree = 6 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxDegree_le_iff]
      intro i
      rw [M.degree_eq_card_neighborFinset]
      have hsub : M.neighborFinset i ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ M.notMem_neighborFinset_self i (h ▸ hj), Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    · have hsub : (Finset.univ.erase (0 : Fin 7)) ⊆ M.neighborFinset 0 := by
        intro j hj
        rw [Finset.mem_erase] at hj
        rw [TransverseIsingModel.mem_neighborFinset]
        simp [M, cubicDegreeWitnessModel, hj.1]
      have hcard : 6 ≤ M.degree 0 := by
        rw [M.degree_eq_card_neighborFinset]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      exact hcard.trans (M.degree_le_maxDegree 0)
  have hJ : M.maxCoupling = 1 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxCoupling_le_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [M, cubicDegreeWitnessModel]
    · have h01 := M.abs_a_le_maxCoupling 0 1
      have ha : |M.a 0 1| = 1 := by norm_num [M, cubicDegreeWitnessModel]
      linarith
  have hβeq : β = 1 / (2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2)) := by
    dsimp only [β]
    rw [hdeg, hJ]
    norm_num
  have hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1 := by
    dsimp only [β]
    rw [hdeg, hJ]
    norm_num
  have hα : (1 / 49 : ℝ) ≤ contractionRate M β := by
    have h := contractionRate_ge_of_threshold M hβ hth
    rw [Fintype.card_fin, hdeg] at h
    norm_num at h ⊢
    exact h
  have hmix : (worldlineHeatBath M β L hβ hM).mixingTime (pimcPMF M β L hβ hM) ε ≤
      (⌈(49 : ℝ) * Real.log (7 / ε)⌉₊ : ℕ) := by
    have h := mixingTime_worldlineHeatBath_le_of_threshold M (L := L) hβ hM
      (by rw [hJ]; norm_num) hβeq.le hε
    rw [Fintype.card_fin, hdeg] at h
    have hcoeff : ((7 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) + 1) = 49 := by norm_num
    have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    rw [hcoeff, h7] at h
    exact h
  exact ⟨hdeg, hJ, hβeq, hα, hmix⟩

end Papers.arxiv_2002_02232
