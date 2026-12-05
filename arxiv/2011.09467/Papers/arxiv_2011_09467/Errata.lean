module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2011_09467.MainTheorem

/-!
# Source Discrepancy Counterexamples (`arXiv:2011.09467v4`)

This module provides compiling Lean 4 counterexamples on genuine carriers for the two minor
index/boundary discrepancies in Section 7 of `Hwang_counter_to_arXiv_V12.tex`
(`arXiv:2011.09467v4`), documented in `README.md` (`## Formalization Notes`).

## Main declarations

- `sigmaOddBounce`: the irrational real `[0; 1, 3, 1, 5, 1, 7, …] ∈ (0, 1)`, which satisfies all
  standing assumptions and literal hypotheses (a) and (b) of Theorem 7.1
  along `n_m = 3 (2m - 1) + 1` (`m ≥ 1`), yet has `a_{n_m + 1} = 1` for all `m ≥ 1` (and indeed
  `a_{n + 1} = 1` for every even `n : ℕ`) so that `shadowHorizon sigmaOddBounce n_m Q ≤
  convDen sigmaOddBounce n_m` rather than diverging.
- `sigmaOddBounce_satisfies_literal_thm_main_hypotheses`,
  `cfPartQuotNat_sigmaOddBounce_succ_eq_one_of_even`, `cfPartQuotNat_sigmaOddBounce_succ_eq_one`:
  verification of both properties for `sigmaOddBounce`.
- `not_rotObs_zero_eq_of_mem_Ico_convergent`, `not_counterSum_eq_of_mem_Ico_convergent`,
  `exists_mem_Ico_convergent_inter`, `exists_mem_omegaSet_sigmaFixed_mem_Ico_convergent_two`:
  explicit counterexamples showing that `[σ_{n_m}, σ) ∩ Ω(σ)` is nonempty (positive measure) and
  that whenever `x₀ ∈ [σ_{n_m}, σ)`, `rotObs σ σ x₀ 0 ≠ rotObs (σ.convergent n_m)
  (σ.convergent n_m) x₀ 0` and `counterSum σ σ x₀ 1 ≠ counterSum (σ.convergent n_m)
  (σ.convergent n_m) x₀ 1`, contrary to Eq. (48) and Eq. (50).

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`):
  - Theorem 7.1 (line 785) vs. Eq. (39) (line 863) and Eq. (51) (line 981): `sigmaOddBounce`,
    `sigmaOddBounce_satisfies_literal_thm_main_hypotheses`,
    `cfPartQuotNat_sigmaOddBounce_succ_eq_one_of_even`, `cfPartQuotNat_sigmaOddBounce_succ_eq_one`.
  - Proof of Theorem 7.1 (Eq. (48), line 962; Eq. (50), line 975):
    `not_rotObs_zero_eq_of_mem_Ico_convergent`, `not_counterSum_eq_of_mem_Ico_convergent`,
    `exists_mem_Ico_convergent_inter`, `exists_mem_omegaSet_sigmaFixed_mem_Ico_convergent_two`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open MeasureTheory Dynamics PaperLib.Dynamics

/-! ### Discrepancy 1: Theorem 7.1(a) Unboundedness of `a_{n_m}` vs. `a_{n_m + 1}` -/

/-- Alternating odd sequence `1, 3, 1, 5, 1, 7, …` used to construct `sigmaOddBounce`. -/
def oddBounceSeq (k : ℕ) : ℕ :=
  if Even k then 1 else k + 2

private lemma oddBounceSeq_pos (k : ℕ) : 1 ≤ oddBounceSeq k := by
  unfold oddBounceSeq
  split_ifs <;> omega

private lemma oddBounceSeq_odd (k : ℕ) : Odd (oddBounceSeq k) := by
  unfold oddBounceSeq
  split_ifs with hev
  · exact ⟨0, by omega⟩
  · rcases Nat.not_even_iff_odd.mp hev with ⟨r, rfl⟩
    exact ⟨r + 1, by omega⟩

/-- Irrational parameter `σ = [0; 1, 3, 1, 5, 1, 7, …] ∈ (0, 1)` whose partial quotients are
`a_{2k+1} = 1` and `a_{2k+2} = 2k + 3`. -/
noncomputable def sigmaOddBounce : ℝ :=
  cfReal oddBounceSeq

/-- `sigmaOddBounce` lies in `(0, 1)`, is irrational, and along `n_m = 3 (2m - 1) + 1` (`m ≥ 1`)
satisfies `Even n_m`, unboundedness of `a_{n_m}`, and odd parity of both `p_{n_m}` and `q_{n_m}`. -/
theorem sigmaOddBounce_satisfies_literal_thm_main_hypotheses :
    Irrational sigmaOddBounce ∧ sigmaOddBounce ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        Even (3 * (2 * m - 1) + 1) ∧
          Odd (convNum sigmaOddBounce (3 * (2 * m - 1) + 1)).natAbs ∧
          Odd (convDen sigmaOddBounce (3 * (2 * m - 1) + 1))) ∧
      (∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ B < cfPartQuotNat sigmaOddBounce (3 * (2 * m - 1) + 1)) := by
  have hall_odd : ∀ k : ℕ, Odd (cfPartQuotNat sigmaOddBounce (k + 1)) := by
    intro k
    rw [sigmaOddBounce, cfPartQuotNat_cfReal_succ oddBounceSeq_pos k]
    exact oddBounceSeq_odd k
  refine ⟨irrational_cfReal oddBounceSeq_pos, cfReal_mem_Ioo oddBounceSeq_pos, ?_, ?_⟩
  · intro m hm
    obtain ⟨heven, _, hp, hq⟩ :=
      odd_conv_subseq_of_forall_odd (irrational_cfReal oddBounceSeq_pos)
        (cfReal_mem_Ioo oddBounceSeq_pos) hall_odd hm
    exact ⟨heven, hp, hq⟩
  · intro B
    refine ⟨B + 1, by omega, ?_⟩
    have hidx : 3 * (2 * (B + 1) - 1) + 1 = (6 * B + 3) + 1 := by omega
    rw [hidx, sigmaOddBounce, cfPartQuotNat_cfReal_succ oddBounceSeq_pos (6 * B + 3)]
    have hnot_even : ¬ Even (6 * B + 3) := by rw [Nat.even_iff]; omega
    simp [oddBounceSeq, hnot_even]
    omega

/-- For every even index `n : ℕ`, the shifted partial quotient `a_{n + 1}` of `sigmaOddBounce`
equals `1`, so `⌊a_{n + 1} / Q⌋ ≤ 1` along any even subsequence. -/
theorem cfPartQuotNat_sigmaOddBounce_succ_eq_one_of_even {n : ℕ} (hn : Even n) :
    cfPartQuotNat sigmaOddBounce (n + 1) = 1 := by
  rw [sigmaOddBounce, cfPartQuotNat_cfReal_succ oddBounceSeq_pos]
  simp [oddBounceSeq, hn]

/-- Along the same subsequence `n_m = 3 (2m - 1) + 1` (`m ≥ 1`), every shifted partial quotient
`a_{n_m + 1}` equals `1`, so `⌊a_{n_m + 1} / Q⌋ ≤ 1` fails to diverge as `m → ∞`. -/
theorem cfPartQuotNat_sigmaOddBounce_succ_eq_one {m : ℕ} (hm : 1 ≤ m) :
    cfPartQuotNat sigmaOddBounce ((3 * (2 * m - 1) + 1) + 1) = 1 :=
  cfPartQuotNat_sigmaOddBounce_succ_eq_one_of_even (by rw [Nat.even_iff]; omega)

/-! ### Discrepancy 2: Boundary-Gap Observable & Counter Shift on `[σ_n, σ)` -/

/-- Counterexample to Eq. (48) (`f_0^{(σ_n, σ_n)} = f_0^{(σ, σ)}`): whenever `σ_n ≤ x₀ < σ`,
the `0`-th observables have opposite signs (`1` vs. `-1`). -/
theorem not_rotObs_zero_eq_of_mem_Ico_convergent {σ x₀ : ℝ} (n : ℕ)
    (hx₀_lo : (σ.convergent n : ℝ) ≤ x₀) (hx₀_hi : x₀ < σ) :
    rotObs σ σ x₀ 0 ≠ rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 := by
  have h1 : rotObs σ σ x₀ 0 = 1 := (rotObs_eq_one_iff σ σ x₀ 0).mpr hx₀_hi
  have h2 : rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 = -1 :=
    (rotObs_eq_neg_one_iff (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0).mpr hx₀_lo
  rw [h1, h2]
  decide

/-- Counterexample to Eq. (50) (`S_j^{(σ, σ)} = S_j^{(σ_n, σ_n)}`): whenever
`σ_n ≤ x₀ < σ`, `S_1^{(σ, σ)} = 2` while `S_1^{(σ_n, σ_n)} = -1`. -/
theorem not_counterSum_eq_of_mem_Ico_convergent {σ x₀ : ℝ} (n : ℕ)
    (hx₀_lo : (σ.convergent n : ℝ) ≤ x₀) (hx₀_hi : x₀ < σ) :
    counterSum σ σ x₀ 1 ≠ counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 1 := by
  have h1 : rotObs σ σ x₀ 0 = 1 := (rotObs_eq_one_iff σ σ x₀ 0).mpr hx₀_hi
  have h2 : rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 = -1 :=
    (rotObs_eq_neg_one_iff (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0).mpr hx₀_lo
  simp [counterSum_succ, counterSum_zero, counterInc_def, rotObsProd_zero, h1, h2]

/-- For every irrational `σ ∈ (0, 1)`, even `n : ℕ`, and full-measure measurable set
`Ω ⊆ [0, 1)`, the boundary gap `[σ_n, σ) ∩ Ω` is nonempty. -/
theorem exists_mem_Ico_convergent_inter {σ : ℝ} (hσ : Irrational σ) (hσ01 : σ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : Even n) {Ω : Set ℝ} (hΩ_sub : Ω ⊆ Set.Ico (0 : ℝ) 1)
    (hΩ_meas : MeasurableSet Ω) (hΩ_vol : MeasureTheory.volume Ω = 1) :
    ∃ x₀ ∈ Ω, (σ.convergent n : ℝ) ≤ x₀ ∧ x₀ < σ := by
  have hlt : (σ.convergent n : ℝ) < σ := by
    rcases hn with ⟨k, rfl⟩
    simpa [two_mul] using convergent_two_mul_lt_self hσ k
  have h0_le : (0 : ℝ) ≤ (σ.convergent n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n]
    exact div_nonneg (by exact_mod_cast convNum_nonneg_of_mem_Ioo hσ hσ01 n)
      (Nat.cast_nonneg _)
  have hI_sub : Set.Ico (σ.convergent n : ℝ) σ ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨h0_le.trans hx.1, hx.2.trans hσ01.2⟩
  have hI_pos : 0 < MeasureTheory.volume (Set.Ico (σ.convergent n : ℝ) σ) := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hcomp_zero : MeasureTheory.volume (Set.Ico (0 : ℝ) 1 \ Ω) = 0 := by
    rw [measure_sdiff hΩ_sub hΩ_meas.nullMeasurableSet (by rw [hΩ_vol]; simp),
      Real.volume_Ico, hΩ_vol]
    norm_num
  by_contra hnone
  push Not at hnone
  have hsub_comp : Set.Ico (σ.convergent n : ℝ) σ ⊆ Set.Ico (0 : ℝ) 1 \ Ω := fun x hx ↦
    ⟨hI_sub hx, fun hxΩ ↦ hx.2.not_ge (hnone x hxΩ hx.1)⟩
  have hzero := measure_mono_null hsub_comp hcomp_zero
  exact hI_pos.ne' hzero

/-- Concrete intended-domain witness inside `Ω(sigmaFixed) ∩ [σ_2, sigmaFixed)` demonstrating
that the boundary-gap sign flip occurs on `Ω(sigmaFixed)` itself and jointly inhabits the
hypotheses of Theorem 7.1. -/
theorem exists_mem_omegaSet_sigmaFixed_mem_Ico_convergent_two :
    ∃ x₀ ∈ omegaSet (fun m ↦ convDen sigmaFixed (4 * m + 2)),
      (sigmaFixed.convergent 2 : ℝ) ≤ x₀ ∧ x₀ < sigmaFixed ∧
        rotObs sigmaFixed sigmaFixed x₀ 0 ≠
          rotObs (sigmaFixed.convergent 2 : ℝ) (sigmaFixed.convergent 2 : ℝ) x₀ 0 ∧
        counterSum sigmaFixed sigmaFixed x₀ 1 ≠
          counterSum (sigmaFixed.convergent 2 : ℝ) (sigmaFixed.convergent 2 : ℝ) x₀ 1 := by
  obtain ⟨x₀, hx₀, hlo, hhi⟩ := exists_mem_Ico_convergent_inter irrational_sigmaFixed
    sigmaFixed_mem_Ioo (n := 2) ⟨1, by omega⟩ (omegaSet_subset_Ico _)
    (measurableSet_omegaSet _) volume_omegaSet_sigmaFixed_eq_one
  exact ⟨x₀, hx₀, hlo, hhi, not_rotObs_zero_eq_of_mem_Ico_convergent 2 hlo hhi,
    not_counterSum_eq_of_mem_Ico_convergent 2 hlo hhi⟩

end Papers.arxiv_2011_09467
