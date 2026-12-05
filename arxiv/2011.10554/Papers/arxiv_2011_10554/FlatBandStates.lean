module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2011_10554.LatticeModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decoupled Loop States and Hybridized Localized Flat-Band Eigenstates

This module formalizes the single-particle flat-band eigenstates and critical chemical potentials
of Section II (`Eqs. (6)–(8)`) and Section III.B (`Theorem 1`) of `arXiv:2011.10554v4`:

* Decoupled honeycomb `p`-orbital loop states `lowerLoopState` (`|\psi^{-(p)}_{R,\sigma}⟩`) and
  `upperLoopState` (`|\psi^{+(p)}_{R,\sigma}⟩`) with flat-band energies
  `E_{p,\pm} = \pm (3 / 2) t_p - \mu_p`, and destructive interference of `upperLoopState` under
  inter-layer hopping `H_K^{fp}`.
* Hybridized localized flat-band wavefunctions `localizedWavefn`, creation and annihilation
  operators `localizedCreate` and `localizedAnnihilate`, critical chemical potential `muFCrit`
  (`\mu_f^c`) and its particle-hole counterpart `muFCritPh` (`\mu_f^{(ph),c}`), and exact
  eigenstate theorems.

## Main declarations

* `Papers.arxiv_2011_10554.lowerLoopWavefn`, `Papers.arxiv_2011_10554.upperLoopWavefn`:
  normalized honeycomb plaquette loop wavefunctions.
* `Papers.arxiv_2011_10554.localizedWavefn`, `Papers.arxiv_2011_10554.localizedCreate`,
  `Papers.arxiv_2011_10554.localizedAnnihilate`, `Papers.arxiv_2011_10554.localizedState`:
  hybridized localized flat-band operators and states.
* `Papers.arxiv_2011_10554.muFCrit`, `Papers.arxiv_2011_10554.muFCritPh`,
  `Papers.arxiv_2011_10554.flatBandEnergy`, `Papers.arxiv_2011_10554.phFlatBandEnergy`:
  critical `f`-orbital chemical potentials and flat-band energies.
* `Papers.arxiv_2011_10554.kineticHam_localizedState_at_muFCrit`,
  `Papers.arxiv_2011_10554.phSingleParticle_localizedState`: exact flat-band eigenstates.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section II (`Eqs. (6)–(8)`, lines 227–256) and
  Section III.B (`Eq. (10)` and `Theorem 1`, lines 315–344), formalized under standard Lean axioms.

## Implementation notes

* Uses `1 / √6` normalization in `lowerLoopWavefn`, non-doubled `kineticF`, and `- J / 2` in
  `muFCritPh` (see `README.md#formalization-notes` and `LowerSpinExample.lean`).
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

@[expose] public section

/-! ### Single-Particle Vacuum Action Helpers -/

section SingleParticleHelpers

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma annihilateOp_vacuum_orbital (m : OrbitalSite L₁ L₂) (σ : Spin) :
    annihilateOp m σ (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 := by
  convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m σ using 2
  ext s
  simp [vacuumState_apply]

private lemma annihilateOp_createOp_vacuum (m₁ m₂ : OrbitalSite L₁ L₂) (σ₁ σ₂ : Spin) :
    annihilateOp m₁ σ₁ (createOp m₂ σ₂ (vacuumState : FockSpace (OrbitalSite L₁ L₂))) =
      if m₂ = m₁ ∧ σ₂ = σ₁ then vacuumState else 0 := by
  have h := LinearMap.congr_fun (createOp_mul_annihilateOp_add_swap m₂ m₁ σ₂ σ₁)
    (vacuumState : FockSpace (OrbitalSite L₁ L₂))
  simp only [LinearMap.add_apply, mul_apply_eq_comp, annihilateOp_vacuum_orbital, map_zero,
    zero_add, Prod.mk.injEq] at h
  rw [h]
  split_ifs <;> simp

private lemma pProjAnnihilate_pProjCreate_vacuum (r₁ r₂ : PSite L₁ L₂) (d₁ d₂ : ℝ × ℝ)
    (σ₁ σ₂ : Spin) :
    pProjAnnihilate r₁ d₁ σ₁ (pProjCreate r₂ d₂ σ₂ vacuumState) =
      if r₂ = r₁ ∧ σ₂ = σ₁ then
        ((d₁.1 * d₂.1 + d₁.2 * d₂.2 : ℝ) : ℂ) • vacuumState
      else 0 := by
  simp only [pProjAnnihilate_def, pProjCreate_def, pAnnihilate_def, pCreate_def,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    annihilateOp_createOp_vacuum, OrbitalSite.pSite.injEq]
  by_cases hr : r₂ = r₁ <;> by_cases hσ : σ₂ = σ₁
  · subst hr; subst hσ
    simp only [true_and, and_true, reduceCtorEq, ↓reduceIte, smul_zero, add_zero, zero_add,
      smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · simp [hr, hσ]
  · simp [hr, hσ]
  · simp [hr, hσ]

private lemma pProjAnnihilate_fCreate_vacuum (r : PSite L₁ L₂) (d : ℝ × ℝ)
    (R : FCell L₁ L₂) (σ₁ σ₂ : Spin) :
    pProjAnnihilate r d σ₁ (fCreate R σ₂ vacuumState) = 0 := by
  simp [pProjAnnihilate_def, pAnnihilate_def, fCreate_def, annihilateOp_createOp_vacuum]

private lemma fAnnihilate_pProjCreate_vacuum (R : FCell L₁ L₂) (r : PSite L₁ L₂) (d : ℝ × ℝ)
    (σ₁ σ₂ : Spin) :
    fAnnihilate R σ₁ (pProjCreate r d σ₂ vacuumState) = 0 := by
  simp [fAnnihilate_def, pProjCreate_def, pCreate_def, annihilateOp_createOp_vacuum]

private lemma fAnnihilate_fCreate_vacuum (R₁ R₂ : FCell L₁ L₂) (σ₁ σ₂ : Spin) :
    fAnnihilate R₁ σ₁ (fCreate R₂ σ₂ vacuumState) =
      if R₂ = R₁ ∧ σ₂ = σ₁ then vacuumState else 0 := by
  simp [fAnnihilate_def, fCreate_def, annihilateOp_createOp_vacuum]

private lemma totalNumP_pProjCreate_vacuum (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    totalNumP (pProjCreate r d σ vacuumState) = pProjCreate r d σ vacuumState := by
  have hp : ∀ o : POrbital, totalNumP (pCreate r o σ vacuumState) = pCreate r o σ vacuumState := by
    intro o
    simp only [totalNumP_def, pNumOp_def, numOp_def, pCreate_def, LinearMap.sum_apply,
      mul_apply_eq_comp, annihilateOp_createOp_vacuum, OrbitalSite.pSite.injEq]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single o]
      · rw [Finset.sum_eq_single σ]
        · simp
        · intro σ' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ σ) h
      · intro o' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ o) h
    · intro r' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  simp only [pProjCreate_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    hp .px, hp .py]

private lemma totalNumF_pProjCreate_vacuum (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    totalNumF (pProjCreate r d σ vacuumState) = 0 := by
  simp [totalNumF_def, fNumOp_def, numOp_def, pProjCreate_def, pCreate_def,
    annihilateOp_createOp_vacuum]

private lemma totalNumP_fCreate_vacuum (R : FCell L₁ L₂) (σ : Spin) :
    totalNumP (fCreate R σ vacuumState) = 0 := by
  simp [totalNumP_def, pNumOp_def, numOp_def, fCreate_def, annihilateOp_createOp_vacuum]

private lemma totalNumF_fCreate_vacuum (R : FCell L₁ L₂) (σ : Spin) :
    totalNumF (fCreate R σ vacuumState) = fCreate R σ vacuumState := by
  simp only [totalNumF_def, fNumOp_def, numOp_def, fCreate_def, LinearMap.sum_apply,
    mul_apply_eq_comp, annihilateOp_createOp_vacuum, OrbitalSite.fSite.injEq]
  rw [Finset.sum_eq_single R]
  · rw [Finset.sum_eq_single σ]
    · simp
    · intro σ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro R' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ R) h

private lemma chemPotHam_pProjCreate_vacuum (μ_p μ_f : ℝ) (r : PSite L₁ L₂) (d : ℝ × ℝ)
    (σ : Spin) :
    chemPotHam μ_p μ_f (pProjCreate r d σ vacuumState) =
      (-(μ_p : ℂ)) • pProjCreate r d σ vacuumState := by
  simp [chemPotHam_def, totalNumP_pProjCreate_vacuum, totalNumF_pProjCreate_vacuum]

private lemma chemPotHam_fCreate_vacuum (μ_p μ_f : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    chemPotHam μ_p μ_f (fCreate R σ vacuumState) =
      (-(μ_f : ℂ)) • fCreate R σ vacuumState := by
  simp [chemPotHam_def, totalNumP_fCreate_vacuum, totalNumF_fCreate_vacuum]

private lemma kineticF_pProjCreate_vacuum (t_f : ℝ) (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    kineticF t_f (pProjCreate r d σ vacuumState) = 0 := by
  simp [kineticF_def, fAnnihilate_pProjCreate_vacuum]

private lemma kineticF_fCreate_vacuum (t_f : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticF t_f (fCreate R σ vacuumState) =
      (t_f : ℂ) • ∑ j : Fin 6, fCreate (fNeighbor R j) σ vacuumState := by
  simp only [kineticF_def, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    fAnnihilate_fCreate_vacuum]
  congr 1
  rw [Finset.sum_eq_single R]
  · rw [Finset.sum_eq_single σ]
    · simp
    · intro σ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro R' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ R) h

private lemma kineticP_fCreate_vacuum (t_p : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticP t_p (fCreate R σ vacuumState) = 0 := by
  simp [kineticP_def, pProjAnnihilate_fCreate_vacuum]

private lemma kineticP_pProjCreate_A (t_p : ℝ) (R : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    kineticP t_p (pProjCreate (.A, R) d σ vacuumState) =
      (t_p : ℂ) • ∑ j : Fin 3,
        (((vVec j).1 * d.1 + (vVec j).2 * d.2 : ℝ) : ℂ) •
          pProjCreate (honeycombNeighbor R j) (vVec j) σ vacuumState := by
  have hB : ∀ (R' : FCell L₁ L₂) (j : Fin 3), (.A, R) ≠ honeycombNeighbor R' j := by
    intro R' j; fin_cases j <;> simp
  simp only [kineticP_def, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    mul_apply_eq_comp, pProjAnnihilate_pProjCreate_vacuum, hB, false_and, ↓reduceIte, map_zero,
    add_zero, Prod.mk.injEq, true_and]
  congr 1
  rw [Finset.sum_eq_single R]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · simp
    · intro σ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro R' _ hne
    refine Finset.sum_eq_zero fun σ' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ R) h

private lemma kineticP_pProjCreate_B (t_p : ℝ) (R : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    kineticP t_p (pProjCreate (.B, R) d σ vacuumState) =
      (t_p : ℂ) • (
        (((vVec 0).1 * d.1 + (vVec 0).2 * d.2 : ℝ) : ℂ) •
          pProjCreate (.A, (R.1 - 1, R.2 + 1)) (vVec 0) σ vacuumState +
        (((vVec 1).1 * d.1 + (vVec 1).2 * d.2 : ℝ) : ℂ) •
          pProjCreate (.A, R) (vVec 1) σ vacuumState +
        (((vVec 2).1 * d.1 + (vVec 2).2 * d.2 : ℝ) : ℂ) •
          pProjCreate (.A, (R.1, R.2 + 1)) (vVec 2) σ vacuumState) := by
  simp only [kineticP_def, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    mul_apply_eq_comp, pProjAnnihilate_pProjCreate_vacuum, Prod.mk.injEq, reduceCtorEq, false_and,
    ↓reduceIte, map_zero, zero_add]
  congr 1
  have hswap : ∀ R' : FCell L₁ L₂,
      (∑ σ' : Spin, ∑ j : Fin 3,
        pProjCreate (.A, R') (vVec j) σ'
          (if (.B, R) = honeycombNeighbor R' j ∧ σ = σ' then
            (((vVec j).1 * d.1 + (vVec j).2 * d.2 : ℝ) : ℂ) • vacuumState
          else 0)) =
      ∑ j : Fin 3,
        if (.B, R) = honeycombNeighbor R' j then
          (((vVec j).1 * d.1 + (vVec j).2 * d.2 : ℝ) : ℂ) •
            pProjCreate (.A, R') (vVec j) σ vacuumState
        else 0 := by
    intro R'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · by_cases heq : (.B, R) = honeycombNeighbor R' j <;> simp [heq]
    · intro σ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [Finset.sum_congr rfl fun R' _ ↦ hswap R']
  rw [Finset.sum_comm, Fin.sum_univ_three]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single (R.1 - 1, R.2 + 1)]
      · simp
      · intro R' _ hne
        simp only [honeycombNeighbor_zero, Prod.ext_iff, true_and, ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exfalso
        apply hne
        ext <;> [linear_combination -h1; linear_combination -h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single R]
      · simp
      · intro R' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ R) h
  · rw [Finset.sum_eq_single (R.1, R.2 + 1)]
    · simp
    · intro R' _ hne
      simp only [honeycombNeighbor_two, Prod.ext_iff, true_and, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exfalso
      apply hne
      ext <;> [exact h1.symm; linear_combination -h2]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma kineticFP_pProjCreate_A (t_fp : ℝ) (R : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    kineticFP t_fp (pProjCreate (.A, R) d σ vacuumState) =
      (t_fp : ℂ) • (
        (((uPerpVec 0).1 * d.1 + (uPerpVec 0).2 * d.2 : ℝ) : ℂ) • fCreate R σ vacuumState +
        (((uPerpVec 2).1 * d.1 + (uPerpVec 2).2 * d.2 : ℝ) : ℂ) •
          fCreate (R.1 + 1, R.2 - 1) σ vacuumState +
        (((uPerpVec 4).1 * d.1 + (uPerpVec 4).2 * d.2 : ℝ) : ℂ) •
          fCreate (R.1 + 1, R.2) σ vacuumState) := by
  rw [kineticFP_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    mul_apply_eq_comp, pProjAnnihilate_pProjCreate_vacuum, fAnnihilate_pProjCreate_vacuum,
    map_zero, add_zero]
  congr 1
  have hspin : ∀ R' : FCell L₁ L₂,
      (∑ σ' : Spin, ∑ i : Fin 6,
        ((-1 : ℂ) ^ i.val) • fCreate R' σ'
          (if (.A, R) = hexVertex R' i ∧ σ = σ' then
            (((uPerpVec i).1 * d.1 + (uPerpVec i).2 * d.2 : ℝ) : ℂ) • vacuumState
          else 0)) =
      ∑ i : Fin 6,
        if (.A, R) = hexVertex R' i then
          ((-1 : ℂ) ^ i.val) •
            ((((uPerpVec i).1 * d.1 + (uPerpVec i).2 * d.2 : ℝ) : ℂ) • fCreate R' σ vacuumState)
        else 0 := by
    intro R'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · by_cases heq : (.A, R) = hexVertex R' i <;> simp [heq]
    · intro σ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [Finset.sum_congr rfl fun R' _ ↦ hspin R']
  rw [Finset.sum_comm, Fin.sum_univ_six]
  have h1 : (∑ x : FCell L₁ L₂, if (.A, R) = hexVertex x 1 then
      ((-1 : ℂ) ^ (1 : Fin 6).val) • ((((uPerpVec 1).1 * d.1 + (uPerpVec 1).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) = 0 := by simp
  have h3 : (∑ x : FCell L₁ L₂, if (.A, R) = hexVertex x 3 then
      ((-1 : ℂ) ^ (3 : Fin 6).val) • ((((uPerpVec 3).1 * d.1 + (uPerpVec 3).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) = 0 := by simp
  have h5 : (∑ x : FCell L₁ L₂, if (.A, R) = hexVertex x 5 then
      ((-1 : ℂ) ^ (5 : Fin 6).val) • ((((uPerpVec 5).1 * d.1 + (uPerpVec 5).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) = 0 := by simp
  have h0 : (∑ x : FCell L₁ L₂, if (.A, R) = hexVertex x 0 then
      ((-1 : ℂ) ^ (0 : Fin 6).val) • ((((uPerpVec 0).1 * d.1 + (uPerpVec 0).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) =
      (((uPerpVec 0).1 * d.1 + (uPerpVec 0).2 * d.2 : ℝ) : ℂ) • fCreate R σ vacuumState := by
    rw [Finset.sum_eq_single R]
    · simp
    · intro R' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ R) h
  have h2 : (∑ x : FCell L₁ L₂, if (.A, R) = hexVertex x 2 then
      ((-1 : ℂ) ^ (2 : Fin 6).val) • ((((uPerpVec 2).1 * d.1 + (uPerpVec 2).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) =
      (((uPerpVec 2).1 * d.1 + (uPerpVec 2).2 * d.2 : ℝ) : ℂ) •
        fCreate (R.1 + 1, R.2 - 1) σ vacuumState := by
    rw [Finset.sum_eq_single (R.1 + 1, R.2 - 1)]
    · simp
    · intro R' _ hne
      simp only [hexVertex_two, Prod.ext_iff, true_and, ite_eq_right_iff]
      rintro ⟨hx, hy⟩
      exfalso
      apply hne
      ext <;> [linear_combination -hx; linear_combination -hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ x : FCell L₁ L₂, if (.A, R) = hexVertex x 4 then
      ((-1 : ℂ) ^ (4 : Fin 6).val) • ((((uPerpVec 4).1 * d.1 + (uPerpVec 4).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) =
      (((uPerpVec 4).1 * d.1 + (uPerpVec 4).2 * d.2 : ℝ) : ℂ) •
        fCreate (R.1 + 1, R.2) σ vacuumState := by
    rw [Finset.sum_eq_single (R.1 + 1, R.2)]
    · simp
      norm_num
    · intro R' _ hne
      simp only [hexVertex_four, Prod.ext_iff, true_and, ite_eq_right_iff]
      rintro ⟨hx, hy⟩
      exfalso
      apply hne
      ext <;> [linear_combination -hx; exact hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2, h3, h4, h5]
  abel

private lemma kineticFP_pProjCreate_B (t_fp : ℝ) (R : FCell L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    kineticFP t_fp (pProjCreate (.B, R) d σ vacuumState) =
      -(t_fp : ℂ) • (
        (((uPerpVec 1).1 * d.1 + (uPerpVec 1).2 * d.2 : ℝ) : ℂ) • fCreate R σ vacuumState +
        (((uPerpVec 3).1 * d.1 + (uPerpVec 3).2 * d.2 : ℝ) : ℂ) •
          fCreate (R.1 + 1, R.2) σ vacuumState +
        (((uPerpVec 5).1 * d.1 + (uPerpVec 5).2 * d.2 : ℝ) : ℂ) •
          fCreate (R.1, R.2 + 1) σ vacuumState) := by
  rw [kineticFP_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    mul_apply_eq_comp, pProjAnnihilate_pProjCreate_vacuum, fAnnihilate_pProjCreate_vacuum,
    map_zero, add_zero, neg_smul]
  rw [← smul_neg]
  congr 1
  have hspin : ∀ R' : FCell L₁ L₂,
      (∑ σ' : Spin, ∑ i : Fin 6,
        ((-1 : ℂ) ^ i.val) • fCreate R' σ'
          (if (.B, R) = hexVertex R' i ∧ σ = σ' then
            (((uPerpVec i).1 * d.1 + (uPerpVec i).2 * d.2 : ℝ) : ℂ) • vacuumState
          else 0)) =
      ∑ i : Fin 6,
        if (.B, R) = hexVertex R' i then
          ((-1 : ℂ) ^ i.val) •
            ((((uPerpVec i).1 * d.1 + (uPerpVec i).2 * d.2 : ℝ) : ℂ) • fCreate R' σ vacuumState)
        else 0 := by
    intro R'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · by_cases heq : (.B, R) = hexVertex R' i <;> simp [heq]
    · intro σ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [Finset.sum_congr rfl fun R' _ ↦ hspin R']
  rw [Finset.sum_comm, Fin.sum_univ_six]
  have h0 : (∑ x : FCell L₁ L₂, if (.B, R) = hexVertex x 0 then
      ((-1 : ℂ) ^ (0 : Fin 6).val) • ((((uPerpVec 0).1 * d.1 + (uPerpVec 0).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) = 0 := by simp
  have h2 : (∑ x : FCell L₁ L₂, if (.B, R) = hexVertex x 2 then
      ((-1 : ℂ) ^ (2 : Fin 6).val) • ((((uPerpVec 2).1 * d.1 + (uPerpVec 2).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) = 0 := by simp
  have h4 : (∑ x : FCell L₁ L₂, if (.B, R) = hexVertex x 4 then
      ((-1 : ℂ) ^ (4 : Fin 6).val) • ((((uPerpVec 4).1 * d.1 + (uPerpVec 4).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) = 0 := by simp
  have h1 : (∑ x : FCell L₁ L₂, if (.B, R) = hexVertex x 1 then
      ((-1 : ℂ) ^ (1 : Fin 6).val) • ((((uPerpVec 1).1 * d.1 + (uPerpVec 1).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) =
      -((((uPerpVec 1).1 * d.1 + (uPerpVec 1).2 * d.2 : ℝ) : ℂ) • fCreate R σ vacuumState) := by
    rw [Finset.sum_eq_single R]
    · simp
    · intro R' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ R) h
  have h3 : (∑ x : FCell L₁ L₂, if (.B, R) = hexVertex x 3 then
      ((-1 : ℂ) ^ (3 : Fin 6).val) • ((((uPerpVec 3).1 * d.1 + (uPerpVec 3).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) =
      -((((uPerpVec 3).1 * d.1 + (uPerpVec 3).2 * d.2 : ℝ) : ℂ) •
        fCreate (R.1 + 1, R.2) σ vacuumState) := by
    rw [Finset.sum_eq_single (R.1 + 1, R.2)]
    · simp
      norm_num
    · intro R' _ hne
      simp only [hexVertex_three, Prod.ext_iff, true_and, ite_eq_right_iff]
      rintro ⟨hx, hy⟩
      exfalso
      apply hne
      ext <;> [linear_combination -hx; exact hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h5 : (∑ x : FCell L₁ L₂, if (.B, R) = hexVertex x 5 then
      ((-1 : ℂ) ^ (5 : Fin 6).val) • ((((uPerpVec 5).1 * d.1 + (uPerpVec 5).2 * d.2 : ℝ) : ℂ) •
        fCreate x σ vacuumState) else 0) =
      -((((uPerpVec 5).1 * d.1 + (uPerpVec 5).2 * d.2 : ℝ) : ℂ) •
        fCreate (R.1, R.2 + 1) σ vacuumState) := by
    rw [Finset.sum_eq_single (R.1, R.2 + 1)]
    · simp
      norm_num
    · intro R' _ hne
      simp only [hexVertex_five, Prod.ext_iff, true_and, ite_eq_right_iff]
      rintro ⟨hx, hy⟩
      exfalso
      apply hne
      ext <;> [exact hx.symm; linear_combination -hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2, h3, h4, h5]
  abel

private lemma complex_sqrt_three_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

end SingleParticleHelpers

/-! ### Decoupled `p`-Orbital Loop States and Flat Bands `E_{p,±}` -/

/-- Alternating-sign honeycomb plaquette `p`-orbital loop wavefunction centered at `R ∈ Λ_f`,
normalized by `1 / √6`. -/
noncomputable def lowerLoopWavefn {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) : ℝ :=
  (1 / Real.sqrt 6) * ∑ i : Fin 6, (-1 : ℝ) ^ i.val *
    match m with
    | .fSite _ => 0
    | .pSite r .px => if r = hexVertex R i then (uPerpVec i).1 else 0
    | .pSite r .py => if r = hexVertex R i then (uPerpVec i).2 else 0

/-- Uniform-sign honeycomb plaquette `p`-orbital loop wavefunction centered at `R ∈ Λ_f`,
normalized by `1 / √6`. -/
noncomputable def upperLoopWavefn {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) : ℝ :=
  (1 / Real.sqrt 6) * ∑ i : Fin 6,
    match m with
    | .fSite _ => 0
    | .pSite r .px => if r = hexVertex R i then (uPerpVec i).1 else 0
    | .pSite r .py => if r = hexVertex R i then (uPerpVec i).2 else 0

lemma lowerLoopWavefn_def {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) :
    lowerLoopWavefn R m = (1 / Real.sqrt 6) * ∑ i : Fin 6, (-1 : ℝ) ^ i.val *
      match m with
      | .fSite _ => 0
      | .pSite r .px => if r = hexVertex R i then (uPerpVec i).1 else 0
      | .pSite r .py => if r = hexVertex R i then (uPerpVec i).2 else 0 := by
  unfold lowerLoopWavefn; rfl

lemma upperLoopWavefn_def {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) :
    upperLoopWavefn R m = (1 / Real.sqrt 6) * ∑ i : Fin 6,
      match m with
      | .fSite _ => 0
      | .pSite r .px => if r = hexVertex R i then (uPerpVec i).1 else 0
      | .pSite r .py => if r = hexVertex R i then (uPerpVec i).2 else 0 := by
  unfold upperLoopWavefn; rfl

@[simp]
lemma lowerLoopWavefn_fSite {L₁ L₂ : ℕ} (R R' : FCell L₁ L₂) :
    lowerLoopWavefn R (.fSite R') = 0 := by
  simp [lowerLoopWavefn]

@[simp]
lemma upperLoopWavefn_fSite {L₁ L₂ : ℕ} (R R' : FCell L₁ L₂) :
    upperLoopWavefn R (.fSite R') = 0 := by
  simp [upperLoopWavefn]

/-- On any `L₁ × L₂` torus with `2 ≤ L₁` and `2 ≤ L₂`, the six vertices `hexVertex R i` of each
honeycomb plaquette are pairwise distinct. -/
theorem hexVertex_injective {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (R : FCell L₁ L₂) :
    Function.Injective (hexVertex R) := by
  have hone₁ : (1 : ZMod L₁) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hone₂ : (1 : ZMod L₂) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hv0 : hexVertex R ⟨0, by omega⟩ = _ := hexVertex_zero R
  have hv1 : hexVertex R ⟨1, by omega⟩ = _ := hexVertex_one R
  have hv2 : hexVertex R ⟨2, by omega⟩ = _ := hexVertex_two R
  have hv3 : hexVertex R ⟨3, by omega⟩ = _ := hexVertex_three R
  have hv4 : hexVertex R ⟨4, by omega⟩ = _ := hexVertex_four R
  have hv5 : hexVertex R ⟨5, by omega⟩ = _ := hexVertex_five R
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals simp only [hv0, hv1, hv2, hv3, hv4, hv5, Prod.ext_iff,
    reduceCtorEq, false_and, true_and, and_true] at hij
  all_goals
    exfalso
    try rcases hij with ⟨h1, _⟩
    first
    | exact hone₁ (by linear_combination h1)
    | exact hone₁ (by linear_combination -h1)
    | exact hone₁ (by linear_combination hij)
    | exact hone₁ (by linear_combination -hij)
    | exact hone₂ (by linear_combination hij)
    | exact hone₂ (by linear_combination -hij)

lemma lowerLoopWavefn_hexVertex_px {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (R : FCell L₁ L₂) (i : Fin 6) :
    lowerLoopWavefn R (.pSite (hexVertex R i) .px) =
      ((-1 : ℝ) ^ i.val / Real.sqrt 6) * (uPerpVec i).1 := by
  unfold lowerLoopWavefn
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji
    simp [(hexVertex_injective hL₁ hL₂ R).ne hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma lowerLoopWavefn_hexVertex_py {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (R : FCell L₁ L₂) (i : Fin 6) :
    lowerLoopWavefn R (.pSite (hexVertex R i) .py) =
      ((-1 : ℝ) ^ i.val / Real.sqrt 6) * (uPerpVec i).2 := by
  unfold lowerLoopWavefn
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji
    simp [(hexVertex_injective hL₁ hL₂ R).ne hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma lowerLoopWavefn_pSite_of_forall_ne {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (r : PSite L₁ L₂)
    (o : POrbital) (hr : ∀ i : Fin 6, r ≠ hexVertex R i) :
    lowerLoopWavefn R (.pSite r o) = 0 := by
  unfold lowerLoopWavefn
  cases o <;> simp [hr]

lemma upperLoopWavefn_hexVertex_px {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (R : FCell L₁ L₂) (i : Fin 6) :
    upperLoopWavefn R (.pSite (hexVertex R i) .px) = (1 / Real.sqrt 6) * (uPerpVec i).1 := by
  unfold upperLoopWavefn
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [(hexVertex_injective hL₁ hL₂ R).ne hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma upperLoopWavefn_hexVertex_py {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (R : FCell L₁ L₂) (i : Fin 6) :
    upperLoopWavefn R (.pSite (hexVertex R i) .py) = (1 / Real.sqrt 6) * (uPerpVec i).2 := by
  unfold upperLoopWavefn
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [(hexVertex_injective hL₁ hL₂ R).ne hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

section LoopStates

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Creation operator for the lower `p`-orbital plaquette loop state centered at `R`. -/
noncomputable def lowerLoopCreate (R : FCell L₁ L₂) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  ∑ m : OrbitalSite L₁ L₂, (lowerLoopWavefn R m : ℂ) • createOp m σ

/-- Creation operator for the upper `p`-orbital plaquette loop state centered at `R`. -/
noncomputable def upperLoopCreate (R : FCell L₁ L₂) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  ∑ m : OrbitalSite L₁ L₂, (upperLoopWavefn R m : ℂ) • createOp m σ

/-- Single-particle lower `p`-orbital loop Fock state `|\psi^{-(p)}_{R, σ}⟩`. -/
noncomputable def lowerLoopState (R : FCell L₁ L₂) (σ : Spin) : FockSpace (OrbitalSite L₁ L₂) :=
  lowerLoopCreate R σ vacuumState

/-- Single-particle upper `p`-orbital loop Fock state `|\psi^{+(p)}_{R, σ}⟩`. -/
noncomputable def upperLoopState (R : FCell L₁ L₂) (σ : Spin) : FockSpace (OrbitalSite L₁ L₂) :=
  upperLoopCreate R σ vacuumState

lemma lowerLoopCreate_def (R : FCell L₁ L₂) (σ : Spin) :
    lowerLoopCreate R σ = ∑ m : OrbitalSite L₁ L₂, (lowerLoopWavefn R m : ℂ) • createOp m σ := by
  unfold lowerLoopCreate; rfl

lemma upperLoopCreate_def (R : FCell L₁ L₂) (σ : Spin) :
    upperLoopCreate R σ = ∑ m : OrbitalSite L₁ L₂, (upperLoopWavefn R m : ℂ) • createOp m σ := by
  unfold upperLoopCreate; rfl

lemma lowerLoopState_def (R : FCell L₁ L₂) (σ : Spin) :
    lowerLoopState R σ = lowerLoopCreate R σ vacuumState := by
  unfold lowerLoopState; rfl

lemma upperLoopState_def (R : FCell L₁ L₂) (σ : Spin) :
    upperLoopState R σ = upperLoopCreate R σ vacuumState := by
  unfold upperLoopState; rfl

/-- Explicit expansion of `lowerLoopCreate` as `(1 / √6) ∑_{i=0}^5 (-1)^i p†_{R+u_i, u_i^⊥, σ}`. -/
theorem lowerLoopCreate_eq_sum_hexVertex (R : FCell L₁ L₂) (σ : Spin) :
    lowerLoopCreate R σ =
      ((1 / Real.sqrt 6 : ℝ) : ℂ) • ∑ i : Fin 6,
        ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R i) (uPerpVec i) σ := by
  rw [lowerLoopCreate, ← Equiv.sum_comp (orbitalSiteEquiv L₁ L₂).symm]
  simp only [Fintype.sum_sum_type, orbitalSiteEquiv_symm_inl,
    lowerLoopWavefn_fSite, ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  simp only [orbitalSiteEquiv_symm_inr]
  have hp : ∀ r : PSite L₁ L₂,
      (∑ o : POrbital, (lowerLoopWavefn R (.pSite r o) : ℂ) • createOp (.pSite r o) σ) =
        ((1 / Real.sqrt 6 : ℝ) : ℂ) • ∑ i : Fin 6,
          if r = hexVertex R i then
            ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R i) (uPerpVec i) σ
          else 0 := by
    intro r
    rw [← Equiv.sum_comp pOrbitalEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [pOrbitalEquivFinTwo_symm_zero, pOrbitalEquivFinTwo_symm_one, lowerLoopWavefn,
      ofReal_mul, ofReal_sum, ofReal_pow, ofReal_neg, ofReal_one, mul_smul]
    rw [Finset.sum_smul, Finset.sum_smul, ← smul_add, ← Finset.sum_add_distrib]
    refine congrArg (((1 / Real.sqrt 6 : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hr : r = hexVertex R i <;> simp [hr, pProjCreate_def, pCreate_def, smul_add, mul_smul]
  rw [Finset.sum_congr rfl fun r _ ↦ hp r, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (hexVertex R i)]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit expansion of `upperLoopCreate` as `(1 / √6) ∑_{i=0}^5 p†_{R+u_i, u_i^⊥, σ}`. -/
theorem upperLoopCreate_eq_sum_hexVertex (R : FCell L₁ L₂) (σ : Spin) :
    upperLoopCreate R σ =
      ((1 / Real.sqrt 6 : ℝ) : ℂ) • ∑ i : Fin 6,
        pProjCreate (hexVertex R i) (uPerpVec i) σ := by
  rw [upperLoopCreate, ← Equiv.sum_comp (orbitalSiteEquiv L₁ L₂).symm]
  simp only [Fintype.sum_sum_type, orbitalSiteEquiv_symm_inl,
    upperLoopWavefn_fSite, ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  simp only [orbitalSiteEquiv_symm_inr]
  have hp : ∀ r : PSite L₁ L₂,
      (∑ o : POrbital, (upperLoopWavefn R (.pSite r o) : ℂ) • createOp (.pSite r o) σ) =
        ((1 / Real.sqrt 6 : ℝ) : ℂ) • ∑ i : Fin 6,
          if r = hexVertex R i then pProjCreate (hexVertex R i) (uPerpVec i) σ else 0 := by
    intro r
    rw [← Equiv.sum_comp pOrbitalEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [pOrbitalEquivFinTwo_symm_zero, pOrbitalEquivFinTwo_symm_one, upperLoopWavefn,
      ofReal_mul, ofReal_sum, mul_smul]
    rw [Finset.sum_smul, Finset.sum_smul, ← smul_add, ← Finset.sum_add_distrib]
    refine congrArg (((1 / Real.sqrt 6 : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hr : r = hexVertex R i <;> simp [hr, pProjCreate_def, pCreate_def]
  rw [Finset.sum_congr rfl fun r _ ↦ hp r, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (hexVertex R i)]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unit normalization `∑ m, (lowerLoopWavefn R m)² = 1` on any `L₁ × L₂` torus with `2 ≤ L₁`
and `2 ≤ L₂`. -/
theorem sum_lowerLoopWavefn_sq (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (R : FCell L₁ L₂) :
    (∑ m : OrbitalSite L₁ L₂, lowerLoopWavefn R m ^ 2) = 1 := by
  rw [← Equiv.sum_comp (orbitalSiteEquiv L₁ L₂).symm]
  simp only [Fintype.sum_sum_type, orbitalSiteEquiv_symm_inl,
    lowerLoopWavefn_fSite, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  simp only [orbitalSiteEquiv_symm_inr]
  have hp : ∀ r : PSite L₁ L₂,
      (∑ o : POrbital, lowerLoopWavefn R (.pSite r o) ^ 2) =
        ∑ i : Fin 6, if r = hexVertex R i then (1 : ℝ) / 6 else 0 := by
    intro r
    by_cases hr : ∃ i : Fin 6, r = hexVertex R i
    · obtain ⟨i, rfl⟩ := hr
      rw [← Equiv.sum_comp pOrbitalEquivFinTwo.symm, Fin.sum_univ_two]
      simp only [pOrbitalEquivFinTwo_symm_zero, pOrbitalEquivFinTwo_symm_one,
        lowerLoopWavefn_hexVertex_px hL₁ hL₂, lowerLoopWavefn_hexVertex_py hL₁ hL₂]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        rw [← pow_mul, mul_comm i.val 2, pow_mul, neg_one_sq, one_pow]
        have hnorm := uPerpVec_norm_sq i
        linarith
      · intro j _ hji
        simp [(hexVertex_injective hL₁ hL₂ R).ne hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · push Not at hr
      rw [← Equiv.sum_comp pOrbitalEquivFinTwo.symm, Fin.sum_univ_two]
      simp only [pOrbitalEquivFinTwo_symm_zero, pOrbitalEquivFinTwo_symm_one,
        lowerLoopWavefn_pSite_of_forall_ne R r _ hr, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hr i]
  rw [Finset.sum_congr rfl fun r _ ↦ hp r]
  rw [Finset.sum_comm]
  simp

private lemma kineticP_lowerLoop_unnorm (t_p : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticP t_p (∑ i : Fin 6,
      ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState) =
      (((-3 / 2 * t_p : ℝ) : ℂ)) • ∑ i : Fin 6,
        ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState := by
  rw [Fin.sum_univ_six, map_add, map_add, map_add, map_add, map_add]
  simp only [map_smul, hexVertex_zero, hexVertex_one, hexVertex_two, hexVertex_three,
    hexVertex_four, hexVertex_five, kineticP_pProjCreate_A, kineticP_pProjCreate_B,
    Fin.sum_univ_three, honeycombNeighbor_zero, honeycombNeighbor_one, honeycombNeighbor_two,
    uPerpVec_zero, uPerpVec_one, uPerpVec_two, uPerpVec_three, uPerpVec_four, uPerpVec_five,
    sub_add_cancel, add_sub_cancel_right]
  simp only [pProjCreate_def]
  ext s
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  norm_num
  ring_nf
  rw [complex_sqrt_three_sq]
  ring

private lemma kineticP_upperLoop_unnorm (t_p : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticP t_p (∑ i : Fin 6,
      pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState) =
      (((3 / 2 * t_p : ℝ) : ℂ)) • ∑ i : Fin 6,
        pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState := by
  rw [Fin.sum_univ_six, map_add, map_add, map_add, map_add, map_add]
  simp only [hexVertex_zero, hexVertex_one, hexVertex_two, hexVertex_three,
    hexVertex_four, hexVertex_five, kineticP_pProjCreate_A, kineticP_pProjCreate_B,
    Fin.sum_univ_three, honeycombNeighbor_zero, honeycombNeighbor_one, honeycombNeighbor_two,
    uPerpVec_zero, uPerpVec_one, uPerpVec_two, uPerpVec_three, uPerpVec_four, uPerpVec_five,
    sub_add_cancel, add_sub_cancel_right]
  simp only [pProjCreate_def]
  ext s
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  norm_num
  ring_nf
  rw [complex_sqrt_three_sq]
  ring

/-- The lower loop state `lowerLoopState R σ` is an eigenstate of `H_K^p + H_μ` with flat-band
energy `E_{p,-} = -(3 / 2) t_p - μ_p`. -/
theorem kineticP_lowerLoopState (t_p μ_p μ_f : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    ((kineticP t_p + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂))) (lowerLoopState R σ) =
      (((-3 / 2 * t_p - μ_p : ℝ) : ℂ)) • lowerLoopState R σ := by
  rw [lowerLoopState_def, lowerLoopCreate_eq_sum_hexVertex]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul]
  rw [kineticP_lowerLoop_unnorm]
  simp only [map_sum, map_smul, chemPotHam_pProjCreate_vacuum]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
  push_cast
  ring

/-- The upper loop state `upperLoopState R σ` is an eigenstate of `H_K^p + H_μ` with flat-band
energy `E_{p,+} = (3 / 2) t_p - μ_p`. -/
theorem kineticP_upperLoopState (t_p μ_p μ_f : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    ((kineticP t_p + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂))) (upperLoopState R σ) =
      (((3 / 2 * t_p - μ_p : ℝ) : ℂ)) • upperLoopState R σ := by
  rw [upperLoopState_def, upperLoopCreate_eq_sum_hexVertex]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul]
  rw [kineticP_upperLoop_unnorm]
  simp only [map_sum, chemPotHam_pProjCreate_vacuum]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- Destructive interference of the upper loop state under inter-layer hopping `H_K^{fp}` both at
`R` and at all six neighboring `f`-orbital sites. -/
theorem kineticFP_upperLoopState (t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticFP t_fp (upperLoopState R σ) = 0 := by
  rw [upperLoopState_def, upperLoopCreate_eq_sum_hexVertex, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul]
  suffices h : kineticFP t_fp (∑ i : Fin 6,
      pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState) = 0 by
    rw [h, smul_zero]
  rw [Fin.sum_univ_six, map_add, map_add, map_add, map_add, map_add]
  simp only [hexVertex_zero, hexVertex_one, hexVertex_two, hexVertex_three,
    hexVertex_four, hexVertex_five, kineticFP_pProjCreate_A, kineticFP_pProjCreate_B,
    uPerpVec_zero, uPerpVec_one, uPerpVec_two, uPerpVec_three, uPerpVec_four, uPerpVec_five,
    sub_add_cancel, add_sub_cancel_right]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  push_cast
  norm_num
  ring_nf

/-- The upper loop state remains an exact eigenstate of the full kinetic plus chemical-potential
Hamiltonian `H_K + H_μ` with energy `E_{p,+} = (3 / 2) t_p - μ_p` for any `t_f, t_fp, μ_f`. -/
theorem kineticHam_upperLoopState (t_p t_f t_fp μ_p μ_f : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    ((kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
        (upperLoopState R σ) =
      (((3 / 2 * t_p - μ_p : ℝ) : ℂ)) • upperLoopState R σ := by
  have hF : kineticF t_f (upperLoopState R σ) = 0 := by
    rw [upperLoopState_def, upperLoopCreate_eq_sum_hexVertex, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    simp [kineticF_pProjCreate_vacuum]
  calc
    ((kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
          (upperLoopState R σ)
        = ((kineticP t_p + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
            (upperLoopState R σ) +
            kineticF t_f (upperLoopState R σ) + kineticFP t_fp (upperLoopState R σ) := by
          simp only [kineticHam_def, LinearMap.add_apply]
          abel
    _ = (((3 / 2 * t_p - μ_p : ℝ) : ℂ)) • upperLoopState R σ := by
          rw [kineticP_upperLoopState, hF, kineticFP_upperLoopState, add_zero, add_zero]

end LoopStates

/-! ### Hybridized Localized Flat-Band Eigenstate `|ψ_{R,σ}⟩` and Critical `μ_f^c` -/

/-- Normalization factor `√(6 t_f² + t_fp²)` of the hybridized localized flat-band state. -/
noncomputable def normFactor (t_f t_fp : ℝ) : ℝ :=
  Real.sqrt (6 * t_f ^ 2 + t_fp ^ 2)

/-- Critical `f`-orbital chemical potential `μ_f^c = μ_p + 6 t_f + (3 / 2) t_p - t_fp² / t_f`
at which `H_K + H_μ` hosts the hybridized flat band. -/
noncomputable def muFCrit (t_p t_f t_fp μ_p : ℝ) : ℝ :=
  μ_p + 6 * t_f + 3 / 2 * t_p - t_fp ^ 2 / t_f

/-- Hybridized flat-band energy `E_{fp} = -(3 / 2) t_p - μ_p + t_fp² / t_f` of `H_K + H_μ` at
`μ_f = muFCrit t_p t_f t_fp μ_p`. -/
noncomputable def flatBandEnergy (t_p t_f t_fp μ_p : ℝ) : ℝ :=
  -3 / 2 * t_p - μ_p + t_fp ^ 2 / t_f

/-- Critical `f`-orbital chemical potential `μ_f^{(ph),c} = μ_f^c + U_f / 2 - U_p / 2 - J / 2`
for the particle-hole transformed Hamiltonian `H^{(ph)}`. -/
noncomputable def muFCritPh (t_p t_f t_fp μ_p U_p U_f J : ℝ) : ℝ :=
  muFCrit t_p t_f t_fp μ_p + U_f / 2 - U_p / 2 - J / 2

/-- Single-particle flat-band energy `-E_{fp}(μ_p - U_p / 2 - J / 2)` of the particle-hole
transformed single-particle Hamiltonian `phSingleParticleHam` at `μ_f = muFCritPh`. -/
noncomputable def phFlatBandEnergy (t_p t_f t_fp μ_p U_p J : ℝ) : ℝ :=
  -flatBandEnergy t_p t_f t_fp (μ_p - U_p / 2 - J / 2)

lemma normFactor_def (t_f t_fp : ℝ) :
    normFactor t_f t_fp = Real.sqrt (6 * t_f ^ 2 + t_fp ^ 2) := by
  unfold normFactor; rfl

lemma muFCrit_def (t_p t_f t_fp μ_p : ℝ) :
    muFCrit t_p t_f t_fp μ_p = μ_p + 6 * t_f + 3 / 2 * t_p - t_fp ^ 2 / t_f := by
  unfold muFCrit; rfl

lemma flatBandEnergy_def (t_p t_f t_fp μ_p : ℝ) :
    flatBandEnergy t_p t_f t_fp μ_p = -3 / 2 * t_p - μ_p + t_fp ^ 2 / t_f := by
  unfold flatBandEnergy; rfl

lemma muFCritPh_def (t_p t_f t_fp μ_p U_p U_f J : ℝ) :
    muFCritPh t_p t_f t_fp μ_p U_p U_f J =
      muFCrit t_p t_f t_fp μ_p + U_f / 2 - U_p / 2 - J / 2 := by
  unfold muFCritPh; rfl

lemma phFlatBandEnergy_def (t_p t_f t_fp μ_p U_p J : ℝ) :
    phFlatBandEnergy t_p t_f t_fp μ_p U_p J =
      -flatBandEnergy t_p t_f t_fp (μ_p - U_p / 2 - J / 2) := by
  unfold phFlatBandEnergy; rfl

lemma normFactor_sq (t_f t_fp : ℝ) :
    normFactor t_f t_fp ^ 2 = 6 * t_f ^ 2 + t_fp ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma normFactor_pos {t_f t_fp : ℝ} (h : t_f ≠ 0 ∨ t_fp ≠ 0) :
    0 < normFactor t_f t_fp := by
  rw [normFactor]
  apply Real.sqrt_pos_of_pos
  rcases h with htf | htfp
  · have : 0 < t_f ^ 2 := sq_pos_of_ne_zero htf
    nlinarith [sq_nonneg t_fp]
  · have : 0 < t_fp ^ 2 := sq_pos_of_ne_zero htfp
    nlinarith [sq_nonneg t_f]

lemma normFactor_ne_zero {t_f t_fp : ℝ} (h : t_f ≠ 0 ∨ t_fp ≠ 0) :
    normFactor t_f t_fp ≠ 0 :=
  (normFactor_pos h).ne'

lemma muFCritPh_sub_half_eq_muFCrit (t_p t_f t_fp μ_p U_p U_f J : ℝ) :
    muFCritPh t_p t_f t_fp μ_p U_p U_f J - U_f / 2 =
      muFCrit t_p t_f t_fp (μ_p - U_p / 2 - J / 2) := by
  simp only [muFCritPh, muFCrit]
  ring

/-- Hybridized localized flat-band single-particle wavefunction `φ_R(m)` centered at `R ∈ Λ_f`. -/
noncomputable def localizedWavefn {L₁ L₂ : ℕ} (t_f t_fp : ℝ) (R : FCell L₁ L₂)
    (m : OrbitalSite L₁ L₂) : ℝ :=
  if m = .fSite R then t_fp / normFactor t_f t_fp
  else (Real.sqrt 6 * t_f / normFactor t_f t_fp) * lowerLoopWavefn R m

lemma localizedWavefn_def {L₁ L₂ : ℕ} (t_f t_fp : ℝ) (R : FCell L₁ L₂)
    (m : OrbitalSite L₁ L₂) :
    localizedWavefn t_f t_fp R m =
      if m = .fSite R then t_fp / normFactor t_f t_fp
      else (Real.sqrt 6 * t_f / normFactor t_f t_fp) * lowerLoopWavefn R m := by
  unfold localizedWavefn; rfl

@[simp]
lemma localizedWavefn_fSite {L₁ L₂ : ℕ} (t_f t_fp : ℝ) (R R' : FCell L₁ L₂) :
    localizedWavefn t_f t_fp R (.fSite R') =
      if R' = R then t_fp / normFactor t_f t_fp else 0 := by
  simp only [localizedWavefn, OrbitalSite.fSite.injEq, lowerLoopWavefn_fSite, mul_zero]

@[simp]
lemma localizedWavefn_pSite {L₁ L₂ : ℕ} (t_f t_fp : ℝ) (R : FCell L₁ L₂) (r : PSite L₁ L₂)
    (o : POrbital) :
    localizedWavefn t_f t_fp R (.pSite r o) =
      (Real.sqrt 6 * t_f / normFactor t_f t_fp) * lowerLoopWavefn R (.pSite r o) := by
  simp [localizedWavefn]

lemma localizedWavefn_hexVertex_px {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (t_f t_fp : ℝ) (R : FCell L₁ L₂) (i : Fin 6) :
    localizedWavefn t_f t_fp R (.pSite (hexVertex R i) .px) =
      ((-1 : ℝ) ^ i.val * t_f / normFactor t_f t_fp) * (uPerpVec i).1 := by
  rw [localizedWavefn_pSite, lowerLoopWavefn_hexVertex_px hL₁ hL₂]
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs6]

lemma localizedWavefn_hexVertex_py {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (t_f t_fp : ℝ) (R : FCell L₁ L₂) (i : Fin 6) :
    localizedWavefn t_f t_fp R (.pSite (hexVertex R i) .py) =
      ((-1 : ℝ) ^ i.val * t_f / normFactor t_f t_fp) * (uPerpVec i).2 := by
  rw [localizedWavefn_pSite, lowerLoopWavefn_hexVertex_py hL₁ hL₂]
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs6]

lemma localizedWavefn_zero_right {L₁ L₂ : ℕ} {t_f : ℝ} (ht_f : 0 < t_f) (R : FCell L₁ L₂)
    (m : OrbitalSite L₁ L₂) :
    localizedWavefn t_f 0 R m = lowerLoopWavefn R m := by
  have hnf : normFactor t_f 0 = Real.sqrt 6 * t_f := by
    rw [normFactor, zero_pow (by norm_num), add_zero, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq ht_f.le]
  cases m with
  | fSite R' =>
    simp [localizedWavefn_fSite]
  | pSite r o =>
    rw [localizedWavefn_pSite, hnf, div_self (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
      ht_f.ne'), one_mul]

section HybridizedStates

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Unit normalization `∑ m, (localizedWavefn t_f t_fp R m)² = 1` for `(t_f, t_fp) ≠ (0, 0)` on
any `L₁ × L₂` torus with `2 ≤ L₁` and `2 ≤ L₂`. -/
theorem sum_localizedWavefn_sq (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_f t_fp : ℝ}
    (h : t_f ≠ 0 ∨ t_fp ≠ 0) (R : FCell L₁ L₂) :
    (∑ m : OrbitalSite L₁ L₂, localizedWavefn t_f t_fp R m ^ 2) = 1 := by
  have hexpand : ∀ m : OrbitalSite L₁ L₂,
      localizedWavefn t_f t_fp R m ^ 2 =
        (if m = .fSite R then (t_fp / normFactor t_f t_fp) ^ 2 else 0) +
          (Real.sqrt 6 * t_f / normFactor t_f t_fp) ^ 2 * lowerLoopWavefn R m ^ 2 := by
    intro m
    by_cases hm : m = .fSite R
    · subst hm; simp [localizedWavefn_fSite]
    · simp [localizedWavefn, hm]
      ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lowerLoopWavefn_sq hL₁ hL₂ R,
    mul_one]
  rw [Finset.sum_eq_single (.fSite R)]
  · simp only [↓reduceIte, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      normFactor_sq]
    have hpos := sq_pos_of_ne_zero (normFactor_ne_zero h)
    rw [normFactor_sq] at hpos
    field_simp [hpos.ne']
    ring
  · intro m _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Creation operator `a†_{R, σ} = ∑ m, φ_R(m) c†_{m, σ}` for the localized flat-band state
at `R`. -/
noncomputable def localizedCreate (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ

/-- Annihilation operator `a_{R, σ} = ∑ m, φ_R(m) c_{m, σ}` for the localized flat-band state. -/
noncomputable def localizedAnnihilate (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • annihilateOp m σ

/-- Single-particle hybridized localized flat-band state `|ψ_{R, σ}⟩ = a†_{R, σ} |0⟩`. -/
noncomputable def localizedState (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    FockSpace (OrbitalSite L₁ L₂) :=
  localizedCreate t_f t_fp R σ vacuumState

lemma localizedCreate_def (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    localizedCreate t_f t_fp R σ =
      ∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ := by
  unfold localizedCreate; rfl

lemma localizedAnnihilate_def (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    localizedAnnihilate t_f t_fp R σ =
      ∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • annihilateOp m σ := by
  unfold localizedAnnihilate; rfl

lemma localizedState_def (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    localizedState t_f t_fp R σ = localizedCreate t_f t_fp R σ vacuumState := by
  unfold localizedState; rfl

/-- Decomposition of `localizedCreate` into its lower-loop and central `f`-orbital parts. -/
theorem localizedCreate_eq_add (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    localizedCreate t_f t_fp R σ =
      ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) • lowerLoopCreate R σ +
        ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) • fCreate R σ := by
  have hterm : ∀ m : OrbitalSite L₁ L₂,
      (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ =
        ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) •
          ((lowerLoopWavefn R m : ℂ) • createOp m σ) +
        (if m = .fSite R then ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) • createOp m σ else 0) := by
    intro m
    by_cases hm : m = .fSite R
    · subst hm; simp [localizedWavefn_fSite]
    · simp only [localizedWavefn, hm, ↓reduceIte, ofReal_mul, mul_smul, add_zero]
  rw [localizedCreate]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← lowerLoopCreate_def]
  congr 1
  rw [Finset.sum_eq_single (.fSite R)]
  · simp [fCreate_def]
  · intro m _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Decomposition of `localizedState` into `lowerLoopState` and `fCreate R σ vacuumState`. -/
theorem localizedState_eq_add (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    localizedState t_f t_fp R σ =
      ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) • lowerLoopState R σ +
        ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) • fCreate R σ vacuumState := by
  rw [localizedState, localizedCreate_eq_add, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, ← lowerLoopState_def]

/-- Non-interacting single-particle Hamiltonian `H_K + H_μ`. -/
noncomputable def singleParticleHam (t_p t_f t_fp μ_p μ_f : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f

/-- Single-particle part `-H_K - H_μ(μ_p - U_p / 2 - J / 2, μ_f - U_f / 2)` of the particle-hole
transformed Hamiltonian `H^{(ph)}` after normal-ordering `H_U`. -/
noncomputable def phSingleParticleHam (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    FockOp (OrbitalSite L₁ L₂) :=
  -kineticHam t_p t_f t_fp - chemPotHam (μ_p - U_p / 2 - J / 2) (μ_f - U_f / 2)

lemma singleParticleHam_def (t_p t_f t_fp μ_p μ_f : ℝ) :
    (singleParticleHam t_p t_f t_fp μ_p μ_f : FockOp (OrbitalSite L₁ L₂)) =
      kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f := rfl

lemma phSingleParticleHam_def (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    (phSingleParticleHam t_p t_f t_fp μ_p μ_f U_p U_f J : FockOp (OrbitalSite L₁ L₂)) =
      -kineticHam t_p t_f t_fp - chemPotHam (μ_p - U_p / 2 - J / 2) (μ_f - U_f / 2) := rfl

lemma phSingleParticleHam_eq_neg_singleParticleHam (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    (phSingleParticleHam t_p t_f t_fp μ_p μ_f U_p U_f J : FockOp (OrbitalSite L₁ L₂)) =
      -singleParticleHam t_p t_f t_fp (μ_p - U_p / 2 - J / 2) (μ_f - U_f / 2) := by
  rw [phSingleParticleHam, singleParticleHam]
  abel

/-- Exact operator decomposition of `phHam` into `phSingleParticleHam`, the normal-ordered Hubbard
interaction `hubbardNormalHam`, Hund's coupling `hundHam`, and a constant energy shift. -/
theorem phHam_eq_phSingleParticleHam_add_interactions (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    (phHam t_p t_f t_fp μ_p μ_f U_p U_f J : FockOp (OrbitalSite L₁ L₂)) =
      phSingleParticleHam t_p t_f t_fp μ_p μ_f U_p U_f J + hubbardNormalHam U_p U_f + hundHam J +
        ((((2 * U_p * Fintype.card (PSite L₁ L₂) +
          U_f * Fintype.card (FCell L₁ L₂)) / 4 : ℝ) : ℂ) • 1) := by
  rw [phHam_def, hubbardHam_eq_normal, phSingleParticleHam, chemPotHam_def, chemPotHam_def]
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    one_apply_eq_self, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Action of inter-layer hopping `H_K^{fp}` on the central `f`-orbital state `f†_{R,σ} |0⟩`. -/
theorem kineticFP_fCreate_vacuumState (t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticFP t_fp (fCreate R σ vacuumState) =
      ((Real.sqrt 6 * t_fp : ℝ) : ℂ) • lowerLoopState R σ := by
  rw [lowerLoopState, lowerLoopCreate_eq_sum_hexVertex, kineticFP_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    mul_apply_eq_comp, pProjAnnihilate_fCreate_vacuum, fAnnihilate_fCreate_vacuum,
    map_zero, zero_add]
  have hsum : (∑ R' : FCell L₁ L₂, ∑ σ' : Spin, ∑ i : Fin 6,
      ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R' i) (uPerpVec i) σ'
        (if R = R' ∧ σ = σ' then vacuumState else 0)) =
      ∑ i : Fin 6, ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState := by
    rw [Finset.sum_eq_single R]
    · rw [Finset.sum_eq_single σ]
      · simp
      · intro σ' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ σ) h
    · intro R' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ R) h
  rw [hsum, smul_smul]
  congr 1
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  push_cast
  field_simp [hs6]

/-- Action of inter-layer hopping `H_K^{fp}` on the lower loop state `lowerLoopState R σ`. -/
theorem kineticFP_lowerLoopState (t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    kineticFP t_fp (lowerLoopState R σ) =
      ((Real.sqrt 6 * t_fp : ℝ) : ℂ) • fCreate R σ vacuumState -
        ((t_fp / Real.sqrt 6 : ℝ) : ℂ) • ∑ j : Fin 6, fCreate (fNeighbor R j) σ vacuumState := by
  have hunnorm : kineticFP t_fp (∑ i : Fin 6,
      ((-1 : ℂ) ^ i.val) • pProjCreate (hexVertex R i) (uPerpVec i) σ vacuumState) =
      ((6 * t_fp : ℝ) : ℂ) • fCreate R σ vacuumState -
        (t_fp : ℂ) • ∑ j : Fin 6, fCreate (fNeighbor R j) σ vacuumState := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six, map_add, map_add, map_add, map_add, map_add]
    simp only [map_smul, hexVertex_zero, hexVertex_one, hexVertex_two, hexVertex_three,
      hexVertex_four, hexVertex_five, kineticFP_pProjCreate_A, kineticFP_pProjCreate_B,
      uPerpVec_zero, uPerpVec_one, uPerpVec_two, uPerpVec_three, uPerpVec_four, uPerpVec_five,
      fNeighbor_zero, fNeighbor_one, fNeighbor_two, fNeighbor_three, fNeighbor_four, fNeighbor_five,
      sub_add_cancel, add_sub_cancel_right]
    ext s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    norm_num
    ring_nf
    rw [complex_sqrt_three_sq]
    ring
  rw [lowerLoopState_def, lowerLoopCreate_eq_sum_hexVertex]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul]
  rw [hunnorm, smul_sub, smul_smul, smul_smul]
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  congr 1
  · congr 1
    exact_mod_cast (by field_simp [hs6_ne]; rw [hs6_sq] :
      1 / Real.sqrt 6 * (6 * t_fp) = Real.sqrt 6 * t_fp)
  · congr 1
    push_cast
    ring

/-- Exact action of `H_K + H_μ` on a general single-particle superposition
`a • lowerLoopState R σ + b • fCreate R σ vacuumState`. -/
theorem kineticHam_ansatz (t_p t_f t_fp μ_p μ_f : ℝ) (a b : ℂ) (R : FCell L₁ L₂) (σ : Spin) :
    ((kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
        (a • lowerLoopState R σ + b • fCreate R σ vacuumState) =
      ((((-3 / 2 * t_p - μ_p : ℝ) : ℂ) * a + ((Real.sqrt 6 * t_fp : ℝ) : ℂ) * b) •
        lowerLoopState R σ) +
      ((((Real.sqrt 6 * t_fp : ℝ) : ℂ) * a - (μ_f : ℂ) * b) • fCreate R σ vacuumState) +
      ((-((t_fp / Real.sqrt 6 : ℝ) : ℂ) * a + (t_f : ℂ) * b) •
        ∑ j : Fin 6, fCreate (fNeighbor R j) σ vacuumState) := by
  have hloopF : kineticF t_f (lowerLoopState R σ) = 0 := by
    rw [lowerLoopState_def, lowerLoopCreate_eq_sum_hexVertex, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    simp [kineticF_pProjCreate_vacuum]
  have heq : ((kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
        (a • lowerLoopState R σ + b • fCreate R σ vacuumState) =
      a • (((kineticP t_p + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
          (lowerLoopState R σ) +
        kineticF t_f (lowerLoopState R σ) + kineticFP t_fp (lowerLoopState R σ)) +
      b • (kineticP t_p (fCreate R σ vacuumState) + kineticF t_f (fCreate R σ vacuumState) +
        kineticFP t_fp (fCreate R σ vacuumState) +
        chemPotHam μ_p μ_f (fCreate R σ vacuumState)) := by
    simp only [kineticHam_def, map_add, map_smul, LinearMap.add_apply]
    abel_nf
  rw [heq, kineticP_lowerLoopState, hloopF, kineticFP_lowerLoopState, kineticP_fCreate_vacuum,
    kineticF_fCreate_vacuum, kineticFP_fCreate_vacuumState, chemPotHam_fCreate_vacuum]
  ext s
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- At `μ_f = muFCrit t_p t_f t_fp μ_p` (`t_f ≠ 0`), `localizedState t_f t_fp R σ` is an exact
eigenstate of `H_K + H_μ` with energy `flatBandEnergy t_p t_f t_fp μ_p`. -/
theorem kineticHam_localizedState_at_muFCrit {t_p t_f t_fp μ_p : ℝ} (ht_f : t_f ≠ 0)
    (R : FCell L₁ L₂) (σ : Spin) :
    ((kineticHam t_p t_f t_fp + chemPotHam μ_p (muFCrit t_p t_f t_fp μ_p) :
        FockOp (OrbitalSite L₁ L₂))) (localizedState t_f t_fp R σ) =
      (flatBandEnergy t_p t_f t_fp μ_p : ℂ) • localizedState t_f t_fp R σ := by
  rw [localizedState_eq_add, kineticHam_ansatz]
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hc3 : -((t_fp / Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) +
      (t_f : ℂ) * ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) = 0 := by
    exact_mod_cast (by field_simp [hs6_ne]; ring :
      -(t_fp / Real.sqrt 6) * (Real.sqrt 6 * t_f / normFactor t_f t_fp) +
        t_f * (t_fp / normFactor t_f t_fp) = 0)
  have hc1 : (((-3 / 2 * t_p - μ_p : ℝ) : ℂ) *
        ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) +
      ((Real.sqrt 6 * t_fp : ℝ) : ℂ) * ((t_fp / normFactor t_f t_fp : ℝ) : ℂ)) =
      (flatBandEnergy t_p t_f t_fp μ_p : ℂ) *
        ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) := by
    have hr1 : (-3 / 2 * t_p - μ_p) * (Real.sqrt 6 * t_f / normFactor t_f t_fp) +
        Real.sqrt 6 * t_fp * (t_fp / normFactor t_f t_fp) =
        flatBandEnergy t_p t_f t_fp μ_p * (Real.sqrt 6 * t_f / normFactor t_f t_fp) := by
      rw [flatBandEnergy_def]
      field_simp [ht_f]
    exact_mod_cast hr1
  have hc2 : (((Real.sqrt 6 * t_fp : ℝ) : ℂ) *
        ((Real.sqrt 6 * t_f / normFactor t_f t_fp : ℝ) : ℂ) -
      (muFCrit t_p t_f t_fp μ_p : ℂ) * ((t_fp / normFactor t_f t_fp : ℝ) : ℂ)) =
      (flatBandEnergy t_p t_f t_fp μ_p : ℂ) * ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) := by
    have hr2 : Real.sqrt 6 * t_fp * (Real.sqrt 6 * t_f / normFactor t_f t_fp) -
        muFCrit t_p t_f t_fp μ_p * (t_fp / normFactor t_f t_fp) =
        flatBandEnergy t_p t_f t_fp μ_p * (t_fp / normFactor t_f t_fp) := by
      rw [muFCrit_def, flatBandEnergy_def]
      have hmul : Real.sqrt 6 * t_fp * (Real.sqrt 6 * t_f / normFactor t_f t_fp) =
          6 * t_f * (t_fp / normFactor t_f t_fp) := by
        calc
          Real.sqrt 6 * t_fp * (Real.sqrt 6 * t_f / normFactor t_f t_fp)
              = Real.sqrt 6 ^ 2 * t_f * (t_fp / normFactor t_f t_fp) := by ring
          _ = 6 * t_f * (t_fp / normFactor t_f t_fp) := by rw [hs6_sq]
      rw [hmul]
      ring
    exact_mod_cast hr2
  rw [hc3, zero_smul, add_zero, hc1, hc2, smul_add, smul_smul, smul_smul]

/-- At `μ_f = muFCritPh t_p t_f t_fp μ_p U_p U_f J` (`t_f ≠ 0`), `localizedState t_f t_fp R σ`
is an eigenstate of `phSingleParticleHam` with eigenvalue
`phFlatBandEnergy t_p t_f t_fp μ_p U_p J`. -/
theorem phSingleParticle_localizedState {t_p t_f t_fp μ_p U_p U_f J : ℝ} (ht_f : t_f ≠ 0)
    (R : FCell L₁ L₂) (σ : Spin) :
    phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J
        (localizedState t_f t_fp R σ) =
      (phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℂ) • localizedState t_f t_fp R σ := by
  rw [phSingleParticleHam_eq_neg_singleParticleHam, muFCritPh_sub_half_eq_muFCrit,
    LinearMap.neg_apply, singleParticleHam_def, kineticHam_localizedState_at_muFCrit ht_f,
    phFlatBandEnergy_def, ofReal_neg, neg_smul]

end HybridizedStates

end

end Papers.arxiv_2011_10554
