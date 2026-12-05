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

public import Papers.arxiv_2011_10554.PercolationOperators
import all Papers.arxiv_2011_10554.FockAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Lower-Spin Cluster Counterexample in the Pure p-Orbital System and Formalization Note Witnesses

Formalizes Appendix A (`Eqs. (A1)–(A2)`, lines 532–573) of `arXiv:2011.10554v4` together with
explicit genuine-carrier witness counterexamples for the five source discrepancies documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

/-! ### Private Fock-Space Accessors and Sesquilinearity Helpers -/

section FockHelpers
private lemma fockInner_def_priv {M : Type*} [Fintype M] (φ ψ : FockSpace M) :
    fockInner φ ψ = ∑ s : Finset (M × Spin), conj (φ s) * ψ s := rfl
private lemma spinOp_def_priv {M : Type*} [Fintype M] [LinearOrder M] (m : M) (i : Fin 3) :
    spinOp m i = ((1 / 2 : ℝ) : ℂ) • ∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single i 1) μ.toFin ν.toFin) • (createOp m μ * annihilateOp m ν) := rfl
private lemma totalSpinComp_def_priv (M : Type*) [Fintype M] [LinearOrder M] (i : Fin 3) :
    totalSpinComp M i = ∑ m : M, spinOp m i := rfl
private lemma totalSpinSq_def_priv (M : Type*) [Fintype M] [LinearOrder M] :
    totalSpinSq M = ∑ i : Fin 3, totalSpinComp M i * totalSpinComp M i := rfl
private lemma siteNumOp_def_priv {M : Type*} [Fintype M] [LinearOrder M] (m : M) :
    siteNumOp m = numOp m .up + numOp m .down := rfl
private lemma totalNumOp_def_priv (M : Type*) [Fintype M] [LinearOrder M] :
    totalNumOp M = ∑ m : M, siteNumOp m := rfl
section
variable {M : Type*} [Fintype M]
private lemma fockInner_conj_symm (φ ψ : FockSpace M) :
    fockInner φ ψ = conj (fockInner ψ φ) := by simp [fockInner_def_priv, mul_comm]
private lemma fockInner_zero_right (φ : FockSpace M) : fockInner φ 0 = 0 := by
  simp [fockInner_def_priv]
private lemma fockInner_add_right (φ ψ₁ ψ₂ : FockSpace M) :
    fockInner φ (ψ₁ + ψ₂) = fockInner φ ψ₁ + fockInner φ ψ₂ := by
  simp [fockInner_def_priv, mul_add, Finset.sum_add_distrib]
private lemma fockInner_add_left (φ₁ φ₂ ψ : FockSpace M) :
    fockInner (φ₁ + φ₂) ψ = fockInner φ₁ ψ + fockInner φ₂ ψ := by
  simp [fockInner_def_priv, add_mul, Finset.sum_add_distrib]
private lemma fockInner_smul_left (c : ℂ) (φ ψ : FockSpace M) :
    fockInner (c • φ) ψ = conj c * fockInner φ ψ := by
  simp [fockInner_def_priv, Finset.mul_sum, mul_assoc]
private lemma fockInner_smul_right (c : ℂ) (φ ψ : FockSpace M) :
    fockInner φ (c • ψ) = c * fockInner φ ψ := by
  simp [fockInner_def_priv, Finset.mul_sum, mul_left_comm]
private lemma fockInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → FockSpace M)
    (ψ : FockSpace M) : fockInner (∑ i ∈ s, f i) ψ = ∑ i ∈ s, fockInner (f i) ψ := by
  simp only [fockInner_def_priv, Finset.sum_apply, map_sum, Finset.sum_mul]; exact Finset.sum_comm
private lemma fockInner_sum_right {ι : Type*} (φ : FockSpace M) (s : Finset ι)
    (f : ι → FockSpace M) : fockInner φ (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner φ (f i) := by
  simp only [fockInner_def_priv, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
private lemma fockInner_vacuumState_self [DecidableEq M] :
    fockInner (vacuumState : FockSpace M) vacuumState = 1 := by
  rw [fockInner_def_priv, Finset.sum_eq_single ∅] <;> simp [vacuumState_apply]
end
private lemma vacuumState_ne_zero {M : Type*} [DecidableEq M] :
    (vacuumState : FockSpace M) ≠ 0 := fun h ↦ by simpa [vacuumState_apply] using congrFun h ∅
private lemma annihilateOp_vac {M : Type*} [Fintype M] [LinearOrder M] [DecidableEq M]
    (m : M) (σ : Spin) : annihilateOp m σ (vacuumState : FockSpace M) = 0 := by
  convert annihilateOp_vacuumState (M := M) m σ
private lemma annihilateOp_createOp_vacuum {M : Type*} [Fintype M] [LinearOrder M] [DecidableEq M]
    (m₁ m₂ : M) (σ₁ σ₂ : Spin) : annihilateOp m₁ σ₁ (createOp m₂ σ₂ (vacuumState : FockSpace M)) =
      if m₂ = m₁ ∧ σ₂ = σ₁ then vacuumState else 0 := by
  have h := LinearMap.congr_fun (createOp_mul_annihilateOp_add_swap m₂ m₁ σ₂ σ₁) (vacuumState : _)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, annihilateOp_vac, map_zero, zero_add,
    Prod.mk.injEq] at h; rw [h]; split_ifs <;> simp
end FockHelpers

/-! ### General Two-Orbital Fock Space and Spin-Squared Identities -/

section TwoOrbital
private noncomputable def commSpanSub (M : Type*) [Fintype M] [LinearOrder M] (σ : Spin) :
    Submodule ℂ (FockOp M) where
  carrier := {A | ∀ m : M, A * createOp m σ - createOp m σ * A ∈
    Submodule.span ℂ (Set.range fun z : M ↦ createOp z σ)}
  zero_mem' m := by simp
  add_mem' {A B} hA hB m := by
    simpa [add_mul, mul_add, add_sub_add_comm] using Submodule.add_mem _ (hA m) (hB m)
  smul_mem' c {A} hA m := by
    simpa [smul_mul_assoc, mul_smul_comm, ← smul_sub] using Submodule.smul_mem _ _ (hA m)

variable {M : Type*} [Fintype M] [LinearOrder M]

private lemma commSpanSub_pair (x y : M) (τ σ : Spin) :
    createOp x τ * annihilateOp y τ ∈ commSpanSub M σ := fun m ↦ by
  have hd : (createOp x τ * annihilateOp y τ) * createOp m σ - createOp m σ *
      (createOp x τ * annihilateOp y τ) = createOp x τ * (createOp m σ * annihilateOp y τ +
      annihilateOp y τ * createOp m σ) - (createOp x τ * createOp m σ + createOp m σ *
      createOp x τ) * annihilateOp y τ := by simp only [mul_add, add_mul, mul_assoc]; abel
  rw [hd, createOp_mul_createOp_add_swap, zero_mul, sub_zero, createOp_mul_annihilateOp_add_swap]
  split_ifs with h
  · rw [mul_one, (Prod.mk.injEq .. |>.mp h).2]; exact Submodule.subset_span ⟨x, rfl⟩
  · rw [mul_zero]; exact Submodule.zero_mem _

/-- Single-particle creation operator `∑ m, u m • c†_{m, σ}` for a real wavefunction `u`. -/
noncomputable def orbitalCreate (u : M → ℝ) (σ : Spin) : FockOp M :=
  ∑ m : M, (u m : ℂ) • createOp m σ
/-- Definitional expansion of `orbitalCreate`. -/
lemma orbitalCreate_def (u : M → ℝ) (σ : Spin) :
    orbitalCreate u σ = ∑ m : M, (u m : ℂ) • createOp m σ := by exact rfl
private lemma annihilateOp_mul_orbitalCreate_add_swap (m : M) (u : M → ℝ) (σ₁ σ₂ : Spin) :
    annihilateOp m σ₁ * orbitalCreate u σ₂ + orbitalCreate u σ₂ * annihilateOp m σ₁ =
      if σ₁ = σ₂ then (u m : ℂ) • 1 else 0 := by
  simp only [orbitalCreate_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add]
  have hw (m') : annihilateOp m σ₁ * createOp m' σ₂ + createOp m' σ₂ * annihilateOp m σ₁ =
      if m' = m ∧ σ₂ = σ₁ then 1 else 0 := by
    rw [add_comm, createOp_mul_annihilateOp_add_swap]; simp [Prod.mk.injEq]
  simp_rw [hw]; split_ifs with hσ <;> simp [eq_comm, hσ]
private lemma annihilateOp_orbitalCreate_same (m : M) (u : M → ℝ) (σ : Spin)
    (ψ : FockSpace M) : annihilateOp m σ (orbitalCreate u σ ψ) =
      (u m : ℂ) • ψ - orbitalCreate u σ (annihilateOp m σ ψ) := eq_sub_of_add_eq (by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun
    (annihilateOp_mul_orbitalCreate_add_swap m u σ σ) ψ)
private lemma annihilateOp_orbitalCreate_ne (m : M) (u : M → ℝ) {σ₁ σ₂ : Spin} (hσ : σ₁ ≠ σ₂)
    (ψ : FockSpace M) : annihilateOp m σ₁ (orbitalCreate u σ₂ ψ) =
      -orbitalCreate u σ₂ (annihilateOp m σ₁ ψ) := eq_neg_of_add_eq_zero_left (by
  simpa [mul_apply_eq_comp, hσ] using LinearMap.congr_fun
    (annihilateOp_mul_orbitalCreate_add_swap m u σ₁ σ₂) ψ)
private lemma annihilateOp_orbitalCreate_vacuum [DecidableEq M] (m : M) (u : M → ℝ)
    (σ₁ σ₂ : Spin) : annihilateOp m σ₁ (orbitalCreate u σ₂ (vacuumState : FockSpace M)) =
      if σ₁ = σ₂ then (u m : ℂ) • vacuumState else 0 := by
  by_cases hσ : σ₁ = σ₂ <;>
    simp [hσ, annihilateOp_orbitalCreate_same, annihilateOp_orbitalCreate_ne, annihilateOp_vac]
private lemma fockInner_orbitalCreate_left (u : M → ℝ) (σ : Spin) (φ ψ : FockSpace M) :
    fockInner (orbitalCreate u σ φ) ψ =
      ∑ m : M, (u m : ℂ) * fockInner φ (annihilateOp m σ ψ) := by
  rw [orbitalCreate_def, LinearMap.sum_apply, fockInner_sum_left]
  simp only [LinearMap.smul_apply, fockInner_smul_left, conj_ofReal, fockInner_createOp_left]
private lemma fockInner_oneOrbital_self [DecidableEq M] (u v : M → ℝ) (σ : Spin) :
    fockInner (orbitalCreate u σ vacuumState) (orbitalCreate v σ (vacuumState : FockSpace M)) =
      ((∑ m : M, u m * v m : ℝ) : ℂ) := by
  rw [fockInner_orbitalCreate_left]; simp only [annihilateOp_orbitalCreate_vacuum, ↓reduceIte,
    fockInner_smul_right, fockInner_vacuumState_self, mul_one, ofReal_sum, ofReal_mul]

/-- Squared norm of a two-electron opposite-spin orbital state `c†(u, ↑) c†(v, ↓) |0⟩`. -/
theorem fockInner_twoOrbital_self [DecidableEq M] (u v : M → ℝ) :
    fockInner (orbitalCreate u .up (orbitalCreate v .down vacuumState))
        (orbitalCreate u .up (orbitalCreate v .down (vacuumState : FockSpace M))) =
      (((∑ m : M, u m ^ 2) * (∑ m : M, v m ^ 2) : ℝ) : ℂ) := by
  rw [fockInner_orbitalCreate_left]; simp_rw [show ∀ m, annihilateOp m .up (orbitalCreate u .up
      (orbitalCreate v .down vacuumState)) = (u m : ℂ) • orbitalCreate v .down
      (vacuumState : FockSpace M) from fun m ↦ by
    rw [annihilateOp_orbitalCreate_same, annihilateOp_orbitalCreate_vacuum]; simp,
    fockInner_smul_right, fockInner_oneOrbital_self, ← ofReal_mul, ← ofReal_sum]
  congr 1; simp_rw [← mul_assoc, ← Finset.sum_mul, sq]

private lemma fockInner_spinOp_left (m : M) (i : Fin 3) (φ ψ : FockSpace M) :
    fockInner (spinOp m i φ) ψ = fockInner φ (spinOp m i ψ) := by
  simp only [spinOp_def_priv, LinearMap.smul_apply, LinearMap.sum_apply, fockInner_smul_left,
    fockInner_smul_right, conj_ofReal, fockInner_sum_left, fockInner_sum_right]
  refine congrArg _ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [mul_apply_eq_comp]
  rw [fockInner_createOp_left, fockInner_conj_symm φ (createOp m ν (annihilateOp m μ ψ)),
    fockInner_createOp_left, fockInner_conj_symm (annihilateOp m μ ψ) (annihilateOp m ν φ),
    Complex.conj_conj]
  have hH := (TauCeti.isHermitian_pauli (Pi.single i (1 : ℝ))).apply ν.toFin μ.toFin
  simp only [Complex.star_def] at hH
  rw [hH]

/-- Total spin-squared expectation value on a two-electron opposite-spin orbital state
`φ = c†(u, ↑) c†(v, ↓) |0⟩`: `⟪φ, S² φ⟫ = (∑ u²)(∑ v²) - (∑ u v)²`. -/
theorem fockInner_twoOrbital_spinSq [DecidableEq M] (u v : M → ℝ) :
    fockInner (orbitalCreate u .up (orbitalCreate v .down vacuumState))
        (totalSpinSq M (orbitalCreate u .up (orbitalCreate v .down
          (vacuumState : FockSpace M)))) =
      (((∑ m : M, u m ^ 2) * (∑ m : M, v m ^ 2) - (∑ m : M, u m * v m) ^ 2 : ℝ) : ℂ) := by
  set φ := orbitalCreate u .up (orbitalCreate v .down (vacuumState : FockSpace M))
  set ψp := orbitalCreate u .up (orbitalCreate v .up (vacuumState : FockSpace M))
  set ψm := orbitalCreate u .down (orbitalCreate v .down (vacuumState : FockSpace M))
  have hdn (τ : Spin) : (∑ m : M, createOp m τ (annihilateOp m .down φ)) =
      orbitalCreate u .up (orbitalCreate v τ vacuumState) := by
    simp_rw [show ∀ m, annihilateOp m .down φ = -((v m : ℂ) • orbitalCreate u .up vacuumState) from
      fun m ↦ by dsimp only [φ]; rw [annihilateOp_orbitalCreate_ne m u (by decide),
        annihilateOp_orbitalCreate_vacuum]; simp,
      map_neg, map_smul, orbitalCreate_def, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, ← mul_apply_eq_comp, Finset.smul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [smul_smul, smul_smul, mul_comm (v b : ℂ), eq_neg_of_add_eq_zero_left
        (createOp_mul_createOp_add_swap a b .up τ), LinearMap.neg_apply, smul_neg]
  have hup (τ : Spin) : (∑ m : M, createOp m τ (annihilateOp m .up φ)) =
      orbitalCreate u τ (orbitalCreate v .down vacuumState) := by
    simp_rw [show ∀ m, annihilateOp m .up φ = (u m : ℂ) • orbitalCreate v .down vacuumState from
      fun m ↦ by dsimp only [φ]; rw [annihilateOp_orbitalCreate_same,
        annihilateOp_orbitalCreate_vacuum]; simp,
      map_smul, ← LinearMap.smul_apply, ← LinearMap.sum_apply, ← orbitalCreate_def]
  have hsp (i : Fin 3) : totalSpinComp M i φ = ((1 / 2 : ℝ) : ℂ) • ∑ m : M, ∑ μ : Spin,
      ∑ ν : Spin, (TauCeti.pauli (Pi.single i 1) μ.toFin ν.toFin) •
        createOp m μ (annihilateOp m ν φ) := by
    simp [totalSpinComp_def_priv, spinOp_def_priv, Finset.smul_sum]
  have hc0 : totalSpinComp M 0 φ = ((1 / 2 : ℝ) : ℂ) • (ψp + ψm) := by
    simp [hsp, ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two,
      spinEquivFinTwo_symm_apply, TauCeti.pauli_apply, Finset.sum_add_distrib, hdn .up,
      hup .down, ψp, ψm]; abel
  have hc1 : totalSpinComp M 1 φ = ((1 / 2 : ℝ) : ℂ) • ((-I) • ψp + I • ψm) := by
    simp [hsp, ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two,
      spinEquivFinTwo_symm_apply, TauCeti.pauli_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, hdn .up, hup .down, ψp, ψm]; abel
  have hc2 : totalSpinComp M 2 φ = 0 := by
    simp [hsp, ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two,
      spinEquivFinTwo_symm_apply, TauCeti.pauli_apply, Finset.sum_add_distrib, hup .up, hdn .down]
  have hsq (i : Fin 3) : fockInner φ (totalSpinComp M i (totalSpinComp M i φ)) =
      fockInner (totalSpinComp M i φ) (totalSpinComp M i φ) := by
    conv_lhs => rw [totalSpinComp_def_priv, LinearMap.sum_apply, fockInner_sum_right]
    rw [Finset.sum_congr rfl fun m _ ↦ (fockInner_spinOp_left m i _ _).symm,
      ← fockInner_sum_left, ← LinearMap.sum_apply, ← totalSpinComp_def_priv]
  have hsame (σ : Spin) : fockInner (orbitalCreate u σ (orbitalCreate v σ vacuumState))
      (orbitalCreate u σ (orbitalCreate v σ (vacuumState : FockSpace M))) =
      (((∑ m : M, u m ^ 2) * (∑ m : M, v m ^ 2) - (∑ m : M, u m * v m) ^ 2 : ℝ) : ℂ) := by
    rw [fockInner_orbitalCreate_left]
    have hact (m : M) : annihilateOp m σ (orbitalCreate u σ (orbitalCreate v σ
        (vacuumState : FockSpace M))) = (u m : ℂ) • orbitalCreate v σ vacuumState +
        ((-v m : ℝ) : ℂ) • orbitalCreate u σ vacuumState := by
      rw [annihilateOp_orbitalCreate_same, annihilateOp_orbitalCreate_vacuum]
      simp [sub_eq_add_neg]
    simp_rw [hact, fockInner_add_right, fockInner_smul_right, fockInner_oneOrbital_self]
    simp only [mul_add, ← ofReal_mul, Finset.sum_add_distrib,
      ← ofReal_sum, ← ofReal_add]
    congr 1; simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul,
      sq, sub_eq_add_neg, mul_comm (v _) (u _)]
  have hop1 : fockInner ψp ψm = 0 := by
    rw [fockInner_orbitalCreate_left]; exact Finset.sum_eq_zero fun m _ ↦ by
      rw [annihilateOp_orbitalCreate_ne m u (by decide), annihilateOp_orbitalCreate_vacuum]
      simp [fockInner_def_priv]
  have hop2 : fockInner ψm ψp = 0 := by rw [fockInner_conj_symm, hop1, map_zero]
  rw [totalSpinSq_def_priv, LinearMap.sum_apply, fockInner_sum_right]
  simp only [mul_apply_eq_comp, hsq, Fin.sum_univ_three, hc0, hc1, hc2, fockInner_zero_right,
    add_zero, fockInner_add_left, fockInner_add_right, fockInner_smul_left, fockInner_smul_right,
    conj_ofReal, map_neg, Complex.conj_I, hop1, hop2, zero_add]
  dsimp only [ψp, ψm]; rw [hsame, hsame, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl]
  ring_nf; rw [Complex.I_sq]; ring

private lemma totalNumOp_orbitalCreate (u : M → ℝ) (σ : Spin) (ψ : FockSpace M) :
    totalNumOp M (orbitalCreate u σ ψ) =
      orbitalCreate u σ (totalNumOp M ψ) + orbitalCreate u σ ψ := by
  have hs (m m' σ') : (numOp m' σ' : FockOp M) * createOp m σ = createOp m σ * numOp m' σ' +
      if m' = m ∧ σ' = σ then createOp m σ else 0 := by
    have h2 := createOp_mul_annihilateOp_add_swap (M := M) m m' σ σ'
    simp only [Prod.mk.injEq, @eq_comm M m m', @eq_comm Spin σ σ'] at h2
    rw [numOp_def, mul_assoc, eq_sub_of_add_eq' h2, mul_sub, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (createOp_mul_createOp_add_swap (M := M) m' m σ' σ)]
    by_cases hm' : m' = m <;> by_cases hσ' : σ' = σ <;>
      simp [hm', hσ', add_comm, sub_eq_add_neg, mul_assoc]
  have hmul (m : M) : totalNumOp M * createOp m σ = createOp m σ * (totalNumOp M + 1) := by
    rw [totalNumOp_def_priv, Finset.sum_mul, mul_add, mul_one, Finset.mul_sum]
    simp_rw [siteNumOp_def_priv, add_mul, mul_add, hs]
    cases σ <;> (simp [Finset.sum_add_distrib]; abel)
  simp only [orbitalCreate_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h := LinearMap.congr_fun (hmul m) ψ
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self] at h
  rw [map_smul, h, map_add, smul_add]
end TwoOrbital

/-! ### Seven-Plaquette Ring Geometry on the Periodic Torus (`3 ≤ L₁`, `3 ≤ L₂`) -/

section RingGeometry
/-- Seven-plaquette cluster `i ↦ R_i` centered at `R₀`: index `0` is `R₀` and `i.succ` is
`fNeighbor R₀ i`. -/
def ringCell {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) : Fin 7 → FCell L₁ L₂ := Fin.cases R₀ (fNeighbor R₀)
/-- Definitional expansion of `ringCell`. -/
lemma ringCell_def {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) :
    ringCell R₀ = Fin.cases R₀ (fNeighbor R₀) := by exact rfl
/-- Zero index of `ringCell R₀` is the center plaquette `R₀`. -/
@[simp] lemma ringCell_zero {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) : ringCell R₀ 0 = R₀ := by
  simp [ringCell]
/-- Successor index of `ringCell R₀` is the `i`-th nearest neighbor `fNeighbor R₀ i`. -/
@[simp] lemma ringCell_succ {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) (i : Fin 6) :
    ringCell R₀ i.succ = fNeighbor R₀ i := by simp [ringCell]
private lemma zmod_add_int_eq_iff {L : ℕ} (hL : 3 ≤ L) (x : ZMod L) {a b : ℤ}
    (h1 : -2 ≤ a - b) (h2 : a - b ≤ 2) : x + (a : ZMod L) = x + (b : ZMod L) ↔ a = b :=
  ⟨fun h ↦ by_contra fun hne ↦ by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) (Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) L).mp (by push_cast; linear_combination h)))
    omega, fun h ↦ by subst h; rfl⟩
private def ringStep : Fin 7 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (-1, 1)
  | 4 => (-1, 0) | 5 => (0, -1) | 6 => (1, -1)
private def hexStep : Fin 6 → Sublattice × ℤ × ℤ
  | 0 => (.A, 0, 0) | 1 => (.B, 0, 0) | 2 => (.A, -1, 1)
  | 3 => (.B, -1, 0) | 4 => (.A, -1, 0) | 5 => (.B, 0, -1)
private def stepMatch (i : Fin 7) (j k : Fin 6) : Bool :=
  decide ((hexStep j).1 = (hexStep k).1) &&
    decide ((ringStep i).1 + (hexStep j).2.1 = (hexStep k).2.1) &&
    decide ((ringStep i).2 + (hexStep j).2.2 = (hexStep k).2.2)
private lemma ringStep_bounds (i : Fin 7) : -1 ≤ (ringStep i).1 ∧ (ringStep i).1 ≤ 1 ∧
    -1 ≤ (ringStep i).2 ∧ (ringStep i).2 ≤ 1 := by fin_cases i <;> decide
private lemma hexStep_bounds (j : Fin 6) : -1 ≤ (hexStep j).2.1 ∧ (hexStep j).2.1 ≤ 0 ∧
    ((hexStep j).1 = .A → 0 ≤ (hexStep j).2.2 ∧ (hexStep j).2.2 ≤ 1) ∧
    ((hexStep j).1 = .B → -1 ≤ (hexStep j).2.2 ∧ (hexStep j).2.2 ≤ 0) := by fin_cases j <;> decide
private lemma ringCell_eq_step {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) (i : Fin 7) :
    ringCell R₀ i = (R₀.1 + ((ringStep i).1 : ZMod L₁), R₀.2 + ((ringStep i).2 : ZMod L₂)) := by
  induction i using Fin.cases with
  | zero => simp [ringStep]
  | succ j => rw [ringCell_succ]; fin_cases j <;> simp [ringStep, sub_eq_add_neg]
private lemma hexVertex_eq_step {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (j : Fin 6) : hexVertex R j =
    ((hexStep j).1, (R.1 + ((hexStep j).2.1 : ZMod L₁), R.2 + ((hexStep j).2.2 : ZMod L₂))) := by
  fin_cases j <;> simp [hexStep, sub_eq_add_neg]
private lemma ringCell_injective {L₁ L₂ : ℕ} (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (R₀ : FCell L₁ L₂) : Function.Injective (ringCell R₀) := fun i j hij ↦ by
  rw [ringCell_eq_step, ringCell_eq_step, Prod.ext_iff] at hij
  have := ringStep_bounds i; have := ringStep_bounds j
  have h1 := (zmod_add_int_eq_iff hL₁ R₀.1 (by omega) (by omega)).mp hij.1
  have h2 := (zmod_add_int_eq_iff hL₂ R₀.2 (by omega) (by omega)).mp hij.2
  fin_cases i <;> fin_cases j <;> simp only [ringStep] at h1 h2 <;> first | rfl | omega
private lemma hexVertex_ringCell_eq_hexVertex_iff {L₁ L₂ : ℕ} (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (R₀ : FCell L₁ L₂) (i : Fin 7) (j k : Fin 6) :
    hexVertex R₀ k = hexVertex (ringCell R₀ i) j ↔ stepMatch i j k = true := by
  rw [eq_comm]; simp only [stepMatch, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    hexVertex_eq_step, ringCell_eq_step, Prod.mk.injEq, add_assoc]
  refine ⟨fun ⟨hs, hx, hy⟩ ↦ ?_, fun ⟨hs, hx, hy⟩ ↦ ⟨hs,
    by simpa [← Int.cast_add] using congrArg (fun z : ℤ ↦ R₀.1 + (z : ZMod L₁)) hx,
    by simpa [← Int.cast_add] using congrArg (fun z : ℤ ↦ R₀.2 + (z : ZMod L₂)) hy⟩⟩
  have := ringStep_bounds i; have := hexStep_bounds j; have := hexStep_bounds k
  have hb₂ : -2 ≤ ((ringStep i).2 + (hexStep j).2.2) - (hexStep k).2.2 ∧
      ((ringStep i).2 + (hexStep j).2.2) - (hexStep k).2.2 ≤ 2 := by
    cases hk1 : (hexStep k).1 <;> rw [hk1] at hs <;> simp_all <;> omega
  exact ⟨hs, (zmod_add_int_eq_iff hL₁ R₀.1 (by omega) (by omega)).mp (by push_cast; exact hx),
    (zmod_add_int_eq_iff hL₂ R₀.2 hb₂.1 hb₂.2).mp (by push_cast; exact hy)⟩

/-- Destructive interference of the seven-plaquette loop superposition on every honeycomb vertex
of the central plaquette `R₀` (`3 ≤ L₁`, `3 ≤ L₂`). -/
theorem sum_ringCell_lowerLoopWavefn_hexVertex {L₁ L₂ : ℕ} (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (R₀ : FCell L₁ L₂) (k : Fin 6) (o : POrbital) :
    (∑ i : Fin 7, lowerLoopWavefn (ringCell R₀ i) (.pSite (hexVertex R₀ k) o)) = 0 := by
  have hev : (uPerpVec 0).1 + (uPerpVec 2).1 + (uPerpVec 4).1 = 0 ∧
      (uPerpVec 0).2 + (uPerpVec 2).2 + (uPerpVec 4).2 = 0 := by
    rw [uPerpVec_zero, uPerpVec_two, uPerpVec_four]; constructor <;> ring
  have hod : (uPerpVec 1).1 + (uPerpVec 3).1 + (uPerpVec 5).1 = 0 ∧
      (uPerpVec 1).2 + (uPerpVec 3).2 + (uPerpVec 5).2 = 0 := by
    rw [uPerpVec_one, uPerpVec_three, uPerpVec_five]; constructor <;> ring
  cases o <;> simp only [lowerLoopWavefn_def, ← Finset.mul_sum]
  all_goals
    simp_rw [hexVertex_ringCell_eq_hexVertex_iff hL₁ hL₂ R₀ _ _ k]; rw [Fin.sum_univ_seven]
    fin_cases k <;> simp only [Fin.sum_univ_six, stepMatch, hexStep, ringStep, decide_true,
      Bool.and_true, ↓reduceIte, add_zero, zero_add] <;> norm_num <;> linarith

private lemma sum_ringCell_lowerLoopWavefn_outer_ne_zero {L₁ L₂ : ℕ} (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (R₀ : FCell L₁ L₂) :
    (∑ i : Fin 7, lowerLoopWavefn (ringCell R₀ i) (.pSite (.A, (R₀.1 + 1, R₀.2)) .py)) ≠ 0 := by
  have hy_eq (i : Fin 7) (j : Fin 6)
      (hij : (.A, (R₀.1 + 1, R₀.2)) = hexVertex (ringCell R₀ i) j) :
      (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 4) := by
    rw [hexVertex_eq_step, ringCell_eq_step, Prod.mk.injEq, Prod.mk.injEq] at hij
    have := ringStep_bounds i; have hj := hexStep_bounds j
    have hy := (zmod_add_int_eq_iff hL₂ R₀.2 (a := (ringStep i).2 + (hexStep j).2.2) (b := 0)
      (by have := hj.2.2.1 hij.1.symm; omega) (by have := hj.2.2.1 hij.1.symm; omega)).mp
      (by push_cast; simpa [add_assoc] using hij.2.2.symm)
    have hx : (ringStep i).1 + (hexStep j).2.1 = 1 ∨ (ringStep i).1 + (hexStep j).2.1 = -2 := by
      by_contra hne; push Not at hne; have := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega))
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ((ringStep i).1 +
          (hexStep j).2.1 - 1) L₁).mp (by push_cast; linear_combination -hij.2.1))); omega
    have hs := hij.1.symm; fin_cases i <;> fin_cases j <;> simp [ringStep, hexStep] at hs hy hx ⊢
  let g (i : Fin 7) (j : Fin 6) : ℝ := (-1 : ℝ) ^ j.val *
    if (.A, (R₀.1 + 1, R₀.2)) = hexVertex (ringCell R₀ i) j then (uPerpVec j).2 else 0
  have hg0 {i j} (h : ¬(i = 1 ∧ j = 0 ∨ i = 4 ∧ j = 4)) : g i j = 0 := by
    dsimp [g]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd (hy_eq i j hm) h, mul_zero]
  have h1 : (∑ j : Fin 6, g 1 j) = 1 := by
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ hg0 (by simp [hj])) (by simp)]
    simp [g, ringCell_eq_step, ringStep, uPerpVec_zero]
  have h4 : -(1 / 2 : ℝ) ≤ ∑ j : Fin 6, g 4 j := by
    rw [Finset.sum_eq_single 4 (fun j _ hj ↦ hg0 (by simp [hj])) (by simp)]
    dsimp [g]; simp only [uPerpVec_four]; split_ifs <;> norm_num
  have hle : (1 / 2 : ℝ) ≤ ∑ i : Fin 7, ∑ j : Fin 6, g i j := by
    have hzero (i : Fin 7) (hi1 : i ≠ 1) (hi4 : i ≠ 4) : (∑ j : Fin 6, g i j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hg0 (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
    rw [Fin.sum_univ_seven, hzero 0 (by decide) (by decide), h1,
      hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide),
      hzero 5 (by decide) (by decide), hzero 6 (by decide) (by decide)]
    linarith
  dsimp only [g] at hle; simp only [lowerLoopWavefn_def, ← Finset.mul_sum]
  exact ne_of_gt (mul_pos (by positivity) (by linarith))
end RingGeometry

/-! ### Lower-Spin Cluster State and Dual-Operator Conditions (`Appendix A`) -/

section AppendixA
private lemma lowerLoopWavefn_mul_sum_ringCell {L₁ L₂ : ℕ} (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (R₀ : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) :
    lowerLoopWavefn R₀ m * ∑ i : Fin 7, lowerLoopWavefn (ringCell R₀ i) m = 0 := by
  cases m with | fSite _ => simp | pSite r o =>
    by_cases hr : ∃ k : Fin 6, r = hexVertex R₀ k
    · obtain ⟨k, rfl⟩ := hr; rw [sum_ringCell_lowerLoopWavefn_hexVertex hL₁ hL₂ R₀ k o, mul_zero]
    · push Not at hr; rw [lowerLoopWavefn_pSite_of_forall_ne R₀ r o hr, zero_mul]

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Two-electron lower-spin state `|Φ'_{R₀}⟩ = a†_{R₀, ↑} ∑_{i=0}^6 a†_{R_i, ↓} |0⟩` in the
lower flat band. -/
noncomputable def lowerSpinCounterexample (R₀ : FCell L₁ L₂) : FockSpace (OrbitalSite L₁ L₂) :=
  lowerLoopCreate R₀ .up (∑ i : Fin 7, lowerLoopCreate (ringCell R₀ i) .down vacuumState)
/-- Definitional expansion of `lowerSpinCounterexample`. -/
lemma lowerSpinCounterexample_def (R₀ : FCell L₁ L₂) : lowerSpinCounterexample R₀ =
    lowerLoopCreate R₀ .up (∑ i : Fin 7, lowerLoopCreate (ringCell R₀ i) .down vacuumState) := by
  exact rfl
private lemma lowerSpinCounterexample_eq_twoOrbital (R₀ : FCell L₁ L₂) :
    lowerSpinCounterexample R₀ = orbitalCreate (lowerLoopWavefn R₀) .up (orbitalCreate
      (fun m ↦ ∑ i : Fin 7, lowerLoopWavefn (ringCell R₀ i) m) .down vacuumState) := by
  rw [lowerSpinCounterexample_def, lowerLoopCreate_def, ← orbitalCreate_def]; congr 1
  simp only [lowerLoopCreate_def, orbitalCreate_def, LinearMap.sum_apply, LinearMap.smul_apply,
    ofReal_sum, Finset.sum_smul]; exact Finset.sum_comm

/-- Nonvanishing of `lowerSpinCounterexample R₀` for `3 ≤ L₁`, `3 ≤ L₂`. -/
theorem lowerSpinCounterexample_ne_zero (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂) (R₀ : FCell L₁ L₂) :
    lowerSpinCounterexample R₀ ≠ 0 := by
  rw [lowerSpinCounterexample_eq_twoOrbital, ne_eq, ← fockInner_self_eq_zero_iff,
    fockInner_twoOrbital_self, sum_lowerLoopWavefn_sq (by omega) (by omega) R₀, one_mul]
  have hm₀ := sq_pos_of_ne_zero (sum_ringCell_lowerLoopWavefn_outer_ne_zero hL₁ hL₂ R₀)
  exact_mod_cast (lt_of_lt_of_le hm₀ (Finset.single_le_sum (f := fun m ↦ (∑ i : Fin 7,
    lowerLoopWavefn (ringCell R₀ i) m) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))).ne'

/-- Total particle number of `lowerSpinCounterexample R₀` is `2`. -/
theorem totalNumOp_lowerSpinCounterexample (R₀ : FCell L₁ L₂) :
    totalNumOp (OrbitalSite L₁ L₂) (lowerSpinCounterexample R₀) =
      (2 : ℂ) • lowerSpinCounterexample R₀ := by
  rw [lowerSpinCounterexample_eq_twoOrbital, totalNumOp_orbitalCreate, totalNumOp_orbitalCreate]
  simp [totalNumOp_def_priv, siteNumOp_def_priv, numOp_def, annihilateOp_vac]; module

/-- `lowerSpinCounterexample R₀` is an eigenstate of `H_K^p + H_μ` with energy
`2 * (-3 / 2 * t_p - μ_p)`. -/
theorem kineticP_chemPotHam_lowerSpinCounterexample (t_p μ_p μ_f : ℝ) (R₀ : FCell L₁ L₂) :
    ((kineticP t_p + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
        (lowerSpinCounterexample R₀) =
      ((2 * (-3 / 2 * t_p - μ_p) : ℝ) : ℂ) • lowerSpinCounterexample R₀ := by
  set H : FockOp (OrbitalSite L₁ L₂) := kineticP t_p + chemPotHam μ_p μ_f
  set E : ℂ := ((-3 / 2 * t_p - μ_p : ℝ) : ℂ)
  let S := commSpanSub (OrbitalSite L₁ L₂) .up
  have hcomm : H * lowerLoopCreate R₀ .up - lowerLoopCreate R₀ .up * H =
      E • lowerLoopCreate R₀ .up := by
    have hp (r₁ r₂ : PSite L₁ L₂) (d₁ d₂ : ℝ × ℝ) (τ : Spin) :
        pProjCreate r₁ d₁ τ * pProjAnnihilate r₂ d₂ τ ∈ S := by
      simp only [pProjCreate_def, pProjAnnihilate_def, pCreate_def, pAnnihilate_def, add_mul,
        mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
      refine S.add_mem (S.add_mem ?_ ?_) (S.add_mem ?_ ?_) <;>
        exact S.smul_mem _ (S.smul_mem _ (commSpanSub_pair _ _ τ .up))
    have hH : H ∈ S := S.add_mem (by rw [kineticP_def]; exact S.smul_mem _ (S.sum_mem fun _ _ ↦
      S.sum_mem fun _ _ ↦ S.sum_mem fun _ _ ↦ S.add_mem (hp _ _ _ _ _) (hp _ _ _ _ _))) (by
      simp only [chemPotHam_def, totalNumP_def, totalNumF_def, pNumOp_def, fNumOp_def, numOp_def]
      exact S.sub_mem (S.neg_mem (S.smul_mem _ (S.sum_mem fun _ _ ↦ S.sum_mem fun _ _ ↦
        S.sum_mem fun _ _ ↦ commSpanSub_pair _ _ _ .up))) (S.smul_mem _ (S.sum_mem fun _ _ ↦
        S.sum_mem fun _ _ ↦ commSpanSub_pair _ _ _ .up)))
    have h1 : H * lowerLoopCreate R₀ .up - lowerLoopCreate R₀ .up * H ∈
        Submodule.span ℂ (Set.range fun z : OrbitalSite L₁ L₂ ↦ createOp z .up) := by
      rw [lowerLoopCreate_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun m _ ↦ by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ (hH m)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.sub_mem _ h1
      (show E • lowerLoopCreate R₀ .up ∈
          Submodule.span ℂ (Set.range fun z : OrbitalSite L₁ L₂ ↦ createOp z .up) from by
        rw [lowerLoopCreate_def, Finset.smul_sum]; exact Submodule.sum_mem _ fun m _ ↦
          Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))))
    have hvac : H (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 := by
      simp [H, kineticP_def, chemPotHam_def, totalNumP_def, totalNumF_def, pNumOp_def, fNumOp_def,
        numOp_def, pProjAnnihilate_def, pAnnihilate_def, annihilateOp_vac]
    have hc0 (x) : c x = 0 := by
      have hx := congrArg (annihilateOp x .up) (show (∑ z : OrbitalSite L₁ L₂,
          c z • createOp z .up) vacuumState = 0 from by
        rw [hc]; simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hvac,
          map_zero, sub_zero, ← lowerLoopState_def]
        exact sub_eq_zero.mpr (kineticP_lowerLoopState t_p μ_p μ_f R₀ .up))
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        annihilateOp_createOp_vacuum, and_true, map_zero, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hx
      exact (smul_eq_zero.mp hx).resolve_right vacuumState_ne_zero
    rw [Finset.sum_eq_zero fun x _ ↦ by rw [hc0 x, zero_smul]] at hc; exact sub_eq_zero.mp hc.symm
  have hsum : H (∑ i : Fin 7, lowerLoopCreate (ringCell R₀ i) .down vacuumState) =
      E • ∑ i : Fin 7, lowerLoopCreate (ringCell R₀ i) .down
        (vacuumState : FockSpace (OrbitalSite L₁ L₂)) := by
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [← lowerLoopState_def] using
      kineticP_lowerLoopState t_p μ_p μ_f (ringCell R₀ i) .down
  have hc := LinearMap.congr_fun hcomm (∑ i : Fin 7, lowerLoopCreate (ringCell R₀ i) .down
    vacuumState)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hc
  rw [lowerSpinCounterexample_def, eq_add_of_sub_eq hc, hsum, map_smul, ← add_smul]
  congr 1; dsimp only [E]; push_cast; ring

private lemma annihilateOp_up_down_lowerSpinCounterexample (m₁ m₂ : OrbitalSite L₁ L₂)
    (R₀ : FCell L₁ L₂) :
    annihilateOp m₁ .up (annihilateOp m₂ .down (lowerSpinCounterexample R₀)) =
      -((lowerLoopWavefn R₀ m₁ * ∑ i : Fin 7, lowerLoopWavefn (ringCell R₀ i) m₂ : ℝ) : ℂ) •
        vacuumState := by
  rw [lowerSpinCounterexample_eq_twoOrbital, annihilateOp_orbitalCreate_ne m₂ _ (by decide),
    annihilateOp_orbitalCreate_vacuum]
  simp only [↓reduceIte, map_smul, annihilateOp_orbitalCreate_vacuum, smul_smul, ← neg_smul]
  congr 1; push_cast; ring

/-- `lowerSpinCounterexample R₀` has zero Hubbard interaction energy `H_U' |Φ'⟩ = 0` for
`3 ≤ L₁`, `3 ≤ L₂`. -/
theorem hubbardNormalHam_lowerSpinCounterexample (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (U_p U_f : ℝ) (R₀ : FCell L₁ L₂) :
    hubbardNormalHam U_p U_f (lowerSpinCounterexample R₀) = 0 := by
  have hvan (m : OrbitalSite L₁ L₂) :
      (numOp m .up * numOp m .down) (lowerSpinCounterexample R₀) = 0 := by
    rw [hubbardPairOp_apply_eq_zero_iff, annihilateOp_up_down_lowerSpinCounterexample,
      lowerLoopWavefn_mul_sum_ringCell hL₁ hL₂ R₀ m]; simp
  rw [hubbardNormalHam_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  simp [LinearMap.sum_apply, pNumOp_def, fNumOp_def, hvan]

/-- `lowerSpinCounterexample R₀` has zero Hund's coupling energy `H_J |Φ'⟩ = 0` for
`3 ≤ L₁`, `3 ≤ L₂`. -/
theorem hundHam_lowerSpinCounterexample (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (J : ℝ) (R₀ : FCell L₁ L₂) : hundHam J (lowerSpinCounterexample R₀) = 0 := by
  rw [hundHam_eq_sum_singlet, LinearMap.smul_apply, LinearMap.sum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_)
  suffices h0 : singletAnnihilate (.pSite r .px) (.pSite r .py)
      (lowerSpinCounterexample R₀) = 0 by rw [mul_apply_eq_comp, h0, map_zero]
  rw [singletAnnihilate_def, LinearMap.sub_apply, mul_apply_eq_comp, eq_neg_of_add_eq_zero_left
      (annihilateOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) _ _ .down .up),
    LinearMap.neg_apply, mul_apply_eq_comp, sub_neg_eq_add,
    annihilateOp_up_down_lowerSpinCounterexample, annihilateOp_up_down_lowerSpinCounterexample]
  by_cases hr : ∃ k : Fin 6, r = hexVertex R₀ k
  · obtain ⟨k, rfl⟩ := hr; simp [sum_ringCell_lowerLoopWavefn_hexVertex hL₁ hL₂ R₀ k]
  · push Not at hr; simp [lowerLoopWavefn_pSite_of_forall_ne R₀ r _ hr]

/-- First algebraic interaction condition operator on seven plaquette dual modes. -/
def r1CondPxOp {M : Type*} (b : Fin 7 → Spin → FockOp M) : FockOp M :=
  b 1 .up * b 1 .down + b 6 .up * b 6 .down - (b 1 .up * b 6 .down - b 1 .down * b 6 .up)
/-- Second algebraic interaction condition operator on seven plaquette dual modes. -/
def r1CondPyOp {M : Type*} (b : Fin 7 → Spin → FockOp M) : FockOp M :=
  (4 : ℂ) • (b 0 .up * b 0 .down) + b 1 .up * b 1 .down + b 6 .up * b 6 .down +
    (b 1 .up * b 6 .down - b 1 .down * b 6 .up) - (2 : ℂ) • (b 0 .up * b 6 .down -
    b 0 .down * b 6 .up) - (2 : ℂ) • (b 0 .up * b 1 .down - b 0 .down * b 1 .up)
/-- Third algebraic interaction condition operator on seven plaquette dual modes. -/
def r1CondHundOp {M : Type*} (b : Fin 7 → Spin → FockOp M) : FockOp M :=
  b 1 .up * b 1 .down - b 6 .up * b 6 .down +
    (b 0 .up * b 6 .down - b 0 .down * b 6 .up) - (b 0 .up * b 1 .down - b 0 .down * b 1 .up)
/-- Definitional expansion of `r1CondPxOp`. -/
lemma r1CondPxOp_def {M : Type*} (b : Fin 7 → Spin → FockOp M) : r1CondPxOp b =
    b 1 .up * b 1 .down + b 6 .up * b 6 .down - (b 1 .up * b 6 .down - b 1 .down * b 6 .up) := by
  exact rfl
/-- Definitional expansion of `r1CondPyOp`. -/
lemma r1CondPyOp_def {M : Type*} (b : Fin 7 → Spin → FockOp M) : r1CondPyOp b = (4 : ℂ) •
    (b 0 .up * b 0 .down) + b 1 .up * b 1 .down + b 6 .up * b 6 .down + (b 1 .up * b 6 .down -
    b 1 .down * b 6 .up) - (2 : ℂ) • (b 0 .up * b 6 .down - b 0 .down * b 6 .up) - (2 : ℂ) •
    (b 0 .up * b 1 .down - b 0 .down * b 1 .up) := by exact rfl
/-- Definitional expansion of `r1CondHundOp`. -/
lemma r1CondHundOp_def {M : Type*} (b : Fin 7 → Spin → FockOp M) : r1CondHundOp b =
    b 1 .up * b 1 .down - b 6 .up * b 6 .down + (b 0 .up * b 6 .down - b 0 .down * b 6 .up) -
    (b 0 .up * b 1 .down - b 0 .down * b 1 .up) := by exact rfl

/-- For any canonical dual operators `b` and creation operators `aDag` on the seven-plaquette
cluster, the state `aDag 0 .up (∑ i, aDag i .down |0⟩)` is annihilated by all three interaction
conditions. -/
theorem r1conds_annihilate {M : Type*} [DecidableEq M] (aDag b : Fin 7 → Spin → FockOp M)
    (hcar : ∀ (i j : Fin 7) (σ σ' : Spin),
      b i σ * aDag j σ' + aDag j σ' * b i σ = if i = j ∧ σ = σ' then 1 else 0)
    (hanti : ∀ (i j : Fin 7) (σ σ' : Spin), b i σ * b j σ' + b j σ' * b i σ = 0)
    (hvac : ∀ (i : Fin 7) (σ : Spin), b i σ (vacuumState : FockSpace M) = 0) :
    r1CondPxOp b (aDag 0 .up (∑ i : Fin 7, aDag i .down vacuumState)) = 0 ∧
      r1CondPyOp b (aDag 0 .up (∑ i : Fin 7, aDag i .down vacuumState)) = 0 ∧
      r1CondHundOp b (aDag 0 .up (∑ i : Fin 7, aDag i .down vacuumState)) = 0 := by
  set φ : FockSpace M := aDag 0 .up (∑ i : Fin 7, aDag i .down vacuumState)
  have hbv (i j : Fin 7) (σ σ' : Spin) : b i σ (aDag j σ' (vacuumState : FockSpace M)) =
      if i = j ∧ σ = σ' then vacuumState else 0 := by
    have h := LinearMap.congr_fun (hcar i j σ σ') (vacuumState : FockSpace M)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hvac, map_zero, add_zero] at h
    rw [h]; split_ifs <;> simp
  have hdn (k : Fin 7) : b k .down φ = -aDag 0 .up vacuumState := by
    have hc := LinearMap.congr_fun (hcar k 0 .down .up) (∑ i : Fin 7, aDag i .down vacuumState)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, reduceCtorEq, and_false, ↓reduceIte,
      LinearMap.zero_apply] at hc
    dsimp only [φ]; rw [eq_neg_of_add_eq_zero_left hc, map_sum]; simp [hbv]
  have hud (j k : Fin 7) : (b j .up * b k .down) φ =
      if j = 0 then -(vacuumState : FockSpace M) else 0 := by
    rw [mul_apply_eq_comp, hdn k, map_neg, hbv]; simp only [and_true]; split_ifs <;> simp
  have hdu (j k : Fin 7) : (b j .down * b k .up) φ =
      if k = 0 then (vacuumState : FockSpace M) else 0 := by
    have h := LinearMap.congr_fun (hanti j k .down .up) φ
    rw [LinearMap.add_apply, LinearMap.zero_apply] at h
    rw [eq_neg_of_add_eq_zero_left h, hud k j]; split_ifs <;> simp
  refine ⟨by simp [r1CondPxOp_def, hud, hdu], ?_, by simp [r1CondHundOp_def, hud, hdu]⟩
  simp only [r1CondPyOp_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    hud, hdu, ↓reduceIte, Fin.reduceEq, sub_zero, add_zero]; module

/-- Exact total spin-squared expectation ratio of `lowerSpinCounterexample R₀` for `3 ≤ L₁`,
`3 ≤ L₂`: `⟪Φ', S²_tot Φ'⟫ / ⟪Φ', Φ'⟫ = 1`. -/
theorem lowerSpinCounterexample_spinSq_ratio (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂) (R₀ : FCell L₁ L₂) :
    fockInner (lowerSpinCounterexample R₀)
        (totalSpinSq (OrbitalSite L₁ L₂) (lowerSpinCounterexample R₀)) /
      fockInner (lowerSpinCounterexample R₀) (lowerSpinCounterexample R₀) = 1 := by
  have hne : fockInner (lowerSpinCounterexample R₀) (lowerSpinCounterexample R₀) ≠ 0 :=
    (fockInner_self_eq_zero_iff _).not.mpr (lowerSpinCounterexample_ne_zero hL₁ hL₂ R₀)
  have huv : (∑ m : OrbitalSite L₁ L₂, lowerLoopWavefn R₀ m *
      ∑ i : Fin 7, lowerLoopWavefn (ringCell R₀ i) m) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ lowerLoopWavefn_mul_sum_ringCell hL₁ hL₂ R₀ m
  rw [lowerSpinCounterexample_eq_twoOrbital] at hne ⊢
  rw [fockInner_twoOrbital_spinSq, fockInner_twoOrbital_self, huv, zero_pow (by norm_num),
    sub_zero]; exact div_self (by rwa [fockInner_twoOrbital_self] at hne)

/-- The spin-squared expectation ratio of `lowerSpinCounterexample R₀` is strictly below the
triplet value `S(S+1) = 2` (`3 ≤ L₁`, `3 ≤ L₂`). -/
theorem lowerSpinCounterexample_spinSq_lt_triplet (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (R₀ : FCell L₁ L₂) :
    (fockInner (lowerSpinCounterexample R₀)
        (totalSpinSq (OrbitalSite L₁ L₂) (lowerSpinCounterexample R₀)) /
      fockInner (lowerSpinCounterexample R₀) (lowerSpinCounterexample R₀)).re < 2 := by
  rw [lowerSpinCounterexample_spinSq_ratio hL₁ hL₂ R₀, one_re]; norm_num
end AppendixA

/-! ### Formalization Note Witness Counterexamples (`README.md#formalization-notes`) -/

section FormalizationNoteWitnesses
/-- Naive `f`-orbital hopping operator obtained by adding `+ h.c.` to the already directed sum
over all six nearest neighbors. -/
noncomputable def kineticFDoubled {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (t_f : ℝ) :
    FockOp (OrbitalSite L₁ L₂) := (t_f : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ i : Fin 6,
  (fCreate (fNeighbor R i) σ * fAnnihilate R σ + fCreate R σ * fAnnihilate (fNeighbor R i) σ)
/-- Definitional expansion of `kineticFDoubled`. -/
lemma kineticFDoubled_def {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (t_f : ℝ) :
    (kineticFDoubled t_f : FockOp (OrbitalSite L₁ L₂)) = (t_f : ℂ) • ∑ R : FCell L₁ L₂,
      ∑ σ : Spin, ∑ i : Fin 6, (fCreate (fNeighbor R i) σ * fAnnihilate R σ +
        fCreate R σ * fAnnihilate (fNeighbor R i) σ) := by exact rfl
private lemma fockInner_fCreate_vacuum_fCreate {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (R' R : FCell L₁ L₂) (σ : Spin) : fockInner (fCreate R' σ vacuumState)
      (fCreate R σ vacuumState) = if R = R' then 1 else 0 := by
  rw [fCreate_def, fCreate_def, fockInner_createOp_left, annihilateOp_createOp_vacuum]
  by_cases hR : R = R' <;> simp [hR, fockInner_vacuumState_self, fockInner_zero_right]
private lemma erratum_ansatz_outer_zero {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂) (t_p t_f t_fp μ_p μ_f a b : ℝ) (R : FCell L₁ L₂)
    (σ : Spin) (E : ℂ)
    (heq : ((kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)))
        ((a : ℂ) • lowerLoopState R σ + (b : ℂ) • fCreate R σ vacuumState) =
      E • ((a : ℂ) • lowerLoopState R σ + (b : ℂ) • fCreate R σ vacuumState)) :
    -(t_fp / Real.sqrt 6) * a + t_f * b = 0 := by
  have hne : R ≠ fNeighbor R 0 := by simpa only [ringCell_zero, ringCell_succ] using
    (ringCell_injective hL₁ hL₂ R).ne (by decide : 0 ≠ (0 : Fin 6).succ)
  have hfl : fockInner (fCreate (fNeighbor R 0) σ vacuumState) (lowerLoopState R σ) = 0 := by
    rw [fCreate_def, fockInner_createOp_left, lowerLoopState_def, lowerLoopCreate_def,
      ← orbitalCreate_def, annihilateOp_orbitalCreate_vacuum]; simp [fockInner_zero_right]
  have hsum : fockInner (fCreate (fNeighbor R 0) σ vacuumState)
      (∑ j : Fin 6, fCreate (fNeighbor R j) σ vacuumState) = 1 := by
    rw [fockInner_sum_right, Finset.sum_eq_single 0 (fun j _ hj ↦ by
      rw [fockInner_fCreate_vacuum_fCreate, ite_eq_right_iff]
      intro h
      exact absurd (Fin.succ_inj.mp ((ringCell_injective hL₁ hL₂ R).eq_iff.mp
        (by simpa only [ringCell_succ] using h))) hj) (by simp)]
    simp [fockInner_fCreate_vacuum_fCreate]
  have hinner := congrArg (fockInner (fCreate (fNeighbor R 0) σ vacuumState)) heq
  rw [kineticHam_ansatz] at hinner
  simp only [fockInner_add_right, fockInner_smul_right, hfl, fockInner_fCreate_vacuum_fCreate,
    hne, ↓reduceIte, hsum, mul_zero, add_zero, zero_add, mul_one] at hinner
  exact ofReal_injective (by simpa [ofReal_add, ofReal_mul, ofReal_neg, ofReal_div] using hinner)

/-- Discrepancy witness: adding `+ h.c.` to `kineticF` doubles the `f`-hopping amplitude and
breaks the localized flat-band eigenstate equation at `L₁ = L₂ = 3`, `t_p = 5`, `t_f = 1`,
`t_fp = 4.5`, `μ_p = 0`. -/
theorem erratum_kineticF_doubled_hc : ∀ E : ℂ,
      ((kineticP (5 : ℝ) + kineticFDoubled (1 : ℝ) + kineticFP (4.5 : ℝ) +
          chemPotHam (0 : ℝ) (muFCrit 5 1 4.5 0) : FockOp (OrbitalSite 3 3)))
          (localizedState 1 4.5 (0, 0) .up) ≠ E • localizedState 1 4.5 (0, 0) .up := by
  intro E heq
  have hrev : (∑ R : FCell 3 3, ∑ σ : Spin, ∑ i : Fin 6,
      (fCreate R σ : FockOp (OrbitalSite 3 3)) * fAnnihilate (fNeighbor R i) σ) =
      ∑ R : FCell 3 3, ∑ σ : Spin, ∑ i : Fin 6, fCreate (fNeighbor R i) σ * fAnnihilate R σ := by
    simp_rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun (R, σ, i) ↦ (fNeighbor R i, σ, i + 3),
      fun (R, σ, i) ↦ (fNeighbor R i, σ, i + 3),
      fun (R, σ, i) ↦ by fin_cases i <;> simp,
      fun (R, σ, i) ↦ by fin_cases i <;> simp⟩ _ _ fun (R, σ, i) ↦ by
        fin_cases i <;> simp
  have h2 : (kineticFDoubled (1 : ℝ) : FockOp (OrbitalSite 3 3)) = kineticF 2 := by
    rw [kineticFDoubled_def, kineticF_def, show (2 : ℝ) = 2 * 1 by norm_num]
    simp only [Finset.sum_add_distrib]
    rw [hrev, ← two_smul ℂ, smul_smul]; congr 1; push_cast; ring
  have h0 := erratum_ansatz_outer_zero (L₁ := 3) (L₂ := 3) (by omega) (by omega) 5 2 4.5 0
    (muFCrit 5 1 4.5 0) (Real.sqrt 6 * 1 / normFactor 1 4.5) (4.5 / normFactor 1 4.5) (0, 0) .up
    E (by simpa only [h2, kineticHam_def, localizedState_eq_add] using heq)
  have hnf : normFactor 1 4.5 ≠ 0 := normFactor_ne_zero (Or.inl (by norm_num))
  field_simp [hnf] at h0; norm_num at h0

/-- Unweighted superposition missing the `√6` loop weight in the flat-band normalization. -/
noncomputable def unweightedLocalizedState {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) : FockSpace (OrbitalSite L₁ L₂) :=
  let n := Real.sqrt (t_f ^ 2 + t_fp ^ 2)
  ((t_f / n : ℝ) : ℂ) • lowerLoopState R σ + ((t_fp / n : ℝ) : ℂ) • fCreate R σ vacuumState
/-- Definitional expansion of `unweightedLocalizedState`. -/
lemma unweightedLocalizedState_def {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) : unweightedLocalizedState t_f t_fp R σ =
    ((t_f / Real.sqrt (t_f ^ 2 + t_fp ^ 2) : ℝ) : ℂ) • lowerLoopState R σ +
      ((t_fp / Real.sqrt (t_f ^ 2 + t_fp ^ 2) : ℝ) : ℂ) • fCreate R σ vacuumState := by
  exact rfl

/-- Discrepancy witness: omitting the `√6` weight in the flat-band superposition prevents it
from being an eigenstate of `H_K + H_μ` at `μ_f = muFCrit` for any `t_f, t_fp > 0` (`3 ≤ L₁`,
`3 ≤ L₂`). -/
theorem erratum_normFactor_unweighted {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂) {t_p t_f t_fp μ_p : ℝ} (ht_f : 0 < t_f) (ht_fp : 0 < t_fp)
    (R : FCell L₁ L₂) (σ : Spin) (E : ℂ) :
    ((kineticHam t_p t_f t_fp + chemPotHam μ_p (muFCrit t_p t_f t_fp μ_p) :
        FockOp (OrbitalSite L₁ L₂))) (unweightedLocalizedState t_f t_fp R σ) ≠
      E • unweightedLocalizedState t_f t_fp R σ := by
  intro heq; rw [unweightedLocalizedState_def] at heq
  have h0 := erratum_ansatz_outer_zero hL₁ hL₂ t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p)
    (t_f / Real.sqrt (t_f ^ 2 + t_fp ^ 2)) (t_fp / Real.sqrt (t_f ^ 2 + t_fp ^ 2)) R σ E heq
  have hs6 : (1 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr hs6))
    (by positivity : 0 < t_f * t_fp / Real.sqrt (t_f ^ 2 + t_fp ^ 2))).ne'
    (by linear_combination h0)

/-- Discrepancy witness: using `+ J / 2` instead of `- J / 2` in `μ_f^{(ph),c}` prevents
`localizedState t_f t_fp R σ` from being an eigenstate of `phSingleParticleHam` for any
`J > 0`, `t_f ≠ 0`, `t_fp ≠ 0` (`2 ≤ L₁`, `2 ≤ L₂`). -/
theorem erratum_muFCritPh_plus_half_J {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp μ_p U_p U_f J : ℝ}
    (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (hJ : 0 < J) (R : FCell L₁ L₂) (σ : Spin) (E : ℂ) :
    phSingleParticleHam t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p + U_f / 2 - U_p / 2 + J / 2)
        U_p U_f J (localizedState t_f t_fp R σ) ≠ E • localizedState t_f t_fp R σ := by
  intro heq
  have hnumF : totalNumF (localizedState t_f t_fp R σ) =
      ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) • fCreate R σ vacuumState := by
    have hl : totalNumF (lowerLoopState R σ) = 0 := by
      rw [lowerLoopState_def, lowerLoopCreate_def, ← orbitalCreate_def, totalNumF_def]
      simp [fNumOp_def, numOp_def, annihilateOp_orbitalCreate_vacuum]
    have hf : totalNumF (fCreate R σ vacuumState) = fCreate R σ vacuumState := by
      simp only [totalNumF_def, LinearMap.sum_apply, fNumOp_def, numOp_def, mul_apply_eq_comp,
        fCreate_def, annihilateOp_createOp_vacuum, OrbitalSite.fSite.injEq]
      rw [Finset.sum_eq_single R (fun _ _ h ↦ by simp [h.symm]) (by simp),
        Finset.sum_eq_single σ (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
    rw [localizedState_eq_add, map_add, map_smul, map_smul, hl, smul_zero, zero_add, hf]
  have hsub : (E - (phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℂ)) • localizedState t_f t_fp R σ =
      ((J * (t_fp / normFactor t_f t_fp) : ℝ) : ℂ) • fCreate R σ vacuumState := by
    have hact := heq.symm; set μf' := muFCrit t_p t_f t_fp (μ_p - U_p / 2 - J / 2)
    rw [phSingleParticleHam_eq_neg_singleParticleHam, show muFCrit t_p t_f t_fp μ_p + U_f / 2 -
        U_p / 2 + J / 2 - U_f / 2 = μf' + J by simp [μf', muFCrit_def]; ring,
      singleParticleHam_def, show -(kineticHam t_p t_f t_fp + chemPotHam (μ_p - U_p / 2 - J / 2)
          (μf' + J)) = -(kineticHam t_p t_f t_fp + chemPotHam (μ_p - U_p / 2 - J / 2) μf') +
        (J : ℂ) • (totalNumF : FockOp (OrbitalSite L₁ L₂)) from by ext; simp [chemPotHam_def]; ring,
      LinearMap.add_apply, LinearMap.neg_apply, kineticHam_localizedState_at_muFCrit ht_f,
      ← neg_smul, ← ofReal_neg, ← phFlatBandEnergy_def, LinearMap.smul_apply, hnumF, smul_smul,
      ← ofReal_mul] at hact
    rw [sub_smul, hact]; abel
  have hE0 := congrArg (annihilateOp (.pSite (hexVertex R 0) .py) σ) hsub
  rw [map_smul, localizedState_def, localizedCreate_def, ← orbitalCreate_def,
    annihilateOp_orbitalCreate_vacuum, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    localizedWavefn_hexVertex_py hL₁ hL₂, uPerpVec_zero, map_smul, fCreate_def,
    annihilateOp_createOp_vacuum] at hE0
  simp only [reduceCtorEq, false_and, ↓reduceIte, smul_zero, smul_smul, Fin.val_zero, pow_zero,
    one_mul, mul_one] at hE0
  have hE : E = (phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℂ) := sub_eq_zero.mp
    ((mul_eq_zero.mp ((smul_eq_zero.mp hE0).resolve_right vacuumState_ne_zero)).resolve_right
      (by exact_mod_cast div_ne_zero ht_f (normFactor_ne_zero (Or.inl ht_f))))
  have hfin := congrArg (fAnnihilate R σ) hsub
  simp only [hE, sub_self, zero_smul, map_zero, map_smul, fAnnihilate_def, fCreate_def,
    annihilateOp_createOp_vacuum, and_self, ↓reduceIte] at hfin
  exact (mul_eq_zero.mp (ofReal_injective ((smul_eq_zero.mp hfin.symm).resolve_right
    vacuumState_ne_zero))).elim hJ.ne' (div_ne_zero ht_fp (normFactor_ne_zero (Or.inr ht_fp)))

/-- Discrepancy witness: at filling `N_e ≥ 4 |Λ_p| + |Λ_f|`, no subset `A ⊂ Λ_f` can satisfy
`A.card = N_e` (the subset size is the hole count `N_h = 4 |Λ_p| + 2 |Λ_f| - N_e`). -/
theorem erratum_thm2_subset_card {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] {N_e : ℕ}
    (hN : 4 * Fintype.card (PSite L₁ L₂) + Fintype.card (FCell L₁ L₂) ≤ N_e)
    (A : Finset (FCell L₁ L₂)) : A.card ≠ N_e := by
  have : 0 < Fintype.card (PSite L₁ L₂) := Fintype.card_pos_iff.mpr ⟨(.A, 0, 0)⟩
  have := Finset.card_le_univ A; omega

/-- Discrepancy witness: the spin-squared expectation ratio of `lowerSpinCounterexample R₀`
is `1`, not `6 / 7` (`3 ≤ L₁`, `3 ≤ L₂`). -/
theorem erratum_lowerSpin_six_sevenths {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL₁ : 3 ≤ L₁) (hL₂ : 3 ≤ L₂) (R₀ : FCell L₁ L₂) :
    fockInner (lowerSpinCounterexample R₀)
        (totalSpinSq (OrbitalSite L₁ L₂) (lowerSpinCounterexample R₀)) /
      fockInner (lowerSpinCounterexample R₀) (lowerSpinCounterexample R₀) ≠ (6 / 7 : ℂ) := by
  rw [lowerSpinCounterexample_spinSq_ratio hL₁ hL₂ R₀]; norm_num
end FormalizationNoteWitnesses

end

end Papers.arxiv_2011_10554
