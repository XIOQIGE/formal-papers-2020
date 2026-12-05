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

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Quantum Transverse Ising Models and Stoquasticity

This module formalizes Section 1 (`eq:genTIM`, sign-curing unitary conjugation, stoquasticity,
quantum partition function, and computational-basis thermal distribution) and the diagonal
Hamiltonian decomposition `H_z = g_j + f_j Z_j` of Appendix A (`sec:updates`) from
Elizabeth Crosson and Samuel Slezak, *Classical Simulation of High Temperature Quantum Ising
Models* (`arXiv:2002.02232`).

## Main definitions

* `Papers.arxiv_2002_02232.spinVal`: maps a computational-basis bit `b : Bool` to its Pauli-`Z`
  eigenvalue `(-1)^b ∈ {-1, 1}`.
* `Papers.arxiv_2002_02232.TransverseIsingModel`: generalized quantum transverse Ising model
  `H = ∑_{i ~ j} a_{ij} Z_i Z_j + ∑_i b_i Z_i - ∑_i Γ_i X_i` on a finite qubit set `V`.
* `Papers.arxiv_2002_02232.pauliZAt`, `Papers.arxiv_2002_02232.pauliXAt`: single-qubit Pauli
  operators acting on the `n`-qubit computational basis `V → Bool`.
* `Papers.arxiv_2002_02232.TransverseIsingModel.hamiltonian`: the full quantum Hamiltonian `H`
  in the computational basis `Matrix (V → Bool) (V → Bool) ℂ`.
* `Papers.arxiv_2002_02232.TransverseIsingModel.signCureUnitary`: the 1-local diagonal unitary
  `⊗_i Z_i^{(1 - sign(Γ_i)) / 2}` curing negative transverse fields.
* `Papers.arxiv_2002_02232.TransverseIsingModel.quantumPartition`,
  `Papers.arxiv_2002_02232.TransverseIsingModel.thermalProb`: the partition function
  `𝒵 = Tr(exp(-β H))` and computational-basis Gibbs distribution
  `μ_β(z) = ⟨z | exp(-β H) | z⟩ / 𝒵`.
* `Papers.arxiv_2002_02232.TransverseIsingModel.localField`: the effective local longitudinal
  field `ℱ_j(z) = ∑_{i ∈ N(j)} a_{ij} z_i + b_j` from Appendix A.

## Main results

* `Papers.arxiv_2002_02232.TransverseIsingModel.signCureUnitary_conj_hamiltonian`: conjugating
  `H` by `signCureUnitary` replaces each `Γ_i` by `|Γ_i| ≥ 0`.
* `Papers.arxiv_2002_02232.TransverseIsingModel.hamiltonian_offDiag_re_nonpos`: when `Γ_i ≥ 0`,
  `H` is stoquastic (real nonpositive off-diagonal matrix elements).
* `Papers.arxiv_2002_02232.TransverseIsingModel.quantumPartition_pos` and
  `Papers.arxiv_2002_02232.TransverseIsingModel.sum_thermalProb`: `exp(-β H)` has strictly
  positive real diagonal entries, positive partition function, and normalized Gibbs probabilities
  invariant under sign curing.
* `Papers.arxiv_2002_02232.TransverseIsingModel.diagHamiltonian_eq_split` and
  `Papers.arxiv_2002_02232.TransverseIsingModel.abs_localField_le`: decomposition
  `H_z = g_j + f_j Z_j` and bound `|ℱ_j(z)| ≤ Δ J + |b_j|`.
-/

public section

open Matrix Complex
open scoped BigOperators Matrix

namespace Papers.arxiv_2002_02232

/-! ### Spin encoding on computational-basis bits -/

/-- The Pauli-`Z` eigenvalue `(-1)^b ∈ {-1, 1}` associated with a bit `b : Bool`
(`false ↦ 1`, `true ↦ -1`), matching `Cslib.Quantum.pauliZ`. -/
def spinVal (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem spinVal_false : spinVal false = 1 := by
  rfl

@[simp]
theorem spinVal_true : spinVal true = -1 := by
  rfl

@[simp]
theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

@[simp]
theorem spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> simp [spinVal]

@[simp]
theorem abs_spinVal (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

theorem abs_spinVal_sub_le_two (b₁ b₂ : Bool) : |spinVal b₁ - spinVal b₂| ≤ 2 := by
  cases b₁ <;> cases b₂ <;> norm_num [spinVal]

theorem spinVal_eq_pauliZ_diag (b : Bool) :
    (spinVal b : ℂ) = Cslib.Quantum.pauliZ b b := by
  cases b <;> simp [spinVal]

/-! ### Multi-qubit Pauli `Z` and `X` operators -/

section PauliZ

variable {V : Type*} [Fintype V]

/-- The single-qubit Pauli `Z_i` operator on the `n`-qubit computational basis `V → Bool`. -/
noncomputable def pauliZAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal fun z ↦ (spinVal (z i) : ℂ)

theorem pauliZAt_apply (i : V) (z z' : V → Bool) :
    pauliZAt i z z' = if z = z' then (spinVal (z i) : ℂ) else 0 := by
  simp [pauliZAt, Matrix.diagonal_apply]

/-- `pauliZAt i` is Hermitian. -/
theorem pauliZAt_isHermitian (i : V) : (pauliZAt i).IsHermitian := by
  ext z z'
  simp only [Matrix.conjTranspose_apply, pauliZAt_apply, star_def]
  by_cases h : z' = z
  · subst h
    simp
  · have h' : z ≠ z' := Ne.symm h
    simp [h, h']

/-- `Z_i ^ 2 = 1`. -/
theorem pauliZAt_mul_self [DecidableEq V] (i : V) : pauliZAt i * pauliZAt i = 1 := by
  ext z z'
  simp only [pauliZAt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : z = z'
  · subst h
    norm_cast
    simp
  · simp [h]

/-- `Z_i` is unitary. -/
theorem pauliZAt_mem_unitaryGroup [DecidableEq V] (i : V) :
    pauliZAt i ∈ Matrix.unitaryGroup (V → Bool) ℂ :=
  (pauliZAt_isHermitian i).mem_unitaryGroup_of_mul_self (pauliZAt_mul_self i)

/-- Pauli `Z` operators on all sites pairwise commute. -/
theorem commute_pauliZAt [DecidableEq V] (i j : V) : Commute (pauliZAt i) (pauliZAt j) := by
  ext z z'
  simp only [pauliZAt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

end PauliZ

section PauliX

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The single-qubit Pauli `X_i` operator on the `n`-qubit computational basis `V → Bool`. -/
noncomputable def pauliXAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  fun z z' ↦ if z' = Function.update z i (!z i) then 1 else 0

theorem pauliXAt_apply (i : V) (z z' : V → Bool) :
    pauliXAt i z z' = if z' = Function.update z i (!z i) then 1 else 0 := by
  rfl

omit [Fintype V] in
private theorem update_not_involutive (z : V → Bool) (i : V) :
    Function.update (Function.update z i (!z i)) i (!(Function.update z i (!z i) i)) = z := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

omit [Fintype V] in
private theorem eq_update_not_comm {z z' : V → Bool} {i : V} :
    z' = Function.update z i (!z i) ↔ z = Function.update z' i (!z' i) := by
  constructor <;> rintro rfl
  · exact (update_not_involutive z i).symm
  · exact (update_not_involutive z' i).symm

/-- `pauliXAt i` is Hermitian. -/
theorem pauliXAt_isHermitian (i : V) : (pauliXAt i).IsHermitian := by
  ext z z'
  simp only [Matrix.conjTranspose_apply, pauliXAt_apply, star_def]
  by_cases h : z = Function.update z' i (!z' i)
  · rw [ite_eq_left h, ite_eq_left (eq_update_not_comm.mpr h)]
    simp
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (eq_update_not_comm.mp h'))]
    simp

/-- `X_i ^ 2 = 1`. -/
theorem pauliXAt_mul_self (i : V) : pauliXAt i * pauliXAt i = 1 := by
  ext z z'
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update z i (!z i))]
  · simp only [pauliXAt_apply, ite_true, one_mul, Matrix.one_apply]
    have hinv : Function.update (Function.update z i (!z i)) i
        (!(Function.update z i (!z i) i)) = z := update_not_involutive z i
    rw [hinv]
    by_cases h : z = z'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro w _ hw
    simp [pauliXAt_apply, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `X_i` is unitary. -/
theorem pauliXAt_mem_unitaryGroup (i : V) :
    pauliXAt i ∈ Matrix.unitaryGroup (V → Bool) ℂ :=
  (pauliXAt_isHermitian i).mem_unitaryGroup_of_mul_self (pauliXAt_mul_self i)

/-- Pauli `X` operators on all sites pairwise commute. -/
theorem commute_pauliXAt (i j : V) : Commute (pauliXAt i) (pauliXAt j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · ext z z'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Function.update z i (!z i))]
    · rw [Finset.sum_eq_single (Function.update z j (!z j))]
      · simp only [pauliXAt_apply, ite_true, one_mul]
        have hswap : Function.update (Function.update z i (!z i)) j
              (!(Function.update z i (!z i) j)) =
            Function.update (Function.update z j (!z j)) i
              (!(Function.update z j (!z j) i)) := by
          ext k
          by_cases hki : k = i
          · subst hki
            simp [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
          · by_cases hkj : k = j
            · subst hkj
              simp [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
            · simp [Function.update_of_ne hki, Function.update_of_ne hkj]
        rw [hswap]
      · intro w _ hw; simp [pauliXAt_apply, hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw; simp [pauliXAt_apply, hw]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `Z_i` and `X_j` commute for distinct sites `i ≠ j`. -/
theorem commute_pauliZAt_pauliXAt_of_ne {i j : V} (hij : i ≠ j) :
    Commute (pauliZAt i) (pauliXAt j) := by
  ext z z'
  simp only [pauliZAt, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXAt_apply]
  by_cases h : z' = Function.update z j (!z j)
  · subst h
    simp [Function.update_of_ne hij]
  · simp [h]

/-- `Z_i` and `X_i` anticommute: `Z_i X_i = -X_i Z_i`. -/
theorem pauliZAt_mul_pauliXAt_self (i : V) :
    pauliZAt i * pauliXAt i = -(pauliXAt i * pauliZAt i) := by
  ext z z'
  simp only [pauliZAt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, pauliXAt_apply]
  by_cases h : z' = Function.update z i (!z i)
  · subst h
    simp
  · simp [h]

end PauliX

/-! ### Generalized Quantum Transverse Ising Model -/

/-- A generalized quantum transverse Ising model (`eq:genTIM`, `main.tex:37`) on a qubit set `V`:
`H = ∑_{i ~ j} a_{ij} Z_i Z_j + ∑_i b_i Z_i - ∑_i Γ_i X_i`, where the symmetric coupling matrix
`a` has zero diagonal (`a_diag`). -/
@[ext]
structure TransverseIsingModel (V : Type*) where
  /-- Pairwise Ising coupling matrix `a_{ij}`. -/
  a : V → V → ℝ
  /-- Longitudinal local magnetic fields `b_i`. -/
  b : V → ℝ
  /-- Transverse magnetic fields `Γ_i`. -/
  Γ : V → ℝ
  /-- Symmetry of pairwise couplings `a_{ij} = a_{ji}`. -/
  a_symm : ∀ i j, a i j = a j i
  /-- Absence of self-couplings `a_{ii} = 0`. -/
  a_diag : ∀ i, a i i = 0

namespace TransverseIsingModel

section Basic

variable {V : Type*} (M : TransverseIsingModel V)

/-- A transverse Ising model is stoquastic in the computational basis when every transverse field
satisfies `Γ_i ≥ 0`. -/
def IsStoquastic : Prop :=
  ∀ i, 0 ≤ M.Γ i

theorem isStoquastic_iff : M.IsStoquastic ↔ ∀ i, 0 ≤ M.Γ i := by
  rfl

theorem IsStoquastic.nonneg {M : TransverseIsingModel V} (hM : M.IsStoquastic) (i : V) :
    0 ≤ M.Γ i := by
  exact hM i

/-- The sign-cured transverse Ising model obtained by replacing each `Γ_i` with `|Γ_i|`. -/
def signCured : TransverseIsingModel V where
  a := M.a
  b := M.b
  Γ i := |M.Γ i|
  a_symm := M.a_symm
  a_diag := M.a_diag

theorem signCured_a (i j : V) : M.signCured.a i j = M.a i j := by
  rfl

theorem signCured_b (i : V) : M.signCured.b i = M.b i := by
  rfl

theorem signCured_Γ (i : V) : M.signCured.Γ i = |M.Γ i| := by
  rfl

theorem isStoquastic_signCured : M.signCured.IsStoquastic :=
  fun _ ↦ abs_nonneg _

/-- Scaling the classical couplings `a` and `b` by a real parameter `s` while keeping `Γ` fixed. -/
def scaleClassical (s : ℝ) : TransverseIsingModel V where
  a i j := s * M.a i j
  b i := s * M.b i
  Γ := M.Γ
  a_symm i j := by rw [M.a_symm i j]
  a_diag i := by simp [M.a_diag i]

theorem scaleClassical_a (s : ℝ) (i j : V) : (M.scaleClassical s).a i j = s * M.a i j := by
  rfl

theorem scaleClassical_b (s : ℝ) (i : V) : (M.scaleClassical s).b i = s * M.b i := by
  rfl

theorem scaleClassical_Γ (s : ℝ) (i : V) : (M.scaleClassical s).Γ i = M.Γ i := by
  rfl

theorem scaleClassical_one : M.scaleClassical 1 = M := by
  ext i j <;> simp [scaleClassical]

theorem IsStoquastic.scaleClassical {M : TransverseIsingModel V} (hM : M.IsStoquastic) (s : ℝ) :
    (M.scaleClassical s).IsStoquastic := by
  exact hM

theorem isStoquastic_scaleClassical {M : TransverseIsingModel V} (hM : M.IsStoquastic) (s : ℝ) :
    (M.scaleClassical s).IsStoquastic :=
  hM.scaleClassical s

/-- The interaction graph associating qubits with vertices and nonzero pairwise couplings with
edges (`main.tex:39`). -/
def interactionGraph : SimpleGraph V where
  Adj i j := M.a i j ≠ 0
  symm := ⟨fun i j h ↦ by rwa [M.a_symm j i]⟩
  loopless := ⟨fun i h ↦ h (M.a_diag i)⟩

theorem interactionGraph_adj (i j : V) :
    M.interactionGraph.Adj i j ↔ M.a i j ≠ 0 := by
  rfl

end Basic

section FiniteParams

variable {V : Type*} [Fintype V] (M : TransverseIsingModel V)

/-- The neighborhood `𝒩(i) = {j : a_{ij} ≠ 0}` of qubit `i` (`main.tex:96`). -/
noncomputable def neighborFinset (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦ M.a i j ≠ 0

theorem mem_neighborFinset {i j : V} : j ∈ M.neighborFinset i ↔ M.a i j ≠ 0 := by
  classical
  simp [neighborFinset]

theorem a_eq_zero_of_notMem_neighborFinset {i j : V} (h : j ∉ M.neighborFinset i) :
    M.a i j = 0 := by
  rw [mem_neighborFinset, not_not] at h
  exact h

theorem notMem_neighborFinset_self (i : V) : i ∉ M.neighborFinset i := by
  rw [mem_neighborFinset, not_not]
  exact M.a_diag i

theorem mem_neighborFinset_comm {i j : V} : j ∈ M.neighborFinset i ↔ i ∈ M.neighborFinset j := by
  simp [mem_neighborFinset, M.a_symm i j]

/-- The interaction degree `|𝒩(i)|` of qubit `i`. -/
noncomputable def degree (i : V) : ℕ :=
  (M.neighborFinset i).card

theorem degree_eq_card_neighborFinset (i : V) : M.degree i = (M.neighborFinset i).card := by
  rfl

/-- The maximum interaction degree (valence) `Δ = max_i |{j : a_{ij} ≠ 0}|` (`main.tex:47`). -/
noncomputable def maxDegree : ℕ :=
  Finset.univ.sup M.degree

theorem degree_le_maxDegree (i : V) : M.degree i ≤ M.maxDegree :=
  Finset.le_sup (f := M.degree) (Finset.mem_univ i)

theorem maxDegree_le_iff (k : ℕ) : M.maxDegree ≤ k ↔ ∀ i, M.degree i ≤ k := by
  simp [maxDegree]

theorem maxDegree_eq_interactionGraph_maxDegree
    [DecidableRel M.interactionGraph.Adj] :
    M.maxDegree = M.interactionGraph.maxDegree := by
  classical
  apply le_antisymm
  · rw [maxDegree_le_iff]
    intro i
    have hdeg : M.degree i = M.interactionGraph.degree i := by
      simp only [degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
      congr 1
      ext j
      simp [mem_neighborFinset, interactionGraph_adj]
    rw [hdeg]
    exact M.interactionGraph.degree_le_maxDegree i
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro i
    have hdeg : M.interactionGraph.degree i = M.degree i := by
      simp only [degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
      congr 1
      ext j
      simp [mem_neighborFinset, interactionGraph_adj]
    rw [hdeg]
    exact M.degree_le_maxDegree i

/-- The maximum coupling strength `J = max_{i, j} |a_{ij}|` (`main.tex:47`). -/
noncomputable def maxCoupling : ℝ :=
  if h : (Finset.univ : Finset (V × V)).Nonempty then
    Finset.univ.sup' h fun p ↦ |M.a p.1 p.2|
  else 0

theorem maxCoupling_nonneg : 0 ≤ M.maxCoupling := by
  unfold maxCoupling
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun q : V × V ↦ |M.a q.1 q.2|) hp)
  · exact le_rfl

theorem abs_a_le_maxCoupling (i j : V) : |M.a i j| ≤ M.maxCoupling := by
  unfold maxCoupling
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun q : V × V ↦ |M.a q.1 q.2|) (Finset.mem_univ (i, j))

theorem maxCoupling_le_iff [Nonempty V] {c : ℝ} :
    M.maxCoupling ≤ c ↔ ∀ i j, |M.a i j| ≤ c := by
  unfold maxCoupling
  have hne : (Finset.univ : Finset (V × V)).Nonempty := Finset.univ_nonempty
  rw [dite_eq_left hne, Finset.sup'_le_iff]
  constructor
  · intro h i j; exact h (i, j) (Finset.mem_univ _)
  · intro h p _; exact h p.1 p.2

/-- The maximum longitudinal field magnitude `max_i |b_i|`. -/
noncomputable def maxField : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h fun i ↦ |M.b i|
  else 0

theorem maxField_nonneg : 0 ≤ M.maxField := by
  unfold maxField
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j : V ↦ |M.b j|) hi)
  · exact le_rfl

theorem abs_b_le_maxField (i : V) : |M.b i| ≤ M.maxField := by
  unfold maxField
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun j : V ↦ |M.b j|) (Finset.mem_univ i)

theorem maxField_le_iff [Nonempty V] {c : ℝ} :
    M.maxField ≤ c ↔ ∀ i, |M.b i| ≤ c := by
  unfold maxField
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [dite_eq_left hne, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- The maximum transverse field magnitude `Γ = max_i |Γ_i|` (`main.tex:252`). -/
noncomputable def maxTransverse : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h fun i ↦ |M.Γ i|
  else 0

theorem maxTransverse_le_iff [Nonempty V] {c : ℝ} :
    M.maxTransverse ≤ c ↔ ∀ i, |M.Γ i| ≤ c := by
  unfold maxTransverse
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [dite_eq_left hne, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem maxTransverse_nonneg : 0 ≤ M.maxTransverse := by
  unfold maxTransverse
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j : V ↦ |M.Γ j|) hi)
  · exact le_rfl

theorem abs_Γ_le_maxTransverse (i : V) : |M.Γ i| ≤ M.maxTransverse := by
  unfold maxTransverse
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun j : V ↦ |M.Γ j|) (Finset.mem_univ i)

/-- Maximum possible local longitudinal field magnitude `Δ J + max_i |b_i|` on any qubit. -/
noncomputable def maxLocalField : ℝ :=
  (M.maxDegree : ℝ) * M.maxCoupling + M.maxField

theorem maxLocalField_nonneg : 0 ≤ M.maxLocalField := by
  unfold maxLocalField
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) M.maxCoupling_nonneg) M.maxField_nonneg

@[simp]
theorem maxDegree_signCured : M.signCured.maxDegree = M.maxDegree := by
  rfl

@[simp]
theorem maxCoupling_signCured : M.signCured.maxCoupling = M.maxCoupling := by
  rfl

@[simp]
theorem maxField_signCured : M.signCured.maxField = M.maxField := by
  rfl

@[simp]
theorem maxTransverse_signCured : M.signCured.maxTransverse = M.maxTransverse := by
  unfold maxTransverse signCured
  simp [abs_abs]

theorem maxDegree_scaleClassical_le (s : ℝ) :
    (M.scaleClassical s).maxDegree ≤ M.maxDegree := by
  rw [maxDegree_le_iff]
  intro i
  refine le_trans (Finset.card_le_card fun j hj ↦ ?_) (M.degree_le_maxDegree i)
  rw [mem_neighborFinset] at hj ⊢
  intro h0
  apply hj
  simp [scaleClassical, h0]

theorem maxCoupling_scaleClassical (s : ℝ) :
    (M.scaleClassical s).maxCoupling = |s| * M.maxCoupling := by
  unfold maxCoupling scaleClassical
  split_ifs with h
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun q : V × V ↦ |M.a q.1 q.2|) hp) (abs_nonneg s)
    · rcases eq_or_lt_of_le (abs_nonneg s) with hs | hs
      · rw [← hs, zero_mul]
        obtain ⟨p, hp⟩ := h
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun q : V × V ↦ |s * M.a q.1 q.2|) hp)
      · rw [← le_div_iff₀' hs, Finset.sup'_le_iff]
        intro p hp
        rw [le_div_iff₀' hs, ← abs_mul]
        exact Finset.le_sup' (fun q : V × V ↦ |s * M.a q.1 q.2|) hp
  · simp

/-- The classical Ising energy `E_cl(z) = (1/2) ∑_{i,j} a_{ij} z_i z_j + ∑_i b_i z_i`
of a computational-basis configuration `z : V → Bool`. -/
noncomputable def classicalEnergy (z : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, ∑ j, M.a i j * spinVal (z i) * spinVal (z j)) +
    ∑ i, M.b i * spinVal (z i)

theorem classicalEnergy_scaleClassical (s : ℝ) (z : V → Bool) :
    (M.scaleClassical s).classicalEnergy z = s * M.classicalEnergy z := by
  simp only [classicalEnergy, scaleClassical]
  have h1 : ∑ i : V, ∑ j : V, s * M.a i j * spinVal (z i) * spinVal (z j) =
      s * ∑ i : V, ∑ j : V, M.a i j * spinVal (z i) * spinVal (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∑ i : V, s * M.b i * spinVal (z i) = s * ∑ i : V, M.b i * spinVal (z i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2]
  ring

/-- Uniform upper bound `|E_cl(z)| ≤ (1/2) n Δ J + n B` on the classical Ising energy. -/
theorem abs_classicalEnergy_le (z : V → Bool) :
    |M.classicalEnergy z| ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (M.maxDegree : ℝ) * M.maxCoupling +
        (Fintype.card V : ℝ) * M.maxField := by
  unfold classicalEnergy
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hinner : ∀ i : V,
        |∑ j : V, M.a i j * spinVal (z i) * spinVal (z j)| ≤
          (M.maxDegree : ℝ) * M.maxCoupling := fun i ↦ by
      have hfilt : ∑ j : V, M.a i j * spinVal (z i) * spinVal (z j) =
          ∑ j ∈ M.neighborFinset i, M.a i j * spinVal (z i) * spinVal (z j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rw [M.a_eq_zero_of_notMem_neighborFinset hj]
        ring
      rw [hfilt]
      calc |∑ j ∈ M.neighborFinset i, M.a i j * spinVal (z i) * spinVal (z j)|
          ≤ ∑ j ∈ M.neighborFinset i, |M.a i j * spinVal (z i) * spinVal (z j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ M.neighborFinset i, M.maxCoupling := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_spinVal, abs_spinVal, mul_one, mul_one]
            exact M.abs_a_le_maxCoupling i j
        _ = (M.degree i : ℝ) * M.maxCoupling := by
            simp [degree]
        _ ≤ (M.maxDegree : ℝ) * M.maxCoupling := by
            gcongr
            · exact M.maxCoupling_nonneg
            · exact M.degree_le_maxDegree i
    have hsum : |∑ i : V, ∑ j : V, M.a i j * spinVal (z i) * spinVal (z j)| ≤
        (Fintype.card V : ℝ) * ((M.maxDegree : ℝ) * M.maxCoupling) := by
      calc |∑ i : V, ∑ j : V, M.a i j * spinVal (z i) * spinVal (z j)|
          ≤ ∑ i : V, |∑ j : V, M.a i j * spinVal (z i) * spinVal (z j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : V, ((M.maxDegree : ℝ) * M.maxCoupling) :=
            Finset.sum_le_sum fun i _ ↦ hinner i
        _ = (Fintype.card V : ℝ) * ((M.maxDegree : ℝ) * M.maxCoupling) := by
            simp
    calc (1 / 2 : ℝ) * |∑ i : V, ∑ j : V, M.a i j * spinVal (z i) * spinVal (z j)|
        ≤ (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) * M.maxCoupling)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (M.maxDegree : ℝ) * M.maxCoupling := by ring
  · calc |∑ i : V, M.b i * spinVal (z i)|
        ≤ ∑ i : V, |M.b i * spinVal (z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : V, M.maxField := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_spinVal, mul_one]
          exact M.abs_b_le_maxField i
      _ = (Fintype.card V : ℝ) * M.maxField := by simp

/-- The effective local longitudinal field `ℱ_j(z) = ∑_{i ∈ 𝒩(j)} a_{ij} z_i + b_j`
experienced by qubit `j` in computational-basis state `z` (`main.tex:207-208`). -/
noncomputable def localField (j : V) (z : V → Bool) : ℝ :=
  (∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i)) + M.b j

theorem localField_eq (j : V) (z : V → Bool) :
    M.localField j z = (∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i)) + M.b j := by
  rfl

/-- Bound on the local field `|ℱ_j(z)| ≤ Δ J + |b_j|` (`main.tex:252`, including longitudinal
field `b_j`). -/
theorem abs_localField_le (j : V) (z : V → Bool) :
    |M.localField j z| ≤ (M.maxDegree : ℝ) * M.maxCoupling + |M.b j| := by
  unfold localField
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc |∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i)|
      ≤ ∑ i ∈ M.neighborFinset j, |M.a i j * spinVal (z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ M.neighborFinset j, M.maxCoupling := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_spinVal, mul_one]
        exact M.abs_a_le_maxCoupling i j
    _ = (M.degree j : ℝ) * M.maxCoupling := by simp [degree]
    _ ≤ (M.maxDegree : ℝ) * M.maxCoupling := by
        gcongr
        · exact M.maxCoupling_nonneg
        · exact M.degree_le_maxDegree j

/-- Uniform local-field bound `|ℱ_j(z)| ≤ Δ J + max_i |b_i|`. -/
theorem abs_localField_le_maxLocalField (j : V) (z : V → Bool) :
    |M.localField j z| ≤ M.maxLocalField :=
  (M.abs_localField_le j z).trans (add_le_add le_rfl (M.abs_b_le_maxField j))

/-- The 1-local diagonal unitary `⊗_{i : Γ_i < 0} Z_i` curing the sign problem (`main.tex:41`). -/
noncomputable def signCureUnitary : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal fun z ↦ ∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1

theorem signCureUnitary_isHermitian : M.signCureUnitary.IsHermitian := by
  ext z z'
  simp only [signCureUnitary, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_def]
  by_cases h : z' = z
  · subst h
    simp only [ite_true, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  · simp [h, Ne.symm h]

end FiniteParams

/-! ### Full Hamiltonian, sign curing, and diagonal splitting -/

section Hamiltonian

variable {V : Type*} [Fintype V] [DecidableEq V] (M : TransverseIsingModel V)

/-- The diagonal (classical) part `H_z = (1/2) ∑_{i,j} a_{ij} Z_i Z_j + ∑_i b_i Z_i` of the
transverse Ising Hamiltonian (`eq:genTIM`). -/
noncomputable def diagHamiltonian : Matrix (V → Bool) (V → Bool) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (∑ i : V, ∑ j : V, (M.a i j : ℂ) • (pauliZAt i * pauliZAt j)) +
    ∑ i : V, (M.b i : ℂ) • pauliZAt i

/-- `H_z` is diagonal in the computational basis with diagonal entries `E_cl(z)`. -/
theorem diagHamiltonian_eq_diagonal :
    M.diagHamiltonian = Matrix.diagonal fun z ↦ (M.classicalEnergy z : ℂ) := by
  ext z z'
  simp only [diagHamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : z = z'
  · subst h
    simp only [ite_true, classicalEnergy, pauliZAt, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    push_cast
    simp [mul_assoc]
  · simp only [ite_eq_right h, pauliZAt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      mul_zero, Finset.sum_const_zero, add_zero]

/-- `H_z` is Hermitian. -/
theorem diagHamiltonian_isHermitian : M.diagHamiltonian.IsHermitian := by
  rw [diagHamiltonian_eq_diagonal]
  ext z z'
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_def]
  by_cases h : z' = z
  · subst h; simp
  · simp [h, Ne.symm h]

theorem signCureUnitary_mul_self : M.signCureUnitary * M.signCureUnitary = 1 := by
  ext z z'
  simp only [signCureUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases h : z = z'
  · subst h
    simp only [ite_true, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs
    · norm_cast; simp
    · simp
  · simp [h]

/-- `signCureUnitary` is a unitary matrix. -/
theorem signCureUnitary_mem_unitaryGroup :
    M.signCureUnitary ∈ Matrix.unitaryGroup (V → Bool) ℂ :=
  M.signCureUnitary_isHermitian.mem_unitaryGroup_of_mul_self M.signCureUnitary_mul_self

theorem isUnit_signCureUnitary : IsUnit M.signCureUnitary :=
  ⟨⟨M.signCureUnitary, M.signCureUnitary, M.signCureUnitary_mul_self,
    M.signCureUnitary_mul_self⟩, rfl⟩

theorem signCureUnitary_inv : M.signCureUnitary⁻¹ = M.signCureUnitary :=
  Matrix.inv_eq_right_inv M.signCureUnitary_mul_self

/-- The transverse-field part `H_x = -∑_i Γ_i X_i` of the transverse Ising Hamiltonian
(`eq:genTIM`). -/
noncomputable def transverseHamiltonian : Matrix (V → Bool) (V → Bool) ℂ :=
  -(∑ i : V, (M.Γ i : ℂ) • pauliXAt i)

theorem transverseHamiltonian_eq :
    M.transverseHamiltonian = -(∑ i : V, (M.Γ i : ℂ) • pauliXAt i) := by
  rfl

theorem transverseHamiltonian_scaleClassical (s : ℝ) :
    (M.scaleClassical s).transverseHamiltonian = M.transverseHamiltonian := by
  rfl

/-- The full quantum transverse Ising Hamiltonian `H = H_z + H_x` (`eq:genTIM`, `main.tex:37`). -/
noncomputable def hamiltonian : Matrix (V → Bool) (V → Bool) ℂ :=
  M.diagHamiltonian + M.transverseHamiltonian

theorem hamiltonian_eq :
    M.hamiltonian = M.diagHamiltonian + M.transverseHamiltonian := by
  rfl

/-- `H_x` is Hermitian. -/
theorem transverseHamiltonian_isHermitian : M.transverseHamiltonian.IsHermitian := by
  ext z z'
  simp only [transverseHamiltonian, Matrix.conjTranspose_apply, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_def, map_neg, map_sum, map_mul,
    Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx := congr_fun (congr_fun (pauliXAt_isHermitian i) z) z'
  simp only [Matrix.conjTranspose_apply, star_def] at hx
  rw [hx]

/-- The transverse Ising Hamiltonian `H` is Hermitian. -/
theorem hamiltonian_isHermitian : M.hamiltonian.IsHermitian :=
  M.diagHamiltonian_isHermitian.add M.transverseHamiltonian_isHermitian

/-- Every matrix element of `H` in the computational basis is real. -/
theorem hamiltonian_im_eq_zero (z z' : V → Bool) : (M.hamiltonian z z').im = 0 := by
  simp only [hamiltonian, diagHamiltonian_eq_diagonal, transverseHamiltonian,
    Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.add_im, Complex.neg_im, Complex.im_sum]
  have h1 : (if z = z' then (M.classicalEnergy z : ℂ) else 0).im = 0 := by
    split_ifs <;> simp
  have h2 : ∑ i : V, ((M.Γ i : ℂ) * pauliXAt i z z').im = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [pauliXAt_apply]
    split_ifs <;> simp
  rw [h1, h2, neg_zero, add_zero]

/-- **Stoquasticity** (`main.tex:41`): when `Γ_i ≥ 0` for all `i`, every off-diagonal matrix
element of `H` in the computational basis is real and nonpositive. -/
theorem hamiltonian_offDiag_re_nonpos (hM : M.IsStoquastic) {z z' : V → Bool} (hzz' : z ≠ z') :
    (M.hamiltonian z z').re ≤ 0 := by
  simp only [hamiltonian, diagHamiltonian_eq_diagonal, transverseHamiltonian,
    Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, ite_eq_right hzz', zero_add,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.neg_re, Complex.re_sum]
  rw [neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [pauliXAt_apply]
  split_ifs
  · simpa using hM i
  · simp

/-- **Sign curing** (`main.tex:41`): conjugating `H` by the 1-local diagonal unitary
`signCureUnitary` replaces each transverse field `Γ_i` by `|Γ_i| ≥ 0`, yielding a stoquastic
Hamiltonian. -/
theorem signCureUnitary_conj_hamiltonian :
    M.signCureUnitary * M.hamiltonian * M.signCureUnitary = M.signCured.hamiltonian := by
  have hdiag : M.signCureUnitary * M.diagHamiltonian * M.signCureUnitary =
      M.signCured.diagHamiltonian := by
    rw [diagHamiltonian_eq_diagonal, diagHamiltonian_eq_diagonal]
    have hE : M.signCured.classicalEnergy = M.classicalEnergy := rfl
    rw [hE]
    ext z z'
    simp only [signCureUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : z = z'
    · subst h
      simp only [ite_true]
      have hsq : (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) *
          (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        split_ifs
        · norm_cast; simp
        · simp
      calc (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) *
            (M.classicalEnergy z : ℂ) *
            (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1)
          = ((∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) *
              (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1)) *
              (M.classicalEnergy z : ℂ) := by ring
        _ = (M.classicalEnergy z : ℂ) := by rw [hsq, one_mul]
    · simp [h]
  have htrans : M.signCureUnitary * M.transverseHamiltonian * M.signCureUnitary =
      M.signCured.transverseHamiltonian := by
    ext z z'
    simp only [signCureUnitary, transverseHamiltonian, signCured, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [pauliXAt_apply]
    by_cases h : z' = Function.update z i (!z i)
    · subst h
      simp only [ite_true, mul_one]
      have hprod :
          (∏ j : V, if M.Γ j < 0 then (spinVal (z j) : ℂ) else 1) *
            (∏ j : V, if M.Γ j < 0 then (spinVal (Function.update z i (!z i) j) : ℂ) else 1) =
          if M.Γ i < 0 then -1 else 1 := by
        rw [← Finset.prod_mul_distrib]
        rw [Finset.prod_eq_single i]
        · simp only [Function.update_self, spinVal_not, Complex.ofReal_neg]
          split_ifs
          · norm_cast; simp
          · simp
        · intro j _ hji
          rw [Function.update_of_ne hji]
          split_ifs
          · norm_cast; simp
          · simp
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      calc (∏ j : V, if M.Γ j < 0 then (spinVal (z j) : ℂ) else 1) * (M.Γ i : ℂ) *
            (∏ j : V, if M.Γ j < 0 then (spinVal (Function.update z i (!z i) j) : ℂ) else 1)
          = (M.Γ i : ℂ) *
              ((∏ j : V, if M.Γ j < 0 then (spinVal (z j) : ℂ) else 1) *
                (∏ j : V,
                  if M.Γ j < 0 then (spinVal (Function.update z i (!z i) j) : ℂ) else 1)) := by
            ring
        _ = (M.Γ i : ℂ) * (if M.Γ i < 0 then -1 else 1) := by rw [hprod]
        _ = ((|M.Γ i| : ℝ) : ℂ) := by
            split_ifs with hlt
            · have habs : |M.Γ i| = -M.Γ i := abs_of_neg hlt
              rw [habs]; push_cast; ring
            · have habs : |M.Γ i| = M.Γ i := abs_of_nonneg (not_lt.mp hlt)
              rw [habs]; ring
    · simp [h]
  simp only [hamiltonian, mul_add, add_mul, hdiag, htrans]

/-- The unnormalized Gibbs density operator `exp(-β H)`. -/
noncomputable def gibbsOperator (β : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp (-(β : ℂ) • M.hamiltonian)

theorem gibbsOperator_eq (β : ℝ) :
    M.gibbsOperator β = NormedSpace.exp (-(β : ℂ) • M.hamiltonian) := by
  rfl

/-- The quantum partition function `𝒵 = Tr(exp(-β H))` (`main.tex:45`). -/
noncomputable def quantumPartition (β : ℝ) : ℝ :=
  (M.gibbsOperator β).trace.re

theorem quantumPartition_eq (β : ℝ) :
    M.quantumPartition β = (M.gibbsOperator β).trace.re := by
  rfl

/-- The computational-basis thermal measurement distribution
`μ_β(z) = ⟨z | exp(-β H) | z⟩ / 𝒵` (`main.tex:45`). -/
noncomputable def thermalProb (β : ℝ) (z : V → Bool) : ℝ :=
  (M.gibbsOperator β z z).re / M.quantumPartition β

theorem thermalProb_eq (β : ℝ) (z : V → Bool) :
    M.thermalProb β z = (M.gibbsOperator β z z).re / M.quantumPartition β := by
  rfl

theorem signCureUnitary_conj_gibbsOperator (β : ℝ) :
    M.signCureUnitary * M.gibbsOperator β * M.signCureUnitary = M.signCured.gibbsOperator β := by
  unfold gibbsOperator
  have hconj : M.signCureUnitary * (-(β : ℂ) • M.hamiltonian) * M.signCureUnitary =
      -(β : ℂ) • M.signCured.hamiltonian := by
    rw [Matrix.mul_smul, Matrix.smul_mul, M.signCureUnitary_conj_hamiltonian]
  rw [← hconj, ← M.signCureUnitary_inv]
  simpa [M.signCureUnitary_inv] using
    (Matrix.exp_conj M.signCureUnitary (-(β : ℂ) • M.hamiltonian) M.isUnit_signCureUnitary).symm

theorem gibbsOperator_diag_eq_signCured (β : ℝ) (z : V → Bool) :
    M.signCured.gibbsOperator β z z = M.gibbsOperator β z z := by
  rw [← M.signCureUnitary_conj_gibbsOperator β]
  simp only [signCureUnitary, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hsq : (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) *
      (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs
    · norm_cast; simp
    · simp
  calc (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) * M.gibbsOperator β z z *
        (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1)
      = ((∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1) *
          (∏ i : V, if M.Γ i < 0 then (spinVal (z i) : ℂ) else 1)) *
          M.gibbsOperator β z z := by ring
    _ = M.gibbsOperator β z z := by rw [hsq, one_mul]

/-- The quantum partition function is invariant under sign curing (`main.tex:41`). -/
theorem quantumPartition_signCured (β : ℝ) :
    M.signCured.quantumPartition β = M.quantumPartition β := by
  unfold quantumPartition
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [M.gibbsOperator_diag_eq_signCured β z]

/-- The computational-basis thermal probabilities are invariant under sign curing. -/
theorem thermalProb_signCured (β : ℝ) (z : V → Bool) :
    M.signCured.thermalProb β z = M.thermalProb β z := by
  unfold thermalProb
  rw [M.gibbsOperator_diag_eq_signCured β z, M.quantumPartition_signCured β]

/-- Every diagonal entry `⟨z | exp(-β H) | z⟩` is real and strictly positive. -/
theorem gibbsOperator_diag_re_pos (β : ℝ) (z : V → Bool) :
    0 < (M.gibbsOperator β z z).re := by
  set A : Matrix (V → Bool) (V → Bool) ℂ :=
    NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • M.hamiltonian)
  have hAh : A.IsHermitian := by
    apply Matrix.IsHermitian.exp
    ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_def,
      map_mul, map_neg, Complex.conj_ofReal]
    have hH := congr_fun (congr_fun M.hamiltonian_isHermitian u) v
    simp only [Matrix.conjTranspose_apply, star_def] at hH
    rw [hH]
  have hAA : Aᴴ * A = M.gibbsOperator β := by
    rw [hAh.eq]
    have hcomm : Commute (-((β / 2 : ℝ) : ℂ) • M.hamiltonian)
        (-((β / 2 : ℝ) : ℂ) • M.hamiltonian) := Commute.refl _
    rw [gibbsOperator, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 2
    push_cast
    ring
  have hentry : (M.gibbsOperator β z z).re = ∑ w : V → Bool, ‖A w z‖ ^ 2 := by
    rw [← hAA, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, star_def]
    rw [Complex.conj_mul']
    norm_cast
  rw [hentry]
  refine Finset.sum_pos' (fun w _ ↦ sq_nonneg _) ?_
  by_contra hnone
  push Not at hnone
  have hcol : ∀ w : V → Bool, A w z = 0 := fun w ↦ by
    have hle := hnone w (Finset.mem_univ w)
    have h0 : ‖A w z‖ = 0 := by nlinarith [norm_nonneg (A w z)]
    exact norm_eq_zero.mp h0
  obtain ⟨u, hu⟩ := Matrix.isUnit_exp (-((β / 2 : ℝ) : ℂ) • M.hamiltonian)
  have hinv : (↑u⁻¹ : Matrix (V → Bool) (V → Bool) ℂ) * A = 1 := by
    rw [show A = ↑u from hu.symm]
    exact u.inv_mul
  have h1 := congr_fun (congr_fun hinv z) z
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, hcol, mul_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

theorem gibbsOperator_diag_im_eq_zero (β : ℝ) (z : V → Bool) :
    (M.gibbsOperator β z z).im = 0 := by
  have hH : (M.gibbsOperator β).IsHermitian := by
    apply Matrix.IsHermitian.exp
    ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_def,
      map_mul, map_neg, Complex.conj_ofReal]
    have hh := congr_fun (congr_fun M.hamiltonian_isHermitian u) v
    simp only [Matrix.conjTranspose_apply, star_def] at hh
    rw [hh]
  have hdiag := congr_arg Complex.im (congr_fun (congr_fun hH z) z)
  simp only [Matrix.conjTranspose_apply, star_def, Complex.conj_im] at hdiag
  linarith

/-- The quantum partition function `𝒵 = Tr(exp(-β H))` is strictly positive. -/
theorem quantumPartition_pos (β : ℝ) : 0 < M.quantumPartition β := by
  unfold quantumPartition
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_pos (fun z _ ↦ M.gibbsOperator_diag_re_pos β z) Finset.univ_nonempty

/-- The computational-basis thermal probabilities are strictly positive and sum to `1`. -/
theorem thermalProb_pos (β : ℝ) (z : V → Bool) : 0 < M.thermalProb β z :=
  div_pos (M.gibbsOperator_diag_re_pos β z) (M.quantumPartition_pos β)

theorem sum_thermalProb (β : ℝ) : ∑ z : V → Bool, M.thermalProb β z = 1 := by
  unfold thermalProb quantumPartition
  rw [← Finset.sum_div]
  have hpos : 0 < ((M.gibbsOperator β).trace).re := M.quantumPartition_pos β
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at hpos ⊢
  exact div_self hpos.ne'

/-! ### Diagonal Hamiltonian splitting (`main.tex:207-208`) -/

/-- The classical energy `g_j(z)` of all terms not involving qubit `j` (`main.tex:207`). -/
noncomputable def restClassicalEnergy (j : V) (z : V → Bool) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
        M.a i k * spinVal (z i) * spinVal (z k)) +
    ∑ i ∈ Finset.univ.erase j, M.b i * spinVal (z i)

/-- `ℱ_j(z)` does not depend on the spin at qubit `j`. -/
theorem localField_update_self (j : V) (z : V → Bool) (s : Bool) :
    M.localField j (Function.update z j s) = M.localField j z := by
  unfold localField
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≠ j := fun h ↦ M.notMem_neighborFinset_self j (h ▸ hi)
  rw [Function.update_of_ne hij]

/-- `g_j(z)` does not depend on the spin at qubit `j`. -/
theorem restClassicalEnergy_update_self (j : V) (z : V → Bool) (s : Bool) :
    M.restClassicalEnergy j (Function.update z j s) = M.restClassicalEnergy j z := by
  unfold restClassicalEnergy
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Classical energy decomposition `E_cl(z) = g_j(z) + ℱ_j(z) z_j` (`main.tex:207-208`). -/
theorem classicalEnergy_eq_rest_add_localField (j : V) (z : V → Bool) :
    M.classicalEnergy z = M.restClassicalEnergy j z + M.localField j z * spinVal (z j) := by
  unfold classicalEnergy restClassicalEnergy localField
  have hpair :
      ∑ i : V, ∑ k : V, M.a i k * spinVal (z i) * spinVal (z k) =
        (∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
          M.a i k * spinVal (z i) * spinVal (z k)) +
          2 * (∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i)) * spinVal (z j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrow :
        ∑ k : V, M.a j k * spinVal (z j) * spinVal (z k) =
          (∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i)) * spinVal (z j) := by
      rw [Finset.sum_mul]
      have hsub : ∑ k : V, M.a j k * spinVal (z j) * spinVal (z k) =
          ∑ k ∈ M.neighborFinset j, M.a j k * spinVal (z j) * spinVal (z k) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        rw [M.a_eq_zero_of_notMem_neighborFinset hk]
        ring
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [M.a_symm j k]
      ring
    have hrest :
        ∑ i ∈ Finset.univ.erase j, ∑ k : V, M.a i k * spinVal (z i) * spinVal (z k) =
          (∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
            M.a i k * spinVal (z i) * spinVal (z k)) +
            (∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i)) * spinVal (z j) := by
      have hsplit :
          ∀ i ∈ Finset.univ.erase j,
            ∑ k : V, M.a i k * spinVal (z i) * spinVal (z k) =
              M.a i j * spinVal (z i) * spinVal (z j) +
                ∑ k ∈ Finset.univ.erase j, M.a i k * spinVal (z i) * spinVal (z k) :=
        fun i _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_comm]
      congr 1
      rw [Finset.sum_mul]
      have hsub : M.neighborFinset j ⊆ Finset.univ.erase j := fun i hi ↦
        Finset.mem_erase.mpr ⟨fun h ↦ M.notMem_neighborFinset_self j (h ▸ hi), Finset.mem_univ i⟩
      symm
      apply Finset.sum_subset hsub
      intro i _ hi
      rw [M.a_symm i j, M.a_eq_zero_of_notMem_neighborFinset hi]
      ring
    rw [hrow, hrest]
    ring
  have hlin : ∑ i : V, M.b i * spinVal (z i) =
      M.b j * spinVal (z j) + ∑ i ∈ Finset.univ.erase j, M.b i * spinVal (z i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  rw [hpair, hlin]
  ring

/-- Operator decomposition `H_z = g_j + f_j Z_j` (`main.tex:207`). -/
theorem diagHamiltonian_eq_split (j : V) :
    M.diagHamiltonian =
      Matrix.diagonal (fun z ↦ (M.restClassicalEnergy j z : ℂ)) +
        Matrix.diagonal (fun z ↦ (M.localField j z : ℂ)) * pauliZAt j := by
  rw [diagHamiltonian_eq_diagonal]
  ext z z'
  simp only [pauliZAt, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : z = z'
  · subst h
    simp only [ite_true, M.classicalEnergy_eq_rest_add_localField j z]
    push_cast
    ring
  · simp [h]

end Hamiltonian

end TransverseIsingModel

end Papers.arxiv_2002_02232
