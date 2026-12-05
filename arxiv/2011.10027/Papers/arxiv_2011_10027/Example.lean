module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kirby, Andrew Tranter, Peter J.
   Love, "Contextual Subspace Variational Quantum Eigensolver", Quantum 5, 456 (2021),
   arXiv:2011.10027v3, https://arxiv.org/abs/2011.10027,
   DOI: https://doi.org/10.22331/q-2021-05-14-456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2011_10027.PauliAlgebra
public import Papers.arxiv_2011_10027.Noncontextual
public import Papers.arxiv_2011_10027.KirbyLove
public import Papers.arxiv_2011_10027.QuantumCorrection
public import Papers.arxiv_2011_10027.Diagonalization
public import Papers.arxiv_2011_10027.SubspaceRestriction

/-!
# Worked Example, Pure-State Counterexample, and Non-Vacuity Witnesses (`arXiv:2011.10027`)

This module formalizes the worked 3-qubit example of Section 2.4 (`main.tex:274-320`,
Eqs. (13)–(19)), proves the pure-state simultaneous-vanishing counterexample for Theorem 1
(`no_simultaneous_pure_null_exp_example`), and constructs explicit intended-domain joint-hypothesis
non-vacuity witnesses for every headline theorem in `Papers.arxiv_2011_10027`.

## Main definitions

* `exampleSnc`, `exampleSc`, `exampleS`, `exampleGen`, `exampleState0`, `exampleHc`: the 3-qubit
  Hamiltonian family of Section 2.4 Eq. (13) (`main.tex:279-318`).

## Main results

* `exampleGen_closure_eq`, `exampleSnc_isNoncontextual`, `exampleSnc_closed_within`,
  `exampleSnc_universalCommuting`, `example_finrank_contextualSubspace`: exact structural
  properties of Eq. (13) (`main.tex:286-295`).
* `example_restrictHamiltonian_toMatrix` (Eq. (16), `main.tex:303`) and
  `example_rotatedOp_embedSubspace` (Eq. (18), `main.tex:311`): exact reduction from 3 qubits to 2
  qubits.
* `pureExpect_sq_sum_exampleState0` and `no_simultaneous_pure_null_exp_example`: on Eq. (13) with
  $q_1 = +1$ and $\vec{r} = (1, 0, 0, 0, 0)$, every consistent unit pure state satisfies
  $\langle IIX \rangle^2 + \langle IIY \rangle^2 + \langle IIZ \rangle^2 = 1$, proving that no
  single *pure* state simultaneously annihilates all
  $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$ (contrasting with the density matrix
  `contextualMixedState` in `null_exp_thm` and the per-operator pure-state construction
  `null_exp_thm_pure_single`).
* Intended-domain joint-hypothesis witnesses for Lemma A.1 (`witness_lemma1_blochball`), Theorem 1
  and Corollary 2 (`witness_theorem1_and_corollary1_2`), Corollary 1 (`witness_corollary1_1`),
  Lemma A.2 (`witness_lemma2_diagonalization`), Section 2.1/2.3 diagonalization and ansatz
  consistency (`witness_full_diagonalization_and_ansatz`), and Section 3.1 CS-VQE truncation
  (`witness_csvqe_truncation`).
-/

public section

namespace Papers.arxiv_2011_10027

open PaperLib InformationTheory.Coding Cslib.Quantum Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### 1. Worked 3-qubit example (Section 2.4, `main.tex:274-320`, Eqs. (13)–(19)) -/

section WorkedExample

/-- Pauli `ZII` on `Fin 3`. -/
def pZII : UnsignedPauli (Fin 3) := ⟨![0, 0, 0], ![1, 0, 0]⟩
/-- Pauli `IXI` on `Fin 3`. -/
def pIXI : UnsignedPauli (Fin 3) := ⟨![0, 1, 0], ![0, 0, 0]⟩
/-- Pauli `IYI` on `Fin 3`. -/
def pIYI : UnsignedPauli (Fin 3) := ⟨![0, 1, 0], ![0, 1, 0]⟩
/-- Pauli `IZX` on `Fin 3`. -/
def pIZX : UnsignedPauli (Fin 3) := ⟨![0, 0, 1], ![0, 1, 0]⟩
/-- Pauli `IZY` on `Fin 3`. -/
def pIZY : UnsignedPauli (Fin 3) := ⟨![0, 0, 1], ![0, 1, 1]⟩
/-- Pauli `IZZ` on `Fin 3`. -/
def pIZZ : UnsignedPauli (Fin 3) := ⟨![0, 0, 0], ![0, 1, 1]⟩
/-- Pauli `ZXI` on `Fin 3`. -/
def pZXI : UnsignedPauli (Fin 3) := ⟨![0, 1, 0], ![1, 0, 0]⟩
/-- Pauli `ZYI` on `Fin 3`. -/
def pZYI : UnsignedPauli (Fin 3) := ⟨![0, 1, 0], ![1, 1, 0]⟩
/-- Pauli `ZZX` on `Fin 3`. -/
def pZZX : UnsignedPauli (Fin 3) := ⟨![0, 0, 1], ![1, 1, 0]⟩
/-- Pauli `ZZY` on `Fin 3`. -/
def pZZY : UnsignedPauli (Fin 3) := ⟨![0, 0, 1], ![1, 1, 1]⟩
/-- Pauli `ZZZ` on `Fin 3`. -/
def pZZZ : UnsignedPauli (Fin 3) := ⟨![0, 0, 0], ![1, 1, 1]⟩
/-- Pauli `IIX` on `Fin 3`. -/
def pIIX : UnsignedPauli (Fin 3) := ⟨![0, 0, 1], ![0, 0, 0]⟩
/-- Pauli `IIY` on `Fin 3`. -/
def pIIY : UnsignedPauli (Fin 3) := ⟨![0, 0, 1], ![0, 0, 1]⟩
/-- Pauli `IIZ` on `Fin 3`. -/
def pIIZ : UnsignedPauli (Fin 3) := ⟨![0, 0, 0], ![0, 0, 1]⟩

private lemma pZII_eq_singleZ : pZII = UnsignedPauli.singleZ (0 : Fin 3) := by
  ext q <;>
    simp only [UnsignedPauli.xVec_singleZ, UnsignedPauli.zVec_singleZ] <;>
    fin_cases q <;> decide

private lemma symplecticInner_fin3 (P Q : UnsignedPauli (Fin 3)) :
    PauliOp.symplecticInner P.symplecticVec Q.symplecticVec =
      P.xVec 0 * Q.zVec 0 + P.zVec 0 * Q.xVec 0 +
      (P.xVec 1 * Q.zVec 1 + P.zVec 1 * Q.xVec 1) +
      (P.xVec 2 * Q.zVec 2 + P.zVec 2 * Q.xVec 2) := by
  rw [PauliOp.symplecticInner_def, Fin.sum_univ_three]
  simp [UnsignedPauli.symplecticVec_apply]

private lemma commutes_fin3_iff (P Q : UnsignedPauli (Fin 3)) :
    P.commutes Q ↔
      P.xVec 0 * Q.zVec 0 + P.zVec 0 * Q.xVec 0 +
      (P.xVec 1 * Q.zVec 1 + P.zVec 1 * Q.xVec 1) +
      (P.xVec 2 * Q.zVec 2 + P.zVec 2 * Q.xVec 2) = 0 := by
  rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, symplecticInner_fin3]

/-- Noncontextual subset $\mathcal{S}_{\mathrm{nc}}$ of Eq. (13) (`main.tex:281-282`). -/
def exampleSnc : Finset (UnsignedPauli (Fin 3)) :=
  {pZII, pIXI, pIYI, pIZX, pIZY, pIZZ, pZXI, pZYI, pZZX, pZZY, pZZZ}

/-- Contextual subset $\mathcal{S}_{\mathrm{c}}$ of Eq. (13) (`main.tex:283`). -/
def exampleSc : Finset (UnsignedPauli (Fin 3)) :=
  {pIIX, pIIY, pIIZ}

/-- Full term set $\mathcal{S} = \mathcal{S}_{\mathrm{nc}} \cup \mathcal{S}_{\mathrm{c}}$ of
Eq. (13). -/
def exampleS : Finset (UnsignedPauli (Fin 3)) :=
  exampleSnc ∪ exampleSc

/-- The 5 clique generators `A₁, ..., A₅` of Eq. (14) (`main.tex:289-292`). -/
def exampleA : Fin 5 → UnsignedPauli (Fin 3) :=
  ![pIXI, pIYI, pIZX, pIZY, pIZZ]

/-- Canonical noncontextual generating set for Section 2.4 (`M = 1, N = 5`, `G = {ZII}`,
`A = {IXI, IYI, IZX, IZY, IZZ}`, `main.tex:286-295`). -/
def exampleGen : NoncontextualGenerators (Fin 3) where
  M := 1
  N := 5
  G := ![pZII]
  A := exampleA
  G_comm j₁ j₂ := by
    rw [Fin.eq_zero j₁, Fin.eq_zero j₂]
    exact UnsignedPauli.commutes_refl _
  G_indep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.eq_zero i]
    have h0 := congrArg (fun w : Fin 3 → ZMod 2 × ZMod 2 ↦ (w 0).2) hc
    simpa [pZII, UnsignedPauli.symplecticVec_apply] using h0
  GA_comm j i := by
    rw [Fin.eq_zero j, commutes_fin3_iff]
    fin_cases i <;> decide
  A_anticomm := by
    intro i j hij
    rw [commutes_fin3_iff]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  A_notMem_span i hmem := by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    rw [Finsupp.sum_fintype _ _ (by intro; simp)] at hf
    have h1 := congrArg (fun w : Fin 3 → ZMod 2 × ZMod 2 ↦ w 1) hf
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      Matrix.cons_val_zero, pZII, UnsignedPauli.symplecticVec_apply, Matrix.cons_val_one,
      Prod.smul_mk, smul_zero] at h1
    fin_cases i <;>
      simp [exampleA, pIXI, pIYI, pIZX, pIZY, pIZZ] at h1

private lemma mem_exampleGen_sympSpan_iff {v : Fin 3 → ZMod 2 × ZMod 2} :
    v ∈ exampleGen.sympSpan ↔ v 1 = (0, 0) ∧ v 2 = (0, 0) ∧ (v 0).1 = 0 := by
  rw [exampleGen.mem_sympSpan_iff]
  have hsum1 : ∀ (f : Fin exampleGen.M → Fin 3 → ZMod 2 × ZMod 2),
      ∑ j : Fin exampleGen.M, f j = f ⟨0, by decide⟩ := fun f ↦ by
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · intro j _ hj; exfalso; apply hj; ext
      change j.val = 0
      have hlt : j.val < 1 := j.isLt
      omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · rintro ⟨c, rfl⟩
    rw [hsum1]
    simp [exampleGen, pZII, UnsignedPauli.symplecticVec_apply]
  · rintro ⟨h1, h2, h0x⟩
    refine ⟨fun _ ↦ (v 0).2, ?_⟩
    rw [hsum1]
    ext q
    · fin_cases q
      · simpa [exampleGen, pZII, UnsignedPauli.symplecticVec_apply] using h0x.symm
      · simpa [exampleGen, pZII, UnsignedPauli.symplecticVec_apply] using
          (congrArg Prod.fst h1).symm
      · simpa [exampleGen, pZII, UnsignedPauli.symplecticVec_apply] using
          (congrArg Prod.fst h2).symm
    · fin_cases q
      · simp [exampleGen, pZII, UnsignedPauli.symplecticVec_apply]
      · simpa [exampleGen, pZII, UnsignedPauli.symplecticVec_apply] using
          (congrArg Prod.snd h1).symm
      · simpa [exampleGen, pZII, UnsignedPauli.symplecticVec_apply] using
          (congrArg Prod.snd h2).symm

/-- `exampleGen.generatorSet` generates the exact same inference closure as `exampleSnc`. -/
theorem exampleGen_closure_eq :
    closureUnderInference exampleGen.generatorSet =
      closureUnderInference (exampleSnc : Set (UnsignedPauli (Fin 3))) := by
  apply Set.Subset.antisymm
  · refine closureUnderInference_mono ?_
    intro P hP
    rw [exampleGen.mem_generatorSet_iff] at hP
    rcases hP with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · rw [Fin.eq_zero j]; simp [exampleGen, exampleSnc]
    · fin_cases i <;> simp [exampleGen, exampleA, exampleSnc]
  · rw [← closureUnderInference_idem exampleGen.generatorSet]
    refine closureUnderInference_mono ?_
    intro P hP
    rw [exampleGen.closureUnderInference_generatorSet_eq, exampleGen.mem_generatedSet_iff]
    simp only [Finset.mem_coe, exampleSnc, Finset.mem_insert, Finset.mem_singleton] at hP
    have hsp : ∀ Q : UnsignedPauli (Fin 3),
        Q.xVec 1 = 0 → Q.zVec 1 = 0 → Q.xVec 2 = 0 → Q.zVec 2 = 0 → Q.xVec 0 = 0 →
        Q.symplecticVec ∈ exampleGen.sympSpan := fun Q h1x h1z h2x h2z h0x ↦ by
      rw [mem_exampleGen_sympSpan_iff]
      simp only [UnsignedPauli.symplecticVec_apply, h1x, h1z, h2x, h2z, h0x, and_self]
    have hcos : ∀ (Q : UnsignedPauli (Fin 3)) (k : Fin 5),
        Q.xVec 1 = (exampleA k).xVec 1 → Q.zVec 1 = (exampleA k).zVec 1 →
        Q.xVec 2 = (exampleA k).xVec 2 → Q.zVec 2 = (exampleA k).zVec 2 →
        Q.xVec 0 = (exampleA k).xVec 0 →
        ∃ i : Fin exampleGen.N, (Q.unsignedMul (exampleGen.A i)).symplecticVec ∈
          exampleGen.sympSpan := fun Q k h1x h1z h2x h2z h0x ↦ by
      refine ⟨k, ?_⟩
      rw [mem_exampleGen_sympSpan_iff]
      have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
      simp only [exampleGen, UnsignedPauli.symplecticVec_apply, UnsignedPauli.xVec_unsignedMul,
        UnsignedPauli.zVec_unsignedMul, Pi.add_apply, h1x, h1z, h2x, h2z, h0x, hz2, and_self]
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (hsp pZII rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pIXI 0 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pIYI 1 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pIZX 2 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pIZY 3 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pIZZ 4 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pZXI 0 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pZYI 1 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pZZX 2 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pZZY 3 rfl rfl rfl rfl rfl)
    · exact Or.inr (hcos pZZZ 4 rfl rfl rfl rfl rfl)

/-- `exampleSnc` is noncontextual (`main.tex:286`). -/
theorem exampleSnc_isNoncontextual :
    IsNoncontextual (exampleSnc : Set (UnsignedPauli (Fin 3))) :=
  isNoncontextual_iff.mpr ⟨exampleGen.inducedExpect (fun _ ↦ 1) (fun _ ↦ 1),
    (exampleGen.isConsistentValuation_inducedExpect (fun _ ↦ Or.inl rfl)
      (fun _ ↦ Or.inl rfl)).of_closure_eq exampleGen_closure_eq⟩

/-- `exampleSnc` is closed under inference within `exampleS` (`main.tex:278-286`). -/
theorem exampleSnc_closed_within :
    IsClosedUnderInferenceWithin (exampleSnc : Set (UnsignedPauli (Fin 3)))
      (exampleS : Set (UnsignedPauli (Fin 3))) := by
  rw [isClosedUnderInferenceWithin_iff]
  refine ⟨by intro P hP; exact Finset.mem_union_left _ hP, fun P hPS hPcl ↦ ?_⟩
  rw [← exampleGen_closure_eq, exampleGen.closureUnderInference_generatorSet_eq,
    exampleGen.mem_generatedSet_iff] at hPcl
  simp only [Finset.mem_coe, exampleS, Finset.mem_union] at hPS
  rcases hPS with hnc | hc
  · exact hnc
  · exfalso
    have hnot_mem : ∀ Q : UnsignedPauli (Fin 3), Q.xVec 1 = 0 → Q.zVec 1 = 0 →
        (Q.xVec 2 ≠ 0 ∨ Q.zVec 2 ≠ 0) →
        ¬ (Q.symplecticVec ∈ exampleGen.sympSpan ∨
          ∃ i : Fin exampleGen.N,
            (Q.unsignedMul (exampleGen.A i)).symplecticVec ∈ exampleGen.sympSpan) := by
      intro Q h1x h1z h2 hmem
      rcases hmem with hsp | ⟨i, hcos⟩
      · rw [mem_exampleGen_sympSpan_iff] at hsp
        have h2eq := Prod.mk.inj (by simpa only [UnsignedPauli.symplecticVec_apply] using hsp.2.1)
        rcases h2 with h2x | h2z
        · exact h2x h2eq.1
        · exact h2z h2eq.2
      · rw [mem_exampleGen_sympSpan_iff] at hcos
        have h1eq := Prod.mk.inj (by
          simpa only [exampleGen, UnsignedPauli.symplecticVec_apply, UnsignedPauli.xVec_unsignedMul,
            UnsignedPauli.zVec_unsignedMul, Pi.add_apply, h1x, h1z, zero_add] using hcos.1)
        fin_cases i <;> revert h1eq <;> decide
    simp only [exampleSc, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hnot_mem pIIX rfl rfl (Or.inl (by decide)) hPcl
    · exact hnot_mem pIIY rfl rfl (Or.inl (by decide)) hPcl
    · exact hnot_mem pIIZ rfl rfl (Or.inr (by decide)) hPcl

/-- The universally commuting subset of `exampleSnc` is $\mathcal{Z} = \{ZII\}$ (`main.tex:286`). -/
theorem exampleSnc_universalCommuting :
    universalCommuting (exampleSnc : Set (UnsignedPauli (Fin 3))) = {pZII} := by
  ext P
  rw [mem_universalCommuting_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hmem, hcomm⟩
    simp only [Finset.mem_coe, exampleSnc, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; have h := hcomm pIYI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIYI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
    · exfalso; have h := hcomm pIXI (by simp [exampleSnc])
      rw [commutes_fin3_iff] at h; revert h; decide
  · rintro rfl
    refine ⟨by simp [exampleSnc], fun Q hQ ↦ ?_⟩
    rw [commutes_fin3_iff]
    simp only [Finset.mem_coe, exampleSnc, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For any noncontextual state on `exampleGen`, the contextual subspace has dimension
$2^{3 - 1 - 1} = 2$ (1 effective qubit inside the 2-qubit space $\mathcal{H}_2$). -/
theorem example_finrank_contextualSubspace (st : NoncontextualState exampleGen) :
    Module.finrank ℂ (contextualSubspace st) = 2 := by
  rw [finrank_contextualSubspace]
  norm_num [exampleGen]

/-- The contextual Hamiltonian $H_{\mathrm{c}} = h_{IIX} IIX + h_{IIY} IIY + h_{IIZ} IIZ$ of
Section 2.4 Eq. (15) (`main.tex:299`). -/
def exampleHc (hX hY hZ : ℝ) : PauliHamiltonian (Fin 3) where
  terms := exampleSc
  coeff P := if P = pIIX then hX else if P = pIIY then hY else if P = pIIZ then hZ else 0

/-- **Eq. (16) (`main.tex:303`)**: restricting $H_{\mathrm{c}}$ to the two qubits
`{q : Fin 3 // q ∉ {0}}` with qubit 0 fixed to `|0⟩` (`b = 0`) yields
$h_{IIX} IX + h_{IIY} IY + h_{IIZ} IZ$. -/
theorem example_restrictHamiltonian_toMatrix (hX hY hZ : ℝ) :
    (restrictHamiltonian ({0} : Finset (Fin 3)) 0 (exampleHc hX hY hZ)).toMatrix =
      (hX : ℂ) • (restrictPauli ({0} : Finset (Fin 3)) pIIX).toMatrix +
      (hY : ℂ) • (restrictPauli ({0} : Finset (Fin 3)) pIIY).toMatrix +
      (hZ : ℂ) • (restrictPauli ({0} : Finset (Fin 3)) pIIZ).toMatrix := by
  have h12 :
      restrictPauli ({0} : Finset (Fin 3)) pIIX ≠ restrictPauli ({0} : Finset (Fin 3)) pIIY :=
    fun h ↦ by
      have hz := congrArg (fun P ↦ P.zVec ⟨2, by decide⟩) h
      simp only [zVec_restrictPauli] at hz; revert hz; decide
  have h13 :
      restrictPauli ({0} : Finset (Fin 3)) pIIX ≠ restrictPauli ({0} : Finset (Fin 3)) pIIZ :=
    fun h ↦ by
      have hx := congrArg (fun P ↦ P.xVec ⟨2, by decide⟩) h
      simp only [xVec_restrictPauli] at hx; revert hx; decide
  have h23 :
      restrictPauli ({0} : Finset (Fin 3)) pIIY ≠ restrictPauli ({0} : Finset (Fin 3)) pIIZ :=
    fun h ↦ by
      have hx := congrArg (fun P ↦ P.xVec ⟨2, by decide⟩) h
      simp only [xVec_restrictPauli] at hx; revert hx; decide
  have hterms :
      (restrictHamiltonian ({0} : Finset (Fin 3)) 0 (exampleHc hX hY hZ)).terms =
        {restrictPauli ({0} : Finset (Fin 3)) pIIX,
         restrictPauli ({0} : Finset (Fin 3)) pIIY,
         restrictPauli ({0} : Finset (Fin 3)) pIIZ} := by
    rw [terms_restrictHamiltonian]
    ext Q
    simp only [Finset.mem_image, Finset.mem_filter, exampleHc, exampleSc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨P, ⟨rfl | rfl | rfl, _⟩, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨pIIX, ⟨Or.inl rfl, by decide⟩, rfl⟩
      · exact ⟨pIIY, ⟨Or.inr (Or.inl rfl), by decide⟩, rfl⟩
      · exact ⟨pIIZ, ⟨Or.inr (Or.inr rfl), by decide⟩, rfl⟩
  have hXY : pIIX ≠ pIIY := fun h ↦ h12 (congrArg (restrictPauli _) h)
  have hXZ : pIIX ≠ pIIZ := fun h ↦ h13 (congrArg (restrictPauli _) h)
  have hYZ : pIIY ≠ pIIZ := fun h ↦ h23 (congrArg (restrictPauli _) h)
  have hcoeffX : (restrictHamiltonian ({0} : Finset (Fin 3)) 0 (exampleHc hX hY hZ)).coeff
      (restrictPauli ({0} : Finset (Fin 3)) pIIX) = hX := by
    rw [coeff_restrictHamiltonian, Finset.sum_filter]
    change ∑ P ∈ ({pIIX, pIIY, pIIZ} : Finset (UnsignedPauli (Fin 3))), _ = hX
    rw [Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]),
      Finset.sum_singleton]
    have hx0 : ∀ q ∈ ({0} : Finset (Fin 3)), pIIX.xVec q = 0 := by decide
    simp [hx0, h12.symm, h13.symm, fixedQubitSign_zero, exampleHc]
  have hcoeffY : (restrictHamiltonian ({0} : Finset (Fin 3)) 0 (exampleHc hX hY hZ)).coeff
      (restrictPauli ({0} : Finset (Fin 3)) pIIY) = hY := by
    rw [coeff_restrictHamiltonian, Finset.sum_filter]
    change ∑ P ∈ ({pIIX, pIIY, pIIZ} : Finset (UnsignedPauli (Fin 3))), _ = hY
    rw [Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]),
      Finset.sum_singleton]
    have hy0 : ∀ q ∈ ({0} : Finset (Fin 3)), pIIY.xVec q = 0 := by decide
    simp [hy0, h12, h23.symm, hXY.symm, fixedQubitSign_zero, exampleHc]
  have hcoeffZ : (restrictHamiltonian ({0} : Finset (Fin 3)) 0 (exampleHc hX hY hZ)).coeff
      (restrictPauli ({0} : Finset (Fin 3)) pIIZ) = hZ := by
    rw [coeff_restrictHamiltonian, Finset.sum_filter]
    change ∑ P ∈ ({pIIX, pIIY, pIIZ} : Finset (UnsignedPauli (Fin 3))), _ = hZ
    rw [Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]),
      Finset.sum_singleton]
    have hz0 : ∀ q ∈ ({0} : Finset (Fin 3)), pIIZ.xVec q = 0 := by decide
    simp [hz0, h13, h23, hXZ.symm, hYZ.symm, fixedQubitSign_zero, exampleHc]
  rw [PauliHamiltonian.toMatrix_eq_sum, hterms, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, hcoeffX, hcoeffY, hcoeffZ, add_assoc]
  · simp [h23]
  · simp [h12, h13]

/-- **Eq. (18) (`main.tex:311`)**: restricting $\mathcal{A} = \sum_{i=1}^5 r_i A_i$ to the two
remaining qubits `{q : Fin 3 // q ∉ {0}}` on states with qubit 0 fixed to `|0⟩` acts as
$r_1 XI + r_2 YI + r_3 ZX + r_4 ZY + r_5 ZZ$. -/
theorem example_rotatedOp_embedSubspace (st : NoncontextualState exampleGen)
    (φ : QubitHilbert {q : Fin 3 // q ∉ ({0} : Finset (Fin 3))}) :
    st.rotatedOp.toEuclideanLin (embedSubspace ({0} : Finset (Fin 3)) 0 φ) =
      embedSubspace ({0} : Finset (Fin 3)) 0
        ((∑ i : Fin exampleGen.N, (st.r i : ℂ) •
          (restrictPauli ({0} : Finset (Fin 3)) (exampleGen.A i)).toMatrix).toEuclideanLin φ) := by
  rw [st.rotatedOp_eq_sum, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  have hcomm : ∀ q ∈ ({0} : Finset (Fin 3)),
      (exampleGen.A i).commutes (UnsignedPauli.singleZ q) := by
    intro q hq
    rw [Finset.mem_singleton.mp hq, ← pZII_eq_singleZ]
    exact (exampleGen.GA_comm ⟨0, by decide⟩ i).symm
  rw [toEuclideanLin_embedSubspace_of_commute ({0} : Finset (Fin 3)) 0 hcomm φ,
    fixedQubitSign_zero, Complex.ofReal_one, one_smul]

/-! ### 2. Pure-state simultaneous vanishing counterexample for Theorem 1 -/

/-- Explicit noncontextual state on Eq. (13) with $q_1 = +1$ ($ZII \mapsto +1$) and
$\vec{r} = (1, 0, 0, 0, 0)$ ($IXI \mapsto +1$, $A_2,\dots,A_5 \mapsto 0$). -/
def exampleState0 : NoncontextualState exampleGen where
  q := fun _ ↦ 1
  r := fun i ↦ if i.val = 0 then 1 else 0
  q_pm_one _ := Or.inl rfl
  r_unit hN := by
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · norm_num
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma unsignedPauli_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : UnsignedPauli ι) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (P.toMatrix.toEuclideanLin ψ).ofLp u =
      (Complex.I ^ P.toPauliOp.phase.val) *
        (∏ q : ι, (-1 : ℂ) ^ (P.zVec q * (u q + P.xVec q)).val) * ψ.ofLp (u + P.xVec) := by
  rw [← UnsignedPauli.toPauliOp_toMatrix]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply,
    UnsignedPauli.xVec_toPauliOp, UnsignedPauli.zVec_toPauliOp]
  let v₀ : ι → ZMod 2 := u + P.xVec
  have hv₀ : u = v₀ + P.xVec := by
    ext q; simp only [v₀, Pi.add_apply]; rw [add_assoc]
    exact (by decide : ∀ a b : ZMod 2, a = a + (b + b)) (u q) (P.xVec q)
  rw [Finset.sum_eq_single v₀]
  · have hcond : (u = v₀ + P.xVec) ↔ True := iff_true_intro hv₀
    simp only [hcond, ↓reduceIte]; rfl
  · intro v _ hv
    have hne : u ≠ v + P.xVec := fun heq ↦ hv (by
      ext q
      have hq := congrFun heq q
      simp only [v₀, Pi.add_apply] at hq ⊢
      rw [hq, add_assoc]
      exact (by decide : ∀ a b : ZMod 2, a = a + (b + b)) (v q) (P.xVec q))
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ v₀)).elim

private lemma fin3_bitstrings_sum {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 → ZMod 2) → M) :
    ∑ u : Fin 3 → ZMod 2, f u =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      (f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1]) := by
  let e : (Fin 3 → ZMod 2) ≃ ZMod 2 × ZMod 2 × ZMod 2 :=
    { toFun := fun u ↦ (u 0, u 1, u 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun t ↦ rfl }
  rw [← Fintype.sum_equiv e.symm (fun t ↦ f (e.symm t)) f (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]
  have hz2 : ∀ (g : ZMod 2 → M), ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [hz2, e]
  abel

private lemma fin3_vec_add_eq (a b c d e f : ZMod 2) :
    (![a, b, c] : Fin 3 → ZMod 2) + ![d, e, f] = ![a + d, b + e, c + f] := by
  ext i; fin_cases i <;> rfl

/-- On Section 2.4 Eq. (13) with `exampleState0` ($ZII \mapsto +1, IXI \mapsto +1$), every
consistent unit pure state $|\psi\rangle$ satisfies $\langle IIX \rangle^2 + \langle IIY \rangle^2 +
\langle IIZ \rangle^2 = 1$ (it factors as $|0\rangle \otimes |+\rangle \otimes |\phi\rangle$ for a
pure 1-qubit state $|\phi\rangle$ on the Bloch sphere). -/
theorem pureExpect_sq_sum_exampleState0 {ψ : QubitHilbert (Fin 3)}
    (hcons : IsConsistentPureState exampleState0 ψ) :
    pureExpect pIIX.toMatrix ψ ^ 2 + pureExpect pIIY.toMatrix ψ ^ 2 +
      pureExpect pIIZ.toMatrix ψ ^ 2 = 1 := by
  have hnorm : ‖ψ‖ = 1 := hcons.norm_eq_one
  have hmem : ψ ∈ contextualSubspace exampleState0 :=
    (isConsistentPureState_iff_mem_contextualSubspace exampleState0 hnorm).mp hcons
  rw [mem_contextualSubspace_iff_eigenvector] at hmem
  have hZ : ∀ u : Fin 3 → ZMod 2, u 0 ≠ 0 → ψ.ofLp u = 0 := by
    have h0 := hmem.1 ⟨0, by decide⟩
    simp only [exampleGen, exampleState0, Complex.ofReal_one, one_smul] at h0
    change pZII.toMatrix.toEuclideanLin ψ = ψ at h0
    rw [pZII_eq_singleZ] at h0
    exact (singleZ_eigenvector_iff 0 0 ψ).mp (by simpa using h0)
  have hrot_eq : exampleState0.rotatedOp = pIXI.toMatrix := by
    rw [NoncontextualState.rotatedOp_eq_sum]
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin exampleGen.N)]
    · simp [exampleState0, exampleGen, exampleA]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [exampleState0, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hX : ∀ u : Fin 3 → ZMod 2, ψ.ofLp (u + ![0, 1, 0]) = ψ.ofLp u := fun u ↦ by
    have hA := hmem.2 (by decide : 0 < exampleGen.N)
    rw [hrot_eq] at hA
    have hu := congrArg (fun v : QubitHilbert (Fin 3) ↦ v.ofLp u) hA
    rw [unsignedPauli_toEuclideanLin_apply] at hu
    have hph : pIXI.toPauliOp.phase = 0 := by
      rw [UnsignedPauli.phase_toPauliOp, Fin.sum_univ_three]; decide
    have hprod : ∏ q : Fin 3, (-1 : ℂ) ^ (pIXI.zVec q * (u q + pIXI.xVec q)).val = 1 := by
      rw [Fin.prod_univ_three]; simp [pIXI]
    rw [hph, ZMod.val_zero, pow_zero, hprod, one_mul, one_mul] at hu
    exact hu
  set α : ℂ := ψ.ofLp ![0, 0, 0]
  set β : ℂ := ψ.ofLp ![0, 0, 1]
  have hv000 : ψ.ofLp ![0, 0, 0] = α := rfl
  have hv001 : ψ.ofLp ![0, 0, 1] = β := rfl
  have hv010 : ψ.ofLp ![0, 1, 0] = α := by
    simpa [fin3_vec_add_eq] using hX ![0, 0, 0]
  have hv011 : ψ.ofLp ![0, 1, 1] = β := by
    simpa [fin3_vec_add_eq] using hX ![0, 0, 1]
  have hv100 : ψ.ofLp ![1, 0, 0] = 0 := hZ ![1, 0, 0] (by decide)
  have hv101 : ψ.ofLp ![1, 0, 1] = 0 := hZ ![1, 0, 1] (by decide)
  have hv110 : ψ.ofLp ![1, 1, 0] = 0 := hZ ![1, 1, 0] (by decide)
  have hv111 : ψ.ofLp ![1, 1, 1] = 0 := hZ ![1, 1, 1] (by decide)
  have hnorm_ab : 2 * (α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2)) = 1 := by
    have h1 : (⟪ψ, ψ⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
    rw [PiLp.inner_apply, fin3_bitstrings_sum] at h1
    simp only [hv000, hv001, hv010, hv011, hv100, hv101, hv110, hv111,
      RCLike.inner_apply, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im] at h1
    linarith
  have hphX : pIIX.toPauliOp.phase = 0 := by
    rw [UnsignedPauli.phase_toPauliOp, Fin.sum_univ_three]; decide
  have hphY : pIIY.toPauliOp.phase = 1 := by
    rw [UnsignedPauli.phase_toPauliOp, Fin.sum_univ_three]; decide
  have hphZ : pIIZ.toPauliOp.phase = 0 := by
    rw [UnsignedPauli.phase_toPauliOp, Fin.sum_univ_three]; decide
  have hactX : ∀ u : Fin 3 → ZMod 2,
      (pIIX.toMatrix.toEuclideanLin ψ).ofLp u = ψ.ofLp (u + ![0, 0, 1]) := fun u ↦ by
    rw [unsignedPauli_toEuclideanLin_apply, hphX, ZMod.val_zero, pow_zero, one_mul,
      Fin.prod_univ_three]
    simp [pIIX]
  have hactY : ∀ u : Fin 3 → ZMod 2,
      (pIIY.toMatrix.toEuclideanLin ψ).ofLp u =
        Complex.I * (-1 : ℂ) ^ (u 2 + 1).val * ψ.ofLp (u + ![0, 0, 1]) := fun u ↦ by
    rw [unsignedPauli_toEuclideanLin_apply, hphY, show (1 : ZMod 4).val = 1 by decide, pow_one,
      Fin.prod_univ_three]
    simp [pIIY]
  have hactZ : ∀ u : Fin 3 → ZMod 2,
      (pIIZ.toMatrix.toEuclideanLin ψ).ofLp u = (-1 : ℂ) ^ (u 2).val * ψ.ofLp u := fun u ↦ by
    rw [unsignedPauli_toEuclideanLin_apply, hphZ, ZMod.val_zero, pow_zero, one_mul,
      Fin.prod_univ_three]
    have hu0 : u + pIIZ.xVec = u := by ext i; fin_cases i <;> simp [pIIZ]
    rw [hu0]
    simp [pIIZ]
  have hv2 : ∀ a b c : ZMod 2, (![a, b, c] : Fin 3 → ZMod 2) 2 = c := fun _ _ _ ↦ rfl
  have hexpX : pureExpect pIIX.toMatrix ψ = 4 * (α.re * β.re + α.im * β.im) := by
    rw [pureExpect_eq_re_inner, PiLp.inner_apply, fin3_bitstrings_sum]
    simp only [hactX, fin3_vec_add_eq, add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
      hv000, hv001, hv010, hv011, hv100, hv101, hv110, hv111, RCLike.inner_apply, Complex.add_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    ring
  have hexpY : pureExpect pIIY.toMatrix ψ = 4 * (α.re * β.im - α.im * β.re) := by
    rw [pureExpect_eq_re_inner, PiLp.inner_apply, fin3_bitstrings_sum]
    simp only [hactY, hv2, fin3_vec_add_eq, add_zero, zero_add,
      show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one,
      hv000, hv001, hv010, hv011, hv100, hv101, hv110, hv111, RCLike.inner_apply, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im]
    ring
  have hexpZ : pureExpect pIIZ.toMatrix ψ = 2 * (α.re ^ 2 + α.im ^ 2 - (β.re ^ 2 + β.im ^ 2)) := by
    rw [pureExpect_eq_re_inner, PiLp.inner_apply, fin3_bitstrings_sum]
    simp only [hactZ, hv2, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, neg_mul,
      hv000, hv001, hv010, hv011, hv100, hv101, hv110, hv111, RCLike.inner_apply, Complex.add_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.zero_re, Complex.zero_im]
    ring
  rw [hexpX, hexpY, hexpZ]
  nlinarith [sq_nonneg (α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2))]

/-- **Formalization note witness for Theorem 1**: there is NO single *pure* quantum state
consistent with `exampleState0` on `exampleSnc` for which all three operators
$IIX, IIY, IIZ \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$ simultaneously have expectation
value $0$. (Simultaneous vanishing holds for the density matrix `contextualMixedState exampleState0`
in `null_exp_thm`, while pure-state vanishing holds one operator at a time in
`null_exp_thm_pure_single`.) -/
theorem no_simultaneous_pure_null_exp_example :
    ¬ ∃ ψ : QubitHilbert (Fin 3),
      IsConsistentPureState exampleState0 ψ ∧
      ∀ P ∈ exampleSc, pureExpect P.toMatrix ψ = 0 := by
  rintro ⟨ψ, hcons, hall⟩
  have hsum := pureExpect_sq_sum_exampleState0 hcons
  have hX : pureExpect pIIX.toMatrix ψ = 0 := hall pIIX (by simp [exampleSc])
  have hY : pureExpect pIIY.toMatrix ψ = 0 := hall pIIY (by simp [exampleSc])
  have hZ : pureExpect pIIZ.toMatrix ψ = 0 := hall pIIZ (by simp [exampleSc])
  rw [hX, hY, hZ] at hsum
  norm_num at hsum

end WorkedExample

/-! ### 3. Intended-domain joint-hypothesis non-vacuity witnesses for all headline theorems -/

section NonVacuityWitnesses

/-- Non-vacuity witness for **Lemma A.1** (`blochball_mixed` and `blochball_pure`): 3 pairwise
anticommuting 2-qubit Pauli operators $\{XI, YI, ZI\}$ evaluated on the computational basis state
$|00\rangle$, yielding $\langle XI \rangle^2 + \langle YI \rangle^2 + \langle ZI \rangle^2 = 1
\le 1$. -/
theorem witness_lemma1_blochball :
    let B : Fin 3 → UnsignedPauli (Fin 2) :=
      ![UnsignedPauli.singleX 0, UnsignedPauli.singleY 0, UnsignedPauli.singleZ 0]
    let ψ : QubitHilbert (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2 → ZMod 2) 1)
    (Pairwise fun i j ↦ ¬ (B i).commutes (B j)) ∧
    ‖ψ‖ = 1 ∧
    (∑ i : Fin 3, pureExpect (B i).toMatrix ψ ^ 2 ≤ 1) ∧
    (∑ i : Fin 3, stateExpect (B i).toMatrix (pureState ψ) ^ 2 ≤ 1) := by
  intro B ψ
  have hanti : Pairwise fun i j ↦ ¬ (B i).commutes (B j) := by
    intro i j hij
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
      Fin.sum_univ_two]
    simp only [UnsignedPauli.symplecticVec_apply]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [B]
  have hψ : ‖ψ‖ = 1 := by
    have hinner : (⟪ψ, ψ⟫_ℂ).re = 1 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 2 → ZMod 2)]
      · simp [ψ]
      · intro u _ hu; simp [ψ, Pi.single_eq_of_ne hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hinner
    nlinarith [norm_nonneg ψ]
  exact ⟨hanti, hψ, blochball_pure hanti hψ, blochball_mixed hanti (isDensityMatrix_pureState hψ)⟩

/-- Non-vacuity witness for **Theorem 1** (`null_exp_thm`, `null_exp_thm_pure_single`) and
**Corollary 2** (`noncon_variational_noncontextual`, `noncon_variational_contextual_subspace`)
on the 3-qubit Eq. (13) Hamiltonian with $h_{ZII} = 1, h_{IXI} = 1, h_{IIZ} = 1$. -/
theorem witness_theorem1_and_corollary1_2 :
    let H : PauliHamiltonian (Fin 3) :=
      ⟨exampleS, fun P ↦ if P = pZII ∨ P = pIXI ∨ P = pIIZ then 1 else 0⟩
    H.groundEnergy ≤ contextualSubspaceEnergy exampleState0 H ∧
    contextualSubspaceEnergy exampleState0 H ≤ exampleState0.objFn (H.restrictTerms exampleSnc) ∧
    (∃ ρ : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ,
      IsDensityMatrix ρ ∧
      (∀ P ∈ exampleSnc, stateExpect P.toMatrix ρ = exampleState0.expectPauli P) ∧
      (∀ P ∈ exampleS \ exampleSnc, stateExpect P.toMatrix ρ = 0)) ∧
    (∃ ψ : QubitHilbert (Fin 3),
      ‖ψ‖ = 1 ∧
      (∀ Q ∈ exampleSnc, pureExpect Q.toMatrix ψ = exampleState0.expectPauli Q) ∧
      pureExpect pIIZ.toMatrix ψ = 0) := by
  intro H
  have hsub : exampleSnc ⊆ H.terms := Finset.subset_union_left
  have hcl : IsClosedUnderInferenceWithin (exampleSnc : Set (UnsignedPauli (Fin 3)))
      (H.terms : Set (UnsignedPauli (Fin 3))) := exampleSnc_closed_within
  have hvar := noncon_variational_contextual_subspace hsub hcl exampleGen exampleGen_closure_eq
    exampleState0
  have hthm := null_exp_thm hcl exampleGen exampleGen_closure_eq exampleState0
  have hIIZ_mem : pIIZ ∈ (H.terms : Set (UnsignedPauli (Fin 3))) \
      (exampleSnc : Set (UnsignedPauli (Fin 3))) := by
    refine ⟨Finset.mem_union_right _ (by simp [exampleSc]), ?_⟩
    simp only [Finset.mem_coe, exampleSnc, Finset.mem_insert, Finset.mem_singleton]
    push Not
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have := congrArg (fun P : UnsignedPauli (Fin 3) ↦ (P.xVec 0, P.xVec 1, P.xVec 2,
        P.zVec 0, P.zVec 1, P.zVec 2)) h <;> revert this <;> decide
  have hpure := null_exp_thm_pure_single hcl exampleGen exampleGen_closure_eq exampleState0 hIIZ_mem
  refine ⟨hvar.1, hvar.2.1, ?_, hpure⟩
  obtain ⟨ρ, hdm, hnc, hc⟩ := hthm
  exact ⟨ρ, hdm, fun P hP ↦ hnc P hP, fun P hP ↦ hc P (by simpa using hP)⟩

/-- Non-vacuity witness for **Corollary 1** (`no_qc_no_exp_of_finrank_one`): on 2 qubits with
$G = \{ZI\}$ ($M = 1$) and $A = \{IX, IY\}$ ($N = 2$), the contextual subspace has dimension
$2^{2 - 1 - 1} = 1$, so the unique consistent quantum state gives expectation value $0$ to
$IZ \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$. -/
theorem witness_corollary1_1 :
    ∃ (gen : NoncontextualGenerators (Fin 2)) (st : NoncontextualState gen),
      Module.finrank ℂ (contextualSubspace st) = 1 ∧
      let S_nc : Finset (UnsignedPauli (Fin 2)) :=
        {UnsignedPauli.singleZ 0, UnsignedPauli.singleX 1, UnsignedPauli.singleY 1}
      let S : Finset (UnsignedPauli (Fin 2)) := insert (UnsignedPauli.singleZ 1) S_nc
      IsClosedUnderInferenceWithin (S_nc : Set (UnsignedPauli (Fin 2)))
        (S : Set (UnsignedPauli (Fin 2))) ∧
      closureUnderInference gen.generatorSet =
        closureUnderInference (S_nc : Set (UnsignedPauli (Fin 2))) ∧
      ∀ ψ : QubitHilbert (Fin 2),
        IsConsistentPureState st ψ →
        pureExpect (UnsignedPauli.singleZ 1).toMatrix ψ = 0 := by
  let gen : NoncontextualGenerators (Fin 2) :=
    { M := 1
      N := 2
      G := ![UnsignedPauli.singleZ 0]
      A := ![UnsignedPauli.singleX 1, UnsignedPauli.singleY 1]
      G_comm := fun j₁ j₂ ↦ by
        rw [Fin.eq_zero j₁, Fin.eq_zero j₂]; exact UnsignedPauli.commutes_refl _
      G_indep := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i; rw [Fin.eq_zero i]
        have h0 := congrArg (fun w : Fin 2 → ZMod 2 × ZMod 2 ↦ (w 0).2) hc
        simpa [UnsignedPauli.symplecticVec_apply] using h0
      GA_comm := fun j i ↦ by
        rw [Fin.eq_zero j, UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
          PauliOp.symplecticInner_def, Fin.sum_univ_two]
        fin_cases i <;> simp [UnsignedPauli.symplecticVec_apply]
      A_anticomm := fun i j hij ↦ by
        dsimp only
        rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
          (simp [UnsignedPauli.symplecticVec_apply])
      A_notMem_span := fun i hmem ↦ by
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        obtain ⟨f, hf⟩ := hmem
        rw [Finsupp.sum_fintype _ _ (by intro; simp)] at hf
        have h1 := congrArg (fun w : Fin 2 → ZMod 2 × ZMod 2 ↦ (w 1).1) hf
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
          Matrix.cons_val_zero, UnsignedPauli.symplecticVec_apply, UnsignedPauli.xVec_singleZ,
          Pi.zero_apply] at h1
        fin_cases i <;> simp at h1 }
  let st : NoncontextualState gen :=
    { q := ![1]
      r := ![1, 0]
      q_pm_one := fun j ↦ by rw [Fin.eq_zero j]; exact Or.inl rfl
      r_unit := fun _ ↦ by rw [Fin.sum_univ_two]; norm_num }
  have hdim : Module.finrank ℂ (contextualSubspace st) = 1 := by
    rw [finrank_contextualSubspace]; norm_num [gen]
  let S_nc : Finset (UnsignedPauli (Fin 2)) :=
    {UnsignedPauli.singleZ 0, UnsignedPauli.singleX 1, UnsignedPauli.singleY 1}
  let S : Finset (UnsignedPauli (Fin 2)) := insert (UnsignedPauli.singleZ 1) S_nc
  have hgen_eq : closureUnderInference gen.generatorSet =
      closureUnderInference (S_nc : Set (UnsignedPauli (Fin 2))) := by
    congr 1
    ext P
    rw [gen.mem_generatorSet_iff]
    simp only [S_nc, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · rw [Fin.eq_zero j]; exact Or.inl rfl
      · fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
  have hZ1_not : UnsignedPauli.singleZ (1 : Fin 2) ∉ closureUnderInference gen.generatorSet := by
    rw [gen.closureUnderInference_generatorSet_eq, gen.mem_generatedSet_iff]
    rintro (hsp | ⟨i, hcos⟩)
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hsp
      have h1 := congrArg (fun w : Fin 2 → ZMod 2 × ZMod 2 ↦ (w 1).2) hc
      simp [gen, UnsignedPauli.symplecticVec_apply] at h1
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hcos
      have h1 := congrArg (fun w : Fin 2 → ZMod 2 × ZMod 2 ↦ (w 1).1) hc
      fin_cases i <;>
        simp [gen, UnsignedPauli.symplecticVec_apply, UnsignedPauli.xVec_unsignedMul] at h1
  have hcl : IsClosedUnderInferenceWithin (S_nc : Set (UnsignedPauli (Fin 2)))
      (S : Set (UnsignedPauli (Fin 2))) := by
    rw [isClosedUnderInferenceWithin_iff]
    refine ⟨by intro P hP; exact Finset.mem_insert_of_mem hP, fun P hPS hPcl ↦ ?_⟩
    simp only [S, Finset.coe_insert, Set.mem_insert_iff] at hPS
    rcases hPS with rfl | hnc
    · exfalso; rw [← hgen_eq] at hPcl; exact hZ1_not hPcl
    · exact hnc
  refine ⟨gen, st, hdim, hcl, hgen_eq, fun ψ hψ ↦ ?_⟩
  have hcor := no_qc_no_exp_of_finrank_one hcl gen hgen_eq st hdim hψ
  exact hcor.2 (UnsignedPauli.singleZ 1)
    ⟨by simp [S], fun hmem ↦ hZ1_not (hgen_eq ▸ subset_closureUnderInference _ hmem)⟩

/-- Non-vacuity witness for **Lemma A.2** (`diagonalize_commuting_paulis`): diagonalizing the
non-diagonal commuting 2-qubit pair $\{XX, ZZ\}$ via a sequence of at most $4$ Pauli
$\frac{\pi}{2}$-rotations. -/
theorem witness_lemma2_diagonalization :
    let B : Fin 2 → PauliOp (Fin 2) :=
      ![(UnsignedPauli.mk ![1, 1] ![0, 0]).toPauliOp,
        (UnsignedPauli.mk ![0, 0] ![1, 1]).toPauliOp]
    ∃ (L : List (PauliOp (Fin 2))) (m : Fin 2 ↪ Fin 2),
      L.length ≤ 4 ∧
      (∀ J ∈ L, IsHermitianPauli J) ∧
      ∀ i : Fin 2,
        pauliPiHalfSeq L * (B i).toMatrix * (pauliPiHalfSeq L)ᴴ =
          (UnsignedPauli.singleZ (m i)).toMatrix := by
  intro B
  have hH : ∀ i : Fin 2, IsHermitianPauli (B i) := fun i ↦ by
    fin_cases i <;> exact UnsignedPauli.isHermitianPauli_toPauliOp _
  have hcomm : ∀ i j : Fin 2, Commute (B i) (B j) := fun i j ↦ by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, B, Matrix.cons_val_zero, Matrix.cons_val_one,
        UnsignedPauli.symplecticVec_toPauliOp, UnsignedPauli.symplecticVec_apply] <;> decide
  have hind : LinearIndependent (ZMod 2) fun i : Fin 2 ↦ (B i).symplecticVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0x := congrArg (fun w : Fin 2 → ZMod 2 × ZMod 2 ↦ (w 0).1) hc
    have h0z := congrArg (fun w : Fin 2 → ZMod 2 × ZMod 2 ↦ (w 0).2) hc
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, UnsignedPauli.symplecticVec_toPauliOp, UnsignedPauli.symplecticVec_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at h0x h0z
    fin_cases i
    · exact h0x
    · exact h0z
  obtain ⟨L, m, hlen, hLH, hmat, _⟩ := diagonalize_commuting_paulis B hH hcomm hind
  exact ⟨L, m, hlen, hLH, hmat⟩

/-- Non-vacuity witness for Section 2.1/2.3 (`full_contextual_subspace_diagonalization` +
`ansatz_consistent_iff`) on Section 2.4's `exampleGen` / `exampleState0`. -/
theorem witness_full_diagonalization_and_ansatz :
    ∃ (D D_A : Matrix (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) ℂ)
      (m : Fin exampleGen.M ↪ Fin 3) (mA : Fin 3),
      D ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ ∧
      D_A ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ ∧
      mA ∉ Set.range m ∧
      IsConsistentPureState exampleState0
        ((Dᴴ * D_Aᴴ).toEuclideanLin (WithLp.toLp 2 (Pi.single (0 : Fin 3 → ZMod 2) 1))) := by
  obtain ⟨L_G, m, _, hLG_H, hDG, hrest⟩ := full_contextual_subspace_diagonalization exampleState0
  obtain ⟨L_R, L_A, mA, _, _, hLR_H, hLA_H, hmA_not, hDA_U, hDAG, hDAA⟩ :=
    hrest (by decide : 0 < exampleGen.N)
  let D := pauliPiHalfSeq L_G
  let D_A := pauliPiHalfSeq L_A * (pauliRotList L_R)ᴴ
  have hD_U : D ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ := pauliPiHalfSeq_mem_unitaryGroup hLG_H
  let χ : QubitHilbert (Fin 3) := WithLp.toLp 2 (Pi.single (0 : Fin 3 → ZMod 2) 1)
  have hχ_norm : ‖χ‖ = 1 := by
    have hinner : (⟪χ, χ⟫_ℂ).re = 1 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 3 → ZMod 2)]
      · simp [χ]
      · intro u _ hu; simp [χ, Pi.single_eq_of_ne hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hinner
    nlinarith [norm_nonneg χ]
  have hZ_fix : ∀ q : Fin 3, (UnsignedPauli.singleZ q).toMatrix.toEuclideanLin χ = χ := fun q ↦ by
    have h := (singleZ_eigenvector_iff q 0 χ).mpr fun u hu ↦ by
      have hne : u ≠ 0 := fun h0 ↦ hu (by simp [h0])
      simp [χ, Pi.single_eq_of_ne hne]
    simpa using h
  refine ⟨D, D_A, m, mA, hD_U, hDA_U, hmA_not, ?_⟩
  exact (ansatz_consistent_iff exampleState0 hD_U hDA_U m mA hDG hDAG (fun _ ↦ hDAA) hχ_norm).mpr
    ⟨fun j ↦ hZ_fix (m j), fun _ ↦ hZ_fix mA⟩

/-- Non-vacuity witness for Section 3.1 CS-VQE truncation (`truncateGenerators`,
`card_truncateGenerators_G`, `card_expanded_qubits`, `csvqe_energy_monotone`,
`freed_terms_characterization`) on `exampleGen` dropping `ZII` (`keep = ∅`), freeing `XII`. -/
theorem witness_csvqe_truncation :
    let H : PauliHamiltonian (Fin 3) :=
      ⟨{pZII, pIIZ, UnsignedPauli.singleX 0}, fun _ ↦ 1⟩
    let keep : Finset (Fin exampleGen.M) := ∅
    (truncateGenerators exampleGen keep).M = 0 ∧
    Fintype.card (Fin 3) - (truncateGenerators exampleGen keep).M = 3 ∧
    H.groundEnergy ≤ contextualSubspaceEnergy (truncateState exampleState0 keep) H ∧
    contextualSubspaceEnergy (truncateState exampleState0 keep) H ≤
      contextualSubspaceEnergy exampleState0 H ∧
    (∃ φ : QubitHilbert {q : Fin 3 // q ∉ (∅ : Finset (Fin 3))},
      ‖φ‖ = 1 ∧ |pureExpect (UnsignedPauli.singleX 0).toMatrix
        (embedSubspace (∅ : Finset (Fin 3)) 0 φ)| = 1) := by
  intro H keep
  have hM : (truncateGenerators exampleGen keep).M = 0 := by
    rw [card_truncateGenerators_G]; dsimp [exampleGen, keep]; decide
  have hq : Fintype.card (Fin 3) - (truncateGenerators exampleGen keep).M = 3 := by
    rw [hM]; decide
  have hmono := csvqe_energy_monotone exampleState0 keep H
  let m : Fin exampleGen.M ↪ Fin 3 :=
    ⟨fun _ ↦ 0, fun i j _ ↦ by
      have hi : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
      have hj : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
      exact Fin.ext (hi.trans hj.symm)⟩
  have hfreed := freed_terms_characterization m keep 0 (UnsignedPauli.singleX 0)
    ⟨fun j hj ↦ (Finset.notMem_empty j hj).elim,
      ⟨⟨0, by decide⟩, Finset.notMem_empty _, by
        rw [UnsignedPauli.commutes_singleZ_iff]
        have hm0 : m ⟨0, by decide⟩ = 0 := rfl
        rw [hm0]; simp⟩⟩
  refine ⟨hM, hq, hmono.1, hmono.2, ?_⟩
  have himg : keep.image m = ∅ := rfl
  exact himg ▸ hfreed.2

end NonVacuityWitnesses

end Papers.arxiv_2011_10027
