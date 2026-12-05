module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kirby, Andrew Tranter, Peter J.
   Love, "Contextual Subspace Variational Quantum Eigensolver", arXiv:2011.10027,
   https://arxiv.org/abs/2011.10027, DOI: https://doi.org/10.22331/q-2021-05-14-456. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Papers.arxiv_2011_10027.PauliAlgebra
public import Papers.arxiv_2011_10027.Noncontextual
public import Papers.arxiv_2011_10027.QuantumCorrection
public import Papers.arxiv_2011_10027.Diagonalization

/-!
# Hamiltonian Subspace Restriction and Contextual Subspace VQE (`arXiv:2011.10027`)

This module formalizes Sections 2.2, 2.3, 3.1, and Appendix B.1 of Kirby, Tranter, and Love,
*"Contextual Subspace Variational Quantum Eigensolver"* (`arXiv:2011.10027`).

## Main definitions

* `extendBits`, `embedSubspace`: isometric embedding of the `n₂ = n - |S₁|`-qubit Hilbert space
  $\mathcal{H}_2$ into the full $n$-qubit space $\mathcal{H} = \mathcal{H}_1 \otimes \mathcal{H}_2$
  fixing qubits in $S_1$ to computational basis values `b : ι → ZMod 2` (`main.tex:225-244`).
* `restrictPauli`, `fixedQubitSign`, `restrictHamiltonian`: restriction of Pauli operators and
  Pauli Hamiltonians to the $n_2$ remaining qubits (`main.tex:234-263`).
* `truncateGenerators`, `truncateState`: CS-VQE truncation dropping a subset of commuting
  generators $G \mapsto G'' \subseteq G$ (`main.tex:344-347, 712-735`).

## Main results

* `card_remQubits`: $n_2 = n - |S_1|$ (Eq. `\label{n_qubits_qc}`, `main.tex:260`).
* `mem_range_embedSubspace_iff`: exact characterization of the range of `embedSubspace` as the
  joint eigenspace of $\{Z_q\}_{q \in S_1}$.
* `pureExpect_embedSubspace_of_anticommute`, `toEuclideanLin_embedSubspace_of_commute`,
  `pureExpect_embedSubspace_hamiltonian`, `card_terms_restrictHamiltonian_le`: exact action of
  restricted Pauli terms and Hamiltonians (Eqs. `main.tex:241-255, 263`).
* `ansatz_consistent_iff`: Section 2.3 ansatz preparation in the `+1`-eigenspace of the rotated
  single-qubit $Z$ operators guarantees consistency with the noncontextual state
  (`main.tex:267-269`).
* `card_truncateGenerators_G`, `card_expanded_qubits`, `truncate_preserves_closed_under_inference`,
  `truncate_support_characterization`, `contextualSubspace_le_truncate`, `csvqe_energy_monotone`,
  `csvqe_strict_improvement`, `csvqe_full_vqe_limit`, `freed_terms_characterization`: complete
  CS-VQE theory from Section 3.1 and Appendix B.1 (`main.tex:341-357, 707-741`).
-/

public section

namespace Papers.arxiv_2011_10027

open PaperLib InformationTheory.Coding Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### 1. Subspace embedding and Hamiltonian restriction (Section 2.2, `main.tex:219-264`) -/

section SubspaceRestriction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma toEuclideanLin_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : QubitHilbert α) :
    (1 : Matrix (α → ZMod 2) (α → ZMod 2) ℂ).toEuclideanLin ψ = ψ := by
  ext x; simp

private lemma toEuclideanLin_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix (α → ZMod 2) (α → ZMod 2) ℂ) (ψ : QubitHilbert α) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_of_mem_unitaryGroup
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) : ‖U.toEuclideanLin ψ‖ = ‖ψ‖ := by
  have hinner : ⟪U.toEuclideanLin ψ, U.toEuclideanLin ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    have h1 : ⟪U.toEuclideanLin ψ, U.toEuclideanLin ψ⟫_ℂ =
        ⟪ψ, (Uᴴ * U).toEuclideanLin ψ⟫_ℂ := by
      rw [toEuclideanLin_mul_apply, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
        Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun x _ ↦ by ring
    have hUhU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [h1, hUhU, toEuclideanLin_one_apply]
  have hre := congrArg Complex.re hinner
  simp only [inner_self_eq_norm_sq_to_K] at hre
  have hsq : ‖U.toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast hre
  nlinarith [norm_nonneg (U.toEuclideanLin ψ), norm_nonneg ψ]

/-- **Eq. `\label{n_qubits_qc}` (`main.tex:260`)**: the number of remaining qubits after fixing a
subset `S₁` of stabilized qubits is $n_2 = n - |S_1|$. -/
theorem card_remQubits (S₁ : Finset ι) :
    Fintype.card {q : ι // q ∉ S₁} = Fintype.card ι - S₁.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Extend a bitstring `v` on the remaining qubits `{q // q ∉ S₁}` to all qubits `ι` by fixing
each `q ∈ S₁` to `b q`. -/
def extendBits (S₁ : Finset ι) (b : ι → ZMod 2) (v : {q : ι // q ∉ S₁} → ZMod 2) : ι → ZMod 2 :=
  fun q ↦ if h : q ∈ S₁ then b q else v ⟨q, h⟩

/-- Restrict a bitstring `u : ι → ZMod 2` to the remaining qubits `{q // q ∉ S₁}`. -/
def restrictBits (S₁ : Finset ι) (u : ι → ZMod 2) : {q : ι // q ∉ S₁} → ZMod 2 :=
  fun q ↦ u q.1

omit [Fintype ι] in
theorem extendBits_apply_mem (S₁ : Finset ι) (b : ι → ZMod 2) (v : {q : ι // q ∉ S₁} → ZMod 2)
    {q : ι} (hq : q ∈ S₁) : extendBits S₁ b v q = b q := by
  simp [extendBits, hq]

omit [Fintype ι] in
theorem extendBits_apply_notMem (S₁ : Finset ι) (b : ι → ZMod 2) (v : {q : ι // q ∉ S₁} → ZMod 2)
    {q : ι} (hq : q ∉ S₁) : extendBits S₁ b v q = v ⟨q, hq⟩ := by
  simp [extendBits, hq]

omit [Fintype ι] in
theorem restrictBits_extendBits (S₁ : Finset ι) (b : ι → ZMod 2)
    (v : {q : ι // q ∉ S₁} → ZMod 2) : restrictBits S₁ (extendBits S₁ b v) = v := by
  ext q
  simp [restrictBits, extendBits, q.2]

omit [Fintype ι] in
theorem extendBits_restrictBits (S₁ : Finset ι) (b : ι → ZMod 2) {u : ι → ZMod 2}
    (hu : ∀ q ∈ S₁, u q = b q) : extendBits S₁ b (restrictBits S₁ u) = u := by
  ext q
  by_cases hq : q ∈ S₁
  · simp [extendBits, hq, hu q hq]
  · simp [extendBits, restrictBits, hq]

omit [Fintype ι] in
theorem extendBits_injective (S₁ : Finset ι) (b : ι → ZMod 2) :
    Function.Injective (extendBits S₁ b) := fun _ _ h ↦ by
  have := congrArg (restrictBits S₁) h
  rwa [restrictBits_extendBits, restrictBits_extendBits] at this

private def embedSubspaceLin (S₁ : Finset ι) (b : ι → ZMod 2) :
    QubitHilbert {q : ι // q ∉ S₁} →ₗ[ℂ] QubitHilbert ι where
  toFun φ := WithLp.toLp 2 fun u ↦
    if ∀ q ∈ S₁, u q = b q then φ.ofLp (restrictBits S₁ u) else 0
  map_add' φ ψ := by
    ext u; dsimp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c φ := by
    ext u; dsimp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Isometric embedding $\mathcal{H}_2 \hookrightarrow \mathcal{H}_1 \otimes \mathcal{H}_2$
fixing the stabilized qubits `q ∈ S₁` to basis state `|b q⟩` (`main.tex:225-244`). -/
noncomputable def embedSubspace (S₁ : Finset ι) (b : ι → ZMod 2) :
    QubitHilbert {q : ι // q ∉ S₁} →ₗᵢ[ℂ] QubitHilbert ι :=
  LinearMap.isometryOfInner (embedSubspaceLin S₁ b) fun φ ψ ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [embedSubspaceLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit :
        ∑ u : ι → ZMod 2,
          ⟪if ∀ q ∈ S₁, u q = b q then φ.ofLp (restrictBits S₁ u) else 0,
           if ∀ q ∈ S₁, u q = b q then ψ.ofLp (restrictBits S₁ u) else 0⟫_ℂ =
        ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ ∀ q ∈ S₁, u q = b q),
          ⟪φ.ofLp (restrictBits S₁ u), ψ.ofLp (restrictBits S₁ u)⟫_ℂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit]
    refine Finset.sum_bij (fun u _ ↦ restrictBits S₁ u) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      rw [← extendBits_restrictBits S₁ b hu₁.2, ← extendBits_restrictBits S₁ b hu₂.2, heq]
    · intro v _
      refine ⟨extendBits S₁ b v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq ↦
        extendBits_apply_mem S₁ b v hq⟩, restrictBits_extendBits S₁ b v⟩
    · intro u _; rfl

theorem embedSubspace_apply (S₁ : Finset ι) (b : ι → ZMod 2)
    (φ : QubitHilbert {q : ι // q ∉ S₁}) (u : ι → ZMod 2) :
    (embedSubspace S₁ b φ).ofLp u =
      if ∀ q ∈ S₁, u q = b q then φ.ofLp (restrictBits S₁ u) else 0 := by rfl

theorem embedSubspace_apply_extendBits (S₁ : Finset ι) (b : ι → ZMod 2)
    (φ : QubitHilbert {q : ι // q ∉ S₁}) (v : {q : ι // q ∉ S₁} → ZMod 2) :
    (embedSubspace S₁ b φ).ofLp (extendBits S₁ b v) = φ.ofLp v := by
  rw [embedSubspace_apply]
  have h : ∀ q ∈ S₁, extendBits S₁ b v q = b q := fun q hq ↦ extendBits_apply_mem S₁ b v hq
  split_ifs
  rw [restrictBits_extendBits]

/-- Explicit action of single-qubit Pauli $Z_q$ on computational basis coordinates. -/
theorem singleZ_toEuclideanLin_apply (q : ι) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    ((UnsignedPauli.singleZ q).toMatrix.toEuclideanLin ψ).ofLp u =
      ((-1 : ℂ) ^ (u q).val) * ψ.ofLp u := by
  rw [← UnsignedPauli.toPauliOp_toMatrix]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply,
    UnsignedPauli.xVec_toPauliOp, UnsignedPauli.xVec_singleZ, add_zero,
    UnsignedPauli.zVec_toPauliOp, UnsignedPauli.zVec_singleZ]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte]
    have hph : (UnsignedPauli.singleZ q).toPauliOp.phase = 0 := by
      rw [UnsignedPauli.phase_toPauliOp]
      simp [UnsignedPauli.xVec_singleZ]
    have hprod : ∏ r : ι, (-1 : ℂ) ^ (Pi.single (M := fun _ ↦ ZMod 2) q (1 : ZMod 2) r * u r).val =
        (-1 : ℂ) ^ (u q).val := by
      rw [Finset.prod_eq_single q]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact (h (Finset.mem_univ q)).elim
    rw [hph, ZMod.val_zero, pow_zero, one_mul, hprod]
  · intro v _ hvu; simp [Ne.symm hvu]
  · intro h; exact (h (Finset.mem_univ u)).elim

/-- A vector `ψ` is a `(-1)^s`-eigenvector of single-qubit $Z_q$ iff it vanishes on all
computational basis states `u` with `u q ≠ s`. -/
theorem singleZ_eigenvector_iff (q : ι) (s : ZMod 2) (ψ : QubitHilbert ι) :
    (UnsignedPauli.singleZ q).toMatrix.toEuclideanLin ψ = ((-1 : ℂ) ^ s.val) • ψ ↔
      ∀ u : ι → ZMod 2, u q ≠ s → ψ.ofLp u = 0 := by
  constructor
  · intro h u hu
    have hu' := congrArg (fun x : QubitHilbert ι ↦ x.ofLp u) h
    rw [singleZ_toEuclideanLin_apply, PiLp.smul_apply, smul_eq_mul] at hu'
    rcases zmod2_cases (u q) with h1 | h1 <;> rcases zmod2_cases s with h2 | h2
    · exact (hu (h1.trans h2.symm)).elim
    · rw [h1, h2] at hu'
      simp only [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one, neg_mul] at hu'
      have h2z : (2 : ℂ) * ψ.ofLp u = 0 := by linear_combination hu'
      exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
    · rw [h1, h2] at hu'
      simp only [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one, neg_mul] at hu'
      have h2z : (2 : ℂ) * ψ.ofLp u = 0 := by linear_combination -hu'
      exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
    · exact (hu (h1.trans h2.symm)).elim
  · intro h
    ext u
    rw [singleZ_toEuclideanLin_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hu : u q = s
    · rw [hu]
    · rw [h u hu, mul_zero, mul_zero]

/-- The range of `embedSubspace S₁ b` is precisely the simultaneous eigenspace of $\{Z_q\}_{q ∈ S₁}$
with eigenvalues $(-1)^{b_q}$ (`main.tex:225, 238`). -/
theorem mem_range_embedSubspace_iff (S₁ : Finset ι) (b : ι → ZMod 2) (ψ : QubitHilbert ι) :
    ψ ∈ Set.range (embedSubspace S₁ b) ↔
      ∀ q ∈ S₁, (UnsignedPauli.singleZ q).toMatrix.toEuclideanLin ψ =
        ((-1 : ℂ) ^ (b q).val) • ψ := by
  simp_rw [singleZ_eigenvector_iff]
  constructor
  · rintro ⟨φ, rfl⟩ q hq u hu
    rw [embedSubspace_apply]
    have hnot : ¬ ∀ r ∈ S₁, u r = b r := fun hall ↦ hu (hall q hq)
    simp only [hnot, ↓reduceIte]
  · intro h
    refine ⟨WithLp.toLp 2 (fun v ↦ ψ.ofLp (extendBits S₁ b v)), ?_⟩
    ext u
    rw [embedSubspace_apply]
    split_ifs with hu
    · exact congrArg ψ.ofLp (extendBits_restrictBits S₁ b hu)
    · push Not at hu
      obtain ⟨q, hq, hne⟩ := hu
      exact (h q hq u hne).symm

/-- Restrict an unsigned Pauli operator $P = P_1 \otimes P_2$ to the remaining qubits
$\mathcal{H}_2$ (`main.tex:234-236`). -/
def restrictPauli (S₁ : Finset ι) (P : UnsignedPauli ι) : UnsignedPauli {q : ι // q ∉ S₁} :=
  ⟨fun q ↦ P.xVec q.1, fun q ↦ P.zVec q.1⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem xVec_restrictPauli (S₁ : Finset ι) (P : UnsignedPauli ι) (q : {q : ι // q ∉ S₁}) :
    (restrictPauli S₁ P).xVec q = P.xVec q.1 := by rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem zVec_restrictPauli (S₁ : Finset ι) (P : UnsignedPauli ι) (q : {q : ι // q ∉ S₁}) :
    (restrictPauli S₁ P).zVec q = P.zVec q.1 := by rfl

/-- The eigenvalue sign $p_1 = \pm 1$ of the $P_1$ tensor factor on the stabilized state
$\bigotimes_{q \in S_1} |b_q\rangle$ (`main.tex:236, 242`). -/
def fixedQubitSign (S₁ : Finset ι) (b : ι → ZMod 2) (P : UnsignedPauli ι) : ℝ :=
  ∏ q ∈ S₁, (-1 : ℝ) ^ (P.zVec q * b q).val

omit [Fintype ι] [DecidableEq ι] in
theorem fixedQubitSign_zero (S₁ : Finset ι) (P : UnsignedPauli ι) :
    fixedQubitSign S₁ 0 P = 1 := by
  simp [fixedQubitSign]

omit [Fintype ι] [DecidableEq ι] in
theorem fixedQubitSign_eq_one_or_neg_one (S₁ : Finset ι) (b : ι → ZMod 2) (P : UnsignedPauli ι) :
    fixedQubitSign S₁ b P = 1 ∨ fixedQubitSign S₁ b P = -1 := by
  unfold fixedQubitSign
  refine Finset.prod_induction (f := fun q ↦ (-1 : ℝ) ^ (P.zVec q * b q).val)
    (p := fun x : ℝ ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
  · rintro x y (rfl | rfl) (rfl | rfl) <;> norm_num
  · intro q _
    rcases zmod2_cases (P.zVec q * b q) with h | h <;> simp [h, ZMod.val_one]

/-- **Section 2.2 (`main.tex:236, 263`)**: any Pauli term $P$ that anticommutes with some
single-qubit stabilizer $Z_q$ ($q \in S_1$) has expectation value zero on every state in the
stabilized subspace. -/
theorem pureExpect_embedSubspace_of_anticommute (S₁ : Finset ι) (b : ι → ZMod 2)
    {P : UnsignedPauli ι} (hanti : ∃ q ∈ S₁, ¬ P.commutes (UnsignedPauli.singleZ q))
    (φ : QubitHilbert {q : ι // q ∉ S₁}) :
    pureExpect P.toMatrix (embedSubspace S₁ b φ) = 0 := by
  obtain ⟨q₀, hq₀, hnc⟩ := hanti
  have hx₀ : P.xVec q₀ ≠ 0 := by rwa [UnsignedPauli.commutes_singleZ_iff] at hnc
  rw [pureExpect_eq_re_inner, PiLp.inner_apply]
  have hzero : ∀ u : ι → ZMod 2,
      ⟪(embedSubspace S₁ b φ).ofLp u,
        (P.toMatrix.toEuclideanLin (embedSubspace S₁ b φ)).ofLp u⟫_ℂ = 0 := fun u ↦ by
    by_cases hu : ∀ q ∈ S₁, u q = b q
    · have hact : (P.toMatrix.toEuclideanLin (embedSubspace S₁ b φ)).ofLp u = 0 := by
        rw [← UnsignedPauli.toPauliOp_toMatrix]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply,
          UnsignedPauli.xVec_toPauliOp]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with huv
        · have hv_ne : ¬ ∀ q ∈ S₁, v q = b q := by
            intro hv
            have heq := congrFun huv q₀
            rw [Pi.add_apply, hu q₀ hq₀, hv q₀ hq₀] at heq
            have h0 : P.xVec q₀ = 0 := by
              have hsub := congrArg (fun t : ZMod 2 ↦ t - b q₀) heq
              simpa using hsub.symm
            exact hx₀ h0
          rw [embedSubspace_apply]; simp only [hv_ne, ↓reduceIte, mul_zero]
        · rw [zero_mul]
      rw [hact, inner_zero_right]
    · rw [embedSubspace_apply]; simp only [hu, ↓reduceIte, inner_zero_left]
  simp only [hzero, Finset.sum_const_zero, Complex.zero_re]

/-- **Eq. (`main.tex:241-242`)**: any Pauli term $P = P_1 \otimes P_2$ commuting with all $Z_q$
($q \in S_1$) acts on the stabilized subspace as $p_1 (\mathds{1}_{\mathcal{H}_1} \otimes P_2)$. -/
theorem toEuclideanLin_embedSubspace_of_commute (S₁ : Finset ι) (b : ι → ZMod 2)
    {P : UnsignedPauli ι} (hcomm : ∀ q ∈ S₁, P.commutes (UnsignedPauli.singleZ q))
    (φ : QubitHilbert {q : ι // q ∉ S₁}) :
    P.toMatrix.toEuclideanLin (embedSubspace S₁ b φ) =
      (fixedQubitSign S₁ b P : ℂ) •
        embedSubspace S₁ b ((restrictPauli S₁ P).toMatrix.toEuclideanLin φ) := by
  have hx0 : ∀ q ∈ S₁, P.xVec q = 0 :=
    fun q hq ↦ (UnsignedPauli.commutes_singleZ_iff P q).mp (hcomm q hq)
  have hphase : P.toPauliOp.phase = (restrictPauli S₁ P).toPauliOp.phase := by
    rw [UnsignedPauli.phase_toPauliOp, UnsignedPauli.phase_toPauliOp]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : ι ↦ q ∈ S₁)]
    have h1 : ∑ q ∈ Finset.univ.filter (fun q : ι ↦ q ∈ S₁),
        ((P.xVec q * P.zVec q).val : ZMod 4) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      simp [hx0 q hq.2]
    rw [h1, zero_add]
    refine Finset.sum_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : {q : ι // q ∉ S₁}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  ext u
  rw [PiLp.smul_apply, smul_eq_mul, embedSubspace_apply]
  split_ifs with hu
  · rw [← UnsignedPauli.toPauliOp_toMatrix, ← UnsignedPauli.toPauliOp_toMatrix]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply,
      UnsignedPauli.xVec_toPauliOp, UnsignedPauli.zVec_toPauliOp]
    let v₀ : ι → ZMod 2 := u + P.xVec
    have hv₀_eq : u = v₀ + P.xVec := by
      ext q; simp only [v₀, Pi.add_apply]; rw [add_assoc]
      exact (by decide : ∀ a b : ZMod 2, a = a + (b + b)) (u q) (P.xVec q)
    have hv₀_b : ∀ q ∈ S₁, v₀ q = b q := fun q hq ↦ by
      simp [v₀, hu q hq, hx0 q hq]
    let u₂ := restrictBits S₁ u
    let v₂ := u₂ + (restrictPauli S₁ P).xVec
    have hv₂_eq : u₂ = v₂ + (restrictPauli S₁ P).xVec := by
      ext q; simp only [v₂, Pi.add_apply]; rw [add_assoc]
      exact (by decide : ∀ a b : ZMod 2, a = a + (b + b)) (u₂ q) ((restrictPauli S₁ P).xVec q)
    have hv₂_val : restrictBits S₁ v₀ = v₂ := by ext q; rfl
    rw [Finset.sum_eq_single v₀]
    · simp only [hv₀_eq, ↓reduceIte]
      rw [Finset.sum_eq_single v₂]
      · have hv₂_eq' : restrictBits S₁ (v₀ + P.xVec) = v₂ + (restrictPauli S₁ P).xVec := by
          rw [← hv₀_eq]; exact hv₂_eq
        simp only [hv₂_eq', ↓reduceIte]
        rw [embedSubspace_apply]
        split_ifs
        rw [hv₂_val, hphase]
        have hprod :
            ∏ q : ι, (-1 : ℂ) ^ (P.zVec q * v₀ q).val =
              (fixedQubitSign S₁ b P : ℂ) *
                ∏ q : {q : ι // q ∉ S₁},
                  (-1 : ℂ) ^ ((restrictPauli S₁ P).zVec q * v₂ q).val := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : ι ↦ q ∈ S₁)]
          congr 1
          · unfold fixedQubitSign
            rw [Complex.ofReal_prod]
            have hfilt : Finset.univ.filter (fun q : ι ↦ q ∈ S₁) = S₁ := by ext q; simp
            rw [hfilt]
            refine Finset.prod_congr rfl fun q hq ↦ ?_
            rw [hv₀_b q hq]; norm_cast
          · refine Finset.prod_bij
              (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : {q : ι // q ∉ S₁}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
        rw [hprod]; ring
      · intro w₂ _ hw₂
        have hne : restrictBits S₁ (v₀ + P.xVec) ≠ w₂ + (restrictPauli S₁ P).xVec := by
          rw [← hv₀_eq]
          intro heq
          apply hw₂
          ext q
          have hq := congrFun heq q
          simp only [v₂, u₂, Pi.add_apply] at hq ⊢
          rw [hq, add_assoc]
          exact (by decide : ∀ a b : ZMod 2, a = a + (b + b)) (w₂ q) ((restrictPauli S₁ P).xVec q)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ v₂)).elim
    · intro v _ hv
      have hne : u ≠ v + P.xVec := fun heq ↦ hv (by
        ext q
        have hq := congrFun heq q
        simp only [v₀, Pi.add_apply] at hq ⊢
        rw [hq, add_assoc]
        exact (by decide : ∀ a b : ZMod 2, a = a + (b + b)) (v q) (P.xVec q))
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ v₀)).elim
  · rw [mul_zero, ← UnsignedPauli.toPauliOp_toMatrix]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply,
      UnsignedPauli.xVec_toPauliOp]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with huv
    · have hv_not : ¬ ∀ q ∈ S₁, v q = b q := by
        intro hv; apply hu; intro q hq
        rw [congrFun huv q, Pi.add_apply, hv q hq, hx0 q hq, add_zero]
      rw [embedSubspace_apply]; simp only [hv_not, ↓reduceIte, mul_zero]
    · rw [zero_mul]

/-- Expectation value of a commuting Pauli term on the stabilized subspace reduces to its
restriction on $\mathcal{H}_2$ multiplied by `fixedQubitSign S₁ b P` (`main.tex:241-248`). -/
theorem pureExpect_embedSubspace_of_commute (S₁ : Finset ι) (b : ι → ZMod 2)
    {P : UnsignedPauli ι} (hcomm : ∀ q ∈ S₁, P.commutes (UnsignedPauli.singleZ q))
    (φ : QubitHilbert {q : ι // q ∉ S₁}) :
    pureExpect P.toMatrix (embedSubspace S₁ b φ) =
      fixedQubitSign S₁ b P * pureExpect (restrictPauli S₁ P).toMatrix φ := by
  rw [pureExpect_eq_re_inner, toEuclideanLin_embedSubspace_of_commute S₁ b hcomm φ,
    inner_smul_right, (embedSubspace S₁ b).inner_map_map, Complex.re_ofReal_mul,
    ← pureExpect_eq_re_inner]

/-- **Eq. (`main.tex:254-255`)**: restriction of a Pauli Hamiltonian $H'$ to the $n_2 = n - |S_1|$
remaining qubits $\mathcal{H}_2$, dropping terms anticommuting with $\{Z_q\}_{q \in S_1}$ and
combining commuting terms that share the same $\mathcal{H}_2$ tensor factor $P_2$. -/
def restrictHamiltonian (S₁ : Finset ι) (b : ι → ZMod 2) (H : PauliHamiltonian ι) :
    PauliHamiltonian {q : ι // q ∉ S₁} where
  terms := (H.terms.filter fun P ↦ ∀ q ∈ S₁, P.xVec q = 0).image (restrictPauli S₁)
  coeff Q :=
    ∑ P ∈ H.terms.filter fun P ↦ (∀ q ∈ S₁, P.xVec q = 0) ∧ restrictPauli S₁ P = Q,
      fixedQubitSign S₁ b P * H.coeff P

theorem terms_restrictHamiltonian (S₁ : Finset ι) (b : ι → ZMod 2) (H : PauliHamiltonian ι) :
    (restrictHamiltonian S₁ b H).terms =
      (H.terms.filter fun P ↦ ∀ q ∈ S₁, P.xVec q = 0).image (restrictPauli S₁) := by rfl

theorem coeff_restrictHamiltonian (S₁ : Finset ι) (b : ι → ZMod 2) (H : PauliHamiltonian ι)
    (Q : UnsignedPauli {q : ι // q ∉ S₁}) :
    (restrictHamiltonian S₁ b H).coeff Q =
      ∑ P ∈ H.terms.filter fun P ↦ (∀ q ∈ S₁, P.xVec q = 0) ∧ restrictPauli S₁ P = Q,
        fixedQubitSign S₁ b P * H.coeff P := by rfl

/-- **Eq. (`main.tex:248-255`)**: for any state `φ` on the $n_2$ remaining qubits, the expectation
value of the full Hamiltonian $H$ in `embedSubspace S₁ b φ` equals the expectation value of the
restricted $n_2$-qubit Hamiltonian `restrictHamiltonian S₁ b H` in `φ`. -/
theorem pureExpect_embedSubspace_hamiltonian (S₁ : Finset ι) (b : ι → ZMod 2)
    (H : PauliHamiltonian ι) (φ : QubitHilbert {q : ι // q ∉ S₁}) :
    pureExpect H.toMatrix (embedSubspace S₁ b φ) =
      pureExpect (restrictHamiltonian S₁ b H).toMatrix φ := by
  rw [H.pureExpect_toMatrix, (restrictHamiltonian S₁ b H).pureExpect_toMatrix]
  rw [← Finset.sum_filter_add_sum_filter_not H.terms (fun P ↦ ∀ q ∈ S₁, P.xVec q = 0)]
  have hanti :
      ∑ P ∈ H.terms.filter (fun P ↦ ¬ ∀ q ∈ S₁, P.xVec q = 0),
        H.coeff P * pureExpect P.toMatrix (embedSubspace S₁ b φ) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    have hnot : ∃ q ∈ S₁, ¬ P.commutes (UnsignedPauli.singleZ q) := by
      have hex := hP.2; push Not at hex
      obtain ⟨q, hq, hne⟩ := hex
      exact ⟨q, hq, fun hc ↦ hne ((UnsignedPauli.commutes_singleZ_iff P q).mp hc)⟩
    rw [pureExpect_embedSubspace_of_anticommute S₁ b hnot φ, mul_zero]
  rw [hanti, add_zero]
  have hcomm_sum :
      ∑ P ∈ H.terms.filter (fun P ↦ ∀ q ∈ S₁, P.xVec q = 0),
        H.coeff P * pureExpect P.toMatrix (embedSubspace S₁ b φ) =
      ∑ P ∈ H.terms.filter (fun P ↦ ∀ q ∈ S₁, P.xVec q = 0),
        (fixedQubitSign S₁ b P * H.coeff P) * pureExpect (restrictPauli S₁ P).toMatrix φ := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    rw [pureExpect_embedSubspace_of_commute S₁ b
      (fun q hq ↦ (UnsignedPauli.commutes_singleZ_iff P q).mpr (hP.2 q hq)) φ]
    ring
  rw [hcomm_sum, terms_restrictHamiltonian]
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrictPauli S₁)
    (t := (H.terms.filter fun P ↦ ∀ q ∈ S₁, P.xVec q = 0).image (restrictPauli S₁))
    (fun P hP ↦ Finset.mem_image_of_mem _ hP)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [coeff_restrictHamiltonian, Finset.sum_mul]
  have hfilt_eq :
      (H.terms.filter fun P ↦ ∀ q ∈ S₁, P.xVec q = 0).filter (fun P ↦ restrictPauli S₁ P = Q) =
        H.terms.filter fun P ↦ (∀ q ∈ S₁, P.xVec q = 0) ∧ restrictPauli S₁ P = Q := by
    ext P; simp [and_assoc]
  rw [hfilt_eq]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [Finset.mem_filter] at hP
  rw [hP.2.2]

/-- **Section 2.2 (`main.tex:263`)**: restricting to the stabilized subspace never increases the
number of Hamiltonian terms (anticommuting terms drop out and terms sharing $P_2$ merge). -/
theorem card_terms_restrictHamiltonian_le (S₁ : Finset ι) (b : ι → ZMod 2)
    (H : PauliHamiltonian ι) :
    (restrictHamiltonian S₁ b H).terms.card ≤ H.terms.card := by
  rw [terms_restrictHamiltonian]
  exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-! ### 2. Ansatz consistency in the rotated basis (Section 2.3, `main.tex:265-272`) -/

/-- **Section 2.3 (`main.tex:267-269`)**: given diagonalizing unitaries $D$ (mapping each
$q_j G_j \mapsto Z_{m(j)}$) and $D_{\mathcal{A}'}$ (fixing each $Z_{m(j)}$ and mapping
$D \mathcal{A} D^\dagger \mapsto Z_{m_A}$ when $N > 0$), preparing a unit ansatz $|\chi\rangle$
in the $+1$-eigenspace of $\{Z_{m(j)}\} \cup \{Z_{m_A}\}$ and applying
$(D_{\mathcal{A}'} D)^\dagger$ yields a unit pure state consistent with the noncontextual state
`st` (and conversely). -/
theorem ansatz_consistent_iff {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)
    {D D_A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hD : D ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (hDA : D_A ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (m : Fin gen.M ↪ ι) (mA : ι)
    (hDG : ∀ j : Fin gen.M,
      D * ((st.q j : ℂ) • (gen.G j).toMatrix) * Dᴴ = (UnsignedPauli.singleZ (m j)).toMatrix)
    (hDAG : ∀ j : Fin gen.M,
      D_A * (UnsignedPauli.singleZ (m j)).toMatrix * D_Aᴴ = (UnsignedPauli.singleZ (m j)).toMatrix)
    (hDAA : 0 < gen.N →
      D_A * (D * st.rotatedOp * Dᴴ) * D_Aᴴ = (UnsignedPauli.singleZ mA).toMatrix)
    {χ : QubitHilbert ι} (hχ : ‖χ‖ = 1) :
    IsConsistentPureState st ((Dᴴ * D_Aᴴ).toEuclideanLin χ) ↔
      (∀ j : Fin gen.M, (UnsignedPauli.singleZ (m j)).toMatrix.toEuclideanLin χ = χ) ∧
      (0 < gen.N → (UnsignedPauli.singleZ mA).toMatrix.toEuclideanLin χ = χ) := by
  have hDh : Dᴴ ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hD
  have hDAh : D_Aᴴ ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hDA
  have hU_mem : D_A * D ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := mul_mem hDA hD
  have hUh_mem : Dᴴ * D_Aᴴ ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := mul_mem hDh hDAh
  have hnorm : ‖(Dᴴ * D_Aᴴ).toEuclideanLin χ‖ = 1 := by
    rw [norm_toEuclideanLin_of_mem_unitaryGroup hUh_mem, hχ]
  have hU_mul_Uh : (D_A * D) * (Dᴴ * D_Aᴴ) = 1 := by
    rw [← Matrix.conjTranspose_mul]; exact Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUh_mul_U : (Dᴴ * D_Aᴴ) * (D_A * D) = 1 := by
    rw [← Matrix.conjTranspose_mul]; exact Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hconj_eig : ∀ (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ),
      (D_A * D) * A * (Dᴴ * D_Aᴴ) = B →
      (A.toEuclideanLin ((Dᴴ * D_Aᴴ).toEuclideanLin χ) = (Dᴴ * D_Aᴴ).toEuclideanLin χ ↔
        B.toEuclideanLin χ = χ) := fun A B hAB ↦ by
    have hA_eq : A * (Dᴴ * D_Aᴴ) = (Dᴴ * D_Aᴴ) * B := by
      calc A * (Dᴴ * D_Aᴴ)
          = 1 * (A * (Dᴴ * D_Aᴴ)) := (Matrix.one_mul _).symm
        _ = ((Dᴴ * D_Aᴴ) * (D_A * D)) * (A * (Dᴴ * D_Aᴴ)) := by rw [hUh_mul_U]
        _ = (Dᴴ * D_Aᴴ) * ((D_A * D) * A * (Dᴴ * D_Aᴴ)) := by simp only [Matrix.mul_assoc]
        _ = (Dᴴ * D_Aᴴ) * B := by rw [hAB]
    rw [← toEuclideanLin_mul_apply, hA_eq, toEuclideanLin_mul_apply]
    constructor
    · intro h
      have h' := congrArg (D_A * D).toEuclideanLin h
      have h1 : (D_A * D) * (Dᴴ * D_Aᴴ) * B = B := by rw [hU_mul_Uh, Matrix.one_mul]
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        h1, hU_mul_Uh, toEuclideanLin_one_apply] at h'
      exact h'
    · intro h; rw [h]
  rw [isConsistentPureState_iff_mem_contextualSubspace st hnorm,
    mem_contextualSubspace_iff_eigenvector]
  have hG_iff : ∀ j : Fin gen.M,
      (gen.G j).toMatrix.toEuclideanLin ((Dᴴ * D_Aᴴ).toEuclideanLin χ) =
        (st.q j : ℂ) • (Dᴴ * D_Aᴴ).toEuclideanLin χ ↔
      (UnsignedPauli.singleZ (m j)).toMatrix.toEuclideanLin χ = χ := fun j ↦ by
    have hAB : (D_A * D) * ((st.q j : ℂ) • (gen.G j).toMatrix) * (Dᴴ * D_Aᴴ) =
        (UnsignedPauli.singleZ (m j)).toMatrix := by
      calc (D_A * D) * ((st.q j : ℂ) • (gen.G j).toMatrix) * (Dᴴ * D_Aᴴ)
          = D_A * (D * ((st.q j : ℂ) • (gen.G j).toMatrix) * Dᴴ) * D_Aᴴ := by
              simp only [Matrix.mul_assoc]
        _ = D_A * (UnsignedPauli.singleZ (m j)).toMatrix * D_Aᴴ := by rw [hDG j]
        _ = (UnsignedPauli.singleZ (m j)).toMatrix := hDAG j
    rw [← hconj_eig _ _ hAB, map_smul, LinearMap.smul_apply]
    rcases st.q_pm_one j with hq | hq <;> rw [hq]
    · simp
    · constructor
      · intro h; rw [h]; simp
      · intro h
        have h' := congrArg (fun v : QubitHilbert ι ↦ (-1 : ℂ) • v) h
        simpa [smul_smul] using h'
  have hA_iff : (0 < gen.N →
      st.rotatedOp.toEuclideanLin ((Dᴴ * D_Aᴴ).toEuclideanLin χ) =
        (Dᴴ * D_Aᴴ).toEuclideanLin χ) ↔
      (0 < gen.N → (UnsignedPauli.singleZ mA).toMatrix.toEuclideanLin χ = χ) := by
    refine imp_congr_right fun hN ↦ ?_
    have hAB : (D_A * D) * st.rotatedOp * (Dᴴ * D_Aᴴ) = (UnsignedPauli.singleZ mA).toMatrix := by
      calc (D_A * D) * st.rotatedOp * (Dᴴ * D_Aᴴ)
          = D_A * (D * st.rotatedOp * Dᴴ) * D_Aᴴ := by simp only [Matrix.mul_assoc]
        _ = (UnsignedPauli.singleZ mA).toMatrix := hDAA hN
    exact hconj_eig _ _ hAB
  simp_rw [hG_iff, hA_iff]

/-! ### 3. Contextual Subspace VQE truncation and monotonicity (Section 3.1 & Appendix B.1) -/

/-- Truncate a noncontextual generating set `gen` by retaining only the commuting generators
indexed by `keep ⊆ Fin gen.M` (dropping `Finset.univ \ keep`, `main.tex:344-347, 712-719`). -/
def truncateGenerators (gen : NoncontextualGenerators ι) (keep : Finset (Fin gen.M)) :
    NoncontextualGenerators ι where
  M := keep.card
  N := gen.N
  G j := gen.G (keep.orderEmbOfFin rfl j)
  A := gen.A
  G_comm j₁ j₂ := gen.G_comm _ _
  G_indep := gen.G_indep.comp (keep.orderEmbOfFin rfl) (keep.orderEmbOfFin rfl).injective
  GA_comm j i := gen.GA_comm _ i
  A_anticomm := gen.A_anticomm
  A_notMem_span i hmem := by
    apply gen.A_notMem_span i
    refine Submodule.span_mono ?_ hmem
    rintro v ⟨j, rfl⟩
    exact ⟨keep.orderEmbOfFin rfl j, rfl⟩

/-- Truncate a noncontextual state `st` to `truncateGenerators gen keep`, retaining the same value
assignments `q_j` on the kept generators and the same unit vector `r` (`main.tex:346, 735`). -/
def truncateState {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)
    (keep : Finset (Fin gen.M)) : NoncontextualState (truncateGenerators gen keep) where
  q j := st.q (keep.orderEmbOfFin rfl j)
  r := st.r
  q_pm_one _ := st.q_pm_one _
  r_unit := st.r_unit

omit [DecidableEq ι] in
/-- **Eq. `\label{new_generators}` (`main.tex:718`)**:
$|G''| = |G'| - |\mathcal{I}_{\text{add}}|$. -/
theorem card_truncateGenerators_G (gen : NoncontextualGenerators ι) (keep : Finset (Fin gen.M)) :
    (truncateGenerators gen keep).M = gen.M - (Finset.univ \ keep).card := by
  change keep.card = gen.M - (Finset.univ \ keep).card
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keep)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

omit [DecidableEq ι] in
/-- **Eq. (`main.tex:738`)**: $n_2'' = n - |G''| = (n - |G'|) + |\mathcal{I}_{\text{add}}|$. -/
theorem card_expanded_qubits (gen : NoncontextualGenerators ι) (keep : Finset (Fin gen.M)) :
    Fintype.card ι - (truncateGenerators gen keep).M =
      (Fintype.card ι - gen.M) + (Finset.univ \ keep).card := by
  have hM := card_truncateGenerators_G gen keep
  have hle := gen.card_G_le
  have hsub : (Finset.univ \ keep).card ≤ gen.M := by
    calc (Finset.univ \ keep).card ≤ (Finset.univ : Finset (Fin gen.M)).card :=
          Finset.card_le_card Finset.sdiff_subset
      _ = gen.M := by simp
  omega

omit [DecidableEq ι] in
/-- The symplectic span of `truncateGenerators gen keep` is contained in that of `gen`. -/
theorem sympSpan_truncateGenerators_le (gen : NoncontextualGenerators ι)
    (keep : Finset (Fin gen.M)) :
    (truncateGenerators gen keep).sympSpan ≤ gen.sympSpan := by
  intro v hv
  obtain ⟨c, rfl⟩ := (truncateGenerators gen keep).mem_sympSpan_iff.mp hv
  rw [gen.mem_sympSpan_iff]
  classical
  let c' : Fin gen.M → ZMod 2 := fun j ↦
    if h : ∃ k : Fin keep.card, keep.orderEmbOfFin rfl k = j then c h.choose else 0
  refine ⟨c', ?_⟩
  have hfilt : ∑ j : Fin gen.M, c' j • (gen.G j).symplecticVec =
      ∑ j ∈ keep, c' j • (gen.G j).symplecticVec := by
    symm
    refine Finset.sum_subset (Finset.subset_univ keep) fun j _ hj ↦ ?_
    have hnot : ¬ ∃ k : Fin keep.card, keep.orderEmbOfFin rfl k = j := by
      rintro ⟨k, rfl⟩; exact hj (Finset.orderEmbOfFin_mem keep rfl k)
    simp [c', hnot]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun k _ ↦ keep.orderEmbOfFin rfl k)
    (fun k _ ↦ Finset.orderEmbOfFin_mem keep rfl k)
    (fun k₁ _ k₂ _ h ↦ (keep.orderEmbOfFin rfl).injective h)
    (fun j hj ↦ by
      have hmem_range : j ∈ Set.range (keep.orderEmbOfFin rfl) := by
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨k, rfl⟩ := hmem_range
      exact ⟨k, Finset.mem_univ k, rfl⟩)
    (fun k _ ↦ ?_)
  have hex : ∃ k' : Fin keep.card, keep.orderEmbOfFin rfl k' = keep.orderEmbOfFin rfl k := ⟨k, rfl⟩
  have hch : hex.choose = k := (keep.orderEmbOfFin rfl).injective hex.choose_spec
  simp only [c', hex, ↓reduceDIte, hch, truncateGenerators]

omit [DecidableEq ι] in
/-- The generated set of `truncateGenerators gen keep` is contained in that of `gen`. -/
theorem closure_truncateGenerators_subset (gen : NoncontextualGenerators ι)
    (keep : Finset (Fin gen.M)) :
    closureUnderInference (truncateGenerators gen keep).generatorSet ⊆
      closureUnderInference gen.generatorSet := by
  refine closureUnderInference_mono ?_
  intro P hP
  rw [(truncateGenerators gen keep).mem_generatorSet_iff] at hP
  rw [gen.mem_generatorSet_iff]
  rcases hP with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨keep.orderEmbOfFin rfl j, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

omit [DecidableEq ι] in
/-- **Appendix B.1 (`main.tex:730-733`)**: truncating $S_{\mathrm{nc}}'$ to
$S_{\mathrm{nc}}'' = S_{\mathrm{nc}}' \cap \overline{G'' \cup A}$ preserves both
noncontextuality and closure under inference within $S'$. -/
theorem truncate_preserves_closed_under_inference {S' S_nc' : Set (UnsignedPauli ι)}
    (hclosed : IsClosedUnderInferenceWithin S_nc' S')
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet = closureUnderInference S_nc')
    (keep : Finset (Fin gen.M)) :
    let S_nc'' := S_nc' ∩ closureUnderInference (truncateGenerators gen keep).generatorSet
    IsNoncontextual S_nc'' ∧ IsClosedUnderInferenceWithin S_nc'' S' := by
  intro S_nc''
  have hcl_sub : closureUnderInference S_nc'' ⊆
      closureUnderInference (truncateGenerators gen keep).generatorSet := by
    have h1 := closureUnderInference_mono (Set.inter_subset_right : S_nc'' ⊆ _)
    rwa [closureUnderInference_idem] at h1
  refine ⟨?_, ?_⟩
  · have hnc : IsNoncontextual S_nc' :=
      isNoncontextual_iff.mpr ⟨gen.inducedExpect (fun _ ↦ 1) (fun _ ↦ 1),
        (gen.isConsistentValuation_inducedExpect (fun _ ↦ Or.inl rfl)
          (fun _ ↦ Or.inl rfl)).of_closure_eq hgen⟩
    exact hnc.mono Set.inter_subset_left
  · rw [isClosedUnderInferenceWithin_iff]
    refine ⟨Set.inter_subset_left.trans (isClosedUnderInferenceWithin_iff.mp hclosed).1,
      fun P hPS' hPcl ↦ ?_⟩
    refine ⟨?_, hcl_sub hPcl⟩
    exact (isClosedUnderInferenceWithin_iff.mp hclosed).2 P hPS'
      (closureUnderInference_mono Set.inter_subset_left hPcl)

/-- **Appendix B.1 (`main.tex:714, 730-733`)**: in the rotated basis where $G_j' = Z_{m(j)}$ and
the clique generators $A_i'$ have trivial support on the dropped qubits
$\mathcal{I}_{\text{add}} = \{m(j) \mid j \notin \text{keep}\}$, an element $P$ of
$\overline{G' \cup A'}$ survives in $\overline{G'' \cup A'}$ if and only if $P$ acts as the
identity on every qubit in $\mathcal{I}_{\text{add}}$. -/
theorem truncate_support_characterization (gen : NoncontextualGenerators ι)
    (keep : Finset (Fin gen.M)) (m : Fin gen.M ↪ ι)
    (hG : ∀ j : Fin gen.M, gen.G j = UnsignedPauli.singleZ (m j))
    (hA_supp : ∀ (i : Fin gen.N) (j : Fin gen.M), j ∉ keep → (gen.A i).zVec (m j) = 0)
    {P : UnsignedPauli ι} (hP : P ∈ closureUnderInference gen.generatorSet) :
    P ∈ closureUnderInference (truncateGenerators gen keep).generatorSet ↔
      ∀ j : Fin gen.M, j ∉ keep → P.xVec (m j) = 0 ∧ P.zVec (m j) = 0 := by
  have hAx : ∀ (i : Fin gen.N) (j : Fin gen.M), (gen.A i).xVec (m j) = 0 := fun i j ↦ by
    have hc := gen.GA_comm j i
    rw [hG j] at hc
    exact (UnsignedPauli.commutes_singleZ_iff (gen.A i) (m j)).mp hc.symm
  have hsum_z : ∀ (c : Fin gen.M → ZMod 2) (j₀ : Fin gen.M),
      ((∑ j : Fin gen.M, c j • (gen.G j).symplecticVec) (m j₀)).2 = c j₀ := fun c j₀ ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd, hG,
      UnsignedPauli.symplecticVec_apply, UnsignedPauli.zVec_singleZ, smul_eq_mul]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (m.injective.ne hj.symm)]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  have hsum_x : ∀ (c : Fin gen.M → ZMod 2) (q : ι),
      ((∑ j : Fin gen.M, c j • (gen.G j).symplecticVec) q).1 = 0 := fun c q ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst, hG,
      UnsignedPauli.symplecticVec_apply, UnsignedPauli.xVec_singleZ, Pi.zero_apply, smul_zero,
      Finset.sum_const_zero]
  have hmem_trunc_iff : ∀ {v : ι → ZMod 2 × ZMod 2} {c : Fin gen.M → ZMod 2},
      ∑ j : Fin gen.M, c j • (gen.G j).symplecticVec = v →
      (v ∈ (truncateGenerators gen keep).sympSpan ↔ ∀ j : Fin gen.M, j ∉ keep → c j = 0) := by
    intro v c hc
    constructor
    · intro hmem j₀ hj₀
      obtain ⟨d, hd⟩ := (truncateGenerators gen keep).mem_sympSpan_iff.mp hmem
      have hcoord := congrArg (fun w : ι → ZMod 2 × ZMod 2 ↦ (w (m j₀)).2) (hc.trans hd.symm)
      rw [hsum_z c j₀] at hcoord
      have hrhs : ((∑ k : Fin keep.card,
          d k • ((truncateGenerators gen keep).G k).symplecticVec) (m j₀)).2 = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd,
          truncateGenerators, hG, UnsignedPauli.symplecticVec_apply, UnsignedPauli.zVec_singleZ,
          smul_eq_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : keep.orderEmbOfFin rfl k ≠ j₀ := fun heq ↦
          hj₀ (heq ▸ Finset.orderEmbOfFin_mem keep rfl k)
        simp [Pi.single_eq_of_ne (m.injective.ne hne.symm)]
      exact hcoord.trans hrhs
    · intro hzero
      rw [(truncateGenerators gen keep).mem_sympSpan_iff]
      refine ⟨fun k ↦ c (keep.orderEmbOfFin rfl k), ?_⟩
      rw [← hc]
      have hfilt : ∑ j : Fin gen.M, c j • (gen.G j).symplecticVec =
          ∑ j ∈ keep, c j • (gen.G j).symplecticVec := by
        symm
        refine Finset.sum_subset (Finset.subset_univ keep) fun j _ hj ↦ ?_
        rw [hzero j hj, zero_smul]
      rw [hfilt]
      refine Finset.sum_bij (fun k _ ↦ keep.orderEmbOfFin rfl k)
        (fun k _ ↦ Finset.orderEmbOfFin_mem keep rfl k)
        (fun k₁ _ k₂ _ h ↦ (keep.orderEmbOfFin rfl).injective h)
        (fun j hj ↦ by
          have hmem_range : j ∈ Set.range (keep.orderEmbOfFin rfl) := by
            rwa [Finset.range_orderEmbOfFin]
          obtain ⟨k, rfl⟩ := hmem_range
          exact ⟨k, Finset.mem_univ k, rfl⟩)
        (fun _ _ ↦ rfl)
  rw [gen.closureUnderInference_generatorSet_eq, gen.mem_generatedSet_iff] at hP
  rw [(truncateGenerators gen keep).closureUnderInference_generatorSet_eq,
    (truncateGenerators gen keep).mem_generatedSet_iff]
  rcases hP with hGmem | ⟨i, hAmem⟩
  · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hGmem
    have hnot_coset : ¬ ∃ i : Fin (truncateGenerators gen keep).N,
        (P.unsignedMul ((truncateGenerators gen keep).A i)).symplecticVec ∈
          (truncateGenerators gen keep).sympSpan := by
      rintro ⟨i, hi⟩
      exact gen.not_mem_sympSpan_and_coset P i ⟨hGmem, sympSpan_truncateGenerators_le gen keep hi⟩
    simp only [hnot_coset, or_false, hmem_trunc_iff hc]
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    have hxP : P.xVec (m j) = 0 := by
      have := congrArg (fun w : ι → ZMod 2 × ZMod 2 ↦ (w (m j)).1) hc
      simpa only [hsum_x c (m j), UnsignedPauli.symplecticVec_apply] using this.symm
    have hzP : P.zVec (m j) = c j := by
      have := congrArg (fun w : ι → ZMod 2 × ZMod 2 ↦ (w (m j)).2) hc
      simpa only [hsum_z c j, UnsignedPauli.symplecticVec_apply] using this.symm
    simp [hxP, hzP]
  · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hAmem
    have hnot_span : P.symplecticVec ∉ (truncateGenerators gen keep).sympSpan := fun hsp ↦
      gen.not_mem_sympSpan_and_coset P i ⟨sympSpan_truncateGenerators_le gen keep hsp, hAmem⟩
    have hex_iff : (∃ k : Fin (truncateGenerators gen keep).N,
        (P.unsignedMul ((truncateGenerators gen keep).A k)).symplecticVec ∈
          (truncateGenerators gen keep).sympSpan) ↔
        (P.unsignedMul (gen.A i)).symplecticVec ∈ (truncateGenerators gen keep).sympSpan := by
      constructor
      · rintro ⟨k, hk⟩
        have hki : k = i :=
          gen.coset_index_unique (sympSpan_truncateGenerators_le gen keep hk) hAmem
        subst hki; exact hk
      · intro hi; exact ⟨i, hi⟩
    simp only [hnot_span, false_or, hex_iff, hmem_trunc_iff hc]
    refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
    have hxP : P.xVec (m j) = 0 := by
      have := congrArg (fun w : ι → ZMod 2 × ZMod 2 ↦ (w (m j)).1) hc
      simp only [hsum_x c (m j), UnsignedPauli.symplecticVec_apply,
        UnsignedPauli.xVec_unsignedMul, Pi.add_apply, hAx i j, add_zero] at this
      exact this.symm
    have hzP : P.zVec (m j) = c j := by
      have := congrArg (fun w : ι → ZMod 2 × ZMod 2 ↦ (w (m j)).2) hc
      simp only [hsum_z c j, UnsignedPauli.symplecticVec_apply,
        UnsignedPauli.zVec_unsignedMul, Pi.add_apply, hA_supp i j hj, add_zero] at this
      exact this.symm
    simp [hxP, hzP]

/-- **Section 3.1 (`main.tex:349`)**: dropping generators from $G$ enlarges the contextual
subspace: `contextualSubspace st ≤ contextualSubspace (truncateState st keep)`. -/
theorem contextualSubspace_le_truncate {gen : NoncontextualGenerators ι}
    (st : NoncontextualState gen) (keep : Finset (Fin gen.M)) :
    contextualSubspace st ≤ contextualSubspace (truncateState st keep) := by
  intro ψ hψ
  rw [mem_contextualSubspace_iff_eigenvector] at hψ ⊢
  refine ⟨fun j ↦ hψ.1 (keep.orderEmbOfFin rfl j), fun hN ↦ ?_⟩
  have hrot : (truncateState st keep).rotatedOp = st.rotatedOp := by
    rw [NoncontextualState.rotatedOp_eq_sum, NoncontextualState.rotatedOp_eq_sum]; rfl
  rw [hrot]
  exact hψ.2 hN

/-- **Section 3.1 (`main.tex:348-350`)**: CS-VQE energy monotonicity — enlarging the contextual
subspace by moving qubits from $G$ to the quantum correction can never worsen the energy estimate,
and stays variational above `H.groundEnergy`. -/
theorem csvqe_energy_monotone {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)
    (keep : Finset (Fin gen.M)) (H : PauliHamiltonian ι) :
    H.groundEnergy ≤ contextualSubspaceEnergy (truncateState st keep) H ∧
    contextualSubspaceEnergy (truncateState st keep) H ≤ contextualSubspaceEnergy st H := by
  let b := stdOrthonormalBasis ℂ (contextualSubspace st)
  have hd : 0 < Module.finrank ℂ (contextualSubspace st) := finrank_contextualSubspace_pos st
  have : Nonempty (Fin (Module.finrank ℂ (contextualSubspace st))) := ⟨⟨0, hd⟩⟩
  obtain ⟨_, ψ₀, hψ₀_mem, hψ₀_norm, hψ₀_val⟩ := contextualSubspaceEnergy_eq_minEigenval st H b
  let b' := stdOrthonormalBasis ℂ (contextualSubspace (truncateState st keep))
  have hd' : 0 < Module.finrank ℂ (contextualSubspace (truncateState st keep)) :=
    finrank_contextualSubspace_pos (truncateState st keep)
  have : Nonempty (Fin (Module.finrank ℂ (contextualSubspace (truncateState st keep)))) :=
    ⟨⟨0, hd'⟩⟩
  obtain ⟨_, ψ₁, _, hψ₁_norm, hψ₁_val⟩ :=
    contextualSubspaceEnergy_eq_minEigenval (truncateState st keep) H b'
  refine ⟨?_, ?_⟩
  · rw [← hψ₁_val]
    exact H.groundEnergy_le_pureExpect hψ₁_norm
  · rw [← hψ₀_val]
    exact contextualSubspaceEnergy_le (truncateState st keep) H
      (contextualSubspace_le_truncate st keep hψ₀_mem) hψ₀_norm

/-- **Section 3.1 (`main.tex:351`)**: if the enlarged contextual subspace contains any unit state
with strictly lower energy than `contextualSubspaceEnergy st H`, the new CS-VQE approximation is
strictly better. -/
theorem csvqe_strict_improvement {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)
    (keep : Finset (Fin gen.M)) (H : PauliHamiltonian ι)
    {ψ : QubitHilbert ι} (hψ_mem : ψ ∈ contextualSubspace (truncateState st keep))
    (hψ_norm : ‖ψ‖ = 1) (hstrict : pureExpect H.toMatrix ψ < contextualSubspaceEnergy st H) :
    contextualSubspaceEnergy (truncateState st keep) H < contextualSubspaceEnergy st H :=
  lt_of_le_of_lt (contextualSubspaceEnergy_le (truncateState st keep) H hψ_mem hψ_norm) hstrict

/-- **Section 3.1 (`main.tex:352`)**: in the limit where all generators are removed ($M = 0$ and
$N = 0$), the contextual subspace is the full Hilbert space $\top$ and CS-VQE recovers exact
full VQE (`contextualSubspaceEnergy st H = H.groundEnergy`). -/
theorem csvqe_full_vqe_limit {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)
    (hM : gen.M = 0) (hN : gen.N = 0) (H : PauliHamiltonian ι) :
    contextualSubspace st = ⊤ ∧ contextualSubspaceEnergy st H = H.groundEnergy := by
  have htop : contextualSubspace st = ⊤ := by
    ext ψ
    simp only [Submodule.mem_top, iff_true, mem_contextualSubspace_iff_eigenvector]
    exact ⟨fun j ↦ (Nat.not_lt_zero j.val (hM ▸ j.isLt)).elim,
      fun hpos ↦ (Nat.lt_irrefl 0 (hN ▸ hpos)).elim⟩
  refine ⟨htop, ?_⟩
  apply le_antisymm
  · obtain ⟨ψ₀, hψ₀_norm, hψ₀_eq⟩ := H.exists_unit_pureExpect_eq_groundEnergy
    rw [← hψ₀_eq]
    exact contextualSubspaceEnergy_le st H (htop ▸ Submodule.mem_top) hψ₀_norm
  · let b := stdOrthonormalBasis ℂ (contextualSubspace st)
    have hd : 0 < Module.finrank ℂ (contextualSubspace st) := finrank_contextualSubspace_pos st
    have : Nonempty (Fin (Module.finrank ℂ (contextualSubspace st))) := ⟨⟨0, hd⟩⟩
    obtain ⟨_, ψ₁, _, hψ₁_norm, hψ₁_val⟩ := contextualSubspaceEnergy_eq_minEigenval st H b
    rw [← hψ₁_val]
    exact H.groundEnergy_le_pureExpect hψ₁_norm

/-- **Section 3.1 (`main.tex:354-355`)**: characterization of terms "freed" for quantum correction
when moving qubits $\mathcal{I}_{\text{add}} = \{m(j) \mid j \notin \text{keep}\}$ out of $G$:
a Pauli term $P$ commutes with every kept generator $Z_{m(j)}$ ($j \in \text{keep}$) and
anticommutes with at least one dropped generator $Z_{m(j)}$ ($j \notin \text{keep}$) precisely when
it vanishes identically on the original stabilized subspace while attaining expectation value
$\pm 1$ (hence nonzero) on a unit state of the expanded stabilized subspace. -/
theorem freed_terms_characterization {M : ℕ} (m : Fin M ↪ ι) (keep : Finset (Fin M))
    (b : ι → ZMod 2) (P : UnsignedPauli ι) :
    let S_full := Finset.univ.image m
    let S_kept := keep.image m
    ((∀ j ∈ keep, P.commutes (UnsignedPauli.singleZ (m j))) ∧
     (∃ j : Fin M, j ∉ keep ∧ ¬ P.commutes (UnsignedPauli.singleZ (m j)))) →
    (∀ φ : QubitHilbert {q : ι // q ∉ S_full},
        pureExpect P.toMatrix (embedSubspace S_full b φ) = 0) ∧
    (∃ φ : QubitHilbert {q : ι // q ∉ S_kept},
        ‖φ‖ = 1 ∧ |pureExpect P.toMatrix (embedSubspace S_kept b φ)| = 1) := by
  intro S_full S_kept ⟨hcomm_kept, j₀, hj₀, hanti₀⟩
  refine ⟨fun φ ↦ ?_, ?_⟩
  · refine pureExpect_embedSubspace_of_anticommute S_full b ?_ φ
    exact ⟨m j₀, Finset.mem_image_of_mem m (Finset.mem_univ j₀), hanti₀⟩
  · have hcomm_Skept : ∀ q ∈ S_kept, P.commutes (UnsignedPauli.singleZ q) := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact hcomm_kept j hj
    let P₂ := restrictPauli S_kept P
    let hH : P₂.toMatrix.IsHermitian := P₂.toMatrix_isHermitian
    let v₀ : QubitHilbert {q : ι // q ∉ S_kept} := hH.eigenvectorBasis 0
    have hv₀_norm : ‖v₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 0
    have hv₀_eig : P₂.toMatrix.toEuclideanLin v₀ = (hH.eigenvalues 0 : ℂ) • v₀ := by
      ext k
      simpa [Matrix.toLpLin_apply, Complex.real_smul] using
        congrFun (hH.mulVec_eigenvectorBasis 0) k
    have heig_sq : hH.eigenvalues 0 ^ 2 = 1 := by
      have h1 : (P₂.toMatrix * P₂.toMatrix).toEuclideanLin v₀ =
          ((hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 0 : ℂ)) • v₀ := by
        rw [toEuclideanLin_mul_apply, hv₀_eig, map_smul, hv₀_eig, smul_smul]
      rw [P₂.toMatrix_mul_self, toEuclideanLin_one_apply] at h1
      have hne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
      have hc : (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 0 : ℂ) = 1 :=
        smul_left_injective ℂ hne (by simpa using h1.symm)
      have hr : hH.eigenvalues 0 * hH.eigenvalues 0 = 1 := by exact_mod_cast hc
      linarith [sq (hH.eigenvalues 0)]
    have hexp : pureExpect P₂.toMatrix v₀ = hH.eigenvalues 0 := by
      rw [pureExpect_eq_re_inner, hv₀_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀_norm]
      simp
    refine ⟨v₀, hv₀_norm, ?_⟩
    rw [pureExpect_embedSubspace_of_commute S_kept b hcomm_Skept v₀, hexp, abs_mul]
    have hs1 : |fixedQubitSign S_kept b P| = 1 := by
      rcases fixedQubitSign_eq_one_or_neg_one S_kept b P with h | h <;> simp [h]
    have hl1 : |hH.eigenvalues 0| = 1 := by
      rcases sq_eq_one_iff.mp heig_sq with h | h <;> simp [h]
    rw [hs1, hl1, mul_one]

end SubspaceRestriction

end Papers.arxiv_2011_10027
