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

public import Papers.arxiv_2011_10027.PauliAlgebra
public import Papers.arxiv_2011_10027.Noncontextual
public import Papers.arxiv_2011_10027.KirbyLove
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Contextual Subspace Projectors, Theorem 1, and Corollaries 1.1–1.2

This module formalizes Section 2 (`\label{quantum_part}`, `main.tex:157-194`) and Appendix A
(`main.tex:470-569`) of Kirby, Tranter, and Love (*Contextual Subspace Variational Quantum
Eigensolver*, arXiv:2011.10027):

* The orthogonal projector `contextualProj` onto the contextual subspace (`contextualSubspace`)
  stabilized by $\{q_j G_j\}_{j=1}^M$ and $\mathcal{A} = \sum_{i=1}^N r_i A_i$, and its maximally
  mixed density matrix `contextualMixedState`.
* Exact dimension formula `finrank_contextualSubspace` ($2^{n-M-1}$ when $N > 0$, $2^{n-M}$ when
  $N = 0$).
* Exact equivalence between consistency with $(\vec{q}, \vec{r})$ on
  $\overline{\mathcal{S}_{\mathrm{nc}}}$, consistency on the noncontextual generators
  $G \cup \{\mathcal{A}\}$, and support inside `contextualSubspace`
  (`isConsistentDensityMatrix_iff_proj`, `isConsistentPureState_iff_mem_contextualSubspace`),
  recovering the classical objective function Eq. `\label{objfn}`
  (`stateExpect_hamiltonian_of_consistent`).
* **Theorem 1**:
  - `null_exp_thm` (simultaneous density-matrix form): there exists a single density matrix
    consistent with $(\vec{q}, \vec{r})$ on $\mathcal{S}_{\mathrm{nc}}$ for which every
    $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$ has expectation value $0$.
  - `null_exp_thm_pure_single` (Appendix A per-operator pure-state form): for any single
    $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$, there exists a unit pure state
    consistent with $(\vec{q}, \vec{r})$ on $\mathcal{S}_{\mathrm{nc}}$ with
    $\langle \psi | P | \psi \rangle = 0$.
* **Corollary 1.1**: `no_qc_no_exp` and `no_qc_no_exp_of_finrank_one`.
* **Corollary 1.2**: `noncon_variational_noncontextual` and
  `noncon_variational_contextual_subspace`, including variational attainment in
  `contextualSubspace`.
-/

public section

namespace Papers.arxiv_2011_10027

open PaperLib InformationTheory.Coding Cslib.Quantum Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### 1. Stabilizer and contextual projectors (`main.tex:157-165`) -/

section ContextualProjector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_pauliOp_of_symplecticVec_ne_zero {P : PauliOp ι}
    (h : P.symplecticVec ≠ 0) : P.toMatrix.trace = 0 := by
  rw [PauliOp.trace_toMatrix]
  have h1 : P.xVec ≠ 0 ∨ P.zVec ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h
    ext q
    · rw [PauliOp.symplecticVec_apply]; exact congrFun hall.1 q
    · rw [PauliOp.symplecticVec_apply]; exact congrFun hall.2 q
  rcases h1 with hx | hz
  · simp [hx]
  · simp [hz]

private lemma toEuclideanLin_mul_apply (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_conjTranspose (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (x y : QubitHilbert ι) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma pureState_toEuclideanLin_apply (u x : QubitHilbert ι) :
    (pureState u).toEuclideanLin x = ⟪u, x⟫_ℂ • u := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, pureState_apply, RCLike.inner_apply,
    Complex.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_injective :
    Function.Injective (Matrix.toEuclideanLin (n := ι → ZMod 2) (m := ι → ZMod 2) (𝕜 := ℂ)) := by
  intro A B h
  ext i j
  have h1 := congrFun (congrArg (fun f ↦ (f (WithLp.toLp 2 (Pi.single j 1))).ofLp) h) i
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_single_one] using h1

private lemma trace_pureState_mul (u : QubitHilbert ι) (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (pureState u * A).trace = ⟪u, A.toEuclideanLin u⟫_ℂ := by
  rw [Matrix.trace, PiLp.inner_apply]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply, RCLike.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)

/-- The stabilizer projector
$\Pi_G = \prod_{j=1}^M \frac{I + q_j G_j}{2}
  = 2^{-M} \sum_{c \in \mathbb{F}_2^M} \left(\prod_{c_j = 1} q_j\right)
    \left(\prod_{c_j = 1} G_j\right)$
onto the joint eigenspace of $\{G_j \mapsto q_j\}$. -/
noncomputable def stabilizerProj : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ((2 : ℂ) ^ gen.M)⁻¹ •
    ∑ c : Fin gen.M → ZMod 2, (assignProd st.q c : ℂ) • (commutingProdOp gen.G c).toMatrix

/-- The projector $\Pi_{\mathcal{A}} = \frac{I + \mathcal{A}}{2}$ when $N > 0$, and $I$ when
$N = 0$. -/
noncomputable def rotatedProj : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  if 0 < gen.N then (2 : ℂ)⁻¹ • (1 + st.rotatedOp) else 1

/-- The orthogonal projector $\Pi = \Pi_G \Pi_{\mathcal{A}}$ onto the contextual subspace
consistent with the noncontextual state `st` (`main.tex:157-164`). -/
noncomputable def contextualProj : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  stabilizerProj st * rotatedProj st

omit [DecidableEq ι] in
theorem stabilizerProj_isHermitian : (stabilizerProj st).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProj, conjTranspose_smul, conjTranspose_sum]
  have hinv : star (((2 : ℂ) ^ gen.M)⁻¹) = ((2 : ℂ) ^ gen.M)⁻¹ := by simp
  rw [hinv]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitianPauli_commutingProdOp gen.G_comm c).toMatrix_isHermitian.eq]

theorem mul_stabilizerProj_of_commutingProdOp (d : Fin gen.M → ZMod 2) :
    (commutingProdOp gen.G d).toMatrix * stabilizerProj st =
      (assignProd st.q d : ℂ) • stabilizerProj st := by
  rw [stabilizerProj, Matrix.mul_smul, smul_comm]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight d)
    (fun c ↦ (commutingProdOp gen.G d).toMatrix *
      ((assignProd st.q c : ℂ) • (commutingProdOp gen.G c).toMatrix))
    (fun c ↦ (assignProd st.q d : ℂ) •
      ((assignProd st.q c : ℂ) • (commutingProdOp gen.G c).toMatrix)) fun c ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [Matrix.mul_smul, ← PauliOp.toMatrix_mul, ← commutingProdOp_add gen.G_comm d c,
    add_comm d c, assignProd_add st.q_pm_one c d, Complex.ofReal_mul, smul_smul]
  have hsq : assignProd st.q d * assignProd st.q d = 1 := by
    rcases assignProd_eq_one_or_neg_one st.q_pm_one d with h | h <;> rw [h] <;> norm_num
  have hsq_c : (assignProd st.q d : ℂ) * (assignProd st.q d : ℂ) = 1 := by exact_mod_cast hsq
  congr 1
  calc (assignProd st.q c : ℂ) = (assignProd st.q c : ℂ) * 1 := (mul_one _).symm
    _ = (assignProd st.q c : ℂ) * ((assignProd st.q d : ℂ) * (assignProd st.q d : ℂ)) := by
        rw [hsq_c]
    _ = (assignProd st.q d : ℂ) * ((assignProd st.q c : ℂ) * (assignProd st.q d : ℂ)) := by ring

theorem stabilizerProj_mul_of_commutingProdOp (d : Fin gen.M → ZMod 2) :
    stabilizerProj st * (commutingProdOp gen.G d).toMatrix =
      (assignProd st.q d : ℂ) • stabilizerProj st := by
  have h := congrArg Matrix.conjTranspose (mul_stabilizerProj_of_commutingProdOp st d)
  rw [Matrix.conjTranspose_mul, (stabilizerProj_isHermitian st).eq,
    (isHermitianPauli_commutingProdOp gen.G_comm d).toMatrix_isHermitian.eq,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (stabilizerProj_isHermitian st).eq] at h
  exact h

theorem mul_stabilizerProj_G (j : Fin gen.M) :
    (gen.G j).toMatrix * stabilizerProj st = (st.q j : ℂ) • stabilizerProj st := by
  have h := mul_stabilizerProj_of_commutingProdOp st (Pi.single (M := fun _ ↦ ZMod 2) j 1)
  rw [commutingProdOp_single, assignProd_single, UnsignedPauli.toPauliOp_toMatrix] at h
  exact h

theorem stabilizerProj_mul_self : stabilizerProj st * stabilizerProj st = stabilizerProj st := by
  conv_lhs => lhs; rw [stabilizerProj]
  rw [Matrix.smul_mul, Finset.sum_mul]
  have hterm : ∀ c : Fin gen.M → ZMod 2,
      ((assignProd st.q c : ℂ) • (commutingProdOp gen.G c).toMatrix) * stabilizerProj st =
        stabilizerProj st := fun c ↦ by
    rw [Matrix.smul_mul, mul_stabilizerProj_of_commutingProdOp, smul_smul]
    have hsq : assignProd st.q c * assignProd st.q c = 1 := by
      rcases assignProd_eq_one_or_neg_one st.q_pm_one c with h | h <;> rw [h] <;> norm_num
    have hsq_c : (assignProd st.q c : ℂ) * (assignProd st.q c : ℂ) = 1 := by exact_mod_cast hsq
    rw [hsq_c, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

theorem commute_stabilizerProj_A (i : Fin gen.N) :
    Commute (stabilizerProj st) (gen.A i).toMatrix := by
  rw [Commute, SemiconjBy, stabilizerProj, Matrix.smul_mul, Matrix.mul_smul,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have hcomm := commute_commutingProdOp
    (fun j ↦ UnsignedPauli.commutes_iff_commute.mp (gen.GA_comm j i)) c
  rw [← UnsignedPauli.toPauliOp_toMatrix, ← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul, hcomm.eq]

theorem commute_stabilizerProj_rotatedOp :
    Commute (stabilizerProj st) st.rotatedOp := by
  rw [Commute, SemiconjBy, st.rotatedOp_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (commute_stabilizerProj_A st i).eq]

omit [DecidableEq ι] in
theorem rotatedProj_isHermitian : (rotatedProj st).IsHermitian := by
  unfold rotatedProj
  split_ifs
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      st.rotatedOp_isHermitian.eq]
    simp
  · exact Matrix.isHermitian_one

theorem rotatedProj_mul_self : rotatedProj st * rotatedProj st = rotatedProj st := by
  unfold rotatedProj
  split_ifs with hN
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, st.rotatedOp_mul_self hN]
    have h2 : (1 + st.rotatedOp) + (st.rotatedOp + 1) = (2 : ℂ) • (1 + st.rotatedOp) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]
    congr 1
    norm_num
  · rw [Matrix.one_mul]

theorem rotatedOp_mul_rotatedProj (hN : 0 < gen.N) :
    st.rotatedOp * rotatedProj st = rotatedProj st := by
  unfold rotatedProj
  simp only [hN, ↓reduceIte]
  rw [Matrix.mul_smul, mul_add, Matrix.mul_one, st.rotatedOp_mul_self hN, add_comm]

theorem commute_stabilizerProj_rotatedProj :
    Commute (stabilizerProj st) (rotatedProj st) := by
  unfold rotatedProj
  split_ifs
  · rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
      Matrix.mul_one, Matrix.one_mul, (commute_stabilizerProj_rotatedOp st).eq]
  · exact Commute.one_right _

theorem contextualProj_isHermitian : (contextualProj st).IsHermitian := by
  rw [Matrix.IsHermitian, contextualProj, Matrix.conjTranspose_mul,
    (rotatedProj_isHermitian st).eq, (stabilizerProj_isHermitian st).eq,
    (commute_stabilizerProj_rotatedProj st).eq]

theorem contextualProj_mul_self : contextualProj st * contextualProj st = contextualProj st := by
  calc contextualProj st * contextualProj st
      = stabilizerProj st * (rotatedProj st * stabilizerProj st) * rotatedProj st := by
          simp only [contextualProj, Matrix.mul_assoc]
    _ = (stabilizerProj st * stabilizerProj st) * (rotatedProj st * rotatedProj st) := by
          rw [(commute_stabilizerProj_rotatedProj st).symm.eq]; simp only [Matrix.mul_assoc]
    _ = contextualProj st := by
          rw [stabilizerProj_mul_self, rotatedProj_mul_self, contextualProj]

theorem contextualProj_posSemidef : (contextualProj st).PosSemidef := by
  have h : (contextualProj st)ᴴ * contextualProj st = contextualProj st := by
    rw [(contextualProj_isHermitian st).eq, contextualProj_mul_self]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self (contextualProj st)

theorem mul_contextualProj_G (j : Fin gen.M) :
    (gen.G j).toMatrix * contextualProj st = (st.q j : ℂ) • contextualProj st := by
  rw [contextualProj, ← Matrix.mul_assoc, mul_stabilizerProj_G, Matrix.smul_mul]

theorem mul_contextualProj_of_commutingProdOp (d : Fin gen.M → ZMod 2) :
    (commutingProdOp gen.G d).toMatrix * contextualProj st =
      (assignProd st.q d : ℂ) • contextualProj st := by
  rw [contextualProj, ← Matrix.mul_assoc, mul_stabilizerProj_of_commutingProdOp, Matrix.smul_mul]

theorem rotatedOp_mul_contextualProj (hN : 0 < gen.N) :
    st.rotatedOp * contextualProj st = contextualProj st := by
  rw [contextualProj, ← Matrix.mul_assoc, (commute_stabilizerProj_rotatedOp st).symm.eq,
    Matrix.mul_assoc, rotatedOp_mul_rotatedProj st hN]

omit [Fintype ι] [DecidableEq ι] in
private lemma symplecticVec_eq_of_add_eq_zero {u v : ι → ZMod 2 × ZMod 2} (h : u + v = 0) :
    u = v := by
  ext q
  · have h1 := congrArg Prod.fst (congrFun h q)
    simp only [Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero] at h1
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h1
  · have h2 := congrArg Prod.snd (congrFun h q)
    simp only [Pi.add_apply, Prod.snd_add, Pi.zero_apply, Prod.snd_zero] at h2
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h2

private lemma trace_stabilizerProj_mul_pauli_of_notMem {P : UnsignedPauli ι}
    (hP : P.symplecticVec ∉ gen.sympSpan) :
    (stabilizerProj st * P.toMatrix).trace = 0 := by
  rw [stabilizerProj, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, ← UnsignedPauli.toPauliOp_toMatrix,
    ← PauliOp.toMatrix_mul]
  refine smul_eq_zero_of_right _ (trace_pauliOp_of_symplecticVec_ne_zero fun h0 ↦ hP ?_)
  rw [PauliOp.symplecticVec_mul, symplecticVec_commutingProdOp,
    UnsignedPauli.symplecticVec_toPauliOp] at h0
  exact gen.mem_sympSpan_iff.mpr ⟨c, symplecticVec_eq_of_add_eq_zero h0⟩

private lemma two_pow_inv_mul_two_pow {a b : ℕ} (h : a ≤ b) :
    ((2 : ℂ) ^ a)⁻¹ * (2 : ℂ) ^ b = (2 : ℂ) ^ (b - a) := by
  have hsplit : (2 : ℂ) ^ b = (2 : ℂ) ^ a * (2 : ℂ) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

private lemma trace_stabilizerProj_mul_pauli_of_commuting {P : UnsignedPauli ι}
    {c₀ : Fin gen.M → ZMod 2}
    (hc₀ : ∑ j, c₀ j • (gen.G j).symplecticVec = P.symplecticVec) :
    (stabilizerProj st * P.toMatrix).trace =
      (st.expectPauli P : ℂ) * (2 : ℂ) ^ (Fintype.card ι - gen.M) := by
  rw [stabilizerProj, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  rw [Finset.sum_eq_single c₀]
  · rw [Matrix.smul_mul, Matrix.trace_smul, gen.toMatrix_commutingProdOp_eq hc₀,
      Matrix.smul_mul, Matrix.trace_smul, P.toMatrix_mul_self, Matrix.trace_one,
      Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, st.expectPauli_of_commuting hc₀, Complex.ofReal_mul]
    calc ((2 : ℂ) ^ gen.M)⁻¹ * ((assignProd st.q c₀ : ℂ) *
            ((UnsignedPauli.hermitianSign (commutingProdOp gen.G c₀) : ℂ) *
              (2 : ℂ) ^ Fintype.card ι))
        = (UnsignedPauli.hermitianSign (commutingProdOp gen.G c₀) : ℂ) *
            (assignProd st.q c₀ : ℂ) * (((2 : ℂ) ^ gen.M)⁻¹ * (2 : ℂ) ^ Fintype.card ι) := by
          ring
      _ = _ := by rw [two_pow_inv_mul_two_pow gen.card_G_le]
  · intro c _ hne
    rw [Matrix.smul_mul, Matrix.trace_smul, ← UnsignedPauli.toPauliOp_toMatrix,
      ← PauliOp.toMatrix_mul]
    refine smul_eq_zero_of_right _ (trace_pauliOp_of_symplecticVec_ne_zero fun h0 ↦ hne ?_)
    rw [PauliOp.symplecticVec_mul, symplecticVec_commutingProdOp,
      UnsignedPauli.symplecticVec_toPauliOp] at h0
    exact gen.coords_unique ((symplecticVec_eq_of_add_eq_zero h0).trans hc₀.symm)
  · intro h; exact (h (Finset.mem_univ c₀)).elim

private lemma trace_stabilizerProj_mul_A_mul_pauli_of_notMem {i : Fin gen.N} {P : UnsignedPauli ι}
    (hP : (P.unsignedMul (gen.A i)).symplecticVec ∉ gen.sympSpan) :
    (stabilizerProj st * (gen.A i).toMatrix * P.toMatrix).trace = 0 := by
  rw [stabilizerProj, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul, Finset.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, ← UnsignedPauli.toPauliOp_toMatrix,
    ← UnsignedPauli.toPauliOp_toMatrix, ← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul]
  refine smul_eq_zero_of_right _ (trace_pauliOp_of_symplecticVec_ne_zero fun h0 ↦ hP ?_)
  rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul, symplecticVec_commutingProdOp,
    UnsignedPauli.symplecticVec_toPauliOp, UnsignedPauli.symplecticVec_toPauliOp,
    add_assoc, ← UnsignedPauli.symplecticVec_unsignedMul,
    UnsignedPauli.unsignedMul_comm (gen.A i) P] at h0
  exact gen.mem_sympSpan_iff.mpr ⟨c, symplecticVec_eq_of_add_eq_zero h0⟩

private lemma trace_stabilizerProj_mul_A_mul_pauli_of_clique {i : Fin gen.N} {P : UnsignedPauli ι}
    {c₀ : Fin gen.M → ZMod 2}
    (hc₀ : ∑ j, c₀ j • (gen.G j).symplecticVec = (P.unsignedMul (gen.A i)).symplecticVec) :
    (stabilizerProj st * (gen.A i).toMatrix * P.toMatrix).trace =
      (UnsignedPauli.hermitianSign (commutingProdOp gen.G c₀ * (gen.A i).toPauliOp) *
        assignProd st.q c₀ : ℝ) * (2 : ℂ) ^ (Fintype.card ι - gen.M) := by
  rw [stabilizerProj, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul, Finset.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum]
  rw [Finset.sum_eq_single c₀]
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, ← UnsignedPauli.toPauliOp_toMatrix,
      ← PauliOp.toMatrix_mul, gen.toMatrix_commutingProdOp_mul_A_eq hc₀,
      Matrix.smul_mul, Matrix.trace_smul, P.toMatrix_mul_self, Matrix.trace_one,
      Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    calc ((2 : ℂ) ^ gen.M)⁻¹ * ((assignProd st.q c₀ : ℂ) *
            ((UnsignedPauli.hermitianSign (commutingProdOp gen.G c₀ * (gen.A i).toPauliOp) : ℂ) *
              (2 : ℂ) ^ Fintype.card ι))
        = (UnsignedPauli.hermitianSign (commutingProdOp gen.G c₀ * (gen.A i).toPauliOp) : ℂ) *
            (assignProd st.q c₀ : ℂ) * (((2 : ℂ) ^ gen.M)⁻¹ * (2 : ℂ) ^ Fintype.card ι) := by
          ring
      _ = _ := by rw [two_pow_inv_mul_two_pow gen.card_G_le]
  · intro c _ hne
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, ← UnsignedPauli.toPauliOp_toMatrix,
      ← UnsignedPauli.toPauliOp_toMatrix, ← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul]
    refine smul_eq_zero_of_right _ (trace_pauliOp_of_symplecticVec_ne_zero fun h0 ↦ hne ?_)
    rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul, symplecticVec_commutingProdOp,
      UnsignedPauli.symplecticVec_toPauliOp, UnsignedPauli.symplecticVec_toPauliOp,
      add_assoc, ← UnsignedPauli.symplecticVec_unsignedMul,
      UnsignedPauli.unsignedMul_comm (gen.A i) P] at h0
    exact gen.coords_unique ((symplecticVec_eq_of_add_eq_zero h0).trans hc₀.symm)
  · intro h; exact (h (Finset.mem_univ c₀)).elim

/-- Exact trace of the contextual projector: $2^{n - M - 1}$ when $N > 0$, and $2^{n - M}$ when
$N = 0$. -/
theorem trace_contextualProj :
    (contextualProj st).trace =
      if 0 < gen.N then (2 : ℂ) ^ (Fintype.card ι - gen.M - 1)
      else (2 : ℂ) ^ (Fintype.card ι - gen.M) := by
  have h1 : (stabilizerProj st * (1 : UnsignedPauli ι).toMatrix).trace =
      (2 : ℂ) ^ (Fintype.card ι - gen.M) := by
    have h0 : ∑ j : Fin gen.M, (0 : Fin gen.M → ZMod 2) j • (gen.G j).symplecticVec =
        (1 : UnsignedPauli ι).symplecticVec := by simp
    rw [trace_stabilizerProj_mul_pauli_of_commuting st h0, st.expectPauli_one, Complex.ofReal_one,
      one_mul]
  rw [UnsignedPauli.toMatrix_one, Matrix.mul_one] at h1
  unfold contextualProj rotatedProj
  split_ifs with hN
  · rw [Matrix.mul_smul, mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, h1]
    have hrot0 : (stabilizerProj st * st.rotatedOp).trace = 0 := by
      rw [st.rotatedOp_eq_sum, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul]
      refine smul_eq_zero_of_right _ ?_
      have h := trace_stabilizerProj_mul_A_mul_pauli_of_notMem st (i := i) (P := 1)
        (by rw [UnsignedPauli.one_unsignedMul]; exact gen.A_notMem_sympSpan i)
      simpa only [UnsignedPauli.toMatrix_one, Matrix.mul_one] using h
    rw [hrot0, add_zero, smul_eq_mul]
    have hlt := gen.card_G_lt_of_pos hN
    have hsub : Fintype.card ι - gen.M = (Fintype.card ι - gen.M - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    ring
  · rw [Matrix.mul_one, h1]

theorem trace_contextualProj_re_pos : 0 < (contextualProj st).trace.re := by
  rw [trace_contextualProj]
  split_ifs
  · have : ((2 : ℂ) ^ (Fintype.card ι - gen.M - 1)).re =
        (2 : ℝ) ^ (Fintype.card ι - gen.M - 1) := by
      norm_cast
    rw [this]; positivity
  · have : ((2 : ℂ) ^ (Fintype.card ι - gen.M)).re =
        (2 : ℝ) ^ (Fintype.card ι - gen.M) := by
      norm_cast
    rw [this]; positivity

theorem trace_contextualProj_ne_zero : (contextualProj st).trace ≠ 0 := by
  intro h
  have hp := trace_contextualProj_re_pos st
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem trace_contextualProj_mul_pauli_of_mem {P : UnsignedPauli ι}
    (hP : P ∈ closureUnderInference gen.generatorSet) :
    (contextualProj st * P.toMatrix).trace =
      (st.expectPauli P : ℂ) * (contextualProj st).trace := by
  rw [gen.closureUnderInference_generatorSet_eq, gen.mem_generatedSet_iff] at hP
  rcases hP with hG | ⟨i, hAi⟩
  · obtain ⟨c₀, hc₀⟩ := gen.mem_sympSpan_iff.mp hG
    conv_lhs => unfold contextualProj rotatedProj
    split_ifs with hN
    · rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_add,
        trace_stabilizerProj_mul_pauli_of_commuting st hc₀]
      have hrot0 : (stabilizerProj st * st.rotatedOp * P.toMatrix).trace = 0 := by
        rw [st.rotatedOp_eq_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
        refine smul_eq_zero_of_right _ (trace_stabilizerProj_mul_A_mul_pauli_of_notMem st ?_)
        intro hmem
        exact gen.not_mem_sympSpan_and_coset P k ⟨hG, hmem⟩
      rw [hrot0, add_zero, smul_eq_mul, trace_contextualProj]
      simp only [hN, ↓reduceIte]
      have hlt := gen.card_G_lt_of_pos hN
      have hsub : Fintype.card ι - gen.M = (Fintype.card ι - gen.M - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ]
      ring
    · rw [Matrix.mul_one, trace_stabilizerProj_mul_pauli_of_commuting st hc₀,
        trace_contextualProj]
      simp only [hN, ↓reduceIte]
  · obtain ⟨c₀, hc₀⟩ := gen.mem_sympSpan_iff.mp hAi
    have hN : 0 < gen.N := Fin.pos i
    have hnotG : P.symplecticVec ∉ gen.sympSpan :=
      fun hG ↦ gen.not_mem_sympSpan_and_coset P i ⟨hG, hAi⟩
    conv_lhs => unfold contextualProj rotatedProj
    simp only [hN, ↓reduceIte]
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_add,
      trace_stabilizerProj_mul_pauli_of_notMem st hnotG, zero_add]
    rw [st.rotatedOp_eq_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        trace_stabilizerProj_mul_A_mul_pauli_of_clique st hc₀, smul_eq_mul, smul_eq_mul]
      rw [st.expectPauli_of_clique hc₀, trace_contextualProj]
      simp only [hN, ↓reduceIte]
      have hlt := gen.card_G_lt_of_pos hN
      have hsub : Fintype.card ι - gen.M = (Fintype.card ι - gen.M - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ]
      push_cast
      ring
    · intro k _ hki
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
      refine smul_eq_zero_of_right _ (trace_stabilizerProj_mul_A_mul_pauli_of_notMem st ?_)
      intro hAk
      exact hki (gen.coset_index_unique hAk hAi)
    · intro h; exact (h (Finset.mem_univ i)).elim

theorem trace_contextualProj_mul_pauli_of_notMem {P : UnsignedPauli ι}
    (hP : P ∉ closureUnderInference gen.generatorSet) :
    (contextualProj st * P.toMatrix).trace = 0 := by
  rw [gen.closureUnderInference_generatorSet_eq, gen.mem_generatedSet_iff] at hP
  push Not at hP
  obtain ⟨hnotG, hnotA⟩ := hP
  conv_lhs => unfold contextualProj rotatedProj
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_add,
      trace_stabilizerProj_mul_pauli_of_notMem st hnotG, zero_add]
    refine smul_eq_zero_of_right _ ?_
    rw [st.rotatedOp_eq_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    exact smul_eq_zero_of_right _ (trace_stabilizerProj_mul_A_mul_pauli_of_notMem st (hnotA k))
  · rw [Matrix.mul_one]
    exact trace_stabilizerProj_mul_pauli_of_notMem st hnotG

/-- The maximally mixed density matrix $\rho = \Pi / \mathrm{Tr}(\Pi)$ supported on the
contextual subspace of `st`. -/
noncomputable def contextualMixedState : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (contextualProj st).trace⁻¹ • contextualProj st

theorem isDensityMatrix_contextualMixedState : IsDensityMatrix (contextualMixedState st) := by
  refine ⟨?_, ?_⟩
  · have htr_eq : (contextualProj st).trace = ((contextualProj st).trace.re : ℂ) := by
      rw [trace_contextualProj]
      split_ifs <;> norm_cast
    have hpos : 0 ≤ (contextualProj st).trace.re⁻¹ :=
      inv_nonneg.mpr (trace_contextualProj_re_pos st).le
    have hsmul : contextualMixedState st =
        (((contextualProj st).trace.re⁻¹ : ℝ) : ℂ) • contextualProj st := by
      rw [contextualMixedState, Complex.ofReal_inv, ← htr_eq]
    rw [hsmul]
    have hnonneg : (0 : ℂ) ≤ (((contextualProj st).trace.re⁻¹ : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr hpos
    exact (contextualProj_posSemidef st).smul hnonneg
  · rw [contextualMixedState, Matrix.trace_smul, smul_eq_mul,
      inv_mul_cancel₀ (trace_contextualProj_ne_zero st)]

theorem stateExpect_contextualMixedState_of_mem {P : UnsignedPauli ι}
    (hP : P ∈ closureUnderInference gen.generatorSet) :
    stateExpect P.toMatrix (contextualMixedState st) = st.expectPauli P := by
  rw [stateExpect_eq_re_trace, contextualMixedState, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_contextualProj_mul_pauli_of_mem st hP, mul_comm (st.expectPauli P : ℂ),
    ← mul_assoc, inv_mul_cancel₀ (trace_contextualProj_ne_zero st), one_mul, Complex.ofReal_re]

theorem stateExpect_contextualMixedState_of_notMem {P : UnsignedPauli ι}
    (hP : P ∉ closureUnderInference gen.generatorSet) :
    stateExpect P.toMatrix (contextualMixedState st) = 0 := by
  rw [stateExpect_eq_re_trace, contextualMixedState, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_contextualProj_mul_pauli_of_notMem st hP, mul_zero, Complex.zero_re]

/-! ### 2. Contextual subspace, dimension, and state consistency (`main.tex:148-165`) -/

/-- The **contextual subspace** (`main.tex:164`) associated to a noncontextual state `st`: the
common $+1$-eigenspace of $\{q_j G_j\}_{j=1}^M$ and $\mathcal{A}$ (when $N > 0$), realized as the
range of `contextualProj st`. -/
noncomputable def contextualSubspace : Submodule ℂ (QubitHilbert ι) :=
  LinearMap.range (contextualProj st).toEuclideanLin

theorem mem_contextualSubspace_iff {ψ : QubitHilbert ι} :
    ψ ∈ contextualSubspace st ↔ (contextualProj st).toEuclideanLin ψ = ψ := by
  constructor
  · rintro ⟨φ, rfl⟩
    rw [← toEuclideanLin_mul_apply, contextualProj_mul_self]
  · intro h
    exact ⟨ψ, h⟩

/-- Any Hermitian idempotent projector `Pmat` equals the sum of pure-state projectors over an
orthonormal basis of its range. -/
theorem proj_eq_sum_pureState {Pmat : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hH : Pmat.IsHermitian) (hsq : Pmat * Pmat = Pmat)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (LinearMap.range Pmat.toEuclideanLin)) :
    Pmat = ∑ k : Fin d, pureState (b k : QubitHilbert ι) := by
  apply toEuclideanLin_injective
  ext x i
  change (Pmat.toEuclideanLin x) i =
    ((∑ k : Fin d, pureState (b k : QubitHilbert ι)).toEuclideanLin x) i
  have hmem : Pmat.toEuclideanLin x ∈ LinearMap.range Pmat.toEuclideanLin := ⟨x, rfl⟩
  have hrepr := congrArg Subtype.val (b.sum_repr ⟨Pmat.toEuclideanLin x, hmem⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
  have hcoeff : ∀ k : Fin d,
      b.repr ⟨Pmat.toEuclideanLin x, hmem⟩ k = ⟪(b k : QubitHilbert ι), x⟫_ℂ := fun k ↦ by
    rw [b.repr_apply_apply]
    change ⟪(b k : QubitHilbert ι), Pmat.toEuclideanLin x⟫_ℂ = ⟪(b k : QubitHilbert ι), x⟫_ℂ
    have hbk : Pmat.toEuclideanLin (b k : QubitHilbert ι) = (b k : QubitHilbert ι) := by
      obtain ⟨y, hy⟩ := (b k).2
      rw [← hy, ← toEuclideanLin_mul_apply, hsq]
    have h1 := inner_toEuclideanLin_conjTranspose Pmat (b k : QubitHilbert ι) x
    rw [hH.eq, hbk] at h1
    exact h1.symm
  simp_rw [hcoeff] at hrepr
  have hrhs : (∑ k : Fin d, pureState (b k : QubitHilbert ι)).toEuclideanLin x =
      ∑ k : Fin d, ⟪(b k : QubitHilbert ι), x⟫_ℂ • (b k : QubitHilbert ι) := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ pureState_toEuclideanLin_apply (b k : QubitHilbert ι) x
  rw [hrhs, hrepr]

/-- Exact dimension of `contextualSubspace st`: $2^{n - M - 1}$ when $N > 0$, and $2^{n - M}$
when $N = 0$. -/
theorem finrank_contextualSubspace :
    Module.finrank ℂ (contextualSubspace st) =
      if 0 < gen.N then 2 ^ (Fintype.card ι - gen.M - 1)
      else 2 ^ (Fintype.card ι - gen.M) := by
  let b := stdOrthonormalBasis ℂ (contextualSubspace st)
  have hPmat :=
    proj_eq_sum_pureState (contextualProj_isHermitian st) (contextualProj_mul_self st) b
  have htr : (contextualProj st).trace = (Module.finrank ℂ (contextualSubspace st) : ℂ) := by
    rw [hPmat, Matrix.trace_sum]
    have hterm : ∀ k : Fin (Module.finrank ℂ (contextualSubspace st)),
        (pureState (b k : QubitHilbert ι)).trace = 1 := fun k ↦ by
      rw [trace_pureState]
      have hn : ‖(b k : QubitHilbert ι)‖ = 1 := by
        have := b.orthonormal.1 k
        simp only [Submodule.norm_coe]
        exact this
      rw [hn]; norm_num
    calc ∑ k : Fin (Module.finrank ℂ (contextualSubspace st)),
            (pureState (b k : QubitHilbert ι)).trace
        = ∑ _k : Fin (Module.finrank ℂ (contextualSubspace st)), (1 : ℂ) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (Module.finrank ℂ (contextualSubspace st) : ℂ) := by simp
  rw [trace_contextualProj] at htr
  split_ifs at htr ⊢
  · exact_mod_cast htr.symm
  · exact_mod_cast htr.symm

theorem finrank_contextualSubspace_pos : 0 < Module.finrank ℂ (contextualSubspace st) := by
  rw [finrank_contextualSubspace]
  split_ifs <;> positivity

/-- If a density matrix `ρ` satisfies `stateExpect U ρ = 1` for a Hermitian involution `U`, then
`U * ρ = ρ`. -/
private lemma mul_eq_self_of_stateExpect_eq_one {U ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hUH : U.IsHermitian) (hUsq : U * U = 1) (hρ : IsDensityMatrix ρ)
    (hexp : stateExpect U ρ = 1) : U * ρ = ρ := by
  set Q : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := (2 : ℂ)⁻¹ • (1 - U)
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hUH.eq]
    simp; rfl
  have hQsq : Q * Q = Q := by
    have hQeq : Q = (2 : ℂ)⁻¹ • (1 - U) := rfl
    rw [hQeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hUsq]
    have h2 : (1 - U) - (U - 1) = (2 : ℂ) • (1 - U) := by rw [two_smul]; abel
    rw [h2, smul_smul]; congr 1; norm_num
  have htrQ_re : (ρ * Q).trace.re = 0 := by
    have h1 : stateExpect Q ρ = 0 := by
      rw [stateExpect_eq_re_trace]
      rw [Matrix.mul_smul, Matrix.trace_smul, mul_sub, Matrix.mul_one, Matrix.trace_sub,
        hρ.trace_eq_one, smul_eq_mul]
      have h2inv : ((2 : ℂ)⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
      rw [h2inv, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
      have hU : (ρ * U).trace.re = 1 := by rwa [← stateExpect_eq_re_trace]
      linarith
    rwa [stateExpect_eq_re_trace] at h1
  have hρH := hρ.posSemidef.isHermitian
  have heig : ∀ x : ι → ZMod 2, ρ.toEuclideanLin (hρH.eigenvectorBasis x) =
      (hρH.eigenvalues x : ℂ) • hρH.eigenvectorBasis x := fun x ↦ by
    ext k; simpa [Matrix.toLpLin_apply, Complex.real_smul] using
      congrFun (hρH.mulVec_eigenvectorBasis x) k
  have hsum0 : ∑ x : ι → ZMod 2,
      hρH.eigenvalues x * ‖Q.toEuclideanLin (hρH.eigenvectorBasis x)‖ ^ 2 = 0 := by
    have htr_eq : (ρ * Q).trace =
        ∑ x : ι → ZMod 2,
          ((hρH.eigenvalues x : ℂ) *
            ((‖Q.toEuclideanLin (hρH.eigenvectorBasis x)‖ ^ 2 : ℝ) : ℂ)) := by
      have hspec : ρ =
          ∑ x : ι → ZMod 2,
            (hρH.eigenvalues x : ℂ) • pureState (hρH.eigenvectorBasis x) := by
        apply toEuclideanLin_injective
        ext v i
        have hrepr := hρH.eigenvectorBasis.sum_repr v
        have hρv : ρ.toEuclideanLin v =
            ∑ x : ι → ZMod 2,
              (hρH.eigenvalues x : ℂ) •
                (⟪hρH.eigenvectorBasis x, v⟫_ℂ • hρH.eigenvectorBasis x) := by
          conv_lhs => rw [← hrepr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_smul, hρH.eigenvectorBasis.repr_apply_apply, heig x, smul_comm]
        have hrhs :
            (∑ x : ι → ZMod 2,
              (hρH.eigenvalues x : ℂ) • pureState (hρH.eigenvectorBasis x)).toEuclideanLin v =
            ∑ x : ι → ZMod 2,
              (hρH.eigenvalues x : ℂ) •
                (⟪hρH.eigenvectorBasis x, v⟫_ℂ • hρH.eigenvectorBasis x) := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, pureState_toEuclideanLin_apply]
        rw [hρv, hrhs]
      conv_lhs => rw [hspec]
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [trace_pureState_mul]
      have hQinner : ⟪hρH.eigenvectorBasis x, Q.toEuclideanLin (hρH.eigenvectorBasis x)⟫_ℂ =
          ⟪Q.toEuclideanLin (hρH.eigenvectorBasis x),
            Q.toEuclideanLin (hρH.eigenvectorBasis x)⟫_ℂ := by
        rw [inner_toEuclideanLin_conjTranspose, hQH.eq, ← toEuclideanLin_mul_apply, hQsq]
      rw [hQinner, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hre := congrArg Complex.re htr_eq
    rw [htrQ_re, Complex.re_sum] at hre
    simp only [Complex.re_ofReal_mul, Complex.ofReal_re] at hre
    exact hre.symm
  have hterm_nonneg : ∀ x : ι → ZMod 2,
      0 ≤ hρH.eigenvalues x * ‖Q.toEuclideanLin (hρH.eigenvectorBasis x)‖ ^ 2 := fun x ↦
    mul_nonneg (hρ.posSemidef.eigenvalues_nonneg x) (sq_nonneg _)
  have hQρ : Q * ρ = 0 := by
    apply toEuclideanLin_injective
    rw [map_zero]
    ext v i
    rw [LinearMap.zero_apply, PiLp.zero_apply]
    have hrepr := hρH.eigenvectorBasis.sum_repr v
    have hQρv : (Q * ρ).toEuclideanLin v = 0 := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [map_smul, toEuclideanLin_mul_apply, heig x, map_smul, smul_comm]
      have hzx : hρH.eigenvalues x * ‖Q.toEuclideanLin (hρH.eigenvectorBasis x)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nonneg y).mp hsum0 x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hzx with h0 | h0
      · rw [h0, Complex.ofReal_zero, zero_smul]
      · rw [sq_eq_zero_iff, norm_eq_zero] at h0
        rw [h0, smul_zero, smul_zero]
    rw [hQρv]; rfl
  have hsub0 : (1 - U) * ρ = 0 := by
    have h2 : (2 : ℂ) • (Q * ρ) = (1 - U) * ρ := by
      simp only [Q, Matrix.smul_mul, smul_smul]; norm_num
    rw [← h2, hQρ, smul_zero]
  rw [sub_mul, Matrix.one_mul, sub_eq_zero] at hsub0
  exact hsub0.symm

/-- A density matrix `ρ` is **consistent** with a noncontextual state `st` if it reproduces
`st.expectPauli` on all operators in $\overline{\mathcal{S}_{\mathrm{nc}}}$ (`main.tex:170`). -/
def IsConsistentDensityMatrix (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  IsDensityMatrix ρ ∧
    ∀ P ∈ closureUnderInference gen.generatorSet, stateExpect P.toMatrix ρ = st.expectPauli P

/-- A unit pure state `ψ` is **consistent** with a noncontextual state `st` if it reproduces
`st.expectPauli` on all operators in $\overline{\mathcal{S}_{\mathrm{nc}}}$. -/
def IsConsistentPureState (ψ : QubitHilbert ι) : Prop :=
  ‖ψ‖ = 1 ∧
    ∀ P ∈ closureUnderInference gen.generatorSet, pureExpect P.toMatrix ψ = st.expectPauli P

theorem IsConsistentPureState.norm_eq_one {ψ : QubitHilbert ι} (h : IsConsistentPureState st ψ) :
    ‖ψ‖ = 1 := h.1

theorem IsConsistentPureState.expect_eq {ψ : QubitHilbert ι} (h : IsConsistentPureState st ψ)
    {P : UnsignedPauli ι} (hP : P ∈ closureUnderInference gen.generatorSet) :
    pureExpect P.toMatrix ψ = st.expectPauli P := h.2 P hP

private lemma contextualProj_mul_eq_self_of_mul {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hG_mul : ∀ j : Fin gen.M, (gen.G j).toMatrix * ρ = (st.q j : ℂ) • ρ)
    (hA_mul : 0 < gen.N → st.rotatedOp * ρ = ρ) :
    contextualProj st * ρ = ρ := by
  have hprod_mul : ∀ c : Fin gen.M → ZMod 2,
      (commutingProdOp gen.G c).toMatrix * ρ = (assignProd st.q c : ℂ) • ρ := fun c ↦ by
    have haux : ∀ (M : ℕ) (G : Fin M → UnsignedPauli ι) (q : Fin M → ℝ) (c : Fin M → ZMod 2),
        (∀ j, (G j).toMatrix * ρ = (q j : ℂ) • ρ) →
        (commutingProdOp G c).toMatrix * ρ = (assignProd q c : ℂ) • ρ := by
      intro M G q c hG
      induction M with
      | zero =>
        rw [commutingProdOp_fin_zero, assignProd_fin_zero, PauliOp.toMatrix_one, Matrix.one_mul,
          Complex.ofReal_one, one_smul]
      | succ M ih =>
        rw [commutingProdOp_succ, PauliOp.toMatrix_mul, Matrix.mul_assoc]
        have htail := ih (fun j ↦ G j.succ) (fun j ↦ q j.succ) (fun j ↦ c j.succ)
          (fun j ↦ hG j.succ)
        rw [htail, Matrix.mul_smul, assignProd_succ]
        by_cases h0 : c 0 = 0
        · simp only [h0, ↓reduceIte, PauliOp.toMatrix_one, one_mul]
        · simp only [h0, ↓reduceIte]
          rw [UnsignedPauli.toPauliOp_toMatrix, hG 0, smul_smul, Complex.ofReal_mul, mul_comm]
    exact haux gen.M gen.G st.q c hG_mul
  have hstab : stabilizerProj st * ρ = ρ := by
    rw [stabilizerProj, Matrix.smul_mul, Finset.sum_mul]
    have hterm : ∀ c : Fin gen.M → ZMod 2,
        ((assignProd st.q c : ℂ) • (commutingProdOp gen.G c).toMatrix) * ρ = ρ := fun c ↦ by
      rw [Matrix.smul_mul, hprod_mul c, smul_smul]
      rcases assignProd_eq_one_or_neg_one st.q_pm_one c with h | h <;> simp [h]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have hrot : rotatedProj st * ρ = ρ := by
    unfold rotatedProj
    split_ifs with hN
    · rw [Matrix.smul_mul, add_mul, Matrix.one_mul, hA_mul hN, ← two_smul ℂ ρ, smul_smul]
      norm_num
    · rw [Matrix.one_mul]
  rw [contextualProj, Matrix.mul_assoc, hrot, hstab]

private lemma mul_pureState_eq_of_toEuclideanLin
    {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} {ψ : QubitHilbert ι} {c : ℂ}
    (h : A.toEuclideanLin ψ = c • ψ) : A * pureState ψ = c • pureState ψ := by
  ext i k
  have h1 : (A * pureState ψ) i k = (A.toEuclideanLin ψ) i * star (ψ.ofLp k) := by
    simp only [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      pureState_apply, Finset.sum_mul, mul_assoc]
  rw [h1, h, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, pureState_apply, smul_eq_mul,
    mul_assoc]

/-- Characterization of `contextualSubspace st` as the simultaneous eigenspace of `{G_j}` with
eigenvalues `q_j` and of `st.rotatedOp` with eigenvalue `+1` (when `N > 0`, `main.tex:164`). -/
theorem mem_contextualSubspace_iff_eigenvector {ψ : QubitHilbert ι} :
    ψ ∈ contextualSubspace st ↔
      (∀ j : Fin gen.M, (gen.G j).toMatrix.toEuclideanLin ψ = (st.q j : ℂ) • ψ) ∧
      (0 < gen.N → st.rotatedOp.toEuclideanLin ψ = ψ) := by
  rw [mem_contextualSubspace_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun hN ↦ ?_⟩
    · rw [← h, ← toEuclideanLin_mul_apply, mul_contextualProj_G, map_smul, LinearMap.smul_apply]
    · rw [← h, ← toEuclideanLin_mul_apply, rotatedOp_mul_contextualProj st hN]
  · rintro ⟨hG, hA⟩
    by_cases h0 : ψ = 0
    · simp [h0]
    have hproj := contextualProj_mul_eq_self_of_mul st (ρ := pureState ψ)
      (fun j ↦ mul_pureState_eq_of_toEuclideanLin (hG j))
      (fun hN ↦ by simpa using mul_pureState_eq_of_toEuclideanLin (c := 1) (by simpa using hA hN))
    have hact := congrArg (fun M ↦ M.toEuclideanLin ψ) hproj
    rw [toEuclideanLin_mul_apply, pureState_toEuclideanLin_apply, map_smul] at hact
    exact smul_right_injective (QubitHilbert ι) (inner_self_ne_zero.mpr h0) hact

theorem isConsistentDensityMatrix_iff_proj {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsConsistentDensityMatrix st ρ ↔ contextualProj st * ρ = ρ := by
  constructor
  · rintro ⟨_, hall⟩
    refine contextualProj_mul_eq_self_of_mul st (fun j ↦ ?_) (fun hN ↦ ?_)
    · have hGj := hall (gen.G j) (subset_closureUnderInference _
        (gen.mem_generatorSet_iff.mpr (Or.inl ⟨j, rfl⟩)))
      rw [st.expectPauli_G] at hGj
      have hqU : ((st.q j : ℂ) • (gen.G j).toMatrix).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (gen.G j).toMatrix_isHermitian.eq]
      have hqsq :
          ((st.q j : ℂ) • (gen.G j).toMatrix) * ((st.q j : ℂ) • (gen.G j).toMatrix) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (gen.G j).toMatrix_mul_self]
        rcases st.q_pm_one j with h | h <;> simp [h]
      have hexp1 : stateExpect ((st.q j : ℂ) • (gen.G j).toMatrix) ρ = 1 := by
        rw [stateExpect_smul_real, hGj]
        rcases st.q_pm_one j with h | h <;> rw [h] <;> norm_num
      have hmul := mul_eq_self_of_stateExpect_eq_one hqU hqsq hρ hexp1
      rw [Matrix.smul_mul] at hmul
      have h2 := congrArg (fun M ↦ (st.q j : ℂ) • M) hmul
      rw [smul_smul] at h2
      rcases st.q_pm_one j with h | h <;> rw [h] at h2 ⊢ <;> norm_num at h2 ⊢ <;> exact h2
    · have hAexp : stateExpect st.rotatedOp ρ = 1 := by
        rw [st.stateExpect_rotatedOp_eq_one_iff hN hρ]
        intro i
        have hAi := hall (gen.A i) (subset_closureUnderInference _
          (gen.mem_generatorSet_iff.mpr (Or.inr ⟨i, rfl⟩)))
        rwa [st.expectPauli_A] at hAi
      exact mul_eq_self_of_stateExpect_eq_one
        st.rotatedOp_isHermitian (st.rotatedOp_mul_self hN) hρ hAexp
  · intro hproj
    refine ⟨hρ, fun P hP ↦ ?_⟩
    have hρ_stab : ∀ c : Fin gen.M → ZMod 2,
        (commutingProdOp gen.G c).toMatrix * ρ = (assignProd st.q c : ℂ) • ρ := fun c ↦ by
      rw [← hproj, ← Matrix.mul_assoc, mul_contextualProj_of_commutingProdOp, Matrix.smul_mul]
    have hρ_stab_right : ∀ c : Fin gen.M → ZMod 2,
        ρ * (commutingProdOp gen.G c).toMatrix = (assignProd st.q c : ℂ) • ρ := fun c ↦ by
      have h := congrArg Matrix.conjTranspose (hρ_stab c)
      simpa only [Matrix.conjTranspose_mul, hρ.posSemidef.isHermitian.eq,
        (isHermitianPauli_commutingProdOp gen.G_comm c).toMatrix_isHermitian.eq,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] using h
    have hsign_sq : ∀ Q : PauliOp ι,
        (UnsignedPauli.hermitianSign Q : ℂ) * (UnsignedPauli.hermitianSign Q : ℂ) = 1 := fun Q ↦ by
      rcases UnsignedPauli.hermitianSign_eq_one_or_neg_one Q with h | h <;> simp [h]
    rw [gen.closureUnderInference_generatorSet_eq, gen.mem_generatedSet_iff] at hP
    rcases hP with hG | ⟨i, hAi⟩
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hG
      have hPmat : P.toMatrix =
          (UnsignedPauli.hermitianSign (commutingProdOp gen.G c) : ℂ) •
            (commutingProdOp gen.G c).toMatrix := by
        rw [gen.toMatrix_commutingProdOp_eq hc, smul_smul, hsign_sq, one_smul]
      rw [stateExpect_eq_re_trace, hPmat, Matrix.mul_smul, hρ_stab_right c, smul_smul,
        Matrix.trace_smul, hρ.trace_eq_one, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
        Complex.ofReal_re, st.expectPauli_of_commuting hc]
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hAi
      have hN : 0 < gen.N := Fin.pos i
      have hArot : stateExpect st.rotatedOp ρ = 1 := by
        rw [stateExpect_eq_re_trace, Matrix.trace_mul_comm, ← hproj, ← Matrix.mul_assoc,
          rotatedOp_mul_contextualProj st hN, hproj, hρ.trace_eq_one, Complex.one_re]
      have hAi_exp : stateExpect (gen.A i).toMatrix ρ = st.r i :=
        (st.stateExpect_rotatedOp_eq_one_iff hN hρ).mp hArot i
      have hPmat : P.toMatrix =
          (UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) : ℂ) •
            ((commutingProdOp gen.G c).toMatrix * (gen.A i).toMatrix) := by
        rw [← UnsignedPauli.toPauliOp_toMatrix (gen.A i), ← PauliOp.toMatrix_mul,
          gen.toMatrix_commutingProdOp_mul_A_eq hc, smul_smul, hsign_sq, one_smul]
      rw [stateExpect_eq_re_trace, hPmat, Matrix.mul_smul, ← Matrix.mul_assoc, hρ_stab_right c,
        Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, ← stateExpect_eq_re_trace, hAi_exp,
        st.expectPauli_of_clique hc]

theorem isConsistentPureState_iff_mem_contextualSubspace {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    IsConsistentPureState st ψ ↔ ψ ∈ contextualSubspace st := by
  have hdens : IsConsistentPureState st ψ ↔ IsConsistentDensityMatrix st (pureState ψ) := by
    simp only [IsConsistentPureState, IsConsistentDensityMatrix, hψ, true_and,
      isDensityMatrix_pureState hψ, stateExpect_pureState]
  rw [hdens, isConsistentDensityMatrix_iff_proj st (isDensityMatrix_pureState hψ),
    mem_contextualSubspace_iff]
  constructor
  · intro hproj
    have hmul : (contextualProj st * pureState ψ).toEuclideanLin ψ =
        (pureState ψ).toEuclideanLin ψ := by rw [hproj]
    rw [toEuclideanLin_mul_apply, pureState_toEuclideanLin_apply, inner_self_eq_norm_sq_to_K,
      hψ] at hmul
    norm_num at hmul
    exact hmul
  · intro hψ_fix
    simpa using mul_pureState_eq_of_toEuclideanLin (c := 1) (by simpa using hψ_fix)

theorem isConsistentDensityMatrix_contextualMixedState :
    IsConsistentDensityMatrix st (contextualMixedState st) :=
  ⟨isDensityMatrix_contextualMixedState st,
    fun _ hP ↦ stateExpect_contextualMixedState_of_mem st hP⟩

/-- For any consistent density matrix `ρ`, the expectation value of a noncontextual Hamiltonian
$H_{\mathrm{nc}}$ equals the classical objective function `st.objFn H_nc` (Eq. `\label{objfn}`,
`main.tex:840`). -/
theorem stateExpect_hamiltonian_of_consistent {H_nc : PauliHamiltonian ι}
    (hsub : (H_nc.terms : Set (UnsignedPauli ι)) ⊆ closureUnderInference gen.generatorSet)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsConsistentDensityMatrix st ρ) :
    stateExpect H_nc.toMatrix ρ = st.objFn H_nc := by
  rw [H_nc.stateExpect_toMatrix, st.objFn_eq_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [hρ.2 P (hsub hP)]

/-- For any consistent unit pure state `ψ ∈ contextualSubspace st`, `pureExpect H_nc.toMatrix ψ`
equals `st.objFn H_nc` (Eq. `\label{objfn}`, `main.tex:840`). -/
theorem pureExpect_hamiltonian_of_consistent {H_nc : PauliHamiltonian ι}
    (hsub : (H_nc.terms : Set (UnsignedPauli ι)) ⊆ closureUnderInference gen.generatorSet)
    {ψ : QubitHilbert ι} (hψ : IsConsistentPureState st ψ) :
    pureExpect H_nc.toMatrix ψ = st.objFn H_nc := by
  rw [← stateExpect_pureState]
  exact stateExpect_hamiltonian_of_consistent st hsub
    ⟨isDensityMatrix_pureState hψ.1, fun P hP ↦ by rw [stateExpect_pureState]; exact hψ.2 P hP⟩

/-! ### 3. Restricted Hermitian matrix on `contextualSubspace` and zero-trace pure state lemma -/

/-- The `d × d` matrix of an operator `A` restricted to an orthonormal basis `b` of
`contextualSubspace st`. -/
noncomputable def restrictedMatrix {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l ↦ ⟪(b k : QubitHilbert ι), A.toEuclideanLin (b l : QubitHilbert ι)⟫_ℂ

theorem restrictedMatrix_isHermitian {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hA : A.IsHermitian) :
    (restrictedMatrix st b A).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, restrictedMatrix, Matrix.of_apply]
  rw [Complex.star_def, inner_conj_symm, inner_toEuclideanLin_conjTranspose, hA.eq]

theorem trace_restrictedMatrix {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (restrictedMatrix st b A).trace = (contextualProj st * A).trace := by
  have hPmat :=
    proj_eq_sum_pureState (contextualProj_isHermitian st) (contextualProj_mul_self st) b
  conv_rhs => rw [hPmat]
  rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, restrictedMatrix, Matrix.of_apply]
  exact (trace_pureState_mul (b k : QubitHilbert ι) A).symm

/-- Lifting a coordinate vector `v : EuclideanSpace ℂ (Fin d)` into `contextualSubspace st` via
orthonormal basis `b`. -/
noncomputable def liftCoord {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (v : EuclideanSpace ℂ (Fin d)) : QubitHilbert ι :=
  ∑ k : Fin d, v.ofLp k • (b k : QubitHilbert ι)

theorem liftCoord_mem {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (v : EuclideanSpace ℂ (Fin d)) :
    liftCoord st b v ∈ contextualSubspace st :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (b k).2

theorem inner_liftCoord {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪liftCoord st b u, liftCoord st b v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [liftCoord, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · have h1 : ⟪(b k : QubitHilbert ι), (b k : QubitHilbert ι)⟫_ℂ = 1 := by
      have := b.orthonormal.1 k
      rw [inner_self_eq_norm_sq_to_K, show ‖(b k : QubitHilbert ι)‖ = 1 by
        simp only [Submodule.norm_coe]; exact this]
      norm_num
    rw [h1, mul_one, RCLike.inner_apply, mul_comm]
  · intro l _ hlk
    have h0 : ⟪(b l : QubitHilbert ι), (b k : QubitHilbert ι)⟫_ℂ = 0 := by
      change ⟪b l, b k⟫_ℂ = 0
      exact b.orthonormal.2 hlk
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

theorem norm_liftCoord {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (v : EuclideanSpace ℂ (Fin d)) :
    ‖liftCoord st b v‖ = ‖v‖ := by
  have h := congrArg Complex.re (inner_liftCoord st b v v)
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖liftCoord st b v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (liftCoord st b v), norm_nonneg v]

theorem inner_toEuclideanLin_liftCoord {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪liftCoord st b u, A.toEuclideanLin (liftCoord st b v)⟫_ℂ =
      ⟪u, (restrictedMatrix st b A).toEuclideanLin v⟫_ℂ := by
  simp only [liftCoord, map_sum, map_smul, inner_sum, sum_inner, inner_smul_right,
    inner_smul_left, Finset.mul_sum]
  rw [PiLp.inner_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrhs : ⟪u.ofLp k, ((restrictedMatrix st b A).toEuclideanLin v).ofLp k⟫_ℂ =
      ∑ l : Fin d, v.ofLp l * ((starRingEnd ℂ) (u.ofLp k) *
        ⟪(b k : QubitHilbert ι), A.toEuclideanLin (b l : QubitHilbert ι)⟫_ℂ) := by
    simp only [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      restrictedMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrhs]

theorem pureExpect_liftCoord {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st))
    (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    pureExpect A (liftCoord st b v) =
      (⟪v, (restrictedMatrix st b A).toEuclideanLin v⟫_ℂ).re := by
  rw [pureExpect_eq_re_inner, inner_toEuclideanLin_liftCoord]

/-- Any Hermitian operator `A` whose trace on `contextualSubspace st` vanishes admits a unit pure
state `ψ ∈ contextualSubspace st` with `pureExpect A ψ = 0`. -/
theorem exists_unit_mem_contextualSubspace_pureExpect_eq_zero
    {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hA : A.IsHermitian)
    (htr0 : (contextualProj st * A).trace = 0) :
    ∃ ψ ∈ contextualSubspace st, ‖ψ‖ = 1 ∧ pureExpect A ψ = 0 := by
  set d := Module.finrank ℂ (contextualSubspace st)
  have hd : 0 < d := finrank_contextualSubspace_pos st
  let b := stdOrthonormalBasis ℂ (contextualSubspace st)
  let B := restrictedMatrix st b A
  have hB : B.IsHermitian := restrictedMatrix_isHermitian st b hA
  have hsum_eig : ∑ k : Fin d, hB.eigenvalues k = 0 := by
    have h1 := hB.trace_eq_sum_eigenvalues
    rw [trace_restrictedMatrix st b A, htr0] at h1
    have hre := congrArg Complex.re h1
    simpa [Complex.re_sum] using hre.symm
  have heig_expect : ∀ k l : Fin d,
      ⟪hB.eigenvectorBasis k, B.toEuclideanLin (hB.eigenvectorBasis l)⟫_ℂ =
        if k = l then (hB.eigenvalues l : ℂ) else 0 := fun k l ↦ by
    have hBl : B.toEuclideanLin (hB.eigenvectorBasis l) =
        (hB.eigenvalues l : ℂ) • hB.eigenvectorBasis l := by
      ext j
      have hj := congrFun (hB.mulVec_eigenvectorBasis l) j
      simpa [Matrix.toLpLin_apply, Complex.real_smul] using hj
    rw [hBl, inner_smul_right]
    by_cases hkl : k = l
    · subst hkl
      rw [inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 k]
      simp
    · rw [hB.eigenvectorBasis.orthonormal.2 hkl, mul_zero]
      simp only [hkl, ↓reduceIte]
  by_cases hzero : ∃ k : Fin d, hB.eigenvalues k = 0
  · obtain ⟨k, hk⟩ := hzero
    refine ⟨liftCoord st b (hB.eigenvectorBasis k), liftCoord_mem st b _, ?_, ?_⟩
    · rw [norm_liftCoord, hB.eigenvectorBasis.orthonormal.1 k]
    · rw [pureExpect_liftCoord, heig_expect k k]
      simp only [↓reduceIte, hk, Complex.ofReal_zero, Complex.zero_re]
  · push Not at hzero
    have hex_pos : ∃ k₁ : Fin d, 0 < hB.eigenvalues k₁ := by
      by_contra hno
      push Not at hno
      have hneg : ∀ k : Fin d, hB.eigenvalues k < 0 :=
        fun k ↦ lt_of_le_of_ne (hno k) (hzero k)
      have hsum_neg : ∑ k : Fin d, hB.eigenvalues k < 0 :=
        Finset.sum_neg (fun k _ ↦ hneg k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      linarith
    have hex_neg : ∃ k₂ : Fin d, hB.eigenvalues k₂ < 0 := by
      by_contra hno
      push Not at hno
      have hpos : ∀ k : Fin d, 0 < hB.eigenvalues k :=
        fun k ↦ lt_of_le_of_ne (hno k) (Ne.symm (hzero k))
      have hsum_pos : 0 < ∑ k : Fin d, hB.eigenvalues k :=
        Finset.sum_pos (fun k _ ↦ hpos k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      linarith
    obtain ⟨k₁, hk₁⟩ := hex_pos
    obtain ⟨k₂, hk₂⟩ := hex_neg
    have hne : k₁ ≠ k₂ := fun h ↦ by subst h; linarith
    set Δ := hB.eigenvalues k₁ - hB.eigenvalues k₂
    have hΔ : 0 < Δ := by linarith
    set α := Real.sqrt (-hB.eigenvalues k₂ / Δ)
    set β := Real.sqrt (hB.eigenvalues k₁ / Δ)
    have hα_sq : α ^ 2 = -hB.eigenvalues k₂ / Δ := Real.sq_sqrt (div_nonneg (by linarith) hΔ.le)
    have hβ_sq : β ^ 2 = hB.eigenvalues k₁ / Δ := Real.sq_sqrt (div_nonneg hk₁.le hΔ.le)
    let v : EuclideanSpace ℂ (Fin d) :=
      (α : ℂ) • hB.eigenvectorBasis k₁ + (β : ℂ) • hB.eigenvectorBasis k₂
    have hv_norm : ‖v‖ = 1 := by
      have h12 : ⟪hB.eigenvectorBasis k₁, hB.eigenvectorBasis k₂⟫_ℂ = 0 :=
        hB.eigenvectorBasis.orthonormal.2 hne
      have h21 : ⟪hB.eigenvectorBasis k₂, hB.eigenvectorBasis k₁⟫_ℂ = 0 :=
        hB.eigenvectorBasis.orthonormal.2 hne.symm
      have hn1 : ⟪hB.eigenvectorBasis k₁, hB.eigenvectorBasis k₁⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 k₁]; norm_num
      have hn2 : ⟪hB.eigenvectorBasis k₂, hB.eigenvectorBasis k₂⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 k₂]; norm_num
      have hinner : ⟪v, v⟫_ℂ = 1 := by
        simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          h12, h21, hn1, hn2, mul_zero, mul_one, add_zero, zero_add, Complex.conj_ofReal]
        have hsum1 : α ^ 2 + β ^ 2 = 1 := by
          rw [hα_sq, hβ_sq, ← add_div]
          have : -hB.eigenvalues k₂ + hB.eigenvalues k₁ = Δ := by ring
          rw [this, div_self hΔ.ne']
        have hsum1_c : (α : ℂ) * (α : ℂ) + (β : ℂ) * (β : ℂ) = 1 := by
          have : α * α + β * β = 1 := by linarith [sq α, sq β]
          exact_mod_cast this
        exact hsum1_c
      have hsq : ‖v‖ ^ 2 = 1 := by
        have hc : ((‖v‖ ^ 2 : ℝ) : ℂ) = (1 : ℝ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
          simpa [Complex.ofReal_pow] using hinner
        exact Complex.ofReal_injective hc
      nlinarith [norm_nonneg v]
    refine ⟨liftCoord st b v, liftCoord_mem st b v, by rw [norm_liftCoord, hv_norm], ?_⟩
    rw [pureExpect_liftCoord]
    dsimp only [B] at heig_expect
    simp only [v, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, heig_expect, ↓reduceIte, hne, hne.symm, mul_zero, add_zero, zero_add,
      Complex.conj_ofReal]
    have hre : ((α : ℂ) * ((α : ℂ) * (hB.eigenvalues k₁ : ℂ)) +
        (β : ℂ) * ((β : ℂ) * (hB.eigenvalues k₂ : ℂ))).re =
        α ^ 2 * hB.eigenvalues k₁ + β ^ 2 * hB.eigenvalues k₂ := by
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    rw [hre, hα_sq, hβ_sq]
    field_simp [hΔ.ne']
    ring

/-! ### 4. Theorem 1 and Corollaries 1.1–1.2 (`main.tex:167-194`) -/

/-- **Theorem 1 (`\label{null_exp_thm}`, `main.tex:167-171`, simultaneous density-matrix form)**:
if $\mathcal{S}_{\mathrm{nc}}$ is a noncontextual subset closed under inference within
$\mathcal{S}$, then for any noncontextual state $(\vec{q}, \vec{r})$ describing
$\mathcal{S}_{\mathrm{nc}}$, there exists a quantum state (density matrix $\rho$) consistent with
$(\vec{q}, \vec{r})$ on $\mathcal{S}_{\mathrm{nc}}$ for which EVERY operator
$P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$ simultaneously has expectation value $0$. -/
theorem null_exp_thm {S S_nc : Set (UnsignedPauli ι)}
    (hclosed : IsClosedUnderInferenceWithin S_nc S)
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet = closureUnderInference S_nc)
    (st : NoncontextualState gen) :
    ∃ ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ,
      IsDensityMatrix ρ ∧
      (∀ P ∈ S_nc, stateExpect P.toMatrix ρ = st.expectPauli P) ∧
      (∀ P ∈ S \ S_nc, stateExpect P.toMatrix ρ = 0) := by
  refine ⟨contextualMixedState st, isDensityMatrix_contextualMixedState st, ?_, ?_⟩
  · intro P hP
    exact stateExpect_contextualMixedState_of_mem st
      (hgen ▸ subset_closureUnderInference S_nc hP)
  · intro P hP
    have hnot : P ∉ closureUnderInference gen.generatorSet := by
      rw [hgen]
      intro hcl
      exact hP.2 ((isClosedUnderInferenceWithin_iff.mp hclosed).2 P hP.1 hcl)
    exact stateExpect_contextualMixedState_of_notMem st hnot

/-- **Theorem 1 (`\label{null_exp_thm}`, Appendix A `main.tex:470-569`, single-operator pure-state
form)**: for any single operator $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$, there
exists a unit pure state $|\psi\rangle$ consistent with $(\vec{q}, \vec{r})$ on
$\mathcal{S}_{\mathrm{nc}}$ such that $\langle \psi | P | \psi \rangle = 0$. (Note: in general no
single *pure* state annihilates all $P \in \mathcal{S} \setminus \mathcal{S}_{\mathrm{nc}}$
simultaneously; see `no_simultaneous_pure_null_exp_example` in `Example.lean`.) -/
theorem null_exp_thm_pure_single {S S_nc : Set (UnsignedPauli ι)}
    (hclosed : IsClosedUnderInferenceWithin S_nc S)
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet = closureUnderInference S_nc)
    (st : NoncontextualState gen)
    {P : UnsignedPauli ι} (hP : P ∈ S \ S_nc) :
    ∃ ψ : QubitHilbert ι,
      ‖ψ‖ = 1 ∧
      (∀ Q ∈ S_nc, pureExpect Q.toMatrix ψ = st.expectPauli Q) ∧
      pureExpect P.toMatrix ψ = 0 := by
  have hnot : P ∉ closureUnderInference gen.generatorSet := by
    rw [hgen]
    intro hcl
    exact hP.2 ((isClosedUnderInferenceWithin_iff.mp hclosed).2 P hP.1 hcl)
  have htr0 := trace_contextualProj_mul_pauli_of_notMem st hnot
  obtain ⟨ψ, hψ_mem, hψ_norm, hψ_P⟩ :=
    exists_unit_mem_contextualSubspace_pureExpect_eq_zero st P.toMatrix_isHermitian htr0
  have hcons := (isConsistentPureState_iff_mem_contextualSubspace st hψ_norm).mpr hψ_mem
  exact ⟨ψ, hψ_norm, fun Q hQ ↦ hcons.2 Q (hgen ▸ subset_closureUnderInference S_nc hQ), hψ_P⟩

/-- **Corollary 1.1 (`\label{no_qc_no_exp}`, `main.tex:175-182`)**: if a noncontextual state `st`
uniquely identifies a quantum state `ρ` consistent with `st` on `S_nc`, then every term in
`S \ S_nc` has expectation value `0` in `ρ`, and therefore every contextual Hamiltonian `H_c`
supported on `S \ S_nc` has `stateExpect H_c.toMatrix ρ = 0`. -/
theorem no_qc_no_exp {S S_nc : Set (UnsignedPauli ι)}
    (hclosed : IsClosedUnderInferenceWithin S_nc S)
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet = closureUnderInference S_nc)
    (st : NoncontextualState gen)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (huniq : ∀ σ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ,
      IsDensityMatrix σ →
      (∀ P ∈ S_nc, stateExpect P.toMatrix σ = st.expectPauli P) → σ = ρ) :
    (∀ P ∈ S \ S_nc, stateExpect P.toMatrix ρ = 0) ∧
    (∀ H_c : PauliHamiltonian ι,
      (H_c.terms : Set (UnsignedPauli ι)) ⊆ S \ S_nc → stateExpect H_c.toMatrix ρ = 0) := by
  obtain ⟨σ, hσ_dm, hσ_nc, hσ_c⟩ := null_exp_thm hclosed gen hgen st
  have hσ_eq : σ = ρ := huniq σ hσ_dm hσ_nc
  subst hσ_eq
  refine ⟨hσ_c, fun H_c hsub ↦ ?_⟩
  rw [H_c.stateExpect_toMatrix]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  rw [hσ_c P (hsub hP), mul_zero]

/-- **Corollary 1.1 (explicit 1-dimensional contextual-subspace form)**: whenever
`Module.finrank ℂ (contextualSubspace st) = 1` (i.e., the noncontextual generators uniquely pin
down a ray in Hilbert space), every consistent density matrix equals `contextualMixedState st` and
every consistent unit pure state gives expectation value `0` on all of `S \ S_nc`. -/
theorem no_qc_no_exp_of_finrank_one {S S_nc : Set (UnsignedPauli ι)}
    (hclosed : IsClosedUnderInferenceWithin S_nc S)
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet = closureUnderInference S_nc)
    (st : NoncontextualState gen)
    (hdim1 : Module.finrank ℂ (contextualSubspace st) = 1)
    {ψ : QubitHilbert ι} (hψ : IsConsistentPureState st ψ) :
    pureState ψ = contextualMixedState st ∧
    (∀ P ∈ S \ S_nc, pureExpect P.toMatrix ψ = 0) := by
  have hmem := (isConsistentPureState_iff_mem_contextualSubspace st hψ.1).mp hψ
  let b := stdOrthonormalBasis ℂ (contextualSubspace st)
  have hPmat :=
    proj_eq_sum_pureState (contextualProj_isHermitian st) (contextualProj_mul_self st) b
  have htr1 : (contextualProj st).trace = 1 := by
    rw [trace_contextualProj]
    have hfd := finrank_contextualSubspace st
    rw [hdim1] at hfd
    split_ifs at hfd ⊢ <;>
      · have h0 : _ = 0 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hfd.symm)
        simp [h0]
  have hmix : contextualMixedState st = contextualProj st := by
    rw [contextualMixedState, htr1, inv_one, one_smul]
  have hps_eq : pureState ψ = contextualProj st := by
    have h0 : Fin (Module.finrank ℂ (contextualSubspace st)) := ⟨0, by omega⟩
    have hsum1 : contextualProj st = pureState (b h0 : QubitHilbert ι) := by
      rw [hPmat, Finset.sum_eq_single h0]
      · rfl
      · intro k _ hk; exfalso; apply hk; ext; have := k.isLt; omega
      · intro hc; exact (hc (Finset.mem_univ h0)).elim
    have hspan : ∃ c : ℂ, (⟨ψ, hmem⟩ : contextualSubspace st) = c • b h0 := by
      have hrepr := b.sum_repr ⟨ψ, hmem⟩
      rw [Finset.sum_eq_single h0] at hrepr
      · exact ⟨b.repr ⟨ψ, hmem⟩ h0, hrepr.symm⟩
      · intro k _ hk; exfalso; apply hk; ext; have := k.isLt; omega
      · intro hc; exact (hc (Finset.mem_univ h0)).elim
    obtain ⟨c, hc⟩ := hspan
    have hψ_eq : ψ = c • (b h0 : QubitHilbert ι) := congrArg Subtype.val hc
    have hnormc : ‖c‖ = 1 := by
      have h1 := hψ.1
      rw [hψ_eq, norm_smul, show ‖(b h0 : QubitHilbert ι)‖ = 1 by
        simp only [Submodule.norm_coe]; exact b.orthonormal.1 h0, mul_one] at h1
      exact h1
    have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnormc]; norm_num
    rw [hsum1]
    ext i j
    simp only [pureState_apply, hψ_eq, PiLp.smul_apply, smul_eq_mul, star_mul']
    calc c * (b h0 : QubitHilbert ι).ofLp i * (star c * star ((b h0 : QubitHilbert ι).ofLp j))
        = (c * star c) * ((b h0 : QubitHilbert ι).ofLp i *
            star ((b h0 : QubitHilbert ι).ofLp j)) := by ring
      _ = (b h0 : QubitHilbert ι).ofLp i * star ((b h0 : QubitHilbert ι).ofLp j) := by
          rw [hcc, one_mul]
  refine ⟨hps_eq.trans hmix.symm, fun P hP ↦ ?_⟩
  rw [← stateExpect_pureState, hps_eq, ← hmix]
  have hnot : P ∉ closureUnderInference gen.generatorSet := by
    rw [hgen]
    intro hcl
    exact hP.2 ((isClosedUnderInferenceWithin_iff.mp hclosed).2 P hP.1 hcl)
  exact stateExpect_contextualMixedState_of_notMem st hnot

/-- The minimum energy of `H` over unit pure states in `contextualSubspace st` (the CS-VQE energy
for noncontextual state `st`, `main.tex:162`, `main.tex:192`). -/
noncomputable def contextualSubspaceEnergy (H : PauliHamiltonian ι) : ℝ :=
  sInf { E : ℝ | ∃ ψ ∈ contextualSubspace st, ‖ψ‖ = 1 ∧ E = pureExpect H.toMatrix ψ }

/-- Exact spectral characterization and attainment of `contextualSubspaceEnergy`: it equals the
minimum eigenvalue of `restrictedMatrix st b H.toMatrix` for any orthonormal basis `b` of
`contextualSubspace st`, and is attained by a unit vector in `contextualSubspace st`. -/
theorem contextualSubspaceEnergy_eq_minEigenval (H : PauliHamiltonian ι) {d : ℕ}
    [Nonempty (Fin d)] (b : OrthonormalBasis (Fin d) ℂ (contextualSubspace st)) :
    contextualSubspaceEnergy st H =
      PaperLib.Matrix.IsHermitian.minEigenval (restrictedMatrix_isHermitian st b H.isHermitian) ∧
    ∃ ψ ∈ contextualSubspace st, ‖ψ‖ = 1 ∧
      pureExpect H.toMatrix ψ = contextualSubspaceEnergy st H := by
  let B := restrictedMatrix st b H.toMatrix
  have hB : B.IsHermitian := restrictedMatrix_isHermitian st b H.isHermitian
  obtain ⟨v₀, hv₀_norm, hv₀_eig, _⟩ :=
    PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval (𝕜 := ℂ) hB
  let ψ₀ := liftCoord st b v₀
  have hψ₀_mem : ψ₀ ∈ contextualSubspace st := liftCoord_mem st b v₀
  have hψ₀_norm : ‖ψ₀‖ = 1 := by rw [norm_liftCoord, hv₀_norm]
  have hψ₀_val : pureExpect H.toMatrix ψ₀ = PaperLib.Matrix.IsHermitian.minEigenval hB := by
    rw [pureExpect_liftCoord]
    have h1 : B.toEuclideanLin v₀ = (PaperLib.Matrix.IsHermitian.minEigenval hB : ℂ) • v₀ := by
      simpa [Complex.real_smul] using hv₀_eig
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀_norm]
    simp
  have hlb : ∀ E ∈ { E : ℝ | ∃ ψ ∈ contextualSubspace st, ‖ψ‖ = 1 ∧ E = pureExpect H.toMatrix ψ },
      PaperLib.Matrix.IsHermitian.minEigenval hB ≤ E := by
    rintro E ⟨ψ, hψ_mem, hψ_norm, rfl⟩
    let v : EuclideanSpace ℂ (Fin d) := b.repr ⟨ψ, hψ_mem⟩
    have hlift : liftCoord st b v = ψ := by
      have hrepr := congrArg Subtype.val (b.sum_repr ⟨ψ, hψ_mem⟩)
      simpa [liftCoord, v, Submodule.coe_sum, SetLike.val_smul] using hrepr
    have hv_norm : ‖v‖ = 1 := by rw [← norm_liftCoord st b v, hlift, hψ_norm]
    rw [← hlift, pureExpect_liftCoord]
    have hle := PaperLib.Matrix.IsHermitian.minEigenval_mul_sq_norm_le_re_inner hB v
    rw [hv_norm, one_pow, mul_one] at hle
    exact hle
  have hinf_eq : contextualSubspaceEnergy st H = PaperLib.Matrix.IsHermitian.minEigenval hB := by
    apply le_antisymm
    · exact csInf_le ⟨PaperLib.Matrix.IsHermitian.minEigenval hB, hlb⟩
        ⟨ψ₀, hψ₀_mem, hψ₀_norm, hψ₀_val.symm⟩
    · exact le_csInf ⟨_, ψ₀, hψ₀_mem, hψ₀_norm, rfl⟩ hlb
  exact ⟨hinf_eq, ψ₀, hψ₀_mem, hψ₀_norm, hψ₀_val.trans hinf_eq.symm⟩

/-- Every unit vector in `contextualSubspace st` has energy at least
`contextualSubspaceEnergy st H`. -/
theorem contextualSubspaceEnergy_le (H : PauliHamiltonian ι)
    {ψ : QubitHilbert ι} (hψ_mem : ψ ∈ contextualSubspace st) (hψ_norm : ‖ψ‖ = 1) :
    contextualSubspaceEnergy st H ≤ pureExpect H.toMatrix ψ := by
  refine csInf_le ⟨H.groundEnergy, ?_⟩ ⟨ψ, hψ_mem, hψ_norm, rfl⟩
  rintro E ⟨φ, _, hφ_norm, rfl⟩
  exact H.groundEnergy_le_pureExpect hφ_norm

/-- **Corollary 1.2 (`\label{noncon_variational}`, part 1, `main.tex:184-191`)**: the classical
noncontextual energy estimate `st.objFn H_nc` is variational — it is always an upper bound on the
true ground state energy `H.groundEnergy` of the full Hamiltonian
$H = H_{\mathrm{nc}} + H_{\mathrm{c}}$. -/
theorem noncon_variational_noncontextual {H : PauliHamiltonian ι}
    {S_nc : Finset (UnsignedPauli ι)} (hsub : S_nc ⊆ H.terms)
    (hclosed : IsClosedUnderInferenceWithin (S_nc : Set (UnsignedPauli ι))
      (H.terms : Set (UnsignedPauli ι)))
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet =
      closureUnderInference (S_nc : Set (UnsignedPauli ι)))
    (st : NoncontextualState gen) :
    H.groundEnergy ≤ st.objFn (H.restrictTerms S_nc) := by
  obtain ⟨ρ, hρ_dm, hρ_nc, hρ_c⟩ := null_exp_thm hclosed gen hgen st
  have hexpH : stateExpect H.toMatrix ρ = st.objFn (H.restrictTerms S_nc) := by
    rw [H.toMatrix_decomp hsub, stateExpect_add]
    have h1 : stateExpect (H.restrictTerms S_nc).toMatrix ρ = st.objFn (H.restrictTerms S_nc) := by
      rw [PauliHamiltonian.stateExpect_toMatrix, st.objFn_eq_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [PauliHamiltonian.terms_restrictTerms] at hP
      rw [hρ_nc P hP]
    have h2 : stateExpect (H.restrictTerms (H.terms \ S_nc)).toMatrix ρ = 0 := by
      rw [PauliHamiltonian.stateExpect_toMatrix]
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      rw [PauliHamiltonian.terms_restrictTerms] at hP
      have hP' : P ∈ (H.terms : Set (UnsignedPauli ι)) \ (S_nc : Set (UnsignedPauli ι)) := by
        simpa using hP
      rw [hρ_c P hP', mul_zero]
    rw [h1, h2, add_zero]
  rw [← hexpH]
  exact H.groundEnergy_le_stateExpect hρ_dm

/-- **Corollary 1.2 (`\label{noncon_variational}`, part 2, `main.tex:187-193`)**: including the
quantum correction (minimizing `H` over `contextualSubspace st`) remains variational and can only
improve upon (never worsen) the noncontextual estimate:
`H.groundEnergy ≤ contextualSubspaceEnergy st H ≤ st.objFn H_nc`, attained by a consistent unit
pure state whose energy splits as `st.objFn H_nc + pureExpect H_c.toMatrix ψ`. -/
theorem noncon_variational_contextual_subspace {H : PauliHamiltonian ι}
    {S_nc : Finset (UnsignedPauli ι)} (hsub : S_nc ⊆ H.terms)
    (hclosed : IsClosedUnderInferenceWithin (S_nc : Set (UnsignedPauli ι))
      (H.terms : Set (UnsignedPauli ι)))
    (gen : NoncontextualGenerators ι)
    (hgen : closureUnderInference gen.generatorSet =
      closureUnderInference (S_nc : Set (UnsignedPauli ι)))
    (st : NoncontextualState gen) :
    H.groundEnergy ≤ contextualSubspaceEnergy st H ∧
    contextualSubspaceEnergy st H ≤ st.objFn (H.restrictTerms S_nc) ∧
    (∃ ψ ∈ contextualSubspace st, ‖ψ‖ = 1 ∧
      pureExpect H.toMatrix ψ = contextualSubspaceEnergy st H) ∧
    (∀ ψ ∈ contextualSubspace st, ‖ψ‖ = 1 →
      pureExpect H.toMatrix ψ =
        st.objFn (H.restrictTerms S_nc) +
          pureExpect (H.restrictTerms (H.terms \ S_nc)).toMatrix ψ) := by
  let b := stdOrthonormalBasis ℂ (contextualSubspace st)
  have hd : 0 < Module.finrank ℂ (contextualSubspace st) := finrank_contextualSubspace_pos st
  have : Nonempty (Fin (Module.finrank ℂ (contextualSubspace st))) := ⟨⟨0, hd⟩⟩
  obtain ⟨heq_min, ψ₀, hψ₀_mem, hψ₀_norm, hψ₀_val⟩ :=
    contextualSubspaceEnergy_eq_minEigenval st H b
  have hlower : H.groundEnergy ≤ contextualSubspaceEnergy st H := by
    rw [← hψ₀_val]
    exact H.groundEnergy_le_pureExpect hψ₀_norm
  have hupper : contextualSubspaceEnergy st H ≤ st.objFn (H.restrictTerms S_nc) := by
    let B := restrictedMatrix st b H.toMatrix
    have hB : B.IsHermitian := restrictedMatrix_isHermitian st b H.isHermitian
    have hsum_le :
        (Module.finrank ℂ (contextualSubspace st) : ℝ) *
          PaperLib.Matrix.IsHermitian.minEigenval hB ≤
        ∑ k : Fin (Module.finrank ℂ (contextualSubspace st)), hB.eigenvalues k := by
      calc (Module.finrank ℂ (contextualSubspace st) : ℝ) *
              PaperLib.Matrix.IsHermitian.minEigenval hB
          = ∑ _k : Fin (Module.finrank ℂ (contextualSubspace st)),
              PaperLib.Matrix.IsHermitian.minEigenval hB := by simp
        _ ≤ ∑ k : Fin (Module.finrank ℂ (contextualSubspace st)), hB.eigenvalues k :=
            Finset.sum_le_sum fun k _ ↦
              PaperLib.Matrix.IsHermitian.minEigenval_le_eigenvalues hB k
    have hsum_eq : ∑ k : Fin (Module.finrank ℂ (contextualSubspace st)), hB.eigenvalues k =
        (contextualProj st * H.toMatrix).trace.re := by
      have h1 := congrArg Complex.re hB.trace_eq_sum_eigenvalues
      rw [trace_restrictedMatrix st b H.toMatrix, Complex.re_sum] at h1
      simpa using h1.symm
    have hmix_eq : stateExpect H.toMatrix (contextualMixedState st) =
        st.objFn (H.restrictTerms S_nc) := by
      rw [H.toMatrix_decomp hsub, stateExpect_add]
      have h1 : stateExpect (H.restrictTerms S_nc).toMatrix (contextualMixedState st) =
          st.objFn (H.restrictTerms S_nc) := by
        refine stateExpect_hamiltonian_of_consistent st ?_
          (isConsistentDensityMatrix_contextualMixedState st)
        intro P hP
        rw [Finset.mem_coe, PauliHamiltonian.terms_restrictTerms] at hP
        exact hgen ▸ subset_closureUnderInference (S_nc : Set (UnsignedPauli ι)) hP
      have h2 : stateExpect (H.restrictTerms (H.terms \ S_nc)).toMatrix
          (contextualMixedState st) = 0 := by
        rw [PauliHamiltonian.stateExpect_toMatrix]
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        rw [PauliHamiltonian.terms_restrictTerms] at hP
        have hP' : P ∈ (H.terms : Set (UnsignedPauli ι)) \ (S_nc : Set (UnsignedPauli ι)) := by
          simpa using hP
        have hnot : P ∉ closureUnderInference gen.generatorSet := by
          rw [hgen]
          intro hcl
          exact hP'.2 ((isClosedUnderInferenceWithin_iff.mp hclosed).2 P hP'.1 hcl)
        rw [stateExpect_contextualMixedState_of_notMem st hnot, mul_zero]
      rw [h1, h2, add_zero]
    have htr_re : (contextualProj st).trace.re =
        (Module.finrank ℂ (contextualSubspace st) : ℝ) := by
      rw [trace_contextualProj, finrank_contextualSubspace]
      split_ifs <;> norm_cast
    have htr_eq : (contextualProj st).trace = ((contextualProj st).trace.re : ℂ) := by
      rw [trace_contextualProj]
      split_ifs <;> norm_cast
    have hratio : (contextualProj st * H.toMatrix).trace.re =
        (Module.finrank ℂ (contextualSubspace st) : ℝ) *
          stateExpect H.toMatrix (contextualMixedState st) := by
      rw [stateExpect_eq_re_trace, contextualMixedState, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, htr_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul, htr_re]
      have hd_ne : (Module.finrank ℂ (contextualSubspace st) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hd_ne]
    rw [heq_min]
    have hd_pos : (0 : ℝ) < (Module.finrank ℂ (contextualSubspace st) : ℝ) :=
      Nat.cast_pos.mpr hd
    rw [hsum_eq, hratio, hmix_eq] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hd_pos
  refine ⟨hlower, hupper, ⟨ψ₀, hψ₀_mem, hψ₀_norm, hψ₀_val⟩, fun ψ hψ_mem hψ_norm ↦ ?_⟩
  rw [H.toMatrix_decomp hsub, pureExpect_add]
  congr 1
  have hcons := (isConsistentPureState_iff_mem_contextualSubspace st hψ_norm).mpr hψ_mem
  refine pureExpect_hamiltonian_of_consistent st ?_ hcons
  intro P hP
  rw [Finset.mem_coe, PauliHamiltonian.terms_restrictTerms] at hP
  exact hgen ▸ subset_closureUnderInference (S_nc : Set (UnsignedPauli ι)) hP

end ContextualProjector

end Papers.arxiv_2011_10027
