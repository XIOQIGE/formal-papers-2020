module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard 't Hooft, "Fast Vacuum Fluctuations
   and the Emergence of Quantum Mechanics", arXiv:2010.02019 (v2),
   https://arxiv.org/abs/2010.02019, DOI: https://doi.org/10.1007/s10701-021-00464-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2010_02019.SlowEffectiveHam

import Mathlib.Tactic.FinCases

/-!
# Fast-Energy Gap, Qubit Conjugation, Exact Hermitian Pauli Span, and Rational-Lattice Bounds

Formalization of the finite-dimensional spectral, algebraic, and rational-lattice properties from
Sections 2, 3, 5, and Appendix A of
Gerard 't Hooft, "Fast Vacuum Fluctuations and the Emergence of Quantum Mechanics"
(arXiv:2010.02019v2).

## Main contents

1. **Fast-variable energy rationality, excitation gap, and ground-state maximal overlap**:
   rational multiples of $2\pi$ for `fastEnergy`, explicit excitation gap $2\pi / L_{\max}$,
   and maximal overlap of the uniform ground state with normalized states.
2. **Ontological qubit permutation count and time-reversal conjugation**: the $4! = 24$
   permutations and $2 \cdot 4! = 48$ distinct orthogonal operations (`card_qubit_perms_and_ops`)
   with time-reversal `qubitConjMat` on `Fin 2 × Fin 2`.
3. **Exact Hermitian Pauli span**: every Hermitian $N \times N$ matrix ($N \ge 2$) lies in the
   real linear span of `pauliEmbed a i j` ($a \in \mathrm{Fin}\,4$, $i < j$), together with
   necessity of $N \ge 2$ and of the identity generator `pauli4 0` for non-zero trace.
4. **Rational-lattice representation and sharp disjoint-trigger entry bound**: every entry of
   `effectiveSlowHam terms` has the $\pi R / (2 L_i L_j)$ rational-lattice form, and under
   `TriggersDisjointOnOverlap` every entry norm is bounded by $\pi / 2$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_02019

open Matrix Complex
open scoped Kronecker Matrix Papers.arxiv_2010_02019

/-! ### Section 1: Fast-Energy Rationality, Excitation Gap, and Ground-State Overlap -/

/-- Every discrete fast-torus energy eigenvalue `fastEnergy L n` is a rational multiple of
$2\pi$. -/
theorem fastEnergy_eq_two_pi_mul_rat {N : ℕ} (L : Fin N → ℕ) (n : FastState L) :
    ∃ q : ℚ, fastEnergy L n = 2 * Real.pi * (q : ℝ) := by
  refine ⟨∑ i : Fin N, ((n i).val : ℚ) / (L i : ℚ), ?_⟩
  rw [fastEnergy_apply, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fastMomentum_apply, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, mul_div_assoc']

/-- Every nonzero fast momentum mode has energy at least $2\pi / L_{\max}$. -/
theorem fastEnergy_gap_of_ne_zero {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {Lmax : ℕ} (hLmax : ∀ i : Fin N, L i ≤ Lmax) {n : FastState L} (hn : n ≠ 0) :
    2 * Real.pi / (Lmax : ℝ) ≤ fastEnergy L n := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, n i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hn (funext hall)
  have hval : 1 ≤ (n i₀).val := Nat.pos_of_ne_zero fun h0 => hi₀ ((ZMod.val_eq_zero _).mp h0)
  have hLi_pos : (0 : ℝ) < (L i₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (L i₀)))
  have hLmax_le : (L i₀ : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr (hLmax i₀)
  have hmom : 2 * Real.pi / (Lmax : ℝ) ≤ fastMomentum L n i₀ := by
    rw [fastMomentum_apply]
    calc
      2 * Real.pi / (Lmax : ℝ) ≤ 2 * Real.pi / (L i₀ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hLi_pos hLmax_le
      _ = 2 * Real.pi * (1 : ℝ) / (L i₀ : ℝ) := by rw [mul_one]
      _ ≤ 2 * Real.pi * ((n i₀).val : ℝ) / (L i₀ : ℝ) := by
        gcongr; exact_mod_cast hval
  rw [fastEnergy_apply]
  exact hmom.trans (Finset.single_le_sum (fun i _ => fastMomentum_nonneg L n i)
    (Finset.mem_univ i₀))

/-- The fast zero-energy ground state achieves the maximal overlap $1$ among all unit-norm fast
wave functions (Appendix A). -/
theorem groundState_maximal_overlap {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {ψ : FastState L → ℂ} (hψ : ∑ x : FastState L, ‖ψ x‖ ^ 2 = 1) :
    ‖∑ x : FastState L, star (fastGroundState L x) * ψ x‖ ≤ 1 ∧
      ∑ x : FastState L, star (fastGroundState L x) * fastGroundState L x = 1 := by
  refine ⟨?_, ?_⟩
  · have htri : ‖∑ x : FastState L, star (fastGroundState L x) * ψ x‖ ≤
        ∑ x : FastState L, ‖fastGroundState L x‖ * ‖ψ x‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    have hcs : (∑ x : FastState L, ‖fastGroundState L x‖ * ‖ψ x‖) ^ 2 ≤ 1 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (FastState L))
        (fun x => ‖fastGroundState L x‖) (fun x => ‖ψ x‖)
      rwa [fastGroundState_norm_sq_sum, hψ, mul_one] at h
    nlinarith [norm_nonneg (∑ x : FastState L, star (fastGroundState L x) * ψ x), htri, hcs]
  · calc
      ∑ x : FastState L, star (fastGroundState L x) * fastGroundState L x =
          ∑ x : FastState L, ((‖fastGroundState L x‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      _ = 1 := by
        rw [← Complex.ofReal_sum, fastGroundState_norm_sq_sum, Complex.ofReal_one]

/-! ### Section 2: Ontological Qubit Operations and Time-Reversal Conjugation -/

/-- Real $4 \times 4$ time-reversal (complex-conjugation) matrix flipping only $|\mathrm{Im}\rangle$
on the ontological qubit basis `(spin, cbit)`. -/
def qubitConjMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ !![1, 0; 0, -1]

/-- Definitional expansion of `qubitConjMat`. -/
theorem qubitConjMat_def :
    qubitConjMat = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ !![1, 0; 0, -1] := by rfl

/-- `qubitConjMat` squares to the identity. -/
@[simp] theorem qubitConjMat_sq : qubitConjMat * qubitConjMat = 1 := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [qubitConjMat_def, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `qubitConjMat` implements complex conjugation on `realifyVec`. -/
theorem qubitConjMat_mulVec_realifyVec (v : Fin 2 → ℂ) :
    qubitConjMat *ᵥ realifyVec v = realifyVec (star v) := by
  ext ⟨s, c⟩
  fin_cases s <;> fin_cases c <;>
    simp [qubitConjMat_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- There are $4! = 24$ permutations of the four ontological qubit states and $2 \cdot 4! = 48$
distinct real orthogonal operations generated by permutations and time reversal `qubitConjMat`. -/
theorem card_qubit_perms_and_ops :
    Fintype.card (Equiv.Perm (Fin 2 × Fin 2)) = 24 ∧
      Fintype.card (Bool × Equiv.Perm (Fin 2 × Fin 2)) = 48 ∧
      Function.Injective (fun p : Bool × Equiv.Perm (Fin 2 × Fin 2) =>
        (if p.1 then qubitConjMat else 1) * p.2.permMatrix ℝ) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ h
  have hneg : ∀ σ : Equiv.Perm (Fin 2 × Fin 2),
      (qubitConjMat * σ.permMatrix ℝ) (0, 1) (σ (0, 1)) = -1 := fun σ => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0, 1)]
    · have h01 : qubitConjMat (0, 1) (0, 1) = -1 := by
        simp [qubitConjMat_def, Matrix.kroneckerMap_apply]
      have hp : σ.permMatrix ℝ (0, 1) (σ (0, 1)) = 1 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      rw [h01, hp]; ring
    · intro k _ hk
      have hq : qubitConjMat (0, 1) k = 0 := by
        rcases k with ⟨s, c⟩
        fin_cases s <;> fin_cases c
        · simp [qubitConjMat_def, Matrix.kroneckerMap_apply]
        · exact absurd rfl hk
        · simp [qubitConjMat_def, Matrix.kroneckerMap_apply]
        · simp [qubitConjMat_def, Matrix.kroneckerMap_apply]
      rw [hq, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hpos : ∀ (σ : Equiv.Perm (Fin 2 × Fin 2)) (c : Fin 2 × Fin 2),
      0 ≤ (σ.permMatrix ℝ) (0, 1) c := fun σ c => by
    by_cases h : c = σ (0, 1)
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm h]
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · have h1 := congr_arg
        (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => M (0, 1) (σ₂ (0, 1))) h
      dsimp only at h1
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hneg σ₂] at h1
      linarith [hpos σ₁ (σ₂ (0, 1))]
    · have h1 := congr_arg
        (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => M (0, 1) (σ₁ (0, 1))) h
      dsimp only at h1
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hneg σ₁] at h1
      linarith [hpos σ₂ (σ₁ (0, 1))]
    · rfl
  subst hb
  have hperm : σ₁.permMatrix ℝ = σ₂.permMatrix ℝ := by
    cases b₁
    · simpa using h
    · have := congr_arg (fun M => qubitConjMat * M) h
      simpa [← Matrix.mul_assoc, qubitConjMat_sq] using this
  have hσ : σ₁ = σ₂ := Equiv.Perm.ext fun x => by
    have h1 : (σ₁.permMatrix ℝ) x (σ₁ x) = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have h2 : (σ₂.permMatrix ℝ) x (σ₁ x) = 1 := by rw [← hperm]; exact h1
    by_contra hne
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hne] at h2
  exact Prod.ext rfl hσ

/-! ### Section 3: Exact Hermitian Pauli Span and Necessity of $N \ge 2$ and $I_{ij}$ -/

/-- When $N \le 1$, no pairs $i < j$ exist in `Fin N`, so `SwitchTerm L` is empty. -/
theorem switchTerm_isEmpty_of_le_one {N : ℕ} (hN : N ≤ 1) (L : Fin N → ℕ) :
    IsEmpty (SwitchTerm L) :=
  ⟨fun t => by
    have hi := t.i.isLt
    have hj := t.j.isLt
    have hij : t.i.val < t.j.val := t.hij
    omega⟩

/-- When $N \le 1$, every effective slow Hamiltonian vanishes identically. -/
theorem effectiveSlowHam_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) {L : Fin N → ℕ}
    (terms : List (SwitchTerm L)) : effectiveSlowHam terms = 0 := by
  have hne := switchTerm_isEmpty_of_le_one hN L
  cases terms with
  | nil => exact effectiveSlowHam_nil
  | cons t _ => exact (hne.false t).elim

/-- Trace of the two-state embedded Pauli operator `pauliEmbed a i j hij`. -/
theorem trace_pauliEmbed {N : ℕ} (a : Fin 4) {i j : Fin N} (hij : i ≠ j) :
    Matrix.trace (pauliEmbed a i j hij) = if a = 0 then 2 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsum : ∑ k : Fin N, pauliEmbed a i j hij k k =
      pauliEmbed a i j hij i i + pauliEmbed a i j hij j j := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
    · rw [Finset.sum_pair hij]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact pauliEmbed_apply_other a i j hij (Or.inl hk)
  rw [hsum, pauliEmbed_apply_ii, pauliEmbed_apply_jj]
  fin_cases a <;> simp [pauli4_zero, pauli4_one, pauli4_two, pauli4_three]
  norm_num

/-- Every effective slow Hamiltonian built solely from traceless Pauli switches ($\sigma_1,
\sigma_2, \sigma_3$) has trace zero, showing why `pauli4 0` ($I$) is needed on the diagonal. -/
theorem trace_effectiveSlowHam_eq_zero_of_no_id {N : ℕ} {L : Fin N → ℕ}
    (terms : List (SwitchTerm L)) (hno : ∀ t ∈ terms, t.pauliIdx ≠ 0) :
    Matrix.trace (effectiveSlowHam terms) = 0 := by
  induction terms with
  | nil => simp [effectiveSlowHam_nil]
  | cons t ts ih =>
    have ht : t.pauliIdx ≠ 0 := hno t List.mem_cons_self
    have hts : Matrix.trace (effectiveSlowHam ts) = 0 :=
      ih fun s hs => hno s (List.mem_cons_of_mem t hs)
    rw [effectiveSlowHam_cons, Matrix.trace_add, hts, add_zero, effectiveSlowTerm_def,
      Matrix.trace_smul, SwitchTerm.slowOp_def, trace_pauliEmbed t.pauliIdx t.hij.ne,
      ite_eq_right_iff.mpr fun h => (ht h).elim, smul_zero]

/-- Explicit real expansion coefficients of an $N \times N$ Hermitian matrix in the embedded Pauli
basis `pauliEmbed a i j` ($i < j$, $a \in \mathrm{Fin}\,4$). -/
noncomputable def pauliEmbedCoeff {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin 4) (i j : Fin N) : ℝ :=
  match a with
  | ⟨0, _⟩ =>
      if i.val = 0 ∧ j.val = 1 then ((H i i).re + (H j j).re) / 2
      else if i.val = 0 ∧ 1 < j.val then (H j j).re / 2
      else 0
  | ⟨1, _⟩ => (H i j).re
  | ⟨2, _⟩ => -(H i j).im
  | ⟨3, _⟩ =>
      if i.val = 0 ∧ j.val = 1 then ((H i i).re - (H j j).re) / 2
      else if i.val = 0 ∧ 1 < j.val then -(H j j).re / 2
      else 0

/-- Definitional expansion of `pauliEmbedCoeff`. -/
theorem pauliEmbedCoeff_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : Fin 4) (i j : Fin N) :
    pauliEmbedCoeff H a i j =
      match a with
      | ⟨0, _⟩ =>
          if i.val = 0 ∧ j.val = 1 then ((H i i).re + (H j j).re) / 2
          else if i.val = 0 ∧ 1 < j.val then (H j j).re / 2
          else 0
      | ⟨1, _⟩ => (H i j).re
      | ⟨2, _⟩ => -(H i j).im
      | ⟨3, _⟩ =>
          if i.val = 0 ∧ j.val = 1 then ((H i i).re - (H j j).re) / 2
          else if i.val = 0 ∧ 1 < j.val then -(H j j).re / 2
          else 0 := by rfl

@[simp] theorem pauliEmbedCoeff_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    pauliEmbedCoeff H 0 i j =
      if i.val = 0 ∧ j.val = 1 then ((H i i).re + (H j j).re) / 2
      else if i.val = 0 ∧ 1 < j.val then (H j j).re / 2
      else 0 := by rfl

@[simp] theorem pauliEmbedCoeff_one {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    pauliEmbedCoeff H 1 i j = (H i j).re := by rfl

@[simp] theorem pauliEmbedCoeff_two {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    pauliEmbedCoeff H 2 i j = -(H i j).im := by rfl

@[simp] theorem pauliEmbedCoeff_three {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    pauliEmbedCoeff H 3 i j =
      if i.val = 0 ∧ j.val = 1 then ((H i i).re - (H j j).re) / 2
      else if i.val = 0 ∧ 1 < j.val then -(H j j).re / 2
      else 0 := by rfl

private lemma sum_pauliEmbed_apply {N : ℕ} (c : Fin 4 → ℝ) {i j : Fin N} (hij : i ≠ j)
    (r s : Fin N) :
    (∑ a : Fin 4, (c a : ℂ) • pauliEmbed a i j hij) r s =
      if r = i ∧ s = i then ((c 0 + c 3 : ℝ) : ℂ)
      else if r = j ∧ s = j then ((c 0 - c 3 : ℝ) : ℂ)
      else if r = i ∧ s = j then ((c 1 : ℝ) : ℂ) - Complex.I * ((c 2 : ℝ) : ℂ)
      else if r = j ∧ s = i then ((c 1 : ℝ) : ℂ) + Complex.I * ((c 2 : ℝ) : ℂ)
      else 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  rcases eq_or_ne r i with rfl | hri
  · rcases eq_or_ne s r with rfl | hsr
    · simp
    · rcases eq_or_ne s j with rfl | hsj
      · simp [hij, hij.symm]; ring
      · simp [pauliEmbed_apply_other _ r j hij (Or.inr ⟨hsr, hsj⟩), hsr, hsj]
  · rcases eq_or_ne r j with rfl | hrj
    · rcases eq_or_ne s i with rfl | hsi
      · simp [hij, hij.symm]; ring
      · rcases eq_or_ne s r with rfl | hsr
        · simp [hij.symm]; ring
        · simp [pauliEmbed_apply_other _ i r hij (Or.inr ⟨hsi, hsr⟩), hsi, hsr]
    · simp [pauliEmbed_apply_other _ i j hij (Or.inl ⟨hri, hrj⟩), hri, hrj]

/-- Exact Hermitian Pauli span (Section 5): every $N \times N$ Hermitian matrix
($N \ge 2$) is a real linear combination of `pauliEmbed a i j` ($i < j$, $a \in \mathrm{Fin}\,4$).
-/
theorem isHermitian_eq_sum_pauliEmbed {N : ℕ} (hN : 2 ≤ N)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    H = ∑ i : Fin N, ∑ j : Fin N,
      if hij : i < j then
        ∑ a : Fin 4, (pauliEmbedCoeff H a i j : ℂ) • pauliEmbed a i j hij.ne
      else 0 := by
  ext r s
  simp only [Matrix.sum_apply]
  have hterm : ∀ i j : Fin N, (if hij : i < j then
      ∑ a : Fin 4, (pauliEmbedCoeff H a i j : ℂ) • pauliEmbed a i j hij.ne else 0) r s =
      if hij : i < j then
        if r = i ∧ s = i then ((pauliEmbedCoeff H 0 i j + pauliEmbedCoeff H 3 i j : ℝ) : ℂ)
        else if r = j ∧ s = j then
          ((pauliEmbedCoeff H 0 i j - pauliEmbedCoeff H 3 i j : ℝ) : ℂ)
        else if r = i ∧ s = j then H i j
        else if r = j ∧ s = i then star (H i j)
        else 0
      else 0 := fun i j => by
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte]
      rw [sum_pauliEmbed_apply _ hij.ne r s]
      simp only [pauliEmbedCoeff_one, pauliEmbedCoeff_two]
      have h12 : ((H i j).re : ℂ) - Complex.I * ((-(H i j).im : ℝ) : ℂ) = H i j := by
        apply Complex.ext <;> simp
      have h21 : ((H i j).re : ℂ) + Complex.I * ((-(H i j).im : ℝ) : ℂ) = star (H i j) := by
        apply Complex.ext <;> simp
      rw [h12, h21]
    · simp [hij]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
    · simp only [hrs, ↓reduceDIte, hrs.ne, hrs.ne.symm, and_self, and_false, false_and,
        ↓reduceIte]
    · intro j _ hjs
      by_cases hj : r < j
      · simp only [hj, ↓reduceDIte, hrs.ne.symm, and_false, hjs.symm, ↓reduceIte]
      · simp only [hj, ↓reduceDIte]
    · intro hm; exact (hm (Finset.mem_univ s)).elim
    · intro i _ hir; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j
      · have hnj : ¬(r = j ∧ s = j) := fun ⟨h1, h2⟩ => hrs.ne (h1.trans h2.symm)
        have hji : ¬(r = j ∧ s = i) := fun ⟨h1, h2⟩ => hij.not_gt (h2 ▸ h1 ▸ hrs)
        simp only [hij, ↓reduceDIte, hir.symm, false_and, hnj, hji, ↓reduceIte]
      · simp only [hij, ↓reduceDIte]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · have hre : H r r = ((H r r).re : ℂ) := by
      have him : (H r r).im = 0 := by
        have hself : star (H r r) = H r r := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq r) r
        have him' := congr_arg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at him'
        linarith
      exact Complex.ext rfl (by simpa using him)
    rw [hre]
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr zero_lt_one
    have hdiag0 : ∀ j : Fin N, i0 < j →
        pauliEmbedCoeff H 0 i0 j + pauliEmbedCoeff H 3 i0 j =
          if j = i1 then (H i0 i0).re else 0 := fun j hj => by
      by_cases hj1 : j = i1
      · subst hj1
        simp only [i0, i1, pauliEmbedCoeff_zero, pauliEmbedCoeff_three, and_self, ↓reduceIte]
        ring
      · have hj1' : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        have hjgt : 1 < j.val := by
          have : 0 < j.val := hj
          omega
        simp only [i0, pauliEmbedCoeff_zero, pauliEmbedCoeff_three, true_and,
          hj1, hj1', hjgt, ↓reduceIte, neg_div, add_neg_cancel]
    have hdiagj : ∀ j : Fin N, i0 < j →
        pauliEmbedCoeff H 0 i0 j - pauliEmbedCoeff H 3 i0 j = (H j j).re := fun j hj => by
      by_cases hj1 : j = i1
      · subst hj1
        simp only [i0, i1, pauliEmbedCoeff_zero, pauliEmbedCoeff_three, and_self, ↓reduceIte]
        ring
      · have hj1' : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        have hjgt : 1 < j.val := by
          have : 0 < j.val := hj
          omega
        simp only [i0, pauliEmbedCoeff_zero, pauliEmbedCoeff_three, true_and,
          hj1', hjgt, ↓reduceIte]
        ring
    have hvanish : ∀ i j : Fin N, i ≠ i0 → i < j →
        (if r = i ∧ r = i then ((pauliEmbedCoeff H 0 i j + pauliEmbedCoeff H 3 i j : ℝ) : ℂ)
        else if r = j ∧ r = j then
          ((pauliEmbedCoeff H 0 i j - pauliEmbedCoeff H 3 i j : ℝ) : ℂ)
        else if r = i ∧ r = j then H i j
        else if r = j ∧ r = i then star (H i j)
        else 0) = 0 := fun i j hi0 hij => by
      have hval0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have h0 : pauliEmbedCoeff H 0 i j = 0 := by simp [hval0]
      have h3 : pauliEmbedCoeff H 3 i j = 0 := by simp [hval0]
      have h12 : ¬(r = i ∧ r = j) := fun ⟨h1, h2⟩ => hij.ne (h1.symm.trans h2)
      have h21 : ¬(r = j ∧ r = i) := fun ⟨h1, h2⟩ => hij.ne (h2.symm.trans h1)
      simp [h0, h3, h12, h21]
    rw [Finset.sum_eq_single i0]
    · rcases eq_or_ne r i0 with rfl | hr0
      · rw [Finset.sum_eq_single i1]
        · simp only [hi01, ↓reduceDIte, and_self, ↓reduceIte, hdiag0 i1 hi01]
        · intro j _ hj1
          by_cases hj : i0 < j
          · simp only [hj, ↓reduceDIte, and_self, ↓reduceIte, hdiag0 j hj, hj1,
              Complex.ofReal_zero]
          · simp only [hj, ↓reduceDIte]
        · intro hm; exact (hm (Finset.mem_univ i1)).elim
      · have hrpos : i0 < r := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
        rw [Finset.sum_eq_single r]
        · simp only [hrpos, ↓reduceDIte, hr0, and_self, ↓reduceIte, hdiagj r hrpos]
        · intro j _ hjr
          by_cases hj : i0 < j
          · simp only [hj, ↓reduceDIte, hr0, hjr.symm, and_false, ↓reduceIte]
          · simp only [hj, ↓reduceDIte]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
    · intro i _ hi0; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceDIte]; exact hvanish i j hi0 hij
      · simp only [hij, ↓reduceDIte]
    · intro hm; exact (hm (Finset.mem_univ i0)).elim
  · have hstar : H r s = star (H s r) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hH.eq r) s).symm
    rw [hstar, Finset.sum_eq_single s, Finset.sum_eq_single r]
    · simp only [hsr, ↓reduceDIte, hsr.ne.symm, hsr.ne, and_self, and_false, false_and,
        ↓reduceIte]
    · intro j _ hjr
      by_cases hj : s < j
      · simp only [hj, ↓reduceDIte, hsr.ne.symm, false_and, hjr.symm, ↓reduceIte]
      · simp only [hj, ↓reduceDIte]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
    · intro i _ his; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j
      · have hnj : ¬(r = j ∧ s = j) := fun ⟨h1, h2⟩ => hsr.ne.symm (h1.trans h2.symm)
        have hij' : ¬(r = i ∧ s = j) := fun ⟨h1, h2⟩ => hij.not_gt (h2 ▸ h1 ▸ hsr)
        simp only [hij, ↓reduceDIte, his.symm, and_false, hnj, hij', ↓reduceIte]
      · simp only [hij, ↓reduceDIte]
    · intro hm; exact (hm (Finset.mem_univ s)).elim

/-- Coefficient $\ell^1$ bound on each pair $(i, j)$ in terms of entry-wise norm bound $B$. -/
theorem pauliEmbedCoeff_sum_abs_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) {B : ℝ}
    (hB : ∀ r c : Fin N, ‖H r c‖ ≤ B) (i j : Fin N) :
    ∑ a : Fin 4, |pauliEmbedCoeff H a i j| ≤ 4 * B := by
  have hre : ∀ r c : Fin N, |(H r c).re| ≤ B := fun r c =>
    (Complex.abs_re_le_norm (H r c)).trans (hB r c)
  have him : ∀ r c : Fin N, |(H r c).im| ≤ B := fun r c =>
    (Complex.abs_im_le_norm (H r c)).trans (hB r c)
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, pauliEmbedCoeff_zero, pauliEmbedCoeff_one, pauliEmbedCoeff_two,
    pauliEmbedCoeff_three, abs_neg]
  have h1 := hre i j
  have h2 := him i j
  have hii := hre i i
  have hjj := hre j j
  have hB0 : 0 ≤ B := (norm_nonneg (H i j)).trans (hB i j)
  split_ifs
  · have ha : |((H i i).re + (H j j).re) / 2| ≤ B := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_add_le (H i i).re (H j j).re]
    have hb : |((H i i).re - (H j j).re) / 2| ≤ B := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_sub (H i i).re (H j j).re]
    linarith
  · have h03 : |(H j j).re / 2| + |-(H j j).re / 2| ≤ 2 * B := by
      rw [neg_div, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    linarith
  · simp only [abs_zero, add_zero, zero_add]
    linarith

/-- Strict coefficient $\ell^1$ bound when every entry of $H$ has norm strictly less than $B$. -/
theorem pauliEmbedCoeff_sum_abs_lt {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) {B : ℝ}
    (hB : ∀ r c : Fin N, ‖H r c‖ < B) (i j : Fin N) :
    ∑ a : Fin 4, |pauliEmbedCoeff H a i j| < 4 * B := by
  have hre : ∀ r c : Fin N, |(H r c).re| < B := fun r c =>
    (Complex.abs_re_le_norm (H r c)).trans_lt (hB r c)
  have him : ∀ r c : Fin N, |(H r c).im| < B := fun r c =>
    (Complex.abs_im_le_norm (H r c)).trans_lt (hB r c)
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, pauliEmbedCoeff_zero, pauliEmbedCoeff_one, pauliEmbedCoeff_two,
    pauliEmbedCoeff_three, abs_neg]
  have h1 := hre i j
  have h2 := him i j
  have hii := hre i i
  have hjj := hre j j
  have hB0 : 0 < B := (norm_nonneg (H i j)).trans_lt (hB i j)
  split_ifs
  · have ha : |((H i i).re + (H j j).re) / 2| < B := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_add_le (H i i).re (H j j).re]
    have hb : |((H i i).re - (H j j).re) / 2| < B := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_sub (H i i).re (H j j).re]
    linarith
  · have h03 : |(H j j).re / 2| + |-(H j j).re / 2| < 2 * B := by
      rw [neg_div, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    linarith
  · simp only [abs_zero, add_zero, zero_add]
    linarith

/-! ### Section 4: Rational-Lattice Form and Sharp Disjoint-Trigger Entry Bound -/

/-- Net signed integer count $R_{a, i, j} \in \mathbb{Z}$ of switch terms in `terms` with Pauli
index `a` and pair `(i, j)`. -/
def termIntCount {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (a : Fin 4) (i j : Fin N) : ℤ :=
  (terms.map fun t =>
    if t.pauliIdx = a ∧ t.i = i ∧ t.j = j then (if t.sign then (1 : ℤ) else -1) else 0).sum

/-- Definitional expansion of `termIntCount`. -/
theorem termIntCount_def {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L))
    (a : Fin 4) (i j : Fin N) :
    termIntCount terms a i j = (terms.map fun t =>
      if t.pauliIdx = a ∧ t.i = i ∧ t.j = j then (if t.sign then (1 : ℤ) else -1) else 0).sum := by
  rfl

@[simp] theorem termIntCount_nil {N : ℕ} {L : Fin N → ℕ} (a : Fin 4) (i j : Fin N) :
    termIntCount (L := L) [] a i j = 0 := by rfl

@[simp] theorem termIntCount_cons {N : ℕ} {L : Fin N → ℕ} (t : SwitchTerm L)
    (terms : List (SwitchTerm L)) (a : Fin 4) (i j : Fin N) :
    termIntCount (t :: terms) a i j =
      (if t.pauliIdx = a ∧ t.i = i ∧ t.j = j then (if t.sign then (1 : ℤ) else -1) else 0) +
        termIntCount terms a i j := by rfl

/-- Exact Pauli-grouped rational-lattice decomposition of `effectiveSlowHam terms`
(Section 5). -/
theorem effectiveSlowHam_eq_sum_rat {N : ℕ} {L : Fin N → ℕ} (terms : List (SwitchTerm L)) :
    effectiveSlowHam terms = ∑ i : Fin N, ∑ j : Fin N,
      if hij : i < j then
        ∑ a : Fin 4, ((Real.pi * (termIntCount terms a i j : ℝ) /
          (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) • pauliEmbed a i j hij.ne
      else 0 := by
  induction terms with
  | nil => simp [effectiveSlowHam_nil]
  | cons t ts ih =>
    rw [effectiveSlowHam_cons, ih]
    have hsing : effectiveSlowTerm t = ∑ i : Fin N, ∑ j : Fin N,
        if hij : i < j then
          ∑ a : Fin 4, ((Real.pi * (termIntCount [t] a i j : ℝ) /
            (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) • pauliEmbed a i j hij.ne
        else 0 := by
      rw [Finset.sum_eq_single t.i, Finset.sum_eq_single t.j]
      · simp only [t.hij, ↓reduceDIte]
        rw [Finset.sum_eq_single t.pauliIdx]
        · simp only [effectiveSlowTerm_def, SwitchTerm.signReal_def, SwitchTerm.slowOp_def,
            termIntCount_cons, termIntCount_nil, add_zero, eq_self, and_self, ite_true]
          congr 1; cases t.sign <;> simp <;> ring
        · intro a _ hat
          simp [termIntCount_cons, termIntCount_nil, hat.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro j _ hjt; by_cases hij : t.i < j
        · simp only [hij, ↓reduceDIte]
          exact Finset.sum_eq_zero fun a _ => by
            simp [termIntCount_cons, termIntCount_nil, hjt.symm]
        · simp only [hij, ↓reduceDIte]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro i _ hit; refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i < j
        · simp only [hij, ↓reduceDIte]
          exact Finset.sum_eq_zero fun a _ => by
            simp [termIntCount_cons, termIntCount_nil, hit.symm]
        · simp only [hij, ↓reduceDIte]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← add_smul, ← Complex.ofReal_add]
      congr 1
      simp only [termIntCount_cons, termIntCount_nil, add_zero, Int.cast_add]
      congr 1; ring
    · simp only [hij, ↓reduceDIte, add_zero]

/-- Rational-lattice entry formula for every off-diagonal entry ($i < j$) of
`effectiveSlowHam terms` ($\pi R / (2 L_i L_j)$ form). -/
theorem effectiveSlowHam_entry_rational_lattice {N : ℕ} {L : Fin N → ℕ}
    (terms : List (SwitchTerm L)) {i j : Fin N} (hij : i < j) :
    effectiveSlowHam terms i j =
      ((Real.pi * (termIntCount terms 1 i j : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) -
        Complex.I *
          ((Real.pi * (termIntCount terms 2 i j : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [effectiveSlowHam_eq_sum_rat]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [hij, hij.ne, hij.ne.symm, ↓reduceDIte, sum_pauliEmbed_apply _ hij.ne i j,
      and_self, ↓reduceIte, and_false, false_and]
  · intro j' _ hj'j; by_cases hij' : i < j'
    · simp only [hij', ↓reduceDIte]
      rw [sum_pauliEmbed_apply _ hij'.ne i j]
      simp [hij.ne.symm, hij'.ne, hj'j.symm]
    · simp only [hij', ↓reduceDIte, Matrix.zero_apply]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro i' _ hi'i; refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [sum_pauliEmbed_apply _ hij'.ne i j]
      split_ifs with h1 h2 h3 h4
      · exact False.elim (hi'i h1.1.symm)
      · exact False.elim (hij.ne (h2.1.trans h2.2.symm))
      · exact False.elim (hi'i h3.1.symm)
      · exact False.elim (lt_asymm hij' (by rw [← h4.1, ← h4.2]; exact hij))
      · rfl
    · simp only [hij', ↓reduceDIte, Matrix.zero_apply]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Diagonal entries of `effectiveSlowHam terms` are real rational multiples of $\pi$. -/
theorem effectiveSlowHam_diag_rational_lattice {N : ℕ} {L : Fin N → ℕ}
    (terms : List (SwitchTerm L)) (k : Fin N) :
    ∃ q : ℚ, effectiveSlowHam terms k k = ((Real.pi * (q : ℝ) : ℝ) : ℂ) := by
  have hpauli_diag : ∀ (a : Fin 4) (i j : Fin N) (hij : i ≠ j),
      k = i ∨ k = j → ∃ s : ℤ, pauliEmbed a i j hij k k = (s : ℂ) := by
    intro a i j hij hk
    rcases hk with rfl | rfl
    · rw [pauliEmbed_apply_ii]
      rcases a with ⟨a, ha⟩
      match a with
      | 0 => exact ⟨1, by simp [pauli4_zero]⟩
      | 1 => exact ⟨0, by simp [pauli4_one]⟩
      | 2 => exact ⟨0, by simp [pauli4_two]⟩
      | 3 => exact ⟨1, by simp [pauli4_three]⟩
    · rw [pauliEmbed_apply_jj]
      rcases a with ⟨a, ha⟩
      match a with
      | 0 => exact ⟨1, by simp [pauli4_zero]⟩
      | 1 => exact ⟨0, by simp [pauli4_one]⟩
      | 2 => exact ⟨0, by simp [pauli4_two]⟩
      | 3 => exact ⟨-1, by simp [pauli4_three]⟩
  have hreal : ∀ t : SwitchTerm L, ∃ q : ℚ,
      effectiveSlowTerm t k k = ((Real.pi * (q : ℝ) : ℝ) : ℂ) := fun t => by
    rw [effectiveSlowTerm_apply, SwitchTerm.slowOp_def]
    by_cases hk : k = t.i ∨ k = t.j
    · obtain ⟨s, hs⟩ := hpauli_diag t.pauliIdx t.i t.j t.hij.ne hk
      let sgn : ℤ := if t.sign then 1 else -1
      refine ⟨(sgn * s : ℤ) / (2 * ((L t.i * L t.j : ℕ) : ℚ)), ?_⟩
      rw [hs, SwitchTerm.signReal_def]
      cases hsgn : t.sign <;> simp [sgn, hsgn] <;> ring
    · push Not at hk
      refine ⟨0, ?_⟩
      rw [pauliEmbed_apply_other _ _ _ _ (Or.inl hk), mul_zero]
      simp
  induction terms with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    obtain ⟨q₁, hq₁⟩ := hreal t
    obtain ⟨q₂, hq₂⟩ := ih
    refine ⟨q₁ + q₂, ?_⟩
    rw [effectiveSlowHam_cons, Matrix.add_apply, hq₁, hq₂]
    push_cast; ring

private lemma pauli4_norm_le_one (a : Fin 4) (r c : Fin 2) : ‖pauli4 a r c‖ ≤ 1 := by
  fin_cases a <;> fin_cases r <;> fin_cases c <;>
    simp [pauli4_zero, pauli4_one, pauli4_two, pauli4_three]

/-- Every entry of `pauliEmbed a i j hij` has norm at most $1$. -/
theorem pauliEmbed_norm_le_one {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) (r c : Fin N) :
    ‖pauliEmbed a i j hij r c‖ ≤ 1 := by
  rw [pauliEmbed_def]
  simp only [Matrix.of_apply]
  split_ifs
  · exact pauli4_norm_le_one a 0 0
  · exact pauli4_norm_le_one a 0 1
  · exact pauli4_norm_le_one a 1 0
  · exact pauli4_norm_le_one a 1 1
  · norm_num

/-- Sharp entry bound under `TriggersDisjointOnOverlap`: when no two distinct switch terms
sharing a slow index fire simultaneously, every entry of `effectiveSlowHam terms` has norm at
most $\pi / 2$. -/
theorem effectiveSlowHam_entry_norm_le_pi_div_two {N : ℕ} {L : Fin N → ℕ}
    [∀ i, NeZero (L i)] (terms : List (SwitchTerm L))
    (hdisj : TriggersDisjointOnOverlap terms) (r c : Fin N) :
    ‖effectiveSlowHam terms r c‖ ≤ Real.pi / 2 := by
  rw [TriggersDisjointOnOverlap_def] at hdisj
  let hits : Finset (SwitchTerm L) := terms.toFinset.filter (fun t => t.i = r ∨ t.j = r)
  have hsum : effectiveSlowHam terms r c = ∑ t ∈ hits, effectiveSlowTerm t r c := by
    rw [effectiveSlowHam_apply, ← List.sum_toFinset _ hdisj.1]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_).symm
    simp only [Finset.mem_filter, not_and, not_or] at hnot
    have hne : r ≠ t.i ∧ r ≠ t.j := ⟨Ne.symm (hnot ht).1, Ne.symm (hnot ht).2⟩
    rw [effectiveSlowTerm_apply, SwitchTerm.slowOp_def,
      pauliEmbed_apply_other _ _ _ _ (Or.inl hne), mul_zero]
  have hnorm_le : ‖effectiveSlowHam terms r c‖ ≤
      (Real.pi / 2) * ∑ t ∈ hits, ((L t.i * L t.j : ℕ) : ℝ)⁻¹ := by
    rw [hsum, Finset.mul_sum]
    refine (norm_sum_le hits fun t => effectiveSlowTerm t r c).trans ?_
    refine Finset.sum_le_sum fun t _ => ?_
    rw [effectiveSlowTerm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsgn : |t.signReal| = 1 := by
      rcases t.signReal_eq_one_or_neg_one with h | h <;> simp [h]
    have hcoeff : |t.signReal * (Real.pi / 2) / ((L t.i * L t.j : ℕ) : ℝ)| =
        Real.pi / 2 * ((L t.i * L t.j : ℕ) : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, abs_mul, abs_mul, hsgn, one_mul,
        abs_of_pos (div_pos Real.pi_pos two_pos),
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hcoeff]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa [SwitchTerm.slowOp_def] using
        pauliEmbed_norm_le_one t.pauliIdx t.i t.j t.hij.ne r c)
  let fireSet : SwitchTerm L → Finset (FastState L) :=
    fun t => Finset.univ.filter (fun x => x t.i = t.trigI ∧ x t.j = t.trigJ)
  have hdisjSets : Set.Pairwise (hits : Set (SwitchTerm L)) (fun t₁ t₂ =>
      Disjoint (fireSet t₁) (fireSet t₂)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [hits, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at ht₁ ht₂
    simp only [fireSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hsh : t₁.sharesIndex t₂ := by
      rw [SwitchTerm.sharesIndex_def]
      rcases ht₁.2 with h1 | h1 <;> rcases ht₂.2 with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inl (h1.trans h2.symm))
      · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
      · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
    exact hdisj.2 ht₁.1 ht₂.1 hne hsh x
      ⟨(SwitchTerm.fires_def t₁ x).mpr hx₁, (SwitchTerm.fires_def t₂ x).mpr hx₂⟩
  have hcard_sum : ∑ t ∈ hits, (fireSet t).card ≤ fastPeriod L := by
    rw [← Finset.card_biUnion hdisjSets, ← card_fastState L]
    exact Finset.card_le_univ _
  have hinv_sum : ∑ t ∈ hits, ((L t.i * L t.j : ℕ) : ℝ)⁻¹ ≤ 1 := by
    have hdiv : ∀ t ∈ hits, ((L t.i * L t.j : ℕ) : ℝ)⁻¹ =
        ((fireSet t).card : ℝ) / (fastPeriod L : ℝ) := fun t _ =>
      (card_pairTrigger_locus_div L t.hij.ne t.trigI t.trigJ).symm
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div]
    rw [div_le_one (Nat.cast_pos.mpr (fastPeriod_pos L))]
    exact_mod_cast hcard_sum
  exact hnorm_le.trans (mul_le_of_le_one_right (by positivity) hinv_sum)

end Papers.arxiv_2010_02019
