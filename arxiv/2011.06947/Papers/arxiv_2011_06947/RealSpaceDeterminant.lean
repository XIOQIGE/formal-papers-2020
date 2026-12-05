module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek M. Vyas, Dibyendu Roy, "Topological
   aspects of periodically driven non-Hermitian Su-Schrieffer-Heeger model", arXiv:2011.06947
   (v3), https://arxiv.org/abs/2011.06947, DOI: https://doi.org/10.1103/PhysRevB.103.075441.
   Original paper copyright (c) 2020-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06947.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Trigonometric
import PaperLib.KnotTheory.Slice.Metabolic

/-!
# Real-Space Determinants, Symmetries, and Large-N Scaling

Formalization of the real-space symmetries, exact determinants, open-versus-periodic determinant
ratios, and large-`N` scaling laws for the non-Hermitian Su–Schrieffer–Heeger (SSH) model under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_06947.chiralOp_sq`,
  `Papers.arxiv_2011_06947.chiralOp_anticomm_sshHamiltonianGen`,
  `Papers.arxiv_2011_06947.trace_sshHamiltonianGen`,
  `Papers.arxiv_2011_06947.eigenvector_chiral_neg`,
  `Papers.arxiv_2011_06947.obc_zero_mode_double_degeneracy`: Sublattice chiral symmetry,
  energy-reflection pairing, and exact two-dimensional zero-energy edge manifold in the dimerized
  open-boundary limit.
- `Papers.arxiv_2011_06947.commute_cellShiftOp_sshHamiltonianGen_one`: Discrete unit-cell
  translation symmetry at periodic boundary condition `l = 1`.
- `Papers.arxiv_2011_06947.det_sshHamiltonianGen`,
  `Papers.arxiv_2011_06947.det_sshHamiltonian`: Closed-form real-space determinants for all
  system sizes `N ≥ 1` and boundary parameters `l`.
- `Papers.arxiv_2011_06947.detRatio_specialized_odd`,
  `Papers.arxiv_2011_06947.detRatio_trivial_insulator_tendsto`,
  `Papers.arxiv_2011_06947.detRatio_nontrivial_insulator_scaled_tendsto`,
  `Papers.arxiv_2011_06947.detRatio_mobius_metal_scaled_tendsto`: Exact OBC/PBC determinant ratio
  at `l = 0` vs `l = 1` and its asymptotic decay across all three topological phases.
- `Papers.arxiv_2011_06947.det_sshHamiltonian_invN`,
  `Papers.arxiv_2011_06947.largeNRatioModel_trivial_insulator_tendsto`,
  `Papers.arxiv_2011_06947.largeNRatioModel_nontrivial_insulator_tendsto`,
  `Papers.arxiv_2011_06947.largeNRatioModel_metallic_tendsto`,
  `Papers.arxiv_2011_06947.detRatioLargeNGen_trivial_insulator_tendsto`,
  `Papers.arxiv_2011_06947.detRatioLargeNGen_nontrivial_insulator_tendsto`,
  `Papers.arxiv_2011_06947.detRatioLargeNGen_metallic_left_tendsto`,
  `Papers.arxiv_2011_06947.detRatioLargeNGen_metallic_right_tendsto`,
  `Papers.arxiv_2011_06947.detRatioLargeNGen_prefactor_vs_model_witness`: Large-`N` scaling
  (`l = 1 / N`) exhibiting universal `O(1)`, `O(N⁻²)`, and `O(N⁻¹)` scaling exponents and exact
  parameter-dependent prefactors.

## Source correspondence

- `DrivenNonHerSSH7.tex` (`arXiv:2011.06947v3`) Section 2, Eqs. (1)–(2) (lines 47–59):
  translation operator `[T(a), H] = 0` at `l = 1` and chiral symmetry `{Σ, H} = 0` with `E ↦ -E`
  spectral pairing.
- `DrivenNonHerSSH7.tex` Section 2.2, Eqs. (15)–(23) (lines 193–256): tracelessness, exact
  determinant formula, standard OBC/PBC ratio `r` for odd `N`, and large-`N` (`l N = 1`) scaling
  across trivial insulator, non-trivial insulator, and Möbius metallic phases.
- `DrivenNonHerSSH7.tex` Appendix, Eqs. (39)–(41) (lines 434–453): general complex hopping
  determinant and large-`N` scaling in terms of `w₁ / v₂ = ρ₁ e^{i φ₁}` and
  `w₂ / v₁ = ρ₂ e^{i φ₂}`.
-/

namespace Papers.arxiv_2011_06947

open Complex Matrix Filter
open scoped Topology

public section

/-! ### Chiral Symmetry and Periodic Translation Symmetry -/

/-- The sublattice chiral operator `Σ` is involutive: `Σ ^ 2 = 1`. -/
theorem chiralOp_sq (N : ℕ) : chiralOp N * chiralOp N = 1 := by
  rw [chiralOp_def, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- The real-space SSH Hamiltonian anticommutes with the chiral operator `Σ` for all parameters
`v₁, v₂, w₁, w₂, l`. -/
theorem chiralOp_anticomm_sshHamiltonianGen (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) :
    chiralOp N * sshHamiltonianGen N v₁ v₂ w₁ w₂ l +
      sshHamiltonianGen N v₁ v₂ w₁ w₂ l * chiralOp N = 0 := by
  rw [chiralOp_def, sshHamiltonianGen_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp; ring

/-- The real-space SSH Hamiltonian is traceless for all parameters. -/
theorem trace_sshHamiltonianGen (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) :
    Matrix.trace (sshHamiltonianGen N v₁ v₂ w₁ w₂ l) = 0 := by
  simp [Matrix.trace, sshHamiltonianGen_def]

/-- Applying `Σ` preserves nonzeroness of state vectors. -/
theorem chiralOp_mulVec_ne_zero (N : ℕ) (ψ : Fin N ⊕ Fin N → ℂ) (hψ : ψ ≠ 0) :
    (chiralOp N).mulVec ψ ≠ 0 := by
  intro hzero
  apply hψ
  have h1 : ((chiralOp N * chiralOp N).mulVec ψ) = 0 := by
    rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  rwa [chiralOp_sq, Matrix.one_mulVec] at h1

/-- If `ψ` is a right eigenvector of `H` with eigenvalue `E`, then `Σ ψ` is a right eigenvector
with eigenvalue `-E`. -/
theorem eigenvector_chiral_neg (N : ℕ) (v₁ v₂ w₁ w₂ l E : ℂ) (ψ : Fin N ⊕ Fin N → ℂ)
    (hψ : (sshHamiltonianGen N v₁ v₂ w₁ w₂ l).mulVec ψ = E • ψ) :
    (sshHamiltonianGen N v₁ v₂ w₁ w₂ l).mulVec ((chiralOp N).mulVec ψ) =
      (-E) • ((chiralOp N).mulVec ψ) := by
  have hanti :
      sshHamiltonianGen N v₁ v₂ w₁ w₂ l * chiralOp N =
        -(chiralOp N * sshHamiltonianGen N v₁ v₂ w₁ w₂ l) :=
    eq_neg_of_add_eq_zero_right (chiralOp_anticomm_sshHamiltonianGen N v₁ v₂ w₁ w₂ l)
  calc
    (sshHamiltonianGen N v₁ v₂ w₁ w₂ l).mulVec ((chiralOp N).mulVec ψ)
      = (sshHamiltonianGen N v₁ v₂ w₁ w₂ l * chiralOp N).mulVec ψ := by
        rw [Matrix.mulVec_mulVec]
    _ = (-(chiralOp N * sshHamiltonianGen N v₁ v₂ w₁ w₂ l)).mulVec ψ := by
        rw [hanti]
    _ = -((chiralOp N).mulVec ((sshHamiltonianGen N v₁ v₂ w₁ w₂ l).mulVec ψ)) := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -((chiralOp N).mulVec (E • ψ)) := by
        rw [hψ]
    _ = (-E) • ((chiralOp N).mulVec ψ) := by
        rw [Matrix.mulVec_smul, neg_smul]

/-- In the fully dimerized open-boundary limit (`v₁ = v₂ = l = 0`, `w₁ ≠ 0`, `w₂ ≠ 0`, `2 ≤ N`),
the localized edge states `|0, A⟩` and `|N - 1, B⟩` are linearly independent zero-energy modes
spanning the entire kernel of `H`. -/
theorem obc_zero_mode_double_degeneracy (N : ℕ) (hN : 2 ≤ N) (w₁ w₂ : ℂ)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    let H := sshHamiltonianGen N 0 0 w₁ w₂ 0
    let ψA : Fin N ⊕ Fin N → ℂ := Pi.single (Sum.inl ⟨0, by omega⟩) 1
    let ψB : Fin N ⊕ Fin N → ℂ := Pi.single (Sum.inr ⟨N - 1, by omega⟩) 1
    H.mulVec ψA = 0 ∧
      H.mulVec ψB = 0 ∧
      (∀ a b : ℂ, a • ψA + b • ψB = 0 → a = 0 ∧ b = 0) ∧
      (∀ ψ : Fin N ⊕ Fin N → ℂ, H.mulVec ψ = 0 →
        ψ = ψ (Sum.inl ⟨0, by omega⟩) • ψA + ψ (Sum.inr ⟨N - 1, by omega⟩) • ψB) := by
  intro H ψA ψB
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext (i | i)
    · simp [H, ψA, Matrix.mulVec, dotProduct]
    · simp only [H, ψA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sshHamiltonianGen_one_zero, sshHamiltonianGen_one_one,
        sshBlockBA_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_self]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h
      · have hx0 : (Sum.inl x : Fin N ⊕ Fin N) ≠ Sum.inl ⟨0, by omega⟩ := by
          intro h'; injection h' with h''; have := congr_arg Fin.val h''; simp at this; omega
        simp [Pi.single_eq_of_ne hx0]
      · simp
  · ext (i | i)
    · simp only [H, ψB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sshHamiltonianGen_zero_zero, sshHamiltonianGen_zero_one,
        sshBlockAB_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_self]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h
      · have hiN := i.2
        have hxN : (Sum.inr x : Fin N ⊕ Fin N) ≠ Sum.inr ⟨N - 1, by omega⟩ := by
          intro h'; injection h' with h''; have := congr_arg Fin.val h''; simp at this; omega
        simp [Pi.single_eq_of_ne hxN]
      · simp
    · simp [H, ψB, Matrix.mulVec, dotProduct]
  · intro a b hab
    have hne : (Sum.inl ⟨0, by omega⟩ : Fin N ⊕ Fin N) ≠ Sum.inr ⟨N - 1, by omega⟩ := by simp
    have ha := congr_fun hab (Sum.inl ⟨0, by omega⟩)
    have hb := congr_fun hab (Sum.inr ⟨N - 1, by omega⟩)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ψA, ψB,
      Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
      mul_one, mul_zero, add_zero, zero_add] at ha hb
    exact ⟨ha, hb⟩
  · intro ψ hψ
    have hB_zero : ∀ j : Fin N, j.1 + 1 < N → ψ (Sum.inr j) = 0 := by
      intro j hj
      have hrow := congr_fun hψ (Sum.inl ⟨j.1 + 1, hj⟩)
      have hsum : (H.mulVec ψ) (Sum.inl ⟨j.1 + 1, hj⟩) = w₁ * ψ (Sum.inr j) := by
        simp only [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          sshHamiltonianGen_zero_zero, zero_mul, Finset.sum_const_zero, zero_add,
          sshHamiltonianGen_zero_one, sshBlockAB_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext h)
          simp [hne.symm]
        · intro hjmem; exact absurd (Finset.mem_univ _) hjmem
      rw [hsum, Pi.zero_apply, mul_eq_zero] at hrow
      exact hrow.resolve_left hw₁
    have hA_zero : ∀ j : Fin N, 0 < j.1 → ψ (Sum.inl j) = 0 := by
      intro j hj
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      have hk' : j.1 = k + 1 := hk
      have hj2 := j.2
      have hklt : k < N := by omega
      have hrow := congr_fun hψ (Sum.inr ⟨k, hklt⟩)
      have hsum : (H.mulVec ψ) (Sum.inr ⟨k, hklt⟩) = w₂ * ψ (Sum.inl j) := by
        simp only [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          sshHamiltonianGen_one_one, zero_mul, Finset.sum_const_zero, add_zero,
          sshHamiltonianGen_one_zero, sshBlockBA_apply]
        rw [Finset.sum_eq_single j]
        · simp [hk]
        · intro m _ hm
          have hne : m.1 ≠ j.1 := fun h ↦ hm (Fin.ext h)
          have h2 : m.1 ≠ k + 1 := by omega
          simp [h2]
        · intro hjmem; exact absurd (Finset.mem_univ _) hjmem
      rw [hsum, Pi.zero_apply, mul_eq_zero] at hrow
      exact hrow.resolve_left hw₂
    ext (i | i)
    · by_cases hi : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hieq]; simp [ψA, ψB]
      · have hne : (Sum.inl i : Fin N ⊕ Fin N) ≠ Sum.inl ⟨0, by omega⟩ := by
          intro h; injection h with h'; exact hi (congr_arg Fin.val h')
        simp [ψA, ψB, Pi.single_eq_of_ne hne, hA_zero i (Nat.pos_of_ne_zero hi)]
    · by_cases hi : i.1 = N - 1
      · have hieq : i = ⟨N - 1, by omega⟩ := Fin.ext hi
        rw [hieq]; simp [ψA, ψB]
      · have hne : (Sum.inr i : Fin N ⊕ Fin N) ≠ Sum.inr ⟨N - 1, by omega⟩ := by
          intro h; injection h with h'; exact hi (congr_arg Fin.val h')
        simp [ψA, ψB, Pi.single_eq_of_ne hne, hB_zero i (by omega)]

private lemma sshBlockAB_one_apply (N : ℕ) [NeZero N] (v₂ w₁ : ℂ) (i j : Fin N) :
    sshBlockAB N v₂ w₁ 1 i j = (if i = j then v₂ else 0) + (if i = j + 1 then w₁ else 0) := by
  have hN : 0 < N := NeZero.pos N
  have hi := i.2
  rw [sshBlockAB_apply]
  simp only [one_mul, Fin.ext_iff, Fin.val_add, Fin.val_one']
  by_cases hj : j.1 + 1 < N
  · have hmod : (j.1 + 1) % N = j.1 + 1 := Nat.mod_eq_of_lt hj
    simp [hmod]; omega
  · have hjN : j.1 + 1 = N := by omega
    simp [hjN]; omega

private lemma sshBlockBA_one_apply (N : ℕ) [NeZero N] (v₁ w₂ : ℂ) (i j : Fin N) :
    sshBlockBA N v₁ w₂ 1 i j = (if i = j then v₁ else 0) + (if j = i + 1 then w₂ else 0) := by
  have hN : 0 < N := NeZero.pos N
  have hj := j.2
  rw [sshBlockBA_apply]
  simp only [one_mul, Fin.ext_iff, Fin.val_add, Fin.val_one']
  by_cases hi : i.1 + 1 < N
  · have hmod : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt hi
    simp [hmod]; omega
  · have hiN : i.1 + 1 = N := by omega
    simp [hiN]; omega

/-- At periodic boundary condition `l = 1`, the unit-cell translation operator `T(a)` commutes
with the real-space SSH Hamiltonian. -/
theorem commute_cellShiftOp_sshHamiltonianGen_one (N : ℕ) [NeZero N] (v₁ v₂ w₁ w₂ : ℂ) :
    Commute (cellShiftOp N) (sshHamiltonianGen N v₁ v₂ w₁ w₂ 1) := by
  unfold Commute SemiconjBy
  rw [cellShiftOp_def, sshHamiltonianGen_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext (i | i) (j | j)
  · simp
  · simp only [fromBlocks_apply₁₂, zero_mul, add_zero, zero_add, Matrix.mul_apply, of_apply,
      ite_mul, one_mul, mul_ite, mul_zero, sshBlockAB_one_apply]
    have hl : ∀ k : Fin N, (i = k + 1) ↔ (i - 1 = k) := fun _ ↦ sub_eq_iff_eq_add.symm
    simp_rw [hl]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    have h1 : (i - 1 = j) ↔ (i = j + 1) := sub_eq_iff_eq_add
    have h2 : (i - 1 = j + 1) ↔ (i = j + 1 + 1) := sub_eq_iff_eq_add
    simp [h1, h2]
  · simp only [fromBlocks_apply₂₁, zero_mul, add_zero, zero_add, Matrix.mul_apply, of_apply,
      ite_mul, one_mul, mul_ite, mul_zero, sshBlockBA_one_apply]
    have hl : ∀ k : Fin N, (i = k + 1) ↔ (i - 1 = k) := fun _ ↦ sub_eq_iff_eq_add.symm
    simp_rw [hl]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    have h1 : (i - 1 = j) ↔ (i = j + 1) := sub_eq_iff_eq_add
    have h2 : (j = i - 1 + 1) ↔ (j + 1 = i + 1) := by
      rw [sub_add_cancel]; exact ⟨fun h ↦ congr_arg (· + 1) h, add_right_cancel⟩
    simp [h1]
  · simp

/-! ### Exact Real-Space Determinants -/

private lemma det_sshBlockAB_succ (n : ℕ) (v₂ w₁ l : ℂ) :
    (sshBlockAB (n + 1) v₂ w₁ l).det = v₂ ^ (n + 1) + (-1 : ℂ) ^ n * l * w₁ ^ (n + 1) := by
  cases n with
  | zero =>
    rw [Matrix.det_fin_one]
    simp [sshBlockAB_apply]
  | succ m =>
    let B := sshBlockAB (m + 2) v₂ w₁ l
    rw [Matrix.det_succ_row_zero B]
    have hrow :
        ∀ j : Fin (m + 2),
          (-1 : ℂ) ^ (j : ℕ) * B 0 j * (B.submatrix Fin.succ j.succAbove).det =
            if j = 0 then v₂ ^ (m + 2)
            else if j = Fin.last (m + 1) then (-1 : ℂ) ^ (m + 1) * l * w₁ ^ (m + 2)
            else 0 := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0
        have hB00 : B 0 0 = v₂ := by simp [B, sshBlockAB_apply]
        have hM0 : (B.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).IsLowerTriangular := by
          intro a b hab
          have hab' : a.1 < b.1 := hab
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, B, sshBlockAB_apply,
            Fin.ext_iff, Fin.val_succ]
          have h1 : a.1 ≠ b.1 := by omega
          have h2 : a.1 ≠ b.1 + 1 := by omega
          simp [h1, h2]
        have hM0_det : (B.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det = v₂ ^ (m + 1) := by
          rw [Matrix.det_of_isLowerTriangular _ hM0]
          simp [B, sshBlockAB_apply]
        simp only [↓reduceIte, Fin.val_zero, pow_zero, one_mul, hB00, hM0_det]
        ring
      · by_cases hjlast : j = Fin.last (m + 1)
        · subst hjlast
          have h0ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
            intro h; exact absurd (congr_arg Fin.val h) (by simp)
          have hBlast : B 0 (Fin.last (m + 1)) = l * w₁ := by
            simp [B, sshBlockAB_apply, h0ne]
          have hMlast :
              (B.submatrix Fin.succ (Fin.last (m + 1)).succAbove).IsUpperTriangular := by
            intro a b hab
            have hab' : b.1 < a.1 := hab
            dsimp only [Matrix.submatrix_apply, Fin.succAbove_last, B]
            rw [sshBlockAB_apply]
            have h1 : a.succ ≠ b.castSucc := by
              intro h; have := congr_arg Fin.val h; simp at this; omega
            have h2 : a.1 ≠ b.1 := by omega
            simp [h1, h2]
          have hMlast_det :
              (B.submatrix Fin.succ (Fin.last (m + 1)).succAbove).det = w₁ ^ (m + 1) := by
            rw [Matrix.det_of_isUpperTriangular hMlast]
            dsimp only [Matrix.submatrix_apply, Fin.succAbove_last, B]
            have h1 : ∀ x : Fin (m + 1), x.succ ≠ x.castSucc := by
              intro x h; have := congr_arg Fin.val h; simp at this
            simp [sshBlockAB_apply, h1]
          simp only [h0ne.symm, ↓reduceIte, Fin.val_last, hBlast, hMlast_det]
          ring
        · have hj2 := j.2
          have hjval0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hjvallast : j.1 ≠ m + 1 := fun h ↦ hjlast (Fin.ext h)
          have hB0j : B 0 j = 0 := by
            dsimp only [B]
            rw [sshBlockAB_apply]
            have h1 : (0 : Fin (m + 2)) ≠ j := Ne.symm hj0
            simp [h1, hjvallast]
          simp [hj0, hjlast, hB0j]
    simp_rw [hrow]
    have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
      intro h; exact absurd (congr_arg Fin.val h) (by simp)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase (0 : Fin (m + 2))).erase (Fin.last (m + 1)),
        (if x = 0 then v₂ ^ (m + 2)
          else if x = Fin.last (m + 1) then (-1 : ℂ) ^ (m + 1) * l * w₁ ^ (m + 2)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ Fin.last (m + 1) := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx0, hx1]
    simp [hne, hrest]

/-- Exact determinant of the `B`-to-`A` hopping block for any `N ≥ 1`. -/
theorem det_sshBlockAB (N : ℕ) [NeZero N] (v₂ w₁ l : ℂ) :
    (sshBlockAB N v₂ w₁ l).det = v₂ ^ N + (-1 : ℂ) ^ (N - 1) * l * w₁ ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simpa using det_sshBlockAB_succ n v₂ w₁ l

private lemma transpose_sshBlockAB (N : ℕ) (v₁ w₂ l : ℂ) :
    (sshBlockAB N v₁ w₂ l).transpose = sshBlockBA N v₁ w₂ l := by
  ext i j
  simp only [Matrix.transpose_apply, sshBlockAB_apply, sshBlockBA_apply]
  have heq : (j = i) ↔ (i = j) := eq_comm
  have hand : (j.1 = 0 ∧ i.1 + 1 = N) ↔ (i.1 + 1 = N ∧ j.1 = 0) := and_comm
  simp [heq, hand]

/-- Exact determinant of the general real-space non-Hermitian SSH Hamiltonian for all `N ≥ 1`
(`DrivenNonHerSSH7.tex` Appendix, Eq. (39)). -/
theorem det_sshHamiltonianGen (N : ℕ) [NeZero N] (v₁ v₂ w₁ w₂ l : ℂ) :
    (sshHamiltonianGen N v₁ v₂ w₁ w₂ l).det =
      (-1 : ℂ) ^ N * (v₁ ^ N + (-1 : ℂ) ^ (N - 1) * l * w₂ ^ N) *
        (v₂ ^ N + (-1 : ℂ) ^ (N - 1) * l * w₁ ^ N) := by
  rw [sshHamiltonianGen_def, Matrix.det_fromBlocks_zero₁₁_same, Fintype.card_fin,
    ← transpose_sshBlockAB, Matrix.det_transpose, det_sshBlockAB, det_sshBlockAB]
  ring

/-- Exact determinant of the specialized real-space non-Hermitian SSH Hamiltonian with
`v₁ = v₂ = v`, `w₁ = w`, `w₂ = w e^θ` (`DrivenNonHerSSH7.tex` Section 2.2, Eq. (15)). -/
theorem det_sshHamiltonian (N : ℕ) [NeZero N] (v w θ l : ℝ) :
    (sshHamiltonian N v w θ l).det =
      (-1 : ℂ) ^ N *
        ((v : ℂ) ^ N + (-1 : ℂ) ^ (N - 1) * (l : ℂ) * Complex.exp ((N : ℂ) * θ) * (w : ℂ) ^ N) *
        ((v : ℂ) ^ N + (-1 : ℂ) ^ (N - 1) * (l : ℂ) * (w : ℂ) ^ N) := by
  rw [sshHamiltonian_def, det_sshHamiltonianGen, mul_pow, ← Complex.exp_nat_mul]
  ring

/-! ### Standard OBC vs PBC Determinant Ratio (`l = 0` vs `l = 1`) -/

/-- Exact determinant ratio `Det H|_{OBC, N+1} / Det H|_{PBC, N}` for odd `N` and general complex
parameters. -/
theorem detRatioGen_odd (N : ℕ) (hN : Odd N) (v₁ v₂ w₁ w₂ : ℂ) :
    detRatioGen N v₁ v₂ w₁ w₂ =
      -(v₁ ^ (N + 1) * v₂ ^ (N + 1)) / ((v₁ ^ N + w₂ ^ N) * (v₂ ^ N + w₁ ^ N)) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN.pos⟩
  have hN1 : Even (N + 1) := hN.add_one
  have hNm1 : Even (N - 1) := Nat.Odd.sub_odd hN odd_one
  rw [detRatioGen_def, det_sshHamiltonianGen (N + 1), det_sshHamiltonianGen N]
  simp only [Nat.add_sub_cancel, mul_zero, zero_mul, add_zero, one_mul,
    hN.neg_one_pow, hN1.neg_one_pow, hNm1.neg_one_pow, div_eq_mul_inv]
  have hden : -((v₁ ^ N + w₂ ^ N) * (v₂ ^ N + w₁ ^ N)) =
      -((v₁ ^ N + w₂ ^ N) * (v₂ ^ N + w₁ ^ N)) := rfl
  rw [show (-1 : ℂ) * (v₁ ^ N + w₂ ^ N) * (v₂ ^ N + w₁ ^ N) =
      -((v₁ ^ N + w₂ ^ N) * (v₂ ^ N + w₁ ^ N)) by ring, inv_neg]
  ring

/-- Exact specialized determinant ratio for odd `N` at `v = 1, w = κ`
(`DrivenNonHerSSH7.tex` Section 2.2, Eq. (18)). -/
theorem detRatio_specialized_odd (N : ℕ) (hN : Odd N) (κ θ : ℝ) :
    detRatioGen N 1 1 (κ : ℂ) ((κ : ℂ) * Complex.exp (θ : ℂ)) =
      -1 / ((1 + (κ : ℂ) ^ N) * (1 + ((κ * Real.exp θ : ℝ) : ℂ) ^ N)) := by
  rw [detRatioGen_odd N hN]
  simp [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]

private lemma tendsto_two_mul_add_one : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun b ↦ ⟨b, fun m hm ↦ by omega⟩

private lemma tendsto_odd_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ ((r ^ (2 * m + 1) : ℝ) : ℂ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun m : ℕ ↦ r ^ (2 * m + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp tendsto_two_mul_add_one
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)

private lemma one_add_ne_zero_of_norm_ne_one {z : ℂ} (hz : ‖z‖ ≠ 1) : (1 : ℂ) + z ≠ 0 := by
  intro h
  have hnorm : ‖z‖ = ‖(-1 : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_right h]
  simp only [norm_neg, norm_one] at hnorm
  exact hz hnorm

/-- In the trivial insulator phase (`0 ≤ κ < e^{-θ}` with `0 ≤ θ`), the standard OBC/PBC
determinant ratio converges to `-1` along odd system sizes. -/
theorem detRatio_trivial_insulator_tendsto (κ θ : ℝ) (hκ₀ : 0 ≤ κ) (hθ : 0 ≤ θ)
    (hκ : κ < Real.exp (-θ)) :
    Tendsto (fun m : ℕ ↦
      detRatioGen (2 * m + 1) 1 1 (κ : ℂ) ((κ : ℂ) * Complex.exp (θ : ℂ)))
      atTop (nhds (-1)) := by
  have hκ_lt1 : κ < 1 := lt_of_lt_of_le hκ (Real.exp_le_one_iff.mpr (by linarith))
  have hκe_lt1 : κ * Real.exp θ < 1 := by
    calc κ * Real.exp θ < Real.exp (-θ) * Real.exp θ :=
          mul_lt_mul_of_pos_right hκ (Real.exp_pos θ)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℂ) + (κ : ℂ) ^ (2 * m + 1)) atTop (nhds 1) := by
    simpa [Complex.ofReal_pow] using tendsto_const_nhds.add (tendsto_odd_pow_zero hκ₀ hκ_lt1)
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℂ) + ((κ * Real.exp θ : ℝ) : ℂ) ^ (2 * m + 1))
      atTop (nhds 1) := by
    simpa [Complex.ofReal_pow] using
      tendsto_const_nhds.add (tendsto_odd_pow_zero (mul_nonneg hκ₀ (Real.exp_nonneg θ)) hκe_lt1)
  have hdiv : Tendsto ((fun _ : ℕ ↦ (-1 : ℂ)) /
      (fun m : ℕ ↦ ((1 : ℂ) + (κ : ℂ) ^ (2 * m + 1)) *
        ((1 : ℂ) + ((κ * Real.exp θ : ℝ) : ℂ) ^ (2 * m + 1))))
      atTop (nhds (-1)) := by
    simpa using tendsto_const_nhds.div (h1.mul h2) (by norm_num)
  exact hdiv.congr fun m ↦ (detRatio_specialized_odd (2 * m + 1) ⟨m, rfl⟩ κ θ).symm

/-- In the non-trivial insulator phase (`1 < κ`, `0 ≤ θ`), `e^{N θ} κ^{2 N} r → -1` along odd
system sizes (`r ≃ -e^{-N θ} κ^{-2 N}`). -/
theorem detRatio_nontrivial_insulator_scaled_tendsto (κ θ : ℝ) (hκ : 1 < κ) (hθ : 0 ≤ θ) :
    Tendsto (fun m : ℕ ↦
      let N := 2 * m + 1
      Complex.exp ((N : ℂ) * θ) * (κ : ℂ) ^ (2 * N) *
        detRatioGen N 1 1 (κ : ℂ) ((κ : ℂ) * Complex.exp (θ : ℂ)))
      atTop (nhds (-1)) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκe_gt1 : 1 < κ * Real.exp θ :=
    lt_of_lt_of_le hκ (le_mul_of_one_le_right hκ_pos.le (Real.one_le_exp hθ))
  have h1 : Tendsto (fun m : ℕ ↦ ((κ⁻¹ : ℝ) : ℂ) ^ (2 * m + 1) + 1) atTop (nhds 1) := by
    simpa [Complex.ofReal_pow] using
      (tendsto_odd_pow_zero (inv_nonneg.mpr hκ_pos.le) (inv_lt_one_of_one_lt₀ hκ)).add
        tendsto_const_nhds
  have h2 : Tendsto (fun m : ℕ ↦ (((κ * Real.exp θ)⁻¹ : ℝ) : ℂ) ^ (2 * m + 1) + 1)
      atTop (nhds 1) := by
    simpa [Complex.ofReal_pow] using
      (tendsto_odd_pow_zero (inv_nonneg.mpr (zero_lt_one.trans hκe_gt1).le)
        (inv_lt_one_of_one_lt₀ hκe_gt1)).add tendsto_const_nhds
  have hdiv : Tendsto ((fun _ : ℕ ↦ (-1 : ℂ)) /
      (fun m : ℕ ↦ (((κ⁻¹ : ℝ) : ℂ) ^ (2 * m + 1) + 1) *
        ((((κ * Real.exp θ)⁻¹ : ℝ) : ℂ) ^ (2 * m + 1) + 1)))
      atTop (nhds (-1)) := by
    simpa using tendsto_const_nhds.div (h1.mul h2) (by norm_num)
  refine hdiv.congr fun m ↦ ?_
  dsimp only [Pi.div_apply]
  rw [detRatio_specialized_odd (2 * m + 1) ⟨m, rfl⟩ κ θ]
  set N := 2 * m + 1
  have hprod : ((κ * Real.exp θ : ℝ) : ℂ) = (κ : ℂ) * Complex.exp (θ : ℂ) := by
    simp [Complex.ofReal_mul, Complex.ofReal_exp]
  have h1ne : (1 : ℂ) + (κ : ℂ) ^ N ≠ 0 := one_add_ne_zero_of_norm_ne_one (by
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
    exact ne_of_gt (one_lt_pow₀ hκ (Nat.succ_ne_zero (2 * m))))
  have h2ne : (1 : ℂ) + ((κ * Real.exp θ : ℝ) : ℂ) ^ N ≠ 0 := one_add_ne_zero_of_norm_ne_one (by
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hκe_gt1).le]
    exact ne_of_gt (one_lt_pow₀ hκe_gt1 (Nat.succ_ne_zero (2 * m))))
  simp only [hprod, Complex.ofReal_inv, inv_pow, mul_pow, ← Complex.exp_nat_mul] at h2ne ⊢
  have hkN : (κ : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr hκ_pos.ne')
  have heN : Complex.exp ((N : ℂ) * θ) ≠ 0 := Complex.exp_ne_zero _
  have h2N : (κ : ℂ) ^ (2 * N) = (κ : ℂ) ^ N * (κ : ℂ) ^ N := by rw [two_mul, pow_add]
  rw [h2N]
  field_simp [h1ne, h2ne, hkN, heN]

/-- In the non-trivial insulator phase (`1 < κ`, `0 ≤ θ`), the standard OBC/PBC determinant ratio
converges to `0` along odd system sizes. -/
theorem detRatio_nontrivial_insulator_tendsto_zero (κ θ : ℝ) (hκ : 1 < κ) (hθ : 0 ≤ θ) :
    Tendsto (fun m : ℕ ↦
      detRatioGen (2 * m + 1) 1 1 (κ : ℂ) ((κ : ℂ) * Complex.exp (θ : ℂ)))
      atTop (nhds 0) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκe_gt1 : 1 < κ * Real.exp θ :=
    lt_of_lt_of_le hκ (le_mul_of_one_le_right hκ_pos.le (Real.one_le_exp hθ))
  have hscaled := detRatio_nontrivial_insulator_scaled_tendsto κ θ hκ hθ
  have hdecay1 := tendsto_odd_pow_zero (inv_nonneg.mpr hκ_pos.le) (inv_lt_one_of_one_lt₀ hκ)
  have hdecay2 := tendsto_odd_pow_zero (inv_nonneg.mpr (zero_lt_one.trans hκe_gt1).le)
    (inv_lt_one_of_one_lt₀ hκe_gt1)
  have hprod := (hdecay1.mul hdecay2).mul hscaled
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr fun m ↦ ?_
  dsimp only
  set N := 2 * m + 1
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow,
    inv_pow, mul_pow, ← Complex.exp_nat_mul]
  have hkN : (κ : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr hκ_pos.ne')
  have heN : Complex.exp ((N : ℂ) * θ) ≠ 0 := Complex.exp_ne_zero _
  have h2N : (κ : ℂ) ^ (2 * N) = (κ : ℂ) ^ N * (κ : ℂ) ^ N := by rw [two_mul, pow_add]
  rw [h2N]
  field_simp [hkN, heN]

/-- In the Möbius metallic phase (`e^{-θ} < κ < 1`), `e^{N θ} κ^N r → -1` along odd
system sizes (`r ≃ -e^{-N θ} κ^{-N}`). -/
theorem detRatio_mobius_metal_scaled_tendsto (κ θ : ℝ) (hκ_low : Real.exp (-θ) < κ)
    (hκ_high : κ < 1) :
    Tendsto (fun m : ℕ ↦
      let N := 2 * m + 1
      Complex.exp ((N : ℂ) * θ) * (κ : ℂ) ^ N *
        detRatioGen N 1 1 (κ : ℂ) ((κ : ℂ) * Complex.exp (θ : ℂ)))
      atTop (nhds (-1)) := by
  have hκ_pos : 0 < κ := lt_trans (Real.exp_pos (-θ)) hκ_low
  have hκe_gt1 : 1 < κ * Real.exp θ := by
    calc 1 = Real.exp (-θ) * Real.exp θ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ < κ * Real.exp θ := mul_lt_mul_of_pos_right hκ_low (Real.exp_pos θ)
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℂ) + (κ : ℂ) ^ (2 * m + 1)) atTop (nhds 1) := by
    simpa [Complex.ofReal_pow] using tendsto_const_nhds.add (tendsto_odd_pow_zero hκ_pos.le hκ_high)
  have h2 : Tendsto (fun m : ℕ ↦ (((κ * Real.exp θ)⁻¹ : ℝ) : ℂ) ^ (2 * m + 1) + 1)
      atTop (nhds 1) := by
    simpa [Complex.ofReal_pow] using
      (tendsto_odd_pow_zero (inv_nonneg.mpr (zero_lt_one.trans hκe_gt1).le)
        (inv_lt_one_of_one_lt₀ hκe_gt1)).add tendsto_const_nhds
  have hdiv : Tendsto ((fun _ : ℕ ↦ (-1 : ℂ)) /
      (fun m : ℕ ↦ ((1 : ℂ) + (κ : ℂ) ^ (2 * m + 1)) *
        ((((κ * Real.exp θ)⁻¹ : ℝ) : ℂ) ^ (2 * m + 1) + 1)))
      atTop (nhds (-1)) := by
    simpa using tendsto_const_nhds.div (h1.mul h2) (by norm_num)
  refine hdiv.congr fun m ↦ ?_
  dsimp only [Pi.div_apply]
  rw [detRatio_specialized_odd (2 * m + 1) ⟨m, rfl⟩ κ θ]
  set N := 2 * m + 1
  have hprod : ((κ * Real.exp θ : ℝ) : ℂ) = (κ : ℂ) * Complex.exp (θ : ℂ) := by
    simp [Complex.ofReal_mul, Complex.ofReal_exp]
  have h1ne : (1 : ℂ) + (κ : ℂ) ^ N ≠ 0 := one_add_ne_zero_of_norm_ne_one (by
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
    exact ne_of_lt (pow_lt_one₀ hκ_pos.le hκ_high (Nat.succ_ne_zero (2 * m))))
  have h2ne : (1 : ℂ) + ((κ * Real.exp θ : ℝ) : ℂ) ^ N ≠ 0 := one_add_ne_zero_of_norm_ne_one (by
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hκe_gt1).le]
    exact ne_of_gt (one_lt_pow₀ hκe_gt1 (Nat.succ_ne_zero (2 * m))))
  simp only [hprod, Complex.ofReal_inv, inv_pow, mul_pow, ← Complex.exp_nat_mul] at h2ne ⊢
  have hkN : (κ : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr hκ_pos.ne')
  have heN : Complex.exp ((N : ℂ) * θ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [h1ne, h2ne, hkN, heN]

/-- In the Möbius metallic phase (`e^{-θ} < κ < 1`), the standard OBC/PBC determinant
ratio still converges to `0` along odd system sizes. -/
theorem detRatio_mobius_metal_tendsto_zero (κ θ : ℝ) (hκ_low : Real.exp (-θ) < κ)
    (hκ_high : κ < 1) :
    Tendsto (fun m : ℕ ↦
      detRatioGen (2 * m + 1) 1 1 (κ : ℂ) ((κ : ℂ) * Complex.exp (θ : ℂ)))
      atTop (nhds 0) := by
  have hκ_pos : 0 < κ := lt_trans (Real.exp_pos (-θ)) hκ_low
  have hκe_gt1 : 1 < κ * Real.exp θ := by
    calc 1 = Real.exp (-θ) * Real.exp θ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ < κ * Real.exp θ := mul_lt_mul_of_pos_right hκ_low (Real.exp_pos θ)
  have hscaled := detRatio_mobius_metal_scaled_tendsto κ θ hκ_low hκ_high
  have hdecay := tendsto_odd_pow_zero (inv_nonneg.mpr (zero_lt_one.trans hκe_gt1).le)
    (inv_lt_one_of_one_lt₀ hκe_gt1)
  have hprod := hdecay.mul hscaled
  rw [zero_mul] at hprod
  refine hprod.congr fun m ↦ ?_
  dsimp only
  set N := 2 * m + 1
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow,
    inv_pow, mul_pow, ← Complex.exp_nat_mul]
  have hkN : (κ : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr hκ_pos.ne')
  have heN : Complex.exp ((N : ℂ) * θ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hkN, heN]

/-! ### Large-`N` OBC Implementation (`l = 1 / N`) and General Complex Scaling -/

/-- Exact determinant of the specialized SSH Hamiltonian at `l = 1 / N`
(`DrivenNonHerSSH7.tex` Section 2.2, Eq. (20), lines 227–229). -/
theorem det_sshHamiltonian_invN (N : ℕ) [NeZero N] (v w θ : ℝ) :
    (sshHamiltonian N v w θ (1 / (N : ℝ))).det =
      (-1 : ℂ) ^ N *
        ((v : ℂ) ^ N +
          (-1 : ℂ) ^ (N - 1) * (1 / (N : ℂ)) * Complex.exp ((N : ℂ) * θ) * (w : ℂ) ^ N) *
        ((v : ℂ) ^ N + (-1 : ℂ) ^ (N - 1) * (1 / (N : ℂ)) * (w : ℂ) ^ N) := by
  simpa using det_sshHamiltonian N v w θ (1 / (N : ℝ))

private noncomputable def factorLargeN (N : ℕ) (ρ φ : ℝ) (c : ℂ) : ℂ :=
  (1 - (1 / (N : ℂ)) * (ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ) * c) /
    (1 + (ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ))

private lemma norm_exp_I_nat_mul (N : ℕ) (φ : ℝ) :
    ‖Complex.exp (Complex.I * N * φ)‖ = 1 := by
  have harg : Complex.I * (N : ℂ) * (φ : ℂ) = Complex.I * (((N : ℝ) * φ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal]

private lemma factorLargeN_tendsto_of_lt_one (ρ φ : ℝ) (c : ℂ) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    Tendsto (fun N : ℕ ↦ factorLargeN N ρ φ c) atTop (nhds 1) := by
  have hz : Tendsto (fun N : ℕ ↦ (ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ))
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ).congr fun N ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ₀, norm_exp_I_nat_mul, mul_one]
  have hinvN : Tendsto (fun N : ℕ ↦ (1 : ℂ) / (N : ℂ)) atTop (nhds 0) := by
    have hreal : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hnum : Tendsto
      (fun N : ℕ ↦ 1 - (1 / (N : ℂ)) * ((ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ)) * c)
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ((hinvN.mul hz).mul tendsto_const_nhds)
  have hden : Tendsto (fun N : ℕ ↦ 1 + (ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hz
  have hdiv := hnum.div hden (by norm_num)
  rw [div_one] at hdiv
  exact hdiv.congr fun N ↦ by simp only [Pi.div_apply, factorLargeN, mul_assoc]

private lemma factorLargeN_tendsto_of_one_lt (ρ φ : ℝ) (c : ℂ) (hρ : 1 < ρ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) * factorLargeN N ρ φ c) atTop (nhds (-c)) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hzinv : Tendsto (fun N : ℕ ↦ ((ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ))⁻¹)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ_pos.le) hρinv_lt1).congr
        fun N ↦ ?_)
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      norm_exp_I_nat_mul, mul_one, inv_pow]
  have hNzinv : Tendsto
      (fun N : ℕ ↦ (N : ℂ) * ((ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ))⁻¹)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_self_mul_const_pow_of_lt_one (inv_nonneg.mpr hρ_pos.le) hρinv_lt1).congr
        fun N ↦ ?_)
    rw [norm_mul, Complex.norm_natCast, norm_inv, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, norm_exp_I_nat_mul, mul_one, inv_pow]
  have hdiv := (hNzinv.sub (tendsto_const_nhds (x := c))).div
    (hzinv.add (tendsto_const_nhds (x := (1 : ℂ)))) (by norm_num)
  rw [zero_sub, zero_add, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1)
  set z := (ρ : ℂ) ^ N * Complex.exp (Complex.I * N * φ)
  have hzne : z ≠ 0 :=
    mul_ne_zero (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hρ_pos.ne')) (Complex.exp_ne_zero _)
  simp only [Pi.div_apply, factorLargeN]
  have h1 : ((N : ℂ) * z⁻¹ - c) * z = (N : ℂ) * (1 - 1 / (N : ℂ) * z * c) := by
    calc ((N : ℂ) * z⁻¹ - c) * z
        = (N : ℂ) * (z⁻¹ * z) - c * z := by ring
      _ = (N : ℂ) - c * z := by rw [inv_mul_cancel₀ hzne, mul_one]
      _ = (N : ℂ) * (1 - 1 / (N : ℂ) * z * c) := by
          rw [mul_sub, mul_one,
            show (N : ℂ) * (1 / (N : ℂ) * z * c) = c * z * ((N : ℂ) * (N : ℂ)⁻¹) by ring,
            mul_inv_cancel₀ hNne, mul_one]
  have h2 : (z⁻¹ + 1) * z = 1 + z := by
    rw [add_mul, inv_mul_cancel₀ hzne, one_mul, add_comm]
  rw [← mul_div_mul_right _ _ hzne, h1, h2, mul_div_assoc]
  dsimp only [z]
  simp only [mul_assoc]

private lemma largeNRatioModel_eq_factor (N : ℕ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    largeNRatioModel N ρ₁ φ₁ ρ₂ φ₂ = -(factorLargeN N ρ₁ φ₁ 1 * factorLargeN N ρ₂ φ₂ 1) := by
  rw [largeNRatioModel_def]
  simp only [factorLargeN, mul_one]
  field_simp

/-- Large-`N` rational scaling limit in the trivial insulator phase (`0 ≤ ρ₁, ρ₂ < 1`):
`R_N → -1` (`DrivenNonHerSSH7.tex` Appendix, Eq. (41) and item (a)). -/
theorem largeNRatioModel_trivial_insulator_tendsto (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁ : ρ₁ < 1) (hρ₂₀ : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    Tendsto (fun N : ℕ ↦ largeNRatioModel N ρ₁ φ₁ ρ₂ φ₂) atTop (nhds (-1)) := by
  simp_rw [largeNRatioModel_eq_factor]
  have h1 := factorLargeN_tendsto_of_lt_one ρ₁ φ₁ 1 hρ₁₀ hρ₁
  have h2 := factorLargeN_tendsto_of_lt_one ρ₂ φ₂ 1 hρ₂₀ hρ₂
  simpa using (h1.mul h2).neg

/-- Large-`N` rational scaling limit in the non-trivial insulator phase (`1 < ρ₁, ρ₂`):
`N^2 R_N → -1`, corresponding to zero modes `E_{±,0} = ±1 / N`
(`DrivenNonHerSSH7.tex` Section 2.2, Eq. (22) and Appendix, Eq. (41)). -/
theorem largeNRatioModel_nontrivial_insulator_tendsto (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hρ₁ : 1 < ρ₁) (hρ₂ : 1 < ρ₂) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * largeNRatioModel N ρ₁ φ₁ ρ₂ φ₂) atTop (nhds (-1)) := by
  have h1 := factorLargeN_tendsto_of_one_lt ρ₁ φ₁ 1 hρ₁
  have h2 := factorLargeN_tendsto_of_one_lt ρ₂ φ₂ 1 hρ₂
  have hlim : Tendsto
      (fun N : ℕ ↦ -(((N : ℂ) * factorLargeN N ρ₁ φ₁ 1) * ((N : ℂ) * factorLargeN N ρ₂ φ₂ 1)))
      atTop (nhds (-1)) := by
    simpa using (h1.mul h2).neg
  exact hlim.congr fun N ↦ by rw [largeNRatioModel_eq_factor]; ring

/-- Large-`N` rational scaling limit in the metallic phase (`(ρ₁ < 1 ∧ 1 < ρ₂)` or
`(1 < ρ₁ ∧ ρ₂ < 1)`): `N R_N → 1`, corresponding to imaginary zero modes `E_{±,0} = ±i / √N`
(`DrivenNonHerSSH7.tex` Section 2.2, Eq. (23) and Appendix, Eq. (41)). -/
theorem largeNRatioModel_metallic_tendsto (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hmet : (0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 1 < ρ₂) ∨ (1 < ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₂ < 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) * largeNRatioModel N ρ₁ φ₁ ρ₂ φ₂) atTop (nhds 1) := by
  rcases hmet with ⟨hρ₁₀, hρ₁, hρ₂⟩ | ⟨hρ₁, hρ₂₀, hρ₂⟩
  · have h1 := factorLargeN_tendsto_of_lt_one ρ₁ φ₁ 1 hρ₁₀ hρ₁
    have h2 := factorLargeN_tendsto_of_one_lt ρ₂ φ₂ 1 hρ₂
    have hlim : Tendsto
        (fun N : ℕ ↦ -(factorLargeN N ρ₁ φ₁ 1 * ((N : ℂ) * factorLargeN N ρ₂ φ₂ 1)))
        atTop (nhds 1) := by
      simpa using (h1.mul h2).neg
    exact hlim.congr fun N ↦ by rw [largeNRatioModel_eq_factor]; ring
  · have h1 := factorLargeN_tendsto_of_one_lt ρ₁ φ₁ 1 hρ₁
    have h2 := factorLargeN_tendsto_of_lt_one ρ₂ φ₂ 1 hρ₂₀ hρ₂
    have hlim : Tendsto
        (fun N : ℕ ↦ -(((N : ℂ) * factorLargeN N ρ₁ φ₁ 1) * factorLargeN N ρ₂ φ₂ 1))
        atTop (nhds 1) := by
      simpa using (h1.mul h2).neg
    exact hlim.congr fun N ↦ by rw [largeNRatioModel_eq_factor]; ring

private lemma detRatioLargeNGen_odd_eq_factor (N : ℕ) (hN : Odd N) (v₁ v₂ w₁ w₂ : ℂ)
    (ρ₁ φ₁ ρ₂ φ₂ : ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : w₁ / v₂ = (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (hw₂ : w₂ / v₁ = (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)) :
    detRatioLargeNGen N v₁ v₂ w₁ w₂ =
      -(v₁ * v₂) *
        (factorLargeN N ρ₁ φ₁ ((ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)) *
          factorLargeN N ρ₂ φ₂ ((ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂))) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN.pos⟩
  have hN1 : Even (N + 1) := hN.add_one
  have hNm1 : Even (N - 1) := Nat.Odd.sub_odd hN odd_one
  rw [detRatioLargeNGen_def, det_sshHamiltonianGen (N + 1), det_sshHamiltonianGen N]
  simp only [Nat.add_sub_cancel, one_mul, hN.neg_one_pow, hN1.neg_one_pow, hNm1.neg_one_pow]
  have hw₁' : w₁ = v₂ * ((ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)) := by
    rw [mul_comm]; exact (div_eq_iff hv₂).mp hw₁
  have hw₂' : w₂ = v₁ * ((ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)) := by
    rw [mul_comm]; exact (div_eq_iff hv₁).mp hw₂
  have hu₁N : ((ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)) ^ N =
      (ρ₁ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₁) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  have hu₂N : ((ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)) ^ N =
      (ρ₂ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₂) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  rw [hw₁', hw₂']
  simp only [mul_pow, pow_succ', hu₁N, hu₂N, factorLargeN]
  have hv₁N : v₁ ^ N ≠ 0 := pow_ne_zero N hv₁
  have hv₂N : v₂ ^ N ≠ 0 := pow_ne_zero N hv₂
  field_simp [hv₁, hv₂, hv₁N, hv₂N]
  ring

/-- General complex large-`N` scaling in the trivial insulator phase (`0 ≤ ρ₁, ρ₂ < 1`):
`detRatioLargeNGen (2 * m + 1) v₁ v₂ w₁ w₂ → -(v₁ * v₂)`. -/
theorem detRatioLargeNGen_trivial_insulator_tendsto (v₁ v₂ w₁ w₂ : ℂ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : w₁ / v₂ = (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (hw₂ : w₂ / v₁ = (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁ : ρ₁ < 1) (hρ₂₀ : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    Tendsto (fun m : ℕ ↦ detRatioLargeNGen (2 * m + 1) v₁ v₂ w₁ w₂)
      atTop (nhds (-(v₁ * v₂))) := by
  have h1 := (factorLargeN_tendsto_of_lt_one ρ₁ φ₁
    ((ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)) hρ₁₀ hρ₁).comp tendsto_two_mul_add_one
  have h2 := (factorLargeN_tendsto_of_lt_one ρ₂ φ₂
    ((ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)) hρ₂₀ hρ₂).comp tendsto_two_mul_add_one
  have hlim : Tendsto (fun m : ℕ ↦
      -(v₁ * v₂) *
        (factorLargeN (2 * m + 1) ρ₁ φ₁ ((ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)) *
          factorLargeN (2 * m + 1) ρ₂ φ₂ ((ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂))))
      atTop (nhds (-(v₁ * v₂))) := by
    simpa using tendsto_const_nhds.mul (h1.mul h2)
  exact hlim.congr fun m ↦
    (detRatioLargeNGen_odd_eq_factor (2 * m + 1) ⟨m, rfl⟩ v₁ v₂ w₁ w₂ ρ₁ φ₁ ρ₂ φ₂
      hv₁ hv₂ hw₁ hw₂).symm

/-- General complex large-`N` scaling in the non-trivial insulator phase (`1 < ρ₁, ρ₂`):
`N^2 * detRatioLargeNGen N v₁ v₂ w₁ w₂ → -(w₁ * w₂)` along odd `N`. -/
theorem detRatioLargeNGen_nontrivial_insulator_tendsto (v₁ v₂ w₁ w₂ : ℂ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : w₁ / v₂ = (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (hw₂ : w₂ / v₁ = (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hρ₁ : 1 < ρ₁) (hρ₂ : 1 < ρ₂) :
    Tendsto (fun m : ℕ ↦
      let N := 2 * m + 1
      (N : ℂ) ^ 2 * detRatioLargeNGen N v₁ v₂ w₁ w₂)
      atTop (nhds (-(w₁ * w₂))) := by
  set u₁ := (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)
  set u₂ := (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)
  have h1 := (factorLargeN_tendsto_of_one_lt ρ₁ φ₁ u₁ hρ₁).comp tendsto_two_mul_add_one
  have h2 := (factorLargeN_tendsto_of_one_lt ρ₂ φ₂ u₂ hρ₂).comp tendsto_two_mul_add_one
  have hw₁' : w₁ = v₂ * u₁ := by rw [mul_comm]; exact (div_eq_iff hv₂).mp hw₁
  have hw₂' : w₂ = v₁ * u₂ := by rw [mul_comm]; exact (div_eq_iff hv₁).mp hw₂
  have htarget : -(v₁ * v₂) * ((-u₁) * (-u₂)) = -(w₁ * w₂) := by rw [hw₁', hw₂']; ring
  have hlim : Tendsto (fun m : ℕ ↦
      -(v₁ * v₂) *
        (((2 * m + 1 : ℕ) : ℂ) * factorLargeN (2 * m + 1) ρ₁ φ₁ u₁ *
          (((2 * m + 1 : ℕ) : ℂ) * factorLargeN (2 * m + 1) ρ₂ φ₂ u₂)))
      atTop (nhds (-(w₁ * w₂))) := by
    rw [← htarget]; exact tendsto_const_nhds.mul (h1.mul h2)
  refine hlim.congr fun m ↦ ?_
  dsimp only
  rw [detRatioLargeNGen_odd_eq_factor (2 * m + 1) ⟨m, rfl⟩ v₁ v₂ w₁ w₂ ρ₁ φ₁ ρ₂ φ₂
    hv₁ hv₂ hw₁ hw₂]
  ring

/-- General complex large-`N` scaling in the metallic phase (`0 ≤ ρ₁ < 1` and `1 < ρ₂`):
`N * detRatioLargeNGen N v₁ v₂ w₁ w₂ → v₂ * w₂` along odd `N`. -/
theorem detRatioLargeNGen_metallic_left_tendsto (v₁ v₂ w₁ w₂ : ℂ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : w₁ / v₂ = (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (hw₂ : w₂ / v₁ = (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂) :
    Tendsto (fun m : ℕ ↦
      let N := 2 * m + 1
      (N : ℂ) * detRatioLargeNGen N v₁ v₂ w₁ w₂)
      atTop (nhds (v₂ * w₂)) := by
  set u₁ := (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)
  set u₂ := (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)
  have h1 := (factorLargeN_tendsto_of_lt_one ρ₁ φ₁ u₁ hρ₁₀ hρ₁).comp tendsto_two_mul_add_one
  have h2 := (factorLargeN_tendsto_of_one_lt ρ₂ φ₂ u₂ hρ₂).comp tendsto_two_mul_add_one
  have hw₂' : w₂ = v₁ * u₂ := by rw [mul_comm]; exact (div_eq_iff hv₁).mp hw₂
  have htarget : -(v₁ * v₂) * (1 * (-u₂)) = v₂ * w₂ := by rw [hw₂']; ring
  have hlim : Tendsto (fun m : ℕ ↦
      -(v₁ * v₂) *
        (factorLargeN (2 * m + 1) ρ₁ φ₁ u₁ *
          (((2 * m + 1 : ℕ) : ℂ) * factorLargeN (2 * m + 1) ρ₂ φ₂ u₂)))
      atTop (nhds (v₂ * w₂)) := by
    rw [← htarget]; exact tendsto_const_nhds.mul (h1.mul h2)
  refine hlim.congr fun m ↦ ?_
  dsimp only
  rw [detRatioLargeNGen_odd_eq_factor (2 * m + 1) ⟨m, rfl⟩ v₁ v₂ w₁ w₂ ρ₁ φ₁ ρ₂ φ₂
    hv₁ hv₂ hw₁ hw₂]
  ring

/-- General complex large-`N` scaling in the metallic phase (`1 < ρ₁` and `0 ≤ ρ₂ < 1`):
`N * detRatioLargeNGen N v₁ v₂ w₁ w₂ → v₁ * w₁` along odd `N`. -/
theorem detRatioLargeNGen_metallic_right_tendsto (v₁ v₂ w₁ w₂ : ℂ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hw₁ : w₁ / v₂ = (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (hw₂ : w₂ / v₁ = (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hρ₁ : 1 < ρ₁) (hρ₂₀ : 0 ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    Tendsto (fun m : ℕ ↦
      let N := 2 * m + 1
      (N : ℂ) * detRatioLargeNGen N v₁ v₂ w₁ w₂)
      atTop (nhds (v₁ * w₁)) := by
  set u₁ := (ρ₁ : ℂ) * Complex.exp (Complex.I * φ₁)
  set u₂ := (ρ₂ : ℂ) * Complex.exp (Complex.I * φ₂)
  have h1 := (factorLargeN_tendsto_of_one_lt ρ₁ φ₁ u₁ hρ₁).comp tendsto_two_mul_add_one
  have h2 := (factorLargeN_tendsto_of_lt_one ρ₂ φ₂ u₂ hρ₂₀ hρ₂).comp tendsto_two_mul_add_one
  have hw₁' : w₁ = v₂ * u₁ := by rw [mul_comm]; exact (div_eq_iff hv₂).mp hw₁
  have htarget : -(v₁ * v₂) * ((-u₁) * 1) = v₁ * w₁ := by rw [hw₁']; ring
  have hlim : Tendsto (fun m : ℕ ↦
      -(v₁ * v₂) *
        (((2 * m + 1 : ℕ) : ℂ) * factorLargeN (2 * m + 1) ρ₁ φ₁ u₁ *
          factorLargeN (2 * m + 1) ρ₂ φ₂ u₂))
      atTop (nhds (v₁ * w₁)) := by
    rw [← htarget]; exact tendsto_const_nhds.mul (h1.mul h2)
  refine hlim.congr fun m ↦ ?_
  dsimp only
  rw [detRatioLargeNGen_odd_eq_factor (2 * m + 1) ⟨m, rfl⟩ v₁ v₂ w₁ w₂ ρ₁ φ₁ ρ₂ φ₂
    hv₁ hv₂ hw₁ hw₂]
  ring

/-- Concrete witness comparing the exact `(N + 1)`-versus-`N` large-`N` determinant ratio with the
simplified rational approximation in Appendix Eqs. (40)–(41) of `DrivenNonHerSSH7.tex`: at
`v₁ = v₂ = 1`, `w₁ = 2`, `w₂ = 3` (`ρ₁ = 2`, `ρ₂ = 3`, `φ₁ = φ₂ = 0`), the exact scaled limit is
`-(w₁ * w₂) = -6`, whereas the simplified model converges to `-1 ≠ -6`. -/
theorem detRatioLargeNGen_prefactor_vs_model_witness :
    Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℂ) ^ 2 * detRatioLargeNGen (2 * m + 1) 1 1 2 3)
        atTop (nhds (-6)) ∧
      Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * largeNRatioModel N 2 0 3 0) atTop (nhds (-1)) ∧
      ((-6 : ℂ) ≠ (-1 : ℂ)) := by
  have hExact := detRatioLargeNGen_nontrivial_insulator_tendsto 1 1 2 3 2 0 3 0
    one_ne_zero one_ne_zero (by simp) (by simp) (by norm_num) (by norm_num)
  rw [show -((2 : ℂ) * 3) = -6 by norm_num] at hExact
  exact ⟨hExact,
    largeNRatioModel_nontrivial_insulator_tendsto 2 0 3 0 (by norm_num) (by norm_num),
    by norm_num⟩

end

end Papers.arxiv_2011_06947
