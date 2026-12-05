module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gunlycke, Mark C. Palenik, Alex R.
   Emmert, Sean A. Fischer, "Efficient algorithm for generating Pauli coordinates for an
   arbitrary linear operator", arXiv:2011.08942, https://arxiv.org/abs/2011.08942. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_08942.BosonicFock
public import Papers.arxiv_2011_08942.PauliTransform

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Bosonic Fock Space, 2-Mode Massless Box Example, and Perturbation Theory

This module completes the formalization of Section 4 (lines 388–425) of Gunlycke, Palenik,
Emmert, and Fischer (`arXiv:2011.08942`):

* **Truncated Fock space dimension (Eq. 37, `main.tex:392–397`)**: proves that the number of
  `M`-mode bosonic Fock states with total particle number `∑_μ n_μ ≤ N` equals
  `Nat.choose (M + N) M = (M + N)! / (M! N!)`, specializing to `n = 15` for `M = 2, N = 4`
  and `minQubitCount 15 = 4` (`15 ≤ 2^4 = 16`, `main.tex:405`).
* **Truncated Hamiltonian matrix (Eq. 38, `main.tex:399–405`)**: defines `totalHam p = H₀ + V`
  and its matrix representation `truncatedHamMatrix` on any enumeration of the truncated Fock
  basis, proves it is real, symmetric (`Aᵀ = A`), and Hermitian (`Aᴴ = A`), and proves that its
  block-diagonal injection `padMatrix` into `2^Q × 2^Q` is faithfully reconstructed by both
  `pauliCoord` and `pauliCoordLiteral` with purely real Pauli coordinates.
* **General first-order perturbation energy (Eq. L419, `main.tex:417–420`)**: proves the exact
  `N`-independent identity
  `E^{(1)} = ⟨0 | V | 0⟩ = (3λ/4!) ((ħc)³/(4Ω)) ∑_{μ,ξ} (ħω_μ ħω_ξ)⁻¹ ∏_α (1 + δ_{μ_α,ξ_α}/2)`.
* **Two-mode massless box (`2L×L×L`, `M_x=2, M_y=M_z=1, N=4`, `main.tex:405, 421–425`)**:
  - Proves the exact mode energies `ħ ω₁ L = (3 π / 2) ħ c ≈ 4.712` and
    `ħ ω₂ L = √3 π ħ c ≈ 5.441` (`main.tex:425`).
  - Proves that for EVERY `λ > 0` (`L, ħ, c > 0`), the `15 × 15` truncated Hamiltonian matrix has
    **exactly 57** nonzero entries (`main.tex:405`).
  - Proves the end-to-end 4-qubit Pauli transformation pipeline with `Δ = 100` (`main.tex:405`).
  - **Formalization Note 3**: proves that the exact two-mode specialization of Eq. (L419) has
    bracket cross-term coefficient **36** (natural-unit slope
    `β_exact = (21 + 8 √3) / (512 π²) ≈ 6.898 × 10⁻³`), disproves the literal `main.tex:423`
    formula with cross-term `16` for every `λ ≠ 0`, and verifies that the literal `16` formula
    yields `(21 + (32/9) √3) / (512 π²) ≈ 5.374 × 10⁻³`, matching `main.tex:425`.

## Main definitions

* `Papers.arxiv_2011_08942.truncatedFockFinset`
* `Papers.arxiv_2011_08942.totalHam`, `Papers.arxiv_2011_08942.truncatedHamMatrix`
* `Papers.arxiv_2011_08942.twoModeBox`, `Papers.arxiv_2011_08942.twoMode1`,
  `Papers.arxiv_2011_08942.twoMode2`
* `Papers.arxiv_2011_08942.twoModeE1Exact`, `Papers.arxiv_2011_08942.twoModeE1Literal`,
  `Papers.arxiv_2011_08942.twoModeSlopeExact`, `Papers.arxiv_2011_08942.twoModeSlopeLiteral`

## Main results

* `Papers.arxiv_2011_08942.card_truncatedFockFinset`,
  `Papers.arxiv_2011_08942.card_truncatedFockFinset_factorial`
* `Papers.arxiv_2011_08942.truncatedHamMatrix_isHermitian`,
  `Papers.arxiv_2011_08942.truncatedHamMatrix_transpose`
* `Papers.arxiv_2011_08942.firstOrderEnergy_eq`
* `Papers.arxiv_2011_08942.twoMode_energy1`, `Papers.arxiv_2011_08942.twoMode_energy2`,
  `Papers.arxiv_2011_08942.twoMode_nonzero_card_eq_57`,
  `Papers.arxiv_2011_08942.twoMode_padded_pauli_pipeline`
* `Papers.arxiv_2011_08942.twoMode_firstOrderEnergy_eq_exact`,
  `Papers.arxiv_2011_08942.twoModeE1_literal_ne_exact`,
  `Papers.arxiv_2011_08942.twoModeSlope_bounds`
-/

public section

namespace Papers.arxiv_2011_08942

open Matrix Complex

/-! ### Truncated Fock Space and Eq. (37) (`main.tex:388–397`) -/

/-- Finite set of truncated bosonic Fock states `n : Mode → ℕ` with total occupation
`∑_μ n_μ ≤ N` (Sec. 4, `main.tex:388–392`). -/
def truncatedFockFinset (Mode : Type*) [Fintype Mode] [DecidableEq Mode] (N : ℕ) :
    Finset (Mode → ℕ) :=
  (Fintype.piFinset fun _ : Mode ↦ Finset.range (N + 1)).filter fun n ↦ ∑ μ : Mode, n μ ≤ N

/-- Membership characterization of `truncatedFockFinset`: `n ∈ truncatedFockFinset Mode N`
iff `∑_μ n_μ ≤ N`. -/
theorem mem_truncatedFockFinset {Mode : Type*} [Fintype Mode] [DecidableEq Mode]
    (N : ℕ) (n : Mode → ℕ) :
    n ∈ truncatedFockFinset Mode N ↔ ∑ μ : Mode, n μ ≤ N := by
  simp only [truncatedFockFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum μ
  have hle : n μ ≤ ∑ ν : Mode, n ν :=
    Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ)
  omega

private lemma card_truncatedFockFinset_fin : ∀ (M N : ℕ),
    (truncatedFockFinset (Fin M) N).card = Nat.choose (M + N) M
  | 0, N => by
    have hcard : (truncatedFockFinset (Fin 0) N).card = 1 := by
      have heq : truncatedFockFinset (Fin 0) N = {Fin.elim0} := by
        ext n
        rw [mem_truncatedFockFinset, Finset.mem_singleton]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le, true_iff]
        ext i; exact Fin.elim0 i
      rw [heq, Finset.card_singleton]
    rw [hcard, Nat.choose_zero_right]
  | M + 1, 0 => by
    have heq : truncatedFockFinset (Fin (M + 1)) 0 = {0} := by
      ext n
      rw [mem_truncatedFockFinset, Finset.mem_singleton]
      constructor
      · intro hsum
        ext i
        have hle : n i ≤ ∑ j : Fin (M + 1), n j :=
          Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change n i = 0; omega
      · intro h; subst h; simp
    rw [heq, Finset.card_singleton, Nat.add_zero, Nat.choose_self]
  | M + 1, N + 1 => by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := truncatedFockFinset (Fin (M + 1)) (N + 1)) (p := fun n ↦ n (Fin.last M) = 0)
    have hzero :
        ((truncatedFockFinset (Fin (M + 1)) (N + 1)).filter fun n ↦ n (Fin.last M) = 0).card =
        (truncatedFockFinset (Fin M) (N + 1)).card := by
      refine Finset.card_bij (fun n _ ↦ Fin.init n) ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, mem_truncatedFockFinset] at hn
        rw [mem_truncatedFockFinset]
        have hsum := hn.1
        rw [Fin.sum_univ_castSucc, hn.2, add_zero] at hsum
        exact hsum
      · intro n₁ hn₁ n₂ hn₂ hinit
        rw [Finset.mem_filter] at hn₁ hn₂
        ext i
        refine Fin.lastCases ?_ (fun j ↦ congr_fun hinit j) i
        rw [hn₁.2, hn₂.2]
      · intro m hm
        rw [mem_truncatedFockFinset] at hm
        refine ⟨Fin.snoc m 0, ?_, by ext j; simp [Fin.init, Fin.snoc]⟩
        rw [Finset.mem_filter, mem_truncatedFockFinset]
        refine ⟨?_, by simp⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
        simpa [Fin.snoc_castSucc] using hm
    have hpos :
        ((truncatedFockFinset (Fin (M + 1)) (N + 1)).filter fun n ↦ ¬ n (Fin.last M) = 0).card =
        (truncatedFockFinset (Fin (M + 1)) N).card := by
      refine Finset.card_bij
        (fun n _ ↦ Function.update n (Fin.last M) (n (Fin.last M) - 1)) ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, mem_truncatedFockFinset] at hn
        rw [mem_truncatedFockFinset]
        have hsum := hn.1
        rw [Fin.sum_univ_castSucc] at hsum ⊢
        simp only [Function.update_of_ne (Fin.castSucc_ne_last _), Function.update_self]
        omega
      · intro n₁ hn₁ n₂ hn₂ hupd
        rw [Finset.mem_filter] at hn₁ hn₂
        ext i
        by_cases hi : i = Fin.last M
        · subst hi
          have h := congr_fun hupd (Fin.last M)
          simp only [Function.update_self] at h
          have h1 := hn₁.2; have h2 := hn₂.2; omega
        · have h := congr_fun hupd i
          simpa [Function.update_of_ne hi] using h
      · intro m hm
        rw [mem_truncatedFockFinset] at hm
        refine ⟨Function.update m (Fin.last M) (m (Fin.last M) + 1), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_truncatedFockFinset]
          refine ⟨?_, by simp⟩
          rw [Fin.sum_univ_castSucc] at hm ⊢
          simp only [Function.update_of_ne (Fin.castSucc_ne_last _), Function.update_self]
          omega
        · ext i
          by_cases hi : i = Fin.last M
          · subst hi; simp
          · simp [Function.update_of_ne hi]
    rw [← hsplit, hzero, hpos, card_truncatedFockFinset_fin M (N + 1),
      card_truncatedFockFinset_fin (M + 1) N]
    have h1 : M + (N + 1) = M + N + 1 := by omega
    have h2 : M + 1 + N = M + N + 1 := by omega
    have h3 : M + 1 + (N + 1) = (M + N + 1) + 1 := by omega
    rw [h1, h2, h3, ← Nat.choose_succ_succ (M + N + 1) M]

/-- **Truncated Fock Space Dimension Theorem (Eq. 37, `main.tex:392–397`)**:
the `N`-particle-truncated `M`-mode bosonic Fock space has dimension `Nat.choose (M + N) M`. -/
theorem card_truncatedFockFinset (Mode : Type*) [Fintype Mode] [DecidableEq Mode] (N : ℕ) :
    (truncatedFockFinset Mode N).card = Nat.choose (Fintype.card Mode + N) (Fintype.card Mode) := by
  let e : Mode ≃ Fin (Fintype.card Mode) := Fintype.equivFin Mode
  have hbij : (truncatedFockFinset Mode N).card =
      (truncatedFockFinset (Fin (Fintype.card Mode)) N).card := by
    refine Finset.card_bij (fun n _ ↦ n ∘ e.symm) ?_ ?_ ?_
    · intro n hn
      rw [mem_truncatedFockFinset] at hn ⊢
      have hsum : ∑ i : Fin (Fintype.card Mode), n (e.symm i) = ∑ μ : Mode, n μ :=
        Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
      simpa [Function.comp, hsum] using hn
    · intro n₁ _ n₂ _ h
      ext μ
      have h' := congr_fun h (e μ)
      simpa [Function.comp] using h'
    · intro m hm
      rw [mem_truncatedFockFinset] at hm
      refine ⟨m ∘ e, ?_, by ext i; simp [Function.comp]⟩
      rw [mem_truncatedFockFinset]
      have hsum : ∑ μ : Mode, m (e μ) = ∑ i : Fin (Fintype.card Mode), m i :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      simpa [Function.comp, hsum] using hm
  rw [hbij, card_truncatedFockFinset_fin]

/-- Exact factorial form of Eq. (37) (`main.tex:395`):
`n · M! · N! = (M + N)!` and `n = (M + N)! / (M! · N!)`. -/
theorem card_truncatedFockFinset_factorial (Mode : Type*) [Fintype Mode] [DecidableEq Mode]
    (N : ℕ) :
    (truncatedFockFinset Mode N).card * ((Fintype.card Mode).factorial * N.factorial) =
      (Fintype.card Mode + N).factorial ∧
    (truncatedFockFinset Mode N).card =
      (Fintype.card Mode + N).factorial / ((Fintype.card Mode).factorial * N.factorial) := by
  rw [card_truncatedFockFinset]
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (Fintype.card Mode) N)
  rw [Nat.add_sub_cancel_left] at hfac
  have hmul : Nat.choose (Fintype.card Mode + N) (Fintype.card Mode) *
      ((Fintype.card Mode).factorial * N.factorial) = (Fintype.card Mode + N).factorial := by
    rw [← mul_assoc]; exact hfac
  refine ⟨hmul, ?_⟩
  have hpos : 0 < (Fintype.card Mode).factorial * N.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- Paper's concrete truncation parameters (`main.tex:405`): for `M = 2` modes and `N = 4`
maximum bosons, `n = 15`, `minQubitCount 15 = 4`, and `15 ≤ 2^4 = 16`. -/
theorem truncatedFock_twoMode_four_card :
    (truncatedFockFinset (Fin 2) 4).card = 15 ∧ minQubitCount 15 = 4 ∧ 15 ≤ 2 ^ 4 := by
  rw [card_truncatedFockFinset]
  refine ⟨by decide, ?_, by norm_num⟩
  have hle : minQubitCount 15 ≤ 4 := minQubitCount_le_of_le_pow (by norm_num : 15 ≤ 2 ^ 4)
  have hge : 15 ≤ 2 ^ minQubitCount 15 := le_two_pow_minQubitCount 15
  have hlt : 3 < minQubitCount 15 := by
    by_contra h
    have hle3 : minQubitCount 15 ≤ 3 := Nat.le_of_not_lt h
    have hpow : 2 ^ minQubitCount 15 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle3
    omega
  omega

/-! ### Total Hamiltonian and Truncated Matrix Eq. (38) (`main.tex:399–405`) -/

/-- Total interacting relativistic bosonic Hamiltonian `H = H₀ + V` (Sec. 4, `main.tex:345`). -/
noncomputable def totalHam (p : BosonBoxParams) : Module.End ℂ (BosonicFock (BoxMode p)) :=
  freeHam p + quarticHam p

theorem totalHam_eq (p : BosonBoxParams) : totalHam p = freeHam p + quarticHam p := by
  rfl

/-- Single-mode field-sum operator `X_μ = a_μ + a†_μ`. -/
private noncomputable def fieldSumOp {Mode : Type*} [DecidableEq Mode] (μ : Mode) :
    Module.End ℂ (BosonicFock Mode) :=
  annihilOp μ + createOp μ

private lemma fockInner_fieldSumOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    (u v : BosonicFock Mode) :
    fockInner u (fieldSumOp μ v) = fockInner (fieldSumOp μ u) v := by
  simp only [fieldSumOp, LinearMap.add_apply, fockInner_add_right, fockInner_add_left,
    fockInner_annihilOp, fockInner_createOp]
  ring

/-- Formal self-adjointness of `freeHam p` on `BosonicFock (BoxMode p)`. -/
theorem fockInner_freeHam (p : BosonBoxParams) (u v : BosonicFock (BoxMode p)) :
    fockInner u (freeHam p v) = fockInner (freeHam p u) v := by
  have hswap : ∀ w₁ w₂ : BosonicFock (BoxMode p),
      fockInner w₁ (freeHam p w₂) =
        ∑ μ : BoxMode p, (modeEnergy p μ : ℂ) * fockInner (annihilOp μ w₁) (annihilOp μ w₂) := by
    intro w₁ w₂
    rw [freeHam_eq]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, fockInner_sum_right, fockInner_smul_right]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    exact fockInner_createOp μ w₁ (annihilOp μ w₂)
  rw [hswap u v, fockInner_conj (freeHam p u) v, hswap v u]
  simp only [star_sum, star_mul']
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hr : star (modeEnergy p μ : ℂ) = (modeEnergy p μ : ℂ) := by simp
  rw [hr, ← fockInner_conj]

private lemma boxCoupling_rev (p : BosonBoxParams) (μ ν ξ o : BoxMode p) :
    boxCoupling p o ξ ν μ = boxCoupling p μ ν ξ o := by
  calc boxCoupling p o ξ ν μ
      = boxCoupling p ξ o ν μ := boxCoupling_swap12 p o ξ ν μ
    _ = boxCoupling p ξ ν o μ := boxCoupling_swap23 p ξ o ν μ
    _ = boxCoupling p ξ ν μ o := boxCoupling_swap34 p ξ ν o μ
    _ = boxCoupling p ν ξ μ o := boxCoupling_swap12 p ξ ν μ o
    _ = boxCoupling p ν μ ξ o := boxCoupling_swap23 p ν ξ μ o
    _ = boxCoupling p μ ν ξ o := boxCoupling_swap12 p ν μ ξ o

/-- Formal self-adjointness of `quarticHam p` on `BosonicFock (BoxMode p)`. -/
theorem fockInner_quarticHam (p : BosonBoxParams) (u v : BosonicFock (BoxMode p)) :
    fockInner u (quarticHam p v) = fockInner (quarticHam p u) v := by
  have hterm : ∀ μ ν ξ o : BoxMode p,
      fockInner u ((fieldSumOp μ * fieldSumOp ν * fieldSumOp ξ * fieldSumOp o) v) =
      fockInner ((fieldSumOp o * fieldSumOp ξ * fieldSumOp ν * fieldSumOp μ) u) v := by
    intro μ ν ξ o
    simp only [mul_apply_eq_comp]
    rw [fockInner_fieldSumOp μ, fockInner_fieldSumOp ν, fockInner_fieldSumOp ξ,
      fockInner_fieldSumOp o]
  have hlhs : fockInner u (quarticHam p v) =
      ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
        (boxCoupling p μ ν ξ o : ℂ) *
          fockInner ((fieldSumOp o * fieldSumOp ξ * fieldSumOp ν * fieldSumOp μ) u) v := by
    rw [quarticHam_eq]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, fockInner_sum_right, fockInner_smul_right]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
    congr 1
    exact hterm μ ν ξ o
  have hrhs : fockInner (quarticHam p u) v =
      ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
        (boxCoupling p μ ν ξ o : ℂ) *
          fockInner ((fieldSumOp μ * fieldSumOp ν * fieldSumOp ξ * fieldSumOp o) u) v := by
    rw [fockInner_conj, quarticHam_eq]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, fockInner_sum_right, fockInner_smul_right,
      star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
    congr 1
    exact (fockInner_conj _ v).symm
  rw [hlhs, hrhs]
  have hrev4 : ∀ (F : BoxMode p → BoxMode p → BoxMode p → BoxMode p → ℂ),
      (∑ μ, ∑ ν, ∑ ξ, ∑ o, F μ ν ξ o) = ∑ o, ∑ ξ, ∑ ν, ∑ μ, F μ ν ξ o := by
    intro F
    calc (∑ μ, ∑ ν, ∑ ξ, ∑ o, F μ ν ξ o)
        = ∑ μ, ∑ ν, ∑ o, ∑ ξ, F μ ν ξ o := by
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
      _ = ∑ μ, ∑ o, ∑ ν, ∑ ξ, F μ ν ξ o := by
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ o, ∑ μ, ∑ ν, ∑ ξ, F μ ν ξ o := Finset.sum_comm
      _ = ∑ o, ∑ μ, ∑ ξ, ∑ ν, F μ ν ξ o := by
          refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ o, ∑ ξ, ∑ μ, ∑ ν, F μ ν ξ o := by
          refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_comm
      _ = ∑ o, ∑ ξ, ∑ ν, ∑ μ, F μ ν ξ o := by
          refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_comm
  rw [hrev4]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun ξ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [boxCoupling_rev p o ξ ν μ]

private lemma realValued_annihilOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : ∀ k, (u k).im = 0) (k : Mode → ℕ) :
    (annihilOp μ u k).im = 0 := by
  have heq : annihilOp μ u k = fockInner (fockKet k) (annihilOp μ u) :=
    (fockInner_ket_left k _).symm
  rw [heq, fockInner_annihilOp, createOp_ket, fockInner_smul_left, fockInner_ket_left]
  simp [Complex.mul_im, hu]

private lemma realValued_createOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : ∀ k, (u k).im = 0) (k : Mode → ℕ) :
    (createOp μ u k).im = 0 := by
  have heq : createOp μ u k = fockInner (fockKet k) (createOp μ u) :=
    (fockInner_ket_left k _).symm
  rw [heq, fockInner_createOp, annihilOp_ket]
  split_ifs
  · simp [fockInner_zero_left]
  · rw [fockInner_smul_left, fockInner_ket_left]
    simp [Complex.mul_im, hu]

private lemma realValued_fieldSumOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : ∀ k, (u k).im = 0) (k : Mode → ℕ) :
    (fieldSumOp μ u k).im = 0 := by
  simp only [fieldSumOp, LinearMap.add_apply, Finsupp.add_apply, Complex.add_im,
    realValued_annihilOp μ hu k, realValued_createOp μ hu k, add_zero]

private lemma realValued_ket {Mode : Type*} (n k : Mode → ℕ) :
    (fockKet n k).im = 0 := by
  by_cases h : k = n
  · subst h; rw [← fockInner_ket_left, fockInner_ket_self]; simp
  · rw [← fockInner_ket_left, fockInner_ket_of_ne h]; simp

/-- Every Fock-basis matrix element `⟨n | H | m⟩` of `totalHam p` is purely real. -/
theorem fockInner_totalHam_ket_im_zero (p : BosonBoxParams) (n m : BoxMode p → ℕ) :
    (fockInner (fockKet n) (totalHam p (fockKet m))).im = 0 := by
  rw [totalHam_eq, LinearMap.add_apply, fockInner_add_right, Complex.add_im]
  have hfree : (fockInner (fockKet n) (freeHam p (fockKet m))).im = 0 := by
    rw [freeHam_ket, fockInner_smul_right, fockInner_ket_left]
    simp [Complex.mul_im, realValued_ket m n]
  have hquart : (fockInner (fockKet n) (quarticHam p (fockKet m))).im = 0 := by
    rw [quarticHam_eq]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, fockInner_sum_right, fockInner_smul_right,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦
      Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun o _ ↦ ?_
    have h4 : (((annihilOp μ + createOp μ) * (annihilOp ν + createOp ν) *
        (annihilOp ξ + createOp ξ) * (annihilOp o + createOp o)) (fockKet m) n).im = 0 := by
      simp only [mul_apply_eq_comp]
      exact realValued_fieldSumOp μ
        (realValued_fieldSumOp ν
          (realValued_fieldSumOp ξ
            (realValued_fieldSumOp o (realValued_ket m)))) n
    rw [fockInner_ket_left, Complex.mul_im, h4]
    simp
  rw [hfree, hquart, add_zero]

/-- Matrix representation `a_{i, j} = ⟨n^{(i)} | H | n^{(j)}⟩` of `totalHam p` on any
`n`-element enumeration of the `N`-particle-truncated Fock basis (Sec. 4, Eq. 38,
`main.tex:399–402`). -/
noncomputable def truncatedHamMatrix (p : BosonBoxParams) (N : ℕ) {n : ℕ}
    (e : Fin n ≃ ↥(truncatedFockFinset (BoxMode p) N)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ fockInner (fockKet (e i).val) (totalHam p (fockKet (e j).val))

theorem truncatedHamMatrix_apply (p : BosonBoxParams) (N : ℕ) {n : ℕ}
    (e : Fin n ≃ ↥(truncatedFockFinset (BoxMode p) N)) (i j : Fin n) :
    truncatedHamMatrix p N e i j =
      fockInner (fockKet (e i).val) (totalHam p (fockKet (e j).val)) := by
  rfl

/-- Every entry of `truncatedHamMatrix` is real. -/
theorem truncatedHamMatrix_im_zero (p : BosonBoxParams) (N : ℕ) {n : ℕ}
    (e : Fin n ≃ ↥(truncatedFockFinset (BoxMode p) N)) (i j : Fin n) :
    (truncatedHamMatrix p N e i j).im = 0 :=
  fockInner_totalHam_ket_im_zero p (e i).val (e j).val

/-- `truncatedHamMatrix` is Hermitian (`Aᴴ = A`). -/
theorem truncatedHamMatrix_isHermitian (p : BosonBoxParams) (N : ℕ) {n : ℕ}
    (e : Fin n ≃ ↥(truncatedFockFinset (BoxMode p) N)) :
    (truncatedHamMatrix p N e).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, truncatedHamMatrix_apply]
  rw [← fockInner_conj, totalHam_eq, LinearMap.add_apply, fockInner_add_left,
    ← fockInner_freeHam, ← fockInner_quarticHam, ← fockInner_add_right, ← LinearMap.add_apply,
    ← totalHam_eq]

/-- `truncatedHamMatrix` is real-symmetric (`Aᵀ = A`). -/
theorem truncatedHamMatrix_transpose (p : BosonBoxParams) (N : ℕ) {n : ℕ}
    (e : Fin n ≃ ↥(truncatedFockFinset (BoxMode p) N)) :
    (truncatedHamMatrix p N e)ᵀ = truncatedHamMatrix p N e := by
  ext i j
  have hH := congr_fun (congr_fun (truncatedHamMatrix_isHermitian p N e) i) j
  simp only [conjTranspose_apply, transpose_apply, RCLike.star_def] at hH ⊢
  have him : (truncatedHamMatrix p N e j i).im = 0 := truncatedHamMatrix_im_zero p N e j i
  have hstar : starRingEnd ℂ (truncatedHamMatrix p N e j i) = truncatedHamMatrix p N e j i :=
    Complex.ext rfl (by simp [him])
  rwa [hstar] at hH

/-! ### General First-Order Perturbation Energy `E^{(1)}` (`main.tex:417–420`) -/

/-- **General First-Order Perturbation Energy Theorem (`main.tex:417–420`)**:
for any 3D box parameters `p`, the vacuum expectation value `E^{(1)} = ⟨0 | V | 0⟩` equals
`(3 λ / 4!) ((ħ c)³ / (4 Ω)) ∑_{μ, ξ} (ħ ω_μ ħ ω_ξ)⁻¹ ∏_α (1 + δ_{μ_α, ξ_α} / 2)`,
independent of the Fock-space particle truncation `N`. -/
theorem firstOrderEnergy_eq (p : BosonBoxParams) :
    fockInner (fockKet (0 : BoxMode p → ℕ)) (quarticHam p (fockKet 0)) =
      (((3 * p.lam / 24) * ((p.hbar * p.c_light) ^ 3 / (4 * p.volume)) *
        ∑ μ : BoxMode p, ∑ ξ : BoxMode p,
          (1 / (modeEnergy p μ * modeEnergy p ξ)) *
            (1 + if μ.1 = ξ.1 then (1 : ℝ) / 2 else 0) *
            (1 + if μ.2.1 = ξ.2.1 then (1 : ℝ) / 2 else 0) *
            (1 + if μ.2.2 = ξ.2.2 then (1 : ℝ) / 2 else 0) : ℝ) : ℂ) := by
  rw [quarticHam_eq_normal, quarticHamNormal_eq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    fockInner_sum_right, fockInner_smul_right, fockInner_add_right,
    one_apply_eq_self, mul_apply_eq_comp, annihilOp_vacuum, map_zero,
    fockInner_zero_right, fockInner_ket_self, mul_one, mul_zero, add_zero]
  have hcc : ∀ ξ o : BoxMode p,
      fockInner (fockKet (0 : BoxMode p → ℕ)) (createOp ξ (createOp o (fockKet 0))) = 0 := by
    intro ξ o; rw [fockInner_createOp, annihilOp_vacuum, fockInner_zero_left]
  have hcccc : ∀ μ ν ξ o : BoxMode p,
      fockInner (fockKet (0 : BoxMode p → ℕ))
        (createOp μ (createOp ν (createOp ξ (createOp o (fockKet 0))))) = 0 := by
    intro μ ν ξ o; rw [fockInner_createOp, annihilOp_vacuum, fockInner_zero_left]
  have hsum4 :
      (∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
        (boxCoupling p μ ν ξ o : ℂ) * (if μ = ν ∧ ξ = o then (3 : ℂ) else 0)) =
      ∑ μ : BoxMode p, ∑ ξ : BoxMode p, (3 * boxCoupling p μ μ ξ ξ : ℂ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_eq_single μ]
    · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Finset.sum_eq_single ξ]
      · simp [mul_comm]
      · intro o _ ho; simp [Ne.symm ho]
      · intro h; exact (h (Finset.mem_univ ξ)).elim
    · intro ν _ hν
      refine Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun o _ ↦ ?_
      simp [Ne.symm hν]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  simp_rw [hcc, hcccc, mul_zero, add_zero]
  rw [hsum4]
  have hpair : ∀ μ ξ : BoxMode p,
      3 * boxCoupling p μ μ ξ ξ =
        (3 * p.lam / 24) * ((p.hbar * p.c_light) ^ 3 / (4 * p.volume)) *
          ((1 / (modeEnergy p μ * modeEnergy p ξ)) *
            (1 + if μ.1 = ξ.1 then (1 : ℝ) / 2 else 0) *
            (1 + if μ.2.1 = ξ.2.1 then (1 : ℝ) / 2 else 0) *
            (1 + if μ.2.2 = ξ.2.2 then (1 : ℝ) / 2 else 0)) := by
    intro μ ξ
    rw [boxCoupling_eq]
    have hsqrt : Real.sqrt (modeEnergy p μ * modeEnergy p μ * modeEnergy p ξ * modeEnergy p ξ) =
        modeEnergy p μ * modeEnergy p ξ := by
      have hsq : modeEnergy p μ * modeEnergy p μ * modeEnergy p ξ * modeEnergy p ξ =
          (modeEnergy p μ * modeEnergy p ξ) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos (modeEnergy_pos p μ) (modeEnergy_pos p ξ)))]
    rw [hsqrt,
      fourSineSum_pair (Nat.succ_pos μ.1.val) (Nat.succ_pos ξ.1.val),
      fourSineSum_pair (Nat.succ_pos μ.2.1.val) (Nat.succ_pos ξ.2.1.val),
      fourSineSum_pair (Nat.succ_pos μ.2.2.val) (Nat.succ_pos ξ.2.2.val)]
    have hx : ((if μ.1.val + 1 = ξ.1.val + 1 then (6 : ℤ) else 4 : ℤ) : ℝ) =
        4 * (1 + if μ.1 = ξ.1 then (1 : ℝ) / 2 else 0) := by
      by_cases h : μ.1 = ξ.1
      · rw [h]; simp; norm_num
      · have hv : μ.1.val ≠ ξ.1.val := fun he ↦ h (Fin.ext he)
        simp [h, hv]
    have hy : ((if μ.2.1.val + 1 = ξ.2.1.val + 1 then (6 : ℤ) else 4 : ℤ) : ℝ) =
        4 * (1 + if μ.2.1 = ξ.2.1 then (1 : ℝ) / 2 else 0) := by
      by_cases h : μ.2.1 = ξ.2.1
      · rw [h]; simp; norm_num
      · have hv : μ.2.1.val ≠ ξ.2.1.val := fun he ↦ h (Fin.ext he)
        simp [h, hv]
    have hz : ((if μ.2.2.val + 1 = ξ.2.2.val + 1 then (6 : ℤ) else 4 : ℤ) : ℝ) =
        4 * (1 + if μ.2.2 = ξ.2.2 then (1 : ℝ) / 2 else 0) := by
      by_cases h : μ.2.2 = ξ.2.2
      · rw [h]; simp; norm_num
      · have hv : μ.2.2.val ≠ ξ.2.2.val := fun he ↦ h (Fin.ext he)
        simp [h, hv]
    rw [hx, hy, hz]
    have hV : p.volume ≠ 0 := ne_of_gt p.volume_pos
    have hE1 : modeEnergy p μ ≠ 0 := ne_of_gt (modeEnergy_pos p μ)
    have hE2 : modeEnergy p ξ ≠ 0 := ne_of_gt (modeEnergy_pos p ξ)
    field_simp [hV, hE1, hE2]
  have hreal :
      (∑ μ : BoxMode p, ∑ ξ : BoxMode p, 3 * boxCoupling p μ μ ξ ξ) =
      (3 * p.lam / 24) * ((p.hbar * p.c_light) ^ 3 / (4 * p.volume)) *
        ∑ μ : BoxMode p, ∑ ξ : BoxMode p,
          (1 / (modeEnergy p μ * modeEnergy p ξ)) *
            (1 + if μ.1 = ξ.1 then (1 : ℝ) / 2 else 0) *
            (1 + if μ.2.1 = ξ.2.1 then (1 : ℝ) / 2 else 0) *
            (1 + if μ.2.2 = ξ.2.2 then (1 : ℝ) / 2 else 0) := by
    simp_rw [hpair, ← Finset.mul_sum]
  rw [← hreal]
  push_cast
  rfl

/-! ### Two-Mode Massless Box Specialization (`main.tex:405, 421–425`) -/

/-- Two-mode massless bosonic box (`2L × L × L`, `M_x = 2`, `M_y = M_z = 1`, `m = 0`)
from Section 4 (`main.tex:405, 421–425`). -/
def twoModeBox (L hbar c lam : ℝ) (hL : 0 < L) (hhbar : 0 < hbar) (hc : 0 < c) :
    BosonBoxParams where
  M_x := 2
  M_y := 1
  M_z := 1
  hM_x := by decide
  hM_y := by decide
  hM_z := by decide
  L_x := 2 * L
  L_y := L
  L_z := L
  hL_x := by linarith
  hL_y := hL
  hL_z := hL
  hbar := hbar
  c_light := c
  mass := 0
  lam := lam
  hhbar := hhbar
  hc := hc
  hmass := le_rfl

/-- Mode 1 `(1, 1, 1)` of `twoModeBox`. -/
def twoMode1 {L hbar c lam : ℝ} {hL : 0 < L} {hhbar : 0 < hbar} {hc : 0 < c} :
    BoxMode (twoModeBox L hbar c lam hL hhbar hc) :=
  (⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)

/-- Mode 2 `(2, 1, 1)` of `twoModeBox`. -/
def twoMode2 {L hbar c lam : ℝ} {hL : 0 < L} {hhbar : 0 < hbar} {hc : 0 < c} :
    BoxMode (twoModeBox L hbar c lam hL hhbar hc) :=
  (⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)

theorem twoMode1_ne_twoMode2 {L hbar c lam : ℝ} {hL : 0 < L} {hhbar : 0 < hbar} {hc : 0 < c} :
    (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) ≠ twoMode2 := by
  intro h
  have := congrArg (fun x ↦ x.1.val) h
  simp [twoMode1, twoMode2] at this

private lemma twoMode_eq_one_or_two {L hbar c lam : ℝ} {hL : 0 < L} {hhbar : 0 < hbar}
    {hc : 0 < c} (μ : BoxMode (twoModeBox L hbar c lam hL hhbar hc)) :
    μ = twoMode1 ∨ μ = twoMode2 := by
  rcases μ with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  change x < 2 at hx; change y < 1 at hy; change z < 1 at hz
  have hy0 : y = 0 := by omega
  have hz0 : z = 0 := by omega
  subst hy0; subst hz0
  interval_cases x
  · left; rfl
  · right; rfl

/-- Exact scaled energy of mode 1 (`main.tex:425`): `ħ ω₁ L = (3 π / 2) ħ c`. -/
theorem twoMode_energy1 {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar) (hc : 0 < c) :
    modeEnergy (twoModeBox L hbar c lam hL hhbar hc) twoMode1 * L =
      (3 * Real.pi / 2) * (hbar * c) := by
  rw [modeEnergy_eq, waveVecSq_eq]
  simp only [twoModeBox, twoMode1, zero_add, Nat.cast_one, one_mul, zero_mul, sq, zero_add]
  have hval : (hbar * c) * (hbar * c) *
      ((Real.pi / (2 * L)) * (Real.pi / (2 * L)) + (Real.pi / L) * (Real.pi / L) +
        (Real.pi / L) * (Real.pi / L)) + 0 =
      ((3 * Real.pi / 2) * (hbar * c) / L) ^ 2 := by
    field_simp [ne_of_gt hL]; ring
  rw [hval, Real.sqrt_sq (by positivity)]
  field_simp [ne_of_gt hL]

/-- Exact scaled energy of mode 2 (`main.tex:425`): `ħ ω₂ L = √3 π ħ c`. -/
theorem twoMode_energy2 {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar) (hc : 0 < c) :
    modeEnergy (twoModeBox L hbar c lam hL hhbar hc) twoMode2 * L =
      Real.sqrt 3 * Real.pi * (hbar * c) := by
  rw [modeEnergy_eq, waveVecSq_eq]
  simp only [twoModeBox, twoMode2, zero_add, Nat.cast_one, one_mul, zero_mul, sq, zero_add]
  have h2cast : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2cast]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hval : (hbar * c) * (hbar * c) *
      (((2 : ℝ) * Real.pi / (2 * L)) * ((2 : ℝ) * Real.pi / (2 * L)) +
        (Real.pi / L) * (Real.pi / L) + (Real.pi / L) * (Real.pi / L)) + 0 =
      (Real.sqrt 3 * Real.pi * (hbar * c) / L) ^ 2 := by
    have hne : L ≠ 0 := ne_of_gt hL
    have h3 : (Real.sqrt 3 * Real.pi * (hbar * c) / L) ^ 2 =
        (Real.sqrt 3 * Real.sqrt 3) * (Real.pi * (hbar * c) / L) ^ 2 := by ring
    rw [h3, hsq3]
    field_simp [hne]
    ring
  rw [hval, Real.sqrt_sq (by positivity)]
  field_simp [ne_of_gt hL]

/-- Numerical brackets for the scaled mode energies in natural units (`main.tex:425`):
`4.712 < 3 π / 2 < 4.713` and `5.441 < √3 π < 5.442`. -/
theorem twoMode_energy_natural_bounds :
    (4.712 : ℝ) < 3 * Real.pi / 2 ∧ 3 * Real.pi / 2 < 4.713 ∧
    (5.441 : ℝ) < Real.sqrt 3 * Real.pi ∧ Real.sqrt 3 * Real.pi < 5.442 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · nlinarith [Real.pi_pos, Real.sqrt_nonneg 3]
  · nlinarith [Real.pi_pos, Real.sqrt_nonneg 3]

/-! ### Exact 57 Nonzero Matrix Elements of the Two-Mode `N = 4` Hamiltonian (`main.tex:405`) -/

private def IsNonnegReal {Mode : Type*} (u : BosonicFock Mode) : Prop :=
  ∀ k, (u k).im = 0 ∧ 0 ≤ (u k).re

private lemma isNonnegReal_ket {Mode : Type*} (n : Mode → ℕ) :
    IsNonnegReal (fockKet n) := by
  intro k
  by_cases h : k = n
  · subst h
    rw [← fockInner_ket_left, fockInner_ket_self]
    simp
  · rw [← fockInner_ket_left, fockInner_ket_of_ne h]
    simp

private lemma isNonnegReal_add {Mode : Type*} {u v : BosonicFock Mode}
    (hu : IsNonnegReal u) (hv : IsNonnegReal v) : IsNonnegReal (u + v) := fun k ↦
  ⟨by simp [(hu k).1, (hv k).1], by simp; linarith [(hu k).2, (hv k).2]⟩

private lemma isNonnegReal_smul_real {Mode : Type*} {c : ℝ} (hc : 0 ≤ c) {u : BosonicFock Mode}
    (hu : IsNonnegReal u) : IsNonnegReal ((c : ℂ) • u) := fun k ↦
  ⟨by simp [Complex.mul_im, (hu k).1], by
    simp only [Finsupp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hu k).2⟩

private lemma fieldSumOp_apply_eq {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    (u : BosonicFock Mode) (k : Mode → ℕ) :
    fieldSumOp μ u k =
      (if k μ = 0 then 0
       else (Real.sqrt (k μ : ℝ) : ℂ) * u (Function.update k μ (k μ - 1))) +
      (Real.sqrt ((k μ + 1 : ℕ) : ℝ) : ℂ) * u (Function.update k μ (k μ + 1)) := by
  rw [← fockInner_ket_left, fockInner_fieldSumOp, fieldSumOp, LinearMap.add_apply,
    annihilOp_ket, createOp_ket, fockInner_add_left, fockInner_smul_left, fockInner_ket_left,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  split_ifs
  · rw [fockInner_zero_left]
  · rw [fockInner_smul_left, fockInner_ket_left, Complex.star_def, Complex.conj_ofReal]

private lemma isNonnegReal_fieldSumOp {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : IsNonnegReal u) : IsNonnegReal (fieldSumOp μ u) := by
  intro k
  rw [fieldSumOp_apply_eq]
  split_ifs
  · refine ⟨by simp [Complex.mul_im, (hu _).1], ?_⟩
    simp only [zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (hu _).2
  · refine ⟨by simp [Complex.mul_im, (hu _).1], ?_⟩
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hu _).2)
      (mul_nonneg (Real.sqrt_nonneg _) (hu _).2)

private lemma fieldSumOp_re_pos_iff {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : IsNonnegReal u) (k : Mode → ℕ) :
    0 < (fieldSumOp μ u k).re ↔
      (0 < k μ ∧ 0 < (u (Function.update k μ (k μ - 1))).re) ∨
      0 < (u (Function.update k μ (k μ + 1))).re := by
  rw [fieldSumOp_apply_eq]
  have hs1 : 0 < Real.sqrt ((k μ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  by_cases hk0 : k μ = 0
  · rw [hk0] at hs1
    simp only [hk0, ↓reduceIte, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, lt_self_iff_false, false_and, false_or]
    exact mul_pos_iff_of_pos_left hs1
  · have hkpos : 0 < k μ := Nat.pos_of_ne_zero hk0
    have hs0 : 0 < Real.sqrt (k μ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    simp only [hk0, ↓reduceIte, hkpos, true_and, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnn1 : 0 ≤ Real.sqrt (k μ : ℝ) * (u (Function.update k μ (k μ - 1))).re :=
      mul_nonneg (le_of_lt hs0) (hu _).2
    have hnn2 : 0 ≤ Real.sqrt ((k μ + 1 : ℕ) : ℝ) * (u (Function.update k μ (k μ + 1))).re :=
      mul_nonneg (le_of_lt hs1) (hu _).2
    constructor
    · intro h
      by_cases h1 : 0 < (u (Function.update k μ (k μ - 1))).re
      · exact Or.inl h1
      · right
        have h10 : (u (Function.update k μ (k μ - 1))).re = 0 :=
          le_antisymm (not_lt.mp h1) (hu _).2
        rw [h10, mul_zero, zero_add] at h
        exact (mul_pos_iff_of_pos_left hs1).mp h
    · rintro (h1 | h2)
      · have := mul_pos hs0 h1; linarith
      · have := mul_pos hs1 h2; linarith

private lemma fieldSumOp_sq_re_pos_iff {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : IsNonnegReal u) (k : Mode → ℕ) :
    0 < ((fieldSumOp μ ^ 2) u k).re ↔
      ∃ j : ℕ, j % 2 = k μ % 2 ∧ Int.natAbs ((j : ℤ) - (k μ : ℤ)) ≤ 2 ∧
        0 < (u (Function.update k μ j)).re := by
  have hsq : (fieldSumOp μ ^ 2) u = fieldSumOp μ (fieldSumOp μ u) := by
    rw [sq, mul_apply_eq_comp]
  rw [hsq, fieldSumOp_re_pos_iff μ (isNonnegReal_fieldSumOp μ hu) k,
    fieldSumOp_re_pos_iff μ hu, fieldSumOp_re_pos_iff μ hu]
  simp only [Function.update_self, Function.update_idem]
  constructor
  · rintro (⟨hk0, ⟨hk1, h⟩ | h⟩ | ⟨_, h⟩ | h)
    · refine ⟨k μ - 1 - 1, by omega, by omega, h⟩
    · refine ⟨k μ, by omega, by omega, ?_⟩
      have heq : k μ - 1 + 1 = k μ := by omega
      rwa [heq] at h
    · refine ⟨k μ, by omega, by omega, ?_⟩
      simpa using h
    · refine ⟨k μ + 1 + 1, by omega, by omega, h⟩
  · rintro ⟨j, hmod, hdist, hpos⟩
    by_cases hj : j = k μ
    · subst hj
      right; left
      refine ⟨by omega, ?_⟩
      simpa using hpos
    · by_cases hlt : j < k μ
      · have hjeq : j = k μ - 1 - 1 := by omega
        left
        refine ⟨by omega, Or.inl ⟨by omega, hjeq ▸ hpos⟩⟩
      · have hjeq : j = k μ + 1 + 1 := by omega
        right; right
        exact hjeq ▸ hpos

private lemma fieldSumOp_pow4_re_pos_iff {Mode : Type*} [DecidableEq Mode] (μ : Mode)
    {u : BosonicFock Mode} (hu : IsNonnegReal u) (k : Mode → ℕ) :
    0 < ((fieldSumOp μ ^ 4) u k).re ↔
      ∃ j : ℕ, j % 2 = k μ % 2 ∧ Int.natAbs ((j : ℤ) - (k μ : ℤ)) ≤ 4 ∧
        0 < (u (Function.update k μ j)).re := by
  have h4 : (fieldSumOp μ ^ 4) u = (fieldSumOp μ ^ 2) ((fieldSumOp μ ^ 2) u) := by
    have hp : (fieldSumOp μ : Module.End ℂ (BosonicFock Mode)) ^ 4 =
        fieldSumOp μ ^ 2 * fieldSumOp μ ^ 2 := by rw [← pow_add]
    rw [hp, mul_apply_eq_comp]
  have hu2 : IsNonnegReal ((fieldSumOp μ ^ 2) u) := by
    rw [sq, mul_apply_eq_comp]
    exact isNonnegReal_fieldSumOp μ (isNonnegReal_fieldSumOp μ hu)
  rw [h4, fieldSumOp_sq_re_pos_iff μ hu2 k]
  constructor
  · rintro ⟨j₁, hm1, hd1, h1⟩
    rw [fieldSumOp_sq_re_pos_iff μ hu] at h1
    rcases h1 with ⟨j₂, hm2, hd2, h2⟩
    simp only [Function.update_self, Function.update_idem] at hm2 hd2 h2
    exact ⟨j₂, by omega, by omega, h2⟩
  · rintro ⟨j, hm, hd, hpos⟩
    have hex : ∃ m : ℕ, m % 2 = k μ % 2 ∧ Int.natAbs ((m : ℤ) - (k μ : ℤ)) ≤ 2 ∧
        Int.natAbs ((j : ℤ) - (m : ℤ)) ≤ 2 := by
      by_cases h1 : Int.natAbs ((j : ℤ) - (k μ : ℤ)) ≤ 2
      · exact ⟨k μ, rfl, by omega, h1⟩
      · by_cases hlt : j < k μ
        · exact ⟨k μ - 2, by omega, by omega, by omega⟩
        · exact ⟨k μ + 2, by omega, by omega, by omega⟩
    rcases hex with ⟨m, hmm, hdm, hdj⟩
    refine ⟨m, hmm, hdm, ?_⟩
    rw [fieldSumOp_sq_re_pos_iff μ hu]
    simp only [Function.update_self, Function.update_idem]
    exact ⟨j, by omega, hdj, hpos⟩

private lemma twoMode_quarticHam_decomp {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) :
    let p := twoModeBox L hbar c lam hL hhbar hc
    quarticHam p =
      (boxCoupling p twoMode1 twoMode1 twoMode1 twoMode1 : ℂ) • (fieldSumOp twoMode1 ^ 4) +
      (boxCoupling p twoMode2 twoMode2 twoMode2 twoMode2 : ℂ) • (fieldSumOp twoMode2 ^ 4) +
      (6 * boxCoupling p twoMode1 twoMode1 twoMode2 twoMode2 : ℂ) •
        (fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2) := by
  intro p
  have hcomm : fieldSumOp (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode2 = fieldSumOp twoMode2 * fieldSumOp twoMode1 := by
    have hne := twoMode1_ne_twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)
    have h1 := comm_annihilOp_createOp
      (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) twoMode2
    have h2 := comm_annihilOp_createOp
      (twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) twoMode1
    simp only [hne, Ne.symm hne, ↓reduceIte] at h1 h2
    have h1' : annihilOp (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
        createOp twoMode2 = createOp twoMode2 * annihilOp twoMode1 := sub_eq_zero.mp h1
    have h2' : annihilOp (twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
        createOp twoMode1 = createOp twoMode1 * annihilOp twoMode2 := sub_eq_zero.mp h2
    have h3 := comm_annihilOp_annihilOp
      (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) twoMode2
    have h4 := comm_createOp_createOp
      (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) twoMode2
    simp only [fieldSumOp, mul_add, add_mul, h1', ← h2', h3, h4]
    abel
  have huniv : (Finset.univ : Finset (BoxMode p)) = {twoMode1, twoMode2} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact twoMode_eq_one_or_two μ
  have hne : (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) ≠ twoMode2 :=
    twoMode1_ne_twoMode2
  have hsum2 : ∀ (f : BoxMode p → Module.End ℂ (BosonicFock (BoxMode p))),
      ∑ μ : BoxMode p, f μ = f twoMode1 + f twoMode2 := fun f ↦ by
    rw [huniv, Finset.sum_pair hne]
  have hodd1 : boxCoupling p twoMode1 twoMode1 twoMode1 twoMode2 = 0 := by
    rw [boxCoupling_eq]
    have h0 : fourSineSum 1 1 1 2 = 0 := fourSineSum_eq_zero_of_odd (by decide)
    simp [twoMode1, twoMode2, h0]
  have hodd2 : boxCoupling p twoMode1 twoMode2 twoMode2 twoMode2 = 0 := by
    rw [boxCoupling_eq]
    have h0 : fourSineSum 1 2 2 2 = 0 := fourSineSum_eq_zero_of_odd (by decide)
    simp [twoMode1, twoMode2, h0]
  have hv_1121 : boxCoupling p twoMode1 twoMode1 twoMode2 twoMode1 = 0 := by
    rw [boxCoupling_swap34]; exact hodd1
  have hv_1211 : boxCoupling p twoMode1 twoMode2 twoMode1 twoMode1 = 0 := by
    rw [boxCoupling_swap23]; exact hv_1121
  have hv_2111 : boxCoupling p twoMode2 twoMode1 twoMode1 twoMode1 = 0 := by
    rw [boxCoupling_swap12]; exact hv_1211
  have hv_2122 : boxCoupling p twoMode2 twoMode1 twoMode2 twoMode2 = 0 := by
    rw [boxCoupling_swap12]; exact hodd2
  have hv_2212 : boxCoupling p twoMode2 twoMode2 twoMode1 twoMode2 = 0 := by
    rw [boxCoupling_swap23]; exact hv_2122
  have hv_2221 : boxCoupling p twoMode2 twoMode2 twoMode2 twoMode1 = 0 := by
    rw [boxCoupling_swap34]; exact hv_2212
  have hv_1212 : boxCoupling p twoMode1 twoMode2 twoMode1 twoMode2 =
      boxCoupling p twoMode1 twoMode1 twoMode2 twoMode2 := boxCoupling_swap23 p _ _ _ _
  have hv_1221 : boxCoupling p twoMode1 twoMode2 twoMode2 twoMode1 =
      boxCoupling p twoMode1 twoMode1 twoMode2 twoMode2 :=
    (boxCoupling_swap34 p _ _ _ _).trans hv_1212
  have hv_2112 : boxCoupling p twoMode2 twoMode1 twoMode1 twoMode2 =
      boxCoupling p twoMode1 twoMode1 twoMode2 twoMode2 :=
    (boxCoupling_swap12 p _ _ _ _).trans hv_1212
  have hv_2121 : boxCoupling p twoMode2 twoMode1 twoMode2 twoMode1 =
      boxCoupling p twoMode1 twoMode1 twoMode2 twoMode2 :=
    (boxCoupling_swap34 p _ _ _ _).trans hv_2112
  have hv_2211 : boxCoupling p twoMode2 twoMode2 twoMode1 twoMode1 =
      boxCoupling p twoMode1 twoMode1 twoMode2 twoMode2 :=
    (boxCoupling_swap23 p _ _ _ _).trans hv_2121
  have hop1 : fieldSumOp (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode1 * fieldSumOp twoMode1 * fieldSumOp twoMode1 =
      fieldSumOp twoMode1 ^ 4 := by simp only [pow_succ, pow_zero, one_mul]
  have hop2 : fieldSumOp (twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode2 * fieldSumOp twoMode2 * fieldSumOp twoMode2 =
      fieldSumOp twoMode2 ^ 4 := by simp only [pow_succ, pow_zero, one_mul]
  have h12_1 : fieldSumOp (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode1 * fieldSumOp twoMode2 * fieldSumOp twoMode2 =
      fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2 := by
    simp only [sq, mul_assoc]
  have h12_2 : fieldSumOp (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode2 * fieldSumOp twoMode1 * fieldSumOp twoMode2 =
      fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2 := by
    calc _ = fieldSumOp twoMode1 * (fieldSumOp twoMode2 * fieldSumOp twoMode1) *
          fieldSumOp twoMode2 := by noncomm_ring
      _ = fieldSumOp twoMode1 * (fieldSumOp twoMode1 * fieldSumOp twoMode2) *
          fieldSumOp twoMode2 := by rw [← hcomm]
      _ = _ := by simp only [sq, mul_assoc]
  have h12_3 : fieldSumOp (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode2 * fieldSumOp twoMode2 * fieldSumOp twoMode1 =
      fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2 := by
    calc _ = fieldSumOp twoMode1 * fieldSumOp twoMode2 *
          (fieldSumOp twoMode2 * fieldSumOp twoMode1) := by noncomm_ring
      _ = fieldSumOp twoMode1 * fieldSumOp twoMode2 *
          (fieldSumOp twoMode1 * fieldSumOp twoMode2) := by rw [← hcomm]
      _ = _ := by rw [← mul_assoc, h12_2]
  have h12_4 : fieldSumOp (twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode1 * fieldSumOp twoMode1 * fieldSumOp twoMode2 =
      fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2 := by
    rw [← hcomm, h12_2]
  have h12_5 : fieldSumOp (twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode1 * fieldSumOp twoMode2 * fieldSumOp twoMode1 =
      fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2 := by
    rw [← hcomm, h12_3]
  have h12_6 : fieldSumOp (twoMode2 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) *
      fieldSumOp twoMode2 * fieldSumOp twoMode1 * fieldSumOp twoMode1 =
      fieldSumOp twoMode1 ^ 2 * fieldSumOp twoMode2 ^ 2 := by
    calc _ = fieldSumOp twoMode2 * (fieldSumOp twoMode2 * fieldSumOp twoMode1) *
          fieldSumOp twoMode1 := by noncomm_ring
      _ = fieldSumOp twoMode2 * (fieldSumOp twoMode1 * fieldSumOp twoMode2) *
          fieldSumOp twoMode1 := by rw [← hcomm]
      _ = _ := by rw [← mul_assoc, h12_5]
  rw [quarticHam_eq]
  change ∑ μ : BoxMode p, ∑ ν : BoxMode p, ∑ ξ : BoxMode p, ∑ o : BoxMode p,
      (boxCoupling p μ ν ξ o : ℂ) • (fieldSumOp μ * fieldSumOp ν * fieldSumOp ξ * fieldSumOp o) = _
  simp_rw [hsum2]
  rw [hodd1, hodd2, hv_1121, hv_1211, hv_2111, hv_2122, hv_2212, hv_2221,
    hv_1212, hv_1221, hv_2112, hv_2121, hv_2211,
    hop1, hop2, h12_1, h12_2, h12_3, h12_4, h12_5, h12_6]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  module

/-- Decidable connectivity relation characterizing the exact nonzero support of the two-mode
Hamiltonian for `λ > 0`. -/
def twoModeConnected (a₁ a₂ b₁ b₂ : ℕ) : Prop :=
  a₁ % 2 = b₁ % 2 ∧ a₂ % 2 = b₂ % 2 ∧
    ((a₁ ≤ b₁ + 2 ∧ b₁ ≤ a₁ + 2 ∧ a₂ ≤ b₂ + 2 ∧ b₂ ≤ a₂ + 2) ∨
     (a₁ ≤ b₁ + 4 ∧ b₁ ≤ a₁ + 4 ∧ a₂ = b₂) ∨
     (a₁ = b₁ ∧ a₂ ≤ b₂ + 4 ∧ b₂ ≤ a₂ + 4))

private def twoModeConnectedBool (a₁ a₂ b₁ b₂ : ℕ) : Bool :=
  (a₁ % 2 == b₁ % 2) && (a₂ % 2 == b₂ % 2) &&
    ((a₁ ≤ b₁ + 2 && b₁ ≤ a₁ + 2 && a₂ ≤ b₂ + 2 && b₂ ≤ a₂ + 2) ||
     (a₁ ≤ b₁ + 4 && b₁ ≤ a₁ + 4 && a₂ == b₂) ||
     (a₁ == b₁ && a₂ ≤ b₂ + 4 && b₂ ≤ a₂ + 4))

private lemma twoModeConnected_iff_bool (a₁ a₂ b₁ b₂ : ℕ) :
    twoModeConnected a₁ a₂ b₁ b₂ ↔ twoModeConnectedBool a₁ a₂ b₁ b₂ = true := by
  simp [twoModeConnected, twoModeConnectedBool, and_assoc, or_assoc]

/-- Exact characterization of the nonzero Fock-basis matrix elements of `twoModeBox` for every
`λ > 0` (`L, ħ, c > 0`): `⟨n | H | m⟩ ≠ 0 ↔ twoModeConnected (n 1) (n 2) (m 1) (m 2)`. -/
theorem twoMode_totalHam_ne_zero_iff {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) (hlam : 0 < lam)
    (n m : BoxMode (twoModeBox L hbar c lam hL hhbar hc) → ℕ) :
    fockInner (fockKet n) (totalHam (twoModeBox L hbar c lam hL hhbar hc) (fockKet m)) ≠ 0 ↔
      twoModeConnected (n twoMode1) (n twoMode2) (m twoMode1) (m twoMode2) := by
  let p := twoModeBox L hbar c lam hL hhbar hc
  let μ₁ : BoxMode p := twoMode1
  let μ₂ : BoxMode p := twoMode2
  let X₁ : Module.End ℂ (BosonicFock (BoxMode p)) := fieldSumOp μ₁
  let X₂ : Module.End ℂ (BosonicFock (BoxMode p)) := fieldSumOp μ₂
  have hne : μ₁ ≠ μ₂ := twoMode1_ne_twoMode2
  have hp_lam : 0 < p.lam := hlam
  have hp_hbar : 0 < p.hbar := hhbar
  have hp_c : 0 < p.c_light := hc
  have hvol : 0 < p.volume := p.volume_pos
  have hE1 : 0 < modeEnergy p μ₁ := modeEnergy_pos p μ₁
  have hE2 : 0 < modeEnergy p μ₂ := modeEnergy_pos p μ₂
  have hv11 : 0 < boxCoupling p μ₁ μ₁ μ₁ μ₁ := by
    rw [boxCoupling_eq]
    have h6 : fourSineSum 1 1 1 1 = 6 := fourSineSum_pair (by decide) (by decide)
    change 0 < (p.lam / 24) * (1 / p.volume) * (p.hbar * p.c_light / 4) ^ 3 *
      (1 / (4 * Real.sqrt (modeEnergy p μ₁ * modeEnergy p μ₁ *
        modeEnergy p μ₁ * modeEnergy p μ₁))) *
      (fourSineSum 1 1 1 1 : ℝ) * (fourSineSum 1 1 1 1 : ℝ) * (fourSineSum 1 1 1 1 : ℝ)
    rw [h6]; norm_num; positivity
  have hv22 : 0 < boxCoupling p μ₂ μ₂ μ₂ μ₂ := by
    rw [boxCoupling_eq]
    have h6a : fourSineSum 2 2 2 2 = 6 := fourSineSum_pair (by decide) (by decide)
    have h6b : fourSineSum 1 1 1 1 = 6 := fourSineSum_pair (by decide) (by decide)
    change 0 < (p.lam / 24) * (1 / p.volume) * (p.hbar * p.c_light / 4) ^ 3 *
      (1 / (4 * Real.sqrt (modeEnergy p μ₂ * modeEnergy p μ₂ *
        modeEnergy p μ₂ * modeEnergy p μ₂))) *
      (fourSineSum 2 2 2 2 : ℝ) * (fourSineSum 1 1 1 1 : ℝ) * (fourSineSum 1 1 1 1 : ℝ)
    rw [h6a, h6b]; norm_num; positivity
  have hv12 : 0 < boxCoupling p μ₁ μ₁ μ₂ μ₂ := by
    rw [boxCoupling_eq]
    have h4 : fourSineSum 1 1 2 2 = 4 := fourSineSum_pair (by decide) (by decide)
    have h6 : fourSineSum 1 1 1 1 = 6 := fourSineSum_pair (by decide) (by decide)
    change 0 < (p.lam / 24) * (1 / p.volume) * (p.hbar * p.c_light / 4) ^ 3 *
      (1 / (4 * Real.sqrt (modeEnergy p μ₁ * modeEnergy p μ₁ *
        modeEnergy p μ₂ * modeEnergy p μ₂))) *
      (fourSineSum 1 1 2 2 : ℝ) * (fourSineSum 1 1 1 1 : ℝ) * (fourSineSum 1 1 1 1 : ℝ)
    rw [h4, h6]; norm_num; positivity
  have hket_nn : IsNonnegReal (fockKet m) := isNonnegReal_ket m
  have hf_nn : IsNonnegReal (freeHam p (fockKet m)) := by
    rw [freeHam_ket]
    have hc_eq : (∑ μ : BoxMode p, (modeEnergy p μ * (m μ : ℝ) : ℂ)) =
        ((∑ μ : BoxMode p, modeEnergy p μ * (m μ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc_eq]
    exact isNonnegReal_smul_real
      (Finset.sum_nonneg fun μ _ ↦ mul_nonneg (le_of_lt (modeEnergy_pos p μ)) (Nat.cast_nonneg _))
      hket_nn
  have hx1_2 : IsNonnegReal ((X₁ ^ 2) (fockKet m)) := by
    rw [sq, mul_apply_eq_comp]
    exact isNonnegReal_fieldSumOp μ₁ (isNonnegReal_fieldSumOp μ₁ hket_nn)
  have hx2_2 : IsNonnegReal ((X₂ ^ 2) (fockKet m)) := by
    rw [sq, mul_apply_eq_comp]
    exact isNonnegReal_fieldSumOp μ₂ (isNonnegReal_fieldSumOp μ₂ hket_nn)
  have hx1_4 : IsNonnegReal ((X₁ ^ 4) (fockKet m)) := by
    have hp : X₁ ^ 4 = X₁ ^ 2 * X₁ ^ 2 := by rw [← pow_add]
    rw [hp, mul_apply_eq_comp, sq, mul_apply_eq_comp]
    exact isNonnegReal_fieldSumOp μ₁ (isNonnegReal_fieldSumOp μ₁ hx1_2)
  have hx2_4 : IsNonnegReal ((X₂ ^ 4) (fockKet m)) := by
    have hp : X₂ ^ 4 = X₂ ^ 2 * X₂ ^ 2 := by rw [← pow_add]
    rw [hp, mul_apply_eq_comp, sq, mul_apply_eq_comp]
    exact isNonnegReal_fieldSumOp μ₂ (isNonnegReal_fieldSumOp μ₂ hx2_2)
  have hx12 : IsNonnegReal ((X₁ ^ 2 * X₂ ^ 2) (fockKet m)) := by
    rw [mul_apply_eq_comp, sq, mul_apply_eq_comp]
    exact isNonnegReal_fieldSumOp μ₁ (isNonnegReal_fieldSumOp μ₁ hx2_2)
  have htot_eq : totalHam p (fockKet m) =
      freeHam p (fockKet m) +
      (boxCoupling p μ₁ μ₁ μ₁ μ₁ : ℂ) • (X₁ ^ 4) (fockKet m) +
      (boxCoupling p μ₂ μ₂ μ₂ μ₂ : ℂ) • (X₂ ^ 4) (fockKet m) +
      ((6 * boxCoupling p μ₁ μ₁ μ₂ μ₂ : ℝ) : ℂ) • (X₁ ^ 2 * X₂ ^ 2) (fockKet m) := by
    rw [totalHam_eq, twoMode_quarticHam_decomp hL hhbar hc]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    abel
  have htot_nn : IsNonnegReal (totalHam p (fockKet m)) := by
    rw [htot_eq]
    exact isNonnegReal_add
      (isNonnegReal_add
        (isNonnegReal_add hf_nn (isNonnegReal_smul_real (le_of_lt hv11) hx1_4))
        (isNonnegReal_smul_real (le_of_lt hv22) hx2_4))
      (isNonnegReal_smul_real (by linarith) hx12)
  have hne_iff_pos : fockInner (fockKet n) (totalHam p (fockKet m)) ≠ 0 ↔
      0 < (totalHam p (fockKet m) n).re := by
    rw [fockInner_ket_left]
    constructor
    · intro hne0
      have hre_ne : (totalHam p (fockKet m) n).re ≠ 0 := fun hre0 ↦
        hne0 (Complex.ext hre0 (htot_nn n).1)
      exact lt_of_le_of_ne (htot_nn n).2 hre_ne.symm
    · intro hpos h0
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
  rw [hne_iff_pos, htot_eq]
  have hket_pos : ∀ k : BoxMode p → ℕ, 0 < (fockKet m k).re ↔ k = m := fun k ↦ by
    by_cases h : k = m
    · subst h; rw [← fockInner_ket_left, fockInner_ket_self]; simp
    · rw [← fockInner_ket_left, fockInner_ket_of_ne h]; simp [h]
  have hfun_eq : ∀ u v : BoxMode p → ℕ, u = v ↔ u μ₁ = v μ₁ ∧ u μ₂ = v μ₂ :=
    fun u v ↦ ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ funext fun μ ↦ by
      rcases twoMode_eq_one_or_two μ with rfl | rfl <;> assumption⟩
  have hpos1 : 0 < ((X₁ ^ 4) (fockKet m) n).re ↔
      n μ₁ % 2 = m μ₁ % 2 ∧ n μ₁ ≤ m μ₁ + 4 ∧ m μ₁ ≤ n μ₁ + 4 ∧ n μ₂ = m μ₂ := by
    rw [fieldSumOp_pow4_re_pos_iff μ₁ hket_nn n]
    simp_rw [hket_pos, hfun_eq, Function.update_self, Function.update_of_ne (Ne.symm hne)]
    constructor
    · rintro ⟨j, hm, hd, rfl, h2⟩; exact ⟨hm.symm, by omega, by omega, h2⟩
    · rintro ⟨hm, hle1, hle2, h2⟩; exact ⟨m μ₁, hm.symm, by omega, rfl, h2⟩
  have hpos2 : 0 < ((X₂ ^ 4) (fockKet m) n).re ↔
      n μ₂ % 2 = m μ₂ % 2 ∧ n μ₂ ≤ m μ₂ + 4 ∧ m μ₂ ≤ n μ₂ + 4 ∧ n μ₁ = m μ₁ := by
    rw [fieldSumOp_pow4_re_pos_iff μ₂ hket_nn n]
    simp_rw [hket_pos, hfun_eq, Function.update_self, Function.update_of_ne hne]
    constructor
    · rintro ⟨j, hm, hd, h1, rfl⟩; exact ⟨hm.symm, by omega, by omega, h1⟩
    · rintro ⟨hm, hle1, hle2, h1⟩; exact ⟨m μ₂, hm.symm, by omega, h1, rfl⟩
  have hpos12 : 0 < ((X₁ ^ 2 * X₂ ^ 2) (fockKet m) n).re ↔
      n μ₁ % 2 = m μ₁ % 2 ∧ n μ₁ ≤ m μ₁ + 2 ∧ m μ₁ ≤ n μ₁ + 2 ∧
      n μ₂ % 2 = m μ₂ % 2 ∧ n μ₂ ≤ m μ₂ + 2 ∧ m μ₂ ≤ n μ₂ + 2 := by
    rw [mul_apply_eq_comp, fieldSumOp_sq_re_pos_iff μ₁ hx2_2 n]
    dsimp only [X₂]
    simp_rw [fieldSumOp_sq_re_pos_iff μ₂ hket_nn, hket_pos, hfun_eq,
      Function.update_self, Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
    constructor
    · rintro ⟨j₁, hm1, hd1, j₂, hm2, hd2, rfl, rfl⟩
      exact ⟨hm1.symm, by omega, by omega, hm2.symm, by omega, by omega⟩
    · rintro ⟨hm1, h1a, h1b, hm2, h2a, h2b⟩
      exact ⟨m μ₁, hm1.symm, by omega, m μ₂, hm2.symm, by omega, rfl, rfl⟩
  have hfree_imp : 0 < (freeHam p (fockKet m) n).re → n μ₁ = m μ₁ ∧ n μ₂ = m μ₂ := by
    intro hpos
    by_contra hne_nm
    have hnm : n ≠ m := fun h ↦ hne_nm (by subst h; exact ⟨rfl, rfl⟩)
    rw [freeHam_ket, Finsupp.smul_apply, ← fockInner_ket_left, fockInner_ket_of_ne hnm,
      smul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hn0 : 0 ≤ (freeHam p (fockKet m) n).re := (hf_nn n).2
  have hn1 : 0 ≤ boxCoupling p μ₁ μ₁ μ₁ μ₁ * ((X₁ ^ 4) (fockKet m) n).re :=
    mul_nonneg (le_of_lt hv11) (hx1_4 n).2
  have hn2 : 0 ≤ boxCoupling p μ₂ μ₂ μ₂ μ₂ * ((X₂ ^ 4) (fockKet m) n).re :=
    mul_nonneg (le_of_lt hv22) (hx2_4 n).2
  have hn3 : 0 ≤ (6 * boxCoupling p μ₁ μ₁ μ₂ μ₂) * ((X₁ ^ 2 * X₂ ^ 2) (fockKet m) n).re :=
    mul_nonneg (by linarith) (hx12 n).2
  change _ ↔ twoModeConnected (n μ₁) (n μ₂) (m μ₁) (m μ₂)
  constructor
  · intro hsum
    by_cases h0 : 0 < (freeHam p (fockKet m) n).re
    · rcases hfree_imp h0 with ⟨h1, h2⟩
      exact ⟨by rw [h1], by rw [h2], Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
    · by_cases h1 : 0 < ((X₁ ^ 4) (fockKet m) n).re
      · rcases hpos1.mp h1 with ⟨hm1, hle1, hle2, h2⟩
        exact ⟨hm1, by rw [h2], Or.inr (Or.inl ⟨hle1, hle2, h2⟩)⟩
      · by_cases h2 : 0 < ((X₂ ^ 4) (fockKet m) n).re
        · rcases hpos2.mp h2 with ⟨hm2, hle1, hle2, h1'⟩
          exact ⟨by rw [h1'], hm2, Or.inr (Or.inr ⟨h1', hle1, hle2⟩)⟩
        · by_cases h3 : 0 < ((X₁ ^ 2 * X₂ ^ 2) (fockKet m) n).re
          · rcases hpos12.mp h3 with ⟨hm1, h1a, h1b, hm2, h2a, h2b⟩
            exact ⟨hm1, hm2, Or.inl ⟨h1a, h1b, h2a, h2b⟩⟩
          · have e0 : (freeHam p (fockKet m) n).re = 0 := le_antisymm (not_lt.mp h0) (hf_nn n).2
            have e1 : ((X₁ ^ 4) (fockKet m) n).re = 0 := le_antisymm (not_lt.mp h1) (hx1_4 n).2
            have e2 : ((X₂ ^ 4) (fockKet m) n).re = 0 := le_antisymm (not_lt.mp h2) (hx2_4 n).2
            have e3 : ((X₁ ^ 2 * X₂ ^ 2) (fockKet m) n).re = 0 :=
              le_antisymm (not_lt.mp h3) (hx12 n).2
            simp only [e0, e1, e2, e3, mul_zero, add_zero] at hsum
            exact (lt_irrefl 0 hsum).elim
  · rintro ⟨hm1, hm2, ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2⟩ | ⟨h1, h2a, h2b⟩⟩
    · have hp3 : 0 < ((X₁ ^ 2 * X₂ ^ 2) (fockKet m) n).re :=
        hpos12.mpr ⟨hm1, h1a, h1b, hm2, h2a, h2b⟩
      have hterm3 := mul_pos (show 0 < 6 * boxCoupling p μ₁ μ₁ μ₂ μ₂ by linarith) hp3
      linarith
    · have hp1 : 0 < ((X₁ ^ 4) (fockKet m) n).re := hpos1.mpr ⟨hm1, h1a, h1b, h2⟩
      have hterm1 := mul_pos hv11 hp1
      linarith
    · have hp2 : 0 < ((X₂ ^ 4) (fockKet m) n).re := hpos2.mpr ⟨hm2, h2a, h2b, h1⟩
      have hterm2 := mul_pos hv22 hp2
      linarith

private def twoModeStateList : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3),
   (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)]

private lemma twoModeStateList_nodup : twoModeStateList.Nodup := by decide

private lemma mem_twoModeStateList_iff (a : ℕ × ℕ) :
    a ∈ twoModeStateList ↔ a.1 + a.2 ≤ 4 := by
  constructor
  · intro h
    simp only [twoModeStateList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases a with ⟨x, y⟩
    intro h
    have hx : x ≤ 4 := by omega
    have hy : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | decide

private def twoModeConnectedPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (twoModeStateList.product twoModeStateList).filter
    fun ab ↦ twoModeConnectedBool ab.1.1 ab.1.2 ab.2.1 ab.2.2

private lemma twoModeConnectedPairs_length : twoModeConnectedPairs.length = 57 := by decide

private lemma twoModeConnectedPairs_nodup : twoModeConnectedPairs.Nodup :=
  (twoModeStateList_nodup.product twoModeStateList_nodup).filter _

/-- Exact dimension `15` for the two-mode `N = 4` truncated Fock space (`main.tex:405`). -/
theorem card_truncatedFock_twoMode_four {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) :
    (truncatedFockFinset (BoxMode (twoModeBox L hbar c lam hL hhbar hc)) 4).card = 15 := by
  rw [card_truncatedFockFinset]
  have hM : Fintype.card (BoxMode (twoModeBox L hbar c lam hL hhbar hc)) = 2 := by
    change Fintype.card (Fin 2 × Fin 1 × Fin 1) = 2
    decide
  rw [hM]; decide

theorem card_truncatedFock_twoMode_four_le {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) :
    (truncatedFockFinset (BoxMode (twoModeBox L hbar c lam hL hhbar hc)) 4).card ≤ 2 ^ 4 := by
  rw [card_truncatedFock_twoMode_four hL hhbar hc]; norm_num

/-- **Exact 57 Nonzero Matrix Elements Theorem (`main.tex:405`)**:
for EVERY `L, ħ, c, λ > 0` and every `15`-element enumeration `e` of the `N = 4` truncated Fock
space of `twoModeBox` (which exists by `card_truncatedFock_twoMode_four`), the `15 × 15`
Hamiltonian matrix `truncatedHamMatrix` has **exact nonzero entry count 57**. -/
theorem twoMode_nonzero_card_eq_57 {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) (hlam : 0 < lam)
    (e : Fin 15 ≃ ↥(truncatedFockFinset (BoxMode (twoModeBox L hbar c lam hL hhbar hc)) 4)) :
    (Finset.univ.filter fun ij : Fin 15 × Fin 15 ↦
      truncatedHamMatrix (twoModeBox L hbar c lam hL hhbar hc) 4 e ij.1 ij.2 ≠ 0).card = 57 := by
  let p := twoModeBox L hbar c lam hL hhbar hc
  have hne : (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) ≠ twoMode2 :=
    twoMode1_ne_twoMode2
  have huniv : (Finset.univ : Finset (BoxMode p)) = {twoMode1, twoMode2} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact twoMode_eq_one_or_two μ
  have hsum_pair : ∀ n : BoxMode p → ℕ, ∑ μ : BoxMode p, n μ = n twoMode1 + n twoMode2 := by
    intro n; rw [huniv, Finset.sum_pair hne]
  have hmem_prod : ∀ a b : ℕ × ℕ,
      (a, b) ∈ twoModeStateList.product twoModeStateList ↔
        a ∈ twoModeStateList ∧ b ∈ twoModeStateList := fun a b ↦ List.mem_product
  have hbij :
      (Finset.univ.filter fun ij : Fin 15 × Fin 15 ↦
        truncatedHamMatrix p 4 e ij.1 ij.2 ≠ 0).card =
      twoModeConnectedPairs.toFinset.card := by
    refine Finset.card_bij
      (fun ij _ ↦ (((e ij.1).val twoMode1, (e ij.1).val twoMode2),
        ((e ij.2).val twoMode1, (e ij.2).val twoMode2))) ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_filter] at hij
      rw [List.mem_toFinset, twoModeConnectedPairs, List.mem_filter, hmem_prod,
        mem_twoModeStateList_iff, mem_twoModeStateList_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hm := (mem_truncatedFockFinset 4 _).mp (e ij.1).property
        rw [hsum_pair] at hm; exact hm
      · have hm := (mem_truncatedFockFinset 4 _).mp (e ij.2).property
        rw [hsum_pair] at hm; exact hm
      · exact (twoModeConnected_iff_bool _ _ _ _).mp
          ((twoMode_totalHam_ne_zero_iff hL hhbar hc hlam _ _).mp hij.2)
    · intro ij₁ _ ij₂ _ h
      have h1a : (e ij₁.1).val twoMode1 = (e ij₂.1).val twoMode1 := congrArg (fun x ↦ x.1.1) h
      have h1b : (e ij₁.1).val twoMode2 = (e ij₂.1).val twoMode2 := congrArg (fun x ↦ x.1.2) h
      have h2a : (e ij₁.2).val twoMode1 = (e ij₂.2).val twoMode1 := congrArg (fun x ↦ x.2.1) h
      have h2b : (e ij₁.2).val twoMode2 = (e ij₂.2).val twoMode2 := congrArg (fun x ↦ x.2.2) h
      have he1 : e ij₁.1 = e ij₂.1 := Subtype.ext (funext fun μ ↦ by
        rcases twoMode_eq_one_or_two μ with rfl | rfl <;> assumption)
      have he2 : e ij₁.2 = e ij₂.2 := Subtype.ext (funext fun μ ↦ by
        rcases twoMode_eq_one_or_two μ with rfl | rfl <;> assumption)
      exact Prod.ext (e.injective he1) (e.injective he2)
    · rintro ⟨a, b⟩ hab
      rw [List.mem_toFinset, twoModeConnectedPairs, List.mem_filter, hmem_prod,
        mem_twoModeStateList_iff, mem_twoModeStateList_iff] at hab
      let f1 : BoxMode p → ℕ := fun μ ↦ if μ = twoMode1 then a.1 else a.2
      let f2 : BoxMode p → ℕ := fun μ ↦ if μ = twoMode1 then b.1 else b.2
      have hf1 : f1 ∈ truncatedFockFinset (BoxMode p) 4 := by
        rw [mem_truncatedFockFinset, hsum_pair]; simp [f1, Ne.symm hne, hab.1.1]
      have hf2 : f2 ∈ truncatedFockFinset (BoxMode p) 4 := by
        rw [mem_truncatedFockFinset, hsum_pair]; simp [f2, Ne.symm hne, hab.1.2]
      refine ⟨(e.symm ⟨f1, hf1⟩, e.symm ⟨f2, hf2⟩), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [truncatedHamMatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [twoMode_totalHam_ne_zero_iff hL hhbar hc hlam, twoModeConnected_iff_bool]
        simpa [f1, f2, Ne.symm hne] using hab.2
      · simp [f1, f2, Ne.symm hne]
  exact hbij.trans ((List.toFinset_card_of_nodup twoModeConnectedPairs_nodup).trans
    twoModeConnectedPairs_length)

/-- **End-to-End 4-Qubit Pauli Transformation Pipeline (`main.tex:403–406`)**:
injecting the `15 × 15` truncated bosonic Hamiltonian into `16 × 16` (`Q = 4` qubits) with real
padding parameter `Δ` (e.g. `Δ = 100`) yields a real-symmetric Hermitian operator whose Pauli
coordinates (computed identically by both `pauliCoord` and `pauliCoordLiteral`) are real, vanish on
all Pauli strings with an odd number of `σ_y` factors, and reconstruct the padded Hamiltonian
identically. -/
theorem twoMode_padded_pauli_pipeline {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) (Δ : ℝ)
    (e : Fin 15 ≃ ↥(truncatedFockFinset (BoxMode (twoModeBox L hbar c lam hL hhbar hc)) 4)) :
    let p := twoModeBox L hbar c lam hL hhbar hc
    let Hpad := padMatrix (by norm_num : 15 ≤ 2 ^ 4) (Δ : ℂ) (truncatedHamMatrix p 4 e)
    Hpad.IsHermitian ∧
      Hpadᵀ = Hpad ∧
      ∑ r : Fin 4 → Fin 4, pauliCoord 4 Hpad r • pauliTensor 4 r = Hpad ∧
      pauliCoordLiteral 4 Hpad = pauliCoord 4 Hpad ∧
      (∀ r : Fin 4 → Fin 4, (pauliCoord 4 Hpad r).im = 0) ∧
      (∀ r : Fin 4 → Fin 4, Odd (yCount 4 r) → pauliCoord 4 Hpad r = 0) := by
  intro p Hpad
  have hHerm : Hpad.IsHermitian :=
    padMatrix_isHermitian _ (by simp) (truncatedHamMatrix_isHermitian p 4 e)
  have hSym : Hpadᵀ = Hpad := by
    rw [padMatrix_transpose, truncatedHamMatrix_transpose]
  refine ⟨hHerm, hSym, sum_pauliCoord_smul_pauliTensor 4 Hpad,
    pauliCoordLiteral_eq_pauliCoord_of_symmetric hSym,
    pauliCoord_isHermitian_im_zero hHerm,
    fun r hodd ↦ pauliCoord_eq_zero_of_transpose_eq_of_odd_yCount hSym hodd⟩

/-! ### Formalization Note 3: Exact vs. Literal Two-Mode `E^{(1)}` (`main.tex:421–425`) -/

/-- Exact two-mode specialization of `E^{(1)}` (repaired `main.tex:423`, cross-term coefficient
**36**): for modes `(1,1,1)` and `(2,1,1)` in the `2L × L × L` box, the cross terms agree in both
`y` and `z` (`μ_y = ξ_y = 1`, `μ_z = ξ_z = 1`), giving `2 × 8 × (1 · (3/2) · (3/2)) = 36`. -/
noncomputable def twoModeE1Exact (L hbar c lam : ℝ) : ℝ :=
  (3 * lam / 24) * ((hbar * c) ^ 3 / (64 * L)) *
    (27 / ((3 * Real.pi / 2) * (hbar * c)) ^ 2 +
     27 / (Real.sqrt 3 * Real.pi * (hbar * c)) ^ 2 +
     36 / (((3 * Real.pi / 2) * (hbar * c)) * (Real.sqrt 3 * Real.pi * (hbar * c))))

/-- Literal `main.tex:423` expression with bracket cross-term coefficient **16**. -/
noncomputable def twoModeE1Literal (L hbar c lam : ℝ) : ℝ :=
  (3 * lam / 24) * ((hbar * c) ^ 3 / (64 * L)) *
    (27 / ((3 * Real.pi / 2) * (hbar * c)) ^ 2 +
     27 / (Real.sqrt 3 * Real.pi * (hbar * c)) ^ 2 +
     16 / (((3 * Real.pi / 2) * (hbar * c)) * (Real.sqrt 3 * Real.pi * (hbar * c))))

/-- Exact natural-unit perturbation slope `β_exact = (21 + 8 √3) / (512 π²) ≈ 6.898 × 10⁻³`. -/
noncomputable def twoModeSlopeExact : ℝ :=
  (21 + 8 * Real.sqrt 3) / (512 * Real.pi ^ 2)

/-- Literal `main.tex:423/425` slope `β_literal = (21 + (32/9) √3) / (512 π²) ≈ 5.374 × 10⁻³`. -/
noncomputable def twoModeSlopeLiteral : ℝ :=
  (21 + 32 * Real.sqrt 3 / 9) / (512 * Real.pi ^ 2)

/-- Exact two-mode specialization theorem: `⟨0 | V | 0⟩ = twoModeE1Exact L hbar c lam`. -/
theorem twoMode_firstOrderEnergy_eq_exact {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) :
    fockInner (fockKet (0 : BoxMode (twoModeBox L hbar c lam hL hhbar hc) → ℕ))
      (quarticHam (twoModeBox L hbar c lam hL hhbar hc) (fockKet 0)) =
      (twoModeE1Exact L hbar c lam : ℂ) := by
  set p := twoModeBox L hbar c lam hL hhbar hc
  rw [firstOrderEnergy_eq p]
  congr 1
  have hne : (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)) ≠ twoMode2 :=
    twoMode1_ne_twoMode2
  have huniv : (Finset.univ : Finset (BoxMode p)) = {twoMode1, twoMode2} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact twoMode_eq_one_or_two μ
  have hsum2 : ∀ (f : BoxMode p → ℝ), ∑ μ : BoxMode p, f μ = f twoMode1 + f twoMode2 := fun f ↦ by
    rw [huniv, Finset.sum_pair hne]
  simp_rw [hsum2]
  have hxne : (twoMode1 (hL := hL) (hhbar := hhbar) (hc := hc) (lam := lam)).1 ≠ twoMode2.1 := by
    intro h; have := congrArg Fin.val h; simp [twoMode1, twoMode2] at this
  have hvol : p.volume = 2 * L ^ 3 := by
    rw [BosonBoxParams.volume_eq]; simp [p, twoModeBox]; ring
  have hE1 : modeEnergy p twoMode1 = (3 * Real.pi / 2) * (hbar * c) / L := by
    have h := twoMode_energy1 (lam := lam) hL hhbar hc
    exact eq_div_of_mul_eq (ne_of_gt hL) h
  have hE2 : modeEnergy p twoMode2 = Real.sqrt 3 * Real.pi * (hbar * c) / L := by
    have h := twoMode_energy2 (lam := lam) hL hhbar hc
    exact eq_div_of_mul_eq (ne_of_gt hL) h
  rw [hvol, hE1, hE2, twoModeE1Exact]
  have hp_lam : p.lam = lam := rfl
  have hp_hbar : p.hbar = hbar := rfl
  have hp_c : p.c_light = c := rfl
  rw [hp_lam, hp_hbar, hp_c]
  simp only [hxne, Ne.symm hxne, ↓reduceIte]
  simp only [twoMode1, twoMode2, ↓reduceIte]
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hhc0 : hbar * c ≠ 0 := ne_of_gt (mul_pos hhbar hc)
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hL0, hpi0, hhc0, hs3]
  ring

/-- Natural-unit (`ħ = c = 1`) closed forms for `twoModeE1Exact * L` and `twoModeE1Literal * L`. -/
theorem twoModeE1_natural_units {L lam : ℝ} (hL : 0 < L) :
    twoModeE1Exact L 1 1 lam * L = twoModeSlopeExact * lam ∧
      twoModeE1Literal L 1 1 lam * L = twoModeSlopeLiteral * lam := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [twoModeE1Exact, twoModeSlopeExact]
    have hsimp :
        27 / ((3 * Real.pi / 2) * (1 * 1)) ^ 2 +
          27 / (Real.sqrt 3 * Real.pi * (1 * 1)) ^ 2 +
          36 / ((3 * Real.pi / 2) * (1 * 1) * (Real.sqrt 3 * Real.pi * (1 * 1))) =
        (21 + 8 * Real.sqrt 3) / Real.pi ^ 2 := by
      have h1 : (Real.sqrt 3 * Real.pi * (1 * 1)) ^ 2 = 3 * Real.pi ^ 2 := by
        calc _ = Real.sqrt 3 ^ 2 * Real.pi ^ 2 := by ring
          _ = 3 * Real.pi ^ 2 := by rw [hsq3]
      rw [h1]
      field_simp [hpi0, hs3]
      nlinarith [hsq3]
    rw [hsimp]
    field_simp [hL0, hpi0]
    ring
  · rw [twoModeE1Literal, twoModeSlopeLiteral]
    have hsimp :
        27 / ((3 * Real.pi / 2) * (1 * 1)) ^ 2 +
          27 / (Real.sqrt 3 * Real.pi * (1 * 1)) ^ 2 +
          16 / ((3 * Real.pi / 2) * (1 * 1) * (Real.sqrt 3 * Real.pi * (1 * 1))) =
        (21 + 32 * Real.sqrt 3 / 9) / Real.pi ^ 2 := by
      have h1 : (Real.sqrt 3 * Real.pi * (1 * 1)) ^ 2 = 3 * Real.pi ^ 2 := by
        calc _ = Real.sqrt 3 ^ 2 * Real.pi ^ 2 := by ring
          _ = 3 * Real.pi ^ 2 := by rw [hsq3]
      rw [h1]
      field_simp [hpi0, hs3]
      nlinarith [hsq3]
    rw [hsimp]
    field_simp [hL0, hpi0]
    ring

/-- **Formalization Note 3 (Disproof of literal `main.tex:423` cross-term coefficient `16`)**:
for every `L, ħ, c > 0` and every `λ ≠ 0`, the exact vacuum expectation value `⟨0 | V | 0⟩`
strictly disagrees with the literal `main.tex:423` expression using cross-term `16`. -/
theorem twoModeE1_literal_ne_exact {L hbar c lam : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (hc : 0 < c) (hlam : lam ≠ 0) :
    fockInner (fockKet (0 : BoxMode (twoModeBox L hbar c lam hL hhbar hc) → ℕ))
      (quarticHam (twoModeBox L hbar c lam hL hhbar hc) (fockKet 0)) ≠
      (twoModeE1Literal L hbar c lam : ℂ) := by
  rw [twoMode_firstOrderEnergy_eq_exact hL hhbar hc]
  intro heq
  have hreal : twoModeE1Exact L hbar c lam = twoModeE1Literal L hbar c lam :=
    Complex.ofReal_injective heq
  have hdiff : twoModeE1Exact L hbar c lam - twoModeE1Literal L hbar c lam = 0 :=
    sub_eq_zero.mpr hreal
  have hval : twoModeE1Exact L hbar c lam - twoModeE1Literal L hbar c lam =
      (3 * lam / 24) * ((hbar * c) ^ 3 / (64 * L)) *
        (20 / (((3 * Real.pi / 2) * (hbar * c)) * (Real.sqrt 3 * Real.pi * (hbar * c)))) := by
    rw [twoModeE1Exact, twoModeE1Literal]; ring
  rw [hval] at hdiff
  have hpos1 : (0 : ℝ) < (hbar * c) ^ 3 / (64 * L) := by positivity
  have hpos2 : (0 : ℝ) <
      20 / (((3 * Real.pi / 2) * (hbar * c)) * (Real.sqrt 3 * Real.pi * (hbar * c))) := by
    have hpi := Real.pi_pos
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hne : (3 * lam / 24) * ((hbar * c) ^ 3 / (64 * L)) *
      (20 / (((3 * Real.pi / 2) * (hbar * c)) * (Real.sqrt 3 * Real.pi * (hbar * c)))) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (ne_of_gt hpos1)) (ne_of_gt hpos2)
    intro h0; apply hlam; linarith
  exact hne hdiff

/-- Numerical verification of both perturbation slopes (`main.tex:425`):
* Exact slope `twoModeSlopeExact ≈ 6.898 × 10⁻³` (`6.897e-3 < β_exact < 6.899e-3`).
* Literal `16`-term slope `twoModeSlopeLiteral ≈ 5.374 × 10⁻³` (`5.374e-3 < β_literal < 5.375e-3`),
  confirming the origin of `β ≈ 5.374 × 10⁻³` in `main.tex:425`. -/
theorem twoModeSlope_bounds :
    (0.006897 : ℝ) < twoModeSlopeExact ∧ twoModeSlopeExact < 0.006899 ∧
    (0.005374 : ℝ) < twoModeSlopeLiteral ∧ twoModeSlopeLiteral < 0.005375 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : (0 : ℝ) < 512 * Real.pi ^ 2 := by positivity
  have hpi2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  rw [twoModeSlopeExact, twoModeSlopeLiteral]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Non-vacuity witness: concrete natural-unit instantiation (`L = ħ = c = λ = 1`) of `twoModeBox`
exhibiting positive volume, 15 truncated Fock states, an explicit enumeration `Fin 15 ≃ ...`
(inhabiting the hypotheses of `twoMode_nonzero_card_eq_57` and `twoMode_padded_pauli_pipeline`),
strictly positive `E^{(1)}`, and strict disagreement with the literal `main.tex:423` formula. -/
theorem twoModeBox_nonvacuous :
    let p := twoModeBox 1 1 1 1 one_pos one_pos one_pos
    p.volume = 2 ∧
      (truncatedFockFinset (BoxMode p) 4).card = 15 ∧
      Nonempty (Fin 15 ≃ ↥(truncatedFockFinset (BoxMode p) 4)) ∧
      0 < twoModeE1Exact 1 1 1 1 ∧
      fockInner (fockKet (0 : BoxMode p → ℕ)) (quarticHam p (fockKet 0)) ≠
        (twoModeE1Literal 1 1 1 1 : ℂ) := by
  intro p
  have h15 : (truncatedFockFinset (BoxMode p) 4).card = 15 :=
    card_truncatedFock_twoMode_four one_pos one_pos one_pos
  have he : Nonempty (Fin 15 ≃ ↥(truncatedFockFinset (BoxMode p) 4)) := by
    have hcard : Fintype.card ↥(truncatedFockFinset (BoxMode p) 4) = 15 := by
      rw [Fintype.card_coe, h15]
    exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  refine ⟨?_, h15, he, ?_, twoModeE1_literal_ne_exact one_pos one_pos one_pos one_ne_zero⟩
  · rw [BosonBoxParams.volume_eq]; simp [p, twoModeBox]
  · have hnat := (twoModeE1_natural_units (L := 1) (lam := 1) one_pos).1
    have hb := twoModeSlope_bounds.1
    linarith

end Papers.arxiv_2011_08942
