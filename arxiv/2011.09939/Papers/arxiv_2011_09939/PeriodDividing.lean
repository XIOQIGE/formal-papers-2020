module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "Further Results on Pure
   Summing Registers and Complementary Ones", arXiv:2011.09939 (v1),
   https://arxiv.org/abs/2011.09939v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09939.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# FSRs Whose Cycle Periods Divide $n + 1$

This module formalizes the classification of $n$-stage binary feedback shift registers (FSRs) whose
cycle periods all divide $n + 1$, proved under standard Lean axioms:

1. **Extended weight shift identities and period divisibility**: `hammingWeight_fsrNext_add`,
   `stateExtendedWeight_fsrNext_add`, `stateExtendedWeight_iterate_succ_add`, and
   `hasConstExtendedWeight_iff_length_dvd_succ`, showing that a cycle $C$ of an $n$-stage FSR has
   constant extended weight $W_E(C)$ if and only if its period divides $n + 1$.
2. **The class $\varOmega$ of $(n + 1)$-period-dividing nonsingular FSRs**: `IsInOmega`, its
   characterization via constant extended weights `isInOmega_iff_forall_hasConstExtendedWeight`, and
   membership of both the pure summing register (`isInOmega_psrFeedback`) and the complementary
   summing register (`isInOmega_csrFeedback`).
3. **Symmetry and weight-slice parity alternation**: `natCast_stateExtendedWeight_ofTailFun`,
   weight-slice relation along cycles (`IsInOmega.tailFun_apply_eq_of_mem_cycle`), parity
   invariance of $W_E(C) \bmod 2$ across the connected cycle adjacency graph $\Delta$
   (`IsInOmega.natCast_cycleExtendedWeight_eq`), and `inOmega_ofTailFun_symmetric_and_parity`.
4. **Simplified value/ANF vectors and exact classification of $\varOmega$**:
   `simplifiedValueVec_csrFeedback`, `simplifiedANFVec_csrFeedback`,
   `simplifiedValueVec_psrFeedback`, `simplifiedANFVec_psrFeedback`, `inOmega_valueVec_and_anfVec`,
   `inOmega_eq_psrFeedback_or_csrFeedback`, `isInOmega_iff_eq_psr_or_csr`, and
   `card_filter_isInOmega`.
5. **Sharpness and non-$\varOmega$ witnesses**: `exists_singular_all_cycles_dvd_succ`,
   `not_isInOmega_linear_lfsr_three`, and `not_isInOmega_nonlinear_symm_three`.

## Main declarations

- `Papers.arxiv_2011_09939.hasConstExtendedWeight_iff_length_dvd_succ`
- `Papers.arxiv_2011_09939.IsInOmega`,
  `Papers.arxiv_2011_09939.isInOmega_iff_forall_hasConstExtendedWeight`,
  `Papers.arxiv_2011_09939.isInOmega_psrFeedback`,
  `Papers.arxiv_2011_09939.isInOmega_csrFeedback`
- `Papers.arxiv_2011_09939.inOmega_ofTailFun_symmetric_and_parity`,
  `Papers.arxiv_2011_09939.IsInOmega.isSymmetricBoolFun_of_ofTailFun`,
  `Papers.arxiv_2011_09939.IsInOmega.restrictWeight_dichotomy_of_ofTailFun`,
  `Papers.arxiv_2011_09939.IsInOmega.eq_csrFeedback_or_psrFeedback_of_ofTailFun`
- `Papers.arxiv_2011_09939.simplifiedValueVec_csrFeedback`,
  `Papers.arxiv_2011_09939.simplifiedANFVec_csrFeedback`,
  `Papers.arxiv_2011_09939.simplifiedValueVec_psrFeedback`,
  `Papers.arxiv_2011_09939.simplifiedANFVec_psrFeedback`
- `Papers.arxiv_2011_09939.inOmega_valueVec_and_anfVec`,
  `Papers.arxiv_2011_09939.inOmega_eq_psrFeedback_or_csrFeedback`,
  `Papers.arxiv_2011_09939.isInOmega_iff_eq_psr_or_csr`,
  `Papers.arxiv_2011_09939.card_filter_isInOmega`
- `Papers.arxiv_2011_09939.exists_singular_all_cycles_dvd_succ`,
  `Papers.arxiv_2011_09939.not_isInOmega_linear_lfsr_three`,
  `Papers.arxiv_2011_09939.not_isInOmega_nonlinear_symm_three`

## Source correspondence

- `20180512els.tex` (`arXiv:2011.09939v1`), Section 4 ("FSRs whose
  periods divide $(n+1)$", lines 401–471): Lemma 8, definition of the class
  $\varOmega$ (line 412, under the standing nonsingularity convention of line 125), Theorem 1
  ( and Equation (3)), Corollary 1 (lines 466–468), and the concluding
  characterization $\varOmega = \{\mathrm{PSR}_n, \mathrm{CSR}_n\}$ (line 470).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_09939

/-! ### 1. Extended Weight Shift Identities and Period Divisibility -/

private lemma zmod_two_add_self : ∀ z : ZMod 2, z + z = 0 := by decide

private lemma zmod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma natCast_zmod_two_of_even {k : ℕ} (hk : Even k) : (k : ZMod 2) = 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [Nat.cast_add, zmod_two_add_self]

private lemma natCast_zmod_two_of_odd {k : ℕ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  obtain ⟨r, rfl⟩ := hk
  have htwo : ((2 * r : ℕ) : ZMod 2) = 0 := natCast_zmod_two_of_even ⟨r, by ring⟩
  rw [Nat.cast_add, htwo, zero_add, Nat.cast_one]

/-- For `1 ≤ n`, advancing one step along `fsrNext f` drops `S ⟨0, hn⟩` and appends `f S`, so
`hammingWeight (fsrNext f S) + (S ⟨0, hn⟩).val = stateExtendedWeight f S`. -/
theorem hammingWeight_fsrNext_add {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) :
    hammingWeight (fsrNext f S) + (S ⟨0, hn⟩).val = stateExtendedWeight f S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stateExtendedWeight_eq, hammingWeight_def, hammingWeight_def, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ]
  have hinit : (∑ i : Fin m, (fsrNext f S i.castSucc).val) = ∑ i : Fin m, (S i.succ).val :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hlt : (i.castSucc : ℕ) + 1 < m + 1 := by simp [Fin.val_castSucc]
      rw [fsrNext_apply, dite_eq_left hlt]
      rfl
  have hlast : fsrNext f S (Fin.last m) = f S := by simp [fsrNext_apply]
  have hzero : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
  rw [hinit, hlast, hzero]
  omega

/-- Balance identity between the extended weights of `S` and `fsrNext f S` for `1 ≤ n`:
`stateExtendedWeight f (fsrNext f S) + (S ⟨0, hn⟩).val =
stateExtendedWeight f S + (f (fsrNext f S)).val`. -/
theorem stateExtendedWeight_fsrNext_add {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) :
    stateExtendedWeight f (fsrNext f S) + (S ⟨0, hn⟩).val =
      stateExtendedWeight f S + (f (fsrNext f S)).val := by
  rw [stateExtendedWeight_eq f (fsrNext f S), ← hammingWeight_fsrNext_add hn f S]
  omega

/-- Stream form of the extended-weight shift identity: for `1 ≤ n`,
`stateExtendedWeight f ((fsrNext f)^[k + 1] S) + (fsrStream f S k).val =
stateExtendedWeight f ((fsrNext f)^[k] S) + (fsrStream f S (k + (n + 1))).val`. -/
theorem stateExtendedWeight_iterate_succ_add {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) (k : ℕ) :
    stateExtendedWeight f ((fsrNext f)^[k + 1] S) + (fsrStream f S k).val =
      stateExtendedWeight f ((fsrNext f)^[k] S) + (fsrStream f S (k + (n + 1))).val := by
  rw [Function.iterate_succ_apply' (fsrNext f) k S, fsrStream_eq_of_one_le hn f S k,
    stateExtendedWeight_fsrNext_add hn f ((fsrNext f)^[k] S),
    ← Function.iterate_succ_apply' (fsrNext f) k S,
    apply_iterate_fsrNext_eq_fsrStream hn f S (k + 1)]
  have hidx : k + 1 + n = k + (n + 1) := by omega
  rw [hidx]

/-- For any periodic state `S₀` of `fsrNext f`, the periodic orbit of `S₀` has constant extended
weight if and only if `S₀` is periodic of period `n + 1` under `fsrNext f`. -/
theorem hasConstExtendedWeight_periodicOrbit_iff_isPeriodicPt_succ {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} {S₀ : Fin n → ZMod 2}
    (hS₀ : S₀ ∈ Function.periodicPts (fsrNext f)) :
    HasConstExtendedWeight f (Function.periodicOrbit (fsrNext f) S₀) ↔
      Function.IsPeriodicPt (fsrNext f) (n + 1) S₀ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change (fsrNext f)^[0 + 1] S₀ = S₀
      ext i; exact Fin.elim0 i
    · rw [hasConstExtendedWeight_def]
      intro S _ T _
      congr 1
      ext i; exact Fin.elim0 i
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let C := Function.periodicOrbit (fsrNext f) S₀
    have hC : C ∈ fsrCycles f := mem_fsrCycles_iff.mpr ⟨S₀, hS₀, rfl⟩
    have hS₀_mem : S₀ ∈ C := Function.self_mem_periodicOrbit hS₀
    refine ⟨fun hconst ↦ ?_, fun hper ↦ ?_⟩
    · have hstream : ∀ k : ℕ, fsrStream f S₀ (k + (n + 1)) = fsrStream f S₀ k := fun k ↦ by
        have hk := (hasConstExtendedWeight_def f C).mp hconst
          ((fsrNext f)^[k + 1] S₀) (iterate_fsrNext_mem_of_mem_fsrCycles hC hS₀_mem (k + 1))
          ((fsrNext f)^[k] S₀) (iterate_fsrNext_mem_of_mem_fsrCycles hC hS₀_mem k)
        have hbal := stateExtendedWeight_iterate_succ_add hn f S₀ k
        exact ZMod.val_injective 2 (by omega)
      change (fsrNext f)^[n + 1] S₀ = S₀
      ext j
      rw [iterate_fsrNext_apply_eq_fsrStream f S₀ (n + 1) j, add_comm (n + 1) j.val,
        hstream j.val, fsrStream_of_lt f S₀ j.isLt]
    · have hstep : ∀ k : ℕ,
          stateExtendedWeight f ((fsrNext f)^[k] S₀) = stateExtendedWeight f S₀ :=
        fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            have hfix : (fsrNext f)^[n + 1] S₀ = S₀ := hper
            have hstream_eq : fsrStream f S₀ (k + (n + 1)) = fsrStream f S₀ k := by
              rw [fsrStream_eq_of_one_le hn, fsrStream_eq_of_one_le hn,
                Function.iterate_add_apply (fsrNext f) k (n + 1) S₀, hfix]
            have hbal := stateExtendedWeight_iterate_succ_add hn f S₀ k
            rw [hstream_eq] at hbal
            exact (by omega : stateExtendedWeight f ((fsrNext f)^[k + 1] S₀) =
              stateExtendedWeight f ((fsrNext f)^[k] S₀)).trans ih
      rw [hasConstExtendedWeight_def]
      intro S hS T hT
      obtain ⟨a, rfl⟩ := (Function.mem_periodicOrbit_iff hS₀).mp hS
      obtain ⟨b, rfl⟩ := (Function.mem_periodicOrbit_iff hS₀).mp hT
      rw [hstep a, hstep b]

/-- Necessary and sufficient condition for a cycle of an $n$-stage FSR to have constant extended
weight: `HasConstExtendedWeight f C` holds if and only if `C.length` divides `n + 1`. -/
theorem hasConstExtendedWeight_iff_length_dvd_succ {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) :
    HasConstExtendedWeight f C ↔ C.length ∣ (n + 1) := by
  obtain ⟨S₀, hS₀, rfl⟩ := mem_fsrCycles_iff.mp hC
  rw [hasConstExtendedWeight_periodicOrbit_iff_isPeriodicPt_succ hS₀,
    Function.periodicOrbit_length, Function.isPeriodicPt_iff_minimalPeriod_dvd]

/-! ### 2. The Class $\varOmega$ of FSRs Whose Cycle Periods Divide $n + 1$ -/

/-- An $n$-stage feedback function `f` belongs to the class $\varOmega$ if `f` is nonsingular and
the period of every cycle in `fsrCycles f` divides `n + 1`. -/
def IsInOmega {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  IsNonsingular f ∧ ∀ C ∈ fsrCycles f, C.length ∣ (n + 1)

theorem isInOmega_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsInOmega f ↔ IsNonsingular f ∧ ∀ C ∈ fsrCycles f, C.length ∣ (n + 1) := Iff.rfl

@[simp, grind =]
theorem isInOmega_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsInOmega f ↔ IsNonsingular f ∧ ∀ C ∈ fsrCycles f, C.length ∣ (n + 1) := Iff.rfl

/-- Decidability instance for `IsInOmega` on the finite space of $n$-variable Boolean functions. -/
noncomputable instance instDecidablePredIsInOmega {n : ℕ} : DecidablePred (@IsInOmega n) :=
  fun f ↦
    let _ : Decidable (IsNonsingular f) :=
      decidable_of_iff (Function.Bijective (fsrNext f)) (isNonsingular_def f).symm
    decidable_of_iff (IsNonsingular f ∧ ∀ C ∈ fsrCycles f, C.length ∣ (n + 1))
      (isInOmega_def f).symm

/-- Every feedback function in $\varOmega$ is nonsingular. -/
theorem IsInOmega.isNonsingular {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsInOmega f) :
    IsNonsingular f := hf.1

/-- Every cycle of a feedback function in $\varOmega$ has length dividing `n + 1`. -/
theorem IsInOmega.length_dvd_succ {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsInOmega f)
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) : C.length ∣ (n + 1) := hf.2 C hC

/-- Every cycle of a feedback function in $\varOmega$ has constant extended weight. -/
theorem IsInOmega.hasConstExtendedWeight {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsInOmega f) {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) :
    HasConstExtendedWeight f C :=
  (hasConstExtendedWeight_iff_length_dvd_succ hC).mpr (hf.2 C hC)

/-- Under `f ∈ Ω`, every state `S` satisfies `(fsrNext f)^[n + 1] S = S`. -/
theorem IsInOmega.iterate_succ_eq_self {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsInOmega f) (S : Fin n → ZMod 2) : (fsrNext f)^[n + 1] S = S := by
  have hdvd : Function.minimalPeriod (fsrNext f) S ∣ (n + 1) := by
    simpa [Function.periodicOrbit_length] using hf.2 _ (hf.1.periodicOrbit_mem_fsrCycles S)
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd

/-- Characterization of $\varOmega$ via constant extended weights: `IsInOmega f` holds if and only
if `f` is nonsingular and every cycle in `fsrCycles f` has constant extended weight. -/
theorem isInOmega_iff_forall_hasConstExtendedWeight {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} :
    IsInOmega f ↔ IsNonsingular f ∧ ∀ C ∈ fsrCycles f, HasConstExtendedWeight f C := by
  rw [isInOmega_def]
  exact and_congr_right' (forall₂_congr fun C hC ↦
    (hasConstExtendedWeight_iff_length_dvd_succ hC).symm)

private lemma psrFeedback_fsrNext_aux {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    psrFeedback n (fsrNext (psrFeedback n) S) = S ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [psrFeedback_apply, Fin.sum_univ_castSucc]
  have hinit : (∑ i : Fin m, fsrNext (psrFeedback (m + 1)) S i.castSucc) = ∑ i : Fin m, S i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [fsrNext_apply, dite_eq_left (by simp [Fin.val_castSucc])]; rfl
  have hlast : fsrNext (psrFeedback (m + 1)) S (Fin.last m) = S 0 + ∑ i : Fin m, S i.succ := by
    rw [fsrNext_apply, dite_eq_right (by simp), psrFeedback_apply, Fin.sum_univ_succ]
  rw [hinit, hlast, ← add_assoc, add_comm _ (S 0), add_assoc, zmod_two_add_self, add_zero]; rfl

private lemma csrFeedback_fsrNext_aux {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    csrFeedback n (fsrNext (csrFeedback n) S) = S ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [csrFeedback_apply, Fin.sum_univ_castSucc]
  have hinit : (∑ i : Fin m, fsrNext (csrFeedback (m + 1)) S i.castSucc) = ∑ i : Fin m, S i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [fsrNext_apply, dite_eq_left (by simp [Fin.val_castSucc])]; rfl
  have hlast : fsrNext (csrFeedback (m + 1)) S (Fin.last m) =
      (S 0 + ∑ i : Fin m, S i.succ) + 1 := by
    rw [fsrNext_apply, dite_eq_right (by simp), csrFeedback_apply, Fin.sum_univ_succ]
  have hcancel : ∀ a b : ZMod 2, b + ((a + b) + 1) + 1 = a := fun a b ↦ by
    calc b + ((a + b) + 1) + 1 = a + (b + b) + (1 + 1) := by ring
      _ = a := by rw [zmod_two_add_self b, zmod_two_add_self 1, add_zero, add_zero]
  rw [hinit, hlast, hcancel]; rfl

private lemma hasConstExtendedWeight_of_feedback_fsrNext_eq {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hfb : ∀ S : Fin n → ZMod 2, f (fsrNext f S) = S ⟨0, hn⟩)
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) :
    HasConstExtendedWeight f C := by
  obtain ⟨S₀, hS₀, rfl⟩ := mem_fsrCycles_iff.mp hC
  have hstep : ∀ k : ℕ, stateExtendedWeight f ((fsrNext f)^[k] S₀) = stateExtendedWeight f S₀ :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply' (fsrNext f) k S₀]
        have hbal := stateExtendedWeight_fsrNext_add hn f ((fsrNext f)^[k] S₀)
        rw [hfb ((fsrNext f)^[k] S₀)] at hbal
        exact (by omega : stateExtendedWeight f (fsrNext f ((fsrNext f)^[k] S₀)) =
          stateExtendedWeight f ((fsrNext f)^[k] S₀)).trans ih
  rw [hasConstExtendedWeight_def]
  intro S hS T hT
  obtain ⟨a, rfl⟩ := (Function.mem_periodicOrbit_iff hS₀).mp hS
  obtain ⟨b, rfl⟩ := (Function.mem_periodicOrbit_iff hS₀).mp hT
  rw [hstep a, hstep b]

private lemma isInOmega_of_zero (f : (Fin 0 → ZMod 2) → ZMod 2) : IsInOmega f := by
  rw [isInOmega_iff_forall_hasConstExtendedWeight]
  refine ⟨(isNonsingular_iff_injective f).mpr fun _ _ _ ↦ by ext i; exact Fin.elim0 i,
    fun _ _ ↦ ?_⟩
  rw [hasConstExtendedWeight_def]
  intro S _ T _
  congr 1
  ext i; exact Fin.elim0 i

/-- The pure summing register feedback function `psrFeedback n` belongs to $\varOmega$. -/
theorem isInOmega_psrFeedback {n : ℕ} : IsInOmega (psrFeedback n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact isInOmega_of_zero (psrFeedback 0)
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [isInOmega_iff_forall_hasConstExtendedWeight]
    exact ⟨isNonsingular_psrFeedback hn,
      fun _ hC ↦ hasConstExtendedWeight_of_feedback_fsrNext_eq hn (psrFeedback_fsrNext_aux hn) hC⟩

/-- The complementary summing register feedback function `csrFeedback n` belongs to $\varOmega$. -/
theorem isInOmega_csrFeedback {n : ℕ} : IsInOmega (csrFeedback n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact isInOmega_of_zero (csrFeedback 0)
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [isInOmega_iff_forall_hasConstExtendedWeight]
    exact ⟨isNonsingular_csrFeedback hn,
      fun _ hC ↦ hasConstExtendedWeight_of_feedback_fsrNext_eq hn (csrFeedback_fsrNext_aux hn) hC⟩

/-! ### 3. Symmetry and Weight-Slice Parity Alternation on $\varOmega$ -/

/-- Modulo-$2$ reduction of the extended state weight of `ofTailFun g` (`1 ≤ n`): the leading bit
cancels, leaving `(hammingWeight (tailVars S) : ZMod 2) + g (tailVars S)`. -/
theorem natCast_stateExtendedWeight_ofTailFun {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin (n - 1) → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    ((stateExtendedWeight (ofTailFun g) S : ℕ) : ZMod 2) =
      (hammingWeight (tailVars S) : ZMod 2) + g (tailVars S) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stateExtendedWeight_eq, Nat.cast_add, ZMod.natCast_zmod_val, natCast_hammingWeight,
    natCast_hammingWeight, ofTailFun_apply_of_one_le hn, Fin.sum_univ_succ]
  have htail : (∑ i : Fin m, S i.succ) = ∑ j : Fin (m + 1 - 1), tailVars S j := rfl
  have hzero : S ⟨0, hn⟩ = S 0 := rfl
  rw [htail, hzero]
  calc
    (S 0 + ∑ j : Fin (m + 1 - 1), tailVars S j) + (S 0 + g (tailVars S)) =
        (S 0 + S 0) + ((∑ j : Fin (m + 1 - 1), tailVars S j) + g (tailVars S)) := by ring
    _ = (∑ j : Fin (m + 1 - 1), tailVars S j) + g (tailVars S) := by
      rw [zmod_two_add_self, zero_add]

/-- Along any single cycle `C` of `ofTailFun g ∈ Ω` (`1 ≤ n`), the values of `g` on the tail
vectors of two states `S₁, S₂ ∈ C` satisfy
`g (tailVars S₁) = g (tailVars S₂) + wt(tailVars S₁) - wt(tailVars S₂) (mod 2)`. -/
theorem IsInOmega.tailFun_apply_eq_of_mem_cycle {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin (n - 1) → ZMod 2) → ZMod 2} (hf : IsInOmega (ofTailFun g))
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (ofTailFun g))
    {S₁ S₂ : Fin n → ZMod 2} (hS₁ : S₁ ∈ C) (hS₂ : S₂ ∈ C) :
    g (tailVars S₁) =
      g (tailVars S₂) + (hammingWeight (tailVars S₁) : ZMod 2) -
        (hammingWeight (tailVars S₂) : ZMod 2) := by
  have hconst := hf.hasConstExtendedWeight hC
  have heq_nat : stateExtendedWeight (ofTailFun g) S₁ = stateExtendedWeight (ofTailFun g) S₂ :=
    (hasConstExtendedWeight_def (ofTailFun g) C).mp hconst S₁ hS₁ S₂ hS₂
  have heq_mod : ((stateExtendedWeight (ofTailFun g) S₁ : ℕ) : ZMod 2) =
      ((stateExtendedWeight (ofTailFun g) S₂ : ℕ) : ZMod 2) := congr_arg Nat.cast heq_nat
  rw [natCast_stateExtendedWeight_ofTailFun hn, natCast_stateExtendedWeight_ofTailFun hn] at heq_mod
  calc
    g (tailVars S₁) =
        (hammingWeight (tailVars S₁) : ZMod 2) +
          ((hammingWeight (tailVars S₁) : ZMod 2) + g (tailVars S₁)) := by
      rw [← add_assoc, zmod_two_add_self, zero_add]
    _ = (hammingWeight (tailVars S₁) : ZMod 2) +
          ((hammingWeight (tailVars S₂) : ZMod 2) + g (tailVars S₂)) := by rw [heq_mod]
    _ = g (tailVars S₂) + (hammingWeight (tailVars S₁) : ZMod 2) -
          (hammingWeight (tailVars S₂) : ZMod 2) := by
      have hsub : ∀ x : ZMod 2, -x = x := by decide
      rw [sub_eq_add_neg, hsub]
      ring

/-- For `f ∈ Ω`, the parity `(cycleExtendedWeight f C : ZMod 2)` is invariant across all cycles
`C ∈ fsrCycles f` via connectivity of the cycle adjacency graph $\Delta$. -/
theorem IsInOmega.natCast_cycleExtendedWeight_eq {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsInOmega f)
    {C₁ C₂ : Cycle (Fin n → ZMod 2)} (hC₁ : C₁ ∈ fsrCycles f) (hC₂ : C₂ ∈ fsrCycles f) :
    ((cycleExtendedWeight f C₁ : ℕ) : ZMod 2) = ((cycleExtendedWeight f C₂ : ℕ) : ZMod 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨S₁, _, rfl⟩ := mem_fsrCycles_iff.mp hC₁
    obtain ⟨S₂, _, rfl⟩ := mem_fsrCycles_iff.mp hC₂
    have hS : S₁ = S₂ := by ext i; exact Fin.elim0 i
    rw [hS]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    obtain ⟨g, rfl⟩ := (isNonsingular_iff_exists_tailFun hn).mp hf.1
    have hadj_step : ∀ {u v : {C // C ∈ fsrCycles (ofTailFun g)}},
        (cycleAdjGraph (ofTailFun g)).Adj u v →
          ((cycleExtendedWeight (ofTailFun g) u.1 : ℕ) : ZMod 2) =
            ((cycleExtendedWeight (ofTailFun g) v.1 : ℕ) : ZMod 2) := by
      intro u v hadj
      rw [cycleAdjGraph_adj] at hadj
      obtain ⟨_, S, hSu, hSv⟩ :=
        (cyclesAdjacent_iff_exists_conjugate hn hf.1 u.2 v.2).mp hadj
      rw [(hf.hasConstExtendedWeight u.2).cycleExtendedWeight_eq hSu,
        (hf.hasConstExtendedWeight v.2).cycleExtendedWeight_eq hSv,
        natCast_stateExtendedWeight_ofTailFun hn g S,
        natCast_stateExtendedWeight_ofTailFun hn g (conjugateState S),
        tailVars_conjugateState]
    have hwalk : ∀ {u v : {C // C ∈ fsrCycles (ofTailFun g)}}
        (_ : (cycleAdjGraph (ofTailFun g)).Walk u v),
        ((cycleExtendedWeight (ofTailFun g) u.1 : ℕ) : ZMod 2) =
          ((cycleExtendedWeight (ofTailFun g) v.1 : ℕ) : ZMod 2) := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_step hadj).trans ih
    obtain ⟨p⟩ := (connected_cycleAdjGraph hn hf.1).preconnected ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    exact hwalk p

/-- The pure summing feedback function `psrFeedback m` is a symmetric Boolean function. -/
theorem isSymmetricBoolFun_psrFeedback (m : ℕ) : IsSymmetricBoolFun (psrFeedback m) := by
  rw [isSymmetricBoolFun_iff_hammingWeight_eq]
  intro x y hxy
  rw [psrFeedback_apply, psrFeedback_apply, ← natCast_hammingWeight, ← natCast_hammingWeight, hxy]

/-- The complementary summing feedback function `csrFeedback m` is a symmetric Boolean function. -/
theorem isSymmetricBoolFun_csrFeedback (m : ℕ) : IsSymmetricBoolFun (csrFeedback m) := by
  rw [isSymmetricBoolFun_iff_hammingWeight_eq]
  intro x y hxy
  rw [csrFeedback_apply, csrFeedback_apply, ← natCast_hammingWeight, ← natCast_hammingWeight, hxy]

/-- Weight-slice evaluations of `psrFeedback m`: `1` on odd weights and `0` on even weights. -/
theorem restrictWeight_psrFeedback (m k : ℕ) :
    (Odd k → restrictWeight (psrFeedback m) k = 1) ∧
      (Even k → restrictWeight (psrFeedback m) k = 0) := by
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · ext x
    have hx : hammingWeight x.1 = k := mem_weightSlice_iff.mp x.2
    rw [restrictWeight_apply, psrFeedback_apply, ← natCast_hammingWeight, hx,
      natCast_zmod_two_of_odd hodd]
    rfl
  · ext x
    have hx : hammingWeight x.1 = k := mem_weightSlice_iff.mp x.2
    rw [restrictWeight_apply, psrFeedback_apply, ← natCast_hammingWeight, hx,
      natCast_zmod_two_of_even heven]
    rfl

/-- Weight-slice evaluations of `csrFeedback m`: `0` on odd weights and `1` on even weights. -/
theorem restrictWeight_csrFeedback (m k : ℕ) :
    (Odd k → restrictWeight (csrFeedback m) k = 0) ∧
      (Even k → restrictWeight (csrFeedback m) k = 1) := by
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · ext x
    have hx : hammingWeight x.1 = k := mem_weightSlice_iff.mp x.2
    rw [restrictWeight_apply, csrFeedback_apply, ← natCast_hammingWeight, hx,
      natCast_zmod_two_of_odd hodd, zmod_two_add_self]
    rfl
  · ext x
    have hx : hammingWeight x.1 = k := mem_weightSlice_iff.mp x.2
    rw [restrictWeight_apply, csrFeedback_apply, ← natCast_hammingWeight, hx,
      natCast_zmod_two_of_even heven, zero_add]
    rfl

/-- If `ofTailFun g` (`1 ≤ n`) belongs to $\varOmega$, then the $(n - 1)$-variable tail function `g`
is either `csrFeedback (n - 1)` or `psrFeedback (n - 1)`. -/
theorem IsInOmega.eq_csrFeedback_or_psrFeedback_of_ofTailFun {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin (n - 1) → ZMod 2) → ZMod 2} (hf : IsInOmega (ofTailFun g)) :
    g = csrFeedback (n - 1) ∨ g = psrFeedback (n - 1) := by
  let C₀ := Function.periodicOrbit (fsrNext (ofTailFun g)) 0
  have hC₀ : C₀ ∈ fsrCycles (ofTailFun g) := hf.1.periodicOrbit_mem_fsrCycles 0
  let c : ZMod 2 := (cycleExtendedWeight (ofTailFun g) C₀ : ZMod 2)
  have hval : ∀ u : Fin (n - 1) → ZMod 2, g u = (∑ j : Fin (n - 1), u j) + c := by
    intro u
    let S : Fin n → ZMod 2 := fun i ↦
      if _ : (i : ℕ) = 0 then 0 else u ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    have htail : tailVars S = u := by
      ext j
      simp [S]
    let C := Function.periodicOrbit (fsrNext (ofTailFun g)) S
    have hC : C ∈ fsrCycles (ofTailFun g) := hf.1.periodicOrbit_mem_fsrCycles S
    have hS_mem : S ∈ C := Function.self_mem_periodicOrbit (hf.1.mem_periodicPts S)
    have hcew : ((cycleExtendedWeight (ofTailFun g) C : ℕ) : ZMod 2) = c :=
      hf.natCast_cycleExtendedWeight_eq hC hC₀
    rw [(hf.hasConstExtendedWeight hC).cycleExtendedWeight_eq hS_mem,
      natCast_stateExtendedWeight_ofTailFun hn g S, htail, natCast_hammingWeight] at hcew
    calc
      g u = (∑ j : Fin (n - 1), u j) + ((∑ j : Fin (n - 1), u j) + g u) := by
        rw [← add_assoc, zmod_two_add_self, zero_add]
      _ = (∑ j : Fin (n - 1), u j) + c := by rw [hcew]
  rcases zmod_two_eq_zero_or_one c with hc0 | hc1
  · right
    ext u
    rw [hval u, hc0, add_zero, psrFeedback_apply]
  · left
    ext u
    rw [hval u, hc1, csrFeedback_apply]

/-- For `1 ≤ n`, if $f(x_0, \dots, x_{n-1}) = x_0 \oplus g(x_1, \dots, x_{n-1})$ belongs to
$\varOmega$, then `g` is symmetric and its weight-slice restrictions alternate between `0` and `1`
according to the parity of `k`. -/
theorem inOmega_ofTailFun_symmetric_and_parity {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin (n - 1) → ZMod 2) → ZMod 2} (hf : IsInOmega (ofTailFun g)) :
    IsSymmetricBoolFun g ∧
      ((∀ k ≤ n - 1, (Odd k → restrictWeight g k = 0) ∧ (Even k → restrictWeight g k = 1)) ∨
        (∀ k ≤ n - 1, (Odd k → restrictWeight g k = 1) ∧ (Even k → restrictWeight g k = 0))) := by
  rcases hf.eq_csrFeedback_or_psrFeedback_of_ofTailFun hn with rfl | rfl
  · exact ⟨isSymmetricBoolFun_csrFeedback (n - 1),
      Or.inl fun k _ ↦ restrictWeight_csrFeedback (n - 1) k⟩
  · exact ⟨isSymmetricBoolFun_psrFeedback (n - 1),
      Or.inr fun k _ ↦ restrictWeight_psrFeedback (n - 1) k⟩

/-- Projection from `inOmega_ofTailFun_symmetric_and_parity`: the tail function `g` of any
`ofTailFun g ∈ Ω` (`1 ≤ n`) is symmetric. -/
theorem IsInOmega.isSymmetricBoolFun_of_ofTailFun {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin (n - 1) → ZMod 2) → ZMod 2} (hf : IsInOmega (ofTailFun g)) :
    IsSymmetricBoolFun g :=
  (inOmega_ofTailFun_symmetric_and_parity hn hf).1

/-- Projection from `inOmega_ofTailFun_symmetric_and_parity`: weight-slice parity dichotomy for the
tail function `g` of any `ofTailFun g ∈ Ω` (`1 ≤ n`). -/
theorem IsInOmega.restrictWeight_dichotomy_of_ofTailFun {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin (n - 1) → ZMod 2) → ZMod 2} (hf : IsInOmega (ofTailFun g)) :
    (∀ k ≤ n - 1, (Odd k → restrictWeight g k = 0) ∧ (Even k → restrictWeight g k = 1)) ∨
      (∀ k ≤ n - 1, (Odd k → restrictWeight g k = 1) ∧ (Even k → restrictWeight g k = 0)) :=
  (inOmega_ofTailFun_symmetric_and_parity hn hf).2

/-! ### 4. Simplified Value Vectors, Simplified ANF Vectors, and Classification of $\varOmega$ -/

/-- The simplified value vector of `csrFeedback n` is $v(f_C) = (1, 0, 1, 0, \dots)$, i.e.
`fun k ↦ ((k : ℕ) + 1 : ZMod 2)`. -/
theorem simplifiedValueVec_csrFeedback {n : ℕ} :
    simplifiedValueVec (csrFeedback n) = fun k : Fin (n + 1) ↦ ((k : ℕ) + 1 : ZMod 2) := by
  ext k
  rw [simplifiedValueVec_apply, csrFeedback_apply, ← natCast_hammingWeight,
    hammingWeight_canonicalWeightVec_of_le (Nat.le_of_lt_succ k.isLt)]

/-- The simplified ANF vector of `csrFeedback n` is $\lambda_{f_C} = (1, 1, 0, 0, \dots, 0)$, i.e.
`fun i : Fin (n + 1) ↦ if (i : ℕ) ≤ 1 then 1 else 0`. -/
theorem simplifiedANFVec_csrFeedback {n : ℕ} :
    simplifiedANFVec (csrFeedback n) = fun i : Fin (n + 1) ↦ if (i : ℕ) ≤ 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · symm
    refine eq_simplifiedANFVec_of_forall_eq_sum _ fun x ↦ ?_
    simp [elemSymmBool_zero, csrFeedback_apply]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    symm
    refine eq_simplifiedANFVec_of_forall_eq_sum _ fun x ↦ ?_
    let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
    have hsplit : ∀ i : Fin (n + 1),
        (if (i : ℕ) ≤ 1 then (1 : ZMod 2) else 0) * elemSymmBool n i.val x =
          (if i = i₀ then elemSymmBool n 0 x else 0) +
            (if i = i₁ then elemSymmBool n 1 x else 0) := by
      intro i
      rcases eq_or_ne (i : ℕ) 0 with h0 | h0
      · have hi₀ : i = i₀ := Fin.ext h0
        rw [hi₀, ite_eq_left (by simp [i₀]), one_mul, ite_eq_left rfl, ite_eq_right hi₀₁, add_zero]
      · rcases eq_or_ne (i : ℕ) 1 with h1 | h1
        · have hi₁ : i = i₁ := Fin.ext h1
          rw [hi₁, ite_eq_left (by simp [i₁]), one_mul, ite_eq_right hi₀₁.symm, ite_eq_left rfl,
            zero_add]
        · have hgt : ¬((i : ℕ) ≤ 1) := by omega
          have hi₀ : i ≠ i₀ := fun h ↦ h0 (by simp [h, i₀])
          have hi₁ : i ≠ i₁ := fun h ↦ h1 (by simp [h, i₁])
          rw [ite_eq_right hgt, zero_mul, ite_eq_right hi₀, ite_eq_right hi₁, add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, elemSymmBool_zero, elemSymmBool_one, csrFeedback_apply]
    exact add_comm _ 1

/-- The simplified value vector of `psrFeedback n` is $v(f_P) = (0, 1, 0, 1, \dots)$, i.e.
`fun k ↦ ((k : ℕ) : ZMod 2)`. -/
theorem simplifiedValueVec_psrFeedback {n : ℕ} :
    simplifiedValueVec (psrFeedback n) = fun k : Fin (n + 1) ↦ ((k : ℕ) : ZMod 2) := by
  ext k
  rw [simplifiedValueVec_apply, psrFeedback_apply, ← natCast_hammingWeight,
    hammingWeight_canonicalWeightVec_of_le (Nat.le_of_lt_succ k.isLt)]

/-- The simplified ANF vector of `psrFeedback n` is $\lambda_{f_P} = (0, 1, 0, 0, \dots, 0)$, i.e.
`fun i : Fin (n + 1) ↦ if (i : ℕ) = 1 then 1 else 0`. -/
theorem simplifiedANFVec_psrFeedback {n : ℕ} :
    simplifiedANFVec (psrFeedback n) = fun i : Fin (n + 1) ↦ if (i : ℕ) = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · symm
    refine eq_simplifiedANFVec_of_forall_eq_sum _ fun x ↦ ?_
    simp [psrFeedback_apply]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    symm
    refine eq_simplifiedANFVec_of_forall_eq_sum _ fun x ↦ ?_
    let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
    have hterm : ∀ i : Fin (n + 1),
        (if (i : ℕ) = 1 then (1 : ZMod 2) else 0) * elemSymmBool n i.val x =
          if i = i₁ then elemSymmBool n 1 x else 0 := by
      intro i
      rcases eq_or_ne (i : ℕ) 1 with h1 | h1
      · have hi₁ : i = i₁ := Fin.ext h1
        simp [hi₁, i₁]
      · have hi₁ : i ≠ i₁ := fun h ↦ h1 (by simp [h, i₁])
        simp [h1, hi₁]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [elemSymmBool_one, psrFeedback_apply]

/-- Every $n$-variable feedback function in $\varOmega$ is equal to either `psrFeedback n` or
`csrFeedback n`. -/
theorem inOmega_eq_psrFeedback_or_csrFeedback {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsInOmega f) :
    f = psrFeedback n ∨ f = csrFeedback n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rcases zmod_two_eq_zero_or_one (f 0) with h0 | h1
    · left; ext S
      have hS : S = 0 := by ext i; exact Fin.elim0 i
      rw [hS, h0, psrFeedback_apply]; simp
    · right; ext S
      have hS : S = 0 := by ext i; exact Fin.elim0 i
      rw [hS, h1, csrFeedback_apply]; simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    obtain ⟨g, rfl⟩ := (isNonsingular_iff_exists_tailFun hn).mp hf.1
    rcases hf.eq_csrFeedback_or_psrFeedback_of_ofTailFun hn with rfl | rfl
    · exact Or.inr (csrFeedback_eq_ofTailFun hn).symm
    · exact Or.inl (psrFeedback_eq_ofTailFun hn).symm

/-- For any $n$-variable feedback function `f` in $\varOmega$, either
$v(f) = (1, 0, 1, 0, \dots)$ and $\lambda_f = (1, 1, 0, \dots, 0)$, or
$v(f) = (0, 1, 0, 1, \dots)$ and $\lambda_f = (0, 1, 0, \dots, 0)$. -/
theorem inOmega_valueVec_and_anfVec {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsInOmega f) :
    (simplifiedValueVec f = (fun k : Fin (n + 1) ↦ ((k : ℕ) + 1 : ZMod 2)) ∧
        simplifiedANFVec f = (fun i : Fin (n + 1) ↦ if (i : ℕ) ≤ 1 then 1 else 0)) ∨
      (simplifiedValueVec f = (fun k : Fin (n + 1) ↦ ((k : ℕ) : ZMod 2)) ∧
        simplifiedANFVec f = (fun i : Fin (n + 1) ↦ if (i : ℕ) = 1 then 1 else 0)) := by
  rcases inOmega_eq_psrFeedback_or_csrFeedback hf with rfl | rfl
  · exact Or.inr ⟨simplifiedValueVec_psrFeedback, simplifiedANFVec_psrFeedback⟩
  · exact Or.inl ⟨simplifiedValueVec_csrFeedback, simplifiedANFVec_csrFeedback⟩

/-- Complete classification of $\varOmega$: an $n$-stage feedback function belongs to $\varOmega$ if
and only if it is `psrFeedback n` or `csrFeedback n`. -/
theorem isInOmega_iff_eq_psr_or_csr {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} :
    IsInOmega f ↔ f = psrFeedback n ∨ f = csrFeedback n := by
  refine ⟨inOmega_eq_psrFeedback_or_csrFeedback, ?_⟩
  rintro (rfl | rfl)
  · exact isInOmega_psrFeedback
  · exact isInOmega_csrFeedback

/-- Set-level equality $\varOmega = \{\mathrm{PSR}_n, \mathrm{CSR}_n\}$. -/
theorem setOf_isInOmega_eq {n : ℕ} :
    {f : (Fin n → ZMod 2) → ZMod 2 | IsInOmega f} = {psrFeedback n, csrFeedback n} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact isInOmega_iff_eq_psr_or_csr

/-- For every `n`, `psrFeedback n` and `csrFeedback n` are distinct Boolean functions. -/
theorem psrFeedback_ne_csrFeedback (n : ℕ) : psrFeedback n ≠ csrFeedback n := by
  intro h
  have h0 := congr_fun h 0
  rw [psrFeedback_apply, csrFeedback_apply] at h0
  simp at h0

/-- The class $\varOmega$ has cardinality `2`, consisting solely of `psrFeedback n` and
`csrFeedback n`. -/
theorem card_filter_isInOmega {n : ℕ} :
    (Finset.univ.filter (@IsInOmega n)).card = 2 := by
  classical
  have hfilt : Finset.univ.filter (@IsInOmega n) = {psrFeedback n, csrFeedback n} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact isInOmega_iff_eq_psr_or_csr
  rw [hfilt, Finset.card_pair (psrFeedback_ne_csrFeedback n)]

/-! ### 5. Hypothesis-Sharpness and Concrete Non-$\varOmega$ Witnesses -/

/-- Sharpness of the nonsingularity condition in `IsInOmega`: for every `1 ≤ n`, the singular
zero feedback function `0` has all cycle periods equal to `1` (hence dividing `n + 1`), yet is
neither `psrFeedback n` nor `csrFeedback n`. -/
theorem exists_singular_all_cycles_dvd_succ {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : (Fin n → ZMod 2) → ZMod 2,
      ¬IsNonsingular f ∧
        (∀ C ∈ fsrCycles f, C.length ∣ (n + 1)) ∧
        f ≠ psrFeedback n ∧ f ≠ csrFeedback n := by
  let f₀ : (Fin n → ZMod 2) → ZMod 2 := 0
  have hnilp : ∀ S : Fin n → ZMod 2, (fsrNext f₀)^[n] S = 0 := by
    intro S
    ext j
    rw [iterate_fsrNext_apply f₀ S n j, add_comm n j.val,
      (apply_iterate_fsrNext hn f₀ S j.val).symm]
    rfl
  have h0 : fsrNext f₀ 0 = 0 := by
    ext i; by_cases hi : (i : ℕ) + 1 < n <;> simp [fsrNext_apply, hi, f₀]
  have hsing : ¬IsNonsingular f₀ := by
    rw [isNonsingular_iff_injective]
    intro hinj
    have hconj : fsrNext f₀ (conjugateState 0) = 0 := by
      ext i
      by_cases hi : (i : ℕ) + 1 < n
      · simp [fsrNext_apply, hi, conjugateState_apply]
      · simp [fsrNext_apply, hi, f₀]
    exact conjugateState_ne_self hn 0 (hinj (hconj.trans h0.symm))
  have hdvd : ∀ C ∈ fsrCycles f₀, C.length ∣ (n + 1) := by
    intro C hC
    obtain ⟨S, hSp, rfl⟩ := mem_fsrCycles_iff.mp hC
    obtain ⟨m, hm, hper⟩ := hSp
    have hmul : (fsrNext f₀)^[m * n] S = S := hper.mul_const n
    have hS0 : S = 0 := by
      have hsplit : m * n = n + (m - 1) * n := by
        cases m with
        | zero => omega
        | succ k => simp [Nat.succ_mul, add_comm]
      rw [← hmul, hsplit, Function.iterate_add_apply, hnilp]
    subst hS0
    have hlen1 : (Function.periodicOrbit (fsrNext f₀) 0).length ∣ 1 := by
      rw [Function.periodicOrbit_length, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
      exact h0
    exact hlen1.trans (one_dvd (n + 1))
  have hne_psr : f₀ ≠ psrFeedback n := fun h ↦ by
    have h1 := congr_fun h (canonicalWeightVec n 1)
    rw [psrFeedback_apply, ← natCast_hammingWeight,
      hammingWeight_canonicalWeightVec_of_le hn] at h1
    exact zero_ne_one (h1 : (0 : ZMod 2) = 1)
  have hne_csr : f₀ ≠ csrFeedback n := fun h ↦ by
    have hc := congr_fun h 0; rw [csrFeedback_apply] at hc; simp [f₀] at hc
  exact ⟨f₀, hsing, hdvd, hne_psr, hne_csr⟩

private lemma minimalPeriod_eq_of_prime {α : Type*} {r : α → α} {x : α} {p : ℕ}
    (hp : Nat.Prime p) (hper : Function.IsPeriodicPt r p x) (hne : r x ≠ x) :
    Function.minimalPeriod r x = p := by
  rcases hp.eq_one_or_self_of_dvd _ (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper) with
    h1 | hp_eq
  · exfalso
    have hdvd1 : Function.minimalPeriod r x ∣ 1 := by rw [h1]
    have hfix : Function.IsPeriodicPt r 1 x :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd1
    exact hne hfix
  · exact hp_eq

/-- Concrete $3$-stage nonsingular linear feedback function $f(x_0, x_1, x_2) = x_0 \oplus x_1$
outside $\varOmega$: the orbit of $(0, 0, 1)$ has minimal period `7` (not dividing `4`). -/
theorem not_isInOmega_linear_lfsr_three :
    let f : (Fin 3 → ZMod 2) → ZMod 2 := ofTailFun (fun u : Fin 2 → ZMod 2 ↦ u 0)
    IsNonsingular f ∧
      (∃ C ∈ fsrCycles f, C.length = 7 ∧ ¬(C.length ∣ 4)) ∧
      ¬IsInOmega f := by
  intro f
  have hn : 1 ≤ 3 := by omega
  have hf_ns : IsNonsingular f := isNonsingular_ofTailFun hn _
  let S₀ : Fin 3 → ZMod 2 := ![0, 0, 1]
  have hstep : ∀ (a b c : ZMod 2), fsrNext f ![a, b, c] = ![b, c, a + b] := fun a b c ↦ by
    ext i; fin_cases i <;> simp [f, fsrNext_apply, ofTailFun_apply_of_one_le hn, tailVars_apply]
  have h7 : Function.IsPeriodicPt (fsrNext f) 7 S₀ := by
    change (fsrNext f)^[7] S₀ = S₀
    simp only [S₀, Function.iterate_succ_apply', Function.iterate_zero_apply, hstep]; decide
  have hne1 : fsrNext f S₀ ≠ S₀ := fun h ↦ by
    have h1 := congr_fun h 1; rw [hstep] at h1; revert h1; decide
  have hmin := minimalPeriod_eq_of_prime (by decide : Nat.Prime 7) h7 hne1
  let C := Function.periodicOrbit (fsrNext f) S₀
  have hC : C ∈ fsrCycles f := hf_ns.periodicOrbit_mem_fsrCycles S₀
  have hClen : C.length = 7 := (Function.periodicOrbit_length).trans hmin
  have hndvd : ¬(C.length ∣ 4) := by rw [hClen]; omega
  exact ⟨hf_ns, ⟨C, hC, hClen, hndvd⟩, fun hΩ ↦ hndvd (hΩ.2 C hC)⟩

/-- Concrete $3$-stage nonsingular nonlinear feedback function
$f(x_0, x_1, x_2) = x_0 \oplus x_1 x_2$ whose tail function $g(x_1, x_2) = x_1 x_2$ is symmetric,
yet the orbit of $(0, 0, 1)$ has minimal period `3` (not dividing `4`), so `¬IsInOmega f`. -/
theorem not_isInOmega_nonlinear_symm_three :
    let g : (Fin 2 → ZMod 2) → ZMod 2 := fun u ↦ u 0 * u 1
    let f : (Fin 3 → ZMod 2) → ZMod 2 := ofTailFun g
    IsNonsingular f ∧ IsSymmetricBoolFun g ∧
      (∃ C ∈ fsrCycles f, C.length = 3 ∧ ¬(C.length ∣ 4)) ∧
      ¬IsInOmega f := by
  intro g f
  have hn : 1 ≤ 3 := by omega
  have hf_ns : IsNonsingular f := isNonsingular_ofTailFun hn g
  have hg_symm : IsSymmetricBoolFun g := by
    have helem : g = elemSymmBool 2 2 := by
      ext u; rw [elemSymmBool_def]
      have huniv : ((Finset.univ : Finset (Fin 2)).powersetCard 2) = {Finset.univ} := by decide
      rw [huniv, Finset.sum_singleton, Fin.prod_univ_two]
    exact helem ▸ isSymmetricBoolFun_elemSymmBool 2 2
  let S₀ : Fin 3 → ZMod 2 := ![0, 0, 1]
  have hstep : ∀ (a b c : ZMod 2), fsrNext f ![a, b, c] = ![b, c, a + b * c] := fun a b c ↦ by
    ext i; fin_cases i <;> simp [f, g, fsrNext_apply, ofTailFun_apply_of_one_le hn, tailVars_apply]
  have h3 : Function.IsPeriodicPt (fsrNext f) 3 S₀ := by
    change (fsrNext f)^[3] S₀ = S₀
    simp only [S₀, Function.iterate_succ_apply', Function.iterate_zero_apply, hstep]; decide
  have hne1 : fsrNext f S₀ ≠ S₀ := fun h ↦ by
    have h1 := congr_fun h 1; rw [hstep] at h1; revert h1; decide
  have hmin := minimalPeriod_eq_of_prime (by decide : Nat.Prime 3) h3 hne1
  let C := Function.periodicOrbit (fsrNext f) S₀
  have hC : C ∈ fsrCycles f := hf_ns.periodicOrbit_mem_fsrCycles S₀
  have hClen : C.length = 3 := (Function.periodicOrbit_length).trans hmin
  have hndvd : ¬(C.length ∣ 4) := by rw [hClen]; omega
  exact ⟨hf_ns, hg_symm, ⟨C, hC, hClen, hndvd⟩, fun hΩ ↦ hndvd (hΩ.2 C hC)⟩

end Papers.arxiv_2011_09939
