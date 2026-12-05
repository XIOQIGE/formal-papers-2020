module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.Defs
public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.POVM

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum 2XOR Games, Tsirelson's Theorem, and Two-Eigenvalue Atom Families

This module formalizes Appendix B.1 of Mohanty–O'Donnell–Paredes (STACS 2020) together with
the concrete two-eigenvalue atom families studied in the paper:

* **Nonlocal 2XOR games (Definition 26)**: `Nonlocal2XORGame`, `classicalValue`, `quantumValue`,
  and equivalence of `classicalValue` with `TwoXORInstance.optVal`.
* **Tsirelson's theorem for general 2XOR games (Theorem 27)**: `quantumValue_eq_sdpVal`,
  proved unconditionally via real/imaginary splitting with Naimark unit-ball padding for the
  upper bound and an explicit inductive Clifford-algebra construction built from
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ` for the lower bound.
* **CHSH and `Sort_4` (Example 28)**: `chshGame`, `optVal_chsh = 1 / 2`,
  `sdpVal_chsh = 1 / √2`, `sort4Pred`, and the exact degree-2 Fourier identity
  `CHSH(x) = Sort_4(x₂, x₃, x₁, x₄) - 1/2`.
* **Two-eigenvalue atom families**: `walshHadamard`, `forrelationAtom` (eigenvalues `±2^{k/2}`),
  `sort4Atom` (`= forrelationAtom 1`), `completeAtom` (`K_r`, eigenvalues `r - 1, -1`), and
  `negCompleteAtom` (`-K_r`, eigenvalues `1, -(r - 1)`, covering NAE-3SAT at `r = 3`).
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix RealInnerProductSpace Kronecker ComplexOrder
open Matrix Cslib.Quantum Cslib.PCP

/-! ### Nonlocal 2XOR games (Definition 26) -/

/-- A bipartite 2XOR instance viewed as a 2-player 1-round nonlocal 2XOR game. (Definition 26) -/
@[ext]
structure Nonlocal2XORGame (U V E : Type*) where
  /-- Question pair `(u, v)` sent to Alice and Bob on edge `e`. -/
  endpoints : E → U × V
  /-- Edge weight `wt(e) ∈ ℝ` (typically `±1`). -/
  wt : E → ℝ

/-- Forget the bipartition to view a nonlocal 2XOR game as a `TwoXORInstance` on `U ⊕ V`. -/
def Nonlocal2XORGame.toTwoXORInstance {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    (G : Nonlocal2XORGame U V E) : TwoXORInstance (U ⊕ V) E where
  endpoints := fun e ↦ (Sum.inl (G.endpoints e).1, Sum.inr (G.endpoints e).2)
  wt := G.wt
  loopless := fun _ ↦ Sum.inl_ne_inr

theorem Nonlocal2XORGame.toTwoXORInstance_endpoints {U V E : Type*}
    [Fintype U] [Fintype V] [Fintype E] (G : Nonlocal2XORGame U V E) (e : E) :
    G.toTwoXORInstance.endpoints e =
      (Sum.inl (G.endpoints e).1, Sum.inr (G.endpoints e).2) := by
  unfold Nonlocal2XORGame.toTwoXORInstance
  rfl

theorem Nonlocal2XORGame.toTwoXORInstance_wt {U V E : Type*}
    [Fintype U] [Fintype V] [Fintype E] (G : Nonlocal2XORGame U V E) (e : E) :
    G.toTwoXORInstance.wt e = G.wt e := by
  unfold Nonlocal2XORGame.toTwoXORInstance
  rfl

/-- Expected value of a deterministic `±1` strategy `(a, b)` in a nonlocal 2XOR game. -/
noncomputable def Nonlocal2XORGame.classicalStrategyVal {U V E : Type*} [Fintype E]
    (G : Nonlocal2XORGame U V E) (a : U → ℤˣ) (b : V → ℤˣ) : ℝ :=
  (∑ e : E, G.wt e * ((a (G.endpoints e).1 : ℤ) : ℝ) * ((b (G.endpoints e).2 : ℤ) : ℝ)) /
    (Fintype.card E : ℝ)

/-- Optimal classical value of a nonlocal 2XOR game over `±1` strategies. (Definition 26) -/
noncomputable def Nonlocal2XORGame.classicalValue {U V E : Type*} [Fintype E]
    (G : Nonlocal2XORGame U V E) : ℝ :=
  sSup {r : ℝ | ∃ (a : U → ℤˣ) (b : V → ℤˣ), r = G.classicalStrategyVal a b}

/-- Definition 26 remark: the optimal classical value of a nonlocal 2XOR game equals `OPT(I)`. -/
theorem Nonlocal2XORGame.classicalValue_eq_optVal {U V E : Type*}
    [Fintype U] [Fintype V] [Fintype E] (G : Nonlocal2XORGame U V E) :
    G.classicalValue = G.toTwoXORInstance.optVal := by
  rw [TwoXORInstance.optVal_eq_sSup]
  unfold Nonlocal2XORGame.classicalValue
  congr 1
  ext r
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨Sum.elim a b, ?_⟩
    simp only [Nonlocal2XORGame.classicalStrategyVal, TwoXORInstance.evalSign_eq,
      Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt,
      Sum.elim_inl, Sum.elim_inr]
  · rintro ⟨x, rfl⟩
    refine ⟨x ∘ Sum.inl, x ∘ Sum.inr, ?_⟩
    simp only [Nonlocal2XORGame.classicalStrategyVal, TwoXORInstance.evalSign_eq,
      Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt,
      Function.comp_apply]

/-- Expected value of a finite-dimensional entangled quantum strategy `S` in a nonlocal 2XOR
game `G`, using `Cslib.PCP.QuantumStrategy.correlation`. -/
noncomputable def Nonlocal2XORGame.quantumStrategyVal {U V E ι κ : Type*}
    [Fintype E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Nonlocal2XORGame U V E) (S : QuantumStrategy U V Bool Bool ι κ) : ℝ :=
  (∑ e : E, G.wt e * S.correlation (G.endpoints e).1 (G.endpoints e).2) /
    (Fintype.card E : ℝ)

/-- Optimal quantum value of a nonlocal 2XOR game over all finite-dimensional entangled
strategies. (Theorem 27) -/
noncomputable def Nonlocal2XORGame.quantumValue {U V E : Type*} [Fintype E]
    (G : Nonlocal2XORGame U V E) : ℝ :=
  sSup {r : ℝ | ∃ (dA dB : ℕ) (S : QuantumStrategy U V Bool Bool (Fin dA) (Fin dB)),
    r = G.quantumStrategyVal S}

private theorem correlation_reindex {U V ι κ ι' κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (S : QuantumStrategy U V Bool Bool ι κ) (e : ι ≃ ι') (f : κ ≃ κ') (u : U) (v : V) :
    (S.reindex e f).correlation u v = S.correlation u v := by
  simp only [QuantumStrategy.correlation_eq]
  have hprob : ∀ a b, (S.reindex e f).prob u v a b = S.prob u v a b := by
    intro a b
    have h := congr_arg (fun p ↦ (p (a, b)).toReal) (S.answers_reindex e f u v)
    simp only [QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq] at h
    rw [ENNReal.toReal_ofReal ((S.reindex e f).prob_nonneg u v a b),
      ENNReal.toReal_ofReal (S.prob_nonneg u v a b)] at h
    exact h
  simp only [hprob]

theorem Nonlocal2XORGame.quantumStrategyVal_reindex {U V E ι κ ι' κ' : Type*}
    [Fintype E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (G : Nonlocal2XORGame U V E) (S : QuantumStrategy U V Bool Bool ι κ)
    (e : ι ≃ ι') (f : κ ≃ κ') :
    G.quantumStrategyVal (S.reindex e f) = G.quantumStrategyVal S := by
  simp only [Nonlocal2XORGame.quantumStrategyVal, correlation_reindex]

/-! ### Pauli `Y` and inductive Clifford algebra generators -/

/-- The Pauli `Y` matrix `i · σ_X σ_Z` on `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (pauliX * pauliZ)

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  rw [Matrix.IsHermitian, pauliY, conjTranspose_smul, conjTranspose_mul,
    pauliX_isHermitian.eq, pauliZ_isHermitian.eq, pauliZ_mul_pauliX]
  simp [smul_neg, neg_smul]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  calc
    (-1 : ℂ) • (pauliX * pauliZ * (pauliX * pauliZ))
        = (-1 : ℂ) • (pauliX * (pauliZ * pauliX) * pauliZ) := by
          simp only [Matrix.mul_assoc]
    _ = (-1 : ℂ) • (pauliX * (-(pauliX * pauliZ)) * pauliZ) := by
          rw [pauliZ_mul_pauliX]
    _ = (pauliX * pauliX) * (pauliZ * pauliZ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, one_smul, neg_neg,
            Matrix.mul_assoc]
    _ = 1 := by
          rw [pauliX_mul_self, pauliZ_mul_self, Matrix.mul_one]

theorem pauliX_mul_pauliY : pauliX * pauliY = -(pauliY * pauliX) := by
  rw [pauliY, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc
    pauliX * (pauliX * pauliZ) = (pauliX * pauliX) * pauliZ := (Matrix.mul_assoc _ _ _).symm
    _ = pauliZ := by rw [pauliX_mul_self, Matrix.one_mul]
    _ = -(-(pauliZ)) := by simp
    _ = -(pauliX * (-(pauliX * pauliZ))) := by
          simp only [Matrix.mul_neg, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]
    _ = -(pauliX * (pauliZ * pauliX)) := by rw [pauliZ_mul_pauliX]
    _ = -(pauliX * pauliZ * pauliX) := by rw [Matrix.mul_assoc]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  rw [pauliY, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc
    pauliZ * (pauliX * pauliZ) = (pauliZ * pauliX) * pauliZ := (Matrix.mul_assoc _ _ _).symm
    _ = (-(pauliX * pauliZ)) * pauliZ := by rw [pauliZ_mul_pauliX]
    _ = -(pauliX * (pauliZ * pauliZ)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(pauliX * pauliZ * pauliZ) := by rw [Matrix.mul_assoc]

private lemma kronecker_isHermitian {ι κ : Type*} {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  have h1 := congr_fun (congr_fun hA.eq i₁) i₂
  have h2 := congr_fun (congr_fun hB.eq k₁) k₂
  simp only [conjTranspose_apply, kroneckerMap_apply, star_mul'] at h1 h2 ⊢
  rw [h1, h2, mul_comm]

private lemma kronecker_neg_left {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kroneckerMap_apply]

private lemma kronecker_neg_right {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kroneckerMap_apply]

private lemma reindex_isHermitian {ι κ : Type*} (e : ι ≃ κ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (Matrix.reindex e e A).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun hA.eq (e.symm i)) (e.symm j)
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply, conjTranspose_apply] using h

private lemma reindex_mul_eq {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : ι ≃ κ) (A B : Matrix ι ι R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))

private lemma reindex_one_eq {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R] [One R]
    (e : ι ≃ κ) : Matrix.reindex e e (1 : Matrix ι ι R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma reindex_neg_eq {ι κ R : Type*} [Neg R] (e : ι ≃ κ) (A : Matrix ι ι R) :
    Matrix.reindex e e (-A) = -(Matrix.reindex e e A) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private noncomputable def finBoolSplit (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
  Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool)

/-- Inductive family of `2k` Hermitian anticommuting involutions of size `2^k × 2^k`
(generating the complex Clifford algebra `Cl_{2k}`). -/
noncomputable def cliffordOp : (k : ℕ) → Fin (2 * k) → Matrix (Fin k → Bool) (Fin k → Bool) ℂ
  | 0, i => Fin.elim0 i
  | k + 1, i =>
      let e := finBoolSplit k
      if h : i.val < 2 * k then
        Matrix.reindex e e (pauliZ ⊗ₖ cliffordOp k ⟨i.val, h⟩)
      else if i.val = 2 * k then
        Matrix.reindex e e (pauliX ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))
      else
        Matrix.reindex e e (pauliY ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))

theorem cliffordOp_isHermitian (k : ℕ) (i : Fin (2 * k)) :
    (cliffordOp k i).IsHermitian := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [cliffordOp]
      split_ifs with h1 h2
      · exact reindex_isHermitian _ (kronecker_isHermitian pauliZ_isHermitian (ih _))
      · exact reindex_isHermitian _ (kronecker_isHermitian pauliX_isHermitian isHermitian_one)
      · exact reindex_isHermitian _ (kronecker_isHermitian pauliY_isHermitian isHermitian_one)

theorem cliffordOp_mul_self (k : ℕ) (i : Fin (2 * k)) :
    cliffordOp k i * cliffordOp k i = 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [cliffordOp]
      split_ifs with h1 h2
      · rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, pauliZ_mul_self, ih _,
          Matrix.one_kronecker_one, reindex_one_eq]
      · rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, pauliX_mul_self, Matrix.mul_one,
          Matrix.one_kronecker_one, reindex_one_eq]
      · rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, pauliY_mul_self, Matrix.mul_one,
          Matrix.one_kronecker_one, reindex_one_eq]

theorem cliffordOp_anticommute (k : ℕ) {i j : Fin (2 * k)} (hne : i ≠ j) :
    cliffordOp k i * cliffordOp k j = -(cliffordOp k j * cliffordOp k i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      have hi_lt : i.val < 2 * k + 2 := by omega
      have hj_lt : j.val < 2 * k + 2 := by omega
      have hXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by rw [pauliZ_mul_pauliX, neg_neg]
      have hYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by rw [pauliZ_mul_pauliY, neg_neg]
      have hYX : pauliY * pauliX = -(pauliX * pauliY) := by rw [pauliX_mul_pauliY, neg_neg]
      simp only [cliffordOp]
      by_cases hi1 : i.val < 2 * k
      · simp only [hi1, dite_true]
        by_cases hj1 : j.val < 2 * k
        · simp only [hj1, dite_true]
          have hne' : (⟨i.val, hi1⟩ : Fin (2 * k)) ≠ ⟨j.val, hj1⟩ := by
            intro h; exact hne_val (Fin.mk.inj h)
          rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ih hne', kronecker_neg_right, reindex_neg_eq]
        · simp only [hj1, dite_false]
          by_cases hj2 : j.val = 2 * k
          · simp only [hj2, ite_true]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliX, Matrix.mul_one, Matrix.one_mul,
              kronecker_neg_left, reindex_neg_eq]
          · simp only [hj2, ite_false]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliY, Matrix.mul_one, Matrix.one_mul,
              kronecker_neg_left, reindex_neg_eq]
      · simp only [hi1, dite_false]
        by_cases hi2 : i.val = 2 * k
        · simp only [hi2, ite_true]
          by_cases hj1 : j.val < 2 * k
          · simp only [hj1, dite_true]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hXZ,
              kronecker_neg_left, reindex_neg_eq]
          · simp only [hj1, dite_false]
            by_cases hj2 : j.val = 2 * k
            · exact absurd (hi2.trans hj2.symm) hne_val
            · simp only [hj2, ite_false]
              rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, pauliX_mul_pauliY, kronecker_neg_left, reindex_neg_eq]
        · simp only [hi2, ite_false]
          by_cases hj1 : j.val < 2 * k
          · simp only [hj1, dite_true]
            rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hYZ,
              kronecker_neg_left, reindex_neg_eq]
          · simp only [hj1, dite_false]
            by_cases hj2 : j.val = 2 * k
            · simp only [hj2, ite_true]
              rw [reindex_mul_eq, reindex_mul_eq, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, hYX, kronecker_neg_left, reindex_neg_eq]
            · omega

theorem trace_cliffordOp_mul (k : ℕ) (i j : Fin (2 * k)) :
    Matrix.trace (cliffordOp k i * cliffordOp k j) = if i = j then (2 ^ k : ℂ) else 0 := by
  by_cases h : i = j
  · subst h
    simp only [ite_true, cliffordOp_mul_self, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [h, ite_false]
    have htr : Matrix.trace (cliffordOp k i * cliffordOp k j) =
        -Matrix.trace (cliffordOp k i * cliffordOp k j) := by
      calc
        Matrix.trace (cliffordOp k i * cliffordOp k j)
            = Matrix.trace (-(cliffordOp k j * cliffordOp k i)) := by
              rw [cliffordOp_anticommute k h]
        _ = -Matrix.trace (cliffordOp k j * cliffordOp k i) := Matrix.trace_neg _
        _ = -Matrix.trace (cliffordOp k i * cliffordOp k j) := by rw [Matrix.trace_mul_comm]
    have h2 : (2 : ℂ) * Matrix.trace (cliffordOp k i * cliffordOp k j) = 0 := by
      linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Tsirelson's Theorem for General 2XOR Games (Theorem 27) -/

private lemma star_dotProduct_self_re {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) :
    (star w.ofLp ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma observable_mulVec_norm_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : POVM Bool ι) (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖WithLp.toLp 2 (((M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp))‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have hpsd : (1 - M.observable * M.observable).PosSemidef :=
    M.posSemidef_one_sub_observable_mul_self
  have hpsd_kron : ((1 - M.observable * M.observable) ⊗ₖ (1 : Matrix κ κ ℂ)).PosSemidef :=
    hpsd.kronecker Matrix.PosSemidef.one
  have hquad : 0 ≤ (star ψ.ofLp ⬝ᵥ
      (((1 - M.observable * M.observable) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_kron).2 ψ.ofLp
    exact (Complex.nonneg_iff.mp h).1
  have hdiff : ((1 - M.observable * M.observable) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      1 - (M.observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [(kronecker_isHermitian M.isHermitian_observable isHermitian_one).eq,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.one_kronecker_one]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [hi, hk, kroneckerMap_apply]
  rw [hdiff, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
    star_dotProduct_self_re] at hquad
  have h2 : (star ψ.ofLp ⬝ᵥ (((M.observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *
      (M.observable ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ ψ.ofLp)).re =
      ‖WithLp.toLp 2 ((M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)‖ ^ 2 := by
    set w : ι × κ → ℂ := (M.observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp
    have hassoc : star ψ.ofLp ⬝ᵥ (((M.observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *
        (M.observable ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ ψ.ofLp) = star w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hassoc]
    exact star_dotProduct_self_re (WithLp.toLp 2 w)
  linarith

private lemma observable_mulVec_norm_le_right {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (N : POVM Bool κ) (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖WithLp.toLp 2 ((((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) *ᵥ ψ.ofLp))‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have hpsd : (1 - N.observable * N.observable).PosSemidef :=
    N.posSemidef_one_sub_observable_mul_self
  have hpsd_kron : ((1 : Matrix ι ι ℂ) ⊗ₖ (1 - N.observable * N.observable)).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hpsd
  have hquad : 0 ≤ (star ψ.ofLp ⬝ᵥ
      (((1 : Matrix ι ι ℂ) ⊗ₖ (1 - N.observable * N.observable)) *ᵥ ψ.ofLp)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd_kron).2 ψ.ofLp
    exact (Complex.nonneg_iff.mp h).1
  have hdiff : ((1 : Matrix ι ι ℂ) ⊗ₖ (1 - N.observable * N.observable)) =
      1 - ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) := by
    rw [(kronecker_isHermitian isHermitian_one N.isHermitian_observable).eq,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.one_kronecker_one]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;>
      simp [hi, hk, kroneckerMap_apply]
  rw [hdiff, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
    star_dotProduct_self_re] at hquad
  have h2 : (star ψ.ofLp ⬝ᵥ ((((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)ᴴ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)) *ᵥ ψ.ofLp)).re =
      ‖WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) *ᵥ ψ.ofLp)‖ ^ 2 := by
    set w : ι × κ → ℂ := ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable) *ᵥ ψ.ofLp
    have hassoc : star ψ.ofLp ⬝ᵥ ((((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)ᴴ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ N.observable)) *ᵥ ψ.ofLp) = star w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hassoc]
    exact star_dotProduct_self_re (WithLp.toLp 2 w)
  linarith

/-- Every finite-dimensional POVM quantum strategy has a unit-vector Gram representation whose
inner products equal `S.correlation u v`. -/
theorem exists_unitVec_of_quantumStrategy {U V ι κ : Type*}
    [Finite U] [Finite V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy U V Bool Bool ι κ) :
    ∃ (X : Matrix (U ⊕ V) (U ⊕ V) ℝ), X.PosSemidef ∧ (∀ w, X w w = 1) ∧
      ∀ u v, X (.inl u) (.inr v) = S.correlation u v := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have : Fintype V := Fintype.ofFinite V
  let α := ((ι × κ) × Bool) ⊕ (U ⊕ V)
  let vA : U → EuclideanSpace ℂ (ι × κ) := fun u ↦
    WithLp.toLp 2 (((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ S.state.ofLp)
  let vB : V → EuclideanSpace ℂ (ι × κ) := fun v ↦
    WithLp.toLp 2 ((((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp))
  have hvA : ∀ u, ‖vA u‖ ^ 2 ≤ 1 := fun u ↦ by
    simpa [S.norm_state] using observable_mulVec_norm_le (S.alice u) S.state
  have hvB : ∀ v, ‖vB v‖ ^ 2 ≤ 1 := fun v ↦ by
    simpa [S.norm_state] using observable_mulVec_norm_le_right (S.bob v) S.state
  let vecA : U → EuclideanSpace ℝ α := fun u ↦
    WithLp.toLp 2 (Sum.elim
      (fun (p : (ι × κ) × Bool) ↦ if p.2 then ((vA u).ofLp p.1).im else ((vA u).ofLp p.1).re)
      (Sum.elim (fun u' ↦ if u = u' then Real.sqrt (1 - ‖vA u‖ ^ 2) else 0) (fun _ ↦ 0)))
  let vecB : V → EuclideanSpace ℝ α := fun v ↦
    WithLp.toLp 2 (Sum.elim
      (fun (p : (ι × κ) × Bool) ↦ if p.2 then ((vB v).ofLp p.1).im else ((vB v).ofLp p.1).re)
      (Sum.elim (fun _ ↦ 0) (fun v' ↦ if v = v' then Real.sqrt (1 - ‖vB v‖ ^ 2) else 0)))
  let vec : U ⊕ V → EuclideanSpace ℝ α := Sum.elim vecA vecB
  have hnorm_vec : ∀ w, ‖vec w‖ = 1 := by
    intro w
    have hsq : ‖vec w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      cases w with
      | inl u =>
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
          simp only [vec, vecA, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
          have h1 : ∑ ik : ι × κ, ∑ b : Bool,
              (if b then ((vA u).ofLp ik).im else ((vA u).ofLp ik).re) ^ 2 = ‖vA u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            ring
          have h2 : ∑ u' : U, (if u = u' then Real.sqrt (1 - ‖vA u‖ ^ 2) else 0) ^ 2 =
              1 - ‖vA u‖ ^ 2 := by
            rw [Finset.sum_eq_single u]
            · simp [Real.sq_sqrt (sub_nonneg.mpr (hvA u))]
            · intro u' _ hne; simp [hne.symm]
            · simp
          have h3 : (∑ _ : V, (0 : ℝ) ^ 2) = 0 := by simp
          rw [h1, h2, h3]
          ring
      | inr v =>
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
          simp only [vec, vecB, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
          have h1 : ∑ ik : ι × κ, ∑ b : Bool,
              (if b then ((vB v).ofLp ik).im else ((vB v).ofLp ik).re) ^ 2 = ‖vB v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun ik _ ↦ ?_
            rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            ring
          have h2 : (∑ _ : U, (0 : ℝ) ^ 2) = 0 := by simp
          have h3 : ∑ v' : V, (if v = v' then Real.sqrt (1 - ‖vB v‖ ^ 2) else 0) ^ 2 =
              1 - ‖vB v‖ ^ 2 := by
            rw [Finset.sum_eq_single v]
            · simp [Real.sq_sqrt (sub_nonneg.mpr (hvB v))]
            · intro v' _ hne; simp [hne.symm]
            · simp
          rw [h1, h2, h3]
          ring
    nlinarith [norm_nonneg (vec w)]
  refine ⟨Matrix.of fun w₁ w₂ ↦ ⟪vec w₁, vec w₂⟫, TwoXORInstance.posSemidef_gram vec, ?_, ?_⟩
  · intro w
    simp [Matrix.of_apply, hnorm_vec w]
  · intro u v
    simp only [Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change ∑ idx : α, (vec (.inr v)).ofLp idx * (vec (.inl u)).ofLp idx = S.correlation u v
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [vec, vecA, vecB, Sum.elim_inl, Sum.elim_inr]
    have hzero1 : (∑ u' : U, (0 : ℝ) *
        (if u = u' then Real.sqrt (1 - ‖vA u‖ ^ 2) else 0)) = 0 := by simp
    have hzero2 : (∑ v' : V, (if v = v' then Real.sqrt (1 - ‖vB v‖ ^ 2) else 0) * (0 : ℝ)) = 0 := by
      simp
    have hmain : ∑ ik : ι × κ, ∑ b : Bool,
        (if b then ((vB v).ofLp ik).im else ((vB v).ofLp ik).re) *
        (if b then ((vA u).ofLp ik).im else ((vA u).ofLp ik).re) =
        S.correlation u v := by
      have hre_inner : ∑ ik : ι × κ, ∑ b : Bool,
          (if b then ((vB v).ofLp ik).im else ((vB v).ofLp ik).re) *
          (if b then ((vA u).ofLp ik).im else ((vA u).ofLp ik).re) =
          (star (vA u).ofLp ⬝ᵥ (vB v).ofLp).re := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Fintype.sum_bool, ite_true, Bool.false_eq_true,
          ite_false]
        refine Finset.sum_congr rfl fun ik _ ↦ by ring
      rw [hre_inner, QuantumStrategy.correlation]
      congr 1
      dsimp only [vA, vB]
      have hA_herm : ((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ)).IsHermitian :=
        kronecker_isHermitian (S.alice u).isHermitian_observable isHermitian_one
      calc
        star (((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ S.state.ofLp) ⬝ᵥ
            (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp)
            = (star S.state.ofLp ᵥ* ((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) ⬝ᵥ
                (((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp) := by
              rw [Matrix.star_mulVec]
        _ = star S.state.ofLp ⬝ᵥ ((((S.alice u).observable ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *
              ((1 : Matrix ι ι ℂ) ⊗ₖ (S.bob v).observable)) *ᵥ S.state.ofLp) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star S.state.ofLp ⬝ᵥ
              (((S.alice u).observable ⊗ₖ (S.bob v).observable) *ᵥ S.state.ofLp) := by
              rw [hA_herm.eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hmain, hzero1, hzero2]
    ring

/-- Upper bound of Theorem 27: every quantum strategy achieves value at most `SDP(I)`. -/
theorem Nonlocal2XORGame.quantumStrategyVal_le_sdpVal {U V E ι κ : Type*}
    [Fintype U] [Fintype V] [Fintype E] [Nonempty (U ⊕ V)] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Nonlocal2XORGame U V E) (S : QuantumStrategy U V Bool Bool ι κ) :
    G.quantumStrategyVal S ≤ G.toTwoXORInstance.sdpVal := by
  classical
  obtain ⟨X, hX, hdiag, hcorr⟩ := exists_unitVec_of_quantumStrategy S
  obtain ⟨x, hx, hgram⟩ := TwoXORInstance.exists_unitVec_gram_eq hX hdiag
  have hval : G.quantumStrategyVal S = G.toTwoXORInstance.evalVec x := by
    simp only [Nonlocal2XORGame.quantumStrategyVal, TwoXORInstance.evalVec_eq,
      Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hgram, hcorr]
  rw [hval]
  exact G.toTwoXORInstance.evalVec_le_sdpVal hx

/-- Tsirelson's Clifford-algebra construction: any Gram correlations of real unit vectors
`x : U → ℝ^m`, `y : V → ℝ^m` are realized exactly by a maximally-entangled quantum strategy of
local dimension `2^m`. -/
theorem exists_quantumStrategy_of_unitVec {U V : Type*} {m : ℕ}
    (x : U → EuclideanSpace ℝ (Fin m)) (y : V → EuclideanSpace ℝ (Fin m))
    (hx : ∀ u, ‖x u‖ = 1) (hy : ∀ v, ‖y v‖ = 1) :
    ∃ S : QuantumStrategy U V Bool Bool (Fin (2 ^ m)) (Fin (2 ^ m)),
      ∀ u v, S.correlation u v = ⟪x u, y v⟫ := by
  let idx : Fin m → Fin (2 * m) := fun i ↦ ⟨i.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun i j h ↦
    Fin.ext (by simpa [idx] using congr_arg Fin.val h)
  let A : U → Matrix (Fin m → Bool) (Fin m → Bool) ℂ := fun u ↦
    ∑ i : Fin m, ((x u).ofLp i : ℂ) • cliffordOp m (idx i)
  let B : V → Matrix (Fin m → Bool) (Fin m → Bool) ℂ := fun v ↦
    ∑ j : Fin m, ((y v).ofLp j : ℂ) • (cliffordOp m (idx j))ᵀ
  have hA_herm : ∀ u, (A u).IsHermitian := by
    intro u
    rw [Matrix.IsHermitian]
    dsimp only [A]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_smul, (cliffordOp_isHermitian m (idx i)).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hB_herm : ∀ v, (B v).IsHermitian := by
    intro v
    rw [Matrix.IsHermitian]
    dsimp only [B]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    ext a b
    have h := congr_fun (congr_fun (cliffordOp_isHermitian m (idx j)).eq b) a
    simpa [conjTranspose_apply, transpose_apply] using h
  have hlin_sq : ∀ (z : EuclideanSpace ℝ (Fin m)) (hz : ‖z‖ = 1)
      (C : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
      (hCsq : ∀ i, C i * C i = 1) (hCanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)),
      (∑ i : Fin m, (z.ofLp i : ℂ) • C i) * (∑ j : Fin m, (z.ofLp j : ℂ) • C j) = 1 := by
    intro z hz C hCsq hCanti
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) =
        ∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) • (1 : Matrix _ _ ℂ) := by
      have hoff : ∑ i : Fin m, ∑ j : Fin m,
          (if i = j then (0 : Matrix _ _ ℂ)
           else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) = 0 := by
        have hneg : ∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (0 : Matrix _ _ ℂ)
             else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) =
          -(∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (0 : Matrix _ _ ℂ)
             else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j))) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij]
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ite_false, hCanti j i hji, smul_neg, mul_comm]
        ext a b
        have h := congr_fun (congr_fun hneg a) b
        simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢
        have h2 : (2 : ℂ) * (∑ i : Fin m, ∑ j : Fin m,
            if i = j then (0 : Matrix _ _ ℂ)
            else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) a b = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hdecomp : ∑ i : Fin m, ∑ j : Fin m,
          ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) =
        (∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) • (1 : Matrix _ _ ℂ)) +
        ∑ i : Fin m, ∑ j : Fin m,
          (if i = j then (0 : Matrix _ _ ℂ)
           else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hterm : ∑ j : Fin m, ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) =
            ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) • (1 : Matrix _ _ ℂ) +
            ∑ j : Fin m, if i = j then (0 : Matrix _ _ ℂ)
              else ((z.ofLp i : ℂ) * (z.ofLp j : ℂ)) • (C i * C j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [ite_true, zero_add, hCsq i]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hne]
        exact hterm
      rw [hdecomp, hoff, add_zero]
    rw [hsplit, ← Finset.sum_smul]
    have hsum1 : ∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ)) = 1 := by
      have hzsq : ∑ i : Fin m, (z.ofLp i) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq z
        rw [hz, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      calc
        ∑ i : Fin m, ((z.ofLp i : ℂ) * (z.ofLp i : ℂ))
            = ↑(∑ i : Fin m, (z.ofLp i) ^ 2) := by push_cast; simp [sq]
        _ = 1 := by rw [hzsq]; norm_num
    rw [hsum1, one_smul]
  have hA_sq : ∀ u, A u * A u = 1 := fun u ↦
    hlin_sq (x u) (hx u) (fun i ↦ cliffordOp m (idx i))
      (fun i ↦ cliffordOp_mul_self m (idx i))
      (fun i j hij ↦ cliffordOp_anticommute m (fun h ↦ hij (hidx_inj h)))
  have hB_sq : ∀ v, B v * B v = 1 := fun v ↦
    hlin_sq (y v) (hy v) (fun j ↦ (cliffordOp m (idx j))ᵀ)
      (fun j ↦ by
        rw [← Matrix.transpose_mul, cliffordOp_mul_self m (idx j), Matrix.transpose_one])
      (fun i j hij ↦ by
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul,
          cliffordOp_anticommute m (fun h ↦ hij.symm (hidx_inj h)), Matrix.transpose_neg])
  let d : ℕ := 2 ^ m
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let ψ : EuclideanSpace ℂ ((Fin m → Bool) × (Fin m → Bool)) :=
    WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin m → Bool,
          ∑ b : Fin m → Bool, ‖ψ.ofLp (a, b)‖ ^ 2 = (d : ℝ)⁻¹ := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [ψ, ite_true, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd_pos.le]
        · intro b _ hba; simp [ψ, hba.symm]
        · simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd_pos.ne'
    nlinarith [norm_nonneg ψ]
  let S₀ : QuantumStrategy U V Bool Bool (Fin m → Bool) (Fin m → Bool) :=
    { state := ψ
      norm_state := hψ_norm
      alice := fun u ↦ POVM.ofObservable (A u) (hA_herm u) (hA_sq u)
      bob := fun v ↦ POVM.ofObservable (B v) (hB_herm v) (hB_sq v) }
  have hcorr₀ : ∀ u v, S₀.correlation u v = ⟪x u, y v⟫ := by
    intro u v
    rw [QuantumStrategy.correlation]
    simp only [S₀, POVM.observable_ofObservable]
    have hdot : star ψ.ofLp ⬝ᵥ ((A u ⊗ₖ B v) *ᵥ ψ.ofLp) =
        ((d : ℂ)⁻¹) * Matrix.trace (A u * (B v)ᵀ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Pi.star_apply, ψ]
      have hterm : ∀ a : Fin m → Bool,
          ∑ b : Fin m → Bool,
            star (if a = b then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0) *
              ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
                A u a a' * B v b b' * (if a' = b' then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0) =
          ((d : ℂ)⁻¹) * ∑ a' : Fin m → Bool, A u a a' * B v a a' := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [ite_true, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hinner : ∀ a' : Fin m → Bool,
              ∑ b' : Fin m → Bool,
                A u a a' * B v a b' * (if a' = b' then ((Real.sqrt d : ℝ)⁻¹ : ℂ) else 0) =
              A u a a' * B v a a' * ((Real.sqrt d : ℝ)⁻¹ : ℂ) := by
            intro a'
            rw [Finset.sum_eq_single a']
            · simp
            · intro b' _ hne; simp [hne.symm]
            · simp
          simp_rw [hinner, ← Finset.sum_mul]
          have hinv : ((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ) = ((d : ℂ)⁻¹) := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt hd_pos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
          calc
            ((Real.sqrt d : ℝ)⁻¹ : ℂ) *
                ((∑ a' : Fin m → Bool, A u a a' * B v a a') * ((Real.sqrt d : ℝ)⁻¹ : ℂ))
                = (((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ)) *
                    ∑ a' : Fin m → Bool, A u a a' * B v a a' := by ring
            _ = ((d : ℂ)⁻¹) * ∑ a' : Fin m → Bool, A u a a' * B v a a' := by rw [hinv]
        · intro b _ hba; simp [hba.symm]
        · simp
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have htr : Matrix.trace (A u * (B v)ᵀ) = (d : ℂ) * (⟪x u, y v⟫ : ℂ) := by
      have hBt : (B v)ᵀ = ∑ j : Fin m, ((y v).ofLp j : ℂ) • cliffordOp m (idx j) := by
        simp only [B, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_transpose]
      rw [hBt]
      simp only [A, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_sum, Matrix.trace_smul, trace_cliffordOp_mul, smul_eq_mul]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, d]; push_cast; ring
      · intro j _ hji
        have hne : idx j ≠ idx i := fun h ↦ hji (hidx_inj h)
        simp [hne]
      · simp
    rw [hdot, htr, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by positivity)), one_mul,
      Complex.ofReal_re]
  let e : (Fin m → Bool) ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (Fin m → Bool)).trans
      (finCongr (by simp [Fintype.card_bool, Fintype.card_fin]))
  refine ⟨S₀.reindex e e, fun u v ↦ ?_⟩
  rw [correlation_reindex, hcorr₀]

/-- **Theorem 27 (Tsirelson)**: The optimal quantum value of any finite nonempty nonlocal 2XOR
game equals the SDP relaxation value of the associated 2XOR instance. -/
theorem Nonlocal2XORGame.quantumValue_eq_sdpVal {U V E : Type*}
    [Fintype U] [Fintype V] [Fintype E] [Nonempty (U ⊕ V)] [Nonempty E]
    (G : Nonlocal2XORGame U V E) :
    G.quantumValue = G.toTwoXORInstance.sdpVal := by
  classical
  let SQ : Set ℝ := {r : ℝ | ∃ (dA dB : ℕ) (S : QuantumStrategy U V Bool Bool (Fin dA) (Fin dB)),
    r = G.quantumStrategyVal S}
  have hSQ_ne : SQ.Nonempty := by
    let S₀ : QuantumStrategy U V Bool Bool (Fin 1) (Fin 1) :=
      QuantumStrategy.ofDeterministic (fun _ ↦ false) (fun _ ↦ false)
    exact ⟨G.quantumStrategyVal S₀, 1, 1, S₀, rfl⟩
  have hSQ_bdd : BddAbove SQ := by
    refine ⟨G.toTwoXORInstance.sdpVal, ?_⟩
    rintro _ ⟨dA, dB, S, rfl⟩
    exact G.quantumStrategyVal_le_sdpVal S
  apply le_antisymm
  · exact csSup_le hSQ_ne fun r ⟨dA, dB, S, hr⟩ ↦ hr ▸ G.quantumStrategyVal_le_sdpVal S
  · rw [TwoXORInstance.sdpVal_eq_sSup]
    let SS : Set ℝ := {r : ℝ | ∃ x : (U ⊕ V) → EuclideanSpace ℝ (U ⊕ V),
      (∀ w, ‖x w‖ = 1) ∧ r = G.toTwoXORInstance.evalVec x}
    have hSS_ne : SS.Nonempty := by
      obtain ⟨w₀⟩ := ‹Nonempty (U ⊕ V)›
      let u₀ : EuclideanSpace ℝ (U ⊕ V) := EuclideanSpace.single w₀ 1
      have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
      exact ⟨G.toTwoXORInstance.evalVec (fun _ ↦ u₀), fun _ ↦ u₀, fun _ ↦ hu₀, rfl⟩
    refine csSup_le hSS_ne ?_
    rintro _ ⟨vec, hvec_norm, rfl⟩
    let m : ℕ := Fintype.card (U ⊕ V)
    let eUV : (U ⊕ V) ≃ Fin m := Fintype.equivFin (U ⊕ V)
    let lift : EuclideanSpace ℝ (U ⊕ V) → EuclideanSpace ℝ (Fin m) := fun z ↦
      WithLp.toLp 2 (z.ofLp ∘ eUV.symm)
    have hlift_norm : ∀ z, ‖lift z‖ = ‖z‖ := by
      intro z
      have hsq : ‖lift z‖ ^ 2 = ‖z‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, lift, Function.comp_apply]
        exact Equiv.sum_comp eUV.symm (fun w ↦ ‖z.ofLp w‖ ^ 2)
      nlinarith [norm_nonneg (lift z), norm_nonneg z]
    have hlift_inner : ∀ z₁ z₂, ⟪lift z₁, lift z₂⟫ = ⟪z₁, z₂⟫ := by
      intro z₁ z₂
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, lift,
        Function.comp_apply]
      exact Equiv.sum_comp eUV.symm (fun w ↦ z₂.ofLp w * z₁.ofLp w)
    obtain ⟨S, hS⟩ := exists_quantumStrategy_of_unitVec
      (fun u ↦ lift (vec (.inl u))) (fun v ↦ lift (vec (.inr v)))
      (fun u ↦ by rw [hlift_norm, hvec_norm]) (fun v ↦ by rw [hlift_norm, hvec_norm])
    have heq : G.toTwoXORInstance.evalVec vec = G.quantumStrategyVal S := by
      simp only [TwoXORInstance.evalVec_eq, Nonlocal2XORGame.quantumStrategyVal,
        Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hS, hlift_inner]
    rw [heq]
    exact le_csSup hSQ_bdd ⟨2 ^ m, 2 ^ m, S, rfl⟩

/-! ### Example 28: CHSH game and the `Sort_4` predicate -/

/-- The CHSH nonlocal 2XOR game (`2 × 2` bipartite graph with one negative edge `(1, 1)`).
(Example 28, Figure 3) -/
def chshGame : Nonlocal2XORGame (Fin 2) (Fin 2) (Fin 2 × Fin 2) where
  endpoints := id
  wt := fun e ↦ if e = (1, 1) then -1 else 1

/-- The CHSH 2XOR instance on `Fin 2 ⊕ Fin 2`. (Example 28) -/
def chshInstance : TwoXORInstance (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2) :=
  chshGame.toTwoXORInstance

/-- **Example 28 (Bell's inequality)**: `OPT(CHSH) = 1/2`. -/
theorem optVal_chsh : chshInstance.optVal = 1 / 2 := by
  apply le_antisymm
  · rw [TwoXORInstance.optVal_eq_sSup]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    simp only [TwoXORInstance.evalSign_eq, chshInstance, chshGame,
      Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt,
      Fintype.card_prod, Fintype.card_fin, id_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 := Int.units_eq_one_or (x (.inl 0))
    have h1 := Int.units_eq_one_or (x (.inl 1))
    have h2 := Int.units_eq_one_or (x (.inr 0))
    have h3 := Int.units_eq_one_or (x (.inr 1))
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [h0, h1, h2, h3] <;> norm_num
  · have hle : chshInstance.evalSign (fun _ ↦ 1) ≤ chshInstance.optVal := by
      rw [TwoXORInstance.optVal_eq_sSup]
      refine le_csSup ?_ ⟨fun _ ↦ 1, rfl⟩
      exact (Set.finite_range chshInstance.evalSign).bddAbove
    have hval : chshInstance.evalSign (fun _ ↦ 1) = 1 / 2 := by
      simp only [TwoXORInstance.evalSign_eq, chshInstance, chshGame,
        Nonlocal2XORGame.toTwoXORInstance_wt, Fintype.card_prod, Fintype.card_fin,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    linarith

/-- Classical value of the CHSH nonlocal game is `1/2`. -/
theorem classicalValue_chsh : chshGame.classicalValue = 1 / 2 := by
  rw [chshGame.classicalValue_eq_optVal]
  exact optVal_chsh

/-- **Example 28 (Tsirelson bound for CHSH)**: `SDP(CHSH) = 1 / √2`. -/
theorem sdpVal_chsh : chshInstance.sdpVal = 1 / Real.sqrt 2 := by
  apply le_antisymm
  · rw [TwoXORInstance.sdpVal_eq_sSup]
    let u₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (.inl 0) 1
    have hne : {r : ℝ | ∃ x : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
        (∀ v, ‖x v‖ = 1) ∧ r = chshInstance.evalVec x}.Nonempty :=
      ⟨chshInstance.evalVec (fun _ ↦ u₀), fun _ ↦ u₀, fun _ ↦ by simp [u₀], rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨vec, hnorm, rfl⟩
    set a0 := vec (.inl 0)
    set a1 := vec (.inl 1)
    set b0 := vec (.inr 0)
    set b1 := vec (.inr 1)
    have ha0 : ‖a0‖ = 1 := hnorm (.inl 0)
    have ha1 : ‖a1‖ = 1 := hnorm (.inl 1)
    have hb0 : ‖b0‖ = 1 := hnorm (.inr 0)
    have hb1 : ‖b1‖ = 1 := hnorm (.inr 1)
    have hcs1 : ⟪a0, b0 + b1⟫ ≤ ‖b0 + b1‖ := by
      have h := real_inner_le_norm a0 (b0 + b1)
      rw [ha0, one_mul] at h
      exact h
    have hcs2 : ⟪a1, b0 - b1⟫ ≤ ‖b0 - b1‖ := by
      have h := real_inner_le_norm a1 (b0 - b1)
      rw [ha1, one_mul] at h
      exact h
    have hpara : ‖b0 + b1‖ ^ 2 + ‖b0 - b1‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hb0, hb1]
      ring
    have hsum_le : ‖b0 + b1‖ + ‖b0 - b1‖ ≤ 2 * Real.sqrt 2 := by
      have hsq : (‖b0 + b1‖ + ‖b0 - b1‖) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        nlinarith [sq_nonneg (‖b0 + b1‖ - ‖b0 - b1‖), hpara, h2]
      have hnn : 0 ≤ 2 * Real.sqrt 2 := by positivity
      nlinarith [norm_nonneg (b0 + b1), norm_nonneg (b0 - b1)]
    have heval : chshInstance.evalVec vec =
        (1 / 4 : ℝ) * (⟪a0, b0 + b1⟫ + ⟪a1, b0 - b1⟫) := by
      simp only [TwoXORInstance.evalVec_eq, chshInstance, chshGame,
        Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt,
        Fintype.card_prod, Fintype.card_fin, id_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
        inner_add_right, inner_sub_right]
      norm_num
      ring
    rw [heval]
    have hsqrt2 : (2 : ℝ) * Real.sqrt 2 / 4 = 1 / Real.sqrt 2 := by
      have hne' : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith
  · let s : ℝ := 1 / Real.sqrt 2
    have hs2 : s ^ 2 = 1 / 2 := by
      simp only [s, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    let vec : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) := fun w ↦
      match w with
      | .inl 0 => WithLp.toLp 2 ![1, 0]
      | .inl 1 => WithLp.toLp 2 ![0, 1]
      | .inr 0 => WithLp.toLp 2 ![s, s]
      | .inr 1 => WithLp.toLp 2 ![s, -s]
    have hnorm : ∀ w, ‖vec w‖ = 1 := by
      intro w
      have hsq : ‖vec w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rcases w with i | j
        · fin_cases i <;> simp [vec]
        · fin_cases j <;> simp [vec, Real.norm_eq_abs, sq_abs] <;> linarith [hs2]
      nlinarith [norm_nonneg (vec w)]
    have hle := chshInstance.evalVec_le_sdpVal hnorm
    have hval : chshInstance.evalVec vec = 1 / Real.sqrt 2 := by
      simp only [TwoXORInstance.evalVec_eq, chshInstance, chshGame,
        Nonlocal2XORGame.toTwoXORInstance_endpoints, Nonlocal2XORGame.toTwoXORInstance_wt,
        Fintype.card_prod, Fintype.card_fin, id_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, vec]
      norm_num
      ring
    linarith

/-- Quantum value of the CHSH nonlocal game is `1 / √2`. (Example 28) -/
theorem quantumValue_chsh : chshGame.quantumValue = 1 / Real.sqrt 2 := by
  rw [chshGame.quantumValue_eq_sdpVal]
  exact sdpVal_chsh

/-- The `Sort_4` predicate on `{±1}^4`: `1` iff the inputs are monotone nondecreasing or
monotone nonincreasing, `0` otherwise. (Section 1.1, Example 28) -/
noncomputable def sort4Pred (x : Fin 4 → ℝ) : ℝ :=
  if (x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3) ∨ (x 0 ≥ x 1 ∧ x 1 ≥ x 2 ∧ x 2 ≥ x 3) then 1 else 0

/-- Exact degree-2 Fourier identity relating CHSH and `Sort_4` on `{±1}^4`. (Appendix B.1) -/
theorem chsh_eq_sort4_sub_half (x : Fin 4 → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    (1 / 4 : ℝ) * (x 0 * x 2 + x 1 * x 2 + x 0 * x 3 - x 1 * x 3) =
      sort4Pred ![x 1, x 2, x 0, x 3] - 1 / 2 := by
  rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
    rcases hx 2 with h2 | h2 <;> rcases hx 3 with h3 | h3 <;>
    simp only [sort4Pred, h0, h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    norm_num

/-! ### Helper criterion for `IsTwoEigenvalueAtom` from the quadratic identity -/

/-- Sufficient criterion for `IsTwoEigenvalueAtom`: a real symmetric zero-diagonal matrix on
`Fin r` (`r ≥ 1`) satisfying `A² = (lam₁ + lam₂) A - (lam₁ lam₂) I` with `lam₂ < 0 < lam₁`
automatically has spectrum `{lam₁, lam₂}` with both eigenvalues occurring. -/
theorem isTwoEigenvalueAtom_of_quad_eq {r : ℕ} (hr : 0 < r)
    {A : Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hH : A.IsHermitian) (hdiag : ∀ i, A i i = 0) (h1 : 0 < lam₁) (h2 : lam₂ < 0)
    (hquad : A * A = (lam₁ + lam₂) • A + (-(lam₁ * lam₂)) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    IsTwoEigenvalueAtom A lam₁ lam₂ := by
  have hfac : (A - lam₁ • (1 : Matrix (Fin r) (Fin r) ℝ)) *
      (A - lam₂ • (1 : Matrix (Fin r) (Fin r) ℝ)) = 0 := by
    calc
      (A - lam₁ • 1) * (A - lam₂ • 1)
          = A * A - (lam₁ + lam₂) • A + (lam₁ * lam₂) • 1 := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              smul_smul, add_smul]
            abel
      _ = 0 := by
            rw [hquad]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
              smul_eq_mul]
            ring
  have hmem : ∀ i : Fin r, hH.eigenvalues i = lam₁ ∨ hH.eigenvalues i = lam₂ := by
    intro i
    let v : Fin r → ℝ := (hH.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := by
      have h1' : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      intro h0
      have : hH.eigenvectorBasis i = 0 := by
        ext k; exact congr_fun h0 k
      simp [this] at h1'
    have hAv : A *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have h0 : ((hH.eigenvalues i - lam₁) * (hH.eigenvalues i - lam₂)) • v = 0 := by
      have h1' : (A - lam₂ • 1) *ᵥ v = (hH.eigenvalues i - lam₂) • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_smul]
      have h2' : (A - lam₁ • 1) *ᵥ v = (hH.eigenvalues i - lam₁) • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_smul]
      calc
        ((hH.eigenvalues i - lam₁) * (hH.eigenvalues i - lam₂)) • v
            = (hH.eigenvalues i - lam₂) • ((A - lam₁ • 1) *ᵥ v) := by
              rw [h2', smul_smul, mul_comm]
        _ = (A - lam₁ • 1) *ᵥ ((A - lam₂ • 1) *ᵥ v) := by
              rw [h1', Matrix.mulVec_smul]
        _ = ((A - lam₁ • 1) * (A - lam₂ • 1)) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hfac, Matrix.zero_mulVec]
    have hmul0 : (hH.eigenvalues i - lam₁) * (hH.eigenvalues i - lam₂) = 0 :=
      (smul_eq_zero.mp h0).resolve_right hv_ne
    rcases mul_eq_zero.mp hmul0 with hL | hR
    · exact Or.inl (sub_eq_zero.mp hL)
    · exact Or.inr (sub_eq_zero.mp hR)
  have htr : ∑ i : Fin r, hH.eigenvalues i = 0 := by
    have htrE : A.trace = ∑ i : Fin r, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    rw [← htrE]
    simp [Matrix.trace, hdiag]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hex1 : ∃ i, hH.eigenvalues i = lam₁ := by
    by_contra hall
    push Not at hall
    have hall2 : ∀ i, hH.eigenvalues i = lam₂ := fun i ↦ (hmem i).resolve_left (hall i)
    have hsum : ∑ i : Fin r, hH.eigenvalues i = (r : ℝ) * lam₂ := by
      simp [hall2]
    nlinarith
  have hex2 : ∃ i, hH.eigenvalues i = lam₂ := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ i, hH.eigenvalues i = lam₁ := fun i ↦ (hmem i).resolve_right (hall i)
    have hsum : ∑ i : Fin r, hH.eigenvalues i = (r : ℝ) * lam₁ := by
      simp [hall1]
    nlinarith
  exact
    { isHermitian := hH
      diag_zero := hdiag
      ne := by linarith
      eigenvalues_mem := hmem
      exists_eig₁ := hex1
      exists_eig₂ := hex2 }

/-! ### Walsh–Hadamard matrices and `Forrelation_k` / `Sort_4` atoms -/

private def finTwoPowEquiv (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- The `k`-th Walsh–Hadamard matrix `H_k = [[1, 1], [1, -1]]^{⊗ k}` of size `2^k × 2^k`. -/
def walshHadamard : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => 1
  | k + 1 =>
      let e := finTwoPowEquiv k
      Matrix.reindex e e
        ((Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) ⊗ₖ
          walshHadamard k)

theorem walshHadamard_isSymm (k : ℕ) : (walshHadamard k).IsSymm := by
  induction k with
  | zero => exact Matrix.isSymm_one
  | succ k ih =>
      ext i j
      simp only [walshHadamard, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      have hih := congr_fun (congr_fun ih ((finTwoPowEquiv k).symm i).2)
        ((finTwoPowEquiv k).symm j).2
      simp only [Matrix.transpose_apply] at hih
      rw [hih]
      congr 1
      simp only [Matrix.of_apply]
      by_cases h1 : ((finTwoPowEquiv k).symm i).1 = 1 <;>
        by_cases h2 : ((finTwoPowEquiv k).symm j).1 = 1 <;> simp [h1, h2]

theorem walshHadamard_entries_pm_one (k : ℕ) (a b : Fin (2 ^ k)) :
    walshHadamard k a b = 1 ∨ walshHadamard k a b = -1 := by
  induction k with
  | zero =>
      fin_cases a; fin_cases b
      left; simp [walshHadamard]
  | succ k ih =>
      simp only [walshHadamard, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply]
      rcases ih ((finTwoPowEquiv k).symm a).2 ((finTwoPowEquiv k).symm b).2 with h | h <;>
        split_ifs <;> simp [h]

theorem walshHadamard_mul_self (k : ℕ) :
    walshHadamard k * walshHadamard k = ((2 ^ k : ℕ) : ℝ) • (1 : Matrix _ _ ℝ) := by
  induction k with
  | zero => simp [walshHadamard]
  | succ k ih =>
      have hH1 : (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) *
          (Matrix.of fun (a b : Fin 2) ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) =
          (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [walshHadamard]
      rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, hH1, ih]
      have hkr : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ
          (((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ)) =
          (((2 ^ (k + 1) : ℕ) : ℝ) •
            (1 : Matrix (Fin 2 × Fin (2 ^ k)) (Fin 2 × Fin (2 ^ k)) ℝ)) := by
        rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one]
        congr 1
        simp [Nat.pow_succ]
        ring
      rw [hkr]
      have hre_smul : ∀ (a : ℝ) (M : Matrix (Fin 2 × Fin (2 ^ k)) (Fin 2 × Fin (2 ^ k)) ℝ),
          Matrix.reindex (finTwoPowEquiv k) (finTwoPowEquiv k) (a • M) =
            a • Matrix.reindex (finTwoPowEquiv k) (finTwoPowEquiv k) M := by
        intro a M; ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hre_smul, reindex_one_eq]

/-- Normalized `Forrelation_k` function `2^{-2k} x^⊤ H_k y`. (Appendix B.1) -/
noncomputable def forrelationVal (k : ℕ) (x y : Fin (2 ^ k) → ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * k))⁻¹ * ∑ a : Fin (2 ^ k), ∑ b : Fin (2 ^ k), walshHadamard k a b * x a * y b

/-- The bipartite adjacency matrix of the `Forrelation_k` atom on `2^{k+1}` vertices:
`[[0, H_k], [H_k, 0]]`. -/
def forrelationAtom (k : ℕ) : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℝ :=
  let e := finTwoPowEquiv k
  Matrix.reindex e e
    ((Matrix.of fun (a b : Fin 2) ↦ if a ≠ b then (1 : ℝ) else 0) ⊗ₖ walshHadamard k)

/-- Bipartition indicator of `forrelationAtom k`: `false` on the first `2^k` vertices, `true` on
the second `2^k` vertices. -/
def forrelationSide (k : ℕ) (i : Fin (2 ^ (k + 1))) : Bool :=
  ((finTwoPowEquiv k).symm i).1 == 1

theorem forrelationAtom_isPmOne (k : ℕ) : IsPmOneMatrix (forrelationAtom k) := by
  rw [isPmOneMatrix_iff]
  intro i j
  simp only [forrelationAtom, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply]
  split_ifs
  · rcases walshHadamard_entries_pm_one k ((finTwoPowEquiv k).symm i).2
        ((finTwoPowEquiv k).symm j).2 with h | h
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inl (by simp)

theorem forrelationAtom_bipartite (k : ℕ) (i j : Fin (2 ^ (k + 1)))
    (hnz : forrelationAtom k i j ≠ 0) :
    forrelationSide k i ≠ forrelationSide k j := by
  simp only [forrelationAtom, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply] at hnz
  have hne : ((finTwoPowEquiv k).symm i).1 ≠ ((finTwoPowEquiv k).symm j).1 := by
    intro h; apply hnz; simp [h]
  simp only [forrelationSide]
  generalize ((finTwoPowEquiv k).symm i).1 = a at hne ⊢
  generalize ((finTwoPowEquiv k).symm j).1 = b at hne ⊢
  fin_cases a <;> fin_cases b <;> simp_all

/-- `forrelationAtom k` is a two-eigenvalue atom with eigenvalues `+√(2^k)` and `-√(2^k)`. -/
theorem isTwoEigenvalueAtom_forrelation (k : ℕ) :
    IsTwoEigenvalueAtom (forrelationAtom k) (Real.sqrt ((2 ^ k : ℕ) : ℝ))
      (-Real.sqrt ((2 ^ k : ℕ) : ℝ)) := by
  refine isTwoEigenvalueAtom_of_quad_eq (by positivity) ?_ ?_ (by positivity) ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [forrelationAtom, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
    have hih := congr_fun (congr_fun (walshHadamard_isSymm k)
      ((finTwoPowEquiv k).symm i).2) ((finTwoPowEquiv k).symm j).2
    simp only [Matrix.transpose_apply] at hih
    rw [hih]
    congr 1
    by_cases h : ((finTwoPowEquiv k).symm i).1 = ((finTwoPowEquiv k).symm j).1
    · simp [h]
    · simp [h, Ne.symm h]
  · intro i
    simp [forrelationAtom, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  · have h : 0 < Real.sqrt ((2 ^ k : ℕ) : ℝ) := by positivity
    linarith
  · have hswap : (Matrix.of fun (a b : Fin 2) ↦ if a ≠ b then (1 : ℝ) else 0) *
        (Matrix.of fun (a b : Fin 2) ↦ if a ≠ b then (1 : ℝ) else 0) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hsq : forrelationAtom k * forrelationAtom k =
        ((2 ^ k : ℕ) : ℝ) • (1 : Matrix _ _ ℝ) := by
      simp only [forrelationAtom]
      rw [reindex_mul_eq, ← Matrix.mul_kronecker_mul, hswap, walshHadamard_mul_self]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (finTwoPowEquiv k).symm i ≠ (finTwoPowEquiv k).symm j :=
          fun h ↦ hij ((finTwoPowEquiv k).symm.injective h)
        simp only [hij, ite_false]
        by_cases h1 : ((finTwoPowEquiv k).symm i).1 = ((finTwoPowEquiv k).symm j).1
        · have h2 : ((finTwoPowEquiv k).symm i).2 ≠ ((finTwoPowEquiv k).symm j).2 :=
            fun h2 ↦ hne (Prod.ext h1 h2)
          simp [h2]
        · simp [h1]
    have hnn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
    simp only [add_neg_cancel, zero_smul, mul_neg, neg_neg, Real.mul_self_sqrt hnn,
      zero_add]
    exact hsq

/-- The `Sort_4` / CHSH two-eigenvalue atom (Equation (2)), equal to `forrelationAtom 1`. -/
def sort4Atom : Matrix (Fin 4) (Fin 4) ℝ :=
  forrelationAtom 1

/-- Definitional equality `sort4Atom = forrelationAtom 1`. -/
theorem sort4Atom_eq_forrelationAtom : sort4Atom = forrelationAtom 1 := by rfl

theorem sort4Atom_eq_matrix :
    sort4Atom = !![0, 0, 1, 1; 0, 0, 1, -1; 1, 1, 0, 0; 1, -1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sort4Atom, forrelationAtom, walshHadamard, finTwoPowEquiv, finProdFinEquiv,
      Fin.divNat, Fin.modNat]

theorem isTwoEigenvalueAtom_sort4 :
    IsTwoEigenvalueAtom sort4Atom (Real.sqrt 2) (-Real.sqrt 2) := by
  simpa [sort4Atom] using isTwoEigenvalueAtom_forrelation 1

/-! ### Complete-graph atoms `K_r` and `-K_r` (Max-Cut / NAE-3SAT) -/

/-- The complete graph atom `K_r = J_r - I_r` with eigenvalues `r - 1` and `-1`. -/
def completeAtom (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entry evaluation of `completeAtom`. -/
theorem completeAtom_apply (r : ℕ) (i j : Fin r) :
    completeAtom r i j = if i = j then 0 else 1 := by rfl

/-- The negated complete graph atom `-K_r = I_r - J_r` with eigenvalues `1` and `-(r - 1)`.
The `r = 3` case corresponds to NAE-3SAT. -/
def negCompleteAtom (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  -completeAtom r

/-- Definitional equality `negCompleteAtom r = -completeAtom r`. -/
theorem negCompleteAtom_eq (r : ℕ) : negCompleteAtom r = -completeAtom r := by rfl

theorem completeAtom_isPmOne (r : ℕ) : IsPmOneMatrix (completeAtom r) := by
  rw [isPmOneMatrix_iff]
  intro i j
  simp only [completeAtom, Matrix.of_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem negCompleteAtom_isPmOne (r : ℕ) : IsPmOneMatrix (negCompleteAtom r) := by
  rw [isPmOneMatrix_iff]
  intro i j
  simp only [negCompleteAtom, Matrix.neg_apply, completeAtom, Matrix.of_apply]
  split_ifs
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr rfl)

theorem isTwoEigenvalueAtom_completeAtom {r : ℕ} (hr : 2 ≤ r) :
    IsTwoEigenvalueAtom (completeAtom r) ((r : ℝ) - 1) (-1) := by
  have hr_pos : 0 < r := by omega
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine isTwoEigenvalueAtom_of_quad_eq hr_pos ?_ (fun i ↦ by simp [completeAtom])
    (by linarith) (by norm_num) ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, completeAtom, Matrix.of_apply]
    by_cases h : i = j <;> simp [h, Ne.symm]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      completeAtom, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hsum : ∑ k : Fin r, (if i = k then (0 : ℝ) else 1) * (if k = i then 0 else 1) =
          (r : ℝ) - 1 := by
        have h1 : ∀ k : Fin r, (if i = k then (0 : ℝ) else 1) * (if k = i then 0 else 1) =
            if k = i then 0 else 1 := fun k ↦ by
          by_cases hk : k = i <;> simp [hk, Ne.symm]
        simp_rw [h1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        have h2 : ∑ k ∈ Finset.univ.erase i, (if k = i then (0 : ℝ) else 1) =
            ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
        rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hsum]
      simp only [ite_true]
      ring
    · have hsum : ∑ k : Fin r, (if i = k then (0 : ℝ) else 1) * (if k = j then 0 else 1) =
          (r : ℝ) - 2 := by
        have h1 : ∀ k : Fin r, (if i = k then (0 : ℝ) else 1) * (if k = j then 0 else 1) =
            if k = i ∨ k = j then 0 else 1 := fun k ↦ by
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, Ne.symm]
        simp_rw [h1]
        let S : Finset (Fin r) := (Finset.univ.erase i).erase j
        have hsub : S ⊆ Finset.univ := Finset.subset_univ _
        have hzero : ∀ k ∈ Finset.univ, k ∉ S → (if k = i ∨ k = j then (0 : ℝ) else 1) = 0 := by
          intro k _ hk
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hk
          by_cases hkj : k = j
          · simp [hkj]
          · simp [hk hkj]
        rw [← Finset.sum_subset hsub hzero]
        have hones : ∑ k ∈ S, (if k = i ∨ k = j then (0 : ℝ) else 1) = ∑ _ ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          simp [hk.1, hk.2]
        rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : S.card = r - 2 := by
          simp only [S]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        rw [hcard, Nat.cast_sub hr]
        norm_num
      rw [hsum]
      simp only [hij, ite_false]
      ring

theorem isTwoEigenvalueAtom_negCompleteAtom {r : ℕ} (hr : 2 ≤ r) :
    IsTwoEigenvalueAtom (negCompleteAtom r) 1 (-((r : ℝ) - 1)) := by
  have hcomp := isTwoEigenvalueAtom_completeAtom hr
  have hr_pos : 0 < r := by omega
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine isTwoEigenvalueAtom_of_quad_eq hr_pos ?_
    (fun i ↦ by simp [negCompleteAtom, hcomp.diag_zero i]) (by norm_num) (by linarith) ?_
  · rw [negCompleteAtom, Matrix.IsHermitian, Matrix.conjTranspose_neg, hcomp.isHermitian.eq]
  · have hq := hcomp.sq_eq
    simp only [negCompleteAtom, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring

/-- The NAE-3SAT predicate on `{±1}^3`: `1` iff the three inputs are not all equal. -/
noncomputable def nae3SatPred (x : Fin 3 → ℝ) : ℝ :=
  if x 0 = x 1 ∧ x 1 = x 2 then 0 else 1

/-- Exact degree-2 Fourier identity for NAE-3SAT via `-K_3`. -/
theorem nae3Sat_eq (x : Fin 3 → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    nae3SatPred x = 3 / 4 + (1 / 4 : ℝ) * (-x 0 * x 1 - x 1 * x 2 - x 2 * x 0) := by
  rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2 <;>
    simp only [nae3SatPred, h0, h1, h2] <;> norm_num

end Papers.lipics_stacs_2020_50
