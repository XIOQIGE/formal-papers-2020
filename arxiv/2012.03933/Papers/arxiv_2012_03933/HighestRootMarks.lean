module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.AffineCartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.RootLength
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Exact Highest-Root Marks and Cominuscule Nodes

Computes the exact highest-root coefficients (`RootPairing.Base.affineMarks`) for every valid
`TauCeti.DynkinType` by exhibiting a Weyl reflection chain from a long simple root to the
dominant root `dynkinHighestRootMark`, and characterizes cominuscule simple nodes
(`IsCominusculeNode`, mark equal to `1`) across all finite Dynkin types
`A, B, C, D, E₆, E₇, E₈, F₄, G₂`, supporting the 3-grading classification in Section 3 and
Figure 1 of Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model
Particles* (`arXiv:2012.03933`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped TauCeti

section HighestRootMarks

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Exact highest-root simple-root coefficients (affine marks) for every valid `DynkinType`. -/
def dynkinHighestRootMark : (t : TauCeti.DynkinType) → Fin t.rank → ℤ
  | .A _ => fun _ ↦ 1
  | .B _ => fun k ↦ if k.1 = 0 then 1 else 2
  | .C n => fun k ↦ if k.1 + 1 = n then 1 else 2
  | .D n => fun k ↦ if k.1 = 0 ∨ k.1 + 2 = n ∨ k.1 + 1 = n then 1 else 2
  | .E6 => ![1, 2, 2, 3, 2, 1]
  | .E7 => ![2, 2, 3, 4, 3, 2, 1]
  | .E8 => ![2, 3, 4, 6, 5, 4, 3, 2]
  | .F4 => ![2, 3, 4, 2]
  | .G2 => ![3, 2]

@[simp] theorem dynkinHighestRootMark_A (n : ℕ) (k : Fin (TauCeti.DynkinType.A n).rank) :
    dynkinHighestRootMark (.A n) k = 1 := (rfl)

@[simp] theorem dynkinHighestRootMark_B (n : ℕ) (k : Fin (TauCeti.DynkinType.B n).rank) :
    dynkinHighestRootMark (.B n) k = if k.1 = 0 then 1 else 2 := (rfl)

@[simp] theorem dynkinHighestRootMark_C (n : ℕ) (k : Fin (TauCeti.DynkinType.C n).rank) :
    dynkinHighestRootMark (.C n) k = if k.1 + 1 = n then 1 else 2 := (rfl)

@[simp] theorem dynkinHighestRootMark_D (n : ℕ) (k : Fin (TauCeti.DynkinType.D n).rank) :
    dynkinHighestRootMark (.D n) k =
      if k.1 = 0 ∨ k.1 + 2 = n ∨ k.1 + 1 = n then 1 else 2 := (rfl)

@[simp] theorem dynkinHighestRootMark_E6 (k : Fin TauCeti.DynkinType.E6.rank) :
    dynkinHighestRootMark .E6 k = ![1, 2, 2, 3, 2, 1] k := (rfl)

@[simp] theorem dynkinHighestRootMark_E7 (k : Fin TauCeti.DynkinType.E7.rank) :
    dynkinHighestRootMark .E7 k = ![2, 2, 3, 4, 3, 2, 1] k := (rfl)

@[simp] theorem dynkinHighestRootMark_E8 (k : Fin TauCeti.DynkinType.E8.rank) :
    dynkinHighestRootMark .E8 k = ![2, 3, 4, 6, 5, 4, 3, 2] k := (rfl)

@[simp] theorem dynkinHighestRootMark_F4 (k : Fin TauCeti.DynkinType.F4.rank) :
    dynkinHighestRootMark .F4 k = ![2, 3, 4, 2] k := (rfl)

@[simp] theorem dynkinHighestRootMark_G2 (k : Fin TauCeti.DynkinType.G2.rank) :
    dynkinHighestRootMark .G2 k = ![3, 2] k := (rfl)

private def applyColRefls {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) :
    List (Fin r) → (Fin r → ℤ) → (Fin r → ℤ)
  | [], c => c
  | i :: l, c => applyColRefls C l (fun k ↦ if k = i then c i - ∑ j, C j i * c j else c k)

private lemma applyColRefls_append {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) :
    ∀ (l₁ l₂ : List (Fin r)) (v : Fin r → ℤ),
      applyColRefls C (l₁ ++ l₂) v = applyColRefls C l₂ (applyColRefls C l₁ v)
  | [], _, _ => rfl
  | _ :: l₁, l₂, _ => applyColRefls_append C l₁ l₂ _

private lemma exists_root_of_applyColRefls [Finite ι] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ}
    (e : b.support ≃ Fin r) (he : ∀ i j, b.cartanMatrix i j = C (e i) (e j))
    (B : P.RootPositiveForm ℤ) :
    ∀ (l : List (Fin r)) (β : ι),
      ∃ γ : ι, B.rootLength γ = B.rootLength β ∧
        (fun k ↦ b.rootCoefficients γ (e.symm k)) =
          applyColRefls C l (fun k ↦ b.rootCoefficients β (e.symm k))
  | [], β => ⟨β, rfl, rfl⟩
  | i :: l, β => by
    classical
    let β' := P.reflectionPerm (e.symm i).1 β
    have hcoeff : (fun k ↦ b.rootCoefficients β' (e.symm k)) =
        fun k ↦ if k = i then b.rootCoefficients β (e.symm i) -
            ∑ j, C j i * b.rootCoefficients β (e.symm j)
          else b.rootCoefficients β (e.symm k) := funext fun k ↦ by
      have h1 := congrFun (b.coefficientReflection_rootCoefficients (e.symm i) β) (e.symm k)
      change (b.cartanMatrix.columnReflection (fun x ↦ b.cartanMatrix_apply_same x)
        (e.symm i) (b.rootCoefficients β)) (e.symm k) = b.rootCoefficients β' (e.symm k) at h1
      rw [← h1]
      by_cases hki : k = i
      · subst hki; rw [Matrix.columnReflection_apply_same, ite_eq_left_iff.mpr (by simp),
          ← e.sum_comp]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [he j (e.symm k)]
      · have hne : e.symm k ≠ e.symm i := fun h ↦ hki (e.symm.injective h)
        rw [Matrix.columnReflection_apply_of_ne (A := b.cartanMatrix)
            (hA := fun x ↦ b.cartanMatrix_apply_same x) hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hki]
    obtain ⟨γ, hlen, hγ⟩ := exists_root_of_applyColRefls e he B l β'
    exact ⟨γ, hlen.trans (B.rootLength_reflectionPerm (e.symm i).1 β), by
      rw [applyColRefls, ← hcoeff]; exact hγ⟩

/-- Positive-definiteness of `B = P.posRootForm ℤ` forces any maximal-length dominant root reached
from a long simple root to equal `b.highestRoot`, pinning `b.affineMarks`. -/
private lemma affineMarks_eq_of_dominant_long_root [Finite ι] [Nonempty ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {b : P.Base} {t : TauCeti.DynkinType} (ht : t.Valid) (e : b.support ≃ Fin t.rank)
    (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j)) {m : Fin t.rank → ℤ}
    {k₀ : Fin t.rank} (hk₀ : t.IsLongSimpleRoot k₀) (l : List (Fin t.rank))
    (hreach : applyColRefls t.cartanMatrix l (Pi.single k₀ 1) = m)
    (hdom : ∀ k, 0 ≤ ∑ j, m j * t.cartanMatrix j k) :
    ∀ k, b.affineMarks (some (e.symm k)) = m k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let B : P.RootPositiveForm ℤ := P.posRootForm ℤ
  have hβ0 : (fun k ↦ b.rootCoefficients (e.symm k₀).1 (e.symm k)) = Pi.single k₀ 1 :=
    funext fun k ↦ by
      rw [b.rootCoefficients_coe (e.symm k₀)]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (e.symm.injective.ne hk)]
  obtain ⟨β, hβ_len, hβ_c⟩ := exists_root_of_applyColRefls e he B l (e.symm k₀).1
  rw [hβ0, hreach] at hβ_c
  have hlen_max : ∀ k, B.rootLength (e.symm k).1 ≤ B.rootLength (e.symm k₀).1 := fun k ↦ by
    obtain ⟨k₁, hk₁⟩ := t.exists_rootLength_eq_one ht
    let c := B.rootLength (e.symm k₁).1
    have hc : 0 < c := B.rootLength_pos _
    have hprop : ∀ j, B.rootLength (e.symm j).1 = c * t.rootLength j := fun j ↦ by
      have hstep : ∀ u v : Fin t.rank, (TauCeti.diagramGraph t.cartanMatrix).Adj u v →
          B.rootLength (e.symm u).1 = c * t.rootLength u →
          B.rootLength (e.symm v).1 = c * t.rootLength v := fun u v hadj hu ↦ by
        obtain ⟨_, huv, _⟩ := TauCeti.diagramGraph_adj.mp hadj
        have h1 := B.pairingIn_mul_eq_pairingIn_mul_swap (i := (e.symm u).1) (j := (e.symm v).1)
        have h2 := t.cartanMatrix_mul_rootLength v u
        have hp1 : P.pairingIn ℤ (e.symm v).1 (e.symm u).1 = t.cartanMatrix v u := by
          simpa [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn] using
            he (e.symm v) (e.symm u)
        have hp2 : P.pairingIn ℤ (e.symm u).1 (e.symm v).1 = t.cartanMatrix u v := by
          simpa [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn] using
            he (e.symm u) (e.symm v)
        rw [hp1, hp2, hu] at h1
        exact mul_left_cancel₀ huv (by
          calc t.cartanMatrix u v * B.rootLength (e.symm v).1
              = c * (t.cartanMatrix v u * t.rootLength u) := by linear_combination -h1
            _ = t.cartanMatrix u v * (c * t.rootLength v) := by rw [h2]; ring)
      obtain ⟨w⟩ := (t.connected_diagramGraph_cartanMatrix ht) k₁ j
      suffices ∀ {u v}, (TauCeti.diagramGraph t.cartanMatrix).Walk u v →
          B.rootLength (e.symm u).1 = c * t.rootLength u →
          B.rootLength (e.symm v).1 = c * t.rootLength v from this w (by simp [c, hk₁])
      intro u v p; induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun hu ↦ ih (hstep _ _ hadj hu)
    rw [hprop k, hprop k₀]
    exact mul_le_mul_of_nonneg_left
      ((t.isLongSimpleRoot_iff_of_valid ht k₀).mp hk₀ k) (le_of_lt hc)
  have hlen_eq : B.rootLength β = B.rootLength b.highestRoot := by
    apply le_antisymm (b.rootLength_le_rootLength_highestRoot B β)
    obtain ⟨j, hjS, hjL⟩ := B.exists_mem_support_rootLength_eq b b.highestRoot
    rw [hjL, hβ_len]; simpa using hlen_max (e ⟨j, hjS⟩)
  let xθ : P.rootSpan ℤ := P.rootSpanMem ℤ b.highestRoot
  let xβ : P.rootSpan ℤ := P.rootSpanMem ℤ β
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone β)
  have hdiff_eq : xθ - xβ = ∑ s ∈ b.support, (f s : ℤ) • P.rootSpanMem ℤ s := by
    apply Subtype.ext; rw [Submodule.coe_sub, Submodule.coe_sum]
    simpa only [natCast_zsmul, Submodule.coe_smul_of_tower] using hf
  have hpair_ge : ∀ s : b.support, 0 ≤ P.pairingIn ℤ β s.1 := fun s ↦ by
    have hrootβ : P.root β = ∑ j : b.support, m (e j) • P.root j.1 := by
      rw [← b.sum_rootCoefficients_smul_root β]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := congrFun hβ_c (e j); simp only [Equiv.symm_apply_apply] at this; rw [this]
    have hp : P.pairingIn ℤ β s.1 = ∑ j : b.support, m (e j) * t.cartanMatrix (e j) (e s) := by
      have h' := P.pairingIn_eq_sum_of_root_eq_sum (s := b.support) (i := β)
        (f := fun u ↦ if hu : u ∈ b.support then m (e ⟨u, hu⟩) else 0) (by
          rw [hrootβ, ← Finset.sum_coe_sort b.support]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]) s.1
      rw [h', ← Finset.sum_coe_sort b.support]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.2, ↓reduceDIte]
      have hjs : P.pairingIn ℤ j.1 s.1 = t.cartanMatrix (e j) (e s) := by
        simpa [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn] using he j s
      rw [hjs]
    rw [hp, Equiv.sum_comp e fun j ↦ m j * t.cartanMatrix j (e s)]; exact hdom (e s)
  have hB_ge : 0 ≤ B.posForm (xθ - xβ) xβ := by
    rw [hdiff_eq, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun s hs ↦ ?_
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    have h2B : 2 * B.posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ s) =
        P.pairingIn ℤ β s * B.rootLength s := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      rw [map_mul, map_mul, map_ofNat, B.algebraMap_posForm, P.algebraMap_pairingIn,
        B.algebraMap_rootLength]
      exact B.toInvariantForm.two_mul_apply_root_root β s
    have hsym : B.posForm (P.rootSpanMem ℤ s) (P.rootSpanMem ℤ β) =
        B.posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ s) := by
      simpa using B.isSymm_posForm.eq (P.rootSpanMem ℤ s) (P.rootSpanMem ℤ β)
    have hmul : 0 ≤ P.pairingIn ℤ β s * B.rootLength s :=
      mul_nonneg (hpair_ge ⟨s, hs⟩) (le_of_lt (B.rootLength_pos s))
    change 0 ≤ B.posForm (P.rootSpanMem ℤ s) (P.rootSpanMem ℤ β)
    rw [hsym]; omega
  have hB_sub : B.posForm (xθ - xβ) (xθ - xβ) = -2 * B.posForm (xθ - xβ) xβ := by
    have hθθ : B.posForm xθ xθ = B.rootLength b.highestRoot := rfl
    have hββ : B.posForm xβ xβ = B.rootLength β := rfl
    have hsym : B.posForm xβ xθ = B.posForm xθ xβ := by simpa using B.isSymm_posForm.eq xβ xθ
    simp only [map_sub, LinearMap.sub_apply, hsym]; linarith [hlen_eq, hθθ, hββ]
  have hzero : xθ - xβ = 0 := by
    by_contra hne
    have hpos := P.posRootForm_posForm_pos_of_ne_zero (S := ℤ) hne
    change 0 < B.posForm (xθ - xβ) (xθ - xβ) at hpos; linarith
  have hβ_hr : β = b.highestRoot :=
    P.root.injective (sub_eq_zero.mp (congrArg Subtype.val hzero)).symm
  intro k
  have hsum : P.root b.highestRoot = ∑ i : b.support, m (e i) • P.root i.1 := by
    rw [← hβ_hr, ← b.sum_rootCoefficients_smul_root β]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := congrFun hβ_c (e i); simp only [Equiv.symm_apply_apply] at this; rw [this]
  simpa using b.affineMarks_some_eq_of_root_highestRoot_eq_sum hsum (e.symm k)

theorem cartanA_apply {n : ℕ} (i j : Fin n) : CartanMatrix.A n i j =
    if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := (rfl)

theorem cartanB_apply {n : ℕ} (i j : Fin n) : CartanMatrix.B n i j =
    if i = j then 2 else if i.1 + 1 = j.1 then (if j.1 = n - 1 then -2 else -1)
    else if j.1 + 1 = i.1 then -1 else 0 := (rfl)

theorem cartanC_apply {n : ℕ} (i j : Fin n) : CartanMatrix.C n i j =
    if i = j then 2 else if i.1 + 1 = j.1 then -1
    else if j.1 + 1 = i.1 then (if i.1 = n - 1 then -2 else -1) else 0 := (rfl)

theorem cartanD_apply {n : ℕ} (i j : Fin n) : CartanMatrix.D n i j =
    if i = j then 2 else if n ≤ 2 then 0
    else if i.1 + 1 = j.1 ∧ j.1 + 2 < n then -1 else if j.1 + 1 = i.1 ∧ i.1 + 2 < n then -1
    else if i.1 + 3 = n ∧ (j.1 + 2 = n ∨ j.1 + 1 = n) then -1
    else if j.1 + 3 = n ∧ (i.1 + 2 = n ∨ i.1 + 1 = n) then -1 else 0 := (rfl)

private lemma cartanD_col_zero {n : ℕ} (hn : 4 ≤ n) (j k : Fin n) (hk0 : k.1 = 0) :
    CartanMatrix.D n j k =
      if j.1 = 0 then 2 else if j.1 = 1 then -1 else 0 := by
  rw [cartanD_apply]
  by_cases hj0 : j.1 = 0
  · have hjk : j = k := Fin.ext (hj0.trans hk0.symm)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
  · have hjk : j ≠ k := fun h ↦ hj0 ((congrArg Fin.val h).trans hk0)
    have hlt := j.isLt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
    by_cases hj1 : j.1 = 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, by omega⟩ : _ ∧ _) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]

private lemma cartanD_col_mid {n : ℕ} (hn : 4 ≤ n) (j k : Fin n) (hk0 : 0 < k.1)
    (hlt : k.1 + 3 < n) :
    CartanMatrix.D n j k =
      if j.1 = k.1 then 2 else if j.1 = k.1 - 1 ∨ j.1 = k.1 + 1 then -1 else 0 := by
  rw [cartanD_apply]
  by_cases hjk : j.1 = k.1
  · have heq : j = k := Fin.ext hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hjk h)]
  · have hne : j ≠ k := fun h ↦ hjk (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
    by_cases hjm : j.1 = k.1 - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, by omega⟩ : _ ∧ _) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (.inl hjm) h)]
    · by_cases hjp : j.1 = k.1 + 1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, by omega⟩ : _ ∧ _) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (.inr hjp) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (h.elim hjm hjp) False.elim)]

private lemma cartanD_col_branch {n : ℕ} (hn : 4 ≤ n) (j k : Fin n) (h3 : k.1 + 3 = n) :
    CartanMatrix.D n j k =
      if j.1 = n - 3 then 2
      else if j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 then -1 else 0 := by
  rw [cartanD_apply]
  by_cases hj3 : j.1 = n - 3
  · have heq : j = k := Fin.ext (by omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h)]
  · have hne : j ≠ k := fun h ↦ hj3 (by have := congrArg Fin.val h; omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj3)]
    by_cases hj4 : j.1 = n - 4
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, by omega⟩ : _ ∧ _) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (.inl hj4) h)]
    · by_cases hj2 : j.1 = n - 2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
          ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, .inl (by omega)⟩ : _ ∧ _) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (.inr (.inl hj2)) h)]
      · by_cases hj1 : j.1 = n - 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, .inr (by omega)⟩ : _ ∧ _) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (.inr (.inr hj1)) h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
            ite_eq_right_iff.mpr (fun h ↦ absurd (by tauto : False) False.elim)]

private lemma cartanD_col_leaf {n : ℕ} (hn : 4 ≤ n) (j k : Fin n)
    (hk : k.1 + 2 = n ∨ k.1 + 1 = n) :
    CartanMatrix.D n j k =
      if j.1 = k.1 then 2 else if j.1 = n - 3 then -1 else 0 := by
  rw [cartanD_apply]
  by_cases hjk : j.1 = k.1
  · have heq : j = k := Fin.ext hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hjk h)]
  · have hne : j ≠ k := fun h ↦ hjk (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
    by_cases hj3 : j.1 = n - 3
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_left_iff.mpr (fun h ↦ absurd (⟨by omega, by omega⟩ : _ ∧ _) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : False) False.elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj3)]

private lemma sum_fin_ite {n : ℕ} (c : ℕ) (v : ℤ) :
    ∑ j : Fin n, (if j.1 = c then v else 0) = if c < n then v else 0 := by
  by_cases h : c < n
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro j _ hj; exact ite_eq_right_iff.mpr fun h' ↦ absurd (Fin.ext h') hj
    · simp
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd (h' ▸ j.isLt) h

private lemma applyColRefls_prefix_one {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hn : 1 ≤ n)
    (D : ℕ) (hD : D ≤ n)
    (hstep : ∀ d (hd : d + 1 < D), ∑ j : Fin n, C j ⟨d + 1, by omega⟩ *
      (if j.1 < d + 1 then (1 : ℤ) else 0) = -1) :
    ∀ d, 1 ≤ d → d ≤ D → ∃ l : List (Fin n),
      applyColRefls C l (Pi.single ⟨0, hn⟩ 1) = fun j ↦ if j.1 < d then 1 else 0 := by
  intro d hd hdn; induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      exact ⟨[], funext fun j ↦ by
        by_cases h0 : j = ⟨0, hn⟩
        · subst h0; simp [applyColRefls]
        · simp [applyColRefls, Pi.single_eq_of_ne h0,
            show ¬ (j.1 < 1) by have := Fin.val_ne_of_ne h0; dsimp at this; omega]⟩
    | succ d =>
      obtain ⟨l, hl⟩ := ih (by omega) (by omega)
      refine ⟨l ++ [⟨d + 1, by omega⟩], ?_⟩
      rw [applyColRefls_append, hl]; ext k; dsimp only [applyColRefls]
      rw [hstep d (by omega)]
      by_cases hk : k = ⟨d + 1, by omega⟩
      · subst hk; simp
      · have hne := Fin.val_ne_of_ne hk; dsimp at hne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> omega

private lemma dom_cartanD {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    let m : Fin n → ℤ := fun j ↦ if j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n then 1 else 2
    0 ≤ ∑ j : Fin n, m j * CartanMatrix.D n j k := by
  intro m
  have hklt := k.isLt
  by_cases hk0 : k.1 = 0
  · have hsp : ∀ j : Fin n, m j * CartanMatrix.D n j k =
        (if j.1 = 0 then (2 : ℤ) else 0) + (if j.1 = 1 then -2 else 0) := fun j ↦ by
      rw [cartanD_col_zero hn j k hk0]
      by_cases hj0 : j.1 = 0
      · have hj1 : j.1 ≠ 1 := by omega
        have ht : j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n := .inl hj0
        dsimp only [m]
        simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj1), add_zero]
        norm_num
      · by_cases hj1 : j.1 = 1
        · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
          dsimp only [m]
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h), zero_add]
          norm_num
        · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj1), mul_zero, add_zero]
    simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega
  · by_cases hlt : k.1 + 3 < n
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hsp : ∀ j : Fin n, m j * CartanMatrix.D n j k =
          (if j.1 = k.1 then (4 : ℤ) else 0) +
          (if j.1 = k.1 - 1 then (if k.1 = 1 then -1 else -2) else 0) +
          (if j.1 = k.1 + 1 then -2 else 0) := fun j ↦ by
        rw [cartanD_col_mid hn j k hkpos hlt]
        by_cases hjk : j.1 = k.1
        · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
          have hm1 : j.1 ≠ k.1 - 1 := by omega
          have hp1 : j.1 ≠ k.1 + 1 := by omega
          dsimp only [m]
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
            ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hp1), add_zero]
          norm_num
        · by_cases hjm : j.1 = k.1 - 1
          · have hp1 : j.1 ≠ k.1 + 1 := by omega
            have hlor : j.1 = k.1 - 1 ∨ j.1 = k.1 + 1 := .inl hjm
            dsimp only [m]
            simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
              ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hjm h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hp1), zero_add, add_zero]
            by_cases hk1 : k.1 = 1
            · have ht : j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n := .inl (by omega)
              simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), mul_neg, mul_one]
            · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
              simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
              norm_num
          · by_cases hjp : j.1 = k.1 + 1
            · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
              have hlor : j.1 = k.1 - 1 ∨ j.1 = k.1 + 1 := .inr hjp
              dsimp only [m]
              simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hjm),
                ite_eq_left_iff.mpr (fun h ↦ absurd hjp h), zero_add]
              norm_num
            · have hlor : ¬ (j.1 = k.1 - 1 ∨ j.1 = k.1 + 1) := fun h ↦ h.elim hjm hjp
              simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hlor),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hjm),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hjp), mul_zero, add_zero]
      simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega
    · by_cases h3 : k.1 + 3 = n
      · have hsp : ∀ j : Fin n, m j * CartanMatrix.D n j k =
            (if j.1 = n - 3 then (4 : ℤ) else 0) +
            (if j.1 = n - 4 then (if n = 4 then -1 else -2) else 0) +
            (if j.1 = n - 2 then -1 else 0) + (if j.1 = n - 1 then -1 else 0) := fun j ↦ by
          rw [cartanD_col_branch hn j k h3]
          by_cases hj3 : j.1 = n - 3
          · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
            have h4 : j.1 ≠ n - 4 := by omega
            have h2 : j.1 ≠ n - 2 := by omega
            have h1 : j.1 ≠ n - 1 := by omega
            dsimp only [m]
            simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
              ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]
            norm_num
          · by_cases hj4 : j.1 = n - 4
            · have h2 : j.1 ≠ n - 2 := by omega
              have h1 : j.1 ≠ n - 1 := by omega
              have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inl hj4
              dsimp only [m]
              simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hj4 h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_add, add_zero]
              by_cases hn4 : n = 4
              · have ht : j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n := .inl (by omega)
                simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hn4 h), mul_neg, mul_one]
              · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
                simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hn4)]
                norm_num
            · by_cases hj2 : j.1 = n - 2
              · have h1 : j.1 ≠ n - 1 := by omega
                have ht : j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n := .inr (.inl (by omega))
                have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inr (.inl hj2)
                dsimp only [m]
                simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hj4),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_add, add_zero]
                norm_num
              · by_cases hj1 : j.1 = n - 1
                · have ht : j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n := .inr (.inr (by omega))
                  have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inr (.inr hj1)
                  dsimp only [m]
                  simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj4),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj2),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h), zero_add]
                  norm_num
                · have hlor : ¬ (j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1) := by tauto
                  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hlor),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj4),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj2),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj1), mul_zero, add_zero]
        simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega
      · have hk21 : k.1 + 2 = n ∨ k.1 + 1 = n := by omega
        have hsp : ∀ j : Fin n, m j * CartanMatrix.D n j k =
            (if j.1 = k.1 then (2 : ℤ) else 0) + (if j.1 = n - 3 then -2 else 0) := fun j ↦ by
          rw [cartanD_col_leaf hn j k hk21]
          by_cases hjk : j.1 = k.1
          · have hj3 : j.1 ≠ n - 3 := by omega
            have ht : j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n := by omega
            dsimp only [m]
            simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hj3), add_zero]
            norm_num
          · by_cases hj3 : j.1 = n - 3
            · have ht : ¬ (j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n) := by omega
              dsimp only [m]
              simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h), zero_add]
              norm_num
            · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hj3), mul_zero, add_zero]
        simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega

private lemma exists_long_weyl_chain_and_dominant {t : TauCeti.DynkinType} (ht : t.Valid) :
    ∃ (k₀ : Fin t.rank) (l : List (Fin t.rank)),
      t.IsLongSimpleRoot k₀ ∧
      applyColRefls t.cartanMatrix l (Pi.single k₀ 1) = dynkinHighestRootMark t ∧
      (∀ k, 0 ≤ ∑ j, dynkinHighestRootMark t j * t.cartanMatrix j k) := by
  classical
  cases t with
  | A n =>
    have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp ht
    change ∃ (k₀ : Fin n) (l : List (Fin n)), (TauCeti.DynkinType.A n).IsLongSimpleRoot k₀ ∧
      @applyColRefls n (TauCeti.DynkinType.A n).cartanMatrix l (Pi.single k₀ 1) =
        (fun _ : Fin n ↦ 1) ∧
      ∀ k : Fin n, 0 ≤ ∑ j : Fin n, 1 * (TauCeti.DynkinType.A n).cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_A]
    obtain ⟨l, hl⟩ := applyColRefls_prefix_one (CartanMatrix.A n) hn n le_rfl (fun d hd ↦ by
      rw [Finset.sum_eq_single ⟨d, by omega⟩]
      · rw [cartanA_apply]; simp [Fin.ext_iff]
      · intro j _ hj; have := Fin.val_ne_of_ne hj; dsimp at this
        rw [cartanA_apply]; simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      · simp) n hn le_rfl
    refine ⟨⟨0, hn⟩, l, by simp [TauCeti.DynkinType.isLongSimpleRoot_A],
      by rw [hl]; ext j; simp [j.isLt], fun k ↦ ?_⟩
    have hsp : ∀ j : Fin n, 1 * CartanMatrix.A n j k =
        (if j.1 = k.1 then (2 : ℤ) else 0) +
        (if j.1 = k.1 - 1 then (if 0 < k.1 then -1 else 0) else 0) +
        (if j.1 = k.1 + 1 then -1 else 0) := fun j ↦ by
      rw [cartanA_apply]; have := k.isLt; simp only [one_mul, Fin.ext_iff]; split_ifs <;> omega
    simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; have := k.isLt; split_ifs <;> omega
  | B n =>
    have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp ht
    let m : Fin n → ℤ := fun j ↦ if j.1 = 0 then 1 else 2
    change ∃ (k₀ : Fin n) (l : List (Fin n)), (TauCeti.DynkinType.B n).IsLongSimpleRoot k₀ ∧
      @applyColRefls n (TauCeti.DynkinType.B n).cartanMatrix l (Pi.single k₀ 1) = m ∧
      ∀ k : Fin n, 0 ≤ ∑ j : Fin n, m j * (TauCeti.DynkinType.B n).cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_B]
    obtain ⟨l1, hl1⟩ := applyColRefls_prefix_one (CartanMatrix.B n) (by omega) (n - 1) (by omega)
      (fun d hd ↦ by
        rw [Finset.sum_eq_single ⟨d, by omega⟩]
        · rw [cartanB_apply]; simp [Fin.ext_iff, show d + 1 ≠ n - 1 by omega]
        · intro j _ hj; have := Fin.val_ne_of_ne hj; dsimp at this
          rw [cartanB_apply]; simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
        · simp) (n - 1) (by omega) le_rfl
    have hl1' : applyColRefls (CartanMatrix.B n) (l1 ++ [⟨n - 1, by omega⟩])
        (Pi.single ⟨0, by omega⟩ 1) = fun j ↦ if j.1 + 1 = n then 2 else 1 := by
      rw [applyColRefls_append, hl1]; ext k; dsimp only [applyColRefls]
      have hsum : ∑ j : Fin n, CartanMatrix.B n j ⟨n - 1, by omega⟩ *
          (if j.1 < n - 1 then (1 : ℤ) else 0) = -2 := by
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
        · rw [cartanB_apply]; simp only [Fin.ext_iff]; split_ifs <;> omega
        · intro j _ hj; have := Fin.val_ne_of_ne hj; dsimp at this
          rw [cartanB_apply]; simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
        · simp
      rw [hsum]
      by_cases hk : k = ⟨n - 1, by omega⟩
      · subst hk; simp [show n - 1 + 1 = n by omega]
      · have hne := Fin.val_ne_of_ne hk; dsimp at hne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> omega
    have hp2 : ∀ r, r ≤ n - 2 → ∃ l : List (Fin n),
        applyColRefls (CartanMatrix.B n) l (fun j ↦ if j.1 + 1 = n then 2 else 1) =
          fun j ↦ if n - 1 - r ≤ j.1 then 2 else 1 := fun r hr ↦ by
      induction r with
      | zero => exact ⟨[], funext fun j ↦ by simp only [applyColRefls]; split_ifs <;> omega⟩
      | succ r ih =>
        obtain ⟨l, hl⟩ := ih (by omega); let idx : Fin n := ⟨n - 2 - r, by omega⟩
        refine ⟨l ++ [idx], ?_⟩
        rw [applyColRefls_append, hl]; ext k; dsimp only [applyColRefls]
        have hsum : ∑ j : Fin n, CartanMatrix.B n j idx *
            (if n - 1 - r ≤ j.1 then (2 : ℤ) else 1) = -1 := by
          have hsp : ∀ j : Fin n, CartanMatrix.B n j idx *
              (if n - 1 - r ≤ j.1 then (2 : ℤ) else 1) =
              (if j.1 = n - 2 - r then (2 : ℤ) else 0) +
              (if j.1 = n - 3 - r then (if r + 3 ≤ n then -1 else 0) else 0) +
              (if j.1 = n - 1 - r then -2 else 0) := fun j ↦ by
            rw [cartanB_apply]; simp only [Fin.ext_iff, idx]; split_ifs <;> omega
          simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega
        rw [hsum]
        by_cases hk : k = idx
        · subst hk; simp only [↓reduceIte, idx]; split_ifs <;> omega
        · have hne := Fin.val_ne_of_ne hk; dsimp [idx] at hne
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> omega
    obtain ⟨l2, hl2⟩ := hp2 (n - 2) le_rfl
    refine ⟨⟨0, by omega⟩, (l1 ++ [⟨n - 1, by omega⟩]) ++ l2,
      by rw [TauCeti.DynkinType.isLongSimpleRoot_B]; dsimp; omega,
      by rw [applyColRefls_append, hl1', hl2]; ext j; dsimp only [m]; split_ifs <;> omega,
      fun k ↦ ?_⟩
    have hsp : ∀ j : Fin n, m j * CartanMatrix.B n j k =
        (if j.1 = k.1 then (if k.1 = 0 then (2 : ℤ) else 4) else 0) +
        (if j.1 = k.1 - 1 then (if k.1 = 0 then 0 else (if k.1 = 1 then 1 else 2) *
          (if k.1 = n - 1 then -2 else -1)) else 0) +
        (if j.1 = k.1 + 1 then -2 else 0) := fun j ↦ by
      rw [cartanB_apply]; have := k.isLt; simp only [m, Fin.ext_iff]; split_ifs <;> omega
    simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; have := k.isLt; split_ifs <;> omega
  | C n =>
    have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp ht
    let m : Fin n → ℤ := fun j ↦ if j.1 + 1 = n then 1 else 2
    change ∃ (k₀ : Fin n) (l : List (Fin n)), (TauCeti.DynkinType.C n).IsLongSimpleRoot k₀ ∧
      @applyColRefls n (TauCeti.DynkinType.C n).cartanMatrix l (Pi.single k₀ 1) = m ∧
      ∀ k : Fin n, 0 ≤ ∑ j : Fin n, m j * (TauCeti.DynkinType.C n).cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_C]
    have hstep : ∀ r, r ≤ n - 1 → ∃ l : List (Fin n),
        applyColRefls (CartanMatrix.C n) l (Pi.single ⟨n - 1, by omega⟩ 1) =
          fun j ↦ if j.1 + 1 = n then 1 else if n - 1 - r ≤ j.1 then 2 else 0 := fun r hr ↦ by
      induction r with
      | zero =>
        exact ⟨[], funext fun j ↦ by
          by_cases hj : j = ⟨n - 1, by omega⟩
          · subst hj; simp [applyColRefls, show n - 1 + 1 = n by omega]
          · have := Fin.val_ne_of_ne hj; dsimp at this
            simp only [applyColRefls, Pi.single_eq_of_ne hj]; split_ifs <;> omega⟩
      | succ r ih =>
        obtain ⟨l, hl⟩ := ih (by omega); let idx : Fin n := ⟨n - 2 - r, by omega⟩
        refine ⟨l ++ [idx], ?_⟩
        rw [applyColRefls_append, hl]; ext k; dsimp only [applyColRefls]
        have hsum : ∑ j : Fin n, CartanMatrix.C n j idx *
            (if j.1 + 1 = n then (1 : ℤ) else if n - 1 - r ≤ j.1 then 2 else 0) = -2 := by
          rw [Finset.sum_eq_single ⟨n - 1 - r, by omega⟩]
          · rw [cartanC_apply]; simp only [Fin.ext_iff, idx]; split_ifs <;> omega
          · intro j _ hj; have := Fin.val_ne_of_ne hj; dsimp at this
            rw [cartanC_apply]; simp only [Fin.ext_iff, idx]; split_ifs <;> omega
          · simp
        rw [hsum]
        by_cases hk : k = idx
        · subst hk; simp only [↓reduceIte, idx]; split_ifs <;> omega
        · have hne := Fin.val_ne_of_ne hk; dsimp [idx] at hne
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> omega
    obtain ⟨l, hl⟩ := hstep (n - 1) le_rfl
    refine ⟨⟨n - 1, by omega⟩, l,
      by rw [TauCeti.DynkinType.isLongSimpleRoot_C]; dsimp; omega,
      by rw [hl]; ext j; dsimp only [m]; split_ifs <;> omega, fun k ↦ ?_⟩
    have hsp : ∀ j : Fin n, m j * CartanMatrix.C n j k =
        (if j.1 = k.1 then (if k.1 + 1 = n then (2 : ℤ) else 4) else 0) +
        (if j.1 = k.1 - 1 then (if 0 < k.1 then -2 else 0) else 0) +
        (if j.1 = k.1 + 1 then -2 else 0) := fun j ↦ by
      rw [cartanC_apply]; have := k.isLt; simp only [m, Fin.ext_iff]; split_ifs <;> omega
    simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; have := k.isLt; split_ifs <;> omega
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    let m : Fin n → ℤ := fun j ↦ if j.1 = 0 ∨ j.1 + 2 = n ∨ j.1 + 1 = n then 1 else 2
    change ∃ (k₀ : Fin n) (l : List (Fin n)), (TauCeti.DynkinType.D n).IsLongSimpleRoot k₀ ∧
      @applyColRefls n (TauCeti.DynkinType.D n).cartanMatrix l (Pi.single k₀ 1) = m ∧
      ∀ k : Fin n, 0 ≤ ∑ j : Fin n, m j * (TauCeti.DynkinType.D n).cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_D]
    obtain ⟨l1, hl1⟩ := applyColRefls_prefix_one (CartanMatrix.D n) (by omega) n le_rfl
      (fun d hd ↦ by
        by_cases hlt : d + 4 < n
        · have hsp : ∀ j : Fin n, CartanMatrix.D n j ⟨d + 1, by omega⟩ *
              (if j.1 < d + 1 then (1 : ℤ) else 0) = if j.1 = d then -1 else 0 := fun j ↦ by
            rw [cartanD_col_mid hn j ⟨d + 1, by omega⟩ (Nat.succ_pos d) (by dsimp; omega)]
            by_cases hjd : j.1 = d
            · have hne1 : j.1 ≠ d + 1 := by omega
              have hlt1 : j.1 < d + 1 := by omega
              have hlor : j.1 = (d + 1) - 1 ∨ j.1 = (d + 1) + 1 := .inl (by omega)
              simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
                ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hjd h), mul_one]
            · by_cases hjp : j.1 = d + 1
              · have hlt1 : ¬ j.1 < d + 1 := by omega
                simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hjp h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), mul_zero]
              · by_cases hj2 : j.1 = d + 2
                · have hlt1 : ¬ j.1 < d + 1 := by omega
                  have hlor : j.1 = (d + 1) - 1 ∨ j.1 = (d + 1) + 1 := .inr (by omega)
                  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), mul_zero]
                · have hlor : ¬ (j.1 = (d + 1) - 1 ∨ j.1 = (d + 1) + 1) := by omega
                  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hlor),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), zero_mul]
          simp_rw [hsp, sum_fin_ite]; rw [ite_eq_left_iff.mpr (by omega)]
        · by_cases h3 : d + 4 = n
          · have hsp : ∀ j : Fin n, CartanMatrix.D n j ⟨d + 1, by omega⟩ *
                (if j.1 < d + 1 then (1 : ℤ) else 0) = if j.1 = d then -1 else 0 := fun j ↦ by
              rw [cartanD_col_branch hn j ⟨d + 1, by omega⟩ (by omega)]
              by_cases hjd : j.1 = d
              · have hne3 : j.1 ≠ n - 3 := by omega
                have hlt1 : j.1 < d + 1 := by omega
                have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inl (by omega)
                simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne3),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hjd h), mul_one]
              · by_cases hj3 : j.1 = n - 3
                · have hlt1 : ¬ j.1 < d + 1 := by omega
                  simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), mul_zero]
                · by_cases hj2 : j.1 = n - 2
                  · have hlt1 : ¬ j.1 < d + 1 := by omega
                    have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inr (.inl hj2)
                    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), mul_zero]
                  · by_cases hj1 : j.1 = n - 1
                    · have hlt1 : ¬ j.1 < d + 1 := by omega
                      have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inr (.inr hj1)
                      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), mul_zero]
                    · have hlor : ¬ (j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1) := by omega
                      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hlor),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hjd), zero_mul]
            simp_rw [hsp, sum_fin_ite]; rw [ite_eq_left_iff.mpr (by omega)]
          · have hk21 : (d + 1) + 2 = n ∨ (d + 1) + 1 = n := by omega
            have hsp : ∀ j : Fin n, CartanMatrix.D n j ⟨d + 1, by omega⟩ *
                (if j.1 < d + 1 then (1 : ℤ) else 0) = if j.1 = n - 3 then -1 else 0 := fun j ↦ by
              rw [cartanD_col_leaf hn j ⟨d + 1, by omega⟩ hk21]
              by_cases hjd1 : j.1 = d + 1
              · have hlt1 : ¬ j.1 < d + 1 := by omega
                have hj3 : j.1 ≠ n - 3 := by omega
                simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hjd1 h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hj3), mul_zero]
              · by_cases hj3 : j.1 = n - 3
                · have hlt1 : j.1 < d + 1 := by omega
                  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjd1),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h), mul_one]
                · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjd1),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hj3), zero_mul]
            simp_rw [hsp, sum_fin_ite]; rw [ite_eq_left_iff.mpr (by omega)]) n (by omega) le_rfl
    have hl1' : applyColRefls (CartanMatrix.D n) l1 (Pi.single ⟨0, by omega⟩ 1) = fun _ ↦ 1 := by
      rw [hl1]; ext j; simp [j.isLt]
    have hp2 : ∀ r, r ≤ n - 3 → ∃ l : List (Fin n),
        applyColRefls (CartanMatrix.D n) l (fun _ ↦ 1) =
          fun j ↦ if n - 2 - r ≤ j.1 ∧ j.1 + 2 < n then 2 else 1 := fun r hr ↦ by
      induction r with
      | zero => exact ⟨[], funext fun j ↦ by simp only [applyColRefls]; split_ifs <;> omega⟩
      | succ r ih =>
        obtain ⟨l, hl⟩ := ih (by omega); let idx : Fin n := ⟨n - 3 - r, by omega⟩
        refine ⟨l ++ [idx], ?_⟩
        rw [applyColRefls_append, hl]; ext k; dsimp only [applyColRefls]
        have hsum : ∑ j : Fin n, CartanMatrix.D n j idx *
            (if n - 2 - r ≤ j.1 ∧ j.1 + 2 < n then (2 : ℤ) else 1) = -1 := by
          by_cases hr0 : r = 0
          · subst hr0
            have hsp : ∀ j : Fin n, CartanMatrix.D n j idx *
                (if n - 2 - 0 ≤ j.1 ∧ j.1 + 2 < n then (2 : ℤ) else 1) =
                (if j.1 = n - 3 then (2 : ℤ) else 0) + (if j.1 = n - 4 then -1 else 0) +
                (if j.1 = n - 2 then -1 else 0) + (if j.1 = n - 1 then -1 else 0) := fun j ↦ by
              rw [cartanD_col_branch hn j idx (by dsimp [idx]; omega)]
              have hnone : ∀ x : ℕ, ¬ (n - 2 - 0 ≤ x ∧ x + 2 < n) := fun x ⟨h1, h2⟩ ↦ by omega
              simp only [hnone, ↓reduceIte, mul_one]
              by_cases hj3 : j.1 = n - 3
              · have h4 : j.1 ≠ n - 4 := by omega
                have h2 : j.1 ≠ n - 2 := by omega
                have h1 : j.1 ≠ n - 1 := by omega
                simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hj3 h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]
              · by_cases hj4 : j.1 = n - 4
                · have h2 : j.1 ≠ n - 2 := by omega
                  have h1 : j.1 ≠ n - 1 := by omega
                  have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inl hj4
                  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hj4 h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_add, add_zero]
                · by_cases hj2 : j.1 = n - 2
                  · have h1 : j.1 ≠ n - 1 := by omega
                    have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inr (.inl hj2)
                    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hj4),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_add, add_zero]
                  · by_cases hj1 : j.1 = n - 1
                    · have hlor : j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := .inr (.inr hj1)
                      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hj4),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hj2),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h), zero_add]
                    · have hlor : ¬ (j.1 = n - 4 ∨ j.1 = n - 2 ∨ j.1 = n - 1) := by tauto
                      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj3),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hlor),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hj4),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hj2),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hj1), add_zero]
            simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega
          · have hlt : idx.1 + 3 < n := by dsimp [idx]; omega
            have hpos : 0 < idx.1 ∨ idx.1 = 0 := (Nat.eq_zero_or_pos _).symm
            have hsp : ∀ j : Fin n, CartanMatrix.D n j idx *
                (if n - 2 - r ≤ j.1 ∧ j.1 + 2 < n then (2 : ℤ) else 1) =
                (if j.1 = n - 3 - r then (2 : ℤ) else 0) +
                (if j.1 = n - 4 - r then (if r + 4 ≤ n then -1 else 0) else 0) +
                (if j.1 = n - 2 - r then -2 else 0) := fun j ↦ by
              rcases hpos with hidx_pos | hidx0
              · have hcol := cartanD_col_mid hn j idx hidx_pos hlt
                have hidx1 : idx.1 = n - 3 - r := rfl
                rw [hidx1] at hcol; rw [hcol]
                by_cases hjk : j.1 = n - 3 - r
                · have hnot : ¬ (n - 2 - r ≤ j.1 ∧ j.1 + 2 < n) := by omega
                  have h4 : j.1 ≠ n - 4 - r := by omega
                  have h2 : j.1 ≠ n - 2 - r := by omega
                  simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_one, add_zero]
                · by_cases hjm : j.1 = n - 4 - r
                  · have hnot : ¬ (n - 2 - r ≤ j.1 ∧ j.1 + 2 < n) := by omega
                    have h2 : j.1 ≠ n - 2 - r := by omega
                    have hlor : j.1 = n - 3 - r - 1 ∨ j.1 = n - 3 - r + 1 := .inl (by omega)
                    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hjm h),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_one, zero_add, add_zero]
                    by_cases hr4 : r + 4 ≤ n
                    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr4 h)]
                    · omega
                  · by_cases hjp : j.1 = n - 2 - r
                    · have hyes : n - 2 - r ≤ j.1 ∧ j.1 + 2 < n := by omega
                      have h4 : j.1 ≠ n - 4 - r := by omega
                      have hlor : j.1 = n - 3 - r - 1 ∨ j.1 = n - 3 - r + 1 := .inr (by omega)
                      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hlor h),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hyes h),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hjp h), zero_add]
                      norm_num
                    · have hlor : ¬ (j.1 = n - 3 - r - 1 ∨ j.1 = n - 3 - r + 1) := by omega
                      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hlor),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hjm),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h hjp), zero_mul, add_zero]
              · rw [cartanD_col_zero hn j idx hidx0]
                have hidx1 : n - 3 - r = 0 := hidx0
                have hr4 : ¬ r + 4 ≤ n := by dsimp [idx] at hidx0; omega
                by_cases hj0 : j.1 = 0
                · have hnot : ¬ (n - 2 - r ≤ j.1 ∧ j.1 + 2 < n) := by omega
                  have h2 : j.1 ≠ n - 2 - r := by omega
                  simp only [hidx1, ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hr4), mul_one, ite_self, add_zero]
                · by_cases hj1 : j.1 = 1
                  · have h2 : j.1 = n - 2 - r := by omega
                    have hyes : n - 2 - r ≤ j.1 ∧ j.1 + 2 < n := by omega
                    simp only [hidx1, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hyes h),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hr4),
                      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), zero_add, ite_self]
                    norm_num
                  · have h2 : j.1 ≠ n - 2 - r := by dsimp [idx] at hidx0; omega
                    simp only [hidx1, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hr4), zero_mul, ite_self, add_zero]
            simp_rw [hsp, Finset.sum_add_distrib, sum_fin_ite]; split_ifs <;> omega
        rw [hsum]
        by_cases hk : k = idx
        · subst hk; simp only [↓reduceIte, idx]; split_ifs <;> omega
        · have hne := Fin.val_ne_of_ne hk; dsimp [idx] at hne
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> omega
    obtain ⟨l2, hl2⟩ := hp2 (n - 3) le_rfl
    exact ⟨⟨0, by omega⟩, l1 ++ l2, by simp [TauCeti.DynkinType.isLongSimpleRoot_D],
      by rw [applyColRefls_append, hl1', hl2]; ext j
         have := j.isLt; dsimp only [m]; split_ifs <;> omega, dom_cartanD hn⟩
  | E6 =>
    change ∃ (k₀ : Fin 6) (l : List (Fin 6)), TauCeti.DynkinType.E6.IsLongSimpleRoot k₀ ∧
      @applyColRefls 6 TauCeti.DynkinType.E6.cartanMatrix l (Pi.single k₀ 1) =
        ![1, 2, 2, 3, 2, 1] ∧
      ∀ k : Fin 6, 0 ≤ ∑ j : Fin 6, ![1, 2, 2, 3, 2, 1] j * TauCeti.DynkinType.E6.cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_E6, CartanMatrix.E_six_eq]
    exact ⟨5, [4, 3, 2, 1, 3, 4, 0, 2, 3, 1],
      by simp [TauCeti.DynkinType.isLongSimpleRoot_E6], by decide, by decide⟩
  | E7 =>
    change ∃ (k₀ : Fin 7) (l : List (Fin 7)), TauCeti.DynkinType.E7.IsLongSimpleRoot k₀ ∧
      @applyColRefls 7 TauCeti.DynkinType.E7.cartanMatrix l (Pi.single k₀ 1) =
        ![2, 2, 3, 4, 3, 2, 1] ∧
      ∀ k : Fin 7, 0 ≤ ∑ j : Fin 7,
        ![2, 2, 3, 4, 3, 2, 1] j * TauCeti.DynkinType.E7.cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_E7, CartanMatrix.E_seven_eq]
    exact ⟨6, [5, 4, 3, 2, 1, 3, 4, 5, 0, 2, 3, 4, 1, 3, 2, 0],
      by simp [TauCeti.DynkinType.isLongSimpleRoot_E7], by decide, by decide⟩
  | E8 =>
    change ∃ (k₀ : Fin 8) (l : List (Fin 8)), TauCeti.DynkinType.E8.IsLongSimpleRoot k₀ ∧
      @applyColRefls 8 TauCeti.DynkinType.E8.cartanMatrix l (Pi.single k₀ 1) =
        ![2, 3, 4, 6, 5, 4, 3, 2] ∧
      ∀ k : Fin 8, 0 ≤ ∑ j : Fin 8,
        ![2, 3, 4, 6, 5, 4, 3, 2] j * TauCeti.DynkinType.E8.cartanMatrix j k
    let CE8 : Matrix (Fin 8) (Fin 8) ℤ :=
      !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
         0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
         0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]
    rw [TauCeti.DynkinType.cartanMatrix_E8,
      show CartanMatrix.E 8 = CE8 from CartanMatrix.E_eight_eq]
    let l1 : List (Fin 8) := [6, 5, 4, 3, 2, 1, 3]; let l2 : List (Fin 8) := [4, 5, 6, 0, 2, 3, 4]
    let l3 : List (Fin 8) := [5, 1, 3, 4, 2, 3, 0]; let l4 : List (Fin 8) := [2, 1, 3, 4, 5, 6, 7]
    refine ⟨7, ((l1 ++ l2) ++ l3) ++ l4, by simp [TauCeti.DynkinType.isLongSimpleRoot_E8],
      ?_, by decide⟩
    have h1 : applyColRefls CE8 l1 ![0, 0, 0, 0, 0, 0, 0, 1] =
        ![0, 1, 1, 2, 1, 1, 1, 1] := by decide
    have h2 : applyColRefls CE8 l2 ![0, 1, 1, 2, 1, 1, 1, 1] =
        ![1, 1, 2, 3, 3, 2, 2, 1] := by decide
    have h3 : applyColRefls CE8 l3 ![1, 1, 2, 3, 3, 2, 2, 1] =
        ![2, 2, 3, 5, 4, 3, 2, 1] := by decide
    have h0 : (Pi.single (7 : Fin 8) (1 : ℤ)) = ![0, 0, 0, 0, 0, 0, 0, 1] := by decide
    rw [applyColRefls_append, applyColRefls_append, applyColRefls_append, h0, h1, h2, h3]; decide
  | F4 =>
    change ∃ (k₀ : Fin 4) (l : List (Fin 4)), TauCeti.DynkinType.F4.IsLongSimpleRoot k₀ ∧
      @applyColRefls 4 TauCeti.DynkinType.F4.cartanMatrix l (Pi.single k₀ 1) = ![2, 3, 4, 2] ∧
      ∀ k : Fin 4, 0 ≤ ∑ j : Fin 4, ![2, 3, 4, 2] j * TauCeti.DynkinType.F4.cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_F4, CartanMatrix.F₄]
    exact ⟨1, [2, 3, 0, 1, 2, 1, 0],
      by rw [TauCeti.DynkinType.isLongSimpleRoot_F4]; decide, by decide, by decide⟩
  | G2 =>
    change ∃ (k₀ : Fin 2) (l : List (Fin 2)), TauCeti.DynkinType.G2.IsLongSimpleRoot k₀ ∧
      @applyColRefls 2 TauCeti.DynkinType.G2.cartanMatrix l (Pi.single k₀ 1) = ![3, 2] ∧
      ∀ k : Fin 2, 0 ≤ ∑ j : Fin 2, ![3, 2] j * TauCeti.DynkinType.G2.cartanMatrix j k
    rw [TauCeti.DynkinType.cartanMatrix_G2, CartanMatrix.G₂]
    exact ⟨1, [0, 1],
      by rw [TauCeti.DynkinType.isLongSimpleRoot_G2]; decide, by decide, by decide⟩

/-- Exact highest-root coefficients (`affineMarks`) for any finite irreducible reduced
crystallographic root pairing of Cartan type `t` over a characteristic-zero field. -/
theorem affineMarks_eq_dynkinHighestRootMark [Finite ι] [Nonempty ι] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {b : P.Base}
    {t : TauCeti.DynkinType} (ht : t.Valid) (e : b.support ≃ Fin t.rank)
    (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j)) (k : Fin t.rank) :
    b.affineMarks (some (e.symm k)) = dynkinHighestRootMark t k := by
  obtain ⟨k₀, l, hk₀, hreach, hdom⟩ := exists_long_weyl_chain_and_dominant ht
  exact affineMarks_eq_of_dominant_long_root ht e he hk₀ l hreach hdom k

/-- A simple node `k : Fin t.rank` is cominuscule when its highest-root mark equals `1`. -/
def IsCominusculeNode (t : TauCeti.DynkinType) (k : Fin t.rank) : Prop :=
  dynkinHighestRootMark t k = 1

theorem isCominusculeNode_def (t : TauCeti.DynkinType) :
    IsCominusculeNode t = fun k : Fin t.rank ↦ dynkinHighestRootMark t k = 1 := (rfl)

@[simp] theorem isCominusculeNode_iff (t : TauCeti.DynkinType) (k : Fin t.rank) :
    IsCominusculeNode t k ↔ dynkinHighestRootMark t k = 1 := Iff.rfl

theorem isCominusculeNode_A {n : ℕ} (k : Fin (TauCeti.DynkinType.A n).rank) :
    IsCominusculeNode (.A n) k := by simp [IsCominusculeNode, dynkinHighestRootMark_A]

theorem isCominusculeNode_B_iff {n : ℕ} (k : Fin (TauCeti.DynkinType.B n).rank) :
    IsCominusculeNode (.B n) k ↔ k.1 = 0 := by simp [IsCominusculeNode, dynkinHighestRootMark_B]

theorem isCominusculeNode_C_iff {n : ℕ} (k : Fin (TauCeti.DynkinType.C n).rank) :
    IsCominusculeNode (.C n) k ↔ k.1 + 1 = n := by
  simp [IsCominusculeNode, dynkinHighestRootMark_C]

theorem isCominusculeNode_D_iff {n : ℕ} (k : Fin (TauCeti.DynkinType.D n).rank) :
    IsCominusculeNode (.D n) k ↔ k.1 = 0 ∨ k.1 + 2 = n ∨ k.1 + 1 = n := by
  simp only [IsCominusculeNode, dynkinHighestRootMark_D]; split_ifs <;> omega

theorem isCominusculeNode_E6_iff (k : Fin TauCeti.DynkinType.E6.rank) :
    IsCominusculeNode .E6 k ↔ k.1 = 0 ∨ k.1 = 5 := by
  rw [isCominusculeNode_iff, dynkinHighestRootMark_E6]
  change Fin 6 at k; fin_cases k <;> decide

theorem isCominusculeNode_E7_iff (k : Fin TauCeti.DynkinType.E7.rank) :
    IsCominusculeNode .E7 k ↔ k.1 = 6 := by
  rw [isCominusculeNode_iff, dynkinHighestRootMark_E7]
  change Fin 7 at k; fin_cases k <;> decide

theorem not_isCominusculeNode_E8 (k : Fin TauCeti.DynkinType.E8.rank) :
    ¬ IsCominusculeNode .E8 k := by
  rw [isCominusculeNode_iff, dynkinHighestRootMark_E8]
  change Fin 8 at k; fin_cases k <;> decide

theorem not_isCominusculeNode_F4 (k : Fin TauCeti.DynkinType.F4.rank) :
    ¬ IsCominusculeNode .F4 k := by
  rw [isCominusculeNode_iff, dynkinHighestRootMark_F4]
  change Fin 4 at k; fin_cases k <;> decide

theorem not_isCominusculeNode_G2 (k : Fin TauCeti.DynkinType.G2.rank) :
    ¬ IsCominusculeNode .G2 k := by
  rw [isCominusculeNode_iff, dynkinHighestRootMark_G2]
  change Fin 2 at k; fin_cases k <;> decide

end HighestRootMarks

end Papers.arxiv_2012_03933
