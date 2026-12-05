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

public import Papers.arxiv_2011_10027.Noncontextual

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kirby–Love Noncontextuality Characterization and Independence Analysis

This module proves the Kirby–Love characterization of noncontextual Pauli sets (`main.tex:108`,
`main.tex:786-793`), constructs independent generating decompositions
$\mathcal{R} = G \cup \{A_1, \dots, A_N\}$ for arbitrary noncontextual sets, and formalizes the
counterexample and sharp repairs for the second sentence of Definition 4 (`main.tex:807`).

## Main results

* `Papers.arxiv_2011_10027.isNoncontextual_iff_commute_transitive`: a set $\mathcal{S}$ of
  unsigned Pauli operators is noncontextual iff commutation is transitive on
  $\mathcal{S} \setminus \mathcal{Z}$ (`main.tex:108`, `main.tex:786-793`).
* `Papers.arxiv_2011_10027.exists_noncontextualGenerators`: every noncontextual set admits an
  independent generating decomposition $\mathcal{R} = G \cup \{A_1, \dots, A_N\}$ with
  $\overline{\mathcal{R}} = \overline{\mathcal{S}}$ (`main.tex:804-822`).
* `Papers.arxiv_2011_10027.not_independent_iff_commuting_prod_example`: 5-operator 3-qubit
  noncontextual counterexample to the unrestricted second sentence of Definition 4
  (`main.tex:807`).
* `Papers.arxiv_2011_10027.isIndependent_iff_commuting_prod_of_commuting`,
  `Papers.arxiv_2011_10027.isIndependent_iff_commuting_prod_of_singleton_cliques`: sharp
  repairs for commuting sets (`main.tex:809`) and singleton-clique sets (covering
  $\mathcal{R} = G \cup \{A_1, \dots, A_N\}$).
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2011_10027

/-! ### 1. Kirby–Love noncontextuality theorem (`main.tex:108`, `main.tex:786-793`) -/

section KirbyLove

variable {ι : Type*} [Fintype ι]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- **Peres–Mermin square obstruction**: no consistent valuation exists on any set whose
inference closure contains four operators `X, Y, Z, W` commuting around the 4-cycle
`X - Y - Z - W - X` with anticommuting diagonals `(X, Z)` and `(Y, W)`. -/
private theorem not_consistent_of_square {S : Set (UnsignedPauli ι)}
    {v : UnsignedPauli ι → ℝ} (hv : IsConsistentValuation S v)
    {X Y Z W : UnsignedPauli ι}
    (hX : X ∈ closureUnderInference S) (hY : Y ∈ closureUnderInference S)
    (hZ : Z ∈ closureUnderInference S) (hW : W ∈ closureUnderInference S)
    (hXY : X.commutes Y) (hYZ : Y.commutes Z) (hZW : Z.commutes W) (hWX : W.commutes X)
    (hXZ : ¬ X.commutes Z) (hYW : ¬ Y.commutes W) : False := by
  classical
  set P₁ := X.unsignedMul Y
  set P₂ := Z.unsignedMul W
  set Q₁ := X.unsignedMul W
  set Q₂ := Y.unsignedMul Z
  have hP₁ : P₁ ∈ closureUnderInference S := unsignedMul_mem_closureUnderInference hX hY hXY
  have hP₂ : P₂ ∈ closureUnderInference S := unsignedMul_mem_closureUnderInference hZ hW hZW
  have hQ₁ : Q₁ ∈ closureUnderInference S := unsignedMul_mem_closureUnderInference hX hW hWX.symm
  have hQ₂ : Q₂ ∈ closureUnderInference S := unsignedMul_mem_closureUnderInference hY hZ hYZ
  have h1 : ∀ A B : UnsignedPauli ι, ¬ A.commutes B →
      PauliOp.symplecticInner A.symplecticVec B.symplecticVec = 1 := fun A B h ↦
    (zmod2_cases _).resolve_left fun h0 ↦
      h (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr h0)
  have hP12 : P₁.commutes P₂ := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
      UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticVec_unsignedMul,
      UnsignedPauli.symplecticInner_add_left, UnsignedPauli.symplecticInner_add_right,
      UnsignedPauli.symplecticInner_add_right,
      h1 X Z hXZ, UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hWX.symm,
      UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hYZ, h1 Y W hYW]
    decide
  have hQ12 : Q₁.commutes Q₂ := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
      UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticVec_unsignedMul,
      UnsignedPauli.symplecticInner_add_left, UnsignedPauli.symplecticInner_add_right,
      UnsignedPauli.symplecticInner_add_right,
      UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hXY, h1 X Z hXZ,
      h1 W Y (fun h ↦ hYW h.symm),
      UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hZW.symm]
    decide
  have hsame : P₁.unsignedMul P₂ = Q₁.unsignedMul Q₂ := by
    ext q <;> simp only [P₁, P₂, Q₁, Q₂, UnsignedPauli.xVec_unsignedMul,
      UnsignedPauli.zVec_unsignedMul, Pi.add_apply] <;> ring
  have hmat1 : (X.toMatrix * Y.toMatrix) * (Z.toMatrix * W.toMatrix) =
      ((UnsignedPauli.commSign X Y * UnsignedPauli.commSign Z W *
        UnsignedPauli.commSign P₁ P₂ : ℝ) : ℂ) • (P₁.unsignedMul P₂).toMatrix := by
    rw [UnsignedPauli.toMatrix_mul_of_commutes hXY, UnsignedPauli.toMatrix_mul_of_commutes hZW,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, UnsignedPauli.toMatrix_mul_of_commutes hP12,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
  have hmat2 : (X.toMatrix * W.toMatrix) * (Y.toMatrix * Z.toMatrix) =
      ((UnsignedPauli.commSign X W * UnsignedPauli.commSign Y Z *
        UnsignedPauli.commSign Q₁ Q₂ : ℝ) : ℂ) • (Q₁.unsignedMul Q₂).toMatrix := by
    rw [UnsignedPauli.toMatrix_mul_of_commutes hWX.symm, UnsignedPauli.toMatrix_mul_of_commutes hYZ,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, UnsignedPauli.toMatrix_mul_of_commutes hQ12,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
  have hWY_anti : W.toMatrix * Y.toMatrix = -(Y.toMatrix * W.toMatrix) :=
    UnsignedPauli.not_commutes_iff_toMatrix_anticommute.mp (fun h ↦ hYW h.symm)
  have hWZ_comm : W.toMatrix * Z.toMatrix = Z.toMatrix * W.toMatrix :=
    UnsignedPauli.commutes_iff_toMatrix.mp hZW.symm
  have hneg_mat : (X.toMatrix * W.toMatrix) * (Y.toMatrix * Z.toMatrix) =
      -((X.toMatrix * Y.toMatrix) * (Z.toMatrix * W.toMatrix)) := by
    calc (X.toMatrix * W.toMatrix) * (Y.toMatrix * Z.toMatrix)
        = X.toMatrix * (W.toMatrix * Y.toMatrix) * Z.toMatrix := by simp only [Matrix.mul_assoc]
      _ = X.toMatrix * (-(Y.toMatrix * W.toMatrix)) * Z.toMatrix := by rw [hWY_anti]
      _ = -(X.toMatrix * Y.toMatrix * (W.toMatrix * Z.toMatrix)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((X.toMatrix * Y.toMatrix) * (Z.toMatrix * W.toMatrix)) := by
          rw [hWZ_comm]
  rw [hmat1, hmat2, ← hsame, ← neg_smul] at hneg_mat
  have htr := congrArg (fun M ↦ (M * (P₁.unsignedMul P₂).toMatrix).trace) hneg_mat
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, UnsignedPauli.toMatrix_mul_self,
    Matrix.trace_one, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at htr
  have hpow : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsign_eq :
      UnsignedPauli.commSign X W * UnsignedPauli.commSign Y Z * UnsignedPauli.commSign Q₁ Q₂ =
        -(UnsignedPauli.commSign X Y * UnsignedPauli.commSign Z W *
          UnsignedPauli.commSign P₁ P₂) := by
    have hc := mul_right_cancel₀ hpow htr
    exact_mod_cast hc
  have hvP : v (P₁.unsignedMul P₂) =
      UnsignedPauli.commSign P₁ P₂ * UnsignedPauli.commSign X Y *
        UnsignedPauli.commSign Z W * v X * v Y * v Z * v W := by
    rw [hv.val_mul hP₁ hP₂ hP12, hv.val_mul hX hY hXY, hv.val_mul hZ hW hZW]
    ring
  have hvQ : v (Q₁.unsignedMul Q₂) =
      UnsignedPauli.commSign Q₁ Q₂ * UnsignedPauli.commSign X W *
        UnsignedPauli.commSign Y Z * v X * v W * v Y * v Z := by
    rw [hv.val_mul hQ₁ hQ₂ hQ12, hv.val_mul hX hW hWX.symm, hv.val_mul hY hZ hYZ]
    ring
  have hveq : v (P₁.unsignedMul P₂) = - v (P₁.unsignedMul P₂) := by
    calc v (P₁.unsignedMul P₂) = v (Q₁.unsignedMul Q₂) := by rw [hsame]
      _ = UnsignedPauli.commSign Q₁ Q₂ * UnsignedPauli.commSign X W *
            UnsignedPauli.commSign Y Z * v X * v W * v Y * v Z := hvQ
      _ = -(UnsignedPauli.commSign P₁ P₂ * UnsignedPauli.commSign X Y *
            UnsignedPauli.commSign Z W * v X * v Y * v Z * v W) := by
          linear_combination (v X * v Y * v Z * v W) * hsign_eq
      _ = - v (P₁.unsignedMul P₂) := by rw [hvP]
  have hv0 : v (P₁.unsignedMul P₂) = 0 := by linarith
  have hmem := unsignedMul_mem_closureUnderInference hP₁ hP₂ hP12
  rcases hv.val_pm_one hmem with h1 | h1 <;> linarith

/-- Every noncontextual set `S` has transitive commutation on `S \ universalCommuting S`. -/
theorem IsNoncontextual.commute_transitive {S : Set (UnsignedPauli ι)} (hnc : IsNoncontextual S) :
    ∀ A ∈ S \ universalCommuting S, ∀ B ∈ S \ universalCommuting S,
      ∀ C ∈ S \ universalCommuting S, A.commutes B → B.commutes C → A.commutes C := by
  obtain ⟨v, hv⟩ := isNoncontextual_iff.mp hnc
  intro A hA B hB C hC hAB hBC
  by_contra hAC
  have hBnotZ : ¬ ∀ Q ∈ S, B.commutes Q :=
    fun hall ↦ hB.2 (mem_universalCommuting_iff.mpr ⟨hB.1, hall⟩)
  push Not at hBnotZ
  obtain ⟨D, hDS, hBD⟩ := hBnotZ
  have hAcl := subset_closureUnderInference S hA.1
  have hBcl := subset_closureUnderInference S hB.1
  have hCcl := subset_closureUnderInference S hC.1
  have hDcl := subset_closureUnderInference S hDS
  have h1 : ∀ P Q : UnsignedPauli ι, ¬ P.commutes Q →
      PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 := fun P Q h ↦
    (zmod2_cases _).resolve_left fun h0 ↦
      h (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr h0)
  by_cases hAD : A.commutes D
  · by_cases hCD : C.commutes D
    · exact not_consistent_of_square hv hAcl hBcl hCcl hDcl hAB hBC hCD hAD.symm hAC hBD
    · have hADcl := unsignedMul_mem_closureUnderInference hAcl hDcl hAD
      have hC_AD : C.commutes (A.unsignedMul D) := by
        rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
          UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_right,
          h1 C A (fun h ↦ hAC h.symm), h1 C D hCD]; decide
      have hAD_A : (A.unsignedMul D).commutes A :=
        UnsignedPauli.commutes_unsignedMul_left (UnsignedPauli.commutes_refl A) hAD.symm
      have hAD_B : ¬ (A.unsignedMul D).commutes B := by
        intro h
        have hi := UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp h
        rw [UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_left,
          UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hAB, zero_add] at hi
        exact hBD (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr hi).symm
      exact not_consistent_of_square hv hCcl hADcl hAcl hBcl hC_AD hAD_A hAB hBC
        (fun h ↦ hAC h.symm) hAD_B
  · by_cases hCD : C.commutes D
    · have hCDcl := unsignedMul_mem_closureUnderInference hCcl hDcl hCD
      have hA_CD : A.commutes (C.unsignedMul D) := by
        rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
          UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_right,
          h1 A C hAC, h1 A D hAD]
        decide
      have hCD_C : (C.unsignedMul D).commutes C :=
        UnsignedPauli.commutes_unsignedMul_left (UnsignedPauli.commutes_refl C) hCD.symm
      have hCD_B : ¬ (C.unsignedMul D).commutes B := by
        intro h
        have hi := UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp h
        rw [UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_left,
          UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hBC.symm, zero_add] at hi
        exact hBD (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr hi).symm
      exact not_consistent_of_square hv hAcl hCDcl hCcl hBcl hA_CD hCD_C hBC.symm hAB.symm hAC hCD_B
    · have hABcl := unsignedMul_mem_closureUnderInference hAcl hBcl hAB
      have hBCcl := unsignedMul_mem_closureUnderInference hBcl hCcl hBC
      have hAB_D : (A.unsignedMul B).commutes D := by
        rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
          UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_left,
          h1 A D hAD, h1 B D hBD]; decide
      have hD_BC : D.commutes (B.unsignedMul C) := by
        rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
          UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_right,
          h1 D B (fun h ↦ hBD h.symm), h1 D C (fun h ↦ hCD h.symm)]; decide
      have hBC_B : (B.unsignedMul C).commutes B :=
        UnsignedPauli.commutes_unsignedMul_left (UnsignedPauli.commutes_refl B) hBC.symm
      have hB_AB : B.commutes (A.unsignedMul B) :=
        UnsignedPauli.commutes_unsignedMul_right hAB.symm (UnsignedPauli.commutes_refl B)
      have hAB_BC : ¬ (A.unsignedMul B).commutes (B.unsignedMul C) := by
        intro h
        have hi := UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp h
        rw [UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticVec_unsignedMul,
          UnsignedPauli.symplecticInner_add_left, UnsignedPauli.symplecticInner_add_right,
          UnsignedPauli.symplecticInner_add_right,
          UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hAB,
          UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp (UnsignedPauli.commutes_refl B),
          UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hBC,
          zero_add, zero_add, add_zero] at hi
        exact hAC (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr hi)
      exact not_consistent_of_square hv hABcl hDcl hBCcl hBcl hAB_D hD_BC hBC_B hB_AB hAB_BC
        (fun h ↦ hBD h.symm)

/-- Construct a `NoncontextualGenerators` decomposition for any set `S` whose commutation relation
is transitive on `S \ universalCommuting S` (`main.tex:786-822`). -/
theorem exists_noncontextualGenerators_of_commute_transitive {S : Set (UnsignedPauli ι)}
    (htrans : ∀ A ∈ S \ universalCommuting S, ∀ B ∈ S \ universalCommuting S,
      ∀ C ∈ S \ universalCommuting S, A.commutes B → B.commutes C → A.commutes C) :
    ∃ gen : NoncontextualGenerators ι,
      closureUnderInference gen.generatorSet = closureUnderInference S ∧
      (∀ i, gen.A i ∈ S \ universalCommuting S) ∧
      (gen.N = 0 ∨ 2 ≤ gen.N) := by
  classical
  let Z := universalCommuting S
  let R := S \ Z
  let setoidR : Setoid R :=
    { r := fun x y ↦ x.1.commutes y.1
      iseqv :=
        { refl := fun x ↦ UnsignedPauli.commutes_refl x.1
          symm := fun h ↦ h.symm
          trans := fun {x y z} hxy hyz ↦ htrans x.1 x.2 y.1 y.2 z.1 z.2 hxy hyz } }
  let Q := Quotient setoidR
  have : Finite Q := Quotient.finite setoidR
  let eQ : Fin (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  let N := Nat.card Q
  let A : Fin N → UnsignedPauli ι := fun i ↦ (Quotient.out (eQ i)).1
  have hA_mem : ∀ i, A i ∈ R := fun i ↦ (Quotient.out (eQ i)).2
  have hA_anti : Pairwise fun i j ↦ ¬ (A i).commutes (A j) := by
    intro i j hij hcomm
    have hq : eQ i = eQ j := by
      rw [← Quotient.out_eq (eQ i), ← Quotient.out_eq (eQ j)]
      exact Quotient.sound hcomm
    exact hij (eQ.injective hq)
  let U : Set (UnsignedPauli ι) :=
    Z ∪ {X | ∃ P ∈ R, ∃ Q ∈ R, P.commutes Q ∧ X = P.unsignedMul Q}
  have hU_comm_S : ∀ X ∈ U, ∀ Y ∈ S, X.commutes Y := by
    intro X hX Y hY
    rcases hX with hXZ | ⟨P, hPR, Q, hQR, hPQ, rfl⟩
    · exact (mem_universalCommuting_iff.mp hXZ).2 Y hY
    · by_cases hYZ : Y ∈ Z
      · have hYcomm := (mem_universalCommuting_iff.mp hYZ).2
        exact (UnsignedPauli.commutes_unsignedMul_right (hYcomm P hPR.1) (hYcomm Q hQR.1)).symm
      · have hYR : Y ∈ R := ⟨hY, hYZ⟩
        by_cases hPY : P.commutes Y
        · exact UnsignedPauli.commutes_unsignedMul_left hPY
            (htrans Q hQR P hPR Y hYR hPQ.symm hPY)
        · have hQY : ¬ Q.commutes Y := fun h ↦ hPY (htrans P hPR Q hQR Y hYR hPQ h)
          have h1 : ∀ a b : UnsignedPauli ι, ¬ a.commutes b →
              PauliOp.symplecticInner a.symplecticVec b.symplecticVec = 1 := fun a b h ↦
            (zmod2_cases _).resolve_left fun h0 ↦
              h (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr h0)
          rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
            UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_left,
            h1 P Y hPY, h1 Q Y hQY]
          decide
  have hU_sub_cl : U ⊆ closureUnderInference S := by
    rintro X (hXZ | ⟨P, hPR, Q, hQR, hPQ, rfl⟩)
    · exact subset_closureUnderInference S (mem_universalCommuting_iff.mp hXZ).1
    · exact unsignedMul_mem_closureUnderInference (subset_closureUnderInference S hPR.1)
        (subset_closureUnderInference S hQR.1) hPQ
  let W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    Submodule.span (ZMod 2) (UnsignedPauli.symplecticVec '' U)
  have hW_orth_S : ∀ v ∈ W, ∀ Y ∈ S, PauliOp.symplecticInner v Y.symplecticVec = 0 := by
    intro v hv Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨X, hXU, rfl⟩
      exact UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp (hU_comm_S X hXU Y hY)
    · simp [PauliOp.symplecticInner_def]
    · intro x y _ _ hx hy
      rw [UnsignedPauli.symplecticInner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [UnsignedPauli.symplecticInner_smul_left, hx, mul_zero]
  have hW_orth_W : ∀ u ∈ W, ∀ v ∈ W, PauliOp.symplecticInner u v = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨Y, hYU, rfl⟩
      rcases hYU with hYZ | ⟨P, hPR, Q, hQR, _, rfl⟩
      · exact hW_orth_S u hu Y (mem_universalCommuting_iff.mp hYZ).1
      · rw [UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_right,
          hW_orth_S u hu P hPR.1, hW_orth_S u hu Q hQR.1, add_zero]
    · simp [PauliOp.symplecticInner_def]
    · intro a b _ _ ha hb
      rw [UnsignedPauli.symplecticInner_add_right, ha, hb, add_zero]
    · intro c a _ ha
      rw [UnsignedPauli.symplecticInner_smul_right, ha, mul_zero]
  have hW_cl : ∀ v ∈ W, UnsignedPauli.ofSymplecticVec v ∈ closureUnderInference S := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨X, hXU, rfl⟩
      simpa only [UnsignedPauli.ofSymplecticVec_symplecticVec] using hU_sub_cl hXU
    · simpa only [UnsignedPauli.ofSymplecticVec_zero] using one_mem_closureUnderInference S
    · intro x y hx hy ihx ihy
      have hcomm : (UnsignedPauli.ofSymplecticVec x).commutes
          (UnsignedPauli.ofSymplecticVec y) := by
        rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
          UnsignedPauli.symplecticVec_ofSymplecticVec,
          UnsignedPauli.symplecticVec_ofSymplecticVec]
        exact hW_orth_W x hx y hy
      rw [UnsignedPauli.ofSymplecticVec_add]
      exact unsignedMul_mem_closureUnderInference ihx ihy hcomm
    · intro c x _ ihx
      rcases zmod2_cases c with rfl | rfl
      · simpa only [zero_smul, UnsignedPauli.ofSymplecticVec_zero] using
          one_mem_closureUnderInference S
      · simpa only [one_smul] using ihx
  let M := Module.finrank (ZMod 2) W
  let b := Module.finBasis (ZMod 2) W
  let G : Fin M → UnsignedPauli ι :=
    fun j ↦ UnsignedPauli.ofSymplecticVec (b j : ι → ZMod 2 × ZMod 2)
  have hG_symp : ∀ j, (G j).symplecticVec = (b j : ι → ZMod 2 × ZMod 2) := fun j ↦
    UnsignedPauli.symplecticVec_ofSymplecticVec _
  have hG_span : Submodule.span (ZMod 2) (Set.range fun j ↦ (G j).symplecticVec) = W := by
    simp_rw [hG_symp]
    have h1 : (Set.range fun j : Fin M ↦ (b j : ι → ZMod 2 × ZMod 2)) =
        W.subtype '' Set.range b := by
      ext x; simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype, exists_exists_eq_and]
      exact Iff.rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hN_cases : N = 0 ∨ 2 ≤ N := by
    by_cases h0 : N = 0
    · exact Or.inl h0
    · by_cases h1 : N = 1
      · exfalso
        have hA0 : A ⟨0, by omega⟩ ∈ R := hA_mem ⟨0, by omega⟩
        apply hA0.2
        rw [mem_universalCommuting_iff]
        refine ⟨hA0.1, fun Y hY ↦ ?_⟩
        by_cases hYZ : Y ∈ Z
        · exact ((mem_universalCommuting_iff.mp hYZ).2 _ hA0.1).symm
        · have hYR : Y ∈ R := ⟨hY, hYZ⟩
          let qY : Q := Quotient.mk setoidR ⟨Y, hYR⟩
          have hidx : eQ.symm qY = ⟨0, by omega⟩ := by
            ext; have := (eQ.symm qY).isLt; omega
          have hqeq : qY = eQ ⟨0, by omega⟩ := by
            rw [← hidx, eQ.apply_symm_apply]
          have hcomm : Y.commutes (A ⟨0, by omega⟩) :=
            Quotient.exact (hqeq.trans (Quotient.out_eq (eQ ⟨0, by omega⟩)).symm)
          exact hcomm.symm
      · exact Or.inr (by omega)
  have hG_comm : ∀ j₁ j₂, (G j₁).commutes (G j₂) := fun j₁ j₂ ↦ by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, hG_symp j₁, hG_symp j₂]
    exact hW_orth_W _ (b j₁).2 _ (b j₂).2
  have hG_indep : LinearIndependent (ZMod 2) (fun j ↦ (G j).symplecticVec) := by
    simp_rw [hG_symp]
    exact b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hGA_comm : ∀ j i, (G j).commutes (A i) := fun j i ↦ by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, hG_symp j]
    exact hW_orth_S _ (b j).2 (A i) (hA_mem i).1
  have hA_not : ∀ i,
      (A i).symplecticVec ∉ Submodule.span (ZMod 2) (Set.range fun j ↦ (G j).symplecticVec) := by
    intro i hmem
    rw [hG_span] at hmem
    rcases hN_cases with h0 | h2
    · exact (Nat.not_lt_zero i.1 (h0 ▸ i.isLt)).elim
    · obtain ⟨k, hki⟩ : ∃ k : Fin N, k ≠ i := by
        by_cases h : i.1 = 0
        · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
          have hv : (1 : ℕ) = i.1 := congrArg Fin.val heq
          omega
        · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
          have hv : (0 : ℕ) = i.1 := congrArg Fin.val heq
          omega
      exact hA_anti hki.symm (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr
        (hW_orth_S _ hmem (A k) (hA_mem k).1))
  let gen : NoncontextualGenerators ι :=
    ⟨M, N, G, A, hG_comm, hG_indep, hA_anti, hGA_comm, hA_not⟩
  refine ⟨gen, ?_, hA_mem, hN_cases⟩
  apply Set.Subset.antisymm
  · refine closureUnderInference_minimal ?_ (one_mem_closureUnderInference S)
      fun _ h1 _ h2 hc ↦ unsignedMul_mem_closureUnderInference h1 h2 hc
    intro P hP
    rcases gen.mem_generatorSet_iff.mp hP with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact hW_cl _ (b j).2
    · exact subset_closureUnderInference S (hA_mem i).1
  · refine closureUnderInference_minimal ?_ (one_mem_closureUnderInference _)
      fun _ h1 _ h2 hc ↦ unsignedMul_mem_closureUnderInference h1 h2 hc
    intro P hPS
    have hmemW : ∀ v ∈ W, v ∈ gen.sympSpan := fun v hv ↦
      gen.mem_sympSpan_iff.mpr ⟨fun j ↦ b.repr ⟨v, hv⟩ j, by
        simp_rw [show ∀ j, (gen.G j).symplecticVec = (b j : ι → ZMod 2 × ZMod 2) from hG_symp]
        have hsum : (∑ j : Fin M, b.repr ⟨v, hv⟩ j • b j : W) = ⟨v, hv⟩ := b.sum_repr ⟨v, hv⟩
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum⟩
    rw [gen.closureUnderInference_generatorSet_eq, gen.mem_generatedSet_iff]
    by_cases hPZ : P ∈ Z
    · left
      exact hmemW _ (Submodule.subset_span ⟨P, Or.inl hPZ, rfl⟩)
    · right
      have hPR : P ∈ R := ⟨hPS, hPZ⟩
      let i : Fin N := eQ.symm (Quotient.mk setoidR ⟨P, hPR⟩)
      refine ⟨i, hmemW _ ?_⟩
      have hPAi : P.commutes (A i) := by
        have hq : Quotient.mk setoidR ⟨P, hPR⟩ = eQ i := (eQ.apply_symm_apply _).symm
        exact Quotient.exact (hq.trans (Quotient.out_eq (eQ i)).symm)
      exact Submodule.subset_span ⟨P.unsignedMul (A i),
        Or.inr ⟨P, hPR, A i, hA_mem i, hPAi, rfl⟩, rfl⟩

/-- **Kirby–Love Noncontextuality Characterization (`main.tex:108`, `main.tex:786-793`)**:
a set $\mathcal{S}$ of Pauli operators is noncontextual if and only if commutation is transitive
on $\mathcal{S} \setminus \mathcal{Z}$. -/
theorem isNoncontextual_iff_commute_transitive (S : Set (UnsignedPauli ι)) :
    IsNoncontextual S ↔
      ∀ A ∈ S \ universalCommuting S, ∀ B ∈ S \ universalCommuting S,
        ∀ C ∈ S \ universalCommuting S, A.commutes B → B.commutes C → A.commutes C := by
  constructor
  · exact IsNoncontextual.commute_transitive
  · intro htrans
    obtain ⟨gen, hcl, _, _⟩ := exists_noncontextualGenerators_of_commute_transitive htrans
    have hval := gen.isConsistentValuation_inducedExpect (q := fun _ ↦ 1) (r := fun _ ↦ 1)
      (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
    exact isNoncontextual_iff.mpr ⟨gen.inducedExpect (fun _ ↦ 1) (fun _ ↦ 1),
      hval.of_closure_eq hcl⟩

/-- Every noncontextual set `S` admits an independent generating decomposition
$\mathcal{R} = G \cup \{A_1, \dots, A_N\}$ (`main.tex:804-822`). -/
theorem exists_noncontextualGenerators {S : Set (UnsignedPauli ι)} (hnc : IsNoncontextual S) :
    ∃ gen : NoncontextualGenerators ι,
      closureUnderInference gen.generatorSet = closureUnderInference S ∧
      IsIndependent gen.generatorSet ∧
      (∀ i, gen.A i ∈ S \ universalCommuting S) ∧
      (gen.N = 0 ∨ 2 ≤ gen.N) := by
  obtain ⟨gen, hcl, hA, hN⟩ :=
    exists_noncontextualGenerators_of_commute_transitive hnc.commute_transitive
  exact ⟨gen, hcl, gen.isIndependent_generatorSet, hA, hN⟩

end KirbyLove

/-! ### 2. Formalization note on Definition 4 (`main.tex:807`): counterexample & sharp repairs -/

section IndependenceNote

variable {ι : Type*}

/-- Unsigned product of a finite set of Pauli operators (`P.xVec` and `P.zVec` summed mod 2). -/
def finsetUnsignedProd (T : Finset (UnsignedPauli ι)) : UnsignedPauli ι :=
  ⟨∑ P ∈ T, P.xVec, ∑ P ∈ T, P.zVec⟩

private lemma finsetUnsignedProd_symmDiff [DecidableEq (UnsignedPauli ι)]
    (T₁ T₂ : Finset (UnsignedPauli ι)) :
    finsetUnsignedProd (symmDiff T₁ T₂) =
      (finsetUnsignedProd T₁).unsignedMul (finsetUnsignedProd T₂) := by
  have hsum : ∀ f : UnsignedPauli ι → ZMod 2,
      (∑ P ∈ symmDiff T₁ T₂, f P) = (∑ P ∈ T₁, f P) + (∑ P ∈ T₂, f P) := fun f ↦ by
    have hsplit (A B : Finset (UnsignedPauli ι)) :
        ∑ P ∈ A \ B, f P + ∑ P ∈ A ∩ B, f P = ∑ P ∈ A, f P := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
    rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff,
      ← hsplit T₁ T₂, ← hsplit T₂ T₁, Finset.inter_comm T₂ T₁]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc (∑ P ∈ T₁ \ T₂, f P) + (∑ P ∈ T₂ \ T₁, f P)
        = (∑ P ∈ T₁ \ T₂, f P) + (∑ P ∈ T₂ \ T₁, f P) +
            ((∑ P ∈ T₁ ∩ T₂, f P) + (∑ P ∈ T₁ ∩ T₂, f P)) := by rw [h2, add_zero]
      _ = ((∑ P ∈ T₁ \ T₂, f P) + (∑ P ∈ T₁ ∩ T₂, f P)) +
            ((∑ P ∈ T₂ \ T₁, f P) + (∑ P ∈ T₁ ∩ T₂, f P)) := by ring
  ext q
  · simp only [finsetUnsignedProd, UnsignedPauli.xVec_unsignedMul, Pi.add_apply, Finset.sum_apply]
    exact hsum (fun P ↦ P.xVec q)
  · simp only [finsetUnsignedProd, UnsignedPauli.zVec_unsignedMul, Pi.add_apply, Finset.sum_apply]
    exact hsum (fun P ↦ P.zVec q)

variable [Fintype ι]

theorem finsetUnsignedProd_mem_closure {T : Finset (UnsignedPauli ι)}
    (hcomm : (T : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes) :
    finsetUnsignedProd T ∈ closureUnderInference (T : Set (UnsignedPauli ι)) := by
  classical
  induction T using Finset.induction with
  | empty =>
    have h1 : finsetUnsignedProd (∅ : Finset (UnsignedPauli ι)) = 1 := by
      ext q <;> simp [finsetUnsignedProd]
    rw [h1]; exact one_mem_closureUnderInference _
  | insert A s hAs ih =>
    have hs_comm : (s : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes :=
      hcomm.mono (by simp)
    have hsplit : finsetUnsignedProd (insert A s) = A.unsignedMul (finsetUnsignedProd s) := by
      ext q <;> simp [finsetUnsignedProd, Finset.sum_insert hAs]
    rw [hsplit]
    have hA_comm_s : A.commutes (finsetUnsignedProd s) := by
      rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero]
      have hsymp : (finsetUnsignedProd s).symplecticVec = ∑ P ∈ s, P.symplecticVec := by
        ext q <;> simp [finsetUnsignedProd, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
      rw [hsymp, UnsignedPauli.symplecticInner_sum_right]
      refine Finset.sum_eq_zero fun P hPs ↦ ?_
      have hne : A ≠ P := fun h ↦ hAs (h ▸ hPs)
      exact UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp
        (hcomm (by simp) (by simp [hPs]) hne)
    exact unsignedMul_mem_closureUnderInference
      (subset_closureUnderInference _ (by simp))
      (closureUnderInference_mono (by simp) (ih hs_comm))
      hA_comm_s

/-- **Sharp repair 1 of Definition 4 (`main.tex:807`, `main.tex:809`)**: for a pairwise commuting
set `R`, independence is equivalent to saying no subset `T ⊆ R \ {A}` has unsigned product `A`. -/
theorem isIndependent_iff_commuting_prod_of_commuting {R : Set (UnsignedPauli ι)}
    (hcomm : R.Pairwise UnsignedPauli.commutes) :
    IsIndependent R ↔
      ∀ A ∈ R, ∀ T : Finset (UnsignedPauli ι),
        (T : Set (UnsignedPauli ι)) ⊆ R \ {A} → finsetUnsignedProd T ≠ A := by
  classical
  constructor
  · intro hind A hAR T hT hprod
    have hTcomm : (T : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes :=
      hcomm.mono (hT.trans Set.sdiff_subset)
    exact isIndependent_iff.mp hind A hAR
      (hprod ▸ closureUnderInference_mono hT (finsetUnsignedProd_mem_closure hTcomm))
  · intro hno
    rw [isIndependent_iff]
    intro A hAR hAcl
    let S' : Set (UnsignedPauli ι) :=
      {P | ∃ T : Finset (UnsignedPauli ι),
        (T : Set (UnsignedPauli ι)) ⊆ R \ {A} ∧ finsetUnsignedProd T = P}
    have hsub : closureUnderInference (R \ {A}) ⊆ S' := by
      refine closureUnderInference_minimal ?_
        ⟨∅, by simp, by ext q <;> simp [finsetUnsignedProd]⟩ ?_
      · intro P hP; exact ⟨{P}, by simpa using hP, by ext q <;> simp [finsetUnsignedProd]⟩
      · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ _
        refine ⟨symmDiff T₁ T₂, ?_, finsetUnsignedProd_symmDiff T₁ T₂⟩
        intro P hP
        rcases Finset.mem_symmDiff.mp hP with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hT₁ h1
        · exact hT₂ h2
    obtain ⟨T, hT, hprod⟩ := hsub hAcl
    exact hno A hAR T hT hprod

/-- **Sharp repair 2 of Definition 4 (`main.tex:807`)**: when `R` is noncontextual with singleton
cliques (i.e., `R \ universalCommuting R` is pairwise anticommuting, covering all generated sets
$\mathcal{R} = G \cup \{A_1, \dots, A_N\}$), independence IS equivalent to saying no commuting
subset `T ⊆ R \ {A}` has unsigned product `A`. -/
theorem isIndependent_iff_commuting_prod_of_singleton_cliques {R : Set (UnsignedPauli ι)}
    (hsing : (R \ universalCommuting R).Pairwise fun P Q ↦ ¬ P.commutes Q) :
    IsIndependent R ↔
      ∀ A ∈ R, ∀ T : Finset (UnsignedPauli ι),
        (T : Set (UnsignedPauli ι)) ⊆ R \ {A} →
        (T : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes →
        finsetUnsignedProd T ≠ A := by
  classical
  constructor
  · intro hind A hAR T hT hTcomm hprod
    exact isIndependent_iff.mp hind A hAR
      (hprod ▸ closureUnderInference_mono hT (finsetUnsignedProd_mem_closure hTcomm))
  · intro hno
    rw [isIndependent_iff]
    intro A hAR hAcl
    let Z := universalCommuting R
    let S' : Set (UnsignedPauli ι) :=
      {P | ∃ T : Finset (UnsignedPauli ι),
        (T : Set (UnsignedPauli ι)) ⊆ R \ {A} ∧
        (T : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes ∧
        finsetUnsignedProd T = P}
    have hsub : closureUnderInference (R \ {A}) ⊆ S' := by
      refine closureUnderInference_minimal ?_
        ⟨∅, by simp, by simp, by ext q <;> simp [finsetUnsignedProd]⟩ ?_
      · intro P hP
        exact ⟨{P}, by simpa using hP, by simp, by ext q <;> simp [finsetUnsignedProd]⟩
      · rintro _ ⟨T₁, hT₁sub, hT₁comm, rfl⟩ _ ⟨T₂, hT₂sub, hT₂comm, rfl⟩ hXY
        have hsymm_sub :
            ((symmDiff T₁ T₂ : Finset (UnsignedPauli ι)) : Set (UnsignedPauli ι)) ⊆ R \ {A} := by
          intro P hP
          rcases Finset.mem_symmDiff.mp hP with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hT₁sub h1
          · exact hT₂sub h2
        have hsymm_comm :
            ((symmDiff T₁ T₂ : Finset (UnsignedPauli ι)) :
              Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes := by
          intro P hP Q hQ hPQ
          by_cases hPZ : P ∈ Z
          · exact (mem_universalCommuting_iff.mp hPZ).2 Q (hsymm_sub hQ).1
          · by_cases hQZ : Q ∈ Z
            · exact ((mem_universalCommuting_iff.mp hQZ).2 P (hsymm_sub hP).1).symm
            · exfalso
              have hPR : P ∈ R \ Z := ⟨(hsymm_sub hP).1, hPZ⟩
              have hQR : Q ∈ R \ Z := ⟨(hsymm_sub hQ).1, hQZ⟩
              have hnot_both1 : ¬ (P ∈ T₁ ∧ Q ∈ T₁) :=
                fun ⟨h1, h2⟩ ↦ hsing hPR hQR hPQ (hT₁comm h1 h2 hPQ)
              have hnot_both2 : ¬ (P ∈ T₂ ∧ Q ∈ T₂) :=
                fun ⟨h1, h2⟩ ↦ hsing hPR hQR hPQ (hT₂comm h1 h2 hPQ)
              have hsplit_case : (P ∈ T₁ ∧ Q ∈ T₂) ∨ (Q ∈ T₁ ∧ P ∈ T₂) := by
                rcases Finset.mem_symmDiff.mp hP with ⟨hP1, hP2⟩ | ⟨hP2, hP1⟩ <;>
                  rcases Finset.mem_symmDiff.mp hQ with ⟨hQ1, hQ2⟩ | ⟨hQ2, hQ1⟩
                · exact (hnot_both1 ⟨hP1, hQ1⟩).elim
                · exact Or.inl ⟨hP1, hQ2⟩
                · exact Or.inr ⟨hQ1, hP2⟩
                · exact (hnot_both2 ⟨hP2, hQ2⟩).elim
              have hcomm_from : ∀ (U₁ U₂ : Finset (UnsignedPauli ι)) (a b : UnsignedPauli ι),
                  (U₁ : Set (UnsignedPauli ι)) ⊆ R \ {A} →
                  (U₂ : Set (UnsignedPauli ι)) ⊆ R \ {A} →
                  (U₁ : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes →
                  (U₂ : Set (UnsignedPauli ι)).Pairwise UnsignedPauli.commutes →
                  a ∈ U₁ → b ∈ U₂ → a ∈ R \ Z → b ∈ R \ Z → a ≠ b →
                  (finsetUnsignedProd U₁).commutes (finsetUnsignedProd U₂) → False :=
                fun U₁ U₂ a b hU1s hU2s hU1c hU2c ha hb haR hbR hab hUcomm ↦ by
                  have hall1 : ∀ x ∈ U₁.erase a, x ∈ Z := fun x hx ↦ by
                    by_contra hxZ
                    have hxR : x ∈ R \ Z := ⟨(hU1s (Finset.mem_of_mem_erase hx)).1, hxZ⟩
                    exact hsing hxR haR (Finset.ne_of_mem_erase hx)
                      (hU1c (Finset.mem_of_mem_erase hx) ha (Finset.ne_of_mem_erase hx))
                  have hall2 : ∀ y ∈ U₂.erase b, y ∈ Z := fun y hy ↦ by
                    by_contra hyZ
                    have hyR : y ∈ R \ Z := ⟨(hU2s (Finset.mem_of_mem_erase hy)).1, hyZ⟩
                    exact hsing hyR hbR (Finset.ne_of_mem_erase hy)
                      (hU2c (Finset.mem_of_mem_erase hy) hb (Finset.ne_of_mem_erase hy))
                  have hsymp1 : (finsetUnsignedProd U₁).symplecticVec =
                      a.symplecticVec + ∑ x ∈ U₁.erase a, x.symplecticVec := by
                    ext q
                    · simp only [finsetUnsignedProd, UnsignedPauli.symplecticVec_apply,
                        Finset.sum_apply, Pi.add_apply, Prod.fst_add, Prod.fst_sum]
                      exact (Finset.add_sum_erase U₁ (fun x ↦ x.xVec q) ha).symm
                    · simp only [finsetUnsignedProd, UnsignedPauli.symplecticVec_apply,
                        Finset.sum_apply, Pi.add_apply, Prod.snd_add, Prod.snd_sum]
                      exact (Finset.add_sum_erase U₁ (fun x ↦ x.zVec q) ha).symm
                  have hsymp2 : (finsetUnsignedProd U₂).symplecticVec =
                      b.symplecticVec + ∑ y ∈ U₂.erase b, y.symplecticVec := by
                    ext q
                    · simp only [finsetUnsignedProd, UnsignedPauli.symplecticVec_apply,
                        Finset.sum_apply, Pi.add_apply, Prod.fst_add, Prod.fst_sum]
                      exact (Finset.add_sum_erase U₂ (fun y ↦ y.xVec q) hb).symm
                    · simp only [finsetUnsignedProd, UnsignedPauli.symplecticVec_apply,
                        Finset.sum_apply, Pi.add_apply, Prod.snd_add, Prod.snd_sum]
                      exact (Finset.add_sum_erase U₂ (fun y ↦ y.zVec q) hb).symm
                  have hi := UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hUcomm
                  rw [hsymp1, hsymp2, UnsignedPauli.symplecticInner_add_left,
                    UnsignedPauli.symplecticInner_add_right,
                    UnsignedPauli.symplecticInner_add_right] at hi
                  have hz1 : PauliOp.symplecticInner a.symplecticVec
                      (∑ y ∈ U₂.erase b, y.symplecticVec) = 0 := by
                    rw [UnsignedPauli.symplecticInner_sum_right]
                    exact Finset.sum_eq_zero fun y hy ↦
                      UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp
                        ((mem_universalCommuting_iff.mp (hall2 y hy)).2 a haR.1).symm
                  have hz2 : PauliOp.symplecticInner (∑ x ∈ U₁.erase a, x.symplecticVec)
                      b.symplecticVec = 0 := by
                    rw [UnsignedPauli.symplecticInner_sum_left]
                    exact Finset.sum_eq_zero fun x hx ↦
                      UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp
                        ((mem_universalCommuting_iff.mp (hall1 x hx)).2 b hbR.1)
                  have hz3 : PauliOp.symplecticInner (∑ x ∈ U₁.erase a, x.symplecticVec)
                      (∑ y ∈ U₂.erase b, y.symplecticVec) = 0 := by
                    rw [UnsignedPauli.symplecticInner_sum_left]
                    refine Finset.sum_eq_zero fun x hx ↦ ?_
                    rw [UnsignedPauli.symplecticInner_sum_right]
                    exact Finset.sum_eq_zero fun y hy ↦
                      UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp
                        ((mem_universalCommuting_iff.mp (hall1 x hx)).2 y
                          (hU2s (Finset.mem_of_mem_erase hy)).1)
                  rw [hz1, hz2, hz3, add_zero, add_zero, add_zero] at hi
                  exact hsing haR hbR hab
                    (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr hi)
              rcases hsplit_case with ⟨hP1, hQ2⟩ | ⟨hQ1, hP2⟩
              · exact hcomm_from T₁ T₂ P Q hT₁sub hT₂sub hT₁comm hT₂comm hP1 hQ2 hPR hQR hPQ hXY
              · exact hcomm_from T₁ T₂ Q P hT₁sub hT₂sub hT₁comm hT₂comm hQ1 hP2 hQR hPR
                  hPQ.symm hXY
        exact ⟨symmDiff T₁ T₂, hsymm_sub, hsymm_comm, finsetUnsignedProd_symmDiff T₁ T₂⟩
    obtain ⟨T, hTsub, hTcomm, hprod⟩ := hsub hAcl
    exact hno A hAR T hTsub hTcomm hprod

/-- **Formalization note counterexample to the second sentence of Definition 4 (`main.tex:807`)**:
on 3 qubits (`Fin 3`), the 5-operator set `R = {XII, XZI, YII, YIZ, IZZ}` is noncontextual, every
pairwise commuting subset `T ⊆ R` with `T.card ≠ 1` has unsigned product not in `R`, yet `IZZ`
lies in `closureUnderInference (R \ {IZZ})`, so `R` is NOT independent. -/
theorem not_independent_iff_commuting_prod_example :
    ∃ R : Finset (UnsignedPauli (Fin 3)),
      IsNoncontextual (R : Set (UnsignedPauli (Fin 3))) ∧
      (∀ T ⊆ R, (T : Set (UnsignedPauli (Fin 3))).Pairwise UnsignedPauli.commutes →
        T.card ≠ 1 → finsetUnsignedProd T ∉ R) ∧
      ¬ IsIndependent (R : Set (UnsignedPauli (Fin 3))) := by
  let p1 : UnsignedPauli (Fin 3) := ⟨![1, 0, 0], ![0, 0, 0]⟩
  let p2 : UnsignedPauli (Fin 3) := ⟨![1, 0, 0], ![0, 1, 0]⟩
  let p3 : UnsignedPauli (Fin 3) := ⟨![1, 0, 0], ![1, 0, 0]⟩
  let p4 : UnsignedPauli (Fin 3) := ⟨![1, 0, 0], ![1, 0, 1]⟩
  let p5 : UnsignedPauli (Fin 3) := ⟨![0, 0, 0], ![0, 1, 1]⟩
  let R : Finset (UnsignedPauli (Fin 3)) := {p1, p2, p3, p4, p5}
  have h12 : p1.commutes p2 := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [p1, p2, Fin.sum_univ_three]
  have h34 : p3.commutes p4 := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp only [UnsignedPauli.symplecticVec_apply]
    decide
  have h13 : ¬ p1.commutes p3 := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [p1, p3, Fin.sum_univ_three]
  have h14 : ¬ p1.commutes p4 := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [p1, p4, Fin.sum_univ_three]
  have h23 : ¬ p2.commutes p3 := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [p2, p3, Fin.sum_univ_three]
  have h24 : ¬ p2.commutes p4 := by
    rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp [p2, p4, Fin.sum_univ_three]
  have h5_comm : ∀ x ∈ R, p5.commutes x := by
    intro x hx
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      · rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
        simp [p1, p2, p3, p4, p5, Fin.sum_univ_three]
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [isNoncontextual_iff_commute_transitive]
    have hp5Z : p5 ∈ universalCommuting (R : Set (UnsignedPauli (Fin 3))) :=
      mem_universalCommuting_iff.mpr ⟨by simp [R], fun Q hQ ↦ h5_comm Q hQ⟩
    intro A hA B hB C hC hAB hBC
    have hmem4 : ∀ X ∈ (R : Set (UnsignedPauli (Fin 3))) \ universalCommuting R,
        X = p1 ∨ X = p2 ∨ X = p3 ∨ X = p4 := fun X hX ↦ by
      have hm := hX.1
      simp only [Finset.mem_coe, R, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hX.2 hp5Z).elim
    rcases hmem4 A hA with rfl | rfl | rfl | rfl <;>
      rcases hmem4 B hB with rfl | rfl | rfl | rfl <;>
      rcases hmem4 C hC with rfl | rfl | rfl | rfl <;>
      first
      | exact UnsignedPauli.commutes_refl _
      | exact h12
      | exact h12.symm
      | exact h34
      | exact h34.symm
      | exact (h13 hAB).elim
      | exact (h13 hAB.symm).elim
      | exact (h14 hAB).elim
      | exact (h14 hAB.symm).elim
      | exact (h23 hAB).elim
      | exact (h23 hAB.symm).elim
      | exact (h24 hAB).elim
      | exact (h24 hAB.symm).elim
      | exact (h13 hBC).elim
      | exact (h13 hBC.symm).elim
      | exact (h14 hBC).elim
      | exact (h14 hBC.symm).elim
      | exact (h23 hBC).elim
      | exact (h23 hBC.symm).elim
      | exact (h24 hBC).elim
      | exact (h24 hBC.symm).elim
  · intro T hTR hTcomm hTcard hprod_mem
    have hne : ∀ a b : UnsignedPauli (Fin 3),
        (a.xVec 0 ≠ b.xVec 0 ∨ a.zVec 0 ≠ b.zVec 0 ∨ a.zVec 1 ≠ b.zVec 1 ∨ a.zVec 2 ≠ b.zVec 2) →
        a ≠ b := fun a b h heq ↦ by subst heq; simp at h
    have hnotR : ∀ P : UnsignedPauli (Fin 3),
        (P ≠ p1 ∧ P ≠ p2 ∧ P ≠ p3 ∧ P ≠ p4 ∧ P ≠ p5) → P ∉ R := fun P h hm ↦ by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact h.1 rfl
      · exact h.2.1 rfl
      · exact h.2.2.1 rfl
      · exact h.2.2.2.1 rfl
      · exact h.2.2.2.2 rfl
    have hsub_or : T ⊆ ({p1, p2, p5} : Finset _) ∨ T ⊆ ({p3, p4, p5} : Finset _) := by
      by_cases h12_mem : p1 ∈ T ∨ p2 ∈ T
      · left
        intro x hx
        have hxR := hTR hx
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
        rcases hxR with rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · exfalso
          rcases h12_mem with h1 | h2
          · exact h13 (hTcomm h1 hx (hne p1 p3 (by simp [p1, p3])))
          · exact h23 (hTcomm h2 hx (hne p2 p3 (by simp [p2, p3])))
        · exfalso
          rcases h12_mem with h1 | h2
          · exact h14 (hTcomm h1 hx (hne p1 p4 (by simp [p1, p4])))
          · exact h24 (hTcomm h2 hx (hne p2 p4 (by simp [p2, p4])))
        · simp
      · right
        push Not at h12_mem
        intro x hx
        have hxR := hTR hx
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
        rcases hxR with rfl | rfl | rfl | rfl | rfl
        · exact (h12_mem.1 hx).elim
        · exact (h12_mem.2 hx).elim
        · simp
        · simp
        · simp
    have hfin3 : ∀ (a b c : UnsignedPauli (Fin 3)),
        T ⊆ ({a, b, c} : Finset _) →
        T = ∅ ∨ T = {a} ∨ T = {b} ∨ T = {c} ∨ T = {a, b} ∨ T = {a, c} ∨ T = {b, c} ∨
          T = {a, b, c} := fun a b c hsub ↦ by
      by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hc : c ∈ T
      · right; right; right; right; right; right; right
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ by simpa using hsub hx, by rintro (rfl | rfl | rfl) <;> assumption⟩
      · right; right; right; right; left
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hc hx).elim
      · right; right; right; right; right; left
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hb hx).elim
        · exact Or.inr rfl
      · right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · rfl
        · exact (hb hx).elim
        · exact (hc hx).elim
      · right; right; right; right; right; right; left
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact (ha hx).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · right; right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hb⟩
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact (ha hx).elim
        · rfl
        · exact (hc hx).elim
      · right; right; right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hc⟩
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact (ha hx).elim
        · exact (hb hx).elim
        · rfl
      · left
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases (by simpa using hsub hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
        · exact ha hx
        · exact hb hx
        · exact hc hx
    have hcheck_pair : ∀ (a b : UnsignedPauli (Fin 3)), a ≠ b →
        finsetUnsignedProd ({a, b} : Finset _) = a.unsignedMul b := fun a b hab ↦ by
      ext q <;> simp [finsetUnsignedProd, hab]
    have hcheck_triple : ∀ (a b c : UnsignedPauli (Fin 3)), a ≠ b → a ≠ c → b ≠ c →
        finsetUnsignedProd ({a, b, c} : Finset _) = (a.unsignedMul b).unsignedMul c :=
      fun a b c hab hac hbc ↦ by
        ext q <;> simp [finsetUnsignedProd, hab, hac, hbc, add_assoc]
    have hp12 : p1 ≠ p2 := hne p1 p2 (by simp [p1, p2])
    have hp15 : p1 ≠ p5 := hne p1 p5 (by simp [p1, p5])
    have hp25 : p2 ≠ p5 := hne p2 p5 (by simp [p2, p5])
    have hp34 : p3 ≠ p4 := hne p3 p4 (by simp [p3, p4])
    have hp35 : p3 ≠ p5 := hne p3 p5 (by simp [p3, p5])
    have hp45 : p4 ≠ p5 := hne p4 p5 (by simp [p4, p5])
    have hnot_empty : finsetUnsignedProd (∅ : Finset (UnsignedPauli (Fin 3))) ∉ R :=
      hnotR _ ⟨hne _ _ (by simp [finsetUnsignedProd, p1]),
        hne _ _ (by simp [finsetUnsignedProd, p2]),
        hne _ _ (by simp [finsetUnsignedProd, p3]),
        hne _ _ (by simp [finsetUnsignedProd, p4]),
        hne _ _ (by simp [finsetUnsignedProd, p5])⟩
    rcases hsub_or with hsub | hsub
    · rcases hfin3 p1 p2 p5 hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnot_empty hprod_mem
      · exact hTcard (Finset.card_singleton _)
      · exact hTcard (Finset.card_singleton _)
      · exact hTcard (Finset.card_singleton _)
      · rw [hcheck_pair p1 p2 hp12] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p2]), hne _ _ (by simp [p1, p2]),
          hne _ _ (by simp [p1, p2, p3]), hne _ _ (by simp [p1, p2, p4]),
          hne _ _ (by simp [p1, p2, p5])⟩ hprod_mem
      · rw [hcheck_pair p1 p5 hp15] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p5]), hne _ _ (by simp [p1, p2, p5]),
          hne _ _ (by simp [p1, p3, p5]), hne _ _ (by simp [p1, p4, p5]),
          hne _ _ (by simp [p1, p5])⟩ hprod_mem
      · rw [hcheck_pair p2 p5 hp25] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p2, p5]), hne _ _ (by simp [p2, p5]),
          hne _ _ (by simp [p2, p3, p5]), hne _ _ (by simp [p2, p4, p5]),
          hne _ _ (by simp [p2, p5])⟩ hprod_mem
      · rw [hcheck_triple p1 p2 p5 hp12 hp15 hp25] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p2, p5]), hne _ _ (by simp [p1, p2, p5]),
          hne _ _ (by simp [p1, p2, p3, p5]), hne _ _ (by simp [p1, p2, p4, p5]),
          hne _ _ (by simp [p1, p2, p5])⟩ hprod_mem
    · rcases hfin3 p3 p4 p5 hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnot_empty hprod_mem
      · exact hTcard (Finset.card_singleton _)
      · exact hTcard (Finset.card_singleton _)
      · exact hTcard (Finset.card_singleton _)
      · rw [hcheck_pair p3 p4 hp34] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p3, p4]), hne _ _ (by simp [p2, p3, p4]),
          hne _ _ (by simp [p3, p4]), hne _ _ (by simp [p3, p4]),
          hne _ _ (by simp [p3, p4, p5])⟩ hprod_mem
      · rw [hcheck_pair p3 p5 hp35] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p3, p5]), hne _ _ (by simp [p2, p3, p5]),
          hne _ _ (by simp [p3, p5]), hne _ _ (by simp [p3, p4, p5]),
          hne _ _ (by simp [p3, p5])⟩ hprod_mem
      · rw [hcheck_pair p4 p5 hp45] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p4, p5]), hne _ _ (by simp [p2, p4, p5]),
          hne _ _ (by simp [p3, p4, p5]), hne _ _ (by simp [p4, p5]),
          hne _ _ (by simp [p4, p5])⟩ hprod_mem
      · rw [hcheck_triple p3 p4 p5 hp34 hp35 hp45] at hprod_mem
        exact hnotR _ ⟨hne _ _ (by simp [p1, p3, p4, p5]), hne _ _ (by simp [p2, p3, p4, p5]),
          hne _ _ (by simp [p3, p4, p5]), hne _ _ (by simp [p3, p4, p5]),
          hne _ _ (by simp [p3, p4, p5])⟩ hprod_mem
  · intro hind
    have hp5R : p5 ∈ (R : Set (UnsignedPauli (Fin 3))) := by simp [R]
    apply isIndependent_iff.mp hind p5 hp5R
    have h1mem : p1 ∈ (R : Set (UnsignedPauli (Fin 3))) \ {p5} := by
      refine ⟨by simp [R], fun h ↦ ?_⟩
      have := congrArg (fun P : UnsignedPauli (Fin 3) ↦ P.xVec 0) (Set.mem_singleton_iff.mp h)
      simp [p1, p5] at this
    have h2mem : p2 ∈ (R : Set (UnsignedPauli (Fin 3))) \ {p5} := by
      refine ⟨by simp [R], fun h ↦ ?_⟩
      have := congrArg (fun P : UnsignedPauli (Fin 3) ↦ P.xVec 0) (Set.mem_singleton_iff.mp h)
      simp [p2, p5] at this
    have h3mem : p3 ∈ (R : Set (UnsignedPauli (Fin 3))) \ {p5} := by
      refine ⟨by simp [R], fun h ↦ ?_⟩
      have := congrArg (fun P : UnsignedPauli (Fin 3) ↦ P.xVec 0) (Set.mem_singleton_iff.mp h)
      simp [p3, p5] at this
    have h4mem : p4 ∈ (R : Set (UnsignedPauli (Fin 3))) \ {p5} := by
      refine ⟨by simp [R], fun h ↦ ?_⟩
      have := congrArg (fun P : UnsignedPauli (Fin 3) ↦ P.xVec 0) (Set.mem_singleton_iff.mp h)
      simp [p4, p5] at this
    have h12_cl := unsignedMul_mem_closureUnderInference
      (subset_closureUnderInference _ h1mem) (subset_closureUnderInference _ h2mem) h12
    have h34_cl := unsignedMul_mem_closureUnderInference
      (subset_closureUnderInference _ h3mem) (subset_closureUnderInference _ h4mem) h34
    have h1234_comm : (p1.unsignedMul p2).commutes (p3.unsignedMul p4) := by
      rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
      simp only [UnsignedPauli.symplecticVec_apply, UnsignedPauli.xVec_unsignedMul, Pi.add_apply,
        UnsignedPauli.zVec_unsignedMul]
      decide
    have hprod_eq : (p1.unsignedMul p2).unsignedMul (p3.unsignedMul p4) = p5 := by
      ext q
      · fin_cases q <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            UnsignedPauli.xVec_unsignedMul, Pi.add_apply] <;> decide
      · fin_cases q <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            UnsignedPauli.zVec_unsignedMul, Pi.add_apply] <;> decide
    have hcl := unsignedMul_mem_closureUnderInference h12_cl h34_cl h1234_comm
    rw [hprod_eq] at hcl
    exact hcl

end IndependenceNote

end Papers.arxiv_2011_10027
