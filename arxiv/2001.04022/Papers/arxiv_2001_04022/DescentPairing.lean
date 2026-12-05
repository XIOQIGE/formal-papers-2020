module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, "A New Approach to a Theorem
   of Eng", arXiv:2001.04022v1, https://arxiv.org/abs/2001.04022v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.DescentAlgebraSymmetry
public import Mathlib.GroupTheory.Coxeter.Inversion

import PaperLib.Combinatorics.CoxeterPoset.WeakLattice

/-!
# Eng's `-1`-Phenomenon Theorem via Descent Algebra Symmetry

This module formalizes the signed minimal coset representative invariants `P_J`, `N_J`, and
`D_J = P_J - N_J`, Hasan Arslan's algebraic proof of Eng's theorem via Solomon's homomorphism `Φ`
and the Blessenohl--Hohlweg--Schocker symmetry theorem, and the first two corollaries of the
paper (`arXiv:2001.04022v1`).

## Main declarations

* `Papers.«arxiv-2001.04022».evenMinimalCosetCard` (`P_J`),
  `Papers.«arxiv-2001.04022».oddMinimalCosetCard` (`N_J`),
  `Papers.«arxiv-2001.04022».parabolicSignedCount` (`D_J := P_J - N_J`): cardinality and
  signed-count invariants on minimal left coset representatives `X_J`.
* `Papers.«arxiv-2001.04022».parabolicSignedCount_eq_sum`: Tan's relation
  `D_J = ∑_{w ∈ X_J} (-1)^{ℓ(w)}`.
* `Papers.«arxiv-2001.04022».parabolicSignedCount_eq_solomonHom_longestElement`:
  `D_J = Φ(x_J)(w_0)`.
* `Papers.«arxiv-2001.04022».eng_theorem`: Theorem 1.1, proving
  `∑_{w ∈ X_J} (-1)^{ℓ(w)} = |{w ∈ X_J : w_0 w W_J = w W_J}|`.
* `Papers.«arxiv-2001.04022».parabolicSignedCount_eq_of_isParabolicConj`: Corollary 2.1,
  `I ∼_W J → D_I = D_J`.
* `Papers.«arxiv-2001.04022».sum_neg_one_pow_card_mul_signedCount`: Corollary 2.2, proving
  `∑_{J ⊆ S} (-1)^{|J|} D_J = (-1)^{|T|}` where `T` is the set of reflections of `W`.

## Source correspondence

* `main.tex` (`arXiv:2001.04022v1`):
  * Section 1 (`main.tex:62--72`): `evenMinimalCosetCard`, `oddMinimalCosetCard`,
    `parabolicSignedCount`, `parabolicSignedCount_eq_sum`.
  * Eq. (`main.tex:85`): `sum_neg_one_pow_indTrivialCharacter_eq_signCharacter`.
  * Theorem 1.1 (`main.tex:65--71`, proof `main.tex:96--102`): `eng_theorem`,
    `parabolicSignedCount_eq_solomonHom_longestElement`,
    `parabolicSignedCount_eq_card_fixedMinimalCosetRep`.
  * Corollary 2.1 (`main.tex:103--111`): `parabolicSignedCount_eq_of_isParabolicConj`.
  * Corollary 2.2 (`main.tex:113--123`): `sum_neg_one_pow_card_mul_signedCount`.

## Formalization Notes

None in this module (the non-membership `x_I^J ∉ Σ(W)` in the proof of Tan's lemma is
isolated in `Papers/arxiv-2001.04022/Applications.lean` and recorded in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2001_04022

open CoxeterSystem

/-! ### Signed coset-representative counts `P_J`, `N_J`, and `D_J` -/

section SignedCounts

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The number `P_J` of minimal left coset representatives `w ∈ X_J` of even Coxeter length. -/
noncomputable def evenMinimalCosetCard [Finite W] (J : Set B) : ℕ :=
  ((cs.minimalCosetRepFinset J).filter fun w ↦ Even (cs.length w)).card

/-- Definitional unfolding of `evenMinimalCosetCard`. -/
theorem evenMinimalCosetCard_def [Finite W] (J : Set B) :
    evenMinimalCosetCard cs J =
      ((cs.minimalCosetRepFinset J).filter fun w ↦ Even (cs.length w)).card := (rfl)

/-- The number `N_J` of minimal left coset representatives `w ∈ X_J` of odd Coxeter length. -/
noncomputable def oddMinimalCosetCard [Finite W] (J : Set B) : ℕ :=
  ((cs.minimalCosetRepFinset J).filter fun w ↦ Odd (cs.length w)).card

/-- Definitional unfolding of `oddMinimalCosetCard`. -/
theorem oddMinimalCosetCard_def [Finite W] (J : Set B) :
    oddMinimalCosetCard cs J =
      ((cs.minimalCosetRepFinset J).filter fun w ↦ Odd (cs.length w)).card := (rfl)

/-- The signed coset-representative count `D_J := P_J - N_J`. -/
noncomputable def parabolicSignedCount [Finite W] (J : Set B) : ℤ :=
  (evenMinimalCosetCard cs J : ℤ) - (oddMinimalCosetCard cs J : ℤ)

/-- Definitional unfolding of `parabolicSignedCount`. -/
theorem parabolicSignedCount_def [Finite W] (J : Set B) :
    parabolicSignedCount cs J =
      (evenMinimalCosetCard cs J : ℤ) - (oddMinimalCosetCard cs J : ℤ) := (rfl)

/-- `P_J + N_J = |X_J|`. -/
theorem evenMinimalCosetCard_add_oddMinimalCosetCard [Finite W] (J : Set B) :
    evenMinimalCosetCard cs J + oddMinimalCosetCard cs J = (cs.minimalCosetRepFinset J).card := by
  rw [evenMinimalCosetCard_def, oddMinimalCosetCard_def]
  have hodd :
      (cs.minimalCosetRepFinset J).filter (fun w ↦ ¬ Even (cs.length w)) =
        (cs.minimalCosetRepFinset J).filter (fun w ↦ Odd (cs.length w)) := by
    ext w
    simp [Nat.not_even_iff_odd]
  rw [← hodd]
  exact Finset.card_filter_add_card_filter_not (fun w ↦ Even (cs.length w))

/-- **Tan's alternating-sum formula**: `D_J = ∑_{w ∈ X_J} (-1)^{ℓ(w)}`. -/
theorem parabolicSignedCount_eq_sum [Finite W] (J : Set B) :
    parabolicSignedCount cs J = ∑ w ∈ cs.minimalCosetRepFinset J, (-1 : ℤ) ^ cs.length w := by
  rw [parabolicSignedCount_def, evenMinimalCosetCard_def, oddMinimalCosetCard_def,
    ← Finset.sum_filter_add_sum_filter_not (cs.minimalCosetRepFinset J)
      (fun w ↦ Even (cs.length w)) (fun w ↦ (-1 : ℤ) ^ cs.length w)]
  have hpos :
      ∑ w ∈ (cs.minimalCosetRepFinset J).filter (fun w ↦ Even (cs.length w)),
          (-1 : ℤ) ^ cs.length w =
        (((cs.minimalCosetRepFinset J).filter fun w ↦ Even (cs.length w)).card : ℤ) := by
    have h1 : ∀ w ∈ (cs.minimalCosetRepFinset J).filter (fun w ↦ Even (cs.length w)),
        (-1 : ℤ) ^ cs.length w = 1 := fun w hw ↦ (Finset.mem_filter.mp hw).2.neg_one_pow
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hneg :
      ∑ w ∈ (cs.minimalCosetRepFinset J).filter (fun w ↦ ¬ Even (cs.length w)),
          (-1 : ℤ) ^ cs.length w =
        - (((cs.minimalCosetRepFinset J).filter fun w ↦ Odd (cs.length w)).card : ℤ) := by
    have hfilt :
        (cs.minimalCosetRepFinset J).filter (fun w ↦ ¬ Even (cs.length w)) =
          (cs.minimalCosetRepFinset J).filter (fun w ↦ Odd (cs.length w)) := by
      ext w
      simp [Nat.not_even_iff_odd]
    rw [hfilt]
    have h1 : ∀ w ∈ (cs.minimalCosetRepFinset J).filter (fun w ↦ Odd (cs.length w)),
        (-1 : ℤ) ^ cs.length w = -1 := fun w hw ↦ (Finset.mem_filter.mp hw).2.neg_one_pow
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hpos, hneg, sub_eq_add_neg]

/-- Evaluation of the sign character on `x_J` equals `D_J` (cast to `ℚ`). -/
theorem parabolicSignedCount_eq_eval_signCharacter [Finite W] (J : Set B) :
    (parabolicSignedCount cs J : ℚ) =
      Group.evalGroupAlgebra ℚ W (cs.signCharacter ℚ) (cs.minimalCosetSum ℚ J) := by
  rw [parabolicSignedCount_eq_sum, cs.evalGroupAlgebra_minimalCosetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp

/-- Steinberg-character identity mentioned in the paper: the sign character `ε` equals
`∑_{J ⊆ S} (-1)^{|J|} Ind_{W_J}^W 1_{W_J}`. -/
theorem sum_neg_one_pow_indTrivialCharacter_eq_signCharacter [Finite W] (k : Type*) [Field k]
    [CharZero k] :
    (∑ J ∈ cs.supersetFinset ∅, ((-1 : k) ^ J.ncard) • cs.indTrivialCharacter k J) =
      cs.signCharacter k := by
  have hw0 :
      (⟨MonoidAlgebra.single cs.longestElement (1 : ℚ),
          cs.longestElement_mem_descentAlgebra ℚ⟩ : cs.descentAlgebra ℚ) =
        ∑ J ∈ cs.supersetFinset ∅,
          ((-1 : ℚ) ^ J.ncard) •
            ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ := by
    ext1
    conv_rhs => rw [← (cs.descentAlgebra ℚ).val_apply, map_sum]
    simp only [Subalgebra.val_apply, SetLike.val_smul]
    exact cs.longestElement_eq_sum_minimalCosetSum ℚ
  have hsol := cs.solomonHom_longestElement k
  rw [hw0, map_sum] at hsol
  conv_lhs at hsol => rw [← (Group.rationalCharacterAlgebra k W).val_apply, map_sum]
  simp only [Subalgebra.val_apply, map_smul, cs.solomonHom_minimalCosetSum] at hsol
  rw [← hsol]
  ext g
  simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one]

/-- Expressing `D_J` via Solomon's homomorphism evaluated at `w_0`: `D_J = Φ(x_J)(w_0)`. -/
theorem parabolicSignedCount_eq_solomonHom_longestElement [Finite W] (J : Set B) :
    (parabolicSignedCount cs J : ℚ) =
      ((cs.solomonHom ℚ ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ :
          Group.rationalCharacterAlgebra ℚ W) : W → ℚ) cs.longestElement := by
  rw [parabolicSignedCount_eq_eval_signCharacter, cs.evalGroupAlgebra_minimalCosetSum,
    cs.bhs_eval_signCharacter_minimalCosetSum, cs.solomonHom_minimalCosetSum]

end SignedCounts

/-! ### Eng's theorem and Corollaries 2.1 and 2.2 -/

section MainTheoremAndCorollaries

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def fixedMinimalCosetEquivFixedQuotient [Finite W] (J : Set B) :
    {w : W // cs.IsMinimalCosetRep J w ∧
        (QuotientGroup.mk (cs.longestElement * w) : W ⧸ cs.parabolic J) =
          QuotientGroup.mk w} ≃
      {q : W ⧸ cs.parabolic J // cs.longestElement • q = q} where
  toFun p := ⟨QuotientGroup.mk p.1, p.2.2⟩
  invFun q :=
    ⟨cs.minimalCosetRep J (Quotient.out q.1),
      cs.isMinimalCosetRep_minimalCosetRep J (Quotient.out q.1), by
      have hmk : (QuotientGroup.mk (cs.minimalCosetRep J (Quotient.out q.1)) :
          W ⧸ cs.parabolic J) = q.1 := by
        calc (QuotientGroup.mk (cs.minimalCosetRep J (Quotient.out q.1)) : W ⧸ cs.parabolic J)
            = QuotientGroup.mk (Quotient.out q.1) :=
              (QuotientGroup.eq.mpr (cs.inv_mul_minimalCosetRep_mem J (Quotient.out q.1))).symm
          _ = q.1 := Quotient.out_eq q.1
      change cs.longestElement •
          (QuotientGroup.mk (cs.minimalCosetRep J (Quotient.out q.1)) : W ⧸ cs.parabolic J) =
        QuotientGroup.mk (cs.minimalCosetRep J (Quotient.out q.1))
      rw [hmk, q.2]⟩
  left_inv p := Subtype.ext <| by
    have hmk : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk p.1 : W ⧸ cs.parabolic J)) :
        W ⧸ cs.parabolic J) = QuotientGroup.mk p.1 := Quotient.out_eq _
    have hrel : p.1⁻¹ * Quotient.out (QuotientGroup.mk p.1 : W ⧸ cs.parabolic J) ∈
        cs.parabolic J := QuotientGroup.eq.mp hmk.symm
    calc cs.minimalCosetRep J (Quotient.out (QuotientGroup.mk p.1 : W ⧸ cs.parabolic J))
        = cs.minimalCosetRep J p.1 :=
          (cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr hrel).symm
      _ = p.1 := p.2.1.minimalCosetRep_eq
  right_inv q := Subtype.ext <| by
    calc (QuotientGroup.mk (cs.minimalCosetRep J (Quotient.out q.1)) : W ⧸ cs.parabolic J)
        = QuotientGroup.mk (Quotient.out q.1) :=
          (QuotientGroup.eq.mpr (cs.inv_mul_minimalCosetRep_mem J (Quotient.out q.1))).symm
      _ = q.1 := Quotient.out_eq q.1

/-- Equivalence of the fixed-coset condition `w_0 w W_J = w W_J` with `w⁻¹ w_0 w ∈ W_J`. -/
theorem fixedQuotient_mk_iff [Finite W] (J : Set B) (w : W) :
    (QuotientGroup.mk (cs.longestElement * w) : W ⧸ cs.parabolic J) = QuotientGroup.mk w ↔
      w⁻¹ * cs.longestElement * w ∈ cs.parabolic J := by
  rw [QuotientGroup.eq]
  have hlong_inv : cs.longestElement⁻¹ = cs.longestElement :=
    cs.inv_longestElement
  have heq : (cs.longestElement * w)⁻¹ * w = w⁻¹ * cs.longestElement * w := by
    calc (cs.longestElement * w)⁻¹ * w = w⁻¹ * cs.longestElement⁻¹ * w := by group
      _ = w⁻¹ * cs.longestElement * w := by rw [hlong_inv]
  rw [heq]

/-- **Eng's Theorem**: for any finite Coxeter system `(W, B)` and any `J ⊆ B`,
`∑_{w ∈ X_J} (-1)^{ℓ(w)} = |{w ∈ X_J : w_0 w W_J = w W_J}|`.
Proved via Solomon's homomorphism `Φ`, `Φ(w_0) = ε`, and the Blessenohl--Hohlweg--Schocker
symmetry identity `Φ(w_0)(x_J) = Φ(x_J)(w_0)`. -/
theorem eng_theorem [Finite W] (J : Set B) :
    ∑ w ∈ cs.minimalCosetRepFinset J, (-1 : ℤ) ^ cs.length w =
      (Nat.card {w : W // cs.IsMinimalCosetRep J w ∧
        (QuotientGroup.mk (cs.longestElement * w) : W ⧸ cs.parabolic J) =
          QuotientGroup.mk w} : ℤ) := by
  rw [← parabolicSignedCount_eq_sum]
  have hrat :
      (parabolicSignedCount cs J : ℚ) =
        ((Nat.card {w : W // cs.IsMinimalCosetRep J w ∧
          (QuotientGroup.mk (cs.longestElement * w) : W ⧸ cs.parabolic J) =
            QuotientGroup.mk w} : ℤ) : ℚ) := by
    rw [parabolicSignedCount_eq_eval_signCharacter, cs.evalGroupAlgebra_minimalCosetSum,
      cs.bhs_eval_signCharacter_minimalCosetSum, cs.indTrivialCharacter_apply,
      ← Nat.card_congr (fixedMinimalCosetEquivFixedQuotient cs J), Int.cast_natCast]
  exact Int.cast_injective (α := ℚ) hrat

/-- Reformulation of Eng's theorem for `D_J`: `D_J = |{w ∈ X_J : w_0 w W_J = w W_J}|`. -/
theorem parabolicSignedCount_eq_card_fixedMinimalCosetRep [Finite W] (J : Set B) :
    parabolicSignedCount cs J =
      (Nat.card {w : W // cs.IsMinimalCosetRep J w ∧
        (QuotientGroup.mk (cs.longestElement * w) : W ⧸ cs.parabolic J) =
          QuotientGroup.mk w} : ℤ) := by
  rw [parabolicSignedCount_eq_sum]
  exact eng_theorem cs J

/-- Parabolic-conjugacy invariance of signed minimal coset counts: if `I, J ⊆ B` are
`W`-conjugate (`I ∼_W J`), then `D_I = D_J`, proved via `Φ(x_I) = Φ(x_J)` and
`D_J = Φ(x_J)(w_0)`. -/
theorem parabolicSignedCount_eq_of_isParabolicConj [Finite W] {I J : Set B}
    (h : cs.IsParabolicConj I J) :
    parabolicSignedCount cs I = parabolicSignedCount cs J := by
  have hrat : (parabolicSignedCount cs I : ℚ) = (parabolicSignedCount cs J : ℚ) := by
    rw [parabolicSignedCount_eq_solomonHom_longestElement,
      parabolicSignedCount_eq_solomonHom_longestElement,
      cs.solomonHom_minimalCosetSum_eq_of_isParabolicConj ℚ h]
  exact Int.cast_injective (α := ℚ) hrat

/-- Alternating sum of signed minimal coset counts over parabolic subsets: for any finite
Coxeter system `(W, B)`, `∑_{J ⊆ B} (-1)^{|J|} D_J = (-1)^{|T|}`, where
`T = {t : W | cs.IsReflection t}` is the set of reflections of `W`. Proved via
`w_0 = ∑_{J ⊆ B} (-1)^{|J|} x_J`, `ε(w_0) = (-1)^{|T|}`, and `ε(x_J) = D_J`. -/
theorem sum_neg_one_pow_card_mul_signedCount [Finite W] :
    ∑ J ∈ cs.supersetFinset ∅, (-1 : ℤ) ^ J.ncard * parabolicSignedCount cs J =
      (-1 : ℤ) ^ {t : W | cs.IsReflection t}.ncard := by
  have hrat :
      ((∑ J ∈ cs.supersetFinset ∅, (-1 : ℤ) ^ J.ncard * parabolicSignedCount cs J : ℤ) : ℚ) =
        (((-1 : ℤ) ^ {t : W | cs.IsReflection t}.ncard : ℤ) : ℚ) := by
    have hw0 := congrArg (Group.evalGroupAlgebra ℚ W (cs.signCharacter ℚ))
      (cs.longestElement_eq_sum_minimalCosetSum ℚ)
    rw [Group.evalGroupAlgebra_single_one, map_sum] at hw0
    simp only [map_smul, smul_eq_mul, cs.signCharacter_apply, cs.length_longestElement] at hw0
    push_cast
    rw [hw0]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← parabolicSignedCount_eq_eval_signCharacter]
  exact Int.cast_injective (α := ℚ) hrat

end MainTheoremAndCorollaries

end Papers.arxiv_2001_04022
