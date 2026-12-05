module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, "A note on $p$-adic denseness
   of quotients of values of quadratic forms", arXiv:2011.05415,
   https://arxiv.org/abs/2011.05415. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05415.AnisotropicRatioSet
public import Papers.arxiv_2011_05415.DensityReduction
public import Papers.arxiv_2011_05415.NonnegativeValues

import TauCeti.NumberTheory.Padics.Basic

/-!
# Main Classification, Remarks, and Examples (`arXiv:2011.05415`)

Main results and remarks for Piotr Miska, *A note on $p$-adic denseness of quotients of values of
quadratic forms* (`arXiv:2011.05415`).

Combining the density reduction (`DensityReduction.lean`), the square-class classification and
$p$-adic squareness criteria (`AnisotropicRatioSet.lean`), and the nonnegative-value density
theorem (`NonnegativeValues.lean`), this module establishes:

1. **Anisotropic density criterion**: a nondegenerate anisotropic quadratic form $Q$ in $n$
   variables over $\mathbb{Q}_p$ has $R(Q(\mathbb{Z}^n))$ dense in $\mathbb{Q}_p$ if and only if
   $n \ge 3$.
2. **Full classification over $\mathbb{Q}_p$ and $\mathbb{Z}$**: characterization of all pairs
   $(Q, p)$ with $Q$ nondegenerate over $\mathbb{Q}_p$ or $\mathbb{Z}$ (both as
   `QuadraticForm` and as degree-$2$ homogeneous `MvPolynomial`) such that $R(Q(\mathbb{Z}^n))$
   is dense in $\mathbb{Q}_p$.
3. **Separating example $Q = -X_1 X_2$**: demonstrates that $\mathbb{N}_+ \cap Q(\mathbb{Z}^2)$
   can be nonempty with $R(\mathbb{N}_+ \cap Q(\mathbb{Z}^2))$ dense in $\mathbb{Q}_p$ for every
   prime $p$, while $\mathbb{N}_+ \cap Q(\mathbb{N}^2) = \emptyset$.
4. **Intended-domain sanity examples**: verifies the positive and negative branches of the main
   classification for $n = 3$ ($X_1^2 + X_2^2 + X_3^2$) and $n = 2$ ($X_1^2 + X_2^2$ at
   $p = 2, 3, 5$ and $X_1^2 + X_1 X_2 - 2 X_2^2$ at $p = 2$).

## Main declarations

* `dense_ratioSet_int_iff_three_le_of_anisotropic`: density criterion for nondegenerate
  anisotropic forms over $\mathbb{Q}_p$.
* `dense_ratioSet_padic_fin_two_iff`, `dense_ratioSet_padic_fin_two_iff_valuation`,
  `dense_ratioSet_padic_iff`: binary and general classification over $\mathbb{Q}_p$.
* `dense_ratioSet_int_binary_iff`, `dense_ratioSet_int_iff`,
  `dense_ratioSet_mvPolynomial_int_iff`: binary, general, and multivariate-polynomial
  classifications for integral quadratic forms.
* `negMulBinaryForm`, `negMulBinaryForm_def`, `negMulBinaryForm_apply`,
  `negMulBinaryForm_nondegenerate`, `negMulBinaryForm_not_anisotropic_rat`,
  `negMulBinaryForm_not_anisotropic_padic`, `negMulBinaryForm_pos_inter_nat_eq_empty`,
  `negMulBinaryForm_pos_inter_int_nonempty`, `dense_ratioSet_pos_int_negMulBinaryForm`,
  `not_dense_ratioSet_nonneg_nat_negMulBinaryForm`: separating example $Q = -X_1 X_2$.
* `dense_ratioSet_sumThreeSquares`, `dense_ratioSet_sumTwoSquares_of_mod_four_eq_one`,
  `not_dense_ratioSet_sumTwoSquares_of_mod_four_eq_three`,
  `not_dense_ratioSet_sumTwoSquares_two`, `dense_ratioSet_splitBinary_two`: concrete
  intended-domain witnesses.

## Source correspondence

* Section 2 (`main.tex`, lines 135–159, ):
  `dense_ratioSet_int_iff_three_le_of_anisotropic`.
* Section 1 & Section 2 (`main.tex`, lines 73–79, 161–167,
  ): `dense_ratioSet_int_binary_iff`, `dense_ratioSet_int_iff`, and
  `dense_ratioSet_mvPolynomial_int_iff`.
* Section 2 Remark (`main.tex`, lines 169–171):
  `dense_ratioSet_padic_fin_two_iff`, `dense_ratioSet_padic_fin_two_iff_valuation`, and
  `dense_ratioSet_padic_iff`.
* Section 3 Remark (`main.tex`, lines 194–196):
  `negMulBinaryForm` and its accompanying theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_05415

/-! ### Anisotropic classification -/

section AnisotropicDensity

/-- A nondegenerate anisotropic quadratic form `Q` in `n` variables over `ℚ_[p]` has
`ratioSet (Q(ℤ^n))` dense in `ℚ_[p]` if and only if `3 ≤ n`. -/
theorem dense_ratioSet_int_iff_three_le_of_anisotropic {p : ℕ} [Fact p.Prime] {n : ℕ}
    {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔ 3 ≤ n := by
  rw [dense_ratioSet_int_iff_ratioSet_padic_eq_univ,
    ratioSet_range_eq_univ_iff_three_le_of_anisotropic hQ hani]

end AnisotropicDensity

/-! ### Classification over `ℚ_[p]` -/

section PadicClassification

/-- A nondegenerate binary quadratic form `Q` over `ℚ_[p]` has `ratioSet (Q(ℤ^2))` dense in `ℚ_[p]`
if and only if its discriminant `binaryDiscr Q` is a square in `ℚ_[p]`. -/
theorem dense_ratioSet_padic_fin_two_iff (p : ℕ) [Fact p.Prime]
    (Q : QuadraticForm ℚ_[p] (Fin 2 → ℚ_[p])) (hQ : Q.Nondegenerate) :
    Dense (ratioSet (Set.range (fun x : Fin 2 → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      IsSquare (binaryDiscr Q) := by
  rw [← not_anisotropic_fin_two_iff_isSquare_binaryDiscr hQ]
  constructor
  · intro hdense hani
    have h3 : 3 ≤ (2 : ℕ) :=
      (dense_ratioSet_int_iff_three_le_of_anisotropic hQ hani).mp hdense
    omega
  · intro hiso
    exact dense_ratioSet_int_of_isotropic hQ hiso

/-- Valuation and residue characterization of density for a nondegenerate binary quadratic form `Q`
over `ℚ_[p]`. -/
theorem dense_ratioSet_padic_fin_two_iff_valuation (p : ℕ) [Fact p.Prime]
    (Q : QuadraticForm ℚ_[p] (Fin 2 → ℚ_[p])) (hQ : Q.Nondegenerate) :
    Dense (ratioSet (Set.range (fun x : Fin 2 → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      2 ∣ (binaryDiscr Q).valuation ∧
      ∃ u : ℤ_[p]ˣ, binaryDiscr Q = (p : ℚ_[p]) ^ (binaryDiscr Q).valuation * (u : ℚ_[p]) ∧
        (2 < p → legendreSym p (PadicInt.toZMod (u : ℤ_[p])).val = 1) ∧
        (p = 2 → PadicInt.toZModPow 3 (u : ℤ_[p]) = 1) := by
  have hD : binaryDiscr Q ≠ 0 := (nondegenerate_fin_two_iff_binaryDiscr_ne_zero Q).mp hQ
  rw [dense_ratioSet_padic_fin_two_iff p Q hQ, isSquare_padic_iff hD]

/-- Full classification of pairs `(Q, p)` with `Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])`
nondegenerate such that `ratioSet (Q(ℤ^n))` is dense in `ℚ_[p]`. Valid for every `n : ℕ` (in
particular every positive integer `n`). -/
theorem dense_ratioSet_padic_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) (hQ : Q.Nondegenerate) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      3 ≤ n ∨ ∃ (hn2 : n = 2) (a b c : ℚ_[p]),
        (∀ x : Fin n → ℚ_[p],
          Q x = a * x ⟨0, by omega⟩ ^ 2 + b * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ +
            c * x ⟨1, by omega⟩ ^ 2) ∧
        2 ∣ (b ^ 2 - 4 * a * c).valuation ∧
        ∃ u : ℤ_[p]ˣ,
          b ^ 2 - 4 * a * c = (p : ℚ_[p]) ^ (b ^ 2 - 4 * a * c).valuation * (u : ℚ_[p]) ∧
          (2 < p → legendreSym p (PadicInt.toZMod (u : ℤ_[p])).val = 1) ∧
          (p = 2 → PadicInt.toZModPow 3 (u : ℤ_[p]) = 1) := by
  by_cases h3 : 3 ≤ n
  · constructor
    · intro _
      exact Or.inl h3
    · intro _
      by_cases hani : Q.Anisotropic
      · exact (dense_ratioSet_int_iff_three_le_of_anisotropic hQ hani).mpr h3
      · exact dense_ratioSet_int_of_isotropic hQ hani
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn with rfl | rfl | rfl
    · have hnot :
          ¬ Dense (ratioSet (Set.range (fun x : Fin 0 → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) := by
        rw [dense_ratioSet_int_iff_ratioSet_padic_eq_univ]
        have hrange : Set.range Q = {(0 : ℚ_[p])} := by
          ext y
          simp only [Set.mem_range, Set.mem_singleton_iff]
          constructor
          · rintro ⟨v, rfl⟩
            rw [Subsingleton.elim v 0, Q.map_zero]
          · rintro rfl
            exact ⟨0, Q.map_zero⟩
        rw [hrange, ratioSet_singleton_zero]
        exact Set.empty_ne_univ
      refine ⟨fun h ↦ (hnot h).elim, ?_⟩
      rintro (h | ⟨h, _⟩) <;> omega
    · have hnot :
          ¬ Dense (ratioSet (Set.range (fun x : Fin 1 → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) := by
        rw [dense_ratioSet_int_iff_ratioSet_padic_eq_univ]
        exact ratioSet_range_fin_one_ne_univ hQ
      refine ⟨fun h ↦ (hnot h).elim, ?_⟩
      rintro (h | ⟨h, _⟩) <;> omega
    · rw [dense_ratioSet_padic_fin_two_iff_valuation p Q hQ]
      constructor
      · rintro ⟨hdvd, u, hu, hodd, h2⟩
        refine Or.inr ⟨rfl, Q ![1, 0], QuadraticMap.polar Q ![1, 0] ![0, 1], Q ![0, 1],
          fun x ↦ fin_two_apply_eq Q x, ?_⟩
        simpa only [← binaryDiscr_def] using ⟨hdvd, u, hu, hodd, h2⟩
      · rintro (hge | ⟨_, a, b, c, habc, hdvd, u, hu, hodd, h2⟩)
        · omega
        · rcases fin_two_coeffs_unique Q habc with ⟨rfl, rfl, rfl⟩
          rw [binaryDiscr_def]
          exact ⟨hdvd, u, hu, hodd, h2⟩

end PadicClassification

/-! ### Main theorem over `ℤ` and multivariate-polynomial bridge -/

section IntegralClassification

/-- Explicit criterion for `p`-adic density of `ratioSet (Q(ℤ^2))` for a nondegenerate binary
integral quadratic form `Q(x_0, x_1) = a x_0^2 + b x_0 x_1 + c x_1^2`. -/
theorem dense_ratioSet_int_binary_iff (p : ℕ) [Fact p.Prime]
    (Q : QuadraticForm ℤ (Fin 2 → ℤ)) (hQ : Q.Nondegenerate)
    {a b c : ℤ} (habc : ∀ x : Fin 2 → ℤ, Q x = a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q)) ↔
      2 ∣ padicValInt p (b ^ 2 - 4 * a * c) ∧
      (2 < p → legendreSym p
        ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c)) = 1) ∧
      (p = 2 → ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c)) ≡
        1 [ZMOD 8]) := by
  have hQ' : (mapFinRingHom (Int.castRingHom ℚ_[p]) Q).Nondegenerate :=
    (nondegenerate_int_iff_nondegenerate_padic p Q).mp hQ
  have hD : binaryDiscr Q ≠ 0 := (nondegenerate_fin_two_iff_binaryDiscr_ne_zero Q).mp hQ
  have hdiscr_eq : binaryDiscr Q = b ^ 2 - 4 * a * c := by
    rcases fin_two_coeffs_unique Q habc with ⟨rfl, rfl, rfl⟩
    exact binaryDiscr_def Q
  rw [range_intCast_eq_range_mapFinRingHom,
    dense_ratioSet_padic_fin_two_iff p (mapFinRingHom (Int.castRingHom ℚ_[p]) Q) hQ',
    binaryDiscr_mapFinRingHom, Int.coe_castRingHom, isSquare_intCast_padic_iff hD, hdiscr_eq]

/-- Main classification theorem: for a prime `p` and a nondegenerate integral quadratic form
`Q : QuadraticForm ℤ (Fin n → ℤ)`, the quotient set `ratioSet (Q(ℤ^n))` is dense in `ℚ_[p]` if and
only if `3 ≤ n` or `n = 2` and `Q = a X_1^2 + b X_1 X_2 + c X_2^2` satisfies
`2 ∣ padicValInt p (b^2 - 4ac)` together with the Legendre-symbol condition for `p > 2` and the
congruence mod `8` condition for `p = 2`. Valid for all `n : ℕ` (in particular all `0 < n`). -/
theorem dense_ratioSet_int_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.Nondegenerate) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q)) ↔
      3 ≤ n ∨ ∃ (hn2 : n = 2) (a b c : ℤ),
        (∀ x : Fin n → ℤ,
          Q x = a * x ⟨0, by omega⟩ ^ 2 + b * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ +
            c * x ⟨1, by omega⟩ ^ 2) ∧
        2 ∣ padicValInt p (b ^ 2 - 4 * a * c) ∧
        (2 < p → legendreSym p
          ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c)) = 1) ∧
        (p = 2 → ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c)) ≡
          1 [ZMOD 8]) := by
  have hQ' : (mapFinRingHom (Int.castRingHom ℚ_[p]) Q).Nondegenerate :=
    (nondegenerate_int_iff_nondegenerate_padic p Q).mp hQ
  by_cases h3 : 3 ≤ n
  · constructor
    · intro _
      exact Or.inl h3
    · intro _
      rw [range_intCast_eq_range_mapFinRingHom]
      by_cases hani : (mapFinRingHom (Int.castRingHom ℚ_[p]) Q).Anisotropic
      · exact (dense_ratioSet_int_iff_three_le_of_anisotropic hQ' hani).mpr h3
      · exact dense_ratioSet_int_of_isotropic hQ' hani
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn with rfl | rfl | rfl
    · have hnot : ¬ Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q)) := by
        rw [range_intCast_eq_range_mapFinRingHom, dense_ratioSet_int_iff_ratioSet_padic_eq_univ]
        have hrange : Set.range (mapFinRingHom (Int.castRingHom ℚ_[p]) Q) = {(0 : ℚ_[p])} := by
          ext y
          simp only [Set.mem_range, Set.mem_singleton_iff]
          constructor
          · rintro ⟨v, rfl⟩
            rw [Subsingleton.elim v 0, map_zero]
          · rintro rfl
            exact ⟨0, map_zero _⟩
        rw [hrange, ratioSet_singleton_zero]
        exact Set.empty_ne_univ
      refine ⟨fun h ↦ (hnot h).elim, ?_⟩
      rintro (h | ⟨h, _⟩) <;> omega
    · have hnot : ¬ Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q)) := by
        rw [range_intCast_eq_range_mapFinRingHom, dense_ratioSet_int_iff_ratioSet_padic_eq_univ]
        exact ratioSet_range_fin_one_ne_univ hQ'
      refine ⟨fun h ↦ (hnot h).elim, ?_⟩
      rintro (h | ⟨h, _⟩) <;> omega
    · constructor
      · intro hdense
        refine Or.inr ⟨rfl, Q ![1, 0], QuadraticMap.polar Q ![1, 0] ![0, 1], Q ![0, 1],
          fun x ↦ fin_two_apply_eq Q x, ?_⟩
        exact (dense_ratioSet_int_binary_iff p Q hQ (fun x ↦ fin_two_apply_eq Q x)).mp hdense
      · rintro (hge | ⟨_, a, b, c, habc, hcond⟩)
        · omega
        · exact (dense_ratioSet_int_binary_iff p Q hQ habc).mpr hcond

/-- Homogeneous multivariate-polynomial formulation of the main classification theorem for
`P ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℤ 2`. -/
theorem dense_ratioSet_mvPolynomial_int_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin n) ℤ 2)
    (hP : (mvPolyToQuadraticForm P).Nondegenerate) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
        Set.range (fun x : Fin n → ℤ ↦ MvPolynomial.eval x (P : MvPolynomial (Fin n) ℤ)))) ↔
      3 ≤ n ∨ ∃ (hn2 : n = 2) (a b c : ℤ),
        (P : MvPolynomial (Fin n) ℤ) =
          MvPolynomial.C a * MvPolynomial.X ⟨0, by omega⟩ ^ 2 +
          MvPolynomial.C b * MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ +
          MvPolynomial.C c * MvPolynomial.X ⟨1, by omega⟩ ^ 2 ∧
        2 ∣ padicValInt p (b ^ 2 - 4 * a * c) ∧
        (2 < p → legendreSym p
          ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c)) = 1) ∧
        (p = 2 → ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c)) ≡
          1 [ZMOD 8]) := by
  have hrange :
      Set.range (fun x : Fin n → ℤ ↦ MvPolynomial.eval x (P : MvPolynomial (Fin n) ℤ)) =
        Set.range (mvPolyToQuadraticForm P) := by
    ext y
    simp only [Set.mem_range, mvPolyToQuadraticForm_apply]
  rw [hrange, dense_ratioSet_int_iff p (mvPolyToQuadraticForm P) hP]
  refine or_congr_right ?_
  constructor
  · rintro ⟨rfl, a, b, c, habc, hcond⟩
    refine ⟨rfl, a, b, c, ?_, hcond⟩
    have hcoeff := fin_two_coeffs_unique (mvPolyToQuadraticForm P) habc
    rcases hcoeff with ⟨ha, hb, hc⟩
    have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    have hsingle0 : Pi.single (0 : Fin 2) (1 : ℤ) = ![1, 0] := by
      ext i
      fin_cases i <;> simp
    have hsingle1 : Pi.single (1 : Fin 2) (1 : ℤ) = ![0, 1] := by
      ext i
      fin_cases i <;> simp
    have hP_eq :
        (P : MvPolynomial (Fin 2) ℤ) =
          (toMvPolynomial (mvPolyToQuadraticForm P) : MvPolynomial (Fin 2) ℤ) := by
      rw [toMvPolynomial_mvPolyToQuadraticForm]
    change (P : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c * MvPolynomial.X 1 ^ 2
    rw [hP_eq, toMvPolynomial_def, Fin.sum_univ_two, Fin.sum_univ_two, hIoi0, hIoi1,
      Finset.sum_singleton, Finset.sum_empty, hsingle0, hsingle1, ← ha, ← hb, ← hc]
    ring
  · rintro ⟨rfl, a, b, c, hPeq, hcond⟩
    refine ⟨rfl, a, b, c, ?_, hcond⟩
    intro x
    rw [mvPolyToQuadraticForm_apply, hPeq]
    simp [mul_assoc]

end IntegralClassification

/-! ### Separating example `Q(X_1, X_2) = -X_1 X_2` -/

section SeparatingExample

/-- The integral binary quadratic form `Q(x_0, x_1) = -x_0 x_1`. -/
def negMulBinaryForm : QuadraticForm ℤ (Fin 2 → ℤ) :=
  -(QuadraticMap.proj (R := ℤ) (A := ℤ) (0 : Fin 2) (1 : Fin 2))

/-- Definitional formula for `negMulBinaryForm`. -/
theorem negMulBinaryForm_def :
    negMulBinaryForm = -(QuadraticMap.proj (R := ℤ) (A := ℤ) (0 : Fin 2) (1 : Fin 2)) := by
  rfl

/-- Evaluation formula for `negMulBinaryForm`. -/
@[simp, grind =]
theorem negMulBinaryForm_apply (x : Fin 2 → ℤ) :
    negMulBinaryForm x = -(x 0 * x 1) := by
  rw [negMulBinaryForm_def]
  simp

/-- `negMulBinaryForm` is nondegenerate over `ℤ` (its binary discriminant is `1`). -/
theorem negMulBinaryForm_nondegenerate : negMulBinaryForm.Nondegenerate := by
  rw [nondegenerate_fin_two_iff_binaryDiscr_ne_zero]
  have hcoeff := fin_two_coeffs_unique negMulBinaryForm (a := 0) (b := -1) (c := 0) (fun x ↦ by
    simp)
  rcases hcoeff with ⟨ha, hb, hc⟩
  rw [binaryDiscr_def, ← ha, ← hb, ← hc]
  norm_num

/-- `negMulBinaryForm` is isotropic over `ℚ` (since `Q(1, 0) = 0`). -/
theorem negMulBinaryForm_not_anisotropic_rat :
    ¬ (mapFinRingHom (Int.castRingHom ℚ) negMulBinaryForm).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  refine ⟨![1, 0], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · have hcast : (![1, 0] : Fin 2 → ℚ) = (Int.castRingHom ℚ) ∘ (![1, 0] : Fin 2 → ℤ) := by
      ext i
      fin_cases i <;> simp
    rw [hcast, mapFinRingHom_comp_map]
    simp

/-- `negMulBinaryForm` is isotropic over `ℚ_[p]` for every prime `p`. -/
theorem negMulBinaryForm_not_anisotropic_padic (p : ℕ) [Fact p.Prime] :
    ¬ (mapFinRingHom (Int.castRingHom ℚ_[p]) negMulBinaryForm).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  refine ⟨![1, 0], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · have hcast : (![1, 0] : Fin 2 → ℚ_[p]) = (Int.castRingHom ℚ_[p]) ∘ (![1, 0] : Fin 2 → ℤ) := by
      ext i
      fin_cases i <;> simp
    rw [hcast, mapFinRingHom_comp_map]
    simp

/-- `negMulBinaryForm` represents no positive integers on `ℕ^2`. -/
theorem negMulBinaryForm_pos_inter_nat_eq_empty :
    ({m : ℤ | 0 < m} ∩
      Set.range (fun x : Fin 2 → ℕ ↦ negMulBinaryForm (fun i ↦ (x i : ℤ)))) = ∅ := by
  ext m
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_empty_iff_false,
    iff_false, not_and, not_exists]
  rintro hm x rfl
  rw [negMulBinaryForm_apply] at hm
  have hnonneg : (0 : ℤ) ≤ (x 0 : ℤ) * (x 1 : ℤ) := by positivity
  omega

/-- `negMulBinaryForm` represents a positive integer on `ℤ^2` (namely `Q(1, -1) = 1`). -/
theorem negMulBinaryForm_pos_inter_int_nonempty :
    ({m : ℤ | 0 < m} ∩ Set.range negMulBinaryForm).Nonempty := by
  refine ⟨1, by norm_num, ![1, -1], ?_⟩
  simp

/-- For every prime `p`, the ratio set of `ℕ_+ ∩ (-X_1 X_2)(ℤ^2)` is dense in `ℚ_[p]`. -/
theorem dense_ratioSet_pos_int_negMulBinaryForm (p : ℕ) [Fact p.Prime] :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
      ({m : ℤ | 0 < m} ∩ Set.range negMulBinaryForm))) := by
  rw [dense_ratioSet_pos_int_iff]
  refine ⟨?_, negMulBinaryForm_pos_inter_int_nonempty⟩
  rw [range_intCast_eq_range_mapFinRingHom]
  exact dense_ratioSet_int_of_isotropic
    ((nondegenerate_int_iff_nondegenerate_padic p negMulBinaryForm).mp
      negMulBinaryForm_nondegenerate)
    (negMulBinaryForm_not_anisotropic_padic p)

/-- For every prime `p`, the ratio set of `ℕ ∩ (-X_1 X_2)(ℕ^2)` is not dense in `ℚ_[p]`. -/
theorem not_dense_ratioSet_nonneg_nat_negMulBinaryForm (p : ℕ) [Fact p.Prime] :
    ¬ Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
      ({m : ℤ | 0 ≤ m} ∩
        Set.range (fun x : Fin 2 → ℕ ↦ negMulBinaryForm (fun i ↦ (x i : ℤ)))))) := by
  rw [dense_ratioSet_nonneg_nat_iff, negMulBinaryForm_pos_inter_nat_eq_empty]
  simp

end SeparatingExample

/-! ### Intended-domain witnesses and sanity checks -/

section ConcreteWitnesses

/-- The sum of three squares `X_0^2 + X_1^2 + X_2^2` over `ℤ`. -/
private def sumThreeSquares : QuadraticForm ℤ (Fin 3 → ℤ) :=
  QuadraticMap.proj (R := ℤ) (A := ℤ) (0 : Fin 3) 0 +
    QuadraticMap.proj (R := ℤ) (A := ℤ) (1 : Fin 3) 1 +
    QuadraticMap.proj (R := ℤ) (A := ℤ) (2 : Fin 3) 2

/-- The sum of two squares `X_0^2 + X_1^2` over `ℤ`. -/
private def sumTwoSquares : QuadraticForm ℤ (Fin 2 → ℤ) :=
  QuadraticMap.proj (R := ℤ) (A := ℤ) (0 : Fin 2) 0 +
    QuadraticMap.proj (R := ℤ) (A := ℤ) (1 : Fin 2) 1

/-- The split binary form `X_0^2 + X_0 X_1 - 2 X_1^2` over `ℤ` (discriminant `9 ≡ 1 [ZMOD 8]`). -/
private def splitBinaryForm : QuadraticForm ℤ (Fin 2 → ℤ) :=
  QuadraticMap.proj (R := ℤ) (A := ℤ) (0 : Fin 2) 0 +
    QuadraticMap.proj (R := ℤ) (A := ℤ) (0 : Fin 2) 1 +
    ((-2 : ℤ) • QuadraticMap.proj (R := ℤ) (A := ℤ) (1 : Fin 2) 1)

private lemma sumThreeSquares_nondegenerate : sumThreeSquares.Nondegenerate := by
  rw [nondegenerate_int_iff_nondegenerate_rat, nondegenerate_iff_det_toMatrix'_ne_zero]
  have hM : (mapFinRingHom (Int.castRingHom ℚ) sumThreeSquares).toMatrix' = 1 := by
    ext i j
    have hentry :
        (mapFinRingHom (Int.castRingHom ℚ) sumThreeSquares).toMatrix' i j =
          ⅟(2 : ℚ) * QuadraticMap.polar (mapFinRingHom (Int.castRingHom ℚ) sumThreeSquares)
            (Pi.single i 1) (Pi.single j 1) := by
      simp only [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply,
        QuadraticMap.coe_associatedHom, QuadraticMap.associated_apply, Module.End.smul_def,
        QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul]
      rfl
    rw [hentry, polar_mapFinRingHom_pi_single]
    fin_cases i <;> fin_cases j <;> simp [QuadraticMap.polar, sumThreeSquares]
  rw [hM, Matrix.det_one]
  exact one_ne_zero

private lemma sumTwoSquares_nondegenerate : sumTwoSquares.Nondegenerate := by
  rw [nondegenerate_fin_two_iff_binaryDiscr_ne_zero]
  have hcoeff := fin_two_coeffs_unique sumTwoSquares (a := 1) (b := 0) (c := 1) (fun x ↦ by
    simp [sumTwoSquares, sq])
  rcases hcoeff with ⟨ha, hb, hc⟩
  rw [binaryDiscr_def, ← ha, ← hb, ← hc]
  norm_num

private lemma splitBinaryForm_nondegenerate : splitBinaryForm.Nondegenerate := by
  rw [nondegenerate_fin_two_iff_binaryDiscr_ne_zero]
  have hcoeff := fin_two_coeffs_unique splitBinaryForm (a := 1) (b := 1) (c := -2) (fun x ↦ by
    simp [splitBinaryForm, sq])
  rcases hcoeff with ⟨ha, hb, hc⟩
  rw [binaryDiscr_def, ← ha, ← hb, ← hc]
  norm_num

/-- Intended-domain witness (`n = 3`): the quotient set of sums of three integer squares is dense in
`ℚ_[p]` for every prime `p`. -/
theorem dense_ratioSet_sumThreeSquares (p : ℕ) [Fact p.Prime] :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
      Set.range (fun x : Fin 3 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))) := by
  have hrange :
      Set.range (fun x : Fin 3 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = Set.range sumThreeSquares := by
    ext y
    simp [sumThreeSquares, sq]
  rw [hrange, dense_ratioSet_int_iff p sumThreeSquares sumThreeSquares_nondegenerate]
  exact Or.inl le_rfl

/-- Intended-domain witness (`n = 2`, `p ≡ 1 [MOD 4]`, dense): the quotient set of sums of two
integer squares is dense in `ℚ_[p]` whenever `p % 4 = 1`. -/
theorem dense_ratioSet_sumTwoSquares_of_mod_four_eq_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2))) := by
  have hrange :
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2) = Set.range sumTwoSquares := by
    ext y
    simp [sumTwoSquares, sq]
  rw [hrange, dense_ratioSet_int_binary_iff p sumTwoSquares sumTwoSquares_nondegenerate
    (a := 1) (b := 0) (c := 1) (fun x ↦ by simp [sumTwoSquares, sq])]
  have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : p ≠ 2 := by omega
  have hnotdvd : ¬ (p : ℤ) ∣ (-4 : ℤ) := by
    intro h
    have hp_dvd : p ∣ 2 ^ 2 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr h
      simpa using h1
    have h2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow hp_dvd
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  have hv : padicValInt p ((0 : ℤ) ^ 2 - 4 * 1 * 1) = 0 := by
    have h4 : (0 : ℤ) ^ 2 - 4 * 1 * 1 = -4 := by norm_num
    rw [h4, padicValInt.eq_zero_of_not_dvd hnotdvd]
  rw [hv]
  refine ⟨by decide, fun _ ↦ ?_, fun h ↦ (hp2 h).elim⟩
  have hdiv : ((0 : ℤ) ^ 2 - 4 * 1 * 1) / (p : ℤ) ^ 0 = (-1 : ℤ) * (2 * 2) := by norm_num
  rw [hdiv, legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one]
  · rw [mul_one, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]
  · intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega

/-- Intended-domain witness (`n = 2`, `p ≡ 3 [MOD 4]`, non-dense): the quotient set of sums of two
integer squares is not dense in `ℚ_[p]` whenever `p % 4 = 3`. -/
theorem not_dense_ratioSet_sumTwoSquares_of_mod_four_eq_three (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 3) :
    ¬ Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2))) := by
  have hrange :
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2) = Set.range sumTwoSquares := by
    ext y
    simp [sumTwoSquares, sq]
  rw [hrange, dense_ratioSet_int_binary_iff p sumTwoSquares sumTwoSquares_nondegenerate
    (a := 1) (b := 0) (c := 1) (fun x ↦ by simp [sumTwoSquares, sq])]
  rintro ⟨_, hodd, _⟩
  have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : p ≠ 2 := by omega
  have hnotdvd : ¬ (p : ℤ) ∣ (-4 : ℤ) := by
    intro h
    have hp_dvd : p ∣ 2 ^ 2 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr h
      simpa using h1
    have h2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow hp_dvd
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  have hv : padicValInt p ((0 : ℤ) ^ 2 - 4 * 1 * 1) = 0 := by
    have h4 : (0 : ℤ) ^ 2 - 4 * 1 * 1 = -4 := by norm_num
    rw [h4, padicValInt.eq_zero_of_not_dvd hnotdvd]
  have h1 := hodd (by omega)
  rw [hv] at h1
  have hdiv : ((0 : ℤ) ^ 2 - 4 * 1 * 1) / (p : ℤ) ^ 0 = (-1 : ℤ) * (2 * 2) := by norm_num
  rw [hdiv, legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one] at h1
  · rw [mul_one, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp] at h1
    norm_num at h1
  · intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega

/-- Intended-domain witness (`n = 2`, `p = 2`, non-dense): the quotient set of sums of two integer
squares is not dense in `ℚ_[2]`. -/
theorem not_dense_ratioSet_sumTwoSquares_two :
    ¬ Dense (ratioSet ((Int.cast : ℤ → ℚ_[2]) ''
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2))) := by
  have hrange :
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 1 ^ 2) = Set.range sumTwoSquares := by
    ext y
    simp [sumTwoSquares, sq]
  rw [hrange, dense_ratioSet_int_binary_iff 2 sumTwoSquares sumTwoSquares_nondegenerate
    (a := 1) (b := 0) (c := 1) (fun x ↦ by simp [sumTwoSquares, sq])]
  rintro ⟨_, _, h2⟩
  have hv : padicValInt 2 ((0 : ℤ) ^ 2 - 4 * 1 * 1) = 2 := by
    have h4 : ((0 : ℤ) ^ 2 - 4 * 1 * 1).natAbs = 2 ^ 2 := by decide
    rw [padicValInt, h4]
    exact Nat.multiplicity_prime_pow 2
  have hmod := h2 rfl
  rw [hv] at hmod
  have hdiv : ((0 : ℤ) ^ 2 - 4 * 1 * 1) / ((2 : ℕ) : ℤ) ^ 2 = -1 := by norm_num
  rw [hdiv] at hmod
  revert hmod
  decide

/-- Intended-domain witness (`n = 2`, `p = 2`, dense): the quotient set of
`X_0^2 + X_0 X_1 - 2 X_1^2` on `ℤ^2` is dense in `ℚ_[2]`. -/
theorem dense_ratioSet_splitBinary_two :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[2]) ''
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 0 * x 1 - 2 * x 1 ^ 2))) := by
  have hrange :
      Set.range (fun x : Fin 2 → ℤ ↦ x 0 ^ 2 + x 0 * x 1 - 2 * x 1 ^ 2) =
        Set.range splitBinaryForm := by
    ext y
    simp only [Set.mem_range, splitBinaryForm, add_apply, smul_apply, QuadraticMap.proj_apply,
      smul_eq_mul, sq]
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, by ring⟩
  rw [hrange, dense_ratioSet_int_binary_iff 2 splitBinaryForm splitBinaryForm_nondegenerate
    (a := 1) (b := 1) (c := -2) (fun x ↦ by simp [splitBinaryForm, sq])]
  have hv : padicValInt 2 ((1 : ℤ) ^ 2 - 4 * 1 * -2) = 0 := by
    have h9 : (1 : ℤ) ^ 2 - 4 * 1 * -2 = 9 := by norm_num
    rw [h9, padicValInt.eq_zero_of_not_dvd (by decide)]
  rw [hv]
  refine ⟨by decide, fun h ↦ by omega, fun _ ↦ ?_⟩
  decide

end ConcreteWitnesses

end Papers.arxiv_2011_05415
