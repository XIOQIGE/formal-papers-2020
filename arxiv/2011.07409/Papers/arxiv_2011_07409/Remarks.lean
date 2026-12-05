module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Mishra, Rene Schoof, Lawrence C.
   Washington, "Class groups of real cyclotomic fields", arXiv:2011.07409v1,
   https://arxiv.org/abs/2011.07409, DOI: https://doi.org/10.1007/s00605-020-01499-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2011_07409.RealCyclotomic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.FundamentalDiscriminant

/-!
# Sharpness Examples for Cyclotomic Norm Surjectivity

This module formalizes the field-inclusion and norm-non-surjectivity examples in Section 4
(*Remarks*) of Mishra–Schoof–Washington (*Class groups of real cyclotomic fields*,
`arXiv:2011.07409v1`), illustrating that the hypothesis $q \nmid [F : \mathbb{Q}(\zeta_m)]$ in
Proposition 3 cannot be omitted:

1. $\mathbb{Q}(\sqrt{105}) \subset \mathbb{Q}(\zeta_{420})^+$, where
   $h(\mathbb{Q}(\sqrt{105})) = 2$ and $h(\mathbb{Q}(\zeta_{420})^+) = 1$, providing a
   counterexample at $q = 2$ (and refuting Yamaguchi's divisibility claim for $m = 105$).
2. $\mathbb{Q}(\sqrt{55}) \subset \mathbb{Q}(\zeta_{220})^+$, where
   $h(\mathbb{Q}(\sqrt{55})) = 2$ and $h(\mathbb{Q}(\zeta_{220})^+) = 1$, providing a second
   counterexample at $q = 2$.
3. The cyclic cubic field defined by $x^3 - 44x^2 + 524x - 944$ has discriminant $(4 \cdot 91)^2$,
   is irreducible over $\mathbb{Q}$, and shows how a $3$-torsion class can vanish in a cyclotomic
   extension when $3 \mid [F : \mathbb{Q}(\zeta_m)]$.

## Main declarations

* `Papers.arxiv_2011_07409.nonempty_algHom_sqrt105_realCyclotomic420`: constructs a
  $\mathbb{Q}$-algebra embedding $\mathbb{Q}(\sqrt{105}) \toₐ[\mathbb{Q}]
  \mathbb{Q}(\zeta_{420})^+$.
* `Papers.arxiv_2011_07409.nonempty_algHom_sqrt55_realCyclotomic220`: constructs a
  $\mathbb{Q}$-algebra embedding $\mathbb{Q}(\sqrt{55}) \toₐ[\mathbb{Q}]
  \mathbb{Q}(\zeta_{220})^+$.
* `Papers.arxiv_2011_07409.cubic91Poly`: the cubic polynomial $x^3 - 44x^2 + 524x - 944 \in
  \mathbb{Q}[X]$.
* `Papers.arxiv_2011_07409.irreducible_cubic91Poly` and
  `Papers.arxiv_2011_07409.discr_cubic91Poly`: proves `cubic91Poly` is irreducible over
  $\mathbb{Q}$ with square discriminant $1456^2 = (4 \cdot 91)^2$.
* `Papers.arxiv_2011_07409.not_surjective_relNorm_qPart_of_classNumber_eq_one_of_dvd`:
  proves that whenever $F \subseteq E$ are number fields with $q \mid h(F)$ and $h(E) = 1$, the
  relative norm map from the $q$-primary part of $\mathrm{Cl}(\mathcal{O}_E)$ to the $q$-primary
  part of $\mathrm{Cl}(\mathcal{O}_F)$ is not surjective.

## Source correspondence

* `main.tex`:
  * Section 4, Remark (i) (`lines 178–180`): `nonempty_algHom_sqrt105_realCyclotomic420`,
    `not_surjective_relNorm_qPart_of_classNumber_eq_one_of_dvd`.
  * Section 4, Remark (ii) (`lines 181–182`): `nonempty_algHom_sqrt55_realCyclotomic220`.
  * Section 4, Remark (iii) (`lines 183–185`): `cubic91Poly`, `irreducible_cubic91Poly`,
    `discr_cubic91Poly`.
-/

public section

open IntermediateField IsDedekindDomain NumberField Polynomial
open scoped NumberField

namespace Papers.arxiv_2011_07409

section QuadraticInclusions

private lemma mem_realCyclotomicField_of_sq_eq_natCast {n d : ℕ} [NeZero n] (hd : 0 < d)
    {x : CyclotomicField n ℚ} (hx : x ^ 2 = (d : CyclotomicField n ℚ)) :
    x ∈ realCyclotomicField n := by
  rw [mem_realCyclotomicField_iff]
  have hsq : (cyclotomicConjAut n x) ^ 2 = x ^ 2 := by
    rw [← map_pow, hx, map_natCast]
  have hcases : cyclotomicConjAut n x = x ∨ cyclotomicConjAut n x = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hcases with h | h
  · exact h
  · exfalso
    let φ : CyclotomicField n ℚ →+* ℂ := Classical.choice inferInstance
    have hφ_neg : starRingEnd ℂ (φ x) = -(φ x) := by
      rw [← complexEmbedding_cyclotomicConjAut n φ x, h, map_neg]
    have hφ_sq : (φ x) ^ 2 = (d : ℂ) := by
      rw [← map_pow, hx, map_natCast]
    have hre : (φ x).re = 0 := by
      have hre_eq := congrArg Complex.re hφ_neg
      simp only [Complex.conj_re, Complex.neg_re] at hre_eq
      linarith
    have hsq_re := congrArg Complex.re hφ_sq
    simp only [sq, Complex.mul_re, hre, zero_mul, zero_sub, Complex.natCast_re] at hsq_re
    have him_sq : 0 ≤ (φ x).im * (φ x).im := mul_self_nonneg _
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith

private lemma exists_sq_eq_in_realCyclotomic_of_isFundamentalDiscr {D n : ℕ} [NeZero D] [NeZero n]
    (hD : Int.IsFundamentalDiscr (D : ℤ)) (hDn : D ∣ n) :
    ∃ x : realCyclotomicField n, (x : CyclotomicField n ℚ) ^ 2 = (D : CyclotomicField n ℚ) := by
  let K := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  let ζ : K := IsCyclotomicExtension.zeta n ℚ K
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ K
  have hnatAbs : (D : ℤ).natAbs = D := Int.natAbs_natCast D
  obtain ⟨α, -, hα_sq⟩ :=
    TauCeti.Multiquadratic.exists_mem_sq_eq_of_isFundamentalDiscr
      (F := (⊤ : IntermediateField ℚ K))
      (NeZero.pos n) hζ trivial hD (hnatAbs.symm ▸ hDn)
  have hα_sq' : α ^ 2 = (D : K) := by
    simpa [Int.cast_natCast] using hα_sq
  exact ⟨⟨α, mem_realCyclotomicField_of_sq_eq_natCast (NeZero.pos D) hα_sq'⟩, hα_sq'⟩

private def algHomQuadraticAlgebraOfSq {F : Type*} [Field F] [Algebra ℚ F]
    {d : ℚ} {α : F} (hα : α ^ 2 = algebraMap ℚ F d) :
    QuadraticAlgebra ℚ d 0 →ₐ[ℚ] F :=
  QuadraticAlgebra.lift ⟨α, by
    rw [← sq, hα, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩

private lemma squarefree_105_nat : Squarefree (105 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp0 := hp.ne_zero
  have hp1 := hp.ne_one
  have hle : p ≤ 105 := Nat.le_of_dvd (by decide) (dvd_of_mul_left_dvd hpp)
  interval_cases p <;> contradiction

private lemma squarefree_55_nat : Squarefree (55 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp0 := hp.ne_zero
  have hp1 := hp.ne_one
  have hle : p ≤ 55 := Nat.le_of_dvd (by decide) (dvd_of_mul_left_dvd hpp)
  interval_cases p <;> contradiction

/-- **Section 4, Remark (i)**: $\mathbb{Q}(\sqrt{105})$ embeds into $\mathbb{Q}(\zeta_{420})^+$. -/
theorem nonempty_algHom_sqrt105_realCyclotomic420 :
    Nonempty (QuadraticAlgebra ℚ 105 0 →ₐ[ℚ] realCyclotomicField 420) := by
  have hD : Int.IsFundamentalDiscr (105 : ℤ) := by
    have hsf : Squarefree (105 : ℤ) := Int.squarefree_natCast.mpr squarefree_105_nat
    have h := (Int.isFundamentalDiscr_four_mul_add_one (m := 26)).mpr hsf
    simpa using h
  obtain ⟨x, hx⟩ := exists_sq_eq_in_realCyclotomic_of_isFundamentalDiscr hD (by decide : 105 ∣ 420)
  have hx' : x ^ 2 = algebraMap ℚ (realCyclotomicField 420) 105 := by
    apply Subtype.ext
    change (x : CyclotomicField 420 ℚ) ^ 2 = (105 : CyclotomicField 420 ℚ)
    simpa using hx
  exact ⟨algHomQuadraticAlgebraOfSq hx'⟩

/-- **Section 4, Remark (ii)**: $\mathbb{Q}(\sqrt{55})$ embeds into $\mathbb{Q}(\zeta_{220})^+$. -/
theorem nonempty_algHom_sqrt55_realCyclotomic220 :
    Nonempty (QuadraticAlgebra ℚ 55 0 →ₐ[ℚ] realCyclotomicField 220) := by
  have hD : Int.IsFundamentalDiscr (220 : ℤ) := by
    have hsf : Squarefree (55 : ℤ) := Int.squarefree_natCast.mpr squarefree_55_nat
    have h := (Int.isFundamentalDiscr_four_mul (m := 55)).mpr ⟨hsf, by decide⟩
    simpa using h
  obtain ⟨x, hx⟩ := exists_sq_eq_in_realCyclotomic_of_isFundamentalDiscr hD (by decide : 220 ∣ 220)
  have hx2 : (x / 2) ^ 2 = algebraMap ℚ (realCyclotomicField 220) 55 := by
    apply Subtype.ext
    change ((x : CyclotomicField 220 ℚ) / 2) ^ 2 = (55 : CyclotomicField 220 ℚ)
    rw [div_pow, hx]
    norm_num
  exact ⟨algHomQuadraticAlgebraOfSq hx2⟩

end QuadraticInclusions

section CubicExample

/-- The cubic polynomial $x^3 - 44x^2 + 524x - 944 \in \mathbb{Q}[X]$ defining the cyclic cubic
field of conductor $91$ in Section 4, Remark (iii). -/
noncomputable def cubic91Poly : Polynomial ℚ :=
  X ^ 3 - 44 * X ^ 2 + 524 * X - 944

/-- **Section 4, Remark (iii)**: the polynomial $x^3 - 44x^2 + 524x - 944$ is irreducible over
$\mathbb{Q}$. -/
theorem irreducible_cubic91Poly : Irreducible cubic91Poly := by
  let g : ℤ[X] := X ^ 3 - 44 * X ^ 2 + 524 * X - 944
  have hg_monic : g.Monic := by
    dsimp only [g]
    monicity!
  have hdeg : cubic91Poly.natDegree = 3 := by
    dsimp only [cubic91Poly]
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun r hr ↦ ?_
  have hr' : g.eval₂ (algebraMap ℤ ℚ) r = 0 := by
    simpa [g, cubic91Poly] using hr
  have hint : IsIntegral ℤ r := ⟨g, hg_monic, hr'⟩
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hm : g.eval m = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa using hr'
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
  push_cast [g, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat] at h3
  generalize (m : ZMod 3) = y at h3
  revert y
  decide

/-- **Section 4, Remark (iii)**: the polynomial $x^3 - 44x^2 + 524x - 944$ has square
discriminant $1456^2 = (4 \cdot 91)^2$. -/
theorem discr_cubic91Poly : cubic91Poly.discr = 1456 ^ 2 := by
  rw [discr_of_degree_eq_three (by dsimp only [cubic91Poly]; compute_degree!)]
  simp only [cubic91Poly, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_ofNat_mul]
  simp
  norm_num

end CubicExample

section SharpnessOfProposition3

/-- **Sharpness of Proposition 3 (Section 4)**: if $F \subseteq E$ are number fields such that a
prime $q$ divides `NumberField.classNumber F` while `NumberField.classNumber E = 1`, then the
relative norm map from the $q$-primary part of `ClassGroup (𝓞 E)` to the $q$-primary part of
`ClassGroup (𝓞 F)` is not surjective. In particular, this applies at $q = 2$ to
$\mathbb{Q}(\sqrt{105}) \subset \mathbb{Q}(\zeta_{420})^+$ and
$\mathbb{Q}(\sqrt{55}) \subset \mathbb{Q}(\zeta_{220})^+$, and at $q = 3$ to the cyclic cubic
field of conductor $91$ inside $\mathbb{Q}(\zeta_{91})^+$. -/
theorem not_surjective_relNorm_qPart_of_classNumber_eq_one_of_dvd
    (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E]
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ NumberField.classNumber F)
    (hE_one : NumberField.classNumber E = 1) :
    ¬ ∀ y : ClassGroup (𝓞 F), (∃ k : ℕ, y ^ (q ^ k) = 1) →
      ∃ x : ClassGroup (𝓞 E),
        (∃ k : ℕ, x ^ (q ^ k) = 1) ∧ ClassGroup.relNorm (𝓞 F) x = y := by
  have : Fact q.Prime := ⟨hq⟩
  have hcardF : Fintype.card (ClassGroup (𝓞 F)) = NumberField.classNumber F := rfl
  have hq_cardF : q ∣ Fintype.card (ClassGroup (𝓞 F)) := hcardF ▸ hq_dvd
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card q hq_cardF
  have hSubE : Subsingleton (ClassGroup (𝓞 E)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by change NumberField.classNumber E ≤ 1; omega)
  intro hsurj
  obtain ⟨x, _, hx_norm⟩ := hsurj y ⟨1, by rw [pow_one, ← hy_ord, pow_orderOf_eq_one]⟩
  have hx1 : x = 1 := Subsingleton.elim x 1
  rw [hx1, map_one] at hx_norm
  have hy_ne : y ≠ 1 := by
    intro hy1
    rw [hy1, orderOf_one] at hy_ord
    exact hq.ne_one hy_ord.symm
  exact hy_ne hx_norm.symm

end SharpnessOfProposition3

end Papers.arxiv_2011_07409
