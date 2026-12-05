module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Neha Elizabeth Thomas, K
   Vishnu Namboothiri, "A Menon-type Identity concerning Dirichlet characters and a
   generalization of the gcd function", arXiv:2005.12509, https://arxiv.org/abs/2005.12509.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12509.Main

import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
import Mathlib.Analysis.Real.Sqrt
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Concrete Character Witnesses, Counterexamples, and Non-Vacuity Proofs

This module furnishes concrete Dirichlet character witnesses, counterexamples, and non-vacuity
certificates exercising the main results and remarks of `main.tex`
(`arXiv:2005.12509`):

1. **Remark counterexample at $q = 1, s = 2, r = 0, p = 2$**: verifies explicitly that the
   principal character modulo $4$ satisfies
   $\sum_{1 \le k \le 4,\, (k, 4)_2 = 1} (k - 1, 4)_2\,\mathbf{1}_4(k) = (0, 4)_2 + (2, 4)_2 = 5$,
   whereas $\Phi_2(4)\,\tau_2(4 / 1) = 3 \cdot 2 = 6$, confirming that the standing hypothesis
   $t \ge 1$ ($d > 1$) cannot be omitted.
2. **Concrete prime-power and composite characters**: constructs the primitive quadratic
   character modulo $4$ (`quadCharFour`), the primitive quartic character modulo $16$
   (`quarticCharSixteen`), the primitive cubic character modulo $9$ (`cubicCharNine`), their
   Chinese Remainder primitive product modulo $36 = 6^2$ (`primCharThirtySix`), and its
   level-raised imprimitive lift modulo $1296 = 6^4$ of conductor $36$ (`imprimChar1296`), and
   evaluates `menonCharSum`, `lemma_l1`, `lemma_l4`, `theorem_1`, `theorem_1_zhao_cao`, and
   `theorem_2` on these characters.
3. **Joint satisfiability of remaining branches**: inhabits the vanishing branch of `lemma_l1`
   modulo $2^6$, all three conductor-comparison branches of `lemma_l3` simultaneously for a
   character modulo $2^8$ of conductor $2^6$, and Cohen's partition lemma
   (`sReduced_partition_of_pow_dvd`) at $s = 2$, $n = 16$, $d = 4$.

## Main declarations

- `Papers.arxiv_2005_12509.remark_counterexample_lhs`,
  `Papers.arxiv_2005_12509.remark_counterexample_rhs`,
  `Papers.arxiv_2005_12509.remark_counterexample_ne`: explicit counterexample for the principal
  character modulo $4$ at $s = 2$.
- `Papers.arxiv_2005_12509.quadCharFour`,
  `Papers.arxiv_2005_12509.isPrimitive_quadCharFour`,
  `Papers.arxiv_2005_12509.menonCharSum_two_four_quadCharFour`,
  `Papers.arxiv_2005_12509.zhao_cao_four_quadCharFour`,
  `Papers.arxiv_2005_12509.menonCharSum_two_sixteen_changeLevel_quadCharFour`: primitive
  quadratic character modulo $4$ and its evaluations modulo $4$ and $16$.
- `Papers.arxiv_2005_12509.quarticCharSixteen`,
  `Papers.arxiv_2005_12509.isPrimitive_quarticCharSixteen`,
  `Papers.arxiv_2005_12509.lemma_l1_witness_sixteen`,
  `Papers.arxiv_2005_12509.menonCharSum_two_sixteen_quarticCharSixteen`,
  `Papers.arxiv_2005_12509.menonCharSum_two_sixtyFour_changeLevel_quarticCharSixteen`:
  primitive quartic character modulo $16$ and its evaluations modulo $16$ and $64$.
- `Papers.arxiv_2005_12509.cubicCharNine`,
  `Papers.arxiv_2005_12509.isPrimitive_cubicCharNine`: primitive cubic character modulo $9$.
- `Papers.arxiv_2005_12509.primCharThirtySix`,
  `Papers.arxiv_2005_12509.isPrimitive_primCharThirtySix`,
  `Papers.arxiv_2005_12509.menonCharSum_two_thirtySix_primCharThirtySix`: composite primitive
  character modulo $36$ and evaluation of its Menon character sum.
- `Papers.arxiv_2005_12509.imprimChar1296`,
  `Papers.arxiv_2005_12509.conductor_imprimChar1296`,
  `Papers.arxiv_2005_12509.menonCharSum_two_1296_imprimChar1296`: composite imprimitive
  character modulo $1296$ of conductor $36$ and evaluation of its Menon character sum.
- `Papers.arxiv_2005_12509.exists_lemma_l1_zero_branch`,
  `Papers.arxiv_2005_12509.exists_lemma_l3_all_branches`,
  `Papers.arxiv_2005_12509.sReduced_partition_two_sixteen_four`: joint non-vacuity witnesses for
  the remaining branches of Sections 2 and 3.

## Source correspondence

- `main.tex` (`arXiv:2005.12509`), Sections 2 and 3:
  - Remark at lines 280--282 and Remark at lines 295--297 ($q = 1, s = 2, r = 0, p = 2$):
    `remark_counterexample_lhs`, `remark_counterexample_rhs`, `remark_counterexample_ne`.
  - Concrete evaluations of Cohen's partition lemma and Sections 2--3 identities and lemmas:
    `quadCharFour`, `quarticCharSixteen`, `cubicCharNine`, `primCharThirtySix`, `imprimChar1296`,
    and the non-vacuity witnesses `exists_lemma_l1_zero_branch`, `exists_lemma_l3_all_branches`,
    `sReduced_partition_two_sixteen_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_12509

open PaperLib

/-! ### Principal-Character Counterexample -/

section RemarkCounterexample

/-- Explicit left-hand evaluation at $q = 1, s = 2, r = 0, p = 2$ for the principal Dirichlet
character modulo $4$: $\sum_{1 \le k \le 4,\, (k, 4)_2 = 1} (k - 1, 4)_2\,\mathbf{1}_4(k) =
(0, 4)_2 + (2, 4)_2 = 5$. -/
theorem remark_counterexample_lhs :
    menonCharSum 2 4 (1 : DirichletCharacter ℂ 4) = 5 := by
  have hfilt : (Finset.Icc 1 4).filter (fun k ↦ Nat.genGcd 2 k 4 = 1) = {1, 2, 3} := by decide
  have h2 : ¬ IsUnit ((2 : ℕ) : ZMod 4) := by decide
  have h3 : IsUnit ((3 : ℕ) : ZMod 4) := ⟨ZMod.unitOfCoprime 3 (by decide), rfl⟩
  have hg0 : Nat.genGcd 2 (1 - 1) 4 = 4 := by decide
  have hg2 : Nat.genGcd 2 (3 - 1) 4 = 1 := by decide
  rw [menonCharSum_def, hfilt,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    hg0, hg2, Nat.cast_one, map_one, (1 : DirichletCharacter ℂ 4).map_nonunit h2,
    MulChar.one_apply h3]
  norm_num

/-- Explicit right-hand evaluation at $q = 1, s = 2, r = 0, p = 2$:
$\Phi_2(4)\,\tau_2(4 / 1) = 3 \cdot 2 = 6$. -/
theorem remark_counterexample_rhs :
    (ArithmeticFunction.kleeTotient 2 4 : ℂ) * ArithmeticFunction.powDivisorCount 2 (4 / 1) =
      6 := by
  have hk : ArithmeticFunction.kleeTotient 2 4 = 3 := by decide
  have ht : ArithmeticFunction.powDivisorCount 2 (4 / 1) = 2 := by decide
  rw [hk, ht]
  norm_num

/-- Counterexample showing that the hypothesis $t \ge 1$ (non-trivial conductor $d > 1$) is
essential: for the principal character modulo $4$, the generalized Menon sum equals $5$ whereas
$\Phi_2(4)\,\tau_2(4 / 1) = 6$. -/
theorem remark_counterexample_ne :
    menonCharSum 2 4 (1 : DirichletCharacter ℂ 4) ≠
      (ArithmeticFunction.kleeTotient 2 4 : ℂ) * ArithmeticFunction.powDivisorCount 2 (4 / 1) := by
  rw [remark_counterexample_lhs, remark_counterexample_rhs]
  norm_num

end RemarkCounterexample

/-! ### Primitive Prime-Power Characters and Evaluations -/

section PrimePowerWitnesses

private def quadCharFourInt : DirichletCharacter ℤ 4 where
  toFun x := if x = 1 then 1 else if x = 3 then -1 else 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

/-- The primitive quadratic Dirichlet character modulo $4$, sending $1 \mapsto 1$, $3 \mapsto -1$,
and even residues to $0$. -/
@[no_expose]
noncomputable def quadCharFour : DirichletCharacter ℂ 4 :=
  quadCharFourInt.ringHomComp (Int.castRingHom ℂ)

/-- `quadCharFour` is primitive (of conductor $4$). -/
theorem isPrimitive_quadCharFour : quadCharFour.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three quadCharFour ?_
  have h1 : quadCharFourInt ((1 : ℤ) : ZMod 4) = 1 := by decide
  have h3 : quadCharFourInt ((3 : ℤ) : ZMod 4) = -1 := by decide
  rw [quadCharFour, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply]
  change ((quadCharFourInt ((1 : ℤ) : ZMod 4) : ℤ) : ℂ) ≠
    ((quadCharFourInt ((3 : ℤ) : ZMod 4) : ℤ) : ℂ)
  rw [h1, h3]
  norm_num

/-- Concrete evaluation of the generalized Menon identity at $s = 2$, $n = 4 = 2^2$ for
`quadCharFour`: $\sum_{1 \le k \le 4,\, (k, 4)_2 = 1} (k - 1, 4)_2\,\chi(k) = \Phi_2(4) = 3$. -/
theorem menonCharSum_two_four_quadCharFour :
    menonCharSum 2 4 quadCharFour = 3 := by
  rw [theorem_1 (⟨2, rfl⟩ : ∃ r : ℕ, 4 = r ^ 2) quadCharFour isPrimitive_quadCharFour]
  have hk : ArithmeticFunction.kleeTotient 2 4 = 3 := by decide
  rw [hk]
  norm_num

/-- Concrete specialization at $s = 1$, $n = 4$ for `quadCharFour` recovering the Zhao--Cao
identity: $\sum_{k = 1}^{4} \gcd(k - 1, 4)\,\chi(k) = \varphi(4) = 2$. -/
theorem zhao_cao_four_quadCharFour :
    ∑ k ∈ Finset.Icc 1 4, (Nat.gcd (k - 1) 4 : ℂ) * quadCharFour k = 2 := by
  rw [theorem_1_zhao_cao quadCharFour isPrimitive_quadCharFour,
    show Nat.totient 4 = 2 by decide]
  norm_num

/-- Concrete evaluation of the imprimitive prime-power Menon sum at $s = 2$,
$n = 16 = 2^{2 \cdot 2}$ for the lift of `quadCharFour` to level $16$ (conductor
$4 = 2^{1 \cdot 2}$, $r = 1 < q = 2$):
`menonCharSum 2 16 (changeLevel _ quadCharFour) = 2 * Φ_2(16) = 24`. -/
theorem menonCharSum_two_sixteen_changeLevel_quadCharFour :
    menonCharSum 2 16
      (DirichletCharacter.changeLevel (by decide : 4 ∣ 16) quadCharFour) = 24 := by
  let χ : DirichletCharacter ℂ (2 ^ 4) :=
    DirichletCharacter.changeLevel (by decide : 4 ∣ 16) quadCharFour
  have hcond : χ.conductor = 2 ^ (1 * 2) := by
    rw [DirichletCharacter.conductor_changeLevel,
      (DirichletCharacter.isPrimitive_def quadCharFour).mp isPrimitive_quadCharFour]
    norm_num
  have h := lemma_l4 Nat.prime_two (by decide : 1 ≤ 2) (rfl : 4 = 2 * 2)
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) χ hcond
  have hk : ArithmeticFunction.kleeTotient 2 (2 ^ 4) = 12 := by
    rw [show (4 : ℕ) = 2 * 2 by decide,
      kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide)]
    norm_num
  rw [hk] at h
  change menonCharSum 2 (2 ^ 4) χ = 24
  rw [h]
  norm_num

private def logSixteen : (ZMod 16)ˣ →* Multiplicative (ZMod 4) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 16) = 1 ∨ (u : ZMod 16) = 15 then 0
    else if (u : ZMod 16) = 5 ∨ (u : ZMod 16) = 11 then 1
    else if (u : ZMod 16) = 9 ∨ (u : ZMod 16) = 7 then 2
    else 3)
  map_one' := by decide
  map_mul' := by decide

private def complexUnitI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩

private def powUnitI : Multiplicative (ZMod 4) →* ℂˣ where
  toFun x := complexUnitI ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    have h4 : complexUnitI ^ 4 = 1 := Units.ext (by simp [complexUnitI, pow_succ])
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs =>
      rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
        (Multiplicative.toAdd y).val) 4, pow_add, pow_mul, h4, one_pow, one_mul]

/-- A primitive quartic Dirichlet character modulo $16$, sending $5 \mapsto i$, $9 \mapsto -1$,
and $13 \mapsto -i$ on the subgroup congruent to $1 \pmod{4}$. -/
@[no_expose]
noncomputable def quarticCharSixteen : DirichletCharacter ℂ 16 :=
  MulChar.ofUnitHom (powUnitI.comp logSixteen)

/-- `quarticCharSixteen` is primitive (of conductor $16$), since $1 \equiv 9 \pmod{8}$ while
`quarticCharSixteen 1 = 1 ≠ -1 = quarticCharSixteen 9`. -/
theorem isPrimitive_quarticCharSixteen : quarticCharSixteen.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hc := DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply
    (p := 2) (k := 4) Nat.prime_two quarticCharSixteen (a := 1) (b := 9)
    isCoprime_one_left ⟨-7, 4, by norm_num⟩ (by norm_num) ?_
  · simpa only [show 2 ^ 4 = 16 by decide] using hc
  · let u₉ : (ZMod 16)ˣ := ZMod.unitOfCoprime 9 (by decide)
    have hu₉ : (u₉ : ZMod 16) = ((9 : ℤ) : ZMod 16) := rfl
    have hlog : logSixteen u₉ = Multiplicative.ofAdd (2 : ZMod 4) := by decide
    have hval : (2 : ZMod 4).val = 2 := by decide
    have h1 : quarticCharSixteen (1 : ℤ) = 1 := by simp [quarticCharSixteen]
    have h9 : quarticCharSixteen (9 : ℤ) = -1 := by
      rw [← hu₉, quarticCharSixteen, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, hlog]
      change ((complexUnitI ^ (2 : ZMod 4).val : ℂˣ) : ℂ) = -1
      rw [hval]
      simp [complexUnitI, sq]
    rw [h1, h9]
    norm_num

/-- Concrete witness of the shifted primitive prime-power sum at $p = 2, s = 2, n = 4, m = 2$ for
`quarticCharSixteen`: $\sum_{1 \le k \le 4,\, (k, 4)_2 = 1} \chi(4k + 1) = -1$. -/
theorem lemma_l1_witness_sixteen :
    ∑ k ∈ (Finset.Icc 1 4).filter (fun k ↦ Nat.genGcd 2 k 4 = 1),
      quarticCharSixteen ((k * 4 + 1 : ℕ) : ZMod 16) = -1 := by
  have h := lemma_l1 Nat.prime_two (by decide : 1 ≤ 2) (by decide : 2 ∣ 4)
    (by decide : 2 ∣ 2) (by decide : 2 ≤ 2) (by decide : 2 < 4)
    quarticCharSixteen isPrimitive_quarticCharSixteen
  simpa using h

/-- Concrete evaluation of the generalized Menon identity at $s = 2$, $n = 16 = 4^2$ for
`quarticCharSixteen`: `menonCharSum 2 16 quarticCharSixteen = Φ_2(16) = 12`. -/
theorem menonCharSum_two_sixteen_quarticCharSixteen :
    menonCharSum 2 16 quarticCharSixteen = 12 := by
  rw [theorem_1 ⟨4, by decide⟩ quarticCharSixteen isPrimitive_quarticCharSixteen]
  have hk : ArithmeticFunction.kleeTotient 2 16 = 12 := by decide
  rw [hk]
  norm_num

/-- Concrete witness of the intermediate prime-power conductor identity ($2 \le r \le q - 1$ at
$q = 3, r = 2, p = 2, s = 2$) for the lift of `quarticCharSixteen` to level $64$:
`menonCharSum 2 64 (changeLevel _ quarticCharSixteen) = (3 - 2 + 1) * Φ_2(64) = 96`. -/
theorem menonCharSum_two_sixtyFour_changeLevel_quarticCharSixteen :
    menonCharSum 2 64 (DirichletCharacter.changeLevel (by decide : 16 ∣ 64) quarticCharSixteen) =
      96 := by
  let χ : DirichletCharacter ℂ (2 ^ 6) :=
    DirichletCharacter.changeLevel (by decide : 16 ∣ 64) quarticCharSixteen
  have hcond : χ.conductor = 2 ^ (2 * 2) := by
    rw [DirichletCharacter.conductor_changeLevel,
      (DirichletCharacter.isPrimitive_def quarticCharSixteen).mp isPrimitive_quarticCharSixteen]
    norm_num
  have h := lemma_l4 Nat.prime_two (by decide : 1 ≤ 2) (rfl : 6 = 3 * 2)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) χ hcond
  have hk : ArithmeticFunction.kleeTotient 2 (2 ^ 6) = 48 := by
    rw [show (6 : ℕ) = 3 * 2 by decide,
      kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide)]
    norm_num
  rw [hk] at h
  change menonCharSum 2 (2 ^ 6) χ = 96
  rw [h]
  norm_num

private noncomputable def omegaCube : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

private lemma omegaCube_pow_three : omegaCube ^ 3 = 1 := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hpoly : omegaCube ^ 2 + omegaCube + 1 = 0 := by
    rw [omegaCube]
    calc
      ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2 +
          (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 + 1
        = (3 + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
      _ = 0 := by rw [hsq, Complex.I_sq]; norm_num
  have hdiff : omegaCube ^ 3 - 1 = 0 := by
    calc
      omegaCube ^ 3 - 1 = (omegaCube - 1) * (omegaCube ^ 2 + omegaCube + 1) := by ring
      _ = 0 := by rw [hpoly, mul_zero]
  exact sub_eq_zero.mp hdiff

private lemma omegaCube_ne_one : omegaCube ≠ 1 := by
  intro h
  have h2 : (2 : ℂ) * omegaCube = -1 + (Real.sqrt 3 : ℂ) * Complex.I := by
    rw [omegaCube]
    ring
  rw [h, mul_one] at h2
  have hre := congrArg Complex.re h2
  simp at hre
  norm_num at hre

private noncomputable def omegaUnit : ℂˣ :=
  ⟨omegaCube, omegaCube ^ 2,
    by rw [← pow_succ', omegaCube_pow_three],
    by rw [← pow_succ, omegaCube_pow_three]⟩

private def logNine : (ZMod 9)ˣ →* Multiplicative (ZMod 3) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 9) = 1 ∨ (u : ZMod 9) = 8 then 0
    else if (u : ZMod 9) = 4 ∨ (u : ZMod 9) = 5 then 1
    else 2)
  map_one' := by decide
  map_mul' := by decide

private noncomputable def powUnitOmega : Multiplicative (ZMod 3) →* ℂˣ where
  toFun x := omegaUnit ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    have h3 : omegaUnit ^ 3 = 1 := Units.ext (by simpa [omegaUnit] using omegaCube_pow_three)
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs =>
      rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
        (Multiplicative.toAdd y).val) 3, pow_add, pow_mul, h3, one_pow, one_mul]

/-- A primitive cubic Dirichlet character modulo $9$, sending $4 \mapsto \omega$ and
$7 \mapsto \omega^2$ where $\omega = (-1 + \sqrt{3}\,i) / 2$. -/
@[no_expose]
noncomputable def cubicCharNine : DirichletCharacter ℂ 9 :=
  MulChar.ofUnitHom (powUnitOmega.comp logNine)

/-- `cubicCharNine` is primitive (of conductor $9$), since $1 \equiv 4 \pmod{3}$ while
`cubicCharNine 1 = 1 ≠ omegaCube = cubicCharNine 4`. -/
theorem isPrimitive_cubicCharNine : cubicCharNine.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hc := DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply
    (p := 3) (k := 2) Nat.prime_three cubicCharNine (a := 1) (b := 4)
    isCoprime_one_left ⟨-2, 1, by norm_num⟩ (by norm_num) ?_
  · simpa only [show 3 ^ 2 = 9 by decide] using hc
  · let u₄ : (ZMod 9)ˣ := ZMod.unitOfCoprime 4 (by decide)
    have hu₄ : (u₄ : ZMod 9) = ((4 : ℤ) : ZMod 9) := rfl
    have hlog : logNine u₄ = Multiplicative.ofAdd (1 : ZMod 3) := by decide
    have hval : (1 : ZMod 3).val = 1 := by decide
    have h1 : cubicCharNine (1 : ℤ) = 1 := by simp [cubicCharNine]
    have h4 : cubicCharNine (4 : ℤ) = omegaCube := by
      rw [← hu₄, cubicCharNine, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, hlog]
      change ((omegaUnit ^ (1 : ZMod 3).val : ℂˣ) : ℂ) = omegaCube
      rw [hval, pow_one]
      rfl
    rw [h1, h4]
    exact omegaCube_ne_one.symm

end PrimePowerWitnesses

/-! ### Composite-Modulus Characters and Evaluations -/

section CompositeWitnesses

/-- Composite primitive Dirichlet character modulo $36 = 4 \cdot 9$ obtained via the Chinese
Remainder product of `quadCharFour` and `cubicCharNine`. -/
noncomputable def primCharThirtySix : DirichletCharacter ℂ 36 :=
  DirichletCharacter.chineseRemainderProd (by decide : (4 : ℕ).Coprime 9) quadCharFour cubicCharNine

/-- `primCharThirtySix` is primitive (of conductor $36$). -/
theorem isPrimitive_primCharThirtySix : primCharThirtySix.IsPrimitive := by
  rw [primCharThirtySix, DirichletCharacter.isPrimitive_chineseRemainderProd_iff]
  exact ⟨isPrimitive_quadCharFour, isPrimitive_cubicCharNine⟩

/-- Composite-modulus evaluation of the generalized Menon identity at $s = 2$, $n = 36 = 6^2$ for
`primCharThirtySix`: `menonCharSum 2 36 primCharThirtySix = Φ_2(36) = 24`. -/
theorem menonCharSum_two_thirtySix_primCharThirtySix :
    menonCharSum 2 36 primCharThirtySix = 24 := by
  rw [theorem_1 ⟨6, by decide⟩ primCharThirtySix isPrimitive_primCharThirtySix]
  have h36 : ArithmeticFunction.kleeTotient 2 36 = 24 := by
    rw [show (36 : ℕ) = 4 * 9 by decide,
      (ArithmeticFunction.isMultiplicative_kleeTotient (by decide : 1 ≤ 2)).map_mul_of_coprime
        (by decide : (4 : ℕ).Coprime 9),
      show (4 : ℕ) = 2 ^ (1 * 2) by decide, show (9 : ℕ) = 3 ^ (1 * 2) by decide,
      kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide),
      kleeTotient_primePow_mul Nat.prime_three (by decide) (by decide)]
    norm_num
  rw [h36]
  norm_num

/-- Composite imprimitive Dirichlet character modulo $1296 = 6^{2 \cdot 2}$ of conductor
$36 = 6^{1 \cdot 2}$ obtained by raising the level of `primCharThirtySix`. -/
noncomputable def imprimChar1296 : DirichletCharacter ℂ 1296 :=
  DirichletCharacter.changeLevel (by decide : 36 ∣ 1296) primCharThirtySix

/-- The conductor of `imprimChar1296` is $36$. -/
theorem conductor_imprimChar1296 : imprimChar1296.conductor = 36 := by
  rw [imprimChar1296, DirichletCharacter.conductor_changeLevel,
    (DirichletCharacter.isPrimitive_def primCharThirtySix).mp isPrimitive_primCharThirtySix]

/-- Composite-modulus evaluation of the general conductor Menon identity at $s = 2$, $m = 6$,
$q = 2$, $t = 1$ ($n = 1296$, $d = 36$) for `imprimChar1296`:
`menonCharSum 2 1296 imprimChar1296 = Φ_2(1296) * τ_2(36) = 864 * 4 = 3456`. -/
theorem menonCharSum_two_1296_imprimChar1296 :
    menonCharSum 2 1296 imprimChar1296 = 3456 := by
  have h2 := theorem_2 (s := 2) (n := 1296) (m := 6) (q := 2) (d := 36) (t := 1)
    (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    imprimChar1296 conductor_imprimChar1296
  have hk : ArithmeticFunction.kleeTotient 2 1296 = 864 := by
    rw [show (1296 : ℕ) = 16 * 81 by decide,
      (ArithmeticFunction.isMultiplicative_kleeTotient (by decide : 1 ≤ 2)).map_mul_of_coprime
        (by decide : (16 : ℕ).Coprime 81),
      show (16 : ℕ) = 2 ^ (2 * 2) by decide, show (81 : ℕ) = 3 ^ (2 * 2) by decide,
      kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide),
      kleeTotient_primePow_mul Nat.prime_three (by decide) (by decide)]
    norm_num
  have ht : ArithmeticFunction.powDivisorCount 2 (1296 / 36) = 4 := by
    rw [show 1296 / 36 = 4 * 9 by decide,
      (ArithmeticFunction.isMultiplicative_powDivisorCount (by decide : 1 ≤ 2)).map_mul_of_coprime
        (by decide : (4 : ℕ).Coprime 9),
      show (4 : ℕ) = 2 ^ (1 * 2) by decide, show (9 : ℕ) = 3 ^ (1 * 2) by decide,
      powDivisorCount_primePow_mul Nat.prime_two (by decide),
      powDivisorCount_primePow_mul Nat.prime_three (by decide)]
    norm_num
  rw [h2, hk, ht]
  norm_num

end CompositeWitnesses

/-! ### Joint Satisfiability of Remaining Branches -/

section NonVacuityBranches

/-- Non-vacuity witness for the vanishing branch $m < n - s$ of `lemma_l1`: there exists a
primitive complex Dirichlet character $\chi$ modulo $2^6$ whose shifted sum at $m = 2$ vanishes. -/
theorem exists_lemma_l1_zero_branch :
    ∃ χ : DirichletCharacter ℂ (2 ^ 6), χ.IsPrimitive ∧
      ∑ k ∈ (Finset.Icc 1 (2 ^ 4)).filter (fun k ↦ Nat.genGcd 2 k (2 ^ 4) = 1),
        χ ((k * 2 ^ 2 + 1 : ℕ) : ZMod (2 ^ 6)) = 0 := by
  obtain ⟨χ, hχ⟩ :=
    (DirichletCharacter.exists_isPrimitive_complex_iff_mod_four_ne_two (2 ^ 6)).mpr (by decide)
  refine ⟨χ, hχ, ?_⟩
  simpa using lemma_l1 Nat.prime_two (by decide : 1 ≤ 2) (by decide : 2 ∣ 6)
    (by decide : 2 ∣ 2) (by decide : 2 ≤ 2) (by decide : 2 < 6) χ hχ

/-- Joint non-vacuity witness exercising all three branches ($s \le m < l - s$, $m = l - s$, and
$l \le m < n$) of `lemma_l3` simultaneously on a complex Dirichlet character modulo $2^8$ of
conductor $2^6$. -/
theorem exists_lemma_l3_all_branches :
    ∃ χ : DirichletCharacter ℂ (2 ^ 8), χ.conductor = 2 ^ 6 ∧
      (∑ k ∈ (Finset.Icc 1 (2 ^ 6)).filter (fun k ↦ Nat.genGcd 2 k (2 ^ 6) = 1),
        χ ((k * 2 ^ 2 + 1 : ℕ) : ZMod (2 ^ 8)) = 0) ∧
      (∑ k ∈ (Finset.Icc 1 (2 ^ 4)).filter (fun k ↦ Nat.genGcd 2 k (2 ^ 4) = 1),
        χ ((k * 2 ^ 4 + 1 : ℕ) : ZMod (2 ^ 8)) = -(2 ^ 2 : ℂ)) ∧
      (∑ k ∈ (Finset.Icc 1 (2 ^ 2)).filter (fun k ↦ Nat.genGcd 2 k (2 ^ 2) = 1),
        χ ((k * 2 ^ 6 + 1 : ℕ) : ZMod (2 ^ 8)) = 3) := by
  obtain ⟨χ₀, hχ₀⟩ :=
    (DirichletCharacter.exists_isPrimitive_complex_iff_mod_four_ne_two (2 ^ 6)).mpr (by decide)
  let χ : DirichletCharacter ℂ (2 ^ 8) :=
    DirichletCharacter.changeLevel (by decide : 2 ^ 6 ∣ 2 ^ 8) χ₀
  have hcond : χ.conductor = 2 ^ 6 := by
    rw [DirichletCharacter.conductor_changeLevel, (DirichletCharacter.isPrimitive_def χ₀).mp hχ₀]
  refine ⟨χ, hcond, ?_, ?_, ?_⟩
  · have h := lemma_l3 Nat.prime_two (by decide : 1 ≤ 2) (rfl : 8 = 4 * 2) (rfl : 6 = 3 * 2)
      (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) (by decide : 2 ∣ 2) (by decide : 2 ≤ 2)
      (by decide : 2 < 8) χ hcond
    simpa using h
  · have h := lemma_l3 Nat.prime_two (by decide : 1 ≤ 2) (rfl : 8 = 4 * 2) (rfl : 6 = 3 * 2)
      (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) (by decide : 2 ∣ 4) (by decide : 2 ≤ 4)
      (by decide : 4 < 8) χ hcond
    simpa using h
  · have h := lemma_l3 Nat.prime_two (by decide : 1 ≤ 2) (rfl : 8 = 4 * 2) (rfl : 6 = 3 * 2)
      (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) (by decide : 2 ∣ 6) (by decide : 2 ≤ 6)
      (by decide : 6 < 8) χ hcond
    have hk : ArithmeticFunction.kleeTotient 2 (2 ^ (8 - 6)) = 3 := by
      rw [show 8 - 6 = 1 * 2 by decide,
        kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide)]
      norm_num
    rw [hk] at h
    simpa using h

/-- Concrete instance of Cohen's partition lemma at $s = 2, n = 16, d = 4$:
$\Phi_2(16) / \Phi_2(4) = 4$, and $\{1 \le m \le 16 : (m, 16)_2 = 1\}$ is partitioned into $4$
disjoint $2$-reduced residue systems modulo $4$. -/
theorem sReduced_partition_two_sixteen_four :
    ArithmeticFunction.kleeTotient 2 16 / ArithmeticFunction.kleeTotient 2 4 = 4 ∧
      ∃ F : Fin 4 → Finset ℕ,
        Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) F ∧
        Finset.univ.biUnion F = (Finset.Icc 1 16).filter (fun m ↦ Nat.genGcd 2 m 16 = 1) ∧
        ∀ i, IsSReducedSystem 2 4 (F i) := by
  have hk16 : ArithmeticFunction.kleeTotient 2 16 = 12 := by
    rw [show (16 : ℕ) = 2 ^ (2 * 2) by decide,
      kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide)]
    norm_num
  have hk4 : ArithmeticFunction.kleeTotient 2 4 = 3 := by
    rw [show (4 : ℕ) = 2 ^ (1 * 2) by decide,
      kleeTotient_primePow_mul Nat.prime_two (by decide) (by decide)]
    norm_num
  have hdiv : ArithmeticFunction.kleeTotient 2 16 / ArithmeticFunction.kleeTotient 2 4 = 4 := by
    rw [hk16, hk4]
  have hpart := sReduced_partition_of_pow_dvd (s := 2) (n := 16) (d := 4)
    (by decide) (by decide) (by decide) (by decide) ⟨2, rfl⟩
  rw [hdiv] at hpart
  exact ⟨hdiv, hpart⟩

end NonVacuityBranches

end Papers.arxiv_2005_12509
